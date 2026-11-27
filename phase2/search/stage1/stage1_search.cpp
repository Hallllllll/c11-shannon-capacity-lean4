#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <omp.h>
#include <optional>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {

using Clock = std::chrono::steady_clock;

[[noreturn]] void fail(const std::string &message) {
  throw std::runtime_error(message);
}

// Exact unsigned integer arithmetic with no external dependency.  Counts in
// this search have roughly 160 decimal digits, so native integers are unsafe.
class CppInt {
 public:
  CppInt() = default;
  CppInt(std::uint64_t value) {
    while (value != 0) {
      limbs_.push_back(static_cast<std::uint32_t>(value % kBase));
      value /= kBase;
    }
  }

  explicit CppInt(const std::string &decimal) {
    if (decimal.empty()) {
      fail("empty decimal integer");
    }
    std::size_t end = decimal.size();
    while (end > 0) {
      const std::size_t begin = end > 9 ? end - 9 : 0;
      std::uint32_t chunk = 0;
      for (std::size_t i = begin; i < end; ++i) {
        if (decimal[i] < '0' || decimal[i] > '9') {
          fail("invalid decimal integer");
        }
        chunk = chunk * 10 + static_cast<std::uint32_t>(decimal[i] - '0');
      }
      limbs_.push_back(chunk);
      end = begin;
    }
    normalize();
  }

  bool is_zero() const { return limbs_.empty(); }

  std::string str() const {
    if (limbs_.empty()) {
      return "0";
    }
    std::ostringstream output;
    output << limbs_.back();
    for (std::size_t i = limbs_.size() - 1; i-- > 0;) {
      output << std::setw(9) << std::setfill('0') << limbs_[i];
    }
    return output.str();
  }

  CppInt &operator+=(const CppInt &other) {
    if (limbs_.size() < other.limbs_.size()) {
      limbs_.resize(other.limbs_.size(), 0);
    }
    std::uint64_t carry = 0;
    for (std::size_t i = 0; i < limbs_.size(); ++i) {
      const std::uint64_t addend =
          i < other.limbs_.size() ? other.limbs_[i] : 0;
      const std::uint64_t sum = limbs_[i] + addend + carry;
      limbs_[i] = static_cast<std::uint32_t>(sum % kBase);
      carry = sum / kBase;
    }
    if (carry != 0) {
      limbs_.push_back(static_cast<std::uint32_t>(carry));
    }
    return *this;
  }

  CppInt &operator-=(const CppInt &other) {
    if (*this < other) {
      fail("negative unsigned subtraction");
    }
    std::int64_t borrow = 0;
    for (std::size_t i = 0; i < limbs_.size(); ++i) {
      const std::int64_t subtrahend =
          i < other.limbs_.size() ? other.limbs_[i] : 0;
      std::int64_t value =
          static_cast<std::int64_t>(limbs_[i]) - subtrahend - borrow;
      if (value < 0) {
        value += static_cast<std::int64_t>(kBase);
        borrow = 1;
      } else {
        borrow = 0;
      }
      limbs_[i] = static_cast<std::uint32_t>(value);
    }
    if (borrow != 0) {
      fail("unsigned subtraction underflow");
    }
    normalize();
    return *this;
  }

  CppInt &operator*=(const CppInt &other) {
    if (limbs_.empty() || other.limbs_.empty()) {
      limbs_.clear();
      return *this;
    }
    std::vector<std::uint64_t> result(limbs_.size() + other.limbs_.size(), 0);
    for (std::size_t i = 0; i < limbs_.size(); ++i) {
      std::uint64_t carry = 0;
      for (std::size_t j = 0; j < other.limbs_.size() || carry != 0; ++j) {
        const std::uint64_t right =
            j < other.limbs_.size() ? other.limbs_[j] : 0;
        const unsigned __int128 value =
            static_cast<unsigned __int128>(limbs_[i]) * right +
            result[i + j] + carry;
        result[i + j] = static_cast<std::uint64_t>(value % kBase);
        carry = static_cast<std::uint64_t>(value / kBase);
      }
    }
    limbs_.resize(result.size());
    for (std::size_t i = 0; i < result.size(); ++i) {
      limbs_[i] = static_cast<std::uint32_t>(result[i]);
    }
    normalize();
    return *this;
  }

  friend CppInt operator+(CppInt left, const CppInt &right) {
    left += right;
    return left;
  }
  friend CppInt operator-(CppInt left, const CppInt &right) {
    left -= right;
    return left;
  }
  friend CppInt operator*(CppInt left, const CppInt &right) {
    left *= right;
    return left;
  }
  friend bool operator==(const CppInt &left, const CppInt &right) {
    return left.limbs_ == right.limbs_;
  }
  friend bool operator!=(const CppInt &left, const CppInt &right) {
    return !(left == right);
  }
  friend bool operator<(const CppInt &left, const CppInt &right) {
    if (left.limbs_.size() != right.limbs_.size()) {
      return left.limbs_.size() < right.limbs_.size();
    }
    for (std::size_t i = left.limbs_.size(); i-- > 0;) {
      if (left.limbs_[i] != right.limbs_[i]) {
        return left.limbs_[i] < right.limbs_[i];
      }
    }
    return false;
  }
  friend bool operator>(const CppInt &left, const CppInt &right) {
    return right < left;
  }
  friend bool operator<=(const CppInt &left, const CppInt &right) {
    return !(right < left);
  }
  friend bool operator>=(const CppInt &left, const CppInt &right) {
    return !(left < right);
  }
  friend std::ostream &operator<<(std::ostream &output, const CppInt &value) {
    return output << value.str();
  }

 private:
  static constexpr std::uint64_t kBase = 1000000000ULL;
  std::vector<std::uint32_t> limbs_;

  void normalize() {
    while (!limbs_.empty() && limbs_.back() == 0) {
      limbs_.pop_back();
    }
  }
};

struct Json {
  enum class Type { Null, Boolean, Number, String, Array, Object };

  Type type = Type::Null;
  bool boolean = false;
  std::string scalar;
  std::vector<Json> array;
  std::map<std::string, Json> object;

  static Json null() { return {}; }

  static Json boolean_value(bool value) {
    Json result;
    result.type = Type::Boolean;
    result.boolean = value;
    return result;
  }

  static Json number_value(const std::string &value) {
    Json result;
    result.type = Type::Number;
    result.scalar = value;
    return result;
  }

  static Json string_value(std::string value) {
    Json result;
    result.type = Type::String;
    result.scalar = std::move(value);
    return result;
  }

  static Json array_value(std::vector<Json> value = {}) {
    Json result;
    result.type = Type::Array;
    result.array = std::move(value);
    return result;
  }

  static Json object_value(std::map<std::string, Json> value = {}) {
    Json result;
    result.type = Type::Object;
    result.object = std::move(value);
    return result;
  }

  const Json &at(std::string_view key) const {
    if (type != Type::Object) {
      fail("JSON value is not an object");
    }
    const auto found = object.find(std::string(key));
    if (found == object.end()) {
      fail("missing JSON key: " + std::string(key));
    }
    return found->second;
  }

  const Json &operator[](std::size_t index) const {
    if (type != Type::Array || index >= array.size()) {
      fail("JSON array index out of range");
    }
    return array[index];
  }

  int as_int(const std::string &label) const {
    if ((type != Type::String && type != Type::Number) || scalar.empty()) {
      fail(label + " must be an integer");
    }
    try {
      std::size_t used = 0;
      const long long value = std::stoll(scalar, &used);
      if (used != scalar.size() ||
          value < std::numeric_limits<int>::min() ||
          value > std::numeric_limits<int>::max()) {
        fail(label + " is outside int range");
      }
      return static_cast<int>(value);
    } catch (const std::exception &) {
      fail(label + " is not a valid integer");
    }
  }

  bool as_bool(const std::string &label) const {
    if (type != Type::Boolean) {
      fail(label + " must be a boolean");
    }
    return boolean;
  }

  std::string as_string(const std::string &label) const {
    if (type != Type::String) {
      fail(label + " must be a string");
    }
    return scalar;
  }
};

class JsonParser {
 public:
  explicit JsonParser(std::string_view input) : input_(input) {}

  Json parse() {
    skip_space();
    Json value = parse_value();
    skip_space();
    if (position_ != input_.size()) {
      fail("trailing data after JSON value");
    }
    return value;
  }

 private:
  std::string_view input_;
  std::size_t position_ = 0;

  void skip_space() {
    while (position_ < input_.size()) {
      const char c = input_[position_];
      if (c != ' ' && c != '\t' && c != '\r' && c != '\n') {
        break;
      }
      ++position_;
    }
  }

  char peek() const {
    if (position_ >= input_.size()) {
      fail("unexpected end of JSON");
    }
    return input_[position_];
  }

  char take() {
    const char c = peek();
    ++position_;
    return c;
  }

  void require(char expected) {
    if (take() != expected) {
      fail(std::string("expected JSON character ") + expected);
    }
  }

  Json parse_value() {
    skip_space();
    switch (peek()) {
      case 'n':
        parse_literal("null");
        return Json::null();
      case 't':
        parse_literal("true");
        return Json::boolean_value(true);
      case 'f':
        parse_literal("false");
        return Json::boolean_value(false);
      case '"':
        return Json::string_value(parse_string());
      case '[':
        return parse_array();
      case '{':
        return parse_object();
      default:
        return parse_number();
    }
  }

  void parse_literal(std::string_view literal) {
    if (input_.substr(position_, literal.size()) != literal) {
      fail("invalid JSON literal");
    }
    position_ += literal.size();
  }

  static int hex_digit(char c) {
    if (c >= '0' && c <= '9') {
      return c - '0';
    }
    if (c >= 'a' && c <= 'f') {
      return 10 + c - 'a';
    }
    if (c >= 'A' && c <= 'F') {
      return 10 + c - 'A';
    }
    fail("invalid JSON unicode escape");
  }

  std::string parse_string() {
    require('"');
    std::string result;
    while (true) {
      const char c = take();
      if (c == '"') {
        return result;
      }
      if (static_cast<unsigned char>(c) < 0x20) {
        fail("control character in JSON string");
      }
      if (c != '\\') {
        result.push_back(c);
        continue;
      }
      const char escape = take();
      switch (escape) {
        case '"':
        case '\\':
        case '/':
          result.push_back(escape);
          break;
        case 'b':
          result.push_back('\b');
          break;
        case 'f':
          result.push_back('\f');
          break;
        case 'n':
          result.push_back('\n');
          break;
        case 'r':
          result.push_back('\r');
          break;
        case 't':
          result.push_back('\t');
          break;
        case 'u': {
          int code = 0;
          for (int i = 0; i < 4; ++i) {
            code = code * 16 + hex_digit(take());
          }
          if (code < 0x80) {
            result.push_back(static_cast<char>(code));
          } else {
            // The certificate schema is ASCII.  Rejecting non-ASCII keeps this
            // parser simple and avoids silently changing keys or node names.
            fail("non-ASCII JSON unicode escape is unsupported");
          }
          break;
        }
        default:
          fail("invalid JSON escape");
      }
    }
  }

  Json parse_number() {
    const std::size_t begin = position_;
    if (peek() == '-') {
      ++position_;
    }
    if (position_ >= input_.size() || input_[position_] < '0' ||
        input_[position_] > '9') {
      fail("invalid JSON number");
    }
    if (input_[position_] == '0') {
      ++position_;
    } else {
      while (position_ < input_.size() && input_[position_] >= '0' &&
             input_[position_] <= '9') {
        ++position_;
      }
    }
    if (position_ < input_.size() && input_[position_] == '.') {
      fail("non-integer JSON numbers are unsupported");
    }
    if (position_ < input_.size() &&
        (input_[position_] == 'e' || input_[position_] == 'E')) {
      fail("exponent JSON numbers are unsupported");
    }
    return Json::number_value(std::string(input_.substr(begin, position_ - begin)));
  }

  Json parse_array() {
    require('[');
    std::vector<Json> values;
    skip_space();
    if (peek() == ']') {
      ++position_;
      return Json::array_value(std::move(values));
    }
    while (true) {
      values.push_back(parse_value());
      skip_space();
      const char separator = take();
      if (separator == ']') {
        break;
      }
      if (separator != ',') {
        fail("expected comma in JSON array");
      }
    }
    return Json::array_value(std::move(values));
  }

  Json parse_object() {
    require('{');
    std::map<std::string, Json> values;
    skip_space();
    if (peek() == '}') {
      ++position_;
      return Json::object_value(std::move(values));
    }
    while (true) {
      skip_space();
      const std::string key = parse_string();
      skip_space();
      require(':');
      Json value = parse_value();
      if (values.count(key) != 0) {
        fail("duplicate JSON key: " + key);
      }
      values.emplace(key, std::move(value));
      skip_space();
      const char separator = take();
      if (separator == '}') {
        break;
      }
      if (separator != ',') {
        fail("expected comma in JSON object");
      }
    }
    return Json::object_value(std::move(values));
  }
};

void dump_json_string(std::ostream &output, std::string_view value) {
  output << '"';
  for (const char c : value) {
    switch (c) {
      case '"':
        output << "\\\"";
        break;
      case '\\':
        output << "\\\\";
        break;
      case '\b':
        output << "\\b";
        break;
      case '\f':
        output << "\\f";
        break;
      case '\n':
        output << "\\n";
        break;
      case '\r':
        output << "\\r";
        break;
      case '\t':
        output << "\\t";
        break;
      default:
        if (static_cast<unsigned char>(c) < 0x20) {
          output << "\\u" << std::hex << std::setw(4) << std::setfill('0')
                 << static_cast<int>(static_cast<unsigned char>(c))
                 << std::dec;
        } else {
          output << c;
        }
    }
  }
  output << '"';
}

void dump_json(std::ostream &output, const Json &value) {
  switch (value.type) {
    case Json::Type::Null:
      output << "null";
      return;
    case Json::Type::Boolean:
      output << (value.boolean ? "true" : "false");
      return;
    case Json::Type::Number:
      output << value.scalar;
      return;
    case Json::Type::String:
      dump_json_string(output, value.scalar);
      return;
    case Json::Type::Array:
      output << '[';
      for (std::size_t i = 0; i < value.array.size(); ++i) {
        if (i != 0) {
          output << ',';
        }
        dump_json(output, value.array[i]);
      }
      output << ']';
      return;
    case Json::Type::Object:
      output << '{';
      for (auto it = value.object.begin(); it != value.object.end(); ++it) {
        if (it != value.object.begin()) {
          output << ',';
        }
        dump_json_string(output, it->first);
        output << ':';
        dump_json(output, it->second);
      }
      output << '}';
      return;
  }
}

Json json_int(int value) {
  return Json::number_value(std::to_string(value));
}

Json json_uint64(std::uint64_t value) {
  return Json::number_value(std::to_string(value));
}

Json json_string(const CppInt &value) {
  return Json::string_value(value.str());
}

Json json_string_vector(const std::vector<std::string> &values) {
  std::vector<Json> result;
  result.reserve(values.size());
  for (const auto &value : values) {
    result.push_back(Json::string_value(value));
  }
  return Json::array_value(std::move(result));
}

struct Cell {
  int label = 0;
  std::vector<int> word;

  friend bool operator==(const Cell &left, const Cell &right) {
    return left.label == right.label && left.word == right.word;
  }
};

struct CellLess {
  bool operator()(const Cell &left, const Cell &right) const {
    if (left.label != right.label) {
      return left.label < right.label;
    }
    return left.word < right.word;
  }
};

Json cell_json(const Cell &cell) {
  std::vector<Json> word;
  word.reserve(cell.word.size());
  for (const int value : cell.word) {
    word.push_back(json_int(value));
  }
  return Json::object_value({
      {"label", json_int(cell.label)},
      {"word", Json::array_value(std::move(word))},
  });
}

struct Options {
  std::string certificate;
  std::string evidence_out = "stage1_run/stage1-evidence.json";
  std::string edits_out = "stage1_run/candidate-edits.json";
  std::string certificate_out = "stage1_run/c11-candidate.json";
  int jobs = 1;
  int max_rounds = 8;
  int max_k = 4;
  int job_node_budget = 5000;
  int max_jobs_per_node = 512;
  int max_root_evals_per_node = 160;
  int max_candidates_per_label = 128;
  int beam_width = 4;
  int retype_width = 4;
  int max_automorphisms = 32;
  bool disable_retyping = false;
  bool disable_automorphisms = false;
};

std::string require_value(const std::vector<std::string> &arguments,
                          std::size_t &index,
                          const std::string &flag) {
  if (index + 1 >= arguments.size()) {
    fail("missing value after " + flag);
  }
  return arguments[++index];
}

int parse_positive_int(const std::string &text, const std::string &label,
                       bool allow_zero = false) {
  try {
    std::size_t used = 0;
    const int value = std::stoi(text, &used);
    if (used != text.size() || (allow_zero ? value < 0 : value <= 0)) {
      fail(label + " is outside the allowed range");
    }
    return value;
  } catch (const std::exception &) {
    fail("invalid integer for " + label + ": " + text);
  }
}

Options parse_options(int argc, char **argv) {
  Options options;
  for (int i = 1; i < argc; ++i) {
    const std::string flag = argv[i];
    const std::vector<std::string> arguments(argv, argv + argc);
    std::size_t index = static_cast<std::size_t>(i);
    if (flag == "--certificate") {
      options.certificate = require_value(arguments, index, flag);
    } else if (flag == "--evidence-out") {
      options.evidence_out = require_value(arguments, index, flag);
    } else if (flag == "--edits-out") {
      options.edits_out = require_value(arguments, index, flag);
    } else if (flag == "--certificate-out") {
      options.certificate_out = require_value(arguments, index, flag);
    } else if (flag == "--jobs") {
      options.jobs = parse_positive_int(require_value(arguments, index, flag), "jobs");
    } else if (flag == "--max-rounds") {
      options.max_rounds =
          parse_positive_int(require_value(arguments, index, flag), "max-rounds",
                             true);
    } else if (flag == "--max-k") {
      options.max_k = parse_positive_int(require_value(arguments, index, flag),
                                         "max-k");
      if (options.max_k > 8) {
        fail("--max-k above 8 is intentionally unsupported");
      }
    } else if (flag == "--job-node-budget") {
      options.job_node_budget =
          parse_positive_int(require_value(arguments, index, flag),
                             "job-node-budget");
    } else if (flag == "--max-jobs-per-node") {
      options.max_jobs_per_node =
          parse_positive_int(require_value(arguments, index, flag),
                             "max-jobs-per-node");
    } else if (flag == "--max-root-evals-per-node") {
      options.max_root_evals_per_node =
          parse_positive_int(require_value(arguments, index, flag),
                             "max-root-evals-per-node");
    } else if (flag == "--max-candidates-per-label") {
      options.max_candidates_per_label =
          parse_positive_int(require_value(arguments, index, flag),
                             "max-candidates-per-label");
    } else if (flag == "--beam-width") {
      options.beam_width = parse_positive_int(
          require_value(arguments, index, flag), "beam-width");
    } else if (flag == "--retype-width") {
      options.retype_width = parse_positive_int(
          require_value(arguments, index, flag), "retype-width");
    } else if (flag == "--max-automorphisms") {
      options.max_automorphisms =
          parse_positive_int(require_value(arguments, index, flag),
                             "max-automorphisms");
    } else if (flag == "--disable-retyping") {
      options.disable_retyping = true;
    } else if (flag == "--disable-automorphisms") {
      options.disable_automorphisms = true;
    } else if (flag == "--help" || flag == "-h") {
      std::cout
          << "Usage: stage1_search --certificate FILE [options]\n"
          << "  --jobs N                     OpenMP workers (default 1)\n"
          << "  --max-rounds N               coordinate-ascent rounds\n"
          << "  --max-k N                    insertions per blocker set (<=8)\n"
          << "  --job-node-budget N          DFS nodes per exact-size local solve\n"
          << "  --max-jobs-per-node N        ranked blocker jobs retained\n"
          << "  --max-root-evals-per-node N  exact DAG reevaluations per node/round\n"
          << "  --max-candidates-per-label N candidate cap per output label\n"
          << "  --beam-width N               top child types used in probe words\n"
          << "  --retype-width N             safe twin retypings per coordinate\n"
          << "  --max-automorphisms N        sep-preserving transpositions\n"
          << "  --evidence-out FILE          coverage and budget JSON\n"
          << "  --edits-out FILE             compact deterministic edit JSON\n"
          << "  --certificate-out FILE       verifier-compatible candidate JSON\n"
          << "  --disable-retyping\n"
          << "  --disable-automorphisms\n";
      std::exit(0);
    } else {
      fail("unknown option: " + flag);
    }
    i = static_cast<int>(index);
  }
  if (options.certificate.empty()) {
    fail("--certificate is required");
  }
  return options;
}

struct ChildRef {
  bool is_base = false;
  int node_index = -1;
  std::string base_name;
};

struct Instance {
  int n = 0;
  int base_dimension = 0;
  int alphabet = 0;
  std::vector<std::vector<unsigned char>> sep;
  std::string root_name;
  int root_index = -1;
  std::vector<std::string> node_names;
  std::vector<std::string> table_names;
  std::vector<int> node_dimensions;
  std::vector<std::vector<ChildRef>> children;
  std::vector<std::vector<Cell>> initial_tables;
  std::unordered_map<std::string, int> node_index;
  std::map<std::string, std::vector<CppInt>> base_weights;
  std::vector<std::vector<int>> twin_classes;
  std::vector<std::vector<int>> automorphisms;
  Json certificate_json;
  CppInt declared_m;

  int row_count(int node) const {
    return node == root_index ? 1 : alphabet;
  }

  bool conflict(const Cell &left, const Cell &right) const {
    if (left.word.size() != right.word.size()) {
      fail("cannot compare cells with different arities");
    }
    if (left.label == right.label ||
        sep[left.label][right.label] != 0) {
      for (std::size_t coordinate = 0; coordinate < left.word.size();
           ++coordinate) {
        if (sep[left.word[coordinate]][right.word[coordinate]] != 0) {
          return false;
        }
      }
      return true;
    }
    return false;
  }

  bool valid_table(int node, const std::vector<Cell> &cells) const {
    const int rows = row_count(node);
    for (const Cell &cell : cells) {
      if (cell.label < 0 || cell.label >= rows ||
          cell.word.size() != children[node].size()) {
        return false;
      }
      for (const int entry : cell.word) {
        if (entry < 0 || entry >= alphabet) {
          return false;
        }
      }
      for (std::size_t coordinate = 0; coordinate < cell.word.size();
           ++coordinate) {
        const ChildRef &child = children[node][coordinate];
        if (child.is_base) {
          const auto found = base_weights.find(child.base_name);
          if (found == base_weights.end()) {
            return false;
          }
        }
      }
    }
    for (std::size_t i = 0; i < cells.size(); ++i) {
      for (std::size_t j = i + 1; j < cells.size(); ++j) {
        if (conflict(cells[i], cells[j])) {
          return false;
        }
      }
    }
    return true;
  }

  std::vector<CppInt> child_weights(const std::vector<std::vector<CppInt>> &rows,
                                    int node,
                                    int coordinate) const {
    const ChildRef &child = children[node][coordinate];
    if (!child.is_base) {
      return rows[child.node_index];
    }
    const auto found = base_weights.find(child.base_name);
    if (found == base_weights.end()) {
      fail("unknown base child");
    }
    return found->second;
  }

  CppInt cell_weight(const std::vector<std::vector<CppInt>> &weights,
                     int node,
                     const Cell &cell) const {
    CppInt result = 1;
    for (std::size_t coordinate = 0; coordinate < cell.word.size();
         ++coordinate) {
      const ChildRef &child = children[node][coordinate];
      const std::vector<CppInt> *row_weights = nullptr;
      if (child.is_base) {
        row_weights = &base_weights.at(child.base_name);
      } else {
        row_weights = &weights[child.node_index];
      }
      const int type = cell.word[coordinate];
      if (type < 0 || type >= static_cast<int>(row_weights->size())) {
        fail("cell coordinate is outside child row support");
      }
      result *= (*row_weights)[type];
    }
    return result;
  }
};

Instance load_instance(const std::string &path) {
  std::ifstream input(path, std::ios::binary);
  if (!input) {
    fail("cannot open certificate");
  }
  std::ostringstream buffer;
  buffer << input.rdbuf();
  const Json data = JsonParser(buffer.str()).parse();

  Instance instance;
  instance.certificate_json = data;
  instance.n = data.at("n").as_int("n");
  instance.base_dimension =
      data.at("base_dimension").as_int("base_dimension");
  if (instance.n <= 1 || instance.base_dimension <= 0) {
    fail("certificate n/base_dimension is invalid");
  }

  const Json &sep = data.at("sep");
  if (sep.type != Json::Type::Array || sep.array.empty()) {
    fail("sep must be a nonempty array");
  }
  instance.alphabet = static_cast<int>(sep.array.size());
  instance.sep.assign(instance.alphabet,
                      std::vector<unsigned char>(instance.alphabet, 0));
  for (int i = 0; i < instance.alphabet; ++i) {
    if (sep[i].type != Json::Type::Array ||
        static_cast<int>(sep[i].array.size()) != instance.alphabet) {
      fail("sep must be square");
    }
    for (int j = 0; j < instance.alphabet; ++j) {
      instance.sep[i][j] =
          sep[i][j].as_bool("sep entry") ? static_cast<unsigned char>(1) : 0;
    }
    if (instance.sep[i][i] != 0) {
      fail("sep must be irreflexive");
    }
  }
  for (int i = 0; i < instance.alphabet; ++i) {
    for (int j = 0; j < instance.alphabet; ++j) {
      if (instance.sep[i][j] != instance.sep[j][i]) {
        fail("sep must be symmetric");
      }
    }
  }

  const Json &bases = data.at("bases");
  if (bases.type != Json::Type::Object || bases.object.empty()) {
    fail("bases must be a nonempty object");
  }
  for (const auto &[name, families] : bases.object) {
    if (families.type != Json::Type::Array ||
        static_cast<int>(families.array.size()) != instance.alphabet) {
      fail("base family count does not match alphabet");
    }
    std::vector<CppInt> weights;
    weights.reserve(families.array.size());
    for (const Json &family : families.array) {
      if (family.type != Json::Type::Array) {
        fail("base family must be an array");
      }
      weights.emplace_back(static_cast<std::uint64_t>(family.array.size()));
    }
    instance.base_weights.emplace(name, std::move(weights));
  }

  const Json &nodes = data.at("nodes");
  if (nodes.type != Json::Type::Array || nodes.array.empty()) {
    fail("nodes must be a nonempty array");
  }
  instance.node_names.reserve(nodes.array.size());
  instance.table_names.reserve(nodes.array.size());
  std::vector<std::vector<std::string>> child_names;
  for (std::size_t i = 0; i < nodes.array.size(); ++i) {
    const Json &node = nodes[i];
    const std::string name = node.at("name").as_string("node name");
    const std::string table = node.at("table").as_string("node table");
    if (instance.node_index.count(name) != 0) {
      fail("duplicate node name");
    }
    instance.node_index.emplace(name, static_cast<int>(i));
    instance.node_names.push_back(name);
    instance.table_names.push_back(table);
    const Json &children = node.at("children");
    if (children.type != Json::Type::Array || children.array.empty()) {
      fail("node children must be nonempty");
    }
    std::vector<std::string> names;
    names.reserve(children.array.size());
    for (const Json &child : children.array) {
      names.push_back(child.as_string("node child"));
    }
    child_names.push_back(std::move(names));
  }
  instance.root_name = data.at("root").as_string("root");
  const auto root_found = instance.node_index.find(instance.root_name);
  if (root_found == instance.node_index.end()) {
    fail("root node is absent");
  }
  instance.root_index = root_found->second;

  instance.children.resize(nodes.array.size());
  for (std::size_t i = 0; i < child_names.size(); ++i) {
    for (const std::string &child_name : child_names[i]) {
      ChildRef ref;
      const auto node_found = instance.node_index.find(child_name);
      if (node_found != instance.node_index.end()) {
        if (node_found->second >= static_cast<int>(i)) {
          fail("nodes are not in topological order");
        }
        ref.node_index = node_found->second;
      } else {
        const auto base_found = instance.base_weights.find(child_name);
        if (base_found == instance.base_weights.end()) {
          fail("unknown child: " + child_name);
        }
        ref.is_base = true;
        ref.base_name = child_name;
      }
      instance.children[i].push_back(std::move(ref));
    }
  }

  std::set<std::string> unique_tables;
  for (const auto &table : instance.table_names) {
    if (!unique_tables.insert(table).second) {
      fail("shared table keys are unsupported");
    }
  }

  const Json &tables = data.at("tables");
  if (tables.type != Json::Type::Object) {
    fail("tables must be an object");
  }
  instance.initial_tables.resize(nodes.array.size());
  for (std::size_t i = 0; i < nodes.array.size(); ++i) {
    const Json &rows = tables.at(instance.table_names[i]);
    const int expected_rows = static_cast<int>(i) == instance.root_index
                                  ? 1
                                  : instance.alphabet;
    if (rows.type != Json::Type::Array ||
        static_cast<int>(rows.array.size()) != expected_rows) {
      fail("table row count mismatch at " + instance.node_names[i]);
    }
    std::vector<Cell> cells;
    for (int label = 0; label < expected_rows; ++label) {
      const Json &row = rows[static_cast<std::size_t>(label)];
      if (row.type != Json::Type::Array) {
        fail("table row must be an array");
      }
      for (const Json &word : row.array) {
        if (word.type != Json::Type::Array ||
            word.array.size() != instance.children[i].size()) {
          fail("cell arity mismatch at " + instance.node_names[i]);
        }
        Cell cell;
        cell.label = label;
        cell.word.reserve(word.array.size());
        for (const Json &entry : word.array) {
          const int value = entry.as_int("cell coordinate");
          if (value < 0 || value >= instance.alphabet) {
            fail("cell coordinate outside alphabet");
          }
          cell.word.push_back(value);
        }
        cells.push_back(std::move(cell));
      }
    }
    std::sort(cells.begin(), cells.end(), CellLess{});
    if (std::adjacent_find(cells.begin(), cells.end()) != cells.end()) {
      fail("duplicate cell at " + instance.node_names[i]);
    }
    if (!instance.valid_table(static_cast<int>(i), cells)) {
      fail("certificate table is not independent at " +
           instance.node_names[i]);
    }
    instance.initial_tables[i] = std::move(cells);
  }

  instance.node_dimensions.assign(nodes.array.size(), 0);
  for (std::size_t i = 0; i < nodes.array.size(); ++i) {
    int dimension = 0;
    for (const ChildRef &child : instance.children[i]) {
      dimension += child.is_base ? instance.base_dimension
                                 : instance.node_dimensions[child.node_index];
    }
    instance.node_dimensions[i] = dimension;
  }
  if (instance.node_dimensions[instance.root_index] !=
      data.at("dimension").as_int("dimension")) {
    fail("computed root dimension does not match certificate");
  }

  instance.declared_m = CppInt(data.at("M").as_string("M"));

  // False twins have equal full separation rows.  Swapping two such labels is
  // a sep automorphism, and swapping one coordinate for another member of a
  // twin class is a safe canonical cell retyping.
  std::map<std::vector<unsigned char>, std::vector<int>> signature_classes;
  for (int type = 0; type < instance.alphabet; ++type) {
    signature_classes[instance.sep[type]].push_back(type);
  }
  for (const auto &[signature, types] : signature_classes) {
    (void)signature;
    if (types.size() >= 2) {
      instance.twin_classes.push_back(types);
    }
  }
  int internal_count = 0;
  for (std::size_t i = 0; i < nodes.array.size(); ++i) {
    if (static_cast<int>(i) != instance.root_index) {
      ++internal_count;
    }
  }
  if (internal_count != 30) {
    fail("stage 1 requires exactly 30 non-root internal tables");
  }
  if (instance.root_index + 1 != static_cast<int>(nodes.array.size())) {
    fail("this stage-1 search expects the root at the end of topological order");
  }
  return instance;
}

std::vector<int> stable_separation_colors(const Instance &instance) {
  std::vector<int> colors(instance.alphabet, 0);
  for (int type = 0; type < instance.alphabet; ++type) {
    int degree = 0;
    for (int other = 0; other < instance.alphabet; ++other) {
      degree += instance.sep[type][other] != 0;
    }
    colors[type] = degree;
  }

  while (true) {
    std::vector<std::vector<int>> signatures(instance.alphabet);
    for (int type = 0; type < instance.alphabet; ++type) {
      std::vector<int> neighbor_colors;
      for (int other = 0; other < instance.alphabet; ++other) {
        if (instance.sep[type][other] != 0) {
          neighbor_colors.push_back(colors[other]);
        }
      }
      std::sort(neighbor_colors.begin(), neighbor_colors.end());
      signatures[type].reserve(neighbor_colors.size() + 1);
      signatures[type].push_back(colors[type]);
      signatures[type].insert(signatures[type].end(),
                              neighbor_colors.begin(), neighbor_colors.end());
    }
    std::map<std::vector<int>, int> ids;
    for (const auto &signature : signatures) {
      if (ids.count(signature) == 0) {
        const int next = static_cast<int>(ids.size());
        ids.emplace(signature, next);
      }
    }
    std::vector<int> next_colors(instance.alphabet);
    for (int type = 0; type < instance.alphabet; ++type) {
      next_colors[type] = ids.at(signatures[type]);
    }
    if (next_colors == colors) {
      return colors;
    }
    colors = std::move(next_colors);
  }
}

std::optional<std::vector<int>> find_color_preserving_automorphism(
    const Instance &instance,
    const std::vector<int> &colors,
    const std::vector<std::vector<int>> &color_classes,
    int source,
    int target) {
  std::vector<int> mapping(instance.alphabet, -1);
  std::vector<int> inverse(instance.alphabet, -1);
  mapping[source] = target;
  inverse[target] = source;

  std::function<bool()> visit = [&]() {
    int chosen_domain = -1;
    std::vector<int> chosen_candidates;
    for (int domain = 0; domain < instance.alphabet; ++domain) {
      if (mapping[domain] >= 0) {
        continue;
      }
      std::vector<int> candidates;
      for (const int image : color_classes[colors[domain]]) {
        if (inverse[image] >= 0) {
          continue;
        }
        bool compatible = true;
        for (int prior = 0; prior < instance.alphabet; ++prior) {
          if (mapping[prior] < 0) {
            continue;
          }
          if ((instance.sep[domain][prior] != 0) !=
              (instance.sep[image][mapping[prior]] != 0)) {
            compatible = false;
            break;
          }
        }
        if (compatible) {
          candidates.push_back(image);
        }
      }
      if (candidates.empty()) {
        return false;
      }
      if (chosen_domain < 0 ||
          candidates.size() < chosen_candidates.size()) {
        chosen_domain = domain;
        chosen_candidates = std::move(candidates);
        if (chosen_candidates.size() == 1) {
          break;
        }
      }
    }
    if (chosen_domain < 0) {
      return true;
    }
    for (const int image : chosen_candidates) {
      mapping[chosen_domain] = image;
      inverse[image] = chosen_domain;
      if (visit()) {
        return true;
      }
      mapping[chosen_domain] = -1;
      inverse[image] = -1;
    }
    return false;
  };

  if (!visit()) {
    return std::nullopt;
  }
  return mapping;
}

void compute_separation_automorphisms(Instance &instance, int limit) {
  instance.automorphisms.clear();
  if (limit <= 0) {
    return;
  }
  const std::vector<int> colors =
      stable_separation_colors(instance);
  std::map<int, std::vector<int>> grouped;
  for (int type = 0; type < instance.alphabet; ++type) {
    grouped[colors[type]].push_back(type);
  }
  std::vector<std::vector<int>> color_classes(instance.alphabet);
  for (const auto &[color, types] : grouped) {
    color_classes[color] = types;
  }

  std::set<std::vector<int>> seen;
  for (const auto &[color, types] : grouped) {
    (void)color;
    if (types.size() < 2) {
      continue;
    }
    const int source = types.front();
    for (const int target : types) {
      const auto mapping = find_color_preserving_automorphism(
          instance, colors, color_classes, source, target);
      if (!mapping.has_value()) {
        continue;
      }
      bool identity = true;
      for (int type = 0; type < instance.alphabet; ++type) {
        if ((*mapping)[type] != type) {
          identity = false;
          break;
        }
      }
      if (identity || !seen.insert(*mapping).second) {
        continue;
      }
      instance.automorphisms.push_back(*mapping);
      if (static_cast<int>(instance.automorphisms.size()) >= limit) {
        return;
      }
    }
  }

  // A false-twin transposition is a direct sep automorphism and is also a
  // cheap canonical one-coordinate retyping operation.
  for (const auto &types : instance.twin_classes) {
    for (std::size_t left = 0; left < types.size(); ++left) {
      for (std::size_t right = left + 1; right < types.size(); ++right) {
        std::vector<int> permutation(instance.alphabet);
        std::iota(permutation.begin(), permutation.end(), 0);
        std::swap(permutation[types[left]], permutation[types[right]]);
        if (seen.insert(permutation).second) {
          instance.automorphisms.push_back(std::move(permutation));
          if (static_cast<int>(instance.automorphisms.size()) >= limit) {
            return;
          }
        }
      }
    }
  }
}

struct Weights {
  std::vector<std::vector<CppInt>> rows;
};

Weights evaluate(const Instance &instance,
                 const std::vector<std::vector<Cell>> &tables,
                 int override_node = -1,
                 const std::vector<Cell> *override_table = nullptr) {
  Weights weights;
  weights.rows.resize(tables.size());
  for (std::size_t node = 0; node < tables.size(); ++node) {
    weights.rows[node].assign(instance.row_count(static_cast<int>(node)), 0);
    const std::vector<Cell> &cells =
        static_cast<int>(node) == override_node && override_table != nullptr
            ? *override_table
            : tables[node];
    for (const Cell &cell : cells) {
      weights.rows[node][cell.label] +=
          instance.cell_weight(weights.rows, static_cast<int>(node), cell);
    }
  }
  return weights;
}

CppInt root_weight(const Instance &instance, const Weights &weights) {
  const CppInt &value = weights.rows[instance.root_index][0];
  return value;
}

std::vector<std::vector<CppInt>> adjoints(
    const Instance &instance,
    const std::vector<std::vector<Cell>> &tables,
    const Weights &weights) {
  std::vector<std::vector<CppInt>> result(tables.size());
  for (std::size_t node = 0; node < tables.size(); ++node) {
    result[node].assign(instance.row_count(static_cast<int>(node)), 0);
  }
  result[instance.root_index][0] = 1;

  for (int node = static_cast<int>(tables.size()) - 1; node >= 0; --node) {
    for (const Cell &cell : tables[node]) {
      const CppInt &coefficient = result[node][cell.label];
      if (coefficient.is_zero()) {
        continue;
      }
      for (std::size_t coordinate = 0; coordinate < cell.word.size();
           ++coordinate) {
        CppInt derivative = 1;
        for (std::size_t other = 0; other < cell.word.size(); ++other) {
          if (other == coordinate) {
            continue;
          }
          const ChildRef &ref = instance.children[node][other];
          const CppInt *weight = nullptr;
          if (ref.is_base) {
            weight = &instance.base_weights.at(ref.base_name)
                          [cell.word[other]];
          } else {
            weight = &weights.rows[ref.node_index][cell.word[other]];
          }
          derivative *= *weight;
        }
        const ChildRef &ref = instance.children[node][coordinate];
        if (!ref.is_base) {
          result[ref.node_index][cell.word[coordinate]] +=
              coefficient * derivative;
        }
      }
    }
  }
  return result;
}

CppInt cell_sensitivity(const Instance &instance,
                        const Weights &weights,
                        const std::vector<std::vector<CppInt>> &adj,
                        int node,
                        const Cell &cell) {
  if (adj[node][cell.label].is_zero()) {
    return 0;
  }
  return instance.cell_weight(weights.rows, node, cell) * adj[node][cell.label];
}

struct Candidate {
  Cell cell;
  CppInt sensitivity;
  std::vector<int> blockers;
};

struct CandidatePool {
  std::vector<Cell> selected;
  std::vector<CppInt> selected_sensitivity;
  std::vector<Candidate> candidates;
  std::size_t raw_candidate_cells = 0;
  std::size_t capped_candidate_cells = 0;
  std::size_t rejected_over_two_blockers = 0;
  std::size_t safe_retype_candidates = 0;
  std::size_t automorphism_candidates = 0;
};

std::vector<int> ranked_types_by_weight(const std::vector<CppInt> &weights) {
  std::vector<int> types(weights.size());
  std::iota(types.begin(), types.end(), 0);
  std::sort(types.begin(), types.end(), [&](int left, int right) {
    if (weights[left] != weights[right]) {
      return weights[left] > weights[right];
    }
    return left < right;
  });
  return types;
}

std::vector<std::vector<int>> beam_words(
    const Instance &instance,
    int node,
    const Weights &weights,
    int width) {
  std::vector<std::vector<std::vector<int>>> options(instance.children[node].size());
  for (std::size_t coordinate = 0;
       coordinate < instance.children[node].size(); ++coordinate) {
    const ChildRef &child = instance.children[node][coordinate];
    const std::vector<CppInt> *child_rows = nullptr;
    if (child.is_base) {
      child_rows = &instance.base_weights.at(child.base_name);
    } else {
      child_rows = &weights.rows[child.node_index];
    }
    std::vector<int> ranked = ranked_types_by_weight(*child_rows);
    for (const int type : ranked) {
      if ((*child_rows)[type].is_zero()) {
        continue;
      }
      options[coordinate].push_back({type});
      if (static_cast<int>(options[coordinate].size()) >= width) {
        break;
      }
    }
    if (options[coordinate].empty()) {
      options[coordinate].push_back({ranked.front()});
    }
  }

  std::vector<std::vector<int>> result;
  std::vector<int> current(instance.children[node].size(), 0);
  std::function<void(int)> visit = [&](int coordinate) {
    if (coordinate == static_cast<int>(options.size())) {
      result.push_back(current);
      return;
    }
    for (const std::vector<int> &choice : options[coordinate]) {
      current[coordinate] = choice.front();
      visit(coordinate + 1);
    }
  };
  visit(0);
  std::sort(result.begin(), result.end());
  return result;
}

Cell permute_cell(const Cell &cell, const std::vector<int> &permutation) {
  Cell result;
  result.label = permutation[cell.label];
  result.word.reserve(cell.word.size());
  for (const int type : cell.word) {
    result.word.push_back(permutation[type]);
  }
  return result;
}

CandidatePool build_candidate_pool(const Instance &instance,
                                   const std::vector<std::vector<Cell>> &tables,
                                   const Weights &weights,
                                   const std::vector<std::vector<CppInt>> &adj,
                                   int node,
                                   const Options &options) {
  CandidatePool pool;
  pool.selected = tables[node];
  pool.selected_sensitivity.reserve(pool.selected.size());
  for (const Cell &cell : pool.selected) {
    pool.selected_sensitivity.push_back(
        cell_sensitivity(instance, weights, adj, node, cell));
  }
  const std::set<Cell, CellLess> selected_set(pool.selected.begin(),
                                             pool.selected.end());

  std::set<std::vector<int>> current_words;
  for (const Cell &cell : pool.selected) {
    current_words.insert(cell.word);
  }
  const auto beam = beam_words(instance, node, weights, options.beam_width);

  std::set<Cell, CellLess> raw;
  for (int label = 0; label < instance.row_count(node); ++label) {
    for (const auto &word : current_words) {
      raw.insert({label, word});
    }
    for (const auto &word : beam) {
      raw.insert({label, word});
    }
  }
  const std::size_t reuse_raw = raw.size();

  if (!options.disable_retyping) {
    for (const Cell &cell : pool.selected) {
      for (std::size_t coordinate = 0; coordinate < cell.word.size();
           ++coordinate) {
        const ChildRef &child = instance.children[node][coordinate];
        const std::vector<CppInt> *child_rows = nullptr;
        if (child.is_base) {
          child_rows = &instance.base_weights.at(child.base_name);
        } else {
          child_rows = &weights.rows[child.node_index];
        }
        const std::vector<int> ranked = ranked_types_by_weight(*child_rows);
        for (const auto &twin_class : instance.twin_classes) {
          if (std::find(twin_class.begin(), twin_class.end(),
                        cell.word[coordinate]) == twin_class.end()) {
            continue;
          }
          int added = 0;
          for (const int replacement : ranked) {
            if (std::find(twin_class.begin(), twin_class.end(), replacement) ==
                twin_class.end()) {
              continue;
            }
            if (replacement == cell.word[coordinate] ||
                (*child_rows)[replacement].is_zero()) {
              continue;
            }
            Cell candidate = cell;
            candidate.word[coordinate] = replacement;
            if (raw.insert(candidate).second) {
              ++pool.safe_retype_candidates;
            }
            if (++added >= options.retype_width) {
              break;
            }
          }
          break;
        }
      }
    }
  }

  if (!options.disable_automorphisms) {
    int used = 0;
    for (const std::vector<int> &permutation : instance.automorphisms) {
      if (used++ >= options.max_automorphisms) {
        break;
      }
      for (const Cell &cell : pool.selected) {
        if (raw.insert(permute_cell(cell, permutation)).second) {
          ++pool.automorphism_candidates;
        }
      }
    }
  }
  pool.raw_candidate_cells = raw.size();
  if (reuse_raw > pool.raw_candidate_cells) {
    fail("internal candidate accounting error");
  }

  std::vector<Cell> capped;
  for (int label = 0; label < instance.row_count(node); ++label) {
    std::vector<Cell> row_candidates;
    for (const Cell &cell : raw) {
      if (cell.label == label) {
        row_candidates.push_back(cell);
      }
    }
    std::vector<Cell> selected_row;
    for (const Cell &cell : pool.selected) {
      if (cell.label == label) {
        selected_row.push_back(cell);
      }
    }
    std::sort(row_candidates.begin(), row_candidates.end(),
              [&](const Cell &left, const Cell &right) {
                const CppInt left_score =
                    cell_sensitivity(instance, weights, adj, node, left);
                const CppInt right_score =
                    cell_sensitivity(instance, weights, adj, node, right);
                if (left_score != right_score) {
                  return left_score > right_score;
                }
                return CellLess{}(left, right);
              });
    for (const Cell &cell : selected_row) {
      capped.push_back(cell);
    }
    int remaining =
        std::max(0, options.max_candidates_per_label -
                        static_cast<int>(selected_row.size()));
    for (const Cell &cell : row_candidates) {
      if (remaining == 0) {
        break;
      }
      if (selected_set.count(cell) != 0) {
        continue;
      }
      capped.push_back(cell);
      --remaining;
    }
  }
  std::sort(capped.begin(), capped.end(), CellLess{});
  capped.erase(std::unique(capped.begin(), capped.end()), capped.end());
  pool.capped_candidate_cells = capped.size();

  #pragma omp parallel for schedule(dynamic, 16) num_threads(options.jobs)
  for (std::size_t index = 0; index < capped.size(); ++index) {
    const Cell &cell = capped[index];
    if (selected_set.count(cell) != 0) {
      continue;
    }
    Candidate candidate;
    candidate.cell = cell;
    candidate.sensitivity =
        cell_sensitivity(instance, weights, adj, node, candidate.cell);
    bool too_many = false;
    for (std::size_t blocker = 0; blocker < pool.selected.size(); ++blocker) {
      if (instance.conflict(candidate.cell, pool.selected[blocker])) {
        candidate.blockers.push_back(static_cast<int>(blocker));
        if (candidate.blockers.size() > 2) {
          too_many = true;
          break;
        }
      }
    }
    if (!too_many) {
      #pragma omp critical(stage1_candidate_append)
      pool.candidates.push_back(std::move(candidate));
    }
  }

  // The critical-section append order is not deterministic.  Restore a total
  // order before constructing blocker jobs.
  std::sort(pool.candidates.begin(), pool.candidates.end(),
            [](const Candidate &left, const Candidate &right) {
              return CellLess{}(left.cell, right.cell);
            });

  std::size_t over_two = 0;
  for (const Cell &cell : capped) {
    if (selected_set.count(cell) != 0) {
      continue;
    }
    int conflicts = 0;
    for (const Cell &selected : pool.selected) {
      if (instance.conflict(cell, selected) && ++conflicts > 2) {
        break;
      }
    }
    if (conflicts > 2) {
      ++over_two;
    }
  }
  pool.rejected_over_two_blockers = over_two;
  return pool;
}

struct Job {
  int first_blocker = -1;
  int second_blocker = -1;
  std::vector<int> candidate_indices;
  CppInt removed_score;
  CppInt ranked_upper_score;
};

CppInt sum_candidate_scores(const CandidatePool &pool,
                            const std::vector<int> &indices,
                            std::size_t limit = std::numeric_limits<std::size_t>::max()) {
  CppInt total = 0;
  for (std::size_t i = 0; i < indices.size() && i < limit; ++i) {
    total += pool.candidates[indices[i]].sensitivity;
  }
  return total;
}

CppInt saturating_difference(const CppInt &left, const CppInt &right) {
  return left >= right ? left - right : CppInt(0);
}

std::vector<Job> build_jobs(const CandidatePool &pool,
                            const Options &options,
                            std::size_t &active_jobs,
                            std::size_t &selected_pair_count) {
  std::vector<int> zero_blocker;
  std::map<int, std::vector<int>> one_blocker;
  std::map<std::pair<int, int>, std::vector<int>> two_blocker;
  for (std::size_t index = 0; index < pool.candidates.size(); ++index) {
    const auto &blockers = pool.candidates[index].blockers;
    if (blockers.empty()) {
      zero_blocker.push_back(static_cast<int>(index));
    } else if (blockers.size() == 1) {
      one_blocker[blockers[0]].push_back(static_cast<int>(index));
    } else if (blockers.size() == 2) {
      two_blocker[{blockers[0], blockers[1]}].push_back(
          static_cast<int>(index));
    }
  }

  auto rank_candidates = [&](Job &job) {
    std::sort(job.candidate_indices.begin(), job.candidate_indices.end(),
              [&](int left, int right) {
                if (pool.candidates[left].sensitivity !=
                    pool.candidates[right].sensitivity) {
                  return pool.candidates[left].sensitivity >
                         pool.candidates[right].sensitivity;
                }
                return CellLess{}(pool.candidates[left].cell,
                                  pool.candidates[right].cell);
              });
  };

  std::vector<Job> jobs;
  if (!zero_blocker.empty()) {
    Job job;
    job.candidate_indices = zero_blocker;
    rank_candidates(job);
    job.ranked_upper_score =
        sum_candidate_scores(pool, job.candidate_indices, options.max_k);
    jobs.push_back(std::move(job));
  }
  for (const auto &[blocker, candidates] : one_blocker) {
    Job job;
    job.first_blocker = blocker;
    job.candidate_indices = zero_blocker;
    job.candidate_indices.insert(job.candidate_indices.end(),
                                 candidates.begin(), candidates.end());
    rank_candidates(job);
    job.removed_score = pool.selected_sensitivity[blocker];
    job.ranked_upper_score = saturating_difference(
        sum_candidate_scores(pool, job.candidate_indices, options.max_k),
        job.removed_score);
    jobs.push_back(std::move(job));
  }
  for (const auto &[blockers, candidates] : two_blocker) {
    Job job;
    job.first_blocker = blockers.first;
    job.second_blocker = blockers.second;
    job.candidate_indices = zero_blocker;
    const auto first = one_blocker.find(job.first_blocker);
    if (first != one_blocker.end()) {
      job.candidate_indices.insert(job.candidate_indices.end(),
                                   first->second.begin(), first->second.end());
    }
    const auto second = one_blocker.find(job.second_blocker);
    if (second != one_blocker.end()) {
      job.candidate_indices.insert(job.candidate_indices.end(),
                                   second->second.begin(), second->second.end());
    }
    job.candidate_indices.insert(job.candidate_indices.end(),
                                 candidates.begin(), candidates.end());
    rank_candidates(job);
    job.removed_score = pool.selected_sensitivity[job.first_blocker] +
                        pool.selected_sensitivity[job.second_blocker];
    job.ranked_upper_score = saturating_difference(
        sum_candidate_scores(pool, job.candidate_indices, options.max_k),
        job.removed_score);
    jobs.push_back(std::move(job));
  }

  active_jobs = jobs.size();
  const std::uint64_t selected_count = pool.selected.size();
  selected_pair_count = static_cast<std::size_t>(
      selected_count * (selected_count - 1) / 2);

  std::sort(jobs.begin(), jobs.end(), [](const Job &left, const Job &right) {
    if (left.ranked_upper_score != right.ranked_upper_score) {
      return left.ranked_upper_score > right.ranked_upper_score;
    }
    if (left.first_blocker != right.first_blocker) {
      return left.first_blocker < right.first_blocker;
    }
    return left.second_blocker < right.second_blocker;
  });
  if (static_cast<int>(jobs.size()) > options.max_jobs_per_node) {
    jobs.resize(options.max_jobs_per_node);
  }
  return jobs;
}

struct LocalSolution {
  int target_size = 0;
  std::vector<int> candidate_indices;
  CppInt insertion_score;
  std::uint64_t nodes = 0;
  bool found = false;
  bool budget_hit = false;
};

LocalSolution solve_exact_k(const Instance &instance,
                            const CandidatePool &pool,
                            const Job &job,
                            int target_size,
                            int node_budget) {
  LocalSolution result;
  result.target_size = target_size;
  if (target_size <= 0 ||
      target_size > static_cast<int>(job.candidate_indices.size())) {
    return result;
  }

  const int count = static_cast<int>(job.candidate_indices.size());
  std::vector<CppInt> scores;
  scores.reserve(count);
  for (const int index : job.candidate_indices) {
    scores.push_back(pool.candidates[index].sensitivity);
  }
  std::vector<CppInt> prefix(count + 1, 0);
  for (int i = 0; i < count; ++i) {
    prefix[i + 1] = prefix[i] + scores[i];
  }

  bool have_best = false;
  CppInt best_score = 0;
  std::vector<int> best;
  std::vector<int> chosen;
  std::uint64_t nodes = 0;
  bool budget_hit = false;

  std::function<void(int, const CppInt &)> visit =
      [&](int position, const CppInt &current_score) {
        if (nodes >= static_cast<std::uint64_t>(node_budget)) {
          budget_hit = true;
          return;
        }
        ++nodes;
        const int need = target_size - static_cast<int>(chosen.size());
        if (need == 0) {
          if (!have_best || current_score > best_score) {
            have_best = true;
            best_score = current_score;
            best = chosen;
          }
          return;
        }
        if (position >= count || count - position < need) {
          return;
        }
        if (have_best) {
          const std::size_t end =
              std::min<std::size_t>(count, position + need);
          const CppInt upper = current_score + (prefix[end] - prefix[position]);
          if (upper <= best_score) {
            return;
          }
        }

        const int candidate_index = job.candidate_indices[position];
        const Cell &candidate_cell = pool.candidates[candidate_index].cell;
        bool compatible = true;
        for (const int chosen_index : chosen) {
          if (instance.conflict(candidate_cell,
                                pool.candidates[chosen_index].cell)) {
            compatible = false;
            break;
          }
        }
        if (compatible) {
          chosen.push_back(candidate_index);
          visit(position + 1, current_score + scores[position]);
          chosen.pop_back();
          if (budget_hit) {
            return;
          }
        }
        visit(position + 1, current_score);
      };
  visit(0, 0);

  result.candidate_indices = std::move(best);
  result.insertion_score = best_score;
  result.nodes = nodes;
  result.found = have_best;
  result.budget_hit = budget_hit;
  return result;
}

struct Proposal {
  int node = -1;
  std::vector<int> removed_indices;
  std::vector<Cell> added;
  std::vector<Cell> replacement;
  CppInt predicted_gain = 0;
  CppInt root_m = 0;
  bool is_automorphism_twist = false;
};

std::string proposal_key(const Proposal &proposal) {
  std::ostringstream output;
  output << proposal.node << '|';
  for (const int removed : proposal.removed_indices) {
    output << removed << ',';
  }
  output << '|';
  for (const Cell &cell : proposal.added) {
    output << cell.label << ':';
    for (const int value : cell.word) {
      output << value << '.';
    }
    output << ';';
  }
  return output.str();
}

std::vector<Cell> replace_table(const std::vector<Cell> &table,
                                const std::vector<int> &removed,
                                const std::vector<Cell> &added) {
  std::vector<Cell> replacement = table;
  std::vector<int> descending = removed;
  std::sort(descending.begin(), descending.end(), std::greater<int>());
  for (const int index : descending) {
    if (index < 0 || index >= static_cast<int>(replacement.size())) {
      fail("proposal removed index out of range");
    }
    replacement.erase(replacement.begin() + index);
  }
  replacement.insert(replacement.end(), added.begin(), added.end());
  std::sort(replacement.begin(), replacement.end(), CellLess{});
  return replacement;
}

bool proposal_less(const Proposal &left, const Proposal &right) {
  if (left.predicted_gain != right.predicted_gain) {
    return left.predicted_gain > right.predicted_gain;
  }
  if (left.removed_indices.size() != right.removed_indices.size()) {
    return left.removed_indices.size() < right.removed_indices.size();
  }
  if (left.added.size() != right.added.size()) {
    return left.added.size() < right.added.size();
  }
  return proposal_key(left) < proposal_key(right);
}

struct NodeEvidence {
  std::string node_name;
  int dimension = 0;
  std::size_t selected_cells = 0;
  std::size_t raw_candidate_cells = 0;
  std::size_t capped_candidate_cells = 0;
  std::size_t eligible_candidates = 0;
  std::size_t rejected_over_two_blockers = 0;
  std::size_t safe_retype_candidates = 0;
  std::size_t automorphism_candidates = 0;
  std::size_t active_blocker_jobs = 0;
  std::size_t selected_pair_count = 0;
  std::size_t processed_blocker_jobs = 0;
  std::size_t skipped_blocker_jobs = 0;
  std::uint64_t local_nodes = 0;
  std::size_t local_budget_hits = 0;
  std::size_t local_solutions = 0;
  std::size_t proposals = 0;
  std::size_t root_reevaluations = 0;
  std::size_t automorphism_twists = 0;
  std::size_t accepted_edits = 0;
  bool covered = false;
};

struct NodeSearchResult {
  NodeEvidence evidence;
  std::optional<Proposal> best;
};

std::vector<int> category_key(int removed, int added) {
  return {removed, added};
}

std::vector<Proposal> select_proposals(std::vector<Proposal> proposals,
                                       int max_root_evals) {
  std::map<std::string, Proposal> unique;
  for (Proposal &proposal : proposals) {
    unique.emplace(proposal_key(proposal), std::move(proposal));
  }
  proposals.clear();
  for (auto &[key, proposal] : unique) {
    (void)key;
    proposals.push_back(std::move(proposal));
  }
  std::sort(proposals.begin(), proposals.end(), proposal_less);
  if (static_cast<int>(proposals.size()) <= max_root_evals) {
    return proposals;
  }

  std::map<std::pair<int, int>, std::vector<int>> categories;
  for (std::size_t index = 0; index < proposals.size(); ++index) {
    categories[{static_cast<int>(proposals[index].removed_indices.size()),
                static_cast<int>(proposals[index].added.size())}]
        .push_back(static_cast<int>(index));
  }
  std::vector<int> selected;
  std::set<int> selected_set;
  for (const auto &[category, indices] : categories) {
    (void)category;
    if (static_cast<int>(selected.size()) >= max_root_evals) {
      break;
    }
    selected.push_back(indices.front());
    selected_set.insert(indices.front());
  }
  for (std::size_t index = 0;
       index < proposals.size() &&
       static_cast<int>(selected.size()) < max_root_evals;
       ++index) {
    if (selected_set.insert(static_cast<int>(index)).second) {
      selected.push_back(static_cast<int>(index));
    }
  }
  std::sort(selected.begin(), selected.end());
  std::vector<Proposal> result;
  result.reserve(selected.size());
  for (const int index : selected) {
    result.push_back(std::move(proposals[index]));
  }
  return result;
}

NodeSearchResult search_node(const Instance &instance,
                             const std::vector<std::vector<Cell>> &tables,
                             const Weights &weights,
                             const std::vector<std::vector<CppInt>> &adj,
                             int node,
                             const CppInt &current_root,
                             const Options &options) {
  NodeSearchResult search_result;
  CandidatePool pool =
      build_candidate_pool(instance, tables, weights, adj, node, options);

  NodeEvidence &evidence = search_result.evidence;
  evidence.node_name = instance.node_names[node];
  evidence.dimension = instance.node_dimensions[node];
  evidence.selected_cells = pool.selected.size();
  evidence.raw_candidate_cells = pool.raw_candidate_cells;
  evidence.capped_candidate_cells = pool.capped_candidate_cells;
  evidence.eligible_candidates = pool.candidates.size();
  evidence.rejected_over_two_blockers = pool.rejected_over_two_blockers;
  evidence.safe_retype_candidates = pool.safe_retype_candidates;
  evidence.automorphism_candidates = pool.automorphism_candidates;
  evidence.covered = true;

  std::size_t active_jobs = 0;
  std::vector<Job> jobs =
      build_jobs(pool, options, active_jobs, evidence.selected_pair_count);
  evidence.active_blocker_jobs = active_jobs;
  evidence.processed_blocker_jobs = jobs.size();
  evidence.skipped_blocker_jobs =
      active_jobs > jobs.size() ? active_jobs - jobs.size() : 0;

  std::vector<std::vector<LocalSolution>> job_solutions(jobs.size());
  #pragma omp parallel for schedule(dynamic, 1) num_threads(options.jobs)
  for (std::size_t job_index = 0; job_index < jobs.size(); ++job_index) {
    std::vector<LocalSolution> solutions;
    solutions.reserve(options.max_k);
    for (int target = 1; target <= options.max_k; ++target) {
      LocalSolution solution =
          solve_exact_k(instance, pool, jobs[job_index], target,
                        options.job_node_budget);
      if (solution.found) {
        solutions.push_back(std::move(solution));
      } else if (solution.budget_hit) {
        solutions.push_back(std::move(solution));
      }
    }
    job_solutions[job_index] = std::move(solutions);
  }

  std::vector<Proposal> proposals;
  for (std::size_t job_index = 0; job_index < jobs.size(); ++job_index) {
    const Job &job = jobs[job_index];
    for (const LocalSolution &solution : job_solutions[job_index]) {
      evidence.local_nodes += solution.nodes;
      if (solution.budget_hit) {
        ++evidence.local_budget_hits;
      }
      if (!solution.found) {
        continue;
      }
      ++evidence.local_solutions;

      std::vector<int> removed;
      for (const int candidate_index : solution.candidate_indices) {
        for (const int blocker : pool.candidates[candidate_index].blockers) {
          removed.push_back(blocker);
        }
      }
      std::sort(removed.begin(), removed.end());
      removed.erase(std::unique(removed.begin(), removed.end()), removed.end());
      if (removed.size() > 2) {
        fail("local solution has more than two blockers");
      }

      Proposal proposal;
      proposal.node = node;
      proposal.removed_indices = std::move(removed);
      for (const int candidate_index : solution.candidate_indices) {
        proposal.added.push_back(pool.candidates[candidate_index].cell);
      }
      std::sort(proposal.added.begin(), proposal.added.end(), CellLess{});
      proposal.replacement = replace_table(pool.selected,
                                           proposal.removed_indices,
                                           proposal.added);
      if (!instance.valid_table(node, proposal.replacement)) {
        fail("internal error: generated replacement table is dependent");
      }
      CppInt removed_score = 0;
      for (const int blocker : proposal.removed_indices) {
        removed_score += pool.selected_sensitivity[blocker];
      }
      proposal.predicted_gain =
          saturating_difference(solution.insertion_score, removed_score);
      proposals.push_back(std::move(proposal));
    }
  }

  // Whole-table sep-preserving permutations are mathematically safe by the
  // definition of the certificate separation matrix.
  if (!options.disable_automorphisms) {
    const int twists =
        std::min<int>(options.max_automorphisms, instance.automorphisms.size());
    for (int index = 0; index < twists; ++index) {
      Proposal proposal;
      proposal.node = node;
      proposal.is_automorphism_twist = true;
      proposal.removed_indices.reserve(pool.selected.size());
      for (std::size_t cell = 0; cell < pool.selected.size(); ++cell) {
        proposal.removed_indices.push_back(static_cast<int>(cell));
        proposal.added.push_back(
            permute_cell(pool.selected[cell], instance.automorphisms[index]));
      }
      std::sort(proposal.added.begin(), proposal.added.end(), CellLess{});
      proposal.replacement =
          replace_table(pool.selected, proposal.removed_indices, proposal.added);
      if (!instance.valid_table(node, proposal.replacement)) {
        fail("separation automorphism produced a dependent table");
      }
      proposals.push_back(std::move(proposal));
    }
  }

  evidence.proposals = proposals.size();
  proposals = select_proposals(std::move(proposals),
                               options.max_root_evals_per_node);
  evidence.root_reevaluations = proposals.size();

  std::vector<CppInt> proposal_roots(proposals.size(), 0);
  #pragma omp parallel for schedule(dynamic, 1) num_threads(options.jobs)
  for (std::size_t index = 0; index < proposals.size(); ++index) {
    const Proposal &proposal = proposals[index];
    const Weights evaluated =
        evaluate(instance, tables, proposal.node, &proposal.replacement);
    proposal_roots[index] = root_weight(instance, evaluated);
  }

  std::optional<Proposal> best;
  for (std::size_t index = 0; index < proposals.size(); ++index) {
    Proposal proposal = proposals[index];
    proposal.root_m = proposal_roots[index];
    if (proposal.is_automorphism_twist) {
      ++evidence.automorphism_twists;
    }
    if (proposal.root_m <= current_root) {
      continue;
    }
    if (!best.has_value() || proposal.root_m > best->root_m ||
        (proposal.root_m == best->root_m &&
         proposal_less(proposal, *best))) {
      best = std::move(proposal);
    }
  }
  search_result.best = std::move(best);
  return search_result;
}

struct EditRecord {
  int round = 0;
  std::string node_name;
  std::vector<Cell> removed;
  std::vector<Cell> added;
  CppInt before = 0;
  CppInt after = 0;
  CppInt exact_gain = 0;
  CppInt predicted_gain = 0;
  bool automorphism_twist = false;
};

void ensure_parent_directory(const std::string &path) {
  const std::filesystem::path file(path);
  if (file.has_parent_path()) {
    std::filesystem::create_directories(file.parent_path());
  }
}

void write_text(const std::string &path, const std::string &text) {
  ensure_parent_directory(path);
  std::ofstream output(path, std::ios::binary);
  if (!output) {
    fail("cannot open output file");
  }
  output << text;
}

Json words_json(const std::vector<Cell> &cells) {
  std::vector<Json> result;
  result.reserve(cells.size());
  for (const Cell &cell : cells) {
    result.push_back(cell_json(cell));
  }
  return Json::array_value(std::move(result));
}

void write_candidate_certificate(
    const Instance &instance,
    const std::vector<std::vector<Cell>> &tables,
    const CppInt &root_m,
    const std::string &path) {
  Json output = instance.certificate_json;
  std::map<std::string, Json> table_object;
  for (std::size_t node = 0; node < tables.size(); ++node) {
    std::vector<Json> rows;
    rows.resize(instance.row_count(static_cast<int>(node)));
    for (int label = 0; label < instance.row_count(static_cast<int>(node));
         ++label) {
      std::vector<Json> words;
      for (const Cell &cell : tables[node]) {
        if (cell.label != label) {
          continue;
        }
        std::vector<Json> word;
        word.reserve(cell.word.size());
        for (const int entry : cell.word) {
          word.push_back(json_int(entry));
        }
        words.push_back(Json::array_value(std::move(word)));
      }
      rows[label] = Json::array_value(std::move(words));
    }
    table_object[instance.table_names[node]] =
        Json::array_value(std::move(rows));
  }
  output.object["tables"] = Json::object_value(std::move(table_object));
  output.object["M"] = Json::string_value(root_m.str());
  std::ostringstream serialized;
  dump_json(serialized, output);
  serialized << '\n';
  write_text(path, serialized.str());
}

Json budgets_json(const Options &options) {
  return Json::object_value({
      {"max_rounds", json_int(options.max_rounds)},
      {"max_k", json_int(options.max_k)},
      {"job_node_budget_per_size", json_int(options.job_node_budget)},
      {"max_blocker_jobs_per_node_round",
       json_int(options.max_jobs_per_node)},
      {"max_root_reevaluations_per_node_round",
       json_int(options.max_root_evals_per_node)},
      {"max_candidates_per_output_label",
       json_int(options.max_candidates_per_label)},
      {"beam_width", json_int(options.beam_width)},
      {"retype_width", json_int(options.retype_width)},
      {"max_automorphisms", json_int(options.max_automorphisms)},
  });
}

Json node_evidence_json(const NodeEvidence &evidence) {
  return Json::object_value({
      {"node", Json::string_value(evidence.node_name)},
      {"dimension", json_int(evidence.dimension)},
      {"covered", Json::boolean_value(evidence.covered)},
      {"selected_cells", json_uint64(evidence.selected_cells)},
      {"raw_candidate_cells", json_uint64(evidence.raw_candidate_cells)},
      {"capped_candidate_cells", json_uint64(evidence.capped_candidate_cells)},
      {"eligible_one_two_blocker_candidates",
       json_uint64(evidence.eligible_candidates)},
      {"rejected_over_two_blockers",
       json_uint64(evidence.rejected_over_two_blockers)},
      {"safe_retype_candidates", json_uint64(evidence.safe_retype_candidates)},
      {"automorphism_candidates",
       json_uint64(evidence.automorphism_candidates)},
      {"selected_pair_count", json_uint64(evidence.selected_pair_count)},
      {"active_blocker_jobs", json_uint64(evidence.active_blocker_jobs)},
      {"processed_blocker_jobs", json_uint64(evidence.processed_blocker_jobs)},
      {"skipped_blocker_jobs", json_uint64(evidence.skipped_blocker_jobs)},
      {"local_search_nodes", json_uint64(evidence.local_nodes)},
      {"local_budget_hits", json_uint64(evidence.local_budget_hits)},
      {"local_solutions", json_uint64(evidence.local_solutions)},
      {"proposals", json_uint64(evidence.proposals)},
      {"exact_root_reevaluations", json_uint64(evidence.root_reevaluations)},
      {"automorphism_twists", json_uint64(evidence.automorphism_twists)},
      {"accepted_edits", json_uint64(evidence.accepted_edits)},
  });
}

Json edit_json(const EditRecord &edit) {
  return Json::object_value({
      {"round", json_int(edit.round)},
      {"node", Json::string_value(edit.node_name)},
      {"removed", words_json(edit.removed)},
      {"added", words_json(edit.added)},
      {"root_before", json_string(edit.before)},
      {"root_after", json_string(edit.after)},
      {"exact_gain", json_string(edit.exact_gain)},
      {"sensitivity_predicted_gain", json_string(edit.predicted_gain)},
      {"automorphism_twist", Json::boolean_value(edit.automorphism_twist)},
  });
}

void write_evidence(
    const Instance &instance,
    const Options &options,
    const CppInt &initial_root,
    const CppInt &final_root,
    const std::vector<EditRecord> &edits,
    const std::vector<NodeEvidence> &evidence,
    std::size_t rounds,
    std::uint64_t total_local_nodes,
    std::uint64_t total_root_reevaluations,
    std::uint64_t total_local_budget_hits,
    const std::string &path) {
  std::vector<Json> coverage;
  coverage.reserve(evidence.size());
  for (const NodeEvidence &node : evidence) {
    coverage.push_back(node_evidence_json(node));
  }
  std::vector<Json> edit_values;
  edit_values.reserve(edits.size());
  for (const EditRecord &edit : edits) {
    edit_values.push_back(edit_json(edit));
  }
  std::size_t covered = 0;
  for (const NodeEvidence &node : evidence) {
    covered += node.covered ? 1 : 0;
  }
  Json root = Json::object_value({
      {"tool", Json::string_value("stage1_cpp_mwis_coordinate_ascent")},
      {"certificate_n", json_int(instance.n)},
      {"certificate_alphabet", json_int(instance.alphabet)},
      {"internal_nodes", json_int(static_cast<int>(evidence.size()))},
      {"covered_nodes", json_uint64(covered)},
      {"rounds_attempted", json_uint64(rounds)},
      {"initial_root", json_string(initial_root)},
      {"final_root", json_string(final_root)},
      {"declared_certificate_root", json_string(instance.declared_m)},
      {"initial_matches_declared",
       Json::boolean_value(initial_root == instance.declared_m)},
      {"strict_gain", Json::boolean_value(final_root > initial_root)},
      {"exact_gain",
       json_string(final_root >= initial_root ? final_root - initial_root
                                             : CppInt(0))},
      {"total_local_search_nodes", json_uint64(total_local_nodes)},
      {"total_exact_root_reevaluations",
       json_uint64(total_root_reevaluations)},
      {"total_local_budget_hits", json_uint64(total_local_budget_hits)},
      {"separation_automorphisms_available",
       json_int(static_cast<int>(instance.automorphisms.size()))},
      {"twin_classes", json_int(static_cast<int>(instance.twin_classes.size()))},
      {"budget", budgets_json(options)},
      {"limits",
       json_string_vector({
           "Exact root counts are recomputed for every accepted edit.",
           "Candidate cells are bounded per output label.",
           "Only cells with zero, one, or two blocker cells enter jobs.",
           "Blocker jobs are ranked and may be truncated.",
           "Each exact-size local MWIS DFS has a deterministic node budget.",
           "Exact root arm evaluation is applied to the highest-ranked proposal set.",
       })},
      {"coverage", Json::array_value(std::move(coverage))},
      {"edits", Json::array_value(std::move(edit_values))},
  });
  std::ostringstream serialized;
  dump_json(serialized, root);
  serialized << '\n';
  write_text(path, serialized.str());
}

void write_compact_edits(const Instance &instance,
                         const CppInt &initial_root,
                         const CppInt &final_root,
                         const std::vector<EditRecord> &edits,
                         const std::string &path) {
  std::vector<Json> values;
  values.reserve(edits.size());
  for (const EditRecord &edit : edits) {
    values.push_back(edit_json(edit));
  }
  Json root = Json::object_value({
      {"schema", Json::string_value("shannon-stage1-compact-edits-v1")},
      {"initial_root", json_string(initial_root)},
      {"final_root", json_string(final_root)},
      {"strict_gain", Json::boolean_value(final_root > initial_root)},
      {"edit_count", json_int(static_cast<int>(edits.size()))},
      {"root_node", Json::string_value(instance.root_name)},
      {"edits", Json::array_value(std::move(values))},
  });
  std::ostringstream serialized;
  dump_json(serialized, root);
  serialized << '\n';
  write_text(path, serialized.str());
}

int run(Options options) {
  if (options.jobs > 128) {
    fail("--jobs above 128 is unreasonable for this search");
  }
  omp_set_dynamic(0);
  omp_set_num_threads(options.jobs);

  Instance instance = load_instance(options.certificate);
  compute_separation_automorphisms(instance, options.max_automorphisms);
  std::vector<std::vector<Cell>> tables = instance.initial_tables;
  for (std::size_t node = 0; node < tables.size(); ++node) {
    if (!instance.valid_table(static_cast<int>(node), tables[node])) {
      fail("initial table failed independence check");
    }
  }

  const Weights initial_weights = evaluate(instance, tables);
  const CppInt initial_root = root_weight(instance, initial_weights);
  if (initial_root != instance.declared_m) {
    fail("computed initial root does not equal certificate M");
  }

  std::vector<int> internal_nodes;
  for (int node = 0; node < static_cast<int>(tables.size()); ++node) {
    if (node != instance.root_index) {
      internal_nodes.push_back(node);
    }
  }
  if (internal_nodes.size() != 30) {
    fail("expected 30 internal nodes");
  }

  std::vector<NodeEvidence> evidence(tables.size());
  std::vector<EditRecord> edits;
  std::uint64_t total_local_nodes = 0;
  std::uint64_t total_root_reevaluations = 0;
  std::uint64_t total_local_budget_hits = 0;
  std::size_t rounds_attempted = 0;
  CppInt current_root = initial_root;

  std::cout << "tool stage1_cpp_mwis_coordinate_ascent\n";
  std::cout << "threads " << options.jobs << "\n";
  std::cout << "automorphisms " << instance.automorphisms.size() << "\n";
  std::cout << "internal_nodes " << internal_nodes.size() << "\n";
  std::cout << "initial_root " << initial_root << "\n";
  std::cout << "max_k " << options.max_k << "\n";
  std::cout << "job_node_budget_per_size " << options.job_node_budget << "\n";

  std::set<int> covered_nodes;
  for (int round = 1; round <= options.max_rounds; ++round) {
    ++rounds_attempted;
    const Weights weights = evaluate(instance, tables);
    const CppInt round_root = root_weight(instance, weights);
    if (round_root != current_root) {
      fail("root drift before coordinate-ascent round");
    }
    const std::vector<std::vector<CppInt>> adj =
        adjoints(instance, tables, weights);

    std::optional<Proposal> global_best;
    int global_best_node = -1;
    for (const int node : internal_nodes) {
      NodeSearchResult result =
          search_node(instance, tables, weights, adj, node, current_root,
                      options);
      NodeEvidence &stored = evidence[node];
      const bool had_coverage = stored.covered;
      const std::size_t accepted = stored.accepted_edits;
      stored = std::move(result.evidence);
      stored.covered = true;
      stored.accepted_edits = accepted;
      if (had_coverage) {
        // Preserve only cumulative counters that span rounds.
        stored.accepted_edits = accepted;
      }
      covered_nodes.insert(node);
      total_local_nodes += stored.local_nodes;
      total_root_reevaluations += stored.root_reevaluations;
      total_local_budget_hits += stored.local_budget_hits;
      std::cout << "node_round " << round << " " << stored.node_name
                << " cells " << stored.selected_cells
                << " eligible " << stored.eligible_candidates
                << " jobs " << stored.processed_blocker_jobs << "/"
                << stored.active_blocker_jobs
                << " evals " << stored.root_reevaluations
                << " local_nodes " << stored.local_nodes
                << " budget_hits " << stored.local_budget_hits
                << "\n";
      if (result.best.has_value() &&
          (!global_best.has_value() ||
           result.best->root_m > global_best->root_m ||
           (result.best->root_m == global_best->root_m &&
            proposal_less(*result.best, *global_best)))) {
        global_best = std::move(result.best);
        global_best_node = node;
      }
    }

    if (!global_best.has_value()) {
      std::cout << "round " << round << " accepted 0\n";
      break;
    }

    const Proposal &proposal = *global_best;
    if (global_best_node != proposal.node) {
      fail("global proposal node mismatch");
    }
    if (!instance.valid_table(proposal.node, proposal.replacement)) {
      fail("accepted candidate is not an independent table");
    }

    EditRecord edit;
    edit.round = round;
    edit.node_name = instance.node_names[proposal.node];
    for (const int removed : proposal.removed_indices) {
      edit.removed.push_back(tables[proposal.node][removed]);
    }
    edit.added = proposal.added;
    edit.before = current_root;
    edit.after = proposal.root_m;
    edit.exact_gain = proposal.root_m - current_root;
    edit.predicted_gain = proposal.predicted_gain;
    edit.automorphism_twist = proposal.is_automorphism_twist;
    if (edit.exact_gain <= 0) {
      fail("search selected a non-improving edit");
    }

    tables[proposal.node] = proposal.replacement;
    const Weights verified_weights = evaluate(instance, tables);
    const CppInt verified_root =
        root_weight(instance, verified_weights);
    if (verified_root != proposal.root_m) {
      fail("post-edit global root reevaluation mismatch");
    }
    current_root = verified_root;
    edits.push_back(std::move(edit));
    ++evidence[proposal.node].accepted_edits;

    std::cout << "accepted round " << round
              << " node " << instance.node_names[proposal.node]
              << " removed " << proposal.removed_indices.size()
              << " added " << proposal.added.size()
              << " exact_gain " << edits.back().exact_gain
              << " root " << current_root << "\n";
  }

  for (std::size_t node = 0; node < tables.size(); ++node) {
    if (static_cast<int>(node) == instance.root_index) {
      continue;
    }
    if (!evidence[node].covered) {
      evidence[node].node_name = instance.node_names[node];
      evidence[node].dimension = instance.node_dimensions[node];
      evidence[node].selected_cells = tables[node].size();
      evidence[node].covered = false;
    }
  }

  const Weights final_weights = evaluate(instance, tables);
  const CppInt final_root = root_weight(instance, final_weights);
  if (final_root != current_root) {
    fail("final root mismatch");
  }
  if (!(final_root >= initial_root)) {
    fail("search regressed root");
  }

  std::vector<NodeEvidence> internal_evidence;
  internal_evidence.reserve(internal_nodes.size());
  for (const int node : internal_nodes) {
    NodeEvidence value = evidence[node];
    value.node_name = instance.node_names[node];
    value.dimension = instance.node_dimensions[node];
    value.selected_cells = tables[node].size();
    value.covered = covered_nodes.count(node) != 0;
    internal_evidence.push_back(std::move(value));
  }

  write_candidate_certificate(instance, tables, final_root,
                              options.certificate_out);
  write_compact_edits(instance, initial_root, final_root, edits,
                      options.edits_out);
  write_evidence(instance, options, initial_root, final_root, edits,
                 internal_evidence, rounds_attempted, total_local_nodes,
                 total_root_reevaluations, total_local_budget_hits,
                 options.evidence_out);

  std::cout << "covered_nodes " << covered_nodes.size() << "/"
            << internal_nodes.size() << "\n";
  std::cout << "edits " << edits.size() << "\n";
  std::cout << "strict_gain " << (final_root > initial_root ? 1 : 0) << "\n";
  std::cout << "final_root " << final_root << "\n";
  std::cout << "exact_gain " << (final_root - initial_root) << "\n";
  std::cout << "candidate_certificate " << options.certificate_out << "\n";
  std::cout << "compact_edits " << options.edits_out << "\n";
  std::cout << "evidence " << options.evidence_out << "\n";
  return 0;
}

}  // namespace

int main(int argc, char **argv) {
  try {
    const Options options = parse_options(argc, argv);
    const Clock::time_point started = Clock::now();
    const int code = run(options);
    const double elapsed =
        std::chrono::duration<double>(Clock::now() - started).count();
    std::cerr << "elapsed_seconds " << std::fixed << std::setprecision(3)
              << elapsed << "\n";
    return code;
  } catch (const std::exception &error) {
    std::cerr << "FAIL: " << error.what() << "\n";
    return 1;
  }
}
