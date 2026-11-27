"""Compute a certified decimal floor and write a finalized candidate certificate."""

import argparse
from math import gcd
import json
from pathlib import Path
import sys

from verify import DEFAULT_BASELINE_SHA256, load_baseline, read_json, verify_structure, verify_target


def decimal_floor(n, degree, count, places):
    scale = 10**places
    scaled_power = count * scale**degree
    lower, upper = 0, n * scale + 1
    while upper - lower > 1:
        midpoint = (lower + upper) // 2
        if midpoint**degree <= scaled_power:
            lower = midpoint
        else:
            upper = midpoint
    if not lower**degree <= scaled_power < (lower + 1)**degree:
        raise ValueError("failed to establish the exact decimal floor")
    return lower, scale


def finalize(data, baseline, places):
    result = verify_structure(data)
    n, degree, count = result
    old_n, old_degree, old_count = baseline
    if n != old_n:
        raise ValueError("baseline is for a different cycle")
    divisor = gcd(degree, old_degree)
    if count ** (old_degree // divisor) <= old_count ** (degree // divisor):
        raise ValueError("constructed root does not strictly beat baseline")
    numerator, denominator = decimal_floor(n, degree, count, places)
    while numerator**old_degree <= old_count * denominator**old_degree:
        places *= 2
        numerator, denominator = decimal_floor(n, degree, count, places)
    updated = data.copy()
    for key in ("dimension", "Lnum", "Lden", "incumbent_M", "incumbent_dimension"):
        updated.pop(key, None)
    updated.update(d=degree, M=str(count), L={"num": str(numerator), "den": str(denominator)})
    verify_target(updated, result, baseline)
    return updated, numerator, denominator, places


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("output", type=Path, help="new certificate path")
    parser.add_argument("--digits", type=int, default=15, help="minimum decimal places (at least 15)")
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--baseline-sha256")
    args = parser.parse_args()
    if args.digits < 15:
        parser.error("--digits must be at least 15")
    if (args.baseline is None) != (args.baseline_sha256 is None):
        parser.error("--baseline and --baseline-sha256 must be supplied together")
    baseline_path = args.baseline or Path(__file__).with_name("baseline-v1.0.0.json")
    digest = args.baseline_sha256 or DEFAULT_BASELINE_SHA256
    try:
        baseline = load_baseline(baseline_path, digest)
        data = read_json(args.candidate.read_bytes())
        updated, numerator, denominator, places = finalize(data, baseline, args.digits)
        payload = json.dumps(updated, separators=(",", ":")) + "\n"
        with args.output.open("x", encoding="utf-8") as output:
            output.write(payload)
    except (OSError, ValueError, TypeError, KeyError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1
    print(f"PASS L={numerator}/{denominator} decimal_places={places}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
