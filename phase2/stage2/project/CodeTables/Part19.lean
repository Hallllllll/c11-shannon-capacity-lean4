import Data
import CheckedTable

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t18 : List (A × Row A 2) := [
  (1, [(1, [(1, true)]), (11, [(57, true)]), (54, [(49, true)])]),
  (2, [(2, [(1, true), (5, true)])]),
  (3, [(1, [(5, true)]), (2, [(3, true)]), (3, [(1, true), (5, true)]), (15, [(57, true)])]),
  (5, [(1, [(3, true)]), (5, [(1, true), (3, true)])]),
  (7, [(3, [(3, true)]), (5, [(5, true)]), (7, [(1, true), (3, true), (5, true)])]),
  (9, [(2, [(49, true)]), (9, [(9, true)]), (11, [(17, true)]), (15, [(17, true)]), (54, [(49, true)])]),
  (11, [(11, [(9, true)])]),
  (15, [(1, [(23, true)]), (3, [(23, true)]), (5, [(23, true)]), (7, [(23, true)]), (15, [(9, true)]), (55, [(49, true)])]),
  (23, [(9, [(17, true)]), (23, [(9, true)])]),
  (46, [(23, [(57, true)]), (46, [(1, true), (3, true), (5, true)])]),
  (47, [(9, [(57, true)]), (47, [(1, true), (3, true), (5, true)])]),
  (54, [(46, [(17, true)]), (47, [(17, true)]), (54, [(9, true)])]),
  (55, [(9, [(49, true)]), (23, [(49, true)]), (55, [(9, true), (23, true)])]),
  (58, [(2, [(23, true)]), (9, [(57, true)]), (47, [(1, true), (3, true), (5, true)])])
]

theorem ok_t18 : sparseOK sep t18 = true := by decide

end OddCycle.Certificate
