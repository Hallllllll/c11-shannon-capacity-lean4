import Data
import CheckedTable

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t14 : List (A × Row A 2) := [
  (1, [(1, [(1, true)]), (19, [(57, true)])]),
  (2, [(4, [(1, true), (5, true)]), (54, [(57, true)])]),
  (3, [(1, [(5, true)]), (4, [(3, true)]), (5, [(1, true), (5, true)]), (22, [(57, true)]), (23, [(57, true)])]),
  (5, [(1, [(3, true)]), (3, [(1, true), (3, true)])]),
  (7, [(3, [(5, true)]), (5, [(3, true)]), (7, [(1, true), (3, true), (5, true)])]),
  (9, [(4, [(49, true)]), (9, [(9, true)]), (19, [(17, true)]), (22, [(17, true)]), (23, [(17, true)])]),
  (11, [(19, [(9, true)])]),
  (14, [(22, [(9, true)])]),
  (15, [(1, [(23, true)]), (3, [(23, true)]), (5, [(23, true)]), (7, [(23, true)]), (23, [(9, true)]), (47, [(49, true)])]),
  (23, [(9, [(17, true)]), (15, [(9, true)])]),
  (46, [(15, [(57, true)]), (54, [(1, true), (3, true), (5, true)])]),
  (47, [(9, [(57, true)]), (55, [(1, true), (3, true), (5, true)])]),
  (54, [(46, [(9, true)]), (55, [(17, true)])]),
  (55, [(9, [(49, true)]), (15, [(49, true)]), (46, [(23, true)]), (47, [(9, true), (23, true)])]),
  (59, [(4, [(23, true)])]),
  (60, [(9, [(17, true)]), (15, [(9, true)]), (54, [(17, true)])])
]

theorem ok_t14 : sparseOK sep t14 = true := by decide

end OddCycle.Certificate
