import Data
import CheckedTable

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t20 : List (A × Row A 2) := [
  (2, [(2, [(1, true), (5, true)]), (23, [(49, true)])]),
  (3, [(2, [(3, true)]), (3, [(1, true), (5, true)]), (11, [(57, true)]), (15, [(39, true)])]),
  (7, [(3, [(3, true)]), (7, [(1, true), (3, true), (5, true)]), (46, [(57, true)])]),
  (9, [(2, [(49, true)]), (9, [(9, true)]), (11, [(17, true)]), (15, [(17, true)])]),
  (11, [(11, [(9, true)])]),
  (15, [(3, [(23, true)]), (7, [(23, true)]), (15, [(9, true)]), (23, [(57, true)]), (55, [(49, true)])]),
  (23, [(9, [(17, true)]), (23, [(9, true)]), (46, [(17, true)])]),
  (46, [(46, [(1, true), (5, true)])]),
  (47, [(9, [(57, true)]), (46, [(3, true)]), (47, [(1, true), (3, true), (5, true)])]),
  (55, [(9, [(49, true)]), (47, [(17, true)]), (55, [(9, true), (23, true)])])
]

theorem ok_t20 : sparseOK sep t20 = true := by decide

end OddCycle.Certificate
