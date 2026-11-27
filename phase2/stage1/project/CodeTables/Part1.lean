import Data
import CheckedTable

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t0 : List (A × Row A 2) := [
  (1, [(1, [(1, true)])]),
  (2, [(23, [(49, true)])]),
  (3, [(1, [(5, true)]), (3, [(1, true), (5, true)]), (17, [(57, true)])]),
  (5, [(1, [(3, true)]), (5, [(1, true), (3, true)])]),
  (7, [(3, [(3, true)]), (5, [(5, true)])]),
  (9, [(9, [(9, true)]), (17, [(17, true)])]),
  (15, [(1, [(23, true)]), (3, [(23, true)]), (5, [(23, true)]), (17, [(9, true)]), (23, [(57, true)]), (57, [(49, true)])]),
  (23, [(9, [(17, true)]), (23, [(9, true)])]),
  (47, [(9, [(57, true)]), (49, [(1, true), (3, true), (5, true)])]),
  (55, [(9, [(49, true)]), (49, [(17, true)]), (57, [(9, true), (23, true)])])
]

theorem ok_t0 : sparseOK sep t0 = true := by decide

end OddCycle.Certificate
