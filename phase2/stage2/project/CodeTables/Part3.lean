import Data
import CheckedTable

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t2 : List (A × Row A 3) := [
  (2, [(1, [(1, [(2, true)]), (2, [(1, true), (2, true), (3, true), (5, true), (7, true)]), (3, [(2, true)]), (5, [(2, true)]), (7, [(2, true)])]), (2, [(1, [(1, true), (2, true), (3, true), (5, true), (7, true)]), (2, [(1, true), (3, true)]), (3, [(1, true), (2, true), (3, true)]), (5, [(1, true), (5, true)]), (7, [(1, true)])]), (3, [(1, [(2, true)]), (2, [(1, true), (2, true), (3, true)]), (3, [(2, true)])]), (5, [(1, [(2, true)]), (5, [(2, true)])]), (7, [(1, [(2, true)])]), (9, [(55, [(15, true)])]), (15, [(1, [(55, true)])]), (55, [(23, [(1, true), (5, true)])])]),
  (3, [(1, [(1, [(1, true), (3, true)]), (3, [(1, true), (3, true)])]), (2, [(2, [(2, true), (5, true), (7, true)]), (3, [(5, true), (7, true)]), (5, [(2, true), (3, true), (7, true)]), (7, [(2, true), (3, true), (5, true), (7, true)])]), (3, [(1, [(1, true), (3, true)]), (2, [(5, true), (7, true)]), (3, [(1, true), (3, true)]), (5, [(2, true)]), (7, [(2, true)])]), (5, [(2, [(1, true), (2, true), (3, true), (5, true), (7, true)]), (3, [(2, true)]), (7, [(2, true)])]), (7, [(2, [(1, true), (2, true), (3, true), (5, true), (7, true)]), (3, [(2, true)]), (5, [(2, true)]), (7, [(2, true)])]), (9, [(47, [(23, true)])]), (15, [(2, [(55, true)]), (3, [(55, true)]), (5, [(55, true)]), (7, [(55, true)]), (47, [(47, true)]), (55, [(15, true)])]), (23, [(9, [(47, true)]), (15, [(47, true)]), (47, [(15, true)])]), (47, [(15, [(9, true), (15, true)]), (47, [(47, true)])]), (55, [(15, [(23, true)]), (23, [(2, true), (3, true), (7, true)])])]),
  (7, [(1, [(1, [(5, true), (7, true)]), (3, [(5, true), (7, true)]), (5, [(1, true), (3, true), (5, true), (7, true)]), (7, [(1, true), (3, true), (5, true), (7, true)])]), (3, [(1, [(5, true), (7, true)]), (3, [(5, true), (7, true)]), (5, [(1, true), (3, true), (5, true), (7, true)]), (7, [(1, true), (3, true), (5, true), (7, true)])]), (5, [(1, [(1, true), (3, true), (5, true), (7, true)]), (3, [(1, true), (3, true), (5, true), (7, true)]), (5, [(1, true), (3, true), (5, true), (7, true)]), (7, [(1, true), (3, true), (5, true), (7, true)])]), (7, [(1, [(1, true), (3, true), (5, true), (7, true)]), (3, [(1, true), (3, true), (5, true), (7, true)]), (5, [(1, true), (3, true), (5, true), (7, true)]), (7, [(1, true), (3, true), (5, true), (7, true)])])]),
  (9, [(1, [(47, [(23, true)])]), (2, [(2, [(2, true)]), (15, [(55, true)]), (47, [(47, true)]), (55, [(2, true)])]), (3, [(47, [(23, true)])]), (5, [(47, [(23, true)])]), (7, [(47, [(23, true)])]), (9, [(9, [(9, true)])]), (15, [(15, [(23, true)]), (23, [(15, true)])]), (23, [(1, [(47, true)]), (3, [(47, true)]), (5, [(47, true)]), (7, [(47, true)]), (15, [(1, true), (2, true), (3, true), (5, true), (7, true)])]), (47, [(2, [(47, true)]), (47, [(15, true)]), (55, [(47, true)])]), (55, [(2, [(9, true)]), (15, [(15, true)]), (23, [(47, true)])])]),
  (11, [(2, [(2, [(9, true)]), (9, [(15, true)])]), (9, [(15, [(2, true)])])]),
  (15, [(1, [(9, [(15, true)]), (55, [(55, true)])]), (3, [(2, [(55, true)]), (9, [(15, true)]), (55, [(55, true)])]), (5, [(2, [(55, true)]), (9, [(15, true)]), (55, [(55, true)])]), (7, [(2, [(55, true)]), (9, [(15, true)]), (55, [(55, true)])]), (9, [(15, [(1, true), (3, true), (5, true), (7, true)]), (23, [(15, true)])]), (15, [(1, [(9, true)]), (3, [(9, true)]), (5, [(9, true)]), (7, [(9, true)]), (9, [(23, true)])]), (47, [(23, [(9, true)])]), (55, [(9, [(55, true)]), (55, [(9, true)])])]),
  (23, [(9, [(9, [(23, true)]), (23, [(9, true)])]), (23, [(9, [(9, true)])])]),
  (46, [(1, [(2, [(55, true)])]), (2, [(55, [(9, true)])]), (55, [(9, [(2, true)])])]),
  (47, [(1, [(47, [(9, true)])]), (3, [(47, [(9, true)])]), (5, [(47, [(9, true)])]), (7, [(47, [(9, true)])]), (9, [(1, [(47, true)]), (3, [(47, true)]), (5, [(47, true)]), (7, [(47, true)])]), (47, [(9, [(1, true), (3, true), (5, true), (7, true)])])]),
  (55, [(9, [(9, [(55, true)]), (15, [(47, true)]), (23, [(55, true)]), (55, [(9, true)])]), (15, [(55, [(9, true)])]), (23, [(47, [(9, true)])]), (47, [(9, [(15, true)])]), (55, [(9, [(9, true), (23, true)])])])
]

theorem ok_t2 : sparseOK sep t2 = true := by decide

end OddCycle.Certificate
