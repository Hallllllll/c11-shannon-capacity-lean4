import Labels

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t28 : List (A × Row A 2) := [
  (1, [(1, [(54, true)])]),
  (4, [(4, [(54, true)])]),
  (5, [(5, [(54, true)]), (18, [(35, true)]), (20, [(35, true)]), (21, [(35, true)]), (23, [(35, true)]), (35, [(84, true)]), (74, [(84, true)]), (77, [(52, true)])]),
  (18, [(18, [(18, true)])]),
  (19, [(19, [(18, true), (21, true)]), (35, [(52, true)]), (45, [(84, true)])]),
  (20, [(4, [(84, true)]), (5, [(84, true)]), (18, [(21, true)]), (19, [(20, true)]), (20, [(18, true), (21, true)])]),
  (21, [(18, [(20, true)]), (21, [(18, true), (20, true)])]),
  (23, [(1, [(84, true)]), (20, [(20, true)]), (21, [(21, true)]), (23, [(18, true), (20, true), (21, true)])]),
  (35, [(35, [(54, true)]), (54, [(10, true)])]),
  (45, [(45, [(18, true), (20, true), (21, true)])]),
  (48, [(48, [(18, true), (20, true), (21, true)]), (54, [(84, true)])]),
  (54, [(1, [(10, true)]), (4, [(10, true)]), (5, [(10, true)]), (19, [(52, true)]), (54, [(54, true)])]),
  (74, [(74, [(54, true)])]),
  (77, [(48, [(10, true)]), (54, [(52, true)]), (74, [(35, true)]), (77, [(35, true), (54, true)])])
]

theorem ok_t28 : sparseOK sep t28 = true := by decide

end OddCycle.Certificate
