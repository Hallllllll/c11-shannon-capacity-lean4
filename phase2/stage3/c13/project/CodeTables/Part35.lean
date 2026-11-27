import Labels

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t34 : List (A × Row A 2) := [
  (6, [(4, [(54, true)])]),
  (7, [(5, [(54, true)]), (18, [(35, true)]), (20, [(35, true)]), (21, [(35, true)]), (23, [(35, true)]), (35, [(84, true)]), (74, [(52, true)]), (77, [(52, true)])]),
  (18, [(1, [(84, true)]), (18, [(18, true)])]),
  (20, [(4, [(84, true)]), (5, [(84, true)]), (18, [(21, true)]), (19, [(18, true), (20, true), (21, true)]), (20, [(18, true), (21, true)]), (35, [(52, true)])]),
  (21, [(18, [(20, true)]), (21, [(18, true), (20, true)])]),
  (23, [(20, [(20, true)]), (21, [(21, true)]), (23, [(18, true), (20, true), (21, true)]), (45, [(84, true)])]),
  (35, [(35, [(54, true)]), (45, [(10, true)]), (54, [(10, true)])]),
  (45, [(45, [(18, true), (21, true)])]),
  (48, [(45, [(20, true)]), (48, [(18, true), (20, true), (21, true)]), (54, [(84, true)])]),
  (54, [(1, [(10, true)]), (4, [(10, true)]), (5, [(10, true)]), (19, [(52, true)]), (54, [(54, true)])]),
  (56, [(1, [(54, true)])]),
  (74, [(74, [(54, true)])]),
  (79, [(48, [(10, true)]), (54, [(52, true)]), (74, [(35, true)]), (77, [(35, true), (54, true)])])
]

theorem ok_t34 : sparseOK sep t34 = true := by decide

end OddCycle.Certificate
