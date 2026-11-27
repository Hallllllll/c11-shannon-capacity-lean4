import Labels

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t51 : List (A × Row A 1) := [
  (6, [(4, true)]),
  (7, [(5, true), (45, true)]),
  (18, [(18, true)]),
  (20, [(19, true), (20, true)]),
  (21, [(21, true)]),
  (23, [(23, true)]),
  (35, [(35, true)]),
  (48, [(48, true)]),
  (54, [(54, true)]),
  (56, [(1, true)]),
  (79, [(74, true), (77, true)])
]

theorem ok_t51 : sparseOK sep t51 = true := by decide

end OddCycle.Certificate
