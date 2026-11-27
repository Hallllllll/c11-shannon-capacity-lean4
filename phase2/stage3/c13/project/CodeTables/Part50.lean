import Labels

namespace OddCycle.Certificate

open CheckedTable

set_option maxRecDepth 30000
set_option maxHeartbeats 0

def t49 : List (A × Row A 1) := [
  (6, [(4, true), (6, true)]),
  (7, [(5, true), (7, true)]),
  (8, [(8, true)]),
  (9, [(9, true)]),
  (12, [(11, true), (12, true)]),
  (15, [(13, true)]),
  (16, [(14, true), (16, true)]),
  (18, [(18, true)]),
  (20, [(19, true), (20, true)]),
  (21, [(21, true)]),
  (23, [(22, true), (23, true)]),
  (24, [(24, true)]),
  (26, [(25, true)]),
  (27, [(27, true)]),
  (29, [(28, true), (29, true)]),
  (30, [(30, true)]),
  (31, [(31, true)]),
  (33, [(32, true), (33, true)]),
  (34, [(17, true), (34, true), (42, true), (43, true), (44, true), (53, true), (55, true)]),
  (35, [(35, true)]),
  (36, [(36, true)]),
  (38, [(37, true), (38, true)]),
  (41, [(40, true), (41, true)]),
  (45, [(45, true)]),
  (46, [(46, true)]),
  (47, [(47, true)]),
  (48, [(48, true)]),
  (49, [(49, true)]),
  (51, [(50, true), (51, true)]),
  (54, [(54, true)]),
  (55, [(0, true), (2, true)]),
  (56, [(1, true), (3, true), (56, true)]),
  (57, [(57, true)]),
  (58, [(58, true)]),
  (59, [(59, true)]),
  (60, [(60, true)]),
  (61, [(61, true)]),
  (62, [(62, true)]),
  (63, [(63, true)]),
  (64, [(17, true), (42, true), (43, true), (44, true), (53, true), (55, true), (64, true)]),
  (69, [(67, true), (69, true)]),
  (70, [(68, true), (70, true)]),
  (72, [(71, true), (72, true)]),
  (73, [(73, true)]),
  (74, [(74, true)]),
  (75, [(75, true)]),
  (76, [(76, true)]),
  (79, [(77, true), (79, true)]),
  (80, [(78, true), (80, true)]),
  (82, [(81, true)]),
  (83, [(83, true)])
]

theorem ok_t49 : sparseOK sep t49 = true := by decide

end OddCycle.Certificate
