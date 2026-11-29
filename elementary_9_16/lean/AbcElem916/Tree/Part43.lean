module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Subtree `part43` (1 dual leaves). -/
def part43 : CertNode :=
  .dual 3891 [(0, 2046), (2, 1188), (3, 348), (4, 140), (9, 1008), (10, 1110), (11, 210), (16, 1260), (17, 420), (18, 140), (22, 585), (29, 105), (35, 168), (36, 672), (37, 972), (39, 42), (40, 552), (42, 900)]

theorem part43_valid :
    checkCertNode (pushPath baseRows60 [((.gon 1 1 1), 0), ((.cl 0 1 [1, 2] [1, 2, 3] 80), 1), ((.gon 1 23 7), 1), ((.gon 1 7 7), 1), ((.gon 1 1 7), 1), ((.gon 1 1 3), 0), ((.gon 7 7 3), 0), ((.gon 1 9 3), 1), ((.cl 1 2 [4] [2] 16), 1), ((.cl 1 2 [4] [2] 80), 1), ((.cl 0 2 [4] [2, 4] 16), 0), ((.diffcl 0 1 3 [1] [3] 64), 1), ((.cl 1 3 [6] [3] 8), 1)]) part43 = true := by
  decide

end AbcElem916.Tree
