module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Subtree `part46` (1 dual leaves). -/
def part46 : CertNode :=
  .dual 3891 [(0, 2046), (1, 624), (3, 348), (4, 140), (9, 1008), (10, 1110), (11, 168), (16, 1260), (17, 420), (18, 140), (22, 585), (29, 105), (35, 168), (36, 672), (37, 972), (38, 42), (40, 552), (42, 900)]

theorem part46_valid :
    checkCertNode (pushPath baseRows60 [((.cl 0 1 [1] [1] 126), 0), ((.cl 0 1 [1, 2] [1, 2, 3] 80), 1), ((.cl 0 1 [1, 2, 3, 5] [1, 2, 3] 126), 1), ((.cl 0 1 [1, 2, 3] [1, 2, 3] 126), 1), ((.cl 0 1 [1] [1, 2, 3] 126), 1), ((.cl 0 1 [1] [1, 2] 126), 0), ((.cl 0 1 [1, 2, 3] [1, 2] 120), 0), ((.cl 0 1 [1, 4] [1, 2] 126), 1), ((.cl 1 2 [4] [2] 16), 1), ((.cl 1 2 [4] [2] 80), 1), ((.cl 0 2 [4] [2, 4] 16), 0), ((.diffcl 0 1 3 [1] [3] 64), 2), ((.cl 1 3 [6] [3] 8), 1)]) part46 = true := by
  decide

end AbcElem916.Tree
