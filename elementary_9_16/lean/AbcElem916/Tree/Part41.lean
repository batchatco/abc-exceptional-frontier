module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Subtree `part41` (3 dual leaves). -/
def part41 : CertNode :=
  .branch (.qcoll false 2 1 0 3 0 1 [1]) [
    .dual 29 [(0, 21), (1, 7), (9, 2), (10, 2), (11, 2), (22, 8), (42, 6), (43, 7), (44, 8)],
    .dual 15 [(0, 11), (1, 3), (28, 2), (29, 4), (43, 3), (44, 6)],
    .dual 15 [(0, 11), (1, 3), (28, 2), (29, 4), (43, 3), (44, 6)]
  ]

theorem part41_valid :
    checkCertNode (pushPath baseRows60 [((.cl 0 1 [1] [1] 126), 0), ((.cl 0 1 [1, 2] [1, 2, 3] 80), 1), ((.cl 0 1 [1, 2, 3, 5] [1, 2, 3] 126), 1), ((.cl 0 1 [1, 2, 3] [1, 2, 3] 126), 1), ((.cl 0 1 [1] [1, 2, 3] 126), 1), ((.cl 0 1 [1] [1, 2] 126), 0), ((.cl 0 1 [1, 2, 3] [1, 2] 120), 0), ((.cl 0 1 [1, 4] [1, 2] 126), 1), ((.cl 1 2 [4] [2] 16), 1), ((.cl 1 2 [4] [2] 80), 1), ((.cl 0 2 [4] [2, 4] 16), 0), ((.diffcl 0 1 3 [1] [3] 64), 1), ((.cl 1 3 [6] [3] 8), 0), ((.cl 0 1 [1] [1, 3] 126), 1)]) part41 = true := by
  decide

end AbcElem916.Tree
