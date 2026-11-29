module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Subtree `part61` (1 dual leaves). -/
def part61 : CertNode :=
  .dual 4 [(0, 4), (1, 4), (17, 2), (34, 3), (35, 1)]

theorem part61_valid :
    checkCertNode (pushPath baseRows60 [((.cl 0 1 [1] [1] 126), 0), ((.cl 0 1 [1, 2] [1, 2, 3] 80), 1), ((.cl 0 1 [1, 2, 3, 5] [1, 2, 3] 126), 1), ((.cl 0 1 [1, 2, 3] [1, 2, 3] 126), 1), ((.cl 0 1 [1] [1, 2, 3] 126), 1), ((.cl 0 1 [1] [1, 2] 126), 1)]) part61 = true := by
  decide

end AbcElem916.Tree
