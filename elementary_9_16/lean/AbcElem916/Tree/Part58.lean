module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Subtree `part58` (1 dual leaves). -/
def part58 : CertNode :=
  .dual 4 [(0, 4), (17, 2), (34, 3), (35, 1)]

theorem part58_valid :
    checkCertNode (pushPath baseRows60 [((.gon 1 1 1), 0), ((.cl 0 1 [1, 2] [1, 2, 3] 80), 1), ((.gon 1 23 7), 1), ((.gon 1 7 7), 1), ((.gon 1 1 7), 1), ((.gon 1 1 3), 1)]) part58 = true := by
  decide

end AbcElem916.Tree
