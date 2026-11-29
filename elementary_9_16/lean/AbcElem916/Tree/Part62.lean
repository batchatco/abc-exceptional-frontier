module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Subtree `part62` (1 dual leaves). -/
def part62 : CertNode :=
  .dual 1 [(0, 1), (1, 1), (30, 1)]

theorem part62_valid :
    checkCertNode (pushPath baseRows60 [((.cl 0 1 [1] [1] 126), 1)]) part62 = true := by
  decide

end AbcElem916.Tree
