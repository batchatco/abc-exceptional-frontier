module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Subtree `part59` (1 dual leaves). -/
def part59 : CertNode :=
  .dual 1 [(0, 1), (30, 1)]

theorem part59_valid :
    checkCertNode (pushPath baseRows60 [((.gon 1 1 1), 1)]) part59 = true := by
  decide

end AbcElem916.Tree
