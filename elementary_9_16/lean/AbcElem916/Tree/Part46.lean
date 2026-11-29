module

public import AbcElem916.CertSpec

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Subtree `part46` (5 dual leaves). -/
def part46 : CertNode :=
  .branch (.cl 0 3 [] [3] 0) [
    .dual 29 [(0, 21), (9, 2), (10, 2), (22, 8), (42, 6), (43, 7), (44, 8)],
    .branch (.cl 1 3 [3] [3] 8) [
      .branch (.qcoll false 2 1 0 3 0 1 [1]) [
        .dual 29 [(0, 21), (9, 2), (10, 2), (22, 8), (42, 6), (43, 7), (46, 8)],
        .dual 15 [(0, 11), (28, 2), (29, 4), (43, 3), (46, 6)],
        .dual 15 [(0, 11), (28, 2), (29, 4), (43, 3), (46, 6)]
      ],
      .dual 23 [(0, 19), (10, 8), (16, 4), (17, 6), (29, 4), (37, 8), (43, 7), (45, 8)]
    ]
  ]

theorem part46_valid :
    checkCertNode (pushPath baseRows60 [((.gon 1 1 1), 0), ((.cl 0 1 [1, 2] [1, 2, 3] 80), 1), ((.gon 1 23 7), 1), ((.gon 1 7 7), 1), ((.gon 1 1 7), 1), ((.gon 1 1 3), 0), ((.gon 7 7 3), 0), ((.gon 1 9 3), 1), ((.cl 1 2 [4] [2] 16), 1), ((.cl 1 2 [4] [2] 80), 1), ((.cl 0 2 [4] [2, 4] 16), 0), ((.diffcl 0 1 3 [1] [3] 64), 2), ((.cl 1 3 [6] [3] 8), 0), ((.gon 1 1 5), 1)]) part46 = true := by
  decide

end AbcElem916.Tree
