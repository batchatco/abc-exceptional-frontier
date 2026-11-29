module

public import AbcElem916.CertSpec
public import AbcElem916.Tree.Part00
public import AbcElem916.Tree.Part01
public import AbcElem916.Tree.Part02
public import AbcElem916.Tree.Part03
public import AbcElem916.Tree.Part04
public import AbcElem916.Tree.Part05
public import AbcElem916.Tree.Part06
public import AbcElem916.Tree.Part07
public import AbcElem916.Tree.Part08
public import AbcElem916.Tree.Part09
public import AbcElem916.Tree.Part10
public import AbcElem916.Tree.Part11
public import AbcElem916.Tree.Part12
public import AbcElem916.Tree.Part13
public import AbcElem916.Tree.Part14
public import AbcElem916.Tree.Part15
public import AbcElem916.Tree.Part16
public import AbcElem916.Tree.Part17
public import AbcElem916.Tree.Part18
public import AbcElem916.Tree.Part19
public import AbcElem916.Tree.Part20
public import AbcElem916.Tree.Part21
public import AbcElem916.Tree.Part22
public import AbcElem916.Tree.Part23
public import AbcElem916.Tree.Part24
public import AbcElem916.Tree.Part25
public import AbcElem916.Tree.Part26
public import AbcElem916.Tree.Part27
public import AbcElem916.Tree.Part28
public import AbcElem916.Tree.Part29
public import AbcElem916.Tree.Part30
public import AbcElem916.Tree.Part31
public import AbcElem916.Tree.Part32
public import AbcElem916.Tree.Part33
public import AbcElem916.Tree.Part34
public import AbcElem916.Tree.Part35
public import AbcElem916.Tree.Part36
public import AbcElem916.Tree.Part37
public import AbcElem916.Tree.Part38
public import AbcElem916.Tree.Part39
public import AbcElem916.Tree.Part40
public import AbcElem916.Tree.Part41
public import AbcElem916.Tree.Part42
public import AbcElem916.Tree.Part43
public import AbcElem916.Tree.Part44
public import AbcElem916.Tree.Part45
public import AbcElem916.Tree.Part46
public import AbcElem916.Tree.Part47
public import AbcElem916.Tree.Part48
public import AbcElem916.Tree.Part49
public import AbcElem916.Tree.Part50
public import AbcElem916.Tree.Part51
public import AbcElem916.Tree.Part52
public import AbcElem916.Tree.Part53
public import AbcElem916.Tree.Part54
public import AbcElem916.Tree.Part55
public import AbcElem916.Tree.Part56
public import AbcElem916.Tree.Part57
public import AbcElem916.Tree.Part58
public import AbcElem916.Tree.Part59
public import AbcElem916.Tree.Part60
public import AbcElem916.Tree.Part61
public import AbcElem916.Tree.Part62

@[expose] public section

set_option maxRecDepth 262144
set_option maxHeartbeats 8000000

namespace AbcElem916.Tree

/-- Complete 8,569-leaf exact rational dual certificate tree assembled from `63` kernel-verified parts. -/
def rootTree : CertNode :=
  CertNode.branch (.cl 0 1 [1] [1] 126) [CertNode.branch (.cl 0 1 [1, 2] [1, 2, 3] 80) [CertNode.branch (.cl 0 1 [1, 3] [1] 126) [CertNode.branch (.cl 0 1 [1, 3] [1] 124) [CertNode.branch (.cl 0 4 [4] [4] 4) [part00, part01], part02], part03], CertNode.branch (.cl 0 1 [1, 2, 3, 5] [1, 2, 3] 126) [CertNode.branch (.cl 0 1 [1] [1] 120) [CertNode.branch (.cl 2 3 [3] [3] 8) [CertNode.branch (.cl 2 4 [4] [4] 20) [CertNode.branch (.cl 0 4 [4] [4] 16) [part04, CertNode.branch (.cl 0 4 [4] [4] 8) [part05, part06]], part07], part08], part09], CertNode.branch (.cl 0 1 [1, 2, 3] [1, 2, 3] 126) [CertNode.branch (.cl 0 1 [1, 3] [1] 120) [CertNode.branch (.cl 0 1 [1] [1, 2, 3] 124) [CertNode.branch (.cl 0 1 [1, 2] [1] 16) [part10, CertNode.branch (.cl 0 1 [1, 2, 4] [1, 2] 124) [CertNode.branch (.cl 1 2 [2, 4] [4] 16) [part11, part12], part13]], part14], part15], CertNode.branch (.cl 0 1 [1] [1, 2, 3] 126) [CertNode.branch (.cl 0 1 [1, 2] [1, 2, 3] 124) [CertNode.branch (.cl 0 3 [3] [3] 8) [CertNode.branch (.cl 0 1 [1, 2, 3] [1, 2] 126) [part16, CertNode.branch (.cl 0 2 [2, 4] [2] 16) [part17, part18]], CertNode.branch (.cl 0 3 [3] [3] 4) [part19, part20]], CertNode.branch (.cl 0 1 [1, 2] [1, 2] 120) [CertNode.branch (.cl 2 2 [2, 4] [2] 8) [part21, CertNode.branch (.cl 0 3 [3] [3] 8) [CertNode.branch (.cl 1 2 [4] [2, 4] 16) [part22, CertNode.branch (.cl 1 2 [4] [2] 80) [part23, CertNode.branch (.diffcl 1 4 2 [4] [2] 56) [CertNode.branch (.cl 1 3 [3] [3] 20) [part24, part25], part26, part27]]], CertNode.branch (.cl 0 3 [3] [3] 64) [part28, CertNode.branch (.cl 0 3 [3] [3] 16) [CertNode.branch (.cl 1 2 [2, 4] [2, 4] 24) [part29, CertNode.branch (.cl 1 2 [2, 4] [2, 4] 72) [part30, part31]], part32]]]], part33]], CertNode.branch (.cl 0 1 [1] [1, 2] 126) [CertNode.branch (.cl 0 1 [1, 2, 3] [1, 2] 120) [CertNode.branch (.cl 0 1 [1, 4] [1, 2] 126) [CertNode.branch (.cl 0 1 [1, 2] [1, 2] 16) [part34, part35], CertNode.branch (.cl 1 2 [4] [2] 16) [part36, CertNode.branch (.cl 1 2 [4] [2] 80) [part37, CertNode.branch (.cl 0 2 [4] [2, 4] 16) [CertNode.branch (.diffcl 0 1 3 [1] [3] 64) [part38, CertNode.branch (.cl 1 3 [6] [3] 8) [CertNode.branch (.cl 0 1 [1] [1, 3] 126) [CertNode.branch (.cl 0 3 [3] [3] 8) [part39, part40], part41], part42], CertNode.branch (.cl 1 3 [6] [3] 8) [CertNode.branch (.cl 0 1 [1] [1, 3] 126) [CertNode.branch (.cl 0 3 [3] [3] 8) [part43, part44], part45], part46]], part47]]]], CertNode.branch (.cl 0 3 [3] [3] 0) [part48, CertNode.branch (.cl 0 3 [3] [3] 64) [part49, CertNode.branch (.cl 1 3 [3] [3] 0) [part50, CertNode.branch (.cl 1 3 [3] [3] 64) [part51, CertNode.branch (.cl 0 3 [3] [3] 4) [part52, CertNode.branch (.cl 0 2 [2] [2] 96) [part53, CertNode.branch (.cl 0 3 [3] [3] 16) [CertNode.branch (.cl 0 1 [1, 2, 3] [1, 2] 124) [part54, CertNode.branch (.cl 1 2 [2] [2] 4) [CertNode.branch (.cl 1 2 [4] [2] 16) [part55, CertNode.branch (.diffcl 1 4 2 [4] [2] 88) [part56, part57, part58]], part59]], part60]]]]]]]], part61]]]]], part62]

/-- Exact kernel-verified proof that all 8,569 leaves of `rootTree` certify `D ≤ 9/16` with `ℓ¹ ≤ 6`. -/
theorem rootTree_valid : checkCertNode baseRows60 rootTree = true :=
  checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part00_valid, part01_valid⟩, part02_valid⟩, part03_valid⟩, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part04_valid, checkCertNode_branch2 ⟨part05_valid, part06_valid⟩⟩, part07_valid⟩, part08_valid⟩, part09_valid⟩, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part10_valid, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part11_valid, part12_valid⟩, part13_valid⟩⟩, part14_valid⟩, part15_valid⟩, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part16_valid, checkCertNode_branch2 ⟨part17_valid, part18_valid⟩⟩, checkCertNode_branch2 ⟨part19_valid, part20_valid⟩⟩, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part21_valid, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part22_valid, checkCertNode_branch2 ⟨part23_valid, checkCertNode_branch3 ⟨checkCertNode_branch2 ⟨part24_valid, part25_valid⟩, part26_valid, part27_valid⟩⟩⟩, checkCertNode_branch2 ⟨part28_valid, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part29_valid, checkCertNode_branch2 ⟨part30_valid, part31_valid⟩⟩, part32_valid⟩⟩⟩⟩, part33_valid⟩⟩, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part34_valid, part35_valid⟩, checkCertNode_branch2 ⟨part36_valid, checkCertNode_branch2 ⟨part37_valid, checkCertNode_branch2 ⟨checkCertNode_branch3 ⟨part38_valid, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part39_valid, part40_valid⟩, part41_valid⟩, part42_valid⟩, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part43_valid, part44_valid⟩, part45_valid⟩, part46_valid⟩⟩, part47_valid⟩⟩⟩⟩, checkCertNode_branch2 ⟨part48_valid, checkCertNode_branch2 ⟨part49_valid, checkCertNode_branch2 ⟨part50_valid, checkCertNode_branch2 ⟨part51_valid, checkCertNode_branch2 ⟨part52_valid, checkCertNode_branch2 ⟨part53_valid, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part54_valid, checkCertNode_branch2 ⟨checkCertNode_branch2 ⟨part55_valid, checkCertNode_branch3 ⟨part56_valid, part57_valid, part58_valid⟩⟩, part59_valid⟩⟩, part60_valid⟩⟩⟩⟩⟩⟩⟩⟩, part61_valid⟩⟩⟩⟩⟩, part62_valid⟩

end AbcElem916.Tree
