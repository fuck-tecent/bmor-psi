import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData00To35

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf00Entries0_map :
    oddPrimeLeaf00Entries0.map (·.p) = PrimeTable.chunk00Part1 := rfl

private lemma oddPrimeLeaf00Entries1_map :
    oddPrimeLeaf00Entries1.map (·.p) = PrimeTable.chunk00Part2 := rfl

private lemma oddPrimeLeaf00Entries2_map :
    oddPrimeLeaf00Entries2.map (·.p) = PrimeTable.chunk00Part3 := rfl

private lemma oddPrimeLeaf00Entries3_map :
    oddPrimeLeaf00Entries3.map (·.p) = PrimeTable.chunk00Part4 := rfl

private def oddPrimeLeaf00Init : TreeSummary :=
  ⟨3, 3, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf00Acc1 : TreeSummary :=
  ⟨3, 23, 8, ⟨23307647467880237757, 8128⟩, ⟨4880161550539517638, 8128⟩, ⟨6756692007692598213, 8128⟩, ⟨1053678021490289588193102, 8110⟩, ⟨1053678021490289588507751, 8110⟩⟩

private lemma oddPrimeLeaf00Entries0Part0_fold :
    oddPrimeLeaf00Entries0Part0.foldl addEntrySummary oddPrimeLeaf00Init = oddPrimeLeaf00Acc1 := rfl

private lemma oddPrimeLeaf00Entries0Part0_all :
    oddPrimeLeaf00Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf00Acc2 : TreeSummary :=
  ⟨3, 53, 15, ⟨26749898830883614209, 8128⟩, ⟨4973251052401479552, 8128⟩, ⟨6852477315756766388, 8128⟩, ⟨872000306171066807960786, 8110⟩, ⟨872000306171066808561161, 8110⟩⟩

private lemma oddPrimeLeaf00Entries0Part1_fold :
    oddPrimeLeaf00Entries0Part1.foldl addEntrySummary oddPrimeLeaf00Acc1 = oddPrimeLeaf00Acc2 := rfl

private lemma oddPrimeLeaf00Entries0Part1_all :
    oddPrimeLeaf00Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf00Acc3 : TreeSummary :=
  ⟨3, 89, 23, ⟨28845696797752519481, 8128⟩, ⟨5003133934493987354, 8128⟩, ⟨6882800313411920156, 8128⟩, ⟨777704217855260083164459, 8110⟩, ⟨777704217855260084042054, 8110⟩⟩

private lemma oddPrimeLeaf00Entries1Part0_fold :
    oddPrimeLeaf00Entries1Part0.foldl addEntrySummary oddPrimeLeaf00Acc2 = oddPrimeLeaf00Acc3 := rfl

private lemma oddPrimeLeaf00Entries1Part0_all :
    oddPrimeLeaf00Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf00Acc4 : TreeSummary :=
  ⟨3, 127, 30, ⟨30059103130871873864, 8128⟩, ⟨5014500877607258607, 8128⟩, ⟨6894275385319498682, 8128⟩, ⟨727966012348742566816452, 8110⟩, ⟨727966012348742567916789, 8110⟩⟩

private lemma oddPrimeLeaf00Entries1Part1_fold :
    oddPrimeLeaf00Entries1Part1.foldl addEntrySummary oddPrimeLeaf00Acc3 = oddPrimeLeaf00Acc4 := rfl

private lemma oddPrimeLeaf00Entries1Part1_all :
    oddPrimeLeaf00Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf00Acc5 : TreeSummary :=
  ⟨3, 167, 38, ⟨31061171615594331900, 8128⟩, ⟨5021303906976716587, 8128⟩, ⟨6901125225806592413, 8128⟩, ⟨689347568848894473642685, 8110⟩, ⟨689347568848894474985658, 8110⟩⟩

private lemma oddPrimeLeaf00Entries2Part0_fold :
    oddPrimeLeaf00Entries2Part0.foldl addEntrySummary oddPrimeLeaf00Acc4 = oddPrimeLeaf00Acc5 := rfl

private lemma oddPrimeLeaf00Entries2Part0_all :
    oddPrimeLeaf00Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf00Acc6 : TreeSummary :=
  ⟨3, 199, 45, ⟨31754981766900261912, 8128⟩, ⟨5025021032608439044, 8128⟩, ⟨6904862423872340262, 8128⟩, ⟨663834194421537389809709, 8110⟩, ⟨663834194421537391356251, 8110⟩⟩

private lemma oddPrimeLeaf00Entries2Part1_fold :
    oddPrimeLeaf00Entries2Part1.foldl addEntrySummary oddPrimeLeaf00Acc5 = oddPrimeLeaf00Acc6 := rfl

private lemma oddPrimeLeaf00Entries2Part1_all :
    oddPrimeLeaf00Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf00Entries3_fold :
    oddPrimeLeaf00Entries3.foldl addEntrySummary oddPrimeLeaf00Acc6 = oddPrimeLeaf00Summary := rfl

private lemma oddPrimeLeaf00Entries3_all :
    oddPrimeLeaf00Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf00_summary : leafSummary oddPrimeLeaf00Entries = oddPrimeLeaf00Summary := by
  change oddPrimeLeaf00Entries.foldl addEntrySummary oddPrimeLeaf00Init = oddPrimeLeaf00Summary
  simp only [oddPrimeLeaf00Entries, oddPrimeLeaf00Entries0, oddPrimeLeaf00Entries1, oddPrimeLeaf00Entries2, List.foldl_append,
    oddPrimeLeaf00Entries0Part0_fold, oddPrimeLeaf00Entries0Part1_fold, oddPrimeLeaf00Entries1Part0_fold,
    oddPrimeLeaf00Entries1Part1_fold, oddPrimeLeaf00Entries2Part0_fold, oddPrimeLeaf00Entries2Part1_fold,
    oddPrimeLeaf00Entries3_fold]

private lemma oddPrimeLeaf00_all : oddPrimeLeaf00Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf00Entries, oddPrimeLeaf00Entries0, oddPrimeLeaf00Entries1, oddPrimeLeaf00Entries2, List.all_append,
    oddPrimeLeaf00Entries0Part0_all, oddPrimeLeaf00Entries0Part1_all, oddPrimeLeaf00Entries1Part0_all,
    oddPrimeLeaf00Entries1Part1_all, oddPrimeLeaf00Entries2Part0_all, oddPrimeLeaf00Entries2Part1_all,
    oddPrimeLeaf00Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf00_ne_nil : oddPrimeLeaf00Entries ≠ [] := by
  simp only [oddPrimeLeaf00Entries, oddPrimeLeaf00Entries0, oddPrimeLeaf00Entries1, oddPrimeLeaf00Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf00_strict :
    isStrictIncList (oddPrimeLeaf00Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf00Entries, oddPrimeLeaf00Entries0, oddPrimeLeaf00Entries1, oddPrimeLeaf00Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf00Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf00Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf00Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf00Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf00Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf00Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf00Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf00Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf00Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf00Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf00Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf00Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf00Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf00Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf00Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf00Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf00Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf00Entries1Part1.map (·.p) ++ (oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf00Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries1Part1.map (·.p) ++ (oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf00Entries1Part0.map (·.p) ++ (oddPrimeLeaf00Entries1Part1.map (·.p) ++ (oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf00Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries1Part0.map (·.p) ++ (oddPrimeLeaf00Entries1Part1.map (·.p) ++ (oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf00Entries0Part1.map (·.p) ++ (oddPrimeLeaf00Entries1Part0.map (·.p) ++ (oddPrimeLeaf00Entries1Part1.map (·.p) ++ (oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf00Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf00Entries0Part1.map (·.p) ++ (oddPrimeLeaf00Entries1Part0.map (·.p) ++ (oddPrimeLeaf00Entries1Part1.map (·.p) ++ (oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf00Entries0Part0.map (·.p) ++ (oddPrimeLeaf00Entries0Part1.map (·.p) ++ (oddPrimeLeaf00Entries1Part0.map (·.p) ++ (oddPrimeLeaf00Entries1Part1.map (·.p) ++ (oddPrimeLeaf00Entries2Part0.map (·.p) ++ (oddPrimeLeaf00Entries2Part1.map (·.p) ++ (oddPrimeLeaf00Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf00_ok : checkOddPrimeTree oddPrimeLeaf00 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf00Summary oddPrimeLeaf00Entries
    oddPrimeLeaf00_ne_nil oddPrimeLeaf00_summary oddPrimeLeaf00_all oddPrimeLeaf00_strict

def oddPrimeLeaf00PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk00Part1, PrimeTable.chunk00Part2, PrimeTable.chunk00Part3, PrimeTable.chunk00Part4]

lemma oddPrimeLeaf00_primes :
    (treeFlatten oddPrimeLeaf00).map (·.p) = oddPrimeLeaf00PrimeParts.flatten := by
  change oddPrimeLeaf00Entries.map (·.p) = oddPrimeLeaf00PrimeParts.flatten
  simp only [oddPrimeLeaf00Entries, oddPrimeLeaf00PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf00Entries0_map, oddPrimeLeaf00Entries1_map, oddPrimeLeaf00Entries2_map, oddPrimeLeaf00Entries3_map]

private lemma oddPrimeLeaf05Entries0_map :
    oddPrimeLeaf05Entries0.map (·.p) = PrimeTable.chunk00Part5 := rfl

private lemma oddPrimeLeaf05Entries1_map :
    oddPrimeLeaf05Entries1.map (·.p) = PrimeTable.chunk01Part0 := rfl

private lemma oddPrimeLeaf05Entries2_map :
    oddPrimeLeaf05Entries2.map (·.p) = PrimeTable.chunk01Part1 := rfl

private lemma oddPrimeLeaf05Entries3_map :
    oddPrimeLeaf05Entries3.map (·.p) = PrimeTable.chunk01Part2 := rfl

private def oddPrimeLeaf05Init : TreeSummary :=
  ⟨227, 227, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf05Acc1 : TreeSummary :=
  ⟨227, 263, 8, ⟨612662113687809369, 8128⟩, ⟨2539414935131036, 8128⟩, ⟨2550010830173130, 8128⟩, ⟨1169352786883911683396397, 8112⟩, ⟨1169352786883911683842005, 8112⟩⟩

private lemma oddPrimeLeaf05Entries0Part0_fold :
    oddPrimeLeaf05Entries0Part0.foldl addEntrySummary oddPrimeLeaf05Init = oddPrimeLeaf05Acc1 := rfl

private lemma oddPrimeLeaf05Entries0Part0_all :
    oddPrimeLeaf05Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf05Acc2 : TreeSummary :=
  ⟨227, 281, 12, ⟨882531780725523444, 8128⟩, ⟨3523138858170968, 8128⟩, ⟨3537334808076269, 8128⟩, ⟨1152339162970403199956939, 8112⟩, ⟨1152339162970403200646858, 8112⟩⟩

private lemma oddPrimeLeaf05Entries0Part1_fold :
    oddPrimeLeaf05Entries0Part1.foldl addEntrySummary oddPrimeLeaf05Acc1 = oddPrimeLeaf05Acc2 := rfl

private lemma oddPrimeLeaf05Entries0Part1_all :
    oddPrimeLeaf05Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf05Acc3 : TreeSummary :=
  ⟨227, 337, 20, ⟨1359208851889412563, 8128⟩, ⟨5062430123385502, 8128⟩, ⟨5081627850515059, 8128⟩, ⟨1122896229077771259213488, 8112⟩, ⟨1122896229077771260374344, 8112⟩⟩

private lemma oddPrimeLeaf05Entries1Part0_fold :
    oddPrimeLeaf05Entries1Part0.foldl addEntrySummary oddPrimeLeaf05Acc2 = oddPrimeLeaf05Acc3 := rfl

private lemma oddPrimeLeaf05Entries1Part0_all :
    oddPrimeLeaf05Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf05Acc4 : TreeSummary :=
  ⟨227, 379, 27, ⟨1718253639452261518, 8128⟩, ⟨6058984409638620, 8128⟩, ⟨6080958561696400, 8128⟩, ⟨1101221779574388930608133, 8112⟩, ⟨1101221779574388932165636, 8112⟩⟩

private lemma oddPrimeLeaf05Entries1Part1_fold :
    oddPrimeLeaf05Entries1Part1.foldl addEntrySummary oddPrimeLeaf05Acc3 = oddPrimeLeaf05Acc4 := rfl

private lemma oddPrimeLeaf05Entries1Part1_all :
    oddPrimeLeaf05Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf05Acc5 : TreeSummary :=
  ⟨227, 431, 35, ⟨2082950046225637003, 8128⟩, ⟨6959356349041675, 8128⟩, ⟨6983562158734577, 8128⟩, ⟨1079637713806042285956735, 8112⟩, ⟨1079637713806042287953099, 8112⟩⟩

private lemma oddPrimeLeaf05Entries2Part0_fold :
    oddPrimeLeaf05Entries2Part0.foldl addEntrySummary oddPrimeLeaf05Acc4 = oddPrimeLeaf05Acc5 := rfl

private lemma oddPrimeLeaf05Entries2Part0_all :
    oddPrimeLeaf05Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf05Acc6 : TreeSummary :=
  ⟨227, 463, 42, ⟨2371160201016346285, 8128⟩, ⟨7601568566874149, 8128⟩, ⟨7627209417526378, 8128⟩, ⟨1062882076679440237005106, 8112⟩, ⟨1062882076679440239374729, 8112⟩⟩

private lemma oddPrimeLeaf05Entries2Part1_fold :
    oddPrimeLeaf05Entries2Part1.foldl addEntrySummary oddPrimeLeaf05Acc5 = oddPrimeLeaf05Acc6 := rfl

private lemma oddPrimeLeaf05Entries2Part1_all :
    oddPrimeLeaf05Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf05Entries3_fold :
    oddPrimeLeaf05Entries3.foldl addEntrySummary oddPrimeLeaf05Acc6 = oddPrimeLeaf05Summary := rfl

private lemma oddPrimeLeaf05Entries3_all :
    oddPrimeLeaf05Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf05_summary : leafSummary oddPrimeLeaf05Entries = oddPrimeLeaf05Summary := by
  change oddPrimeLeaf05Entries.foldl addEntrySummary oddPrimeLeaf05Init = oddPrimeLeaf05Summary
  simp only [oddPrimeLeaf05Entries, oddPrimeLeaf05Entries0, oddPrimeLeaf05Entries1, oddPrimeLeaf05Entries2, List.foldl_append,
    oddPrimeLeaf05Entries0Part0_fold, oddPrimeLeaf05Entries0Part1_fold, oddPrimeLeaf05Entries1Part0_fold,
    oddPrimeLeaf05Entries1Part1_fold, oddPrimeLeaf05Entries2Part0_fold, oddPrimeLeaf05Entries2Part1_fold,
    oddPrimeLeaf05Entries3_fold]

private lemma oddPrimeLeaf05_all : oddPrimeLeaf05Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf05Entries, oddPrimeLeaf05Entries0, oddPrimeLeaf05Entries1, oddPrimeLeaf05Entries2, List.all_append,
    oddPrimeLeaf05Entries0Part0_all, oddPrimeLeaf05Entries0Part1_all, oddPrimeLeaf05Entries1Part0_all,
    oddPrimeLeaf05Entries1Part1_all, oddPrimeLeaf05Entries2Part0_all, oddPrimeLeaf05Entries2Part1_all,
    oddPrimeLeaf05Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf05_ne_nil : oddPrimeLeaf05Entries ≠ [] := by
  simp only [oddPrimeLeaf05Entries, oddPrimeLeaf05Entries0, oddPrimeLeaf05Entries1, oddPrimeLeaf05Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf05_strict :
    isStrictIncList (oddPrimeLeaf05Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf05Entries, oddPrimeLeaf05Entries0, oddPrimeLeaf05Entries1, oddPrimeLeaf05Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf05Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf05Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf05Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf05Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf05Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf05Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf05Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf05Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf05Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf05Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf05Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf05Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf05Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf05Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf05Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf05Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf05Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf05Entries1Part1.map (·.p) ++ (oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf05Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries1Part1.map (·.p) ++ (oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf05Entries1Part0.map (·.p) ++ (oddPrimeLeaf05Entries1Part1.map (·.p) ++ (oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf05Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries1Part0.map (·.p) ++ (oddPrimeLeaf05Entries1Part1.map (·.p) ++ (oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf05Entries0Part1.map (·.p) ++ (oddPrimeLeaf05Entries1Part0.map (·.p) ++ (oddPrimeLeaf05Entries1Part1.map (·.p) ++ (oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf05Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf05Entries0Part1.map (·.p) ++ (oddPrimeLeaf05Entries1Part0.map (·.p) ++ (oddPrimeLeaf05Entries1Part1.map (·.p) ++ (oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf05Entries0Part0.map (·.p) ++ (oddPrimeLeaf05Entries0Part1.map (·.p) ++ (oddPrimeLeaf05Entries1Part0.map (·.p) ++ (oddPrimeLeaf05Entries1Part1.map (·.p) ++ (oddPrimeLeaf05Entries2Part0.map (·.p) ++ (oddPrimeLeaf05Entries2Part1.map (·.p) ++ (oddPrimeLeaf05Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf05_ok : checkOddPrimeTree oddPrimeLeaf05 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf05Summary oddPrimeLeaf05Entries
    oddPrimeLeaf05_ne_nil oddPrimeLeaf05_summary oddPrimeLeaf05_all oddPrimeLeaf05_strict

def oddPrimeLeaf05PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk00Part5, PrimeTable.chunk01Part0, PrimeTable.chunk01Part1, PrimeTable.chunk01Part2]

lemma oddPrimeLeaf05_primes :
    (treeFlatten oddPrimeLeaf05).map (·.p) = oddPrimeLeaf05PrimeParts.flatten := by
  change oddPrimeLeaf05Entries.map (·.p) = oddPrimeLeaf05PrimeParts.flatten
  simp only [oddPrimeLeaf05Entries, oddPrimeLeaf05PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf05Entries0_map, oddPrimeLeaf05Entries1_map, oddPrimeLeaf05Entries2_map, oddPrimeLeaf05Entries3_map]

lemma oddPrimeNode00To05_ok : checkOddPrimeTree oddPrimeNode00To05 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode00To05Summary oddPrimeLeaf00 oddPrimeLeaf05
    (by decide) rfl oddPrimeLeaf00_ok oddPrimeLeaf05_ok

def oddPrimeNode00To05PrimeParts : List (List ℕ) :=
  oddPrimeLeaf00PrimeParts ++ oddPrimeLeaf05PrimeParts

lemma oddPrimeNode00To05_primes :
    (treeFlatten oddPrimeNode00To05).map (·.p) = oddPrimeNode00To05PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode00To05Summary oddPrimeLeaf00 oddPrimeLeaf05
    oddPrimeLeaf00PrimeParts oddPrimeLeaf05PrimeParts
    oddPrimeLeaf00_primes oddPrimeLeaf05_primes

private lemma oddPrimeLeaf10Entries0_map :
    oddPrimeLeaf10Entries0.map (·.p) = PrimeTable.chunk01Part3 := rfl

private lemma oddPrimeLeaf10Entries1_map :
    oddPrimeLeaf10Entries1.map (·.p) = PrimeTable.chunk01Part4 := rfl

private lemma oddPrimeLeaf10Entries2_map :
    oddPrimeLeaf10Entries2.map (·.p) = PrimeTable.chunk02Part0 := rfl

private lemma oddPrimeLeaf10Entries3_map :
    oddPrimeLeaf10Entries3.map (·.p) = PrimeTable.chunk02Part1 := rfl

private def oddPrimeLeaf10Init : TreeSummary :=
  ⟨503, 503, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf10Acc1 : TreeSummary :=
  ⟨503, 563, 8, ⟨277818956502680376, 8128⟩, ⟨522827587594371, 8128⟩, ⟨523814856576305, 8128⟩, ⟨1190838166989953412674247, 8112⟩, ⟨1190838166989953413191671, 8112⟩⟩

private lemma oddPrimeLeaf10Entries0Part0_fold :
    oddPrimeLeaf10Entries0Part0.foldl addEntrySummary oddPrimeLeaf10Init = oddPrimeLeaf10Acc1 := rfl

private lemma oddPrimeLeaf10Entries0Part0_all :
    oddPrimeLeaf10Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf10Acc2 : TreeSummary :=
  ⟨503, 601, 15, ⟨498915022543536685, 8128⟩, ⟨900912567597409, 8128⟩, ⟨902547769495272, 8128⟩, ⟨1176638309160847862334605, 8112⟩, ⟨1176638309160847863293130, 8112⟩⟩

private lemma oddPrimeLeaf10Entries0Part1_fold :
    oddPrimeLeaf10Entries0Part1.foldl addEntrySummary oddPrimeLeaf10Acc1 = oddPrimeLeaf10Acc2 := rfl

private lemma oddPrimeLeaf10Entries0Part1_all :
    oddPrimeLeaf10Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf10Acc3 : TreeSummary :=
  ⟨503, 647, 23, ⟨734684207882529543, 8128⟩, ⟨1277178685380090, 8128⟩, ⟨1279415644155643, 8128⟩, ⟨1161683426736957426463942, 8112⟩, ⟨1161683426736957427914898, 8112⟩⟩

private lemma oddPrimeLeaf10Entries1Part0_fold :
    oddPrimeLeaf10Entries1Part0.foldl addEntrySummary oddPrimeLeaf10Acc2 = oddPrimeLeaf10Acc3 := rfl

private lemma oddPrimeLeaf10Entries1Part0_all :
    oddPrimeLeaf10Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf10Acc4 : TreeSummary :=
  ⟨503, 659, 25, ⟨791011325604384936, 8128⟩, ⟨1363046788441097, 8128⟩, ⟨1365414851803404, 8128⟩, ⟨1158138935143173797617606, 8112⟩, ⟨1158138935143173799189895, 8112⟩⟩

private lemma oddPrimeLeaf10Entries1Part1_fold :
    oddPrimeLeaf10Entries1Part1.foldl addEntrySummary oddPrimeLeaf10Acc3 = oddPrimeLeaf10Acc4 := rfl

private lemma oddPrimeLeaf10Entries1Part1_all :
    oddPrimeLeaf10Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf10Acc5 : TreeSummary :=
  ⟨503, 719, 33, ⟨1005581015255937295, 8128⟩, ⟨1674791495979781, 8128⟩, ⟨1677613463322227, 8128⟩, ⟨1144735989910344433288486, 8112⟩, ⟨1144735989910344435339763, 8112⟩⟩

private lemma oddPrimeLeaf10Entries2Part0_fold :
    oddPrimeLeaf10Entries2Part0.foldl addEntrySummary oddPrimeLeaf10Acc4 = oddPrimeLeaf10Acc5 := rfl

private lemma oddPrimeLeaf10Entries2Part0_all :
    oddPrimeLeaf10Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf10Acc6 : TreeSummary :=
  ⟨503, 761, 40, ⟨1179314798505809672, 8128⟩, ⟨1908283692656550, 8128⟩, ⟨1911419964297106, 8128⟩, ⟨1133998138340721534135961, 8112⟩, ⟨1133998138340721536598903, 8112⟩⟩

private lemma oddPrimeLeaf10Entries2Part1_fold :
    oddPrimeLeaf10Entries2Part1.foldl addEntrySummary oddPrimeLeaf10Acc5 = oddPrimeLeaf10Acc6 := rfl

private lemma oddPrimeLeaf10Entries2Part1_all :
    oddPrimeLeaf10Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf10Entries3_fold :
    oddPrimeLeaf10Entries3.foldl addEntrySummary oddPrimeLeaf10Acc6 = oddPrimeLeaf10Summary := rfl

private lemma oddPrimeLeaf10Entries3_all :
    oddPrimeLeaf10Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf10_summary : leafSummary oddPrimeLeaf10Entries = oddPrimeLeaf10Summary := by
  change oddPrimeLeaf10Entries.foldl addEntrySummary oddPrimeLeaf10Init = oddPrimeLeaf10Summary
  simp only [oddPrimeLeaf10Entries, oddPrimeLeaf10Entries0, oddPrimeLeaf10Entries1, oddPrimeLeaf10Entries2, List.foldl_append,
    oddPrimeLeaf10Entries0Part0_fold, oddPrimeLeaf10Entries0Part1_fold, oddPrimeLeaf10Entries1Part0_fold,
    oddPrimeLeaf10Entries1Part1_fold, oddPrimeLeaf10Entries2Part0_fold, oddPrimeLeaf10Entries2Part1_fold,
    oddPrimeLeaf10Entries3_fold]

private lemma oddPrimeLeaf10_all : oddPrimeLeaf10Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf10Entries, oddPrimeLeaf10Entries0, oddPrimeLeaf10Entries1, oddPrimeLeaf10Entries2, List.all_append,
    oddPrimeLeaf10Entries0Part0_all, oddPrimeLeaf10Entries0Part1_all, oddPrimeLeaf10Entries1Part0_all,
    oddPrimeLeaf10Entries1Part1_all, oddPrimeLeaf10Entries2Part0_all, oddPrimeLeaf10Entries2Part1_all,
    oddPrimeLeaf10Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf10_ne_nil : oddPrimeLeaf10Entries ≠ [] := by
  simp only [oddPrimeLeaf10Entries, oddPrimeLeaf10Entries0, oddPrimeLeaf10Entries1, oddPrimeLeaf10Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf10_strict :
    isStrictIncList (oddPrimeLeaf10Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf10Entries, oddPrimeLeaf10Entries0, oddPrimeLeaf10Entries1, oddPrimeLeaf10Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf10Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf10Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf10Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf10Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf10Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf10Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf10Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf10Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf10Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf10Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf10Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf10Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf10Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf10Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf10Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf10Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf10Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf10Entries1Part1.map (·.p) ++ (oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf10Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries1Part1.map (·.p) ++ (oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf10Entries1Part0.map (·.p) ++ (oddPrimeLeaf10Entries1Part1.map (·.p) ++ (oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf10Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries1Part0.map (·.p) ++ (oddPrimeLeaf10Entries1Part1.map (·.p) ++ (oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf10Entries0Part1.map (·.p) ++ (oddPrimeLeaf10Entries1Part0.map (·.p) ++ (oddPrimeLeaf10Entries1Part1.map (·.p) ++ (oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf10Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf10Entries0Part1.map (·.p) ++ (oddPrimeLeaf10Entries1Part0.map (·.p) ++ (oddPrimeLeaf10Entries1Part1.map (·.p) ++ (oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf10Entries0Part0.map (·.p) ++ (oddPrimeLeaf10Entries0Part1.map (·.p) ++ (oddPrimeLeaf10Entries1Part0.map (·.p) ++ (oddPrimeLeaf10Entries1Part1.map (·.p) ++ (oddPrimeLeaf10Entries2Part0.map (·.p) ++ (oddPrimeLeaf10Entries2Part1.map (·.p) ++ (oddPrimeLeaf10Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf10_ok : checkOddPrimeTree oddPrimeLeaf10 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf10Summary oddPrimeLeaf10Entries
    oddPrimeLeaf10_ne_nil oddPrimeLeaf10_summary oddPrimeLeaf10_all oddPrimeLeaf10_strict

def oddPrimeLeaf10PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk01Part3, PrimeTable.chunk01Part4, PrimeTable.chunk02Part0, PrimeTable.chunk02Part1]

lemma oddPrimeLeaf10_primes :
    (treeFlatten oddPrimeLeaf10).map (·.p) = oddPrimeLeaf10PrimeParts.flatten := by
  change oddPrimeLeaf10Entries.map (·.p) = oddPrimeLeaf10PrimeParts.flatten
  simp only [oddPrimeLeaf10Entries, oddPrimeLeaf10PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf10Entries0_map, oddPrimeLeaf10Entries1_map, oddPrimeLeaf10Entries2_map, oddPrimeLeaf10Entries3_map]

private lemma oddPrimeLeaf15Entries0_map :
    oddPrimeLeaf15Entries0.map (·.p) = PrimeTable.chunk02Part2 := rfl

private lemma oddPrimeLeaf15Entries1_map :
    oddPrimeLeaf15Entries1.map (·.p) = PrimeTable.chunk02Part3 := rfl

private lemma oddPrimeLeaf15Entries2_map :
    oddPrimeLeaf15Entries2.map (·.p) = PrimeTable.chunk02Part4 := rfl

private lemma oddPrimeLeaf15Entries3_map :
    oddPrimeLeaf15Entries3.map (·.p) = PrimeTable.chunk03Part0 := rfl

private def oddPrimeLeaf15Init : TreeSummary :=
  ⟨823, 823, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf15Acc1 : TreeSummary :=
  ⟨823, 863, 8, ⟨175166091516597032, 8128⟩, ⟨207737169762882, 8128⟩, ⟨207983906200468, 8128⟩, ⟨1197493710631917776756513, 8112⟩, ⟨1197493710631917777276467, 8112⟩⟩

private lemma oddPrimeLeaf15Entries0Part0_fold :
    oddPrimeLeaf15Entries0Part0.foldl addEntrySummary oddPrimeLeaf15Init = oddPrimeLeaf15Acc1 := rfl

private lemma oddPrimeLeaf15Entries0Part0_all :
    oddPrimeLeaf15Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf15Acc2 : TreeSummary :=
  ⟨823, 919, 15, ⟨319647440903182659, 8128⟩, ⟨369266217330300, 8128⟩, ⟨369693798233171, 8128⟩, ⟨1188145944300695486006903, 8112⟩, ⟨1188145944300695486974176, 8112⟩⟩

private lemma oddPrimeLeaf15Entries0Part1_fold :
    oddPrimeLeaf15Entries0Part1.foldl addEntrySummary oddPrimeLeaf15Acc1 = oddPrimeLeaf15Acc2 := rfl

private lemma oddPrimeLeaf15Entries0Part1_all :
    oddPrimeLeaf15Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf15Acc3 : TreeSummary :=
  ⟨823, 977, 23, ⟨474747837909150951, 8128⟩, ⟨532152861646566, 8128⟩, ⟨532751735667364, 8128⟩, ⟨1178192671457481215244782, 8112⟩, ⟨1178192671457481216715459, 8112⟩⟩

private lemma oddPrimeLeaf15Entries1Part0_fold :
    oddPrimeLeaf15Entries1Part0.foldl addEntrySummary oddPrimeLeaf15Acc2 = oddPrimeLeaf15Acc3 := rfl

private lemma oddPrimeLeaf15Entries1Part0_all :
    oddPrimeLeaf15Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf15Acc4 : TreeSummary :=
  ⟨823, 1021, 30, ⟨603420578156546091, 8128⟩, ⟨660268414899106, 8128⟩, ⟨660995000222409, 8128⟩, ⟨1169998876309899078214666, 8112⟩, ⟨1169998876309899080119545, 8112⟩⟩

private lemma oddPrimeLeaf15Entries1Part1_fold :
    oddPrimeLeaf15Entries1Part1.foldl addEntrySummary oddPrimeLeaf15Acc3 = oddPrimeLeaf15Acc4 := rfl

private lemma oddPrimeLeaf15Entries1Part1_all :
    oddPrimeLeaf15Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf15Acc5 : TreeSummary :=
  ⟨823, 1069, 38, ⟨744191039436067361, 8128⟩, ⟨794442745454911, 8128⟩, ⟨795297360789438, 8128⟩, ⟨1161100153442030832783852, 8112⟩, ⟨1161100153442030835178277, 8112⟩⟩

private lemma oddPrimeLeaf15Entries2_fold :
    oddPrimeLeaf15Entries2.foldl addEntrySummary oddPrimeLeaf15Acc4 = oddPrimeLeaf15Acc5 := rfl

private lemma oddPrimeLeaf15Entries2_all :
    oddPrimeLeaf15Entries2.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf15Acc6 : TreeSummary :=
  ⟨823, 1123, 46, ⟨878182510803877930, 8128⟩, ⟨916005935168896, 8128⟩, ⟨916970951424472, 8128⟩, ⟨1152693031941839033485880, 8112⟩, ⟨1152693031941839036363333, 8112⟩⟩

private lemma oddPrimeLeaf15Entries3Part0_fold :
    oddPrimeLeaf15Entries3Part0.foldl addEntrySummary oddPrimeLeaf15Acc5 = oddPrimeLeaf15Acc6 := rfl

private lemma oddPrimeLeaf15Entries3Part0_all :
    oddPrimeLeaf15Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf15Entries3Part1_fold :
    oddPrimeLeaf15Entries3Part1.foldl addEntrySummary oddPrimeLeaf15Acc6 = oddPrimeLeaf15Summary := rfl

private lemma oddPrimeLeaf15Entries3Part1_all :
    oddPrimeLeaf15Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf15_summary : leafSummary oddPrimeLeaf15Entries = oddPrimeLeaf15Summary := by
  change oddPrimeLeaf15Entries.foldl addEntrySummary oddPrimeLeaf15Init = oddPrimeLeaf15Summary
  simp only [oddPrimeLeaf15Entries, oddPrimeLeaf15Entries0, oddPrimeLeaf15Entries1, oddPrimeLeaf15Entries3, List.foldl_append,
    oddPrimeLeaf15Entries0Part0_fold, oddPrimeLeaf15Entries0Part1_fold, oddPrimeLeaf15Entries1Part0_fold,
    oddPrimeLeaf15Entries1Part1_fold, oddPrimeLeaf15Entries2_fold, oddPrimeLeaf15Entries3Part0_fold,
    oddPrimeLeaf15Entries3Part1_fold]

private lemma oddPrimeLeaf15_all : oddPrimeLeaf15Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf15Entries, oddPrimeLeaf15Entries0, oddPrimeLeaf15Entries1, oddPrimeLeaf15Entries3, List.all_append,
    oddPrimeLeaf15Entries0Part0_all, oddPrimeLeaf15Entries0Part1_all, oddPrimeLeaf15Entries1Part0_all,
    oddPrimeLeaf15Entries1Part1_all, oddPrimeLeaf15Entries2_all, oddPrimeLeaf15Entries3Part0_all,
    oddPrimeLeaf15Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf15_ne_nil : oddPrimeLeaf15Entries ≠ [] := by
  simp only [oddPrimeLeaf15Entries, oddPrimeLeaf15Entries0, oddPrimeLeaf15Entries1, oddPrimeLeaf15Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf15_strict :
    isStrictIncList (oddPrimeLeaf15Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf15Entries, oddPrimeLeaf15Entries0, oddPrimeLeaf15Entries1, oddPrimeLeaf15Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf15Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf15Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf15Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf15Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf15Entries2.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf15Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf15Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf15Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf15Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf15Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf15Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries2.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf15Entries2.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf15Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf15Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf15Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf15Entries2.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf15Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf15Entries1Part1.map (·.p) ++ (oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf15Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries1Part1.map (·.p) ++ (oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf15Entries1Part0.map (·.p) ++ (oddPrimeLeaf15Entries1Part1.map (·.p) ++ (oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf15Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries1Part0.map (·.p) ++ (oddPrimeLeaf15Entries1Part1.map (·.p) ++ (oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf15Entries0Part1.map (·.p) ++ (oddPrimeLeaf15Entries1Part0.map (·.p) ++ (oddPrimeLeaf15Entries1Part1.map (·.p) ++ (oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf15Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf15Entries0Part1.map (·.p) ++ (oddPrimeLeaf15Entries1Part0.map (·.p) ++ (oddPrimeLeaf15Entries1Part1.map (·.p) ++ (oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf15Entries0Part0.map (·.p) ++ (oddPrimeLeaf15Entries0Part1.map (·.p) ++ (oddPrimeLeaf15Entries1Part0.map (·.p) ++ (oddPrimeLeaf15Entries1Part1.map (·.p) ++ (oddPrimeLeaf15Entries2.map (·.p) ++ (oddPrimeLeaf15Entries3Part0.map (·.p) ++ (oddPrimeLeaf15Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf15_ok : checkOddPrimeTree oddPrimeLeaf15 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf15Summary oddPrimeLeaf15Entries
    oddPrimeLeaf15_ne_nil oddPrimeLeaf15_summary oddPrimeLeaf15_all oddPrimeLeaf15_strict

def oddPrimeLeaf15PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk02Part2, PrimeTable.chunk02Part3, PrimeTable.chunk02Part4, PrimeTable.chunk03Part0]

lemma oddPrimeLeaf15_primes :
    (treeFlatten oddPrimeLeaf15).map (·.p) = oddPrimeLeaf15PrimeParts.flatten := by
  change oddPrimeLeaf15Entries.map (·.p) = oddPrimeLeaf15PrimeParts.flatten
  simp only [oddPrimeLeaf15Entries, oddPrimeLeaf15PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf15Entries0_map, oddPrimeLeaf15Entries1_map, oddPrimeLeaf15Entries2_map, oddPrimeLeaf15Entries3_map]

lemma oddPrimeNode10To15_ok : checkOddPrimeTree oddPrimeNode10To15 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode10To15Summary oddPrimeLeaf10 oddPrimeLeaf15
    (by decide) rfl oddPrimeLeaf10_ok oddPrimeLeaf15_ok

def oddPrimeNode10To15PrimeParts : List (List ℕ) :=
  oddPrimeLeaf10PrimeParts ++ oddPrimeLeaf15PrimeParts

lemma oddPrimeNode10To15_primes :
    (treeFlatten oddPrimeNode10To15).map (·.p) = oddPrimeNode10To15PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode10To15Summary oddPrimeLeaf10 oddPrimeLeaf15
    oddPrimeLeaf10PrimeParts oddPrimeLeaf15PrimeParts
    oddPrimeLeaf10_primes oddPrimeLeaf15_primes

lemma oddPrimeNode00To15_ok : checkOddPrimeTree oddPrimeNode00To15 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode00To15Summary oddPrimeNode00To05 oddPrimeNode10To15
    (by decide) rfl oddPrimeNode00To05_ok oddPrimeNode10To15_ok

def oddPrimeNode00To15PrimeParts : List (List ℕ) :=
  oddPrimeNode00To05PrimeParts ++ oddPrimeNode10To15PrimeParts

lemma oddPrimeNode00To15_primes :
    (treeFlatten oddPrimeNode00To15).map (·.p) = oddPrimeNode00To15PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode00To15Summary oddPrimeNode00To05 oddPrimeNode10To15
    oddPrimeNode00To05PrimeParts oddPrimeNode10To15PrimeParts
    oddPrimeNode00To05_primes oddPrimeNode10To15_primes

private lemma oddPrimeLeaf20Entries0_map :
    oddPrimeLeaf20Entries0.map (·.p) = PrimeTable.chunk03Part1 := rfl

private lemma oddPrimeLeaf20Entries1_map :
    oddPrimeLeaf20Entries1.map (·.p) = PrimeTable.chunk03Part2 := rfl

private lemma oddPrimeLeaf20Entries2_map :
    oddPrimeLeaf20Entries2.map (·.p) = PrimeTable.chunk03Part3 := rfl

private lemma oddPrimeLeaf20Entries3_map :
    oddPrimeLeaf20Entries3.map (·.p) = PrimeTable.chunk03Part4 := rfl

private def oddPrimeLeaf20Init : TreeSummary :=
  ⟨1151, 1151, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf20Acc1 : TreeSummary :=
  ⟨1151, 1201, 8, ⟨125729212759473227, 8128⟩, ⟨107050152714734, 8128⟩, ⟨107141396426395, 8128⟩, ⟨1200710557655570403918883, 8112⟩, ⟨1200710557655570404440059, 8112⟩⟩

private lemma oddPrimeLeaf20Entries0Part0_fold :
    oddPrimeLeaf20Entries0Part0.foldl addEntrySummary oddPrimeLeaf20Init = oddPrimeLeaf20Acc1 := rfl

private lemma oddPrimeLeaf20Entries0Part0_all :
    oddPrimeLeaf20Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf20Acc2 : TreeSummary :=
  ⟨1151, 1249, 15, ⟨230939580294276404, 8128⟩, ⟨192711009785250, 8128⟩, ⟨192872060143222, 8128⟩, ⟨1193879062895167195705478, 8112⟩, ⟨1193879062895167196677107, 8112⟩⟩

private lemma oddPrimeLeaf20Entries0Part1_fold :
    oddPrimeLeaf20Entries0Part1.foldl addEntrySummary oddPrimeLeaf20Acc1 = oddPrimeLeaf20Acc2 := rfl

private lemma oddPrimeLeaf20Entries0Part1_all :
    oddPrimeLeaf20Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf20Acc3 : TreeSummary :=
  ⟨1151, 1301, 23, ⟨345928142641017647, 8128⟩, ⟨282247966941845, 8128⟩, ⟨282478797092710, 8128⟩, ⟨1186457231095350096736011, 8112⟩, ⟨1186457231095350098216553, 8112⟩⟩

private lemma oddPrimeLeaf20Entries1Part0_fold :
    oddPrimeLeaf20Entries1Part0.foldl addEntrySummary oddPrimeLeaf20Acc2 = oddPrimeLeaf20Acc3 := rfl

private lemma oddPrimeLeaf20Entries1Part0_all :
    oddPrimeLeaf20Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf20Acc4 : TreeSummary :=
  ⟨1151, 1367, 30, ⟨443171138906634988, 8128⟩, ⟨355446507621074, 8128⟩, ⟨355732495038659, 8128⟩, ⟨1180216870365111859737766, 8112⟩, ⟨1180216870365111861658723, 8112⟩⟩

private lemma oddPrimeLeaf20Entries1Part1_fold :
    oddPrimeLeaf20Entries1Part1.foldl addEntrySummary oddPrimeLeaf20Acc3 = oddPrimeLeaf20Acc4 := rfl

private lemma oddPrimeLeaf20Entries1Part1_all :
    oddPrimeLeaf20Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf20Acc5 : TreeSummary :=
  ⟨1151, 1433, 38, ⟨547988062189732093, 8128⟩, ⟨429859178140025, 8128⟩, ⟨430198043419477, 8128⟩, ⟨1173527363499563368819218, 8112⟩, ⟨1173527363499563371238593, 8112⟩⟩

private lemma oddPrimeLeaf20Entries2Part0_fold :
    oddPrimeLeaf20Entries2Part0.foldl addEntrySummary oddPrimeLeaf20Acc4 = oddPrimeLeaf20Acc5 := rfl

private lemma oddPrimeLeaf20Entries2Part0_all :
    oddPrimeLeaf20Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf20Acc6 : TreeSummary :=
  ⟨1151, 1481, 45, ⟨636664373557253145, 8128⟩, ⟨490719685072190, 8128⟩, ⟨491100352422197, 8128⟩, ⟨1167897647382982924990355, 8112⟩, ⟨1167897647382982927841618, 8112⟩⟩

private lemma oddPrimeLeaf20Entries2Part1_fold :
    oddPrimeLeaf20Entries2Part1.foldl addEntrySummary oddPrimeLeaf20Acc5 = oddPrimeLeaf20Acc6 := rfl

private lemma oddPrimeLeaf20Entries2Part1_all :
    oddPrimeLeaf20Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf20Entries3_fold :
    oddPrimeLeaf20Entries3.foldl addEntrySummary oddPrimeLeaf20Acc6 = oddPrimeLeaf20Summary := rfl

private lemma oddPrimeLeaf20Entries3_all :
    oddPrimeLeaf20Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf20_summary : leafSummary oddPrimeLeaf20Entries = oddPrimeLeaf20Summary := by
  change oddPrimeLeaf20Entries.foldl addEntrySummary oddPrimeLeaf20Init = oddPrimeLeaf20Summary
  simp only [oddPrimeLeaf20Entries, oddPrimeLeaf20Entries0, oddPrimeLeaf20Entries1, oddPrimeLeaf20Entries2, List.foldl_append,
    oddPrimeLeaf20Entries0Part0_fold, oddPrimeLeaf20Entries0Part1_fold, oddPrimeLeaf20Entries1Part0_fold,
    oddPrimeLeaf20Entries1Part1_fold, oddPrimeLeaf20Entries2Part0_fold, oddPrimeLeaf20Entries2Part1_fold,
    oddPrimeLeaf20Entries3_fold]

private lemma oddPrimeLeaf20_all : oddPrimeLeaf20Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf20Entries, oddPrimeLeaf20Entries0, oddPrimeLeaf20Entries1, oddPrimeLeaf20Entries2, List.all_append,
    oddPrimeLeaf20Entries0Part0_all, oddPrimeLeaf20Entries0Part1_all, oddPrimeLeaf20Entries1Part0_all,
    oddPrimeLeaf20Entries1Part1_all, oddPrimeLeaf20Entries2Part0_all, oddPrimeLeaf20Entries2Part1_all,
    oddPrimeLeaf20Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf20_ne_nil : oddPrimeLeaf20Entries ≠ [] := by
  simp only [oddPrimeLeaf20Entries, oddPrimeLeaf20Entries0, oddPrimeLeaf20Entries1, oddPrimeLeaf20Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf20_strict :
    isStrictIncList (oddPrimeLeaf20Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf20Entries, oddPrimeLeaf20Entries0, oddPrimeLeaf20Entries1, oddPrimeLeaf20Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf20Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf20Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf20Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf20Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf20Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf20Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf20Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf20Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf20Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf20Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf20Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf20Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf20Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf20Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf20Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf20Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf20Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf20Entries1Part1.map (·.p) ++ (oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf20Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries1Part1.map (·.p) ++ (oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf20Entries1Part0.map (·.p) ++ (oddPrimeLeaf20Entries1Part1.map (·.p) ++ (oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf20Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries1Part0.map (·.p) ++ (oddPrimeLeaf20Entries1Part1.map (·.p) ++ (oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf20Entries0Part1.map (·.p) ++ (oddPrimeLeaf20Entries1Part0.map (·.p) ++ (oddPrimeLeaf20Entries1Part1.map (·.p) ++ (oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf20Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf20Entries0Part1.map (·.p) ++ (oddPrimeLeaf20Entries1Part0.map (·.p) ++ (oddPrimeLeaf20Entries1Part1.map (·.p) ++ (oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf20Entries0Part0.map (·.p) ++ (oddPrimeLeaf20Entries0Part1.map (·.p) ++ (oddPrimeLeaf20Entries1Part0.map (·.p) ++ (oddPrimeLeaf20Entries1Part1.map (·.p) ++ (oddPrimeLeaf20Entries2Part0.map (·.p) ++ (oddPrimeLeaf20Entries2Part1.map (·.p) ++ (oddPrimeLeaf20Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf20_ok : checkOddPrimeTree oddPrimeLeaf20 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf20Summary oddPrimeLeaf20Entries
    oddPrimeLeaf20_ne_nil oddPrimeLeaf20_summary oddPrimeLeaf20_all oddPrimeLeaf20_strict

def oddPrimeLeaf20PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk03Part1, PrimeTable.chunk03Part2, PrimeTable.chunk03Part3, PrimeTable.chunk03Part4]

lemma oddPrimeLeaf20_primes :
    (treeFlatten oddPrimeLeaf20).map (·.p) = oddPrimeLeaf20PrimeParts.flatten := by
  change oddPrimeLeaf20Entries.map (·.p) = oddPrimeLeaf20PrimeParts.flatten
  simp only [oddPrimeLeaf20Entries, oddPrimeLeaf20PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf20Entries0_map, oddPrimeLeaf20Entries1_map, oddPrimeLeaf20Entries2_map, oddPrimeLeaf20Entries3_map]

private lemma oddPrimeLeaf25Entries0_map :
    oddPrimeLeaf25Entries0.map (·.p) = PrimeTable.chunk03Part5 := rfl

private lemma oddPrimeLeaf25Entries1_map :
    oddPrimeLeaf25Entries1.map (·.p) = PrimeTable.chunk04Part0 := rfl

private lemma oddPrimeLeaf25Entries2_map :
    oddPrimeLeaf25Entries2.map (·.p) = PrimeTable.chunk04Part1 := rfl

private lemma oddPrimeLeaf25Entries3_map :
    oddPrimeLeaf25Entries3.map (·.p) = PrimeTable.chunk04Part2 := rfl

private def oddPrimeLeaf25Init : TreeSummary :=
  ⟨1489, 1489, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf25Acc1 : TreeSummary :=
  ⟨1489, 1511, 4, ⟨49291410096375194, 8128⟩, ⟨32906827675499, 8128⟩, ⟨32928811541303, 8128⟩, ⟨1205698693223130912106531, 8112⟩, ⟨1205698693223130912368152, 8112⟩⟩

private lemma oddPrimeLeaf25Entries0_fold :
    oddPrimeLeaf25Entries0.foldl addEntrySummary oddPrimeLeaf25Init = oddPrimeLeaf25Acc1 := rfl

private lemma oddPrimeLeaf25Entries0_all :
    oddPrimeLeaf25Entries0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf25Acc2 : TreeSummary :=
  ⟨1489, 1571, 12, ⟨144602397074752977, 8128⟩, ⟨94430233589428, 8128⟩, ⟨94491960664633, 8128⟩, ⟨1199483129944902238527643, 8112⟩, ⟨1199483129944902239308453, 8112⟩⟩

private lemma oddPrimeLeaf25Entries1Part0_fold :
    oddPrimeLeaf25Entries1Part0.foldl addEntrySummary oddPrimeLeaf25Acc1 = oddPrimeLeaf25Acc2 := rfl

private lemma oddPrimeLeaf25Entries1Part0_all :
    oddPrimeLeaf25Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf25Acc3 : TreeSummary :=
  ⟨1489, 1613, 19, ⟨225441456215827684, 8128⟩, ⟨145010129838369, 8128⟩, ⟨145103525709819, 8128⟩, ⟨1194236503967122212726349, 8112⟩, ⟨1194236503967122213957211, 8112⟩⟩

private lemma oddPrimeLeaf25Entries1Part1_fold :
    oddPrimeLeaf25Entries1Part1.foldl addEntrySummary oddPrimeLeaf25Acc2 = oddPrimeLeaf25Acc3 := rfl

private lemma oddPrimeLeaf25Entries1Part1_all :
    oddPrimeLeaf25Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf25Acc4 : TreeSummary :=
  ⟨1489, 1669, 27, ⟨315219803294691066, 8128⟩, ⟨199602640821802, 8128⟩, ⟨199729258444739, 8128⟩, ⟨1188436642017401791321154, 8112⟩, ⟨1188436642017401793061761, 8112⟩⟩

private lemma oddPrimeLeaf25Entries2Part0_fold :
    oddPrimeLeaf25Entries2Part0.foldl addEntrySummary oddPrimeLeaf25Acc3 = oddPrimeLeaf25Acc4 := rfl

private lemma oddPrimeLeaf25Entries2Part0_all :
    oddPrimeLeaf25Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf25Acc5 : TreeSummary :=
  ⟨1489, 1733, 34, ⟨390750551814107175, 8128⟩, ⟨243760228039509, 8128⟩, ⟨243912678393154, 8128⟩, ⟨1183579083027524234731803, 8112⟩, ⟨1183579083027524236914698, 8112⟩⟩

private lemma oddPrimeLeaf25Entries2Part1_fold :
    oddPrimeLeaf25Entries2Part1.foldl addEntrySummary oddPrimeLeaf25Acc4 = oddPrimeLeaf25Acc5 := rfl

private lemma oddPrimeLeaf25Entries2Part1_all :
    oddPrimeLeaf25Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf25Acc6 : TreeSummary :=
  ⟨1489, 1789, 42, ⟨474323149913239136, 8128⟩, ⟨291066324571426, 8128⟩, ⟨291245570384535, 8128⟩, ⟨1178227518223635308432595, 8112⟩, ⟨1178227518223635311116891, 8112⟩⟩

private lemma oddPrimeLeaf25Entries3Part0_fold :
    oddPrimeLeaf25Entries3Part0.foldl addEntrySummary oddPrimeLeaf25Acc5 = oddPrimeLeaf25Acc6 := rfl

private lemma oddPrimeLeaf25Entries3Part0_all :
    oddPrimeLeaf25Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf25Entries3Part1_fold :
    oddPrimeLeaf25Entries3Part1.foldl addEntrySummary oddPrimeLeaf25Acc6 = oddPrimeLeaf25Summary := rfl

private lemma oddPrimeLeaf25Entries3Part1_all :
    oddPrimeLeaf25Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf25_summary : leafSummary oddPrimeLeaf25Entries = oddPrimeLeaf25Summary := by
  change oddPrimeLeaf25Entries.foldl addEntrySummary oddPrimeLeaf25Init = oddPrimeLeaf25Summary
  simp only [oddPrimeLeaf25Entries, oddPrimeLeaf25Entries1, oddPrimeLeaf25Entries2, oddPrimeLeaf25Entries3, List.foldl_append,
    oddPrimeLeaf25Entries0_fold, oddPrimeLeaf25Entries1Part0_fold, oddPrimeLeaf25Entries1Part1_fold,
    oddPrimeLeaf25Entries2Part0_fold, oddPrimeLeaf25Entries2Part1_fold, oddPrimeLeaf25Entries3Part0_fold,
    oddPrimeLeaf25Entries3Part1_fold]

private lemma oddPrimeLeaf25_all : oddPrimeLeaf25Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf25Entries, oddPrimeLeaf25Entries1, oddPrimeLeaf25Entries2, oddPrimeLeaf25Entries3, List.all_append,
    oddPrimeLeaf25Entries0_all, oddPrimeLeaf25Entries1Part0_all, oddPrimeLeaf25Entries1Part1_all,
    oddPrimeLeaf25Entries2Part0_all, oddPrimeLeaf25Entries2Part1_all, oddPrimeLeaf25Entries3Part0_all,
    oddPrimeLeaf25Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf25_ne_nil : oddPrimeLeaf25Entries ≠ [] := by
  simp only [oddPrimeLeaf25Entries, oddPrimeLeaf25Entries1, oddPrimeLeaf25Entries2, oddPrimeLeaf25Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf25_strict :
    isStrictIncList (oddPrimeLeaf25Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf25Entries, oddPrimeLeaf25Entries1, oddPrimeLeaf25Entries2, oddPrimeLeaf25Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf25Entries0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf25Entries1Part0.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf25Entries1Part1.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf25Entries2Part0.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf25Entries2Part1.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf25Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf25Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf25Entries0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf25Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf25Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf25Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf25Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf25Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf25Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf25Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf25Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf25Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf25Entries2Part0.map (·.p) ++ (oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf25Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries2Part0.map (·.p) ++ (oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf25Entries1Part1.map (·.p) ++ (oddPrimeLeaf25Entries2Part0.map (·.p) ++ (oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf25Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries1Part1.map (·.p) ++ (oddPrimeLeaf25Entries2Part0.map (·.p) ++ (oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf25Entries1Part0.map (·.p) ++ (oddPrimeLeaf25Entries1Part1.map (·.p) ++ (oddPrimeLeaf25Entries2Part0.map (·.p) ++ (oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf25Entries0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf25Entries1Part0.map (·.p) ++ (oddPrimeLeaf25Entries1Part1.map (·.p) ++ (oddPrimeLeaf25Entries2Part0.map (·.p) ++ (oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf25Entries0.map (·.p) ++ (oddPrimeLeaf25Entries1Part0.map (·.p) ++ (oddPrimeLeaf25Entries1Part1.map (·.p) ++ (oddPrimeLeaf25Entries2Part0.map (·.p) ++ (oddPrimeLeaf25Entries2Part1.map (·.p) ++ (oddPrimeLeaf25Entries3Part0.map (·.p) ++ (oddPrimeLeaf25Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf25_ok : checkOddPrimeTree oddPrimeLeaf25 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf25Summary oddPrimeLeaf25Entries
    oddPrimeLeaf25_ne_nil oddPrimeLeaf25_summary oddPrimeLeaf25_all oddPrimeLeaf25_strict

def oddPrimeLeaf25PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk03Part5, PrimeTable.chunk04Part0, PrimeTable.chunk04Part1, PrimeTable.chunk04Part2]

lemma oddPrimeLeaf25_primes :
    (treeFlatten oddPrimeLeaf25).map (·.p) = oddPrimeLeaf25PrimeParts.flatten := by
  change oddPrimeLeaf25Entries.map (·.p) = oddPrimeLeaf25PrimeParts.flatten
  simp only [oddPrimeLeaf25Entries, oddPrimeLeaf25PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf25Entries0_map, oddPrimeLeaf25Entries1_map, oddPrimeLeaf25Entries2_map, oddPrimeLeaf25Entries3_map]

lemma oddPrimeNode20To25_ok : checkOddPrimeTree oddPrimeNode20To25 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode20To25Summary oddPrimeLeaf20 oddPrimeLeaf25
    (by decide) rfl oddPrimeLeaf20_ok oddPrimeLeaf25_ok

def oddPrimeNode20To25PrimeParts : List (List ℕ) :=
  oddPrimeLeaf20PrimeParts ++ oddPrimeLeaf25PrimeParts

lemma oddPrimeNode20To25_primes :
    (treeFlatten oddPrimeNode20To25).map (·.p) = oddPrimeNode20To25PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode20To25Summary oddPrimeLeaf20 oddPrimeLeaf25
    oddPrimeLeaf20PrimeParts oddPrimeLeaf25PrimeParts
    oddPrimeLeaf20_primes oddPrimeLeaf25_primes

private lemma oddPrimeLeaf30Entries0_map :
    oddPrimeLeaf30Entries0.map (·.p) = PrimeTable.chunk04Part3 := rfl

private lemma oddPrimeLeaf30Entries1_map :
    oddPrimeLeaf30Entries1.map (·.p) = PrimeTable.chunk04Part4 := rfl

private lemma oddPrimeLeaf30Entries2_map :
    oddPrimeLeaf30Entries2.map (·.p) = PrimeTable.chunk05Part0 := rfl

private lemma oddPrimeLeaf30Entries3_map :
    oddPrimeLeaf30Entries3.map (·.p) = PrimeTable.chunk05Part1 := rfl

private def oddPrimeLeaf30Init : TreeSummary :=
  ⟨1861, 1861, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf30Acc1 : TreeSummary :=
  ⟨1861, 1901, 8, ⟨78656818810663871, 8128⟩, ⟨41903365910297, 8128⟩, ⟨41925702151461, 8128⟩, ⟨1203780572405119024161162, 8112⟩, ⟨1203780572405119024683504, 8112⟩⟩

private lemma oddPrimeLeaf30Entries0Part0_fold :
    oddPrimeLeaf30Entries0Part0.foldl addEntrySummary oddPrimeLeaf30Init = oddPrimeLeaf30Acc1 := rfl

private lemma oddPrimeLeaf30Entries0Part0_all :
    oddPrimeLeaf30Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf30Acc2 : TreeSummary :=
  ⟨1861, 1973, 15, ⟨145372632546367193, 8128⟩, ⟨76359584078735, 8128⟩, ⟨76399726995782, 8128⟩, ⟨1199433635773708110796636, 8112⟩, ⟨1199433635773708111772484, 8112⟩⟩

private lemma oddPrimeLeaf30Entries0Part1_fold :
    oddPrimeLeaf30Entries0Part1.foldl addEntrySummary oddPrimeLeaf30Acc1 = oddPrimeLeaf30Acc2 := rfl

private lemma oddPrimeLeaf30Entries0Part1_all :
    oddPrimeLeaf30Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf30Acc3 : TreeSummary :=
  ⟨1861, 1987, 17, ⟨163986980888753958, 8128⟩, ⟨85746623846866, 8128⟩, ⟨85791502966965, 8128⟩, ⟨1198223609599953098308693, 8112⟩, ⟨1198223609599953099413536, 8112⟩⟩

private lemma oddPrimeLeaf30Entries1_fold :
    oddPrimeLeaf30Entries1.foldl addEntrySummary oddPrimeLeaf30Acc2 = oddPrimeLeaf30Acc3 := rfl

private lemma oddPrimeLeaf30Entries1_all :
    oddPrimeLeaf30Entries1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf30Acc4 : TreeSummary :=
  ⟨1861, 2029, 25, ⟨237464702730775325, 8128⟩, ⟨122314793957105, 8128⟩, ⟨122377882018841, 8128⟩, ⟨1193459112120991728565476, 8112⟩, ⟨1193459112120991730183772, 8112⟩⟩

private lemma oddPrimeLeaf30Entries2Part0_fold :
    oddPrimeLeaf30Entries2Part0.foldl addEntrySummary oddPrimeLeaf30Acc3 = oddPrimeLeaf30Acc4 := rfl

private lemma oddPrimeLeaf30Entries2Part0_all :
    oddPrimeLeaf30Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf30Acc5 : TreeSummary :=
  ⟨1861, 2087, 32, ⟨299943725824451966, 8128⟩, ⟨152532926333121, 8128⟩, ⟨152610637454193, 8128⟩, ⟨1189422735318715036415304, 8112⟩, ⟨1189422735318715038479703, 8112⟩⟩

private lemma oddPrimeLeaf30Entries2Part1_fold :
    oddPrimeLeaf30Entries2Part1.foldl addEntrySummary oddPrimeLeaf30Acc4 = oddPrimeLeaf30Acc5 := rfl

private lemma oddPrimeLeaf30Entries2Part1_all :
    oddPrimeLeaf30Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf30Acc6 : TreeSummary :=
  ⟨1861, 2141, 40, ⟨369632813592604187, 8128⟩, ⟨185429042602795, 8128⟩, ⟨185522290448110, 8128⟩, ⟨1184936690811457730016431, 8112⟩, ⟨1184936690811457732587180, 8112⟩⟩

private lemma oddPrimeLeaf30Entries3Part0_fold :
    oddPrimeLeaf30Entries3Part0.foldl addEntrySummary oddPrimeLeaf30Acc5 = oddPrimeLeaf30Acc6 := rfl

private lemma oddPrimeLeaf30Entries3Part0_all :
    oddPrimeLeaf30Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf30Entries3Part1_fold :
    oddPrimeLeaf30Entries3Part1.foldl addEntrySummary oddPrimeLeaf30Acc6 = oddPrimeLeaf30Summary := rfl

private lemma oddPrimeLeaf30Entries3Part1_all :
    oddPrimeLeaf30Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf30_summary : leafSummary oddPrimeLeaf30Entries = oddPrimeLeaf30Summary := by
  change oddPrimeLeaf30Entries.foldl addEntrySummary oddPrimeLeaf30Init = oddPrimeLeaf30Summary
  simp only [oddPrimeLeaf30Entries, oddPrimeLeaf30Entries0, oddPrimeLeaf30Entries2, oddPrimeLeaf30Entries3, List.foldl_append,
    oddPrimeLeaf30Entries0Part0_fold, oddPrimeLeaf30Entries0Part1_fold, oddPrimeLeaf30Entries1_fold,
    oddPrimeLeaf30Entries2Part0_fold, oddPrimeLeaf30Entries2Part1_fold, oddPrimeLeaf30Entries3Part0_fold,
    oddPrimeLeaf30Entries3Part1_fold]

private lemma oddPrimeLeaf30_all : oddPrimeLeaf30Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf30Entries, oddPrimeLeaf30Entries0, oddPrimeLeaf30Entries2, oddPrimeLeaf30Entries3, List.all_append,
    oddPrimeLeaf30Entries0Part0_all, oddPrimeLeaf30Entries0Part1_all, oddPrimeLeaf30Entries1_all,
    oddPrimeLeaf30Entries2Part0_all, oddPrimeLeaf30Entries2Part1_all, oddPrimeLeaf30Entries3Part0_all,
    oddPrimeLeaf30Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf30_ne_nil : oddPrimeLeaf30Entries ≠ [] := by
  simp only [oddPrimeLeaf30Entries, oddPrimeLeaf30Entries0, oddPrimeLeaf30Entries2, oddPrimeLeaf30Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf30_strict :
    isStrictIncList (oddPrimeLeaf30Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf30Entries, oddPrimeLeaf30Entries0, oddPrimeLeaf30Entries2, oddPrimeLeaf30Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf30Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf30Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf30Entries1.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf30Entries2Part0.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf30Entries2Part1.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf30Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf30Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf30Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf30Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf30Entries1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf30Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf30Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf30Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf30Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf30Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf30Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf30Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf30Entries2Part0.map (·.p) ++ (oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf30Entries1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries2Part0.map (·.p) ++ (oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf30Entries1.map (·.p) ++ (oddPrimeLeaf30Entries2Part0.map (·.p) ++ (oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf30Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries1.map (·.p) ++ (oddPrimeLeaf30Entries2Part0.map (·.p) ++ (oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf30Entries0Part1.map (·.p) ++ (oddPrimeLeaf30Entries1.map (·.p) ++ (oddPrimeLeaf30Entries2Part0.map (·.p) ++ (oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf30Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf30Entries0Part1.map (·.p) ++ (oddPrimeLeaf30Entries1.map (·.p) ++ (oddPrimeLeaf30Entries2Part0.map (·.p) ++ (oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf30Entries0Part0.map (·.p) ++ (oddPrimeLeaf30Entries0Part1.map (·.p) ++ (oddPrimeLeaf30Entries1.map (·.p) ++ (oddPrimeLeaf30Entries2Part0.map (·.p) ++ (oddPrimeLeaf30Entries2Part1.map (·.p) ++ (oddPrimeLeaf30Entries3Part0.map (·.p) ++ (oddPrimeLeaf30Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf30_ok : checkOddPrimeTree oddPrimeLeaf30 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf30Summary oddPrimeLeaf30Entries
    oddPrimeLeaf30_ne_nil oddPrimeLeaf30_summary oddPrimeLeaf30_all oddPrimeLeaf30_strict

def oddPrimeLeaf30PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk04Part3, PrimeTable.chunk04Part4, PrimeTable.chunk05Part0, PrimeTable.chunk05Part1]

lemma oddPrimeLeaf30_primes :
    (treeFlatten oddPrimeLeaf30).map (·.p) = oddPrimeLeaf30PrimeParts.flatten := by
  change oddPrimeLeaf30Entries.map (·.p) = oddPrimeLeaf30PrimeParts.flatten
  simp only [oddPrimeLeaf30Entries, oddPrimeLeaf30PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf30Entries0_map, oddPrimeLeaf30Entries1_map, oddPrimeLeaf30Entries2_map, oddPrimeLeaf30Entries3_map]

private lemma oddPrimeLeaf35Entries0_map :
    oddPrimeLeaf35Entries0.map (·.p) = PrimeTable.chunk05Part2 := rfl

private lemma oddPrimeLeaf35Entries1_map :
    oddPrimeLeaf35Entries1.map (·.p) = PrimeTable.chunk05Part3 := rfl

private lemma oddPrimeLeaf35Entries2_map :
    oddPrimeLeaf35Entries2.map (·.p) = PrimeTable.chunk06Part0 := rfl

private lemma oddPrimeLeaf35Entries3_map :
    oddPrimeLeaf35Entries3.map (·.p) = PrimeTable.chunk06Part1 := rfl

private def oddPrimeLeaf35Init : TreeSummary :=
  ⟨2221, 2221, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf35Acc1 : TreeSummary :=
  ⟨2221, 2273, 8, ⟨65621417304378881, 8128⟩, ⟨29168478768871, 8128⟩, ⟨29181450574484, 8128⟩, ⟨1204631941538666247489842, 8112⟩, ⟨1204631941538666248012509, 8112⟩⟩

private lemma oddPrimeLeaf35Entries0Part0_fold :
    oddPrimeLeaf35Entries0Part0.foldl addEntrySummary oddPrimeLeaf35Init = oddPrimeLeaf35Acc1 := rfl

private lemma oddPrimeLeaf35Entries0Part0_all :
    oddPrimeLeaf35Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf35Acc2 : TreeSummary :=
  ⟨2221, 2333, 15, ⟨121752544776756231, 8128⟩, ⟨53559087050825, 8128⟩, ⟨53582662418410, 8128⟩, ⟨1200971174395196808430217, 8112⟩, ⟨1200971174395196809407234, 8112⟩⟩

private lemma oddPrimeLeaf35Entries0Part1_fold :
    oddPrimeLeaf35Entries0Part1.foldl addEntrySummary oddPrimeLeaf35Acc1 = oddPrimeLeaf35Acc2 := rfl

private lemma oddPrimeLeaf35Entries0Part1_all :
    oddPrimeLeaf35Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf35Acc3 : TreeSummary :=
  ⟨2221, 2381, 23, ⟨184366114794539609, 8128⟩, ⟨80115003242139, 8128⟩, ⟨80149846863521, 8128⟩, ⟨1196900780182326519939097, 8112⟩, ⟨1196900780182326521432106, 8112⟩⟩

private lemma oddPrimeLeaf35Entries1Part0_fold :
    oddPrimeLeaf35Entries1Part0.foldl addEntrySummary oddPrimeLeaf35Acc2 = oddPrimeLeaf35Acc3 := rfl

private lemma oddPrimeLeaf35Entries1Part0_all :
    oddPrimeLeaf35Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf35Acc4 : TreeSummary :=
  ⟨2221, 2423, 30, ⟨238145329839495764, 8128⟩, ⟨102504533789634, 8128⟩, ⟨102548702887459, 8128⟩, ⟨1193415719862887601765592, 8112⟩, ⟨1193415719862887603707316, 8112⟩⟩

private lemma oddPrimeLeaf35Entries1Part1_fold :
    oddPrimeLeaf35Entries1Part1.foldl addEntrySummary oddPrimeLeaf35Acc3 = oddPrimeLeaf35Acc4 := rfl

private lemma oddPrimeLeaf35Entries1Part1_all :
    oddPrimeLeaf35Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf35Acc5 : TreeSummary :=
  ⟨2221, 2503, 38, ⟨298090125632840918, 8128⟩, ⟨126845990236629, 8128⟩, ⟨126900048225578, 8128⟩, ⟨1189543088606313179222654, 8112⟩, ⟨1189543088606313181674178, 8112⟩⟩

private lemma oddPrimeLeaf35Entries2Part0_fold :
    oddPrimeLeaf35Entries2Part0.foldl addEntrySummary oddPrimeLeaf35Acc4 = oddPrimeLeaf35Acc5 := rfl

private lemma oddPrimeLeaf35Entries2Part0_all :
    oddPrimeLeaf35Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf35Acc6 : TreeSummary :=
  ⟨2221, 2557, 45, ⟨348917218483090936, 8128⟩, ⟨146845105968424, 8128⟩, ⟨146907036339910, 8128⟩, ⟨1186269358142951299743752, 8112⟩, ⟨1186269358142951302638869, 8112⟩⟩

private lemma oddPrimeLeaf35Entries2Part1_fold :
    oddPrimeLeaf35Entries2Part1.foldl addEntrySummary oddPrimeLeaf35Acc5 = oddPrimeLeaf35Acc6 := rfl

private lemma oddPrimeLeaf35Entries2Part1_all :
    oddPrimeLeaf35Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf35Entries3_fold :
    oddPrimeLeaf35Entries3.foldl addEntrySummary oddPrimeLeaf35Acc6 = oddPrimeLeaf35Summary := rfl

private lemma oddPrimeLeaf35Entries3_all :
    oddPrimeLeaf35Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf35_summary : leafSummary oddPrimeLeaf35Entries = oddPrimeLeaf35Summary := by
  change oddPrimeLeaf35Entries.foldl addEntrySummary oddPrimeLeaf35Init = oddPrimeLeaf35Summary
  simp only [oddPrimeLeaf35Entries, oddPrimeLeaf35Entries0, oddPrimeLeaf35Entries1, oddPrimeLeaf35Entries2, List.foldl_append,
    oddPrimeLeaf35Entries0Part0_fold, oddPrimeLeaf35Entries0Part1_fold, oddPrimeLeaf35Entries1Part0_fold,
    oddPrimeLeaf35Entries1Part1_fold, oddPrimeLeaf35Entries2Part0_fold, oddPrimeLeaf35Entries2Part1_fold,
    oddPrimeLeaf35Entries3_fold]

private lemma oddPrimeLeaf35_all : oddPrimeLeaf35Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf35Entries, oddPrimeLeaf35Entries0, oddPrimeLeaf35Entries1, oddPrimeLeaf35Entries2, List.all_append,
    oddPrimeLeaf35Entries0Part0_all, oddPrimeLeaf35Entries0Part1_all, oddPrimeLeaf35Entries1Part0_all,
    oddPrimeLeaf35Entries1Part1_all, oddPrimeLeaf35Entries2Part0_all, oddPrimeLeaf35Entries2Part1_all,
    oddPrimeLeaf35Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf35_ne_nil : oddPrimeLeaf35Entries ≠ [] := by
  simp only [oddPrimeLeaf35Entries, oddPrimeLeaf35Entries0, oddPrimeLeaf35Entries1, oddPrimeLeaf35Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf35_strict :
    isStrictIncList (oddPrimeLeaf35Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf35Entries, oddPrimeLeaf35Entries0, oddPrimeLeaf35Entries1, oddPrimeLeaf35Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf35Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf35Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf35Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf35Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf35Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf35Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf35Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf35Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf35Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf35Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf35Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf35Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf35Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf35Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf35Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf35Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf35Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf35Entries1Part1.map (·.p) ++ (oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf35Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries1Part1.map (·.p) ++ (oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf35Entries1Part0.map (·.p) ++ (oddPrimeLeaf35Entries1Part1.map (·.p) ++ (oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf35Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries1Part0.map (·.p) ++ (oddPrimeLeaf35Entries1Part1.map (·.p) ++ (oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf35Entries0Part1.map (·.p) ++ (oddPrimeLeaf35Entries1Part0.map (·.p) ++ (oddPrimeLeaf35Entries1Part1.map (·.p) ++ (oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf35Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf35Entries0Part1.map (·.p) ++ (oddPrimeLeaf35Entries1Part0.map (·.p) ++ (oddPrimeLeaf35Entries1Part1.map (·.p) ++ (oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf35Entries0Part0.map (·.p) ++ (oddPrimeLeaf35Entries0Part1.map (·.p) ++ (oddPrimeLeaf35Entries1Part0.map (·.p) ++ (oddPrimeLeaf35Entries1Part1.map (·.p) ++ (oddPrimeLeaf35Entries2Part0.map (·.p) ++ (oddPrimeLeaf35Entries2Part1.map (·.p) ++ (oddPrimeLeaf35Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf35_ok : checkOddPrimeTree oddPrimeLeaf35 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf35Summary oddPrimeLeaf35Entries
    oddPrimeLeaf35_ne_nil oddPrimeLeaf35_summary oddPrimeLeaf35_all oddPrimeLeaf35_strict

def oddPrimeLeaf35PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk05Part2, PrimeTable.chunk05Part3, PrimeTable.chunk06Part0, PrimeTable.chunk06Part1]

lemma oddPrimeLeaf35_primes :
    (treeFlatten oddPrimeLeaf35).map (·.p) = oddPrimeLeaf35PrimeParts.flatten := by
  change oddPrimeLeaf35Entries.map (·.p) = oddPrimeLeaf35PrimeParts.flatten
  simp only [oddPrimeLeaf35Entries, oddPrimeLeaf35PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf35Entries0_map, oddPrimeLeaf35Entries1_map, oddPrimeLeaf35Entries2_map, oddPrimeLeaf35Entries3_map]

lemma oddPrimeNode30To35_ok : checkOddPrimeTree oddPrimeNode30To35 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode30To35Summary oddPrimeLeaf30 oddPrimeLeaf35
    (by decide) rfl oddPrimeLeaf30_ok oddPrimeLeaf35_ok

def oddPrimeNode30To35PrimeParts : List (List ℕ) :=
  oddPrimeLeaf30PrimeParts ++ oddPrimeLeaf35PrimeParts

lemma oddPrimeNode30To35_primes :
    (treeFlatten oddPrimeNode30To35).map (·.p) = oddPrimeNode30To35PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode30To35Summary oddPrimeLeaf30 oddPrimeLeaf35
    oddPrimeLeaf30PrimeParts oddPrimeLeaf35PrimeParts
    oddPrimeLeaf30_primes oddPrimeLeaf35_primes

lemma oddPrimeNode20To35_ok : checkOddPrimeTree oddPrimeNode20To35 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode20To35Summary oddPrimeNode20To25 oddPrimeNode30To35
    (by decide) rfl oddPrimeNode20To25_ok oddPrimeNode30To35_ok

def oddPrimeNode20To35PrimeParts : List (List ℕ) :=
  oddPrimeNode20To25PrimeParts ++ oddPrimeNode30To35PrimeParts

lemma oddPrimeNode20To35_primes :
    (treeFlatten oddPrimeNode20To35).map (·.p) = oddPrimeNode20To35PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode20To35Summary oddPrimeNode20To25 oddPrimeNode30To35
    oddPrimeNode20To25PrimeParts oddPrimeNode30To35PrimeParts
    oddPrimeNode20To25_primes oddPrimeNode30To35_primes

lemma oddPrimeNode00To35_ok : checkOddPrimeTree oddPrimeNode00To35 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode00To35Summary oddPrimeNode00To15 oddPrimeNode20To35
    (by decide) rfl oddPrimeNode00To15_ok oddPrimeNode20To35_ok

def oddPrimeNode00To35PrimeParts : List (List ℕ) :=
  oddPrimeNode00To15PrimeParts ++ oddPrimeNode20To35PrimeParts

lemma oddPrimeNode00To35_primes :
    (treeFlatten oddPrimeNode00To35).map (·.p) = oddPrimeNode00To35PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode00To35Summary oddPrimeNode00To15 oddPrimeNode20To35
    oddPrimeNode00To15PrimeParts oddPrimeNode20To35PrimeParts
    oddPrimeNode00To15_primes oddPrimeNode20To35_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
