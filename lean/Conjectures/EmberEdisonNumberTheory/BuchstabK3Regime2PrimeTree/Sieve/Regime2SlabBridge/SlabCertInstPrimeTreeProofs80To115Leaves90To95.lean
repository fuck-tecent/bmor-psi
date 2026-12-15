import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData80To115

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf90Entries0_map :
    oddPrimeLeaf90Entries0.map (·.p) = PrimeTable.chunk14Part1 := rfl

private lemma oddPrimeLeaf90Entries1_map :
    oddPrimeLeaf90Entries1.map (·.p) = PrimeTable.chunk14Part2 := rfl

private lemma oddPrimeLeaf90Entries2_map :
    oddPrimeLeaf90Entries2.map (·.p) = PrimeTable.chunk14Part3 := rfl

private lemma oddPrimeLeaf90Entries3_map :
    oddPrimeLeaf90Entries3.map (·.p) = PrimeTable.chunk14Part4 := rfl

private def oddPrimeLeaf90Init : TreeSummary :=
  ⟨6551, 6551, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf90Acc1 : TreeSummary :=
  ⟨6551, 6599, 8, ⟨22463609520786886, 8128⟩, ⟨3418892268034, 8128⟩, ⟨3419412694696, 8128⟩, ⟨1207454428589116932324813, 8112⟩, ⟨1207454428589116932848548, 8112⟩⟩

private lemma oddPrimeLeaf90Entries0Part0_fold :
    oddPrimeLeaf90Entries0Part0.foldl addEntrySummary oddPrimeLeaf90Init = oddPrimeLeaf90Acc1 := rfl

private lemma oddPrimeLeaf90Entries0Part0_all :
    oddPrimeLeaf90Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf90Acc2 : TreeSummary :=
  ⟨6551, 6673, 15, ⟨41901497227868559, 8128⟩, ⟨6344525689790, 8128⟩, ⟨6345486530366, 8128⟩, ⟨1206182672066847752761413, 8112⟩, ⟨1206182672066847753742384, 8112⟩⟩

private lemma oddPrimeLeaf90Entries0Part1_fold :
    oddPrimeLeaf90Entries0Part1.foldl addEntrySummary oddPrimeLeaf90Acc1 = oddPrimeLeaf90Acc2 := rfl

private lemma oddPrimeLeaf90Entries0Part1_all :
    oddPrimeLeaf90Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf90Acc3 : TreeSummary :=
  ⟨6551, 6733, 23, ⟨63921016651163333, 8128⟩, ⟨9629588774228, 8128⟩, ⟨9631039785037, 8128⟩, ⟨1204743626971407651917255, 8112⟩, ⟨1204743626971407653419616, 8112⟩⟩

private lemma oddPrimeLeaf90Entries1Part0_fold :
    oddPrimeLeaf90Entries1Part0.foldl addEntrySummary oddPrimeLeaf90Acc2 = oddPrimeLeaf90Acc3 := rfl

private lemma oddPrimeLeaf90Entries1Part0_all :
    oddPrimeLeaf90Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf90Acc4 : TreeSummary :=
  ⟨6551, 6793, 30, ⟨82991380699526927, 8128⟩, ⟨12445631714022, 8128⟩, ⟨12447498622903, 8128⟩, ⟨1203498706853265822836211, 8112⟩, ⟨1203498706853265824793785, 8112⟩⟩

private lemma oddPrimeLeaf90Entries1Part1_fold :
    oddPrimeLeaf90Entries1Part1.foldl addEntrySummary oddPrimeLeaf90Acc3 = oddPrimeLeaf90Acc4 := rfl

private lemma oddPrimeLeaf90Entries1Part1_all :
    oddPrimeLeaf90Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf90Acc5 : TreeSummary :=
  ⟨6551, 6863, 38, ⟨104587190948621881, 8128⟩, ⟨15605498237355, 8128⟩, ⟨15607827564009, 8128⟩, ⟨1202090478847100240900034, 8112⟩, ⟨1202090478847100243376726, 8112⟩⟩

private lemma oddPrimeLeaf90Entries2Part0_fold :
    oddPrimeLeaf90Entries2Part0.foldl addEntrySummary oddPrimeLeaf90Acc4 = oddPrimeLeaf90Acc5 := rfl

private lemma oddPrimeLeaf90Entries2Part0_all :
    oddPrimeLeaf90Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf90Acc6 : TreeSummary :=
  ⟨6551, 6917, 45, ⟨123320800862912270, 8128⟩, ⟨18322970809835, 8128⟩, ⟨18325694389354, 8128⟩, ⟨1200870225825469142019778, 8112⟩, ⟨1200870225825469144949725, 8112⟩⟩

private lemma oddPrimeLeaf90Entries2Part1_fold :
    oddPrimeLeaf90Entries2Part1.foldl addEntrySummary oddPrimeLeaf90Acc5 = oddPrimeLeaf90Acc6 := rfl

private lemma oddPrimeLeaf90Entries2Part1_all :
    oddPrimeLeaf90Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf90Entries3_fold :
    oddPrimeLeaf90Entries3.foldl addEntrySummary oddPrimeLeaf90Acc6 = oddPrimeLeaf90Summary := rfl

private lemma oddPrimeLeaf90Entries3_all :
    oddPrimeLeaf90Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf90_summary : leafSummary oddPrimeLeaf90Entries = oddPrimeLeaf90Summary := by
  change oddPrimeLeaf90Entries.foldl addEntrySummary oddPrimeLeaf90Init = oddPrimeLeaf90Summary
  simp only [oddPrimeLeaf90Entries, oddPrimeLeaf90Entries0, oddPrimeLeaf90Entries1, oddPrimeLeaf90Entries2, List.foldl_append,
    oddPrimeLeaf90Entries0Part0_fold, oddPrimeLeaf90Entries0Part1_fold, oddPrimeLeaf90Entries1Part0_fold,
    oddPrimeLeaf90Entries1Part1_fold, oddPrimeLeaf90Entries2Part0_fold, oddPrimeLeaf90Entries2Part1_fold,
    oddPrimeLeaf90Entries3_fold]

private lemma oddPrimeLeaf90_all : oddPrimeLeaf90Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf90Entries, oddPrimeLeaf90Entries0, oddPrimeLeaf90Entries1, oddPrimeLeaf90Entries2, List.all_append,
    oddPrimeLeaf90Entries0Part0_all, oddPrimeLeaf90Entries0Part1_all, oddPrimeLeaf90Entries1Part0_all,
    oddPrimeLeaf90Entries1Part1_all, oddPrimeLeaf90Entries2Part0_all, oddPrimeLeaf90Entries2Part1_all,
    oddPrimeLeaf90Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf90_ne_nil : oddPrimeLeaf90Entries ≠ [] := by
  simp only [oddPrimeLeaf90Entries, oddPrimeLeaf90Entries0, oddPrimeLeaf90Entries1, oddPrimeLeaf90Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf90_strict :
    isStrictIncList (oddPrimeLeaf90Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf90Entries, oddPrimeLeaf90Entries0, oddPrimeLeaf90Entries1, oddPrimeLeaf90Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf90Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf90Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf90Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf90Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf90Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf90Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf90Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf90Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf90Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf90Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf90Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf90Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf90Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf90Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf90Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf90Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf90Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf90Entries1Part1.map (·.p) ++ (oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf90Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries1Part1.map (·.p) ++ (oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf90Entries1Part0.map (·.p) ++ (oddPrimeLeaf90Entries1Part1.map (·.p) ++ (oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf90Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries1Part0.map (·.p) ++ (oddPrimeLeaf90Entries1Part1.map (·.p) ++ (oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf90Entries0Part1.map (·.p) ++ (oddPrimeLeaf90Entries1Part0.map (·.p) ++ (oddPrimeLeaf90Entries1Part1.map (·.p) ++ (oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf90Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf90Entries0Part1.map (·.p) ++ (oddPrimeLeaf90Entries1Part0.map (·.p) ++ (oddPrimeLeaf90Entries1Part1.map (·.p) ++ (oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf90Entries0Part0.map (·.p) ++ (oddPrimeLeaf90Entries0Part1.map (·.p) ++ (oddPrimeLeaf90Entries1Part0.map (·.p) ++ (oddPrimeLeaf90Entries1Part1.map (·.p) ++ (oddPrimeLeaf90Entries2Part0.map (·.p) ++ (oddPrimeLeaf90Entries2Part1.map (·.p) ++ (oddPrimeLeaf90Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf90_ok : checkOddPrimeTree oddPrimeLeaf90 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf90Summary oddPrimeLeaf90Entries
    oddPrimeLeaf90_ne_nil oddPrimeLeaf90_summary oddPrimeLeaf90_all oddPrimeLeaf90_strict

def oddPrimeLeaf90PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk14Part1, PrimeTable.chunk14Part2, PrimeTable.chunk14Part3, PrimeTable.chunk14Part4]

lemma oddPrimeLeaf90_primes :
    (treeFlatten oddPrimeLeaf90).map (·.p) = oddPrimeLeaf90PrimeParts.flatten := by
  change oddPrimeLeaf90Entries.map (·.p) = oddPrimeLeaf90PrimeParts.flatten
  simp only [oddPrimeLeaf90Entries, oddPrimeLeaf90PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf90Entries0_map, oddPrimeLeaf90Entries1_map, oddPrimeLeaf90Entries2_map, oddPrimeLeaf90Entries3_map]

private lemma oddPrimeLeaf95Entries0_map :
    oddPrimeLeaf95Entries0.map (·.p) = PrimeTable.chunk14Part5 := rfl

private lemma oddPrimeLeaf95Entries1_map :
    oddPrimeLeaf95Entries1.map (·.p) = PrimeTable.chunk15Part0 := rfl

private lemma oddPrimeLeaf95Entries2_map :
    oddPrimeLeaf95Entries2.map (·.p) = PrimeTable.chunk15Part1 := rfl

private lemma oddPrimeLeaf95Entries3_map :
    oddPrimeLeaf95Entries3.map (·.p) = PrimeTable.chunk15Part2 := rfl

private def oddPrimeLeaf95Init : TreeSummary :=
  ⟨6949, 6949, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf95Acc1 : TreeSummary :=
  ⟨6949, 6991, 8, ⟨21176602788956858, 8128⟩, ⟨3038379525702, 8128⟩, ⟨3038815530764, 8128⟩, ⟨1207538686602906267362426, 8112⟩, ⟨1207538686602906267886196, 8112⟩⟩

private lemma oddPrimeLeaf95Entries0Part0_fold :
    oddPrimeLeaf95Entries0Part0.foldl addEntrySummary oddPrimeLeaf95Init = oddPrimeLeaf95Acc1 := rfl

private lemma oddPrimeLeaf95Entries0Part0_all :
    oddPrimeLeaf95Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf95Acc2 : TreeSummary :=
  ⟨6949, 6997, 9, ⟨23813358659984525, 8128⟩, ⟨3415220439098, 8128⟩, ⟨3415710309356, 8128⟩, ⟨1207366082445301506540956, 8112⟩, ⟨1207366082445301507130113, 8112⟩⟩

private lemma oddPrimeLeaf95Entries0Part1_fold :
    oddPrimeLeaf95Entries0Part1.foldl addEntrySummary oddPrimeLeaf95Acc1 = oddPrimeLeaf95Acc2 := rfl

private lemma oddPrimeLeaf95Entries0Part1_all :
    oddPrimeLeaf95Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf95Acc3 : TreeSummary :=
  ⟨6949, 7069, 17, ⟨44798117686144650, 8128⟩, ⟨6398819945516, 8128⟩, ⟨6399734086271, 8128⟩, ⟨1205993282991793039391293, 8112⟩, ⟨1205993282991793040502876, 8112⟩⟩

private lemma oddPrimeLeaf95Entries1Part0_fold :
    oddPrimeLeaf95Entries1Part0.foldl addEntrySummary oddPrimeLeaf95Acc2 = oddPrimeLeaf95Acc3 := rfl

private lemma oddPrimeLeaf95Entries1Part0_all :
    oddPrimeLeaf95Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf95Acc4 : TreeSummary :=
  ⟨6949, 7151, 24, ⟨62944315823894533, 8128⟩, ⟨8948562516235, 8128⟩, ⟨8949834977676, 8128⟩, ⟨1204807438540306205177440, 8112⟩, ⟨1204807438540306206745191, 8112⟩⟩

private lemma oddPrimeLeaf95Entries1Part1_fold :
    oddPrimeLeaf95Entries1Part1.foldl addEntrySummary oddPrimeLeaf95Acc3 = oddPrimeLeaf95Acc4 := rfl

private lemma oddPrimeLeaf95Entries1Part1_all :
    oddPrimeLeaf95Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf95Acc5 : TreeSummary :=
  ⟨6949, 7219, 32, ⟨83455802324593760, 8128⟩, ⟨11799103836294, 8128⟩, ⟨11800772503736, 8128⟩, ⟨1203468428634501294109525, 8112⟩, ⟨1203468428634501296197536, 8112⟩⟩

private lemma oddPrimeLeaf95Entries2Part0_fold :
    oddPrimeLeaf95Entries2Part0.foldl addEntrySummary oddPrimeLeaf95Acc4 = oddPrimeLeaf95Acc5 := rfl

private lemma oddPrimeLeaf95Entries2Part0_all :
    oddPrimeLeaf95Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf95Acc6 : TreeSummary :=
  ⟨6949, 7297, 39, ⟨101255409624528155, 8128⟩, ⟨14252386702865, 8128⟩, ⟨14254393551219, 8128⟩, ⟨1202307659616651461047682, 8112⟩, ⟨1202307659616651463589988, 8112⟩⟩

private lemma oddPrimeLeaf95Entries2Part1_fold :
    oddPrimeLeaf95Entries2Part1.foldl addEntrySummary oddPrimeLeaf95Acc5 = oddPrimeLeaf95Acc6 := rfl

private lemma oddPrimeLeaf95Entries2Part1_all :
    oddPrimeLeaf95Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf95Entries3_fold :
    oddPrimeLeaf95Entries3.foldl addEntrySummary oddPrimeLeaf95Acc6 = oddPrimeLeaf95Summary := rfl

private lemma oddPrimeLeaf95Entries3_all :
    oddPrimeLeaf95Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf95_summary : leafSummary oddPrimeLeaf95Entries = oddPrimeLeaf95Summary := by
  change oddPrimeLeaf95Entries.foldl addEntrySummary oddPrimeLeaf95Init = oddPrimeLeaf95Summary
  simp only [oddPrimeLeaf95Entries, oddPrimeLeaf95Entries0, oddPrimeLeaf95Entries1, oddPrimeLeaf95Entries2, List.foldl_append,
    oddPrimeLeaf95Entries0Part0_fold, oddPrimeLeaf95Entries0Part1_fold, oddPrimeLeaf95Entries1Part0_fold,
    oddPrimeLeaf95Entries1Part1_fold, oddPrimeLeaf95Entries2Part0_fold, oddPrimeLeaf95Entries2Part1_fold,
    oddPrimeLeaf95Entries3_fold]

private lemma oddPrimeLeaf95_all : oddPrimeLeaf95Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf95Entries, oddPrimeLeaf95Entries0, oddPrimeLeaf95Entries1, oddPrimeLeaf95Entries2, List.all_append,
    oddPrimeLeaf95Entries0Part0_all, oddPrimeLeaf95Entries0Part1_all, oddPrimeLeaf95Entries1Part0_all,
    oddPrimeLeaf95Entries1Part1_all, oddPrimeLeaf95Entries2Part0_all, oddPrimeLeaf95Entries2Part1_all,
    oddPrimeLeaf95Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf95_ne_nil : oddPrimeLeaf95Entries ≠ [] := by
  simp only [oddPrimeLeaf95Entries, oddPrimeLeaf95Entries0, oddPrimeLeaf95Entries1, oddPrimeLeaf95Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf95_strict :
    isStrictIncList (oddPrimeLeaf95Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf95Entries, oddPrimeLeaf95Entries0, oddPrimeLeaf95Entries1, oddPrimeLeaf95Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf95Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf95Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf95Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf95Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf95Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf95Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf95Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf95Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf95Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf95Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf95Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf95Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf95Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf95Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf95Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf95Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf95Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf95Entries1Part1.map (·.p) ++ (oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf95Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries1Part1.map (·.p) ++ (oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf95Entries1Part0.map (·.p) ++ (oddPrimeLeaf95Entries1Part1.map (·.p) ++ (oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf95Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries1Part0.map (·.p) ++ (oddPrimeLeaf95Entries1Part1.map (·.p) ++ (oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf95Entries0Part1.map (·.p) ++ (oddPrimeLeaf95Entries1Part0.map (·.p) ++ (oddPrimeLeaf95Entries1Part1.map (·.p) ++ (oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf95Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf95Entries0Part1.map (·.p) ++ (oddPrimeLeaf95Entries1Part0.map (·.p) ++ (oddPrimeLeaf95Entries1Part1.map (·.p) ++ (oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf95Entries0Part0.map (·.p) ++ (oddPrimeLeaf95Entries0Part1.map (·.p) ++ (oddPrimeLeaf95Entries1Part0.map (·.p) ++ (oddPrimeLeaf95Entries1Part1.map (·.p) ++ (oddPrimeLeaf95Entries2Part0.map (·.p) ++ (oddPrimeLeaf95Entries2Part1.map (·.p) ++ (oddPrimeLeaf95Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf95_ok : checkOddPrimeTree oddPrimeLeaf95 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf95Summary oddPrimeLeaf95Entries
    oddPrimeLeaf95_ne_nil oddPrimeLeaf95_summary oddPrimeLeaf95_all oddPrimeLeaf95_strict

def oddPrimeLeaf95PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk14Part5, PrimeTable.chunk15Part0, PrimeTable.chunk15Part1, PrimeTable.chunk15Part2]

lemma oddPrimeLeaf95_primes :
    (treeFlatten oddPrimeLeaf95).map (·.p) = oddPrimeLeaf95PrimeParts.flatten := by
  change oddPrimeLeaf95Entries.map (·.p) = oddPrimeLeaf95PrimeParts.flatten
  simp only [oddPrimeLeaf95Entries, oddPrimeLeaf95PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf95Entries0_map, oddPrimeLeaf95Entries1_map, oddPrimeLeaf95Entries2_map, oddPrimeLeaf95Entries3_map]

lemma oddPrimeNode90To95_ok : checkOddPrimeTree oddPrimeNode90To95 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode90To95Summary oddPrimeLeaf90 oddPrimeLeaf95
    (by decide) rfl oddPrimeLeaf90_ok oddPrimeLeaf95_ok

def oddPrimeNode90To95PrimeParts : List (List ℕ) :=
  oddPrimeLeaf90PrimeParts ++ oddPrimeLeaf95PrimeParts

lemma oddPrimeNode90To95_primes :
    (treeFlatten oddPrimeNode90To95).map (·.p) = oddPrimeNode90To95PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode90To95Summary oddPrimeLeaf90 oddPrimeLeaf95
    oddPrimeLeaf90PrimeParts oddPrimeLeaf95PrimeParts
    oddPrimeLeaf90_primes oddPrimeLeaf95_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
