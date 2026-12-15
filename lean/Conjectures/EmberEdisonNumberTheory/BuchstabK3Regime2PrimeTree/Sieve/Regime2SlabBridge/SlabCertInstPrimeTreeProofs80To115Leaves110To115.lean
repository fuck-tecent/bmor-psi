import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData80To115

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf110Entries0_map :
    oddPrimeLeaf110Entries0.map (·.p) = PrimeTable.chunk17Part1 := rfl

private lemma oddPrimeLeaf110Entries1_map :
    oddPrimeLeaf110Entries1.map (·.p) = PrimeTable.chunk17Part2 := rfl

private lemma oddPrimeLeaf110Entries2_map :
    oddPrimeLeaf110Entries2.map (·.p) = PrimeTable.chunk17Part3 := rfl

private lemma oddPrimeLeaf110Entries3_map :
    oddPrimeLeaf110Entries3.map (·.p) = PrimeTable.chunk17Part4 := rfl

private def oddPrimeLeaf110Init : TreeSummary :=
  ⟨8219, 8219, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf110Acc1 : TreeSummary :=
  ⟨8219, 8269, 8, ⟨17912797455389875, 8128⟩, ⟨2174033630082, 8128⟩, ⟨2174297520522, 8128⟩, ⟨1207752385128778536431418, 8112⟩, ⟨1207752385128778536955268, 8112⟩⟩

private lemma oddPrimeLeaf110Entries0Part0_fold :
    oddPrimeLeaf110Entries0Part0.foldl addEntrySummary oddPrimeLeaf110Init = oddPrimeLeaf110Acc1 := rfl

private lemma oddPrimeLeaf110Entries0Part0_all :
    oddPrimeLeaf110Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf110Acc2 : TreeSummary :=
  ⟨8219, 8317, 15, ⟨33480516746442231, 8128⟩, ⟨4050673963882, 8128⟩, ⟨4051164105391, 8128⟩, ⟨1206733497944827097053210, 8112⟩, ⟨1206733497944827098034601, 8112⟩⟩

private lemma oddPrimeLeaf110Entries0Part1_fold :
    oddPrimeLeaf110Entries0Part1.foldl addEntrySummary oddPrimeLeaf110Acc1 = oddPrimeLeaf110Acc2 := rfl

private lemma oddPrimeLeaf110Entries0Part1_all :
    oddPrimeLeaf110Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf110Acc3 : TreeSummary :=
  ⟨8219, 8419, 23, ⟨51107233294032088, 8128⟩, ⟨6155834206707, 8128⟩, ⟨6156575799967, 8128⟩, ⟨1205580890248906092074642, 8112⟩, ⟨1205580890248906093578002, 8112⟩⟩

private lemma oddPrimeLeaf110Entries1Part0_fold :
    oddPrimeLeaf110Entries1Part0.foldl addEntrySummary oddPrimeLeaf110Acc2 = oddPrimeLeaf110Acc3 := rfl

private lemma oddPrimeLeaf110Entries1Part0_all :
    oddPrimeLeaf110Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf110Acc4 : TreeSummary :=
  ⟨8219, 8467, 30, ⟨66403091731940692, 8128⟩, ⟨7967507769503, 8128⟩, ⟨7968463967311, 8128⟩, ⟨1204581589627357882820253, 8112⟩, ⟨1204581589627357884779531, 8112⟩⟩

private lemma oddPrimeLeaf110Entries1Part1_fold :
    oddPrimeLeaf110Entries1Part1.foldl addEntrySummary oddPrimeLeaf110Acc3 = oddPrimeLeaf110Acc4 := rfl

private lemma oddPrimeLeaf110Entries1Part1_all :
    oddPrimeLeaf110Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf110Acc5 : TreeSummary :=
  ⟨8219, 8563, 38, ⟨83704763952573576, 8128⟩, ⟨9995739066417, 8128⟩, ⟨9996933057594, 8128⟩, ⟨1203452245300011168814438, 8112⟩, ⟨1203452245300011171293863, 8112⟩⟩

private lemma oddPrimeLeaf110Entries2Part0_fold :
    oddPrimeLeaf110Entries2Part0.foldl addEntrySummary oddPrimeLeaf110Acc4 = oddPrimeLeaf110Acc5 := rfl

private lemma oddPrimeLeaf110Entries2Part0_all :
    oddPrimeLeaf110Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf110Acc6 : TreeSummary :=
  ⟨8219, 8627, 45, ⟨98719127231383901, 8128⟩, ⟨11741350661566, 8128⟩, ⟨11742747626947, 8128⟩, ⟨1202473060714922053138488, 8112⟩, ⟨1202473060714922056072258, 8112⟩⟩

private lemma oddPrimeLeaf110Entries2Part1_fold :
    oddPrimeLeaf110Entries2Part1.foldl addEntrySummary oddPrimeLeaf110Acc5 = oddPrimeLeaf110Acc6 := rfl

private lemma oddPrimeLeaf110Entries2Part1_all :
    oddPrimeLeaf110Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf110Entries3_fold :
    oddPrimeLeaf110Entries3.foldl addEntrySummary oddPrimeLeaf110Acc6 = oddPrimeLeaf110Summary := rfl

private lemma oddPrimeLeaf110Entries3_all :
    oddPrimeLeaf110Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf110_summary : leafSummary oddPrimeLeaf110Entries = oddPrimeLeaf110Summary := by
  change oddPrimeLeaf110Entries.foldl addEntrySummary oddPrimeLeaf110Init = oddPrimeLeaf110Summary
  simp only [oddPrimeLeaf110Entries, oddPrimeLeaf110Entries0, oddPrimeLeaf110Entries1, oddPrimeLeaf110Entries2, List.foldl_append,
    oddPrimeLeaf110Entries0Part0_fold, oddPrimeLeaf110Entries0Part1_fold, oddPrimeLeaf110Entries1Part0_fold,
    oddPrimeLeaf110Entries1Part1_fold, oddPrimeLeaf110Entries2Part0_fold, oddPrimeLeaf110Entries2Part1_fold,
    oddPrimeLeaf110Entries3_fold]

private lemma oddPrimeLeaf110_all : oddPrimeLeaf110Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf110Entries, oddPrimeLeaf110Entries0, oddPrimeLeaf110Entries1, oddPrimeLeaf110Entries2, List.all_append,
    oddPrimeLeaf110Entries0Part0_all, oddPrimeLeaf110Entries0Part1_all, oddPrimeLeaf110Entries1Part0_all,
    oddPrimeLeaf110Entries1Part1_all, oddPrimeLeaf110Entries2Part0_all, oddPrimeLeaf110Entries2Part1_all,
    oddPrimeLeaf110Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf110_ne_nil : oddPrimeLeaf110Entries ≠ [] := by
  simp only [oddPrimeLeaf110Entries, oddPrimeLeaf110Entries0, oddPrimeLeaf110Entries1, oddPrimeLeaf110Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf110_strict :
    isStrictIncList (oddPrimeLeaf110Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf110Entries, oddPrimeLeaf110Entries0, oddPrimeLeaf110Entries1, oddPrimeLeaf110Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf110Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf110Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf110Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf110Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf110Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf110Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf110Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf110Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf110Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf110Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf110Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf110Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf110Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf110Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf110Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf110Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf110Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf110Entries1Part1.map (·.p) ++ (oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf110Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries1Part1.map (·.p) ++ (oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf110Entries1Part0.map (·.p) ++ (oddPrimeLeaf110Entries1Part1.map (·.p) ++ (oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf110Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries1Part0.map (·.p) ++ (oddPrimeLeaf110Entries1Part1.map (·.p) ++ (oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf110Entries0Part1.map (·.p) ++ (oddPrimeLeaf110Entries1Part0.map (·.p) ++ (oddPrimeLeaf110Entries1Part1.map (·.p) ++ (oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf110Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf110Entries0Part1.map (·.p) ++ (oddPrimeLeaf110Entries1Part0.map (·.p) ++ (oddPrimeLeaf110Entries1Part1.map (·.p) ++ (oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf110Entries0Part0.map (·.p) ++ (oddPrimeLeaf110Entries0Part1.map (·.p) ++ (oddPrimeLeaf110Entries1Part0.map (·.p) ++ (oddPrimeLeaf110Entries1Part1.map (·.p) ++ (oddPrimeLeaf110Entries2Part0.map (·.p) ++ (oddPrimeLeaf110Entries2Part1.map (·.p) ++ (oddPrimeLeaf110Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf110_ok : checkOddPrimeTree oddPrimeLeaf110 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf110Summary oddPrimeLeaf110Entries
    oddPrimeLeaf110_ne_nil oddPrimeLeaf110_summary oddPrimeLeaf110_all oddPrimeLeaf110_strict

def oddPrimeLeaf110PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk17Part1, PrimeTable.chunk17Part2, PrimeTable.chunk17Part3, PrimeTable.chunk17Part4]

lemma oddPrimeLeaf110_primes :
    (treeFlatten oddPrimeLeaf110).map (·.p) = oddPrimeLeaf110PrimeParts.flatten := by
  change oddPrimeLeaf110Entries.map (·.p) = oddPrimeLeaf110PrimeParts.flatten
  simp only [oddPrimeLeaf110Entries, oddPrimeLeaf110PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf110Entries0_map, oddPrimeLeaf110Entries1_map, oddPrimeLeaf110Entries2_map, oddPrimeLeaf110Entries3_map]

private lemma oddPrimeLeaf115Entries0_map :
    oddPrimeLeaf115Entries0.map (·.p) = PrimeTable.chunk17Part5 := rfl

private lemma oddPrimeLeaf115Entries1_map :
    oddPrimeLeaf115Entries1.map (·.p) = PrimeTable.chunk18Part0 := rfl

private lemma oddPrimeLeaf115Entries2_map :
    oddPrimeLeaf115Entries2.map (·.p) = PrimeTable.chunk18Part1 := rfl

private lemma oddPrimeLeaf115Entries3_map :
    oddPrimeLeaf115Entries3.map (·.p) = PrimeTable.chunk18Part2 := rfl

private def oddPrimeLeaf115Init : TreeSummary :=
  ⟨8641, 8641, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf115Acc1 : TreeSummary :=
  ⟨8641, 8677, 5, ⟨10652538996413664, 8128⟩, ⟨1230176521275, 8128⟩, ⟨1230318601273, 8128⟩, ⟨1208227856060168220438634, 8112⟩, ⟨1208227856060168220766166, 8112⟩⟩

private lemma oddPrimeLeaf115Entries0_fold :
    oddPrimeLeaf115Entries0.foldl addEntrySummary oddPrimeLeaf115Init = oddPrimeLeaf115Acc1 := rfl

private lemma oddPrimeLeaf115Entries0_all :
    oddPrimeLeaf115Entries0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf115Acc2 : TreeSummary :=
  ⟨8641, 8731, 13, ⟨27609269532571811, 8128⟩, ⟨3178342796048, 8128⟩, ⟨3178708728167, 8128⟩, ⟨1207117667905785418213718, 8112⟩, ⟨1207117667905785419064524, 8112⟩⟩

private lemma oddPrimeLeaf115Entries1Part0_fold :
    oddPrimeLeaf115Entries1Part0.foldl addEntrySummary oddPrimeLeaf115Acc1 = oddPrimeLeaf115Acc2 := rfl

private lemma oddPrimeLeaf115Entries1Part0_all :
    oddPrimeLeaf115Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf115Acc3 : TreeSummary :=
  ⟨8641, 8783, 20, ⟨42356124637206129, 8128⟩, ⟨4862307720658, 8128⟩, ⟨4862865969850, 8128⟩, ⟨1206152994057090574277863, 8112⟩, ⟨1206152994057090575585749, 8112⟩⟩

private lemma oddPrimeLeaf115Entries1Part1_fold :
    oddPrimeLeaf115Entries1Part1.foldl addEntrySummary oddPrimeLeaf115Acc2 = oddPrimeLeaf115Acc3 := rfl

private lemma oddPrimeLeaf115Entries1Part1_all :
    oddPrimeLeaf115Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf115Acc4 : TreeSummary :=
  ⟨8641, 8849, 28, ⟨59078907809696246, 8128⟩, ⟨6757090624264, 8128⟩, ⟨6757863587685, 8128⟩, ⟨1205059996997472013083237, 8112⟩, ⟨1205059996997472014912617, 8112⟩⟩

private lemma oddPrimeLeaf115Entries2Part0_fold :
    oddPrimeLeaf115Entries2Part0.foldl addEntrySummary oddPrimeLeaf115Acc3 = oddPrimeLeaf115Acc4 := rfl

private lemma oddPrimeLeaf115Entries2Part0_all :
    oddPrimeLeaf115Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf115Acc5 : TreeSummary :=
  ⟨8641, 8929, 35, ⟨73607295446601176, 8128⟩, ⟨8391541647595, 8128⟩, ⟨8392498509841, 8128⟩, ⟨1204111229542390376601080, 8112⟩, ⟨1204111229542390378886003, 8112⟩⟩

private lemma oddPrimeLeaf115Entries2Part1_fold :
    oddPrimeLeaf115Entries2Part1.foldl addEntrySummary oddPrimeLeaf115Acc4 = oddPrimeLeaf115Acc5 := rfl

private lemma oddPrimeLeaf115Entries2Part1_all :
    oddPrimeLeaf115Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf115Acc6 : TreeSummary :=
  ⟨8641, 9001, 43, ⟨90068526679427023, 8128⟩, ⟨10227527702224, 8128⟩, ⟨10228689363444, 8128⟩, ⟨1203037142068611168948308, 8112⟩, ⟨1203037142068611171752993, 8112⟩⟩

private lemma oddPrimeLeaf115Entries3Part0_fold :
    oddPrimeLeaf115Entries3Part0.foldl addEntrySummary oddPrimeLeaf115Acc5 = oddPrimeLeaf115Acc6 := rfl

private lemma oddPrimeLeaf115Entries3Part0_all :
    oddPrimeLeaf115Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf115Entries3Part1_fold :
    oddPrimeLeaf115Entries3Part1.foldl addEntrySummary oddPrimeLeaf115Acc6 = oddPrimeLeaf115Summary := rfl

private lemma oddPrimeLeaf115Entries3Part1_all :
    oddPrimeLeaf115Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf115_summary : leafSummary oddPrimeLeaf115Entries = oddPrimeLeaf115Summary := by
  change oddPrimeLeaf115Entries.foldl addEntrySummary oddPrimeLeaf115Init = oddPrimeLeaf115Summary
  simp only [oddPrimeLeaf115Entries, oddPrimeLeaf115Entries1, oddPrimeLeaf115Entries2, oddPrimeLeaf115Entries3, List.foldl_append,
    oddPrimeLeaf115Entries0_fold, oddPrimeLeaf115Entries1Part0_fold, oddPrimeLeaf115Entries1Part1_fold,
    oddPrimeLeaf115Entries2Part0_fold, oddPrimeLeaf115Entries2Part1_fold, oddPrimeLeaf115Entries3Part0_fold,
    oddPrimeLeaf115Entries3Part1_fold]

private lemma oddPrimeLeaf115_all : oddPrimeLeaf115Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf115Entries, oddPrimeLeaf115Entries1, oddPrimeLeaf115Entries2, oddPrimeLeaf115Entries3, List.all_append,
    oddPrimeLeaf115Entries0_all, oddPrimeLeaf115Entries1Part0_all, oddPrimeLeaf115Entries1Part1_all,
    oddPrimeLeaf115Entries2Part0_all, oddPrimeLeaf115Entries2Part1_all, oddPrimeLeaf115Entries3Part0_all,
    oddPrimeLeaf115Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf115_ne_nil : oddPrimeLeaf115Entries ≠ [] := by
  simp only [oddPrimeLeaf115Entries, oddPrimeLeaf115Entries1, oddPrimeLeaf115Entries2, oddPrimeLeaf115Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf115_strict :
    isStrictIncList (oddPrimeLeaf115Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf115Entries, oddPrimeLeaf115Entries1, oddPrimeLeaf115Entries2, oddPrimeLeaf115Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf115Entries0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf115Entries1Part0.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf115Entries1Part1.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf115Entries2Part0.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf115Entries2Part1.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf115Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf115Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf115Entries0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf115Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf115Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf115Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf115Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf115Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf115Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf115Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf115Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf115Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf115Entries2Part0.map (·.p) ++ (oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf115Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries2Part0.map (·.p) ++ (oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf115Entries1Part1.map (·.p) ++ (oddPrimeLeaf115Entries2Part0.map (·.p) ++ (oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf115Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries1Part1.map (·.p) ++ (oddPrimeLeaf115Entries2Part0.map (·.p) ++ (oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf115Entries1Part0.map (·.p) ++ (oddPrimeLeaf115Entries1Part1.map (·.p) ++ (oddPrimeLeaf115Entries2Part0.map (·.p) ++ (oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf115Entries0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf115Entries1Part0.map (·.p) ++ (oddPrimeLeaf115Entries1Part1.map (·.p) ++ (oddPrimeLeaf115Entries2Part0.map (·.p) ++ (oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf115Entries0.map (·.p) ++ (oddPrimeLeaf115Entries1Part0.map (·.p) ++ (oddPrimeLeaf115Entries1Part1.map (·.p) ++ (oddPrimeLeaf115Entries2Part0.map (·.p) ++ (oddPrimeLeaf115Entries2Part1.map (·.p) ++ (oddPrimeLeaf115Entries3Part0.map (·.p) ++ (oddPrimeLeaf115Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf115_ok : checkOddPrimeTree oddPrimeLeaf115 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf115Summary oddPrimeLeaf115Entries
    oddPrimeLeaf115_ne_nil oddPrimeLeaf115_summary oddPrimeLeaf115_all oddPrimeLeaf115_strict

def oddPrimeLeaf115PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk17Part5, PrimeTable.chunk18Part0, PrimeTable.chunk18Part1, PrimeTable.chunk18Part2]

lemma oddPrimeLeaf115_primes :
    (treeFlatten oddPrimeLeaf115).map (·.p) = oddPrimeLeaf115PrimeParts.flatten := by
  change oddPrimeLeaf115Entries.map (·.p) = oddPrimeLeaf115PrimeParts.flatten
  simp only [oddPrimeLeaf115Entries, oddPrimeLeaf115PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf115Entries0_map, oddPrimeLeaf115Entries1_map, oddPrimeLeaf115Entries2_map, oddPrimeLeaf115Entries3_map]

lemma oddPrimeNode110To115_ok : checkOddPrimeTree oddPrimeNode110To115 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode110To115Summary oddPrimeLeaf110 oddPrimeLeaf115
    (by decide) rfl oddPrimeLeaf110_ok oddPrimeLeaf115_ok

def oddPrimeNode110To115PrimeParts : List (List ℕ) :=
  oddPrimeLeaf110PrimeParts ++ oddPrimeLeaf115PrimeParts

lemma oddPrimeNode110To115_primes :
    (treeFlatten oddPrimeNode110To115).map (·.p) = oddPrimeNode110To115PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode110To115Summary oddPrimeLeaf110 oddPrimeLeaf115
    oddPrimeLeaf110PrimeParts oddPrimeLeaf115PrimeParts
    oddPrimeLeaf110_primes oddPrimeLeaf115_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
