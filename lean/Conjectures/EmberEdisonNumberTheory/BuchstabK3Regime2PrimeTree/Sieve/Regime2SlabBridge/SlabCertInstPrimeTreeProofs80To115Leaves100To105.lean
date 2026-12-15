import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData80To115

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf100Entries0_map :
    oddPrimeLeaf100Entries0.map (·.p) = PrimeTable.chunk15Part3 := rfl

private lemma oddPrimeLeaf100Entries1_map :
    oddPrimeLeaf100Entries1.map (·.p) = PrimeTable.chunk15Part4 := rfl

private lemma oddPrimeLeaf100Entries2_map :
    oddPrimeLeaf100Entries2.map (·.p) = PrimeTable.chunk16Part0 := rfl

private lemma oddPrimeLeaf100Entries3_map :
    oddPrimeLeaf100Entries3.map (·.p) = PrimeTable.chunk16Part1 := rfl

private def oddPrimeLeaf100Init : TreeSummary :=
  ⟨7369, 7369, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf100Acc1 : TreeSummary :=
  ⟨7369, 7459, 8, ⟨19881635537058260, 8128⟩, ⟨2678201471569, 8128⟩, ⟨2678562299496, 8128⟩, ⟨1207623470968749454821044, 8112⟩, ⟨1207623470968749455344845, 8112⟩⟩

private lemma oddPrimeLeaf100Entries0Part0_fold :
    oddPrimeLeaf100Entries0Part0.foldl addEntrySummary oddPrimeLeaf100Init = oddPrimeLeaf100Acc1 := rfl

private lemma oddPrimeLeaf100Entries0Part0_all :
    oddPrimeLeaf100Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf100Acc2 : TreeSummary :=
  ⟨7369, 7517, 15, ⟨37115064392752650, 8128⟩, ⟨4977890193770, 8128⟩, ⟨4978557942099, 8128⟩, ⟨1206495729271552914970820, 8112⟩, ⟨1206495729271552915952030, 8112⟩⟩

private lemma oddPrimeLeaf100Entries0Part1_fold :
    oddPrimeLeaf100Entries0Part1.foldl addEntrySummary oddPrimeLeaf100Acc1 = oddPrimeLeaf100Acc2 := rfl

private lemma oddPrimeLeaf100Entries0Part1_all :
    oddPrimeLeaf100Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf100Acc3 : TreeSummary :=
  ⟨7369, 7561, 23, ⟨56681422401051342, 8128⟩, ⟨7571794281411, 8128⟩, ⟨7572805949098, 8128⟩, ⟨1205216599719071890099262, 8112⟩, ⟨1205216599719071891602189, 8112⟩⟩

private lemma oddPrimeLeaf100Entries1_fold :
    oddPrimeLeaf100Entries1.foldl addEntrySummary oddPrimeLeaf100Acc2 = oddPrimeLeaf100Acc3 := rfl

private lemma oddPrimeLeaf100Entries1_all :
    oddPrimeLeaf100Entries1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf100Acc4 : TreeSummary :=
  ⟨7369, 7621, 31, ⟨76119587056605253, 8128⟩, ⟨10131826007836, 8128⟩, ⟨10133174880816, 8128⟩, ⟨1203947194060561327911345, 8112⟩, ⟨1203947194060561329934895, 8112⟩⟩

private lemma oddPrimeLeaf100Entries2Part0_fold :
    oddPrimeLeaf100Entries2Part0.foldl addEntrySummary oddPrimeLeaf100Acc3 = oddPrimeLeaf100Acc4 := rfl

private lemma oddPrimeLeaf100Entries2Part0_all :
    oddPrimeLeaf100Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf100Acc5 : TreeSummary :=
  ⟨7369, 7687, 38, ⟨92972615309424230, 8128⟩, ⟨12331122547192, 8128⟩, ⟨12332758464286, 8128⟩, ⟨1202847693074065810946258, 8112⟩, ⟨1202847693074065813424472, 8112⟩⟩

private lemma oddPrimeLeaf100Entries2Part1_fold :
    oddPrimeLeaf100Entries2Part1.foldl addEntrySummary oddPrimeLeaf100Acc4 = oddPrimeLeaf100Acc5 := rfl

private lemma oddPrimeLeaf100Entries2Part1_all :
    oddPrimeLeaf100Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf100Entries3_fold :
    oddPrimeLeaf100Entries3.foldl addEntrySummary oddPrimeLeaf100Acc5 = oddPrimeLeaf100Summary := rfl

private lemma oddPrimeLeaf100Entries3_all :
    oddPrimeLeaf100Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf100_summary : leafSummary oddPrimeLeaf100Entries = oddPrimeLeaf100Summary := by
  change oddPrimeLeaf100Entries.foldl addEntrySummary oddPrimeLeaf100Init = oddPrimeLeaf100Summary
  simp only [oddPrimeLeaf100Entries, oddPrimeLeaf100Entries0, oddPrimeLeaf100Entries2, List.foldl_append,
    oddPrimeLeaf100Entries0Part0_fold, oddPrimeLeaf100Entries0Part1_fold, oddPrimeLeaf100Entries1_fold,
    oddPrimeLeaf100Entries2Part0_fold, oddPrimeLeaf100Entries2Part1_fold, oddPrimeLeaf100Entries3_fold]

private lemma oddPrimeLeaf100_all : oddPrimeLeaf100Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf100Entries, oddPrimeLeaf100Entries0, oddPrimeLeaf100Entries2, List.all_append,
    oddPrimeLeaf100Entries0Part0_all, oddPrimeLeaf100Entries0Part1_all, oddPrimeLeaf100Entries1_all,
    oddPrimeLeaf100Entries2Part0_all, oddPrimeLeaf100Entries2Part1_all, oddPrimeLeaf100Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf100_ne_nil : oddPrimeLeaf100Entries ≠ [] := by
  simp only [oddPrimeLeaf100Entries, oddPrimeLeaf100Entries0, oddPrimeLeaf100Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf100_strict :
    isStrictIncList (oddPrimeLeaf100Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf100Entries, oddPrimeLeaf100Entries0, oddPrimeLeaf100Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf100Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf100Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf100Entries1.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf100Entries2Part0.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf100Entries2Part1.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf100Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf100Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf100Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf100Entries1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf100Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf100Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf100Entries3.map (·.p)) = true := hPart5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf100Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries3.map (·.p), leftValue < rightValue := hAdjacent4
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart4 hPart5 hAdjacent4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf100Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf100Entries2Part0.map (·.p) ++ (oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf100Entries1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries2Part0.map (·.p) ++ (oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf100Entries1.map (·.p) ++ (oddPrimeLeaf100Entries2Part0.map (·.p) ++ (oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf100Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries1.map (·.p) ++ (oddPrimeLeaf100Entries2Part0.map (·.p) ++ (oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf100Entries0Part1.map (·.p) ++ (oddPrimeLeaf100Entries1.map (·.p) ++ (oddPrimeLeaf100Entries2Part0.map (·.p) ++ (oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf100Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf100Entries0Part1.map (·.p) ++ (oddPrimeLeaf100Entries1.map (·.p) ++ (oddPrimeLeaf100Entries2Part0.map (·.p) ++ (oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf100Entries0Part0.map (·.p) ++ (oddPrimeLeaf100Entries0Part1.map (·.p) ++ (oddPrimeLeaf100Entries1.map (·.p) ++ (oddPrimeLeaf100Entries2Part0.map (·.p) ++ (oddPrimeLeaf100Entries2Part1.map (·.p) ++ (oddPrimeLeaf100Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf100_ok : checkOddPrimeTree oddPrimeLeaf100 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf100Summary oddPrimeLeaf100Entries
    oddPrimeLeaf100_ne_nil oddPrimeLeaf100_summary oddPrimeLeaf100_all oddPrimeLeaf100_strict

def oddPrimeLeaf100PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk15Part3, PrimeTable.chunk15Part4, PrimeTable.chunk16Part0, PrimeTable.chunk16Part1]

lemma oddPrimeLeaf100_primes :
    (treeFlatten oddPrimeLeaf100).map (·.p) = oddPrimeLeaf100PrimeParts.flatten := by
  change oddPrimeLeaf100Entries.map (·.p) = oddPrimeLeaf100PrimeParts.flatten
  simp only [oddPrimeLeaf100Entries, oddPrimeLeaf100PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf100Entries0_map, oddPrimeLeaf100Entries1_map, oddPrimeLeaf100Entries2_map, oddPrimeLeaf100Entries3_map]

private lemma oddPrimeLeaf105Entries0_map :
    oddPrimeLeaf105Entries0.map (·.p) = PrimeTable.chunk16Part2 := rfl

private lemma oddPrimeLeaf105Entries1_map :
    oddPrimeLeaf105Entries1.map (·.p) = PrimeTable.chunk16Part3 := rfl

private lemma oddPrimeLeaf105Entries2_map :
    oddPrimeLeaf105Entries2.map (·.p) = PrimeTable.chunk16Part4 := rfl

private lemma oddPrimeLeaf105Entries3_map :
    oddPrimeLeaf105Entries3.map (·.p) = PrimeTable.chunk17Part0 := rfl

private def oddPrimeLeaf105Init : TreeSummary :=
  ⟨7757, 7757, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf105Acc1 : TreeSummary :=
  ⟨7757, 7841, 8, ⟨18920011168503480, 8128⟩, ⟨2425401704083, 8128⟩, ⟨2425712666526, 8128⟩, ⟨1207686434011108119825583, 8112⟩, ⟨1207686434011108120349407, 8112⟩⟩

private lemma oddPrimeLeaf105Entries0Part0_fold :
    oddPrimeLeaf105Entries0Part0.foldl addEntrySummary oddPrimeLeaf105Init = oddPrimeLeaf105Acc1 := rfl

private lemma oddPrimeLeaf105Entries0Part0_all :
    oddPrimeLeaf105Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf105Acc2 : TreeSummary :=
  ⟨7757, 7901, 15, ⟨35316868761003378, 8128⟩, ⟨4507252713379, 8128⟩, ⟨4507828035440, 8128⟩, ⟨1206613360064235769833493, 8112⟩, ⟨1206613360064235770814792, 8112⟩⟩

private lemma oddPrimeLeaf105Entries0Part1_fold :
    oddPrimeLeaf105Entries0Part1.foldl addEntrySummary oddPrimeLeaf105Acc1 = oddPrimeLeaf105Acc2 := rfl

private lemma oddPrimeLeaf105Entries0Part1_all :
    oddPrimeLeaf105Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf105Acc3 : TreeSummary :=
  ⟨7757, 7963, 23, ⟨53915392889849940, 8128⟩, ⟨6850912381238, 8128⟩, ⟨6851783073965, 8128⟩, ⟨1205397355153943301135842, 8112⟩, ⟨1205397355153943302638985, 8112⟩⟩

private lemma oddPrimeLeaf105Entries1Part0_fold :
    oddPrimeLeaf105Entries1Part0.foldl addEntrySummary oddPrimeLeaf105Acc2 = oddPrimeLeaf105Acc3 := rfl

private lemma oddPrimeLeaf105Entries1Part0_all :
    oddPrimeLeaf105Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf105Acc4 : TreeSummary :=
  ⟨7757, 8059, 30, ⟨70006428184765630, 8128⟩, ⟨8855844295240, 8128⟩, ⟨8856964834265, 8128⟩, ⟨1204346283931784330834043, 8112⟩, ⟨1204346283931784332792954, 8112⟩⟩

private lemma oddPrimeLeaf105Entries1Part1_fold :
    oddPrimeLeaf105Entries1Part1.foldl addEntrySummary oddPrimeLeaf105Acc3 = oddPrimeLeaf105Acc4 := rfl

private lemma oddPrimeLeaf105Entries1Part1_all :
    oddPrimeLeaf105Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf105Acc5 : TreeSummary :=
  ⟨7757, 8111, 37, ⟨85969493951211500, 8128⟩, ⟨10829003843116, 8128⟩, ⟨10830368310805, 8128⟩, ⟨1203304477835020347014430, 8112⟩, ⟨1203304477835020349428331, 8112⟩⟩

private lemma oddPrimeLeaf105Entries2_fold :
    oddPrimeLeaf105Entries2.foldl addEntrySummary oddPrimeLeaf105Acc4 = oddPrimeLeaf105Acc5 := rfl

private lemma oddPrimeLeaf105Entries2_all :
    oddPrimeLeaf105Entries2.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf105Acc6 : TreeSummary :=
  ⟨7757, 8191, 45, ⟨104063570414800149, 8128⟩, ⟨13047270852762, 8128⟩, ⟨13048907307612, 8128⟩, ⟨1202124684695979076350887, 8112⟩, ⟨1202124684695979079283830, 8112⟩⟩

private lemma oddPrimeLeaf105Entries3Part0_fold :
    oddPrimeLeaf105Entries3Part0.foldl addEntrySummary oddPrimeLeaf105Acc5 = oddPrimeLeaf105Acc6 := rfl

private lemma oddPrimeLeaf105Entries3Part0_all :
    oddPrimeLeaf105Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf105Entries3Part1_fold :
    oddPrimeLeaf105Entries3Part1.foldl addEntrySummary oddPrimeLeaf105Acc6 = oddPrimeLeaf105Summary := rfl

private lemma oddPrimeLeaf105Entries3Part1_all :
    oddPrimeLeaf105Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf105_summary : leafSummary oddPrimeLeaf105Entries = oddPrimeLeaf105Summary := by
  change oddPrimeLeaf105Entries.foldl addEntrySummary oddPrimeLeaf105Init = oddPrimeLeaf105Summary
  simp only [oddPrimeLeaf105Entries, oddPrimeLeaf105Entries0, oddPrimeLeaf105Entries1, oddPrimeLeaf105Entries3, List.foldl_append,
    oddPrimeLeaf105Entries0Part0_fold, oddPrimeLeaf105Entries0Part1_fold, oddPrimeLeaf105Entries1Part0_fold,
    oddPrimeLeaf105Entries1Part1_fold, oddPrimeLeaf105Entries2_fold, oddPrimeLeaf105Entries3Part0_fold,
    oddPrimeLeaf105Entries3Part1_fold]

private lemma oddPrimeLeaf105_all : oddPrimeLeaf105Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf105Entries, oddPrimeLeaf105Entries0, oddPrimeLeaf105Entries1, oddPrimeLeaf105Entries3, List.all_append,
    oddPrimeLeaf105Entries0Part0_all, oddPrimeLeaf105Entries0Part1_all, oddPrimeLeaf105Entries1Part0_all,
    oddPrimeLeaf105Entries1Part1_all, oddPrimeLeaf105Entries2_all, oddPrimeLeaf105Entries3Part0_all,
    oddPrimeLeaf105Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf105_ne_nil : oddPrimeLeaf105Entries ≠ [] := by
  simp only [oddPrimeLeaf105Entries, oddPrimeLeaf105Entries0, oddPrimeLeaf105Entries1, oddPrimeLeaf105Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf105_strict :
    isStrictIncList (oddPrimeLeaf105Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf105Entries, oddPrimeLeaf105Entries0, oddPrimeLeaf105Entries1, oddPrimeLeaf105Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf105Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf105Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf105Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf105Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf105Entries2.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf105Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf105Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf105Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf105Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf105Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf105Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries2.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf105Entries2.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf105Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf105Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf105Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf105Entries2.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf105Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf105Entries1Part1.map (·.p) ++ (oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf105Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries1Part1.map (·.p) ++ (oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf105Entries1Part0.map (·.p) ++ (oddPrimeLeaf105Entries1Part1.map (·.p) ++ (oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf105Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries1Part0.map (·.p) ++ (oddPrimeLeaf105Entries1Part1.map (·.p) ++ (oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf105Entries0Part1.map (·.p) ++ (oddPrimeLeaf105Entries1Part0.map (·.p) ++ (oddPrimeLeaf105Entries1Part1.map (·.p) ++ (oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf105Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf105Entries0Part1.map (·.p) ++ (oddPrimeLeaf105Entries1Part0.map (·.p) ++ (oddPrimeLeaf105Entries1Part1.map (·.p) ++ (oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf105Entries0Part0.map (·.p) ++ (oddPrimeLeaf105Entries0Part1.map (·.p) ++ (oddPrimeLeaf105Entries1Part0.map (·.p) ++ (oddPrimeLeaf105Entries1Part1.map (·.p) ++ (oddPrimeLeaf105Entries2.map (·.p) ++ (oddPrimeLeaf105Entries3Part0.map (·.p) ++ (oddPrimeLeaf105Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf105_ok : checkOddPrimeTree oddPrimeLeaf105 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf105Summary oddPrimeLeaf105Entries
    oddPrimeLeaf105_ne_nil oddPrimeLeaf105_summary oddPrimeLeaf105_all oddPrimeLeaf105_strict

def oddPrimeLeaf105PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk16Part2, PrimeTable.chunk16Part3, PrimeTable.chunk16Part4, PrimeTable.chunk17Part0]

lemma oddPrimeLeaf105_primes :
    (treeFlatten oddPrimeLeaf105).map (·.p) = oddPrimeLeaf105PrimeParts.flatten := by
  change oddPrimeLeaf105Entries.map (·.p) = oddPrimeLeaf105PrimeParts.flatten
  simp only [oddPrimeLeaf105Entries, oddPrimeLeaf105PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf105Entries0_map, oddPrimeLeaf105Entries1_map, oddPrimeLeaf105Entries2_map, oddPrimeLeaf105Entries3_map]

lemma oddPrimeNode100To105_ok : checkOddPrimeTree oddPrimeNode100To105 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode100To105Summary oddPrimeLeaf100 oddPrimeLeaf105
    (by decide) rfl oddPrimeLeaf100_ok oddPrimeLeaf105_ok

def oddPrimeNode100To105PrimeParts : List (List ℕ) :=
  oddPrimeLeaf100PrimeParts ++ oddPrimeLeaf105PrimeParts

lemma oddPrimeNode100To105_primes :
    (treeFlatten oddPrimeNode100To105).map (·.p) = oddPrimeNode100To105PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode100To105Summary oddPrimeLeaf100 oddPrimeLeaf105
    oddPrimeLeaf100PrimeParts oddPrimeLeaf105PrimeParts
    oddPrimeLeaf100_primes oddPrimeLeaf105_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
