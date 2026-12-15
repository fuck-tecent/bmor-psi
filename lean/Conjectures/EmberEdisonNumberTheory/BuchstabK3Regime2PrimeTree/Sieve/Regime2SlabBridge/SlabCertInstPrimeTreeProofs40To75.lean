import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData40To75

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf40Entries0_map :
    oddPrimeLeaf40Entries0.map (·.p) = PrimeTable.chunk06Part2 := rfl

private lemma oddPrimeLeaf40Entries1_map :
    oddPrimeLeaf40Entries1.map (·.p) = PrimeTable.chunk06Part3 := rfl

private lemma oddPrimeLeaf40Entries2_map :
    oddPrimeLeaf40Entries2.map (·.p) = PrimeTable.chunk06Part4 := rfl

private lemma oddPrimeLeaf40Entries3_map :
    oddPrimeLeaf40Entries3.map (·.p) = PrimeTable.chunk07Part0 := rfl

private def oddPrimeLeaf40Init : TreeSummary :=
  ⟨2593, 2593, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf40Acc1 : TreeSummary :=
  ⟨2593, 2659, 8, ⟨56147781705101263, 8128⟩, ⟨21356061682331, 8128⟩, ⟨21364188225926, 8128⟩, ⟨1205251014899583292467722, 8112⟩, ⟨1205251014899583292990621, 8112⟩⟩

private lemma oddPrimeLeaf40Entries0Part0_fold :
    oddPrimeLeaf40Entries0Part0.foldl addEntrySummary oddPrimeLeaf40Init = oddPrimeLeaf40Acc1 := rfl

private lemma oddPrimeLeaf40Entries0Part0_all :
    oddPrimeLeaf40Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf40Acc2 : TreeSummary :=
  ⟨2593, 2693, 15, ⟨104340510166348984, 8128⟩, ⟨39336039558101, 8128⟩, ⟨39350876755081, 8128⟩, ⟨1202105780124807041555085, 8112⟩, ⟨1202105780124807042532961, 8112⟩⟩

private lemma oddPrimeLeaf40Entries0Part1_fold :
    oddPrimeLeaf40Entries0Part1.foldl addEntrySummary oddPrimeLeaf40Acc1 = oddPrimeLeaf40Acc2 := rfl

private lemma oddPrimeLeaf40Entries0Part1_all :
    oddPrimeLeaf40Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf40Acc3 : TreeSummary :=
  ⟨2593, 2741, 23, ⟨158641816172379021, 8128⟩, ⟨59309858965647, 8128⟩, ⟨59332046068696, 8128⟩, ⟨1198571719618351782572106, 8112⟩, ⟨1198571719618351784067102, 8112⟩⟩

private lemma oddPrimeLeaf40Entries1Part0_fold :
    oddPrimeLeaf40Entries1Part0.foldl addEntrySummary oddPrimeLeaf40Acc2 = oddPrimeLeaf40Acc3 := rfl

private lemma oddPrimeLeaf40Entries1Part0_all :
    oddPrimeLeaf40Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf40Acc4 : TreeSummary :=
  ⟨2593, 2797, 30, ⟨205197586131624946, 8128⟩, ⟨76089791123847, 8128⟩, ⟨76118028583538, 8128⟩, ⟨1195550042160518883150069, 8112⟩, ⟨1195550042160518885095144, 8112⟩⟩

private lemma oddPrimeLeaf40Entries1Part1_fold :
    oddPrimeLeaf40Entries1Part1.foldl addEntrySummary oddPrimeLeaf40Acc3 = oddPrimeLeaf40Acc4 := rfl

private lemma oddPrimeLeaf40Entries1Part1_all :
    oddPrimeLeaf40Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf40Acc5 : TreeSummary :=
  ⟨2593, 2857, 38, ⟨257355592386695603, 8128⟩, ⟨94518706982434, 8128⟩, ⟨94553458522714, 8128⟩, ⟨1192173813628299525901751, 8112⟩, ⟨1192173813628299528358548, 8112⟩⟩

private lemma oddPrimeLeaf40Entries2Part0_fold :
    oddPrimeLeaf40Entries2Part0.foldl addEntrySummary oddPrimeLeaf40Acc4 = oddPrimeLeaf40Acc5 := rfl

private lemma oddPrimeLeaf40Entries2Part0_all :
    oddPrimeLeaf40Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf40Acc6 : TreeSummary :=
  ⟨2593, 2903, 43, ⟨289333171141856866, 8128⟩, ⟨105601832223861, 8128⟩, ⟨105640426502776, 8128⟩, ⟨1190108603274374975039579, 8112⟩, ⟨1190108603274374977814816, 8112⟩⟩

private lemma oddPrimeLeaf40Entries2Part1_fold :
    oddPrimeLeaf40Entries2Part1.foldl addEntrySummary oddPrimeLeaf40Acc5 = oddPrimeLeaf40Acc6 := rfl

private lemma oddPrimeLeaf40Entries2Part1_all :
    oddPrimeLeaf40Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf40Entries3_fold :
    oddPrimeLeaf40Entries3.foldl addEntrySummary oddPrimeLeaf40Acc6 = oddPrimeLeaf40Summary := rfl

private lemma oddPrimeLeaf40Entries3_all :
    oddPrimeLeaf40Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf40_summary : leafSummary oddPrimeLeaf40Entries = oddPrimeLeaf40Summary := by
  change oddPrimeLeaf40Entries.foldl addEntrySummary oddPrimeLeaf40Init = oddPrimeLeaf40Summary
  simp only [oddPrimeLeaf40Entries, oddPrimeLeaf40Entries0, oddPrimeLeaf40Entries1, oddPrimeLeaf40Entries2, List.foldl_append,
    oddPrimeLeaf40Entries0Part0_fold, oddPrimeLeaf40Entries0Part1_fold, oddPrimeLeaf40Entries1Part0_fold,
    oddPrimeLeaf40Entries1Part1_fold, oddPrimeLeaf40Entries2Part0_fold, oddPrimeLeaf40Entries2Part1_fold,
    oddPrimeLeaf40Entries3_fold]

private lemma oddPrimeLeaf40_all : oddPrimeLeaf40Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf40Entries, oddPrimeLeaf40Entries0, oddPrimeLeaf40Entries1, oddPrimeLeaf40Entries2, List.all_append,
    oddPrimeLeaf40Entries0Part0_all, oddPrimeLeaf40Entries0Part1_all, oddPrimeLeaf40Entries1Part0_all,
    oddPrimeLeaf40Entries1Part1_all, oddPrimeLeaf40Entries2Part0_all, oddPrimeLeaf40Entries2Part1_all,
    oddPrimeLeaf40Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf40_ne_nil : oddPrimeLeaf40Entries ≠ [] := by
  simp only [oddPrimeLeaf40Entries, oddPrimeLeaf40Entries0, oddPrimeLeaf40Entries1, oddPrimeLeaf40Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf40_strict :
    isStrictIncList (oddPrimeLeaf40Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf40Entries, oddPrimeLeaf40Entries0, oddPrimeLeaf40Entries1, oddPrimeLeaf40Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf40Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf40Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf40Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf40Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf40Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf40Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf40Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf40Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf40Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf40Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf40Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf40Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf40Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf40Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf40Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf40Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf40Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf40Entries1Part1.map (·.p) ++ (oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf40Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries1Part1.map (·.p) ++ (oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf40Entries1Part0.map (·.p) ++ (oddPrimeLeaf40Entries1Part1.map (·.p) ++ (oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf40Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries1Part0.map (·.p) ++ (oddPrimeLeaf40Entries1Part1.map (·.p) ++ (oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf40Entries0Part1.map (·.p) ++ (oddPrimeLeaf40Entries1Part0.map (·.p) ++ (oddPrimeLeaf40Entries1Part1.map (·.p) ++ (oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf40Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf40Entries0Part1.map (·.p) ++ (oddPrimeLeaf40Entries1Part0.map (·.p) ++ (oddPrimeLeaf40Entries1Part1.map (·.p) ++ (oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf40Entries0Part0.map (·.p) ++ (oddPrimeLeaf40Entries0Part1.map (·.p) ++ (oddPrimeLeaf40Entries1Part0.map (·.p) ++ (oddPrimeLeaf40Entries1Part1.map (·.p) ++ (oddPrimeLeaf40Entries2Part0.map (·.p) ++ (oddPrimeLeaf40Entries2Part1.map (·.p) ++ (oddPrimeLeaf40Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf40_ok : checkOddPrimeTree oddPrimeLeaf40 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf40Summary oddPrimeLeaf40Entries
    oddPrimeLeaf40_ne_nil oddPrimeLeaf40_summary oddPrimeLeaf40_all oddPrimeLeaf40_strict

def oddPrimeLeaf40PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk06Part2, PrimeTable.chunk06Part3, PrimeTable.chunk06Part4, PrimeTable.chunk07Part0]

lemma oddPrimeLeaf40_primes :
    (treeFlatten oddPrimeLeaf40).map (·.p) = oddPrimeLeaf40PrimeParts.flatten := by
  change oddPrimeLeaf40Entries.map (·.p) = oddPrimeLeaf40PrimeParts.flatten
  simp only [oddPrimeLeaf40Entries, oddPrimeLeaf40PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf40Entries0_map, oddPrimeLeaf40Entries1_map, oddPrimeLeaf40Entries2_map, oddPrimeLeaf40Entries3_map]

private lemma oddPrimeLeaf45Entries0_map :
    oddPrimeLeaf45Entries0.map (·.p) = PrimeTable.chunk07Part1 := rfl

private lemma oddPrimeLeaf45Entries1_map :
    oddPrimeLeaf45Entries1.map (·.p) = PrimeTable.chunk07Part2 := rfl

private lemma oddPrimeLeaf45Entries2_map :
    oddPrimeLeaf45Entries2.map (·.p) = PrimeTable.chunk07Part3 := rfl

private lemma oddPrimeLeaf45Entries3_map :
    oddPrimeLeaf45Entries3.map (·.p) = PrimeTable.chunk07Part4 := rfl

private def oddPrimeLeaf45Init : TreeSummary :=
  ⟨2953, 2953, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf45Acc1 : TreeSummary :=
  ⟨2953, 3011, 8, ⟨49573791370374270, 8128⟩, ⟨16648299574387, 8128⟩, ⟨16653892700935, 8128⟩, ⟨1205680768848329835992720, 8112⟩, ⟨1205680768848329836515781, 8112⟩⟩

private lemma oddPrimeLeaf45Entries0Part0_fold :
    oddPrimeLeaf45Entries0Part0.foldl addEntrySummary oddPrimeLeaf45Init = oddPrimeLeaf45Acc1 := rfl

private lemma oddPrimeLeaf45Entries0Part0_all :
    oddPrimeLeaf45Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf45Acc2 : TreeSummary :=
  ⟨2953, 3067, 15, ⟨92031173814323227, 8128⟩, ⟨30604235249709, 8128⟩, ⟨30614417402589, 8128⟩, ⟨1202908486491600080485972, 8112⟩, ⟨1202908486491600081464456, 8112⟩⟩

private lemma oddPrimeLeaf45Entries0Part1_fold :
    oddPrimeLeaf45Entries0Part1.foldl addEntrySummary oddPrimeLeaf45Acc1 = oddPrimeLeaf45Acc2 := rfl

private lemma oddPrimeLeaf45Entries0Part1_all :
    oddPrimeLeaf45Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf45Acc3 : TreeSummary :=
  ⟨2953, 3163, 23, ⟨139463282369173008, 8128⟩, ⟨45845744523786, 8128⟩, ⟨45860826217479, 8128⟩, ⟨1199818925413492043745714, 8112⟩, ⟨1199818925413492045242200, 8112⟩⟩

private lemma oddPrimeLeaf45Entries1Part0_fold :
    oddPrimeLeaf45Entries1Part0.foldl addEntrySummary oddPrimeLeaf45Acc2 = oddPrimeLeaf45Acc3 := rfl

private lemma oddPrimeLeaf45Entries1Part0_all :
    oddPrimeLeaf45Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf45Acc4 : TreeSummary :=
  ⟨2953, 3209, 30, ⟨179997351137990414, 8128⟩, ⟨58565992597506, 8128⟩, ⟨58585067449477, 8128⟩, ⟨1197184977255768432729397, 8112⟩, ⟨1197184977255768434677045, 8112⟩⟩

private lemma oddPrimeLeaf45Entries1Part1_fold :
    oddPrimeLeaf45Entries1Part1.foldl addEntrySummary oddPrimeLeaf45Acc3 = oddPrimeLeaf45Acc4 := rfl

private lemma oddPrimeLeaf45Entries1Part1_all :
    oddPrimeLeaf45Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf45Acc5 : TreeSummary :=
  ⟨2953, 3271, 38, ⟨225493690180783449, 8128⟩, ⟨72588428266154, 8128⟩, ⟨72611826449257, 8128⟩, ⟨1194235470414461961778884, 8112⟩, ⟨1194235470414461964239818, 8112⟩⟩

private lemma oddPrimeLeaf45Entries2Part0_fold :
    oddPrimeLeaf45Entries2Part0.foldl addEntrySummary oddPrimeLeaf45Acc4 = oddPrimeLeaf45Acc5 := rfl

private lemma oddPrimeLeaf45Entries2Part0_all :
    oddPrimeLeaf45Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf45Acc6 : TreeSummary :=
  ⟨2953, 3329, 45, ⟨264481763773064452, 8128⟩, ⟨84356871634590, 8128⟩, ⟨84383823198216, 8128⟩, ⟨1191713681944802849643959, 8112⟩, ⟨1191713681944802852552062, 8112⟩⟩

private lemma oddPrimeLeaf45Entries2Part1_fold :
    oddPrimeLeaf45Entries2Part1.foldl addEntrySummary oddPrimeLeaf45Acc5 = oddPrimeLeaf45Acc6 := rfl

private lemma oddPrimeLeaf45Entries2Part1_all :
    oddPrimeLeaf45Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf45Entries3_fold :
    oddPrimeLeaf45Entries3.foldl addEntrySummary oddPrimeLeaf45Acc6 = oddPrimeLeaf45Summary := rfl

private lemma oddPrimeLeaf45Entries3_all :
    oddPrimeLeaf45Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf45_summary : leafSummary oddPrimeLeaf45Entries = oddPrimeLeaf45Summary := by
  change oddPrimeLeaf45Entries.foldl addEntrySummary oddPrimeLeaf45Init = oddPrimeLeaf45Summary
  simp only [oddPrimeLeaf45Entries, oddPrimeLeaf45Entries0, oddPrimeLeaf45Entries1, oddPrimeLeaf45Entries2, List.foldl_append,
    oddPrimeLeaf45Entries0Part0_fold, oddPrimeLeaf45Entries0Part1_fold, oddPrimeLeaf45Entries1Part0_fold,
    oddPrimeLeaf45Entries1Part1_fold, oddPrimeLeaf45Entries2Part0_fold, oddPrimeLeaf45Entries2Part1_fold,
    oddPrimeLeaf45Entries3_fold]

private lemma oddPrimeLeaf45_all : oddPrimeLeaf45Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf45Entries, oddPrimeLeaf45Entries0, oddPrimeLeaf45Entries1, oddPrimeLeaf45Entries2, List.all_append,
    oddPrimeLeaf45Entries0Part0_all, oddPrimeLeaf45Entries0Part1_all, oddPrimeLeaf45Entries1Part0_all,
    oddPrimeLeaf45Entries1Part1_all, oddPrimeLeaf45Entries2Part0_all, oddPrimeLeaf45Entries2Part1_all,
    oddPrimeLeaf45Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf45_ne_nil : oddPrimeLeaf45Entries ≠ [] := by
  simp only [oddPrimeLeaf45Entries, oddPrimeLeaf45Entries0, oddPrimeLeaf45Entries1, oddPrimeLeaf45Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf45_strict :
    isStrictIncList (oddPrimeLeaf45Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf45Entries, oddPrimeLeaf45Entries0, oddPrimeLeaf45Entries1, oddPrimeLeaf45Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf45Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf45Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf45Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf45Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf45Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf45Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf45Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf45Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf45Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf45Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf45Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf45Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf45Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf45Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf45Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf45Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf45Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf45Entries1Part1.map (·.p) ++ (oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf45Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries1Part1.map (·.p) ++ (oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf45Entries1Part0.map (·.p) ++ (oddPrimeLeaf45Entries1Part1.map (·.p) ++ (oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf45Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries1Part0.map (·.p) ++ (oddPrimeLeaf45Entries1Part1.map (·.p) ++ (oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf45Entries0Part1.map (·.p) ++ (oddPrimeLeaf45Entries1Part0.map (·.p) ++ (oddPrimeLeaf45Entries1Part1.map (·.p) ++ (oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf45Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf45Entries0Part1.map (·.p) ++ (oddPrimeLeaf45Entries1Part0.map (·.p) ++ (oddPrimeLeaf45Entries1Part1.map (·.p) ++ (oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf45Entries0Part0.map (·.p) ++ (oddPrimeLeaf45Entries0Part1.map (·.p) ++ (oddPrimeLeaf45Entries1Part0.map (·.p) ++ (oddPrimeLeaf45Entries1Part1.map (·.p) ++ (oddPrimeLeaf45Entries2Part0.map (·.p) ++ (oddPrimeLeaf45Entries2Part1.map (·.p) ++ (oddPrimeLeaf45Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf45_ok : checkOddPrimeTree oddPrimeLeaf45 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf45Summary oddPrimeLeaf45Entries
    oddPrimeLeaf45_ne_nil oddPrimeLeaf45_summary oddPrimeLeaf45_all oddPrimeLeaf45_strict

def oddPrimeLeaf45PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk07Part1, PrimeTable.chunk07Part2, PrimeTable.chunk07Part3, PrimeTable.chunk07Part4]

lemma oddPrimeLeaf45_primes :
    (treeFlatten oddPrimeLeaf45).map (·.p) = oddPrimeLeaf45PrimeParts.flatten := by
  change oddPrimeLeaf45Entries.map (·.p) = oddPrimeLeaf45PrimeParts.flatten
  simp only [oddPrimeLeaf45Entries, oddPrimeLeaf45PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf45Entries0_map, oddPrimeLeaf45Entries1_map, oddPrimeLeaf45Entries2_map, oddPrimeLeaf45Entries3_map]

lemma oddPrimeNode40To45_ok : checkOddPrimeTree oddPrimeNode40To45 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode40To45Summary oddPrimeLeaf40 oddPrimeLeaf45
    (by decide) rfl oddPrimeLeaf40_ok oddPrimeLeaf45_ok

def oddPrimeNode40To45PrimeParts : List (List ℕ) :=
  oddPrimeLeaf40PrimeParts ++ oddPrimeLeaf45PrimeParts

lemma oddPrimeNode40To45_primes :
    (treeFlatten oddPrimeNode40To45).map (·.p) = oddPrimeNode40To45PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode40To45Summary oddPrimeLeaf40 oddPrimeLeaf45
    oddPrimeLeaf40PrimeParts oddPrimeLeaf45PrimeParts
    oddPrimeLeaf40_primes oddPrimeLeaf45_primes

private lemma oddPrimeLeaf50Entries0_map :
    oddPrimeLeaf50Entries0.map (·.p) = PrimeTable.chunk07Part5 := rfl

private lemma oddPrimeLeaf50Entries1_map :
    oddPrimeLeaf50Entries1.map (·.p) = PrimeTable.chunk08Part0 := rfl

private lemma oddPrimeLeaf50Entries2_map :
    oddPrimeLeaf50Entries2.map (·.p) = PrimeTable.chunk08Part1 := rfl

private lemma oddPrimeLeaf50Entries3_map :
    oddPrimeLeaf50Entries3.map (·.p) = PrimeTable.chunk08Part2 := rfl

private def oddPrimeLeaf50Init : TreeSummary :=
  ⟨3347, 3347, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf50Acc1 : TreeSummary :=
  ⟨3347, 3407, 8, ⟨43743126658774351, 8128⟩, ⟨12962662312811, 8128⟩, ⟨12966504869501, 8128⟩, ⟨1206062042406783937358696, 8112⟩, ⟨1206062042406783937881905, 8112⟩⟩

private lemma oddPrimeLeaf50Entries0Part0_fold :
    oddPrimeLeaf50Entries0Part0.foldl addEntrySummary oddPrimeLeaf50Init = oddPrimeLeaf50Acc1 := rfl

private lemma oddPrimeLeaf50Entries0Part0_all :
    oddPrimeLeaf50Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf50Acc2 : TreeSummary :=
  ⟨3347, 3413, 9, ⟨49149558098900246, 8128⟩, ⟨14546732468137, 8128⟩, ⟨14551039289234, 8128⟩, ⟨1205708565841014070982310, 8112⟩, ⟨1205708565841014071570747, 8112⟩⟩

private lemma oddPrimeLeaf50Entries0Part1_fold :
    oddPrimeLeaf50Entries0Part1.foldl addEntrySummary oddPrimeLeaf50Acc1 = oddPrimeLeaf50Acc2 := rfl

private lemma oddPrimeLeaf50Entries0Part1_all :
    oddPrimeLeaf50Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf50Acc3 : TreeSummary :=
  ⟨3347, 3491, 17, ⟨91798774794235275, 8128⟩, ⟨26869144719347, 8128⟩, ⟨26877012891019, 8128⟩, ⟨1202923763190198470369805, 8112⟩, ⟨1202923763190198471478725, 8112⟩⟩

private lemma oddPrimeLeaf50Entries1Part0_fold :
    oddPrimeLeaf50Entries1Part0.foldl addEntrySummary oddPrimeLeaf50Acc2 = oddPrimeLeaf50Acc3 := rfl

private lemma oddPrimeLeaf50Entries1Part0_all :
    oddPrimeLeaf50Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf50Acc4 : TreeSummary :=
  ⟨3347, 3539, 24, ⟨128471224936729739, 8128⟩, ⟨37281394665521, 8128⟩, ⟨37292220021536, 8128⟩, ⟨1200534366241480230109081, 8112⟩, ⟨1200534366241480231671503, 8112⟩⟩

private lemma oddPrimeLeaf50Entries1Part1_fold :
    oddPrimeLeaf50Entries1Part1.foldl addEntrySummary oddPrimeLeaf50Acc3 = oddPrimeLeaf50Acc4 := rfl

private lemma oddPrimeLeaf50Entries1Part1_all :
    oddPrimeLeaf50Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf50Acc5 : TreeSummary :=
  ⟨3347, 3593, 32, ⟨169861607409135908, 8128⟩, ⟨48887260434774, 8128⟩, ⟨48901341065233, 8128⟩, ⟨1197843277503611991150265, 8112⟩, ⟨1197843277503611993228819, 8112⟩⟩

private lemma oddPrimeLeaf50Entries2Part0_fold :
    oddPrimeLeaf50Entries2Part0.foldl addEntrySummary oddPrimeLeaf50Acc4 = oddPrimeLeaf50Acc5 := rfl

private lemma oddPrimeLeaf50Entries2Part0_all :
    oddPrimeLeaf50Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf50Acc6 : TreeSummary :=
  ⟨3347, 3643, 39, ⟨205498756983800442, 8128⟩, ⟨58719970021907, 8128⟩, ⟨58736764392179, 8128⟩, ⟨1195531086652609140773221, 8112⟩, ⟨1195531086652609143301564, 8112⟩⟩

private lemma oddPrimeLeaf50Entries2Part1_fold :
    oddPrimeLeaf50Entries2Part1.foldl addEntrySummary oddPrimeLeaf50Acc5 = oddPrimeLeaf50Acc6 := rfl

private lemma oddPrimeLeaf50Entries2Part1_all :
    oddPrimeLeaf50Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf50Entries3_fold :
    oddPrimeLeaf50Entries3.foldl addEntrySummary oddPrimeLeaf50Acc6 = oddPrimeLeaf50Summary := rfl

private lemma oddPrimeLeaf50Entries3_all :
    oddPrimeLeaf50Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf50_summary : leafSummary oddPrimeLeaf50Entries = oddPrimeLeaf50Summary := by
  change oddPrimeLeaf50Entries.foldl addEntrySummary oddPrimeLeaf50Init = oddPrimeLeaf50Summary
  simp only [oddPrimeLeaf50Entries, oddPrimeLeaf50Entries0, oddPrimeLeaf50Entries1, oddPrimeLeaf50Entries2, List.foldl_append,
    oddPrimeLeaf50Entries0Part0_fold, oddPrimeLeaf50Entries0Part1_fold, oddPrimeLeaf50Entries1Part0_fold,
    oddPrimeLeaf50Entries1Part1_fold, oddPrimeLeaf50Entries2Part0_fold, oddPrimeLeaf50Entries2Part1_fold,
    oddPrimeLeaf50Entries3_fold]

private lemma oddPrimeLeaf50_all : oddPrimeLeaf50Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf50Entries, oddPrimeLeaf50Entries0, oddPrimeLeaf50Entries1, oddPrimeLeaf50Entries2, List.all_append,
    oddPrimeLeaf50Entries0Part0_all, oddPrimeLeaf50Entries0Part1_all, oddPrimeLeaf50Entries1Part0_all,
    oddPrimeLeaf50Entries1Part1_all, oddPrimeLeaf50Entries2Part0_all, oddPrimeLeaf50Entries2Part1_all,
    oddPrimeLeaf50Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf50_ne_nil : oddPrimeLeaf50Entries ≠ [] := by
  simp only [oddPrimeLeaf50Entries, oddPrimeLeaf50Entries0, oddPrimeLeaf50Entries1, oddPrimeLeaf50Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf50_strict :
    isStrictIncList (oddPrimeLeaf50Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf50Entries, oddPrimeLeaf50Entries0, oddPrimeLeaf50Entries1, oddPrimeLeaf50Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf50Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf50Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf50Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf50Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf50Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf50Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf50Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf50Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf50Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf50Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf50Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf50Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf50Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf50Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf50Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf50Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf50Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf50Entries1Part1.map (·.p) ++ (oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf50Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries1Part1.map (·.p) ++ (oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf50Entries1Part0.map (·.p) ++ (oddPrimeLeaf50Entries1Part1.map (·.p) ++ (oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf50Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries1Part0.map (·.p) ++ (oddPrimeLeaf50Entries1Part1.map (·.p) ++ (oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf50Entries0Part1.map (·.p) ++ (oddPrimeLeaf50Entries1Part0.map (·.p) ++ (oddPrimeLeaf50Entries1Part1.map (·.p) ++ (oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf50Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf50Entries0Part1.map (·.p) ++ (oddPrimeLeaf50Entries1Part0.map (·.p) ++ (oddPrimeLeaf50Entries1Part1.map (·.p) ++ (oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf50Entries0Part0.map (·.p) ++ (oddPrimeLeaf50Entries0Part1.map (·.p) ++ (oddPrimeLeaf50Entries1Part0.map (·.p) ++ (oddPrimeLeaf50Entries1Part1.map (·.p) ++ (oddPrimeLeaf50Entries2Part0.map (·.p) ++ (oddPrimeLeaf50Entries2Part1.map (·.p) ++ (oddPrimeLeaf50Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf50_ok : checkOddPrimeTree oddPrimeLeaf50 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf50Summary oddPrimeLeaf50Entries
    oddPrimeLeaf50_ne_nil oddPrimeLeaf50_summary oddPrimeLeaf50_all oddPrimeLeaf50_strict

def oddPrimeLeaf50PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk07Part5, PrimeTable.chunk08Part0, PrimeTable.chunk08Part1, PrimeTable.chunk08Part2]

lemma oddPrimeLeaf50_primes :
    (treeFlatten oddPrimeLeaf50).map (·.p) = oddPrimeLeaf50PrimeParts.flatten := by
  change oddPrimeLeaf50Entries.map (·.p) = oddPrimeLeaf50PrimeParts.flatten
  simp only [oddPrimeLeaf50Entries, oddPrimeLeaf50PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf50Entries0_map, oddPrimeLeaf50Entries1_map, oddPrimeLeaf50Entries2_map, oddPrimeLeaf50Entries3_map]

private lemma oddPrimeLeaf55Entries0_map :
    oddPrimeLeaf55Entries0.map (·.p) = PrimeTable.chunk08Part3 := rfl

private lemma oddPrimeLeaf55Entries1_map :
    oddPrimeLeaf55Entries1.map (·.p) = PrimeTable.chunk08Part4 := rfl

private lemma oddPrimeLeaf55Entries2_map :
    oddPrimeLeaf55Entries2.map (·.p) = PrimeTable.chunk09Part0 := rfl

private lemma oddPrimeLeaf55Entries3_map :
    oddPrimeLeaf55Entries3.map (·.p) = PrimeTable.chunk09Part1 := rfl

private def oddPrimeLeaf55Init : TreeSummary :=
  ⟨3719, 3719, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf55Acc1 : TreeSummary :=
  ⟨3719, 3779, 8, ⟨39372656335133902, 8128⟩, ⟨10502130741386, 8128⟩, ⟨10504932879544, 8128⟩, ⟨1206347901417295468679590, 8112⟩, ⟨1206347901417295469202906, 8112⟩⟩

private lemma oddPrimeLeaf55Entries0Part0_fold :
    oddPrimeLeaf55Entries0Part0.foldl addEntrySummary oddPrimeLeaf55Init = oddPrimeLeaf55Acc1 := rfl

private lemma oddPrimeLeaf55Entries0Part0_all :
    oddPrimeLeaf55Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf55Acc2 : TreeSummary :=
  ⟨3719, 3847, 15, ⟨73214346437796100, 8128⟩, ⟨19369251753267, 8128⟩, ⟨19374377896886, 8128⟩, ⟨1204136521042911569736276, 8112⟩, ⟨1204136521042911570715695, 8112⟩⟩

private lemma oddPrimeLeaf55Entries0Part1_fold :
    oddPrimeLeaf55Entries0Part1.foldl addEntrySummary oddPrimeLeaf55Acc1 = oddPrimeLeaf55Acc2 := rfl

private lemma oddPrimeLeaf55Entries0Part1_all :
    oddPrimeLeaf55Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf55Acc3 : TreeSummary :=
  ⟨3719, 3907, 22, ⟨106551796344279177, 8128⟩, ⟨27974135864559, 8128⟩, ⟨27981483680087, 8128⟩, ⟨1201962058025370850422031, 8112⟩, ⟨1201962058025370851855915, 8112⟩⟩

private lemma oddPrimeLeaf55Entries1_fold :
    oddPrimeLeaf55Entries1.foldl addEntrySummary oddPrimeLeaf55Acc2 = oddPrimeLeaf55Acc3 := rfl

private lemma oddPrimeLeaf55Entries1_all :
    oddPrimeLeaf55Entries1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf55Acc4 : TreeSummary :=
  ⟨3719, 3947, 30, ⟨144136230125732570, 8128⟩, ⟨37543864420597, 8128⟩, ⟨37553649517758, 8128⟩, ⟨1199515294776270360600733, 8112⟩, ⟨1199515294776270362552045, 8112⟩⟩

private lemma oddPrimeLeaf55Entries2Part0_fold :
    oddPrimeLeaf55Entries2Part0.foldl addEntrySummary oddPrimeLeaf55Acc3 = oddPrimeLeaf55Acc4 := rfl

private lemma oddPrimeLeaf55Entries2Part0_all :
    oddPrimeLeaf55Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf55Acc5 : TreeSummary :=
  ⟨3719, 4019, 37, ⟨176427779169985086, 8128⟩, ⟨45617300874721, 8128⟩, ⟨45629105005905, 8128⟩, ⟨1197417083862927902379871, 8112⟩, ⟨1197417083862927904782276, 8112⟩⟩

private lemma oddPrimeLeaf55Entries2Part1_fold :
    oddPrimeLeaf55Entries2Part1.foldl addEntrySummary oddPrimeLeaf55Acc4 = oddPrimeLeaf55Acc5 := rfl

private lemma oddPrimeLeaf55Entries2Part1_all :
    oddPrimeLeaf55Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf55Acc6 : TreeSummary :=
  ⟨3719, 4091, 45, ⟨212822020569335765, 8128⟩, ⟨54590811107329, 8128⟩, ⟨54604828399373, 8128⟩, ⟨1195056694991479418106397, 8112⟩, ⟨1195056694991479421022478, 8112⟩⟩

private lemma oddPrimeLeaf55Entries3Part0_fold :
    oddPrimeLeaf55Entries3Part0.foldl addEntrySummary oddPrimeLeaf55Acc5 = oddPrimeLeaf55Acc6 := rfl

private lemma oddPrimeLeaf55Entries3Part0_all :
    oddPrimeLeaf55Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf55Entries3Part1_fold :
    oddPrimeLeaf55Entries3Part1.foldl addEntrySummary oddPrimeLeaf55Acc6 = oddPrimeLeaf55Summary := rfl

private lemma oddPrimeLeaf55Entries3Part1_all :
    oddPrimeLeaf55Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf55_summary : leafSummary oddPrimeLeaf55Entries = oddPrimeLeaf55Summary := by
  change oddPrimeLeaf55Entries.foldl addEntrySummary oddPrimeLeaf55Init = oddPrimeLeaf55Summary
  simp only [oddPrimeLeaf55Entries, oddPrimeLeaf55Entries0, oddPrimeLeaf55Entries2, oddPrimeLeaf55Entries3, List.foldl_append,
    oddPrimeLeaf55Entries0Part0_fold, oddPrimeLeaf55Entries0Part1_fold, oddPrimeLeaf55Entries1_fold,
    oddPrimeLeaf55Entries2Part0_fold, oddPrimeLeaf55Entries2Part1_fold, oddPrimeLeaf55Entries3Part0_fold,
    oddPrimeLeaf55Entries3Part1_fold]

private lemma oddPrimeLeaf55_all : oddPrimeLeaf55Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf55Entries, oddPrimeLeaf55Entries0, oddPrimeLeaf55Entries2, oddPrimeLeaf55Entries3, List.all_append,
    oddPrimeLeaf55Entries0Part0_all, oddPrimeLeaf55Entries0Part1_all, oddPrimeLeaf55Entries1_all,
    oddPrimeLeaf55Entries2Part0_all, oddPrimeLeaf55Entries2Part1_all, oddPrimeLeaf55Entries3Part0_all,
    oddPrimeLeaf55Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf55_ne_nil : oddPrimeLeaf55Entries ≠ [] := by
  simp only [oddPrimeLeaf55Entries, oddPrimeLeaf55Entries0, oddPrimeLeaf55Entries2, oddPrimeLeaf55Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf55_strict :
    isStrictIncList (oddPrimeLeaf55Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf55Entries, oddPrimeLeaf55Entries0, oddPrimeLeaf55Entries2, oddPrimeLeaf55Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf55Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf55Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf55Entries1.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf55Entries2Part0.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf55Entries2Part1.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf55Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf55Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf55Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf55Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf55Entries1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf55Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf55Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf55Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf55Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf55Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf55Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf55Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf55Entries2Part0.map (·.p) ++ (oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf55Entries1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries2Part0.map (·.p) ++ (oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf55Entries1.map (·.p) ++ (oddPrimeLeaf55Entries2Part0.map (·.p) ++ (oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf55Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries1.map (·.p) ++ (oddPrimeLeaf55Entries2Part0.map (·.p) ++ (oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf55Entries0Part1.map (·.p) ++ (oddPrimeLeaf55Entries1.map (·.p) ++ (oddPrimeLeaf55Entries2Part0.map (·.p) ++ (oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf55Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf55Entries0Part1.map (·.p) ++ (oddPrimeLeaf55Entries1.map (·.p) ++ (oddPrimeLeaf55Entries2Part0.map (·.p) ++ (oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf55Entries0Part0.map (·.p) ++ (oddPrimeLeaf55Entries0Part1.map (·.p) ++ (oddPrimeLeaf55Entries1.map (·.p) ++ (oddPrimeLeaf55Entries2Part0.map (·.p) ++ (oddPrimeLeaf55Entries2Part1.map (·.p) ++ (oddPrimeLeaf55Entries3Part0.map (·.p) ++ (oddPrimeLeaf55Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf55_ok : checkOddPrimeTree oddPrimeLeaf55 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf55Summary oddPrimeLeaf55Entries
    oddPrimeLeaf55_ne_nil oddPrimeLeaf55_summary oddPrimeLeaf55_all oddPrimeLeaf55_strict

def oddPrimeLeaf55PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk08Part3, PrimeTable.chunk08Part4, PrimeTable.chunk09Part0, PrimeTable.chunk09Part1]

lemma oddPrimeLeaf55_primes :
    (treeFlatten oddPrimeLeaf55).map (·.p) = oddPrimeLeaf55PrimeParts.flatten := by
  change oddPrimeLeaf55Entries.map (·.p) = oddPrimeLeaf55PrimeParts.flatten
  simp only [oddPrimeLeaf55Entries, oddPrimeLeaf55PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf55Entries0_map, oddPrimeLeaf55Entries1_map, oddPrimeLeaf55Entries2_map, oddPrimeLeaf55Entries3_map]

lemma oddPrimeNode50To55_ok : checkOddPrimeTree oddPrimeNode50To55 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode50To55Summary oddPrimeLeaf50 oddPrimeLeaf55
    (by decide) rfl oddPrimeLeaf50_ok oddPrimeLeaf55_ok

def oddPrimeNode50To55PrimeParts : List (List ℕ) :=
  oddPrimeLeaf50PrimeParts ++ oddPrimeLeaf55PrimeParts

lemma oddPrimeNode50To55_primes :
    (treeFlatten oddPrimeNode50To55).map (·.p) = oddPrimeNode50To55PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode50To55Summary oddPrimeLeaf50 oddPrimeLeaf55
    oddPrimeLeaf50PrimeParts oddPrimeLeaf55PrimeParts
    oddPrimeLeaf50_primes oddPrimeLeaf55_primes

lemma oddPrimeNode40To55_ok : checkOddPrimeTree oddPrimeNode40To55 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode40To55Summary oddPrimeNode40To45 oddPrimeNode50To55
    (by decide) rfl oddPrimeNode40To45_ok oddPrimeNode50To55_ok

def oddPrimeNode40To55PrimeParts : List (List ℕ) :=
  oddPrimeNode40To45PrimeParts ++ oddPrimeNode50To55PrimeParts

lemma oddPrimeNode40To55_primes :
    (treeFlatten oddPrimeNode40To55).map (·.p) = oddPrimeNode40To55PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode40To55Summary oddPrimeNode40To45 oddPrimeNode50To55
    oddPrimeNode40To45PrimeParts oddPrimeNode50To55PrimeParts
    oddPrimeNode40To45_primes oddPrimeNode50To55_primes

private lemma oddPrimeLeaf60Entries0_map :
    oddPrimeLeaf60Entries0.map (·.p) = PrimeTable.chunk09Part2 := rfl

private lemma oddPrimeLeaf60Entries1_map :
    oddPrimeLeaf60Entries1.map (·.p) = PrimeTable.chunk09Part3 := rfl

private lemma oddPrimeLeaf60Entries2_map :
    oddPrimeLeaf60Entries2.map (·.p) = PrimeTable.chunk09Part4 := rfl

private lemma oddPrimeLeaf60Entries3_map :
    oddPrimeLeaf60Entries3.map (·.p) = PrimeTable.chunk10Part0 := rfl

private def oddPrimeLeaf60Init : TreeSummary :=
  ⟨4111, 4111, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf60Acc1 : TreeSummary :=
  ⟨4111, 4159, 8, ⟨35667937105992815, 8128⟩, ⟨8618816039013, 8128⟩, ⟨8620899227105, 8128⟩, ⟨1206590262127520810592319, 8112⟩, ⟨1206590262127520811115728, 8112⟩⟩

private lemma oddPrimeLeaf60Entries0Part0_fold :
    oddPrimeLeaf60Entries0Part0.foldl addEntrySummary oddPrimeLeaf60Init = oddPrimeLeaf60Acc1 := rfl

private lemma oddPrimeLeaf60Entries0Part0_all :
    oddPrimeLeaf60Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf60Acc2 : TreeSummary :=
  ⟨4111, 4231, 15, ⟨66331672637056745, 8128⟩, ⟨15898902479824, 8128⟩, ⟨15902714522479, 8128⟩, ⟨1204585994220479203939706, 8112⟩, ⟨1204585994220479204919466, 8112⟩⟩

private lemma oddPrimeLeaf60Entries0Part1_fold :
    oddPrimeLeaf60Entries0Part1.foldl addEntrySummary oddPrimeLeaf60Acc1 = oddPrimeLeaf60Acc2 := rfl

private lemma oddPrimeLeaf60Entries0Part1_all :
    oddPrimeLeaf60Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf60Acc3 : TreeSummary :=
  ⟨4111, 4283, 23, ⟨100977874232015660, 8128⟩, ⟨24031029185156, 8128⟩, ⟨24036750461696, 8128⟩, ⟨1202325429861561659682428, 8112⟩, ⟨1202325429861561661181905, 8112⟩⟩

private lemma oddPrimeLeaf60Entries1Part0_fold :
    oddPrimeLeaf60Entries1Part0.foldl addEntrySummary oddPrimeLeaf60Acc2 = oddPrimeLeaf60Acc3 := rfl

private lemma oddPrimeLeaf60Entries1Part0_all :
    oddPrimeLeaf60Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf60Acc4 : TreeSummary :=
  ⟨4111, 4357, 30, ⟨130821967726169500, 8128⟩, ⟨30927261411234, 8128⟩, ⟨30934576653560, 8128⟩, ⟨1200381593997321723352707, 8112⟩, ⟨1200381593997321725305382, 8112⟩⟩

private lemma oddPrimeLeaf60Entries1Part1_fold :
    oddPrimeLeaf60Entries1Part1.foldl addEntrySummary oddPrimeLeaf60Acc3 = oddPrimeLeaf60Acc4 := rfl

private lemma oddPrimeLeaf60Entries1Part1_all :
    oddPrimeLeaf60Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf60Acc5 : TreeSummary :=
  ⟨4111, 4409, 35, ⟨151853305789877827, 8128⟩, ⟨35721849043337, 8128⟩, ⟨35730257589414, 8128⟩, ⟨1199013649576123376789700, 8112⟩, ⟨1199013649576123379065223, 8112⟩⟩

private lemma oddPrimeLeaf60Entries2_fold :
    oddPrimeLeaf60Entries2.foldl addEntrySummary oddPrimeLeaf60Acc4 = oddPrimeLeaf60Acc5 := rfl

private lemma oddPrimeLeaf60Entries2_all :
    oddPrimeLeaf60Entries2.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf60Acc6 : TreeSummary :=
  ⟨4111, 4481, 43, ⟨185038952529101692, 8128⟩, ⟨43182915547277, 8128⟩, ⟨43193001957872, 8128⟩, ⟨1196858323942294232143359, 8112⟩, ⟨1196858323942294234933970, 8112⟩⟩

private lemma oddPrimeLeaf60Entries3Part0_fold :
    oddPrimeLeaf60Entries3Part0.foldl addEntrySummary oddPrimeLeaf60Acc5 = oddPrimeLeaf60Acc6 := rfl

private lemma oddPrimeLeaf60Entries3Part0_all :
    oddPrimeLeaf60Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf60Entries3Part1_fold :
    oddPrimeLeaf60Entries3Part1.foldl addEntrySummary oddPrimeLeaf60Acc6 = oddPrimeLeaf60Summary := rfl

private lemma oddPrimeLeaf60Entries3Part1_all :
    oddPrimeLeaf60Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf60_summary : leafSummary oddPrimeLeaf60Entries = oddPrimeLeaf60Summary := by
  change oddPrimeLeaf60Entries.foldl addEntrySummary oddPrimeLeaf60Init = oddPrimeLeaf60Summary
  simp only [oddPrimeLeaf60Entries, oddPrimeLeaf60Entries0, oddPrimeLeaf60Entries1, oddPrimeLeaf60Entries3, List.foldl_append,
    oddPrimeLeaf60Entries0Part0_fold, oddPrimeLeaf60Entries0Part1_fold, oddPrimeLeaf60Entries1Part0_fold,
    oddPrimeLeaf60Entries1Part1_fold, oddPrimeLeaf60Entries2_fold, oddPrimeLeaf60Entries3Part0_fold,
    oddPrimeLeaf60Entries3Part1_fold]

private lemma oddPrimeLeaf60_all : oddPrimeLeaf60Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf60Entries, oddPrimeLeaf60Entries0, oddPrimeLeaf60Entries1, oddPrimeLeaf60Entries3, List.all_append,
    oddPrimeLeaf60Entries0Part0_all, oddPrimeLeaf60Entries0Part1_all, oddPrimeLeaf60Entries1Part0_all,
    oddPrimeLeaf60Entries1Part1_all, oddPrimeLeaf60Entries2_all, oddPrimeLeaf60Entries3Part0_all,
    oddPrimeLeaf60Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf60_ne_nil : oddPrimeLeaf60Entries ≠ [] := by
  simp only [oddPrimeLeaf60Entries, oddPrimeLeaf60Entries0, oddPrimeLeaf60Entries1, oddPrimeLeaf60Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf60_strict :
    isStrictIncList (oddPrimeLeaf60Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf60Entries, oddPrimeLeaf60Entries0, oddPrimeLeaf60Entries1, oddPrimeLeaf60Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf60Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf60Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf60Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf60Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf60Entries2.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf60Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf60Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf60Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf60Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf60Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf60Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries2.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf60Entries2.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf60Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf60Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf60Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf60Entries2.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf60Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf60Entries1Part1.map (·.p) ++ (oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf60Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries1Part1.map (·.p) ++ (oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf60Entries1Part0.map (·.p) ++ (oddPrimeLeaf60Entries1Part1.map (·.p) ++ (oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf60Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries1Part0.map (·.p) ++ (oddPrimeLeaf60Entries1Part1.map (·.p) ++ (oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf60Entries0Part1.map (·.p) ++ (oddPrimeLeaf60Entries1Part0.map (·.p) ++ (oddPrimeLeaf60Entries1Part1.map (·.p) ++ (oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf60Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf60Entries0Part1.map (·.p) ++ (oddPrimeLeaf60Entries1Part0.map (·.p) ++ (oddPrimeLeaf60Entries1Part1.map (·.p) ++ (oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf60Entries0Part0.map (·.p) ++ (oddPrimeLeaf60Entries0Part1.map (·.p) ++ (oddPrimeLeaf60Entries1Part0.map (·.p) ++ (oddPrimeLeaf60Entries1Part1.map (·.p) ++ (oddPrimeLeaf60Entries2.map (·.p) ++ (oddPrimeLeaf60Entries3Part0.map (·.p) ++ (oddPrimeLeaf60Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf60_ok : checkOddPrimeTree oddPrimeLeaf60 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf60Summary oddPrimeLeaf60Entries
    oddPrimeLeaf60_ne_nil oddPrimeLeaf60_summary oddPrimeLeaf60_all oddPrimeLeaf60_strict

def oddPrimeLeaf60PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk09Part2, PrimeTable.chunk09Part3, PrimeTable.chunk09Part4, PrimeTable.chunk10Part0]

lemma oddPrimeLeaf60_primes :
    (treeFlatten oddPrimeLeaf60).map (·.p) = oddPrimeLeaf60PrimeParts.flatten := by
  change oddPrimeLeaf60Entries.map (·.p) = oddPrimeLeaf60PrimeParts.flatten
  simp only [oddPrimeLeaf60Entries, oddPrimeLeaf60PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf60Entries0_map, oddPrimeLeaf60Entries1_map, oddPrimeLeaf60Entries2_map, oddPrimeLeaf60Entries3_map]

private lemma oddPrimeLeaf65Entries0_map :
    oddPrimeLeaf65Entries0.map (·.p) = PrimeTable.chunk10Part1 := rfl

private lemma oddPrimeLeaf65Entries1_map :
    oddPrimeLeaf65Entries1.map (·.p) = PrimeTable.chunk10Part2 := rfl

private lemma oddPrimeLeaf65Entries2_map :
    oddPrimeLeaf65Entries2.map (·.p) = PrimeTable.chunk10Part3 := rfl

private lemma oddPrimeLeaf65Entries3_map :
    oddPrimeLeaf65Entries3.map (·.p) = PrimeTable.chunk10Part4 := rfl

private def oddPrimeLeaf65Init : TreeSummary :=
  ⟨4517, 4517, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf65Acc1 : TreeSummary :=
  ⟨4517, 4583, 8, ⟨32472116464520630, 8128⟩, ⟨7143759168941, 8128⟩, ⟨7145331157719, 8128⟩, ⟨1206799365189518202017127, 8112⟩, ⟨1206799365189518202540615, 8112⟩⟩

private lemma oddPrimeLeaf65Entries0Part0_fold :
    oddPrimeLeaf65Entries0Part0.foldl addEntrySummary oddPrimeLeaf65Init = oddPrimeLeaf65Acc1 := rfl

private lemma oddPrimeLeaf65Entries0Part0_all :
    oddPrimeLeaf65Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf65Acc2 : TreeSummary :=
  ⟨4517, 4643, 15, ⟨60436093408478350, 8128⟩, ⟨13198482437661, 8128⟩, ⟨13201365695889, 8128⟩, ⟨1204971129668378136151135, 8112⟩, ⟨1204971129668378137131187, 8112⟩⟩

private lemma oddPrimeLeaf65Entries0Part1_fold :
    oddPrimeLeaf65Entries0Part1.foldl addEntrySummary oddPrimeLeaf65Acc1 = oddPrimeLeaf65Acc2 := rfl

private lemma oddPrimeLeaf65Entries0Part1_all :
    oddPrimeLeaf65Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf65Acc3 : TreeSummary :=
  ⟨4517, 4703, 23, ⟨92038679890222456, 8128⟩, ⟨19964748794934, 8128⟩, ⟨19969081075475, 8128⟩, ⟨1202908344239276825143561, 8112⟩, ⟨1202908344239276826643735, 8112⟩⟩

private lemma oddPrimeLeaf65Entries1Part0_fold :
    oddPrimeLeaf65Entries1Part0.foldl addEntrySummary oddPrimeLeaf65Acc2 = oddPrimeLeaf65Acc3 := rfl

private lemma oddPrimeLeaf65Entries1Part0_all :
    oddPrimeLeaf65Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf65Acc4 : TreeSummary :=
  ⟨4517, 4783, 30, ⟨119271392639216825, 8128⟩, ⟨25706983744285, 8128⟩, ⟨25712527099893, 8128⟩, ⟨1201133627871423537158330, 8112⟩, ⟨1201133627871423539112188, 8112⟩⟩

private lemma oddPrimeLeaf65Entries1Part1_fold :
    oddPrimeLeaf65Entries1Part1.foldl addEntrySummary oddPrimeLeaf65Acc3 = oddPrimeLeaf65Acc4 := rfl

private lemma oddPrimeLeaf65Entries1Part1_all :
    oddPrimeLeaf65Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf65Acc5 : TreeSummary :=
  ⟨4517, 4831, 38, ⟨149998635950980825, 8128⟩, ⟨32103609372305, 8128⟩, ⟨32110484630751, 8128⟩, ⟨1199134324376427994720516, 8112⟩, ⟨1199134324376427997191279, 8112⟩⟩

private lemma oddPrimeLeaf65Entries2Part0_fold :
    oddPrimeLeaf65Entries2Part0.foldl addEntrySummary oddPrimeLeaf65Acc4 = oddPrimeLeaf65Acc5 := rfl

private lemma oddPrimeLeaf65Entries2Part0_all :
    oddPrimeLeaf65Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf65Acc6 : TreeSummary :=
  ⟨4517, 4919, 45, ⟨176411624007613988, 8128⟩, ⟨37505373263807, 8128⟩, ⟨37513353490010, 8128⟩, ⟨1197418396017395692791750, 8112⟩, ⟨1197418396017395695713464, 8112⟩⟩

private lemma oddPrimeLeaf65Entries2Part1_fold :
    oddPrimeLeaf65Entries2Part1.foldl addEntrySummary oddPrimeLeaf65Acc5 = oddPrimeLeaf65Acc6 := rfl

private lemma oddPrimeLeaf65Entries2Part1_all :
    oddPrimeLeaf65Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf65Entries3_fold :
    oddPrimeLeaf65Entries3.foldl addEntrySummary oddPrimeLeaf65Acc6 = oddPrimeLeaf65Summary := rfl

private lemma oddPrimeLeaf65Entries3_all :
    oddPrimeLeaf65Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf65_summary : leafSummary oddPrimeLeaf65Entries = oddPrimeLeaf65Summary := by
  change oddPrimeLeaf65Entries.foldl addEntrySummary oddPrimeLeaf65Init = oddPrimeLeaf65Summary
  simp only [oddPrimeLeaf65Entries, oddPrimeLeaf65Entries0, oddPrimeLeaf65Entries1, oddPrimeLeaf65Entries2, List.foldl_append,
    oddPrimeLeaf65Entries0Part0_fold, oddPrimeLeaf65Entries0Part1_fold, oddPrimeLeaf65Entries1Part0_fold,
    oddPrimeLeaf65Entries1Part1_fold, oddPrimeLeaf65Entries2Part0_fold, oddPrimeLeaf65Entries2Part1_fold,
    oddPrimeLeaf65Entries3_fold]

private lemma oddPrimeLeaf65_all : oddPrimeLeaf65Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf65Entries, oddPrimeLeaf65Entries0, oddPrimeLeaf65Entries1, oddPrimeLeaf65Entries2, List.all_append,
    oddPrimeLeaf65Entries0Part0_all, oddPrimeLeaf65Entries0Part1_all, oddPrimeLeaf65Entries1Part0_all,
    oddPrimeLeaf65Entries1Part1_all, oddPrimeLeaf65Entries2Part0_all, oddPrimeLeaf65Entries2Part1_all,
    oddPrimeLeaf65Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf65_ne_nil : oddPrimeLeaf65Entries ≠ [] := by
  simp only [oddPrimeLeaf65Entries, oddPrimeLeaf65Entries0, oddPrimeLeaf65Entries1, oddPrimeLeaf65Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf65_strict :
    isStrictIncList (oddPrimeLeaf65Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf65Entries, oddPrimeLeaf65Entries0, oddPrimeLeaf65Entries1, oddPrimeLeaf65Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf65Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf65Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf65Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf65Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf65Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf65Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf65Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf65Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf65Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf65Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf65Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf65Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf65Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf65Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf65Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf65Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf65Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf65Entries1Part1.map (·.p) ++ (oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf65Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries1Part1.map (·.p) ++ (oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf65Entries1Part0.map (·.p) ++ (oddPrimeLeaf65Entries1Part1.map (·.p) ++ (oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf65Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries1Part0.map (·.p) ++ (oddPrimeLeaf65Entries1Part1.map (·.p) ++ (oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf65Entries0Part1.map (·.p) ++ (oddPrimeLeaf65Entries1Part0.map (·.p) ++ (oddPrimeLeaf65Entries1Part1.map (·.p) ++ (oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf65Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf65Entries0Part1.map (·.p) ++ (oddPrimeLeaf65Entries1Part0.map (·.p) ++ (oddPrimeLeaf65Entries1Part1.map (·.p) ++ (oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf65Entries0Part0.map (·.p) ++ (oddPrimeLeaf65Entries0Part1.map (·.p) ++ (oddPrimeLeaf65Entries1Part0.map (·.p) ++ (oddPrimeLeaf65Entries1Part1.map (·.p) ++ (oddPrimeLeaf65Entries2Part0.map (·.p) ++ (oddPrimeLeaf65Entries2Part1.map (·.p) ++ (oddPrimeLeaf65Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf65_ok : checkOddPrimeTree oddPrimeLeaf65 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf65Summary oddPrimeLeaf65Entries
    oddPrimeLeaf65_ne_nil oddPrimeLeaf65_summary oddPrimeLeaf65_all oddPrimeLeaf65_strict

def oddPrimeLeaf65PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk10Part1, PrimeTable.chunk10Part2, PrimeTable.chunk10Part3, PrimeTable.chunk10Part4]

lemma oddPrimeLeaf65_primes :
    (treeFlatten oddPrimeLeaf65).map (·.p) = oddPrimeLeaf65PrimeParts.flatten := by
  change oddPrimeLeaf65Entries.map (·.p) = oddPrimeLeaf65PrimeParts.flatten
  simp only [oddPrimeLeaf65Entries, oddPrimeLeaf65PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf65Entries0_map, oddPrimeLeaf65Entries1_map, oddPrimeLeaf65Entries2_map, oddPrimeLeaf65Entries3_map]

lemma oddPrimeNode60To65_ok : checkOddPrimeTree oddPrimeNode60To65 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode60To65Summary oddPrimeLeaf60 oddPrimeLeaf65
    (by decide) rfl oddPrimeLeaf60_ok oddPrimeLeaf65_ok

def oddPrimeNode60To65PrimeParts : List (List ℕ) :=
  oddPrimeLeaf60PrimeParts ++ oddPrimeLeaf65PrimeParts

lemma oddPrimeNode60To65_primes :
    (treeFlatten oddPrimeNode60To65).map (·.p) = oddPrimeNode60To65PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode60To65Summary oddPrimeLeaf60 oddPrimeLeaf65
    oddPrimeLeaf60PrimeParts oddPrimeLeaf65PrimeParts
    oddPrimeLeaf60_primes oddPrimeLeaf65_primes

private lemma oddPrimeLeaf70Entries0_map :
    oddPrimeLeaf70Entries0.map (·.p) = PrimeTable.chunk10Part5 := rfl

private lemma oddPrimeLeaf70Entries1_map :
    oddPrimeLeaf70Entries1.map (·.p) = PrimeTable.chunk11Part0 := rfl

private lemma oddPrimeLeaf70Entries2_map :
    oddPrimeLeaf70Entries2.map (·.p) = PrimeTable.chunk11Part1 := rfl

private lemma oddPrimeLeaf70Entries3_map :
    oddPrimeLeaf70Entries3.map (·.p) = PrimeTable.chunk11Part2 := rfl

private lemma oddPrimeLeaf70Entries4_map :
    oddPrimeLeaf70Entries4.map (·.p) = PrimeTable.chunk11Part3 := rfl

private def oddPrimeLeaf70Init : TreeSummary :=
  ⟨4937, 4937, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf70Acc1 : TreeSummary :=
  ⟨4937, 4937, 1, ⟨3737184779924950, 8128⟩, ⟨756974838956, 8128⟩, ⟨757128196906, 8128⟩, ⟨18443006888929626666, 8128⟩, ⟨18443006888929626667, 8128⟩⟩

private lemma oddPrimeLeaf70Entries0_fold :
    oddPrimeLeaf70Entries0.foldl addEntrySummary oddPrimeLeaf70Init = oddPrimeLeaf70Acc1 := rfl

private lemma oddPrimeLeaf70Entries0_all :
    oddPrimeLeaf70Entries0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf70Acc2 : TreeSummary :=
  ⟨4937, 4993, 9, ⟨33451366228253584, 8128⟩, ⟨6738816231120, 8128⟩, ⟨6740174064518, 8128⟩, ⟨1206735316917517528496045, 8112⟩, ⟨1206735316917517529084927, 8112⟩⟩

private lemma oddPrimeLeaf70Entries1Part0_fold :
    oddPrimeLeaf70Entries1Part0.foldl addEntrySummary oddPrimeLeaf70Acc1 = oddPrimeLeaf70Acc2 := rfl

private lemma oddPrimeLeaf70Entries1Part0_all :
    oddPrimeLeaf70Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf70Acc3 : TreeSummary :=
  ⟨4937, 5039, 16, ⟨59204863429622059, 8128⟩, ⟨11874175457228, 8128⟩, ⟨11876557514334, 8128⟩, ⟨1205051601567246064961275, 8112⟩, ⟨1205051601567246066006715, 8112⟩⟩

private lemma oddPrimeLeaf70Entries1Part1_fold :
    oddPrimeLeaf70Entries1Part1.foldl addEntrySummary oddPrimeLeaf70Acc2 = oddPrimeLeaf70Acc3 := rfl

private lemma oddPrimeLeaf70Entries1Part1_all :
    oddPrimeLeaf70Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf70Acc4 : TreeSummary :=
  ⟨4937, 5107, 24, ⟨88245245953379421, 8128⟩, ⟨17587849052415, 8128⟩, ⟨17591355507129, 8128⟩, ⟨1203155816273225950470140, 8112⟩, ⟨1203155816273225952035830, 8112⟩⟩

private lemma oddPrimeLeaf70Entries2Part0_fold :
    oddPrimeLeaf70Entries2Part0.foldl addEntrySummary oddPrimeLeaf70Acc3 = oddPrimeLeaf70Acc4 := rfl

private lemma oddPrimeLeaf70Entries2Part0_all :
    oddPrimeLeaf70Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf70Acc5 : TreeSummary :=
  ⟨4937, 5179, 31, ⟨113324586337348578, 8128⟩, ⟨22457965216358, 8128⟩, ⟨22462417594756, 8128⟩, ⟨1201521014038443034132124, 8112⟩, ⟨1201521014038443036151726, 8112⟩⟩

private lemma oddPrimeLeaf70Entries2Part1_fold :
    oddPrimeLeaf70Entries2Part1.foldl addEntrySummary oddPrimeLeaf70Acc4 = oddPrimeLeaf70Acc5 := rfl

private lemma oddPrimeLeaf70Entries2Part1_all :
    oddPrimeLeaf70Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf70Acc6 : TreeSummary :=
  ⟨4937, 5261, 39, ⟨141585129383167309, 8128⟩, ⟨27868943546593, 8128⟩, ⟨27874432168705, 8128⟩, ⟨1199681508589506497361319, 8112⟩, ⟨1199681508589506499898214, 8112⟩⟩

private lemma oddPrimeLeaf70Entries3Part0_fold :
    oddPrimeLeaf70Entries3Part0.foldl addEntrySummary oddPrimeLeaf70Acc5 = oddPrimeLeaf70Acc6 := rfl

private lemma oddPrimeLeaf70Entries3Part0_all :
    oddPrimeLeaf70Entries3Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf70Acc7 : TreeSummary :=
  ⟨4937, 5323, 46, ⟨165976612841641215, 8128⟩, ⟨32475549046956, 8128⟩, ⟨32481907851359, 8128⟩, ⟨1198096110404325916506738, 8112⟩, ⟨1198096110404325919495017, 8112⟩⟩

private lemma oddPrimeLeaf70Entries3Part1_fold :
    oddPrimeLeaf70Entries3Part1.foldl addEntrySummary oddPrimeLeaf70Acc6 = oddPrimeLeaf70Acc7 := rfl

private lemma oddPrimeLeaf70Entries3Part1_all :
    oddPrimeLeaf70Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf70Entries4_fold :
    oddPrimeLeaf70Entries4.foldl addEntrySummary oddPrimeLeaf70Acc7 = oddPrimeLeaf70Summary := rfl

private lemma oddPrimeLeaf70Entries4_all :
    oddPrimeLeaf70Entries4.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf70_summary : leafSummary oddPrimeLeaf70Entries = oddPrimeLeaf70Summary := by
  change oddPrimeLeaf70Entries.foldl addEntrySummary oddPrimeLeaf70Init = oddPrimeLeaf70Summary
  simp only [oddPrimeLeaf70Entries, oddPrimeLeaf70Entries1, oddPrimeLeaf70Entries2, oddPrimeLeaf70Entries3, List.foldl_append,
    oddPrimeLeaf70Entries0_fold, oddPrimeLeaf70Entries1Part0_fold, oddPrimeLeaf70Entries1Part1_fold,
    oddPrimeLeaf70Entries2Part0_fold, oddPrimeLeaf70Entries2Part1_fold, oddPrimeLeaf70Entries3Part0_fold,
    oddPrimeLeaf70Entries3Part1_fold, oddPrimeLeaf70Entries4_fold]

private lemma oddPrimeLeaf70_all : oddPrimeLeaf70Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf70Entries, oddPrimeLeaf70Entries1, oddPrimeLeaf70Entries2, oddPrimeLeaf70Entries3, List.all_append,
    oddPrimeLeaf70Entries0_all, oddPrimeLeaf70Entries1Part0_all, oddPrimeLeaf70Entries1Part1_all,
    oddPrimeLeaf70Entries2Part0_all, oddPrimeLeaf70Entries2Part1_all, oddPrimeLeaf70Entries3Part0_all,
    oddPrimeLeaf70Entries3Part1_all, oddPrimeLeaf70Entries4_all, Bool.and_self]

private lemma oddPrimeLeaf70_ne_nil : oddPrimeLeaf70Entries ≠ [] := by
  simp only [oddPrimeLeaf70Entries, oddPrimeLeaf70Entries1, oddPrimeLeaf70Entries2, oddPrimeLeaf70Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf70_strict :
    isStrictIncList (oddPrimeLeaf70Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf70Entries, oddPrimeLeaf70Entries1, oddPrimeLeaf70Entries2, oddPrimeLeaf70Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf70Entries0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf70Entries1Part0.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf70Entries1Part1.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf70Entries2Part0.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf70Entries2Part1.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf70Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf70Entries3Part1.map (·.p)) = true := by decide
  have hPart7 : isStrictIncList (oddPrimeLeaf70Entries4.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf70Entries0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf70Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf70Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf70Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf70Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf70Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent6 : ∀ leftValue ∈ oddPrimeLeaf70Entries3Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries4.map (·.p), leftValue < rightValue := by decide
  have hTailStrict7 : isStrictIncList (oddPrimeLeaf70Entries4.map (·.p)) = true := hPart7
  have hTailCross6 : ∀ leftValue ∈ oddPrimeLeaf70Entries3Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries4.map (·.p), leftValue < rightValue := hAdjacent6
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p))) = true := isStrictIncList_append_of_cross hPart6 hPart7 hAdjacent6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf70Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent5 hTailCross6 (by decide)
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p)))) = true := isStrictIncList_append_of_cross hPart5 hTailStrict6 hTailCross5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf70Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p))))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf70Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf70Entries2Part0.map (·.p) ++ (oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf70Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries2Part0.map (·.p) ++ (oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf70Entries1Part1.map (·.p) ++ (oddPrimeLeaf70Entries2Part0.map (·.p) ++ (oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf70Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries1Part1.map (·.p) ++ (oddPrimeLeaf70Entries2Part0.map (·.p) ++ (oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf70Entries1Part0.map (·.p) ++ (oddPrimeLeaf70Entries1Part1.map (·.p) ++ (oddPrimeLeaf70Entries2Part0.map (·.p) ++ (oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf70Entries0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf70Entries1Part0.map (·.p) ++ (oddPrimeLeaf70Entries1Part1.map (·.p) ++ (oddPrimeLeaf70Entries2Part0.map (·.p) ++ (oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p))))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf70Entries0.map (·.p) ++ (oddPrimeLeaf70Entries1Part0.map (·.p) ++ (oddPrimeLeaf70Entries1Part1.map (·.p) ++ (oddPrimeLeaf70Entries2Part0.map (·.p) ++ (oddPrimeLeaf70Entries2Part1.map (·.p) ++ (oddPrimeLeaf70Entries3Part0.map (·.p) ++ (oddPrimeLeaf70Entries3Part1.map (·.p) ++ (oddPrimeLeaf70Entries4.map (·.p))))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf70_ok : checkOddPrimeTree oddPrimeLeaf70 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf70Summary oddPrimeLeaf70Entries
    oddPrimeLeaf70_ne_nil oddPrimeLeaf70_summary oddPrimeLeaf70_all oddPrimeLeaf70_strict

def oddPrimeLeaf70PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk10Part5, PrimeTable.chunk11Part0, PrimeTable.chunk11Part1, PrimeTable.chunk11Part2, PrimeTable.chunk11Part3]

lemma oddPrimeLeaf70_primes :
    (treeFlatten oddPrimeLeaf70).map (·.p) = oddPrimeLeaf70PrimeParts.flatten := by
  change oddPrimeLeaf70Entries.map (·.p) = oddPrimeLeaf70PrimeParts.flatten
  simp only [oddPrimeLeaf70Entries, oddPrimeLeaf70PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf70Entries0_map, oddPrimeLeaf70Entries1_map, oddPrimeLeaf70Entries2_map, oddPrimeLeaf70Entries3_map, oddPrimeLeaf70Entries4_map]

private lemma oddPrimeLeaf75Entries0_map :
    oddPrimeLeaf75Entries0.map (·.p) = PrimeTable.chunk11Part4 := rfl

private lemma oddPrimeLeaf75Entries1_map :
    oddPrimeLeaf75Entries1.map (·.p) = PrimeTable.chunk12Part0 := rfl

private lemma oddPrimeLeaf75Entries2_map :
    oddPrimeLeaf75Entries2.map (·.p) = PrimeTable.chunk12Part1 := rfl

private lemma oddPrimeLeaf75Entries3_map :
    oddPrimeLeaf75Entries3.map (·.p) = PrimeTable.chunk12Part2 := rfl

private def oddPrimeLeaf75Init : TreeSummary :=
  ⟨5347, 5347, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf75Acc1 : TreeSummary :=
  ⟨5347, 5413, 8, ⟨27411488053091184, 8128⟩, ⟨5090760400258, 8128⟩, ⟨5091706030147, 8128⟩, ⟨1207130547790988187235229, 8112⟩, ⟨1207130547790988187758842, 8112⟩⟩

private lemma oddPrimeLeaf75Entries0Part0_fold :
    oddPrimeLeaf75Entries0Part0.foldl addEntrySummary oddPrimeLeaf75Init = oddPrimeLeaf75Acc1 := rfl

private lemma oddPrimeLeaf75Entries0Part0_all :
    oddPrimeLeaf75Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf75Acc2 : TreeSummary :=
  ⟨5347, 5443, 14, ⟨47793450876701381, 8128⟩, ⟨8843449539700, 8128⟩, ⟨8845086237406, 8128⟩, ⟨1205797392973600375804306, 8112⟩, ⟨1205797392973600376719617, 8112⟩⟩

private lemma oddPrimeLeaf75Entries0Part1_fold :
    oddPrimeLeaf75Entries0Part1.foldl addEntrySummary oddPrimeLeaf75Acc1 = oddPrimeLeaf75Acc2 := rfl

private lemma oddPrimeLeaf75Entries0Part1_all :
    oddPrimeLeaf75Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf75Acc3 : TreeSummary :=
  ⟨5347, 5507, 22, ⟨74709793856504700, 8128⟩, ⟨13751940387712, 8128⟩, ⟨13754472375810, 8128⟩, ⟨1204039091083367694554700, 8112⟩, ⟨1204039091083367695990947, 8112⟩⟩

private lemma oddPrimeLeaf75Entries1Part0_fold :
    oddPrimeLeaf75Entries1Part0.foldl addEntrySummary oddPrimeLeaf75Acc2 = oddPrimeLeaf75Acc3 := rfl

private lemma oddPrimeLeaf75Entries1Part0_all :
    oddPrimeLeaf75Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf75Acc4 : TreeSummary :=
  ⟨5347, 5569, 29, ⟨98018247320565870, 8128⟩, ⟨17958588862579, 8128⟩, ⟨17961880202121, 8128⟩, ⟨1202518546527925381346640, 8112⟩, ⟨1202518546527925383237483, 8112⟩⟩

private lemma oddPrimeLeaf75Entries1Part1_fold :
    oddPrimeLeaf75Entries1Part1.foldl addEntrySummary oddPrimeLeaf75Acc3 = oddPrimeLeaf75Acc4 := rfl

private lemma oddPrimeLeaf75Entries1Part1_all :
    oddPrimeLeaf75Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf75Acc5 : TreeSummary :=
  ⟨5347, 5651, 37, ⟨124290548123387409, 8128⟩, ⟨22635093501844, 8128⟩, ⟨22639217437051, 8128⟩, ⟨1200806957185068504332240, 8112⟩, ⟨1200806957185068506741257, 8112⟩⟩

private lemma oddPrimeLeaf75Entries2Part0_fold :
    oddPrimeLeaf75Entries2Part0.foldl addEntrySummary oddPrimeLeaf75Acc4 = oddPrimeLeaf75Acc5 := rfl

private lemma oddPrimeLeaf75Entries2Part0_all :
    oddPrimeLeaf75Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf75Acc6 : TreeSummary :=
  ⟨5347, 5693, 44, ⟨147061027295044960, 8128⟩, ⟨26649793627303, 8128⟩, ⟨26654625530697, 8128⟩, ⟨1199325476828417860429661, 8112⟩, ⟨1199325476828417863290902, 8112⟩⟩

private lemma oddPrimeLeaf75Entries2Part1_fold :
    oddPrimeLeaf75Entries2Part1.foldl addEntrySummary oddPrimeLeaf75Acc5 = oddPrimeLeaf75Acc6 := rfl

private lemma oddPrimeLeaf75Entries2Part1_all :
    oddPrimeLeaf75Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf75Entries3_fold :
    oddPrimeLeaf75Entries3.foldl addEntrySummary oddPrimeLeaf75Acc6 = oddPrimeLeaf75Summary := rfl

private lemma oddPrimeLeaf75Entries3_all :
    oddPrimeLeaf75Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf75_summary : leafSummary oddPrimeLeaf75Entries = oddPrimeLeaf75Summary := by
  change oddPrimeLeaf75Entries.foldl addEntrySummary oddPrimeLeaf75Init = oddPrimeLeaf75Summary
  simp only [oddPrimeLeaf75Entries, oddPrimeLeaf75Entries0, oddPrimeLeaf75Entries1, oddPrimeLeaf75Entries2, List.foldl_append,
    oddPrimeLeaf75Entries0Part0_fold, oddPrimeLeaf75Entries0Part1_fold, oddPrimeLeaf75Entries1Part0_fold,
    oddPrimeLeaf75Entries1Part1_fold, oddPrimeLeaf75Entries2Part0_fold, oddPrimeLeaf75Entries2Part1_fold,
    oddPrimeLeaf75Entries3_fold]

private lemma oddPrimeLeaf75_all : oddPrimeLeaf75Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf75Entries, oddPrimeLeaf75Entries0, oddPrimeLeaf75Entries1, oddPrimeLeaf75Entries2, List.all_append,
    oddPrimeLeaf75Entries0Part0_all, oddPrimeLeaf75Entries0Part1_all, oddPrimeLeaf75Entries1Part0_all,
    oddPrimeLeaf75Entries1Part1_all, oddPrimeLeaf75Entries2Part0_all, oddPrimeLeaf75Entries2Part1_all,
    oddPrimeLeaf75Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf75_ne_nil : oddPrimeLeaf75Entries ≠ [] := by
  simp only [oddPrimeLeaf75Entries, oddPrimeLeaf75Entries0, oddPrimeLeaf75Entries1, oddPrimeLeaf75Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf75_strict :
    isStrictIncList (oddPrimeLeaf75Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf75Entries, oddPrimeLeaf75Entries0, oddPrimeLeaf75Entries1, oddPrimeLeaf75Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf75Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf75Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf75Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf75Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf75Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf75Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf75Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf75Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf75Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf75Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf75Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf75Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf75Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf75Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf75Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf75Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf75Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf75Entries1Part1.map (·.p) ++ (oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf75Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries1Part1.map (·.p) ++ (oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf75Entries1Part0.map (·.p) ++ (oddPrimeLeaf75Entries1Part1.map (·.p) ++ (oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf75Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries1Part0.map (·.p) ++ (oddPrimeLeaf75Entries1Part1.map (·.p) ++ (oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf75Entries0Part1.map (·.p) ++ (oddPrimeLeaf75Entries1Part0.map (·.p) ++ (oddPrimeLeaf75Entries1Part1.map (·.p) ++ (oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf75Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf75Entries0Part1.map (·.p) ++ (oddPrimeLeaf75Entries1Part0.map (·.p) ++ (oddPrimeLeaf75Entries1Part1.map (·.p) ++ (oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf75Entries0Part0.map (·.p) ++ (oddPrimeLeaf75Entries0Part1.map (·.p) ++ (oddPrimeLeaf75Entries1Part0.map (·.p) ++ (oddPrimeLeaf75Entries1Part1.map (·.p) ++ (oddPrimeLeaf75Entries2Part0.map (·.p) ++ (oddPrimeLeaf75Entries2Part1.map (·.p) ++ (oddPrimeLeaf75Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf75_ok : checkOddPrimeTree oddPrimeLeaf75 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf75Summary oddPrimeLeaf75Entries
    oddPrimeLeaf75_ne_nil oddPrimeLeaf75_summary oddPrimeLeaf75_all oddPrimeLeaf75_strict

def oddPrimeLeaf75PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk11Part4, PrimeTable.chunk12Part0, PrimeTable.chunk12Part1, PrimeTable.chunk12Part2]

lemma oddPrimeLeaf75_primes :
    (treeFlatten oddPrimeLeaf75).map (·.p) = oddPrimeLeaf75PrimeParts.flatten := by
  change oddPrimeLeaf75Entries.map (·.p) = oddPrimeLeaf75PrimeParts.flatten
  simp only [oddPrimeLeaf75Entries, oddPrimeLeaf75PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf75Entries0_map, oddPrimeLeaf75Entries1_map, oddPrimeLeaf75Entries2_map, oddPrimeLeaf75Entries3_map]

lemma oddPrimeNode70To75_ok : checkOddPrimeTree oddPrimeNode70To75 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode70To75Summary oddPrimeLeaf70 oddPrimeLeaf75
    (by decide) rfl oddPrimeLeaf70_ok oddPrimeLeaf75_ok

def oddPrimeNode70To75PrimeParts : List (List ℕ) :=
  oddPrimeLeaf70PrimeParts ++ oddPrimeLeaf75PrimeParts

lemma oddPrimeNode70To75_primes :
    (treeFlatten oddPrimeNode70To75).map (·.p) = oddPrimeNode70To75PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode70To75Summary oddPrimeLeaf70 oddPrimeLeaf75
    oddPrimeLeaf70PrimeParts oddPrimeLeaf75PrimeParts
    oddPrimeLeaf70_primes oddPrimeLeaf75_primes

lemma oddPrimeNode60To75_ok : checkOddPrimeTree oddPrimeNode60To75 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode60To75Summary oddPrimeNode60To65 oddPrimeNode70To75
    (by decide) rfl oddPrimeNode60To65_ok oddPrimeNode70To75_ok

def oddPrimeNode60To75PrimeParts : List (List ℕ) :=
  oddPrimeNode60To65PrimeParts ++ oddPrimeNode70To75PrimeParts

lemma oddPrimeNode60To75_primes :
    (treeFlatten oddPrimeNode60To75).map (·.p) = oddPrimeNode60To75PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode60To75Summary oddPrimeNode60To65 oddPrimeNode70To75
    oddPrimeNode60To65PrimeParts oddPrimeNode70To75PrimeParts
    oddPrimeNode60To65_primes oddPrimeNode70To75_primes

lemma oddPrimeNode40To75_ok : checkOddPrimeTree oddPrimeNode40To75 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode40To75Summary oddPrimeNode40To55 oddPrimeNode60To75
    (by decide) rfl oddPrimeNode40To55_ok oddPrimeNode60To75_ok

def oddPrimeNode40To75PrimeParts : List (List ℕ) :=
  oddPrimeNode40To55PrimeParts ++ oddPrimeNode60To75PrimeParts

lemma oddPrimeNode40To75_primes :
    (treeFlatten oddPrimeNode40To75).map (·.p) = oddPrimeNode40To75PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode40To75Summary oddPrimeNode40To55 oddPrimeNode60To75
    oddPrimeNode40To55PrimeParts oddPrimeNode60To75PrimeParts
    oddPrimeNode40To55_primes oddPrimeNode60To75_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
