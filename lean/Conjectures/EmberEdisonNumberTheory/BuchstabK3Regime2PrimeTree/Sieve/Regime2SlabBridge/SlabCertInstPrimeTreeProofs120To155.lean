import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData120To155

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf120Entries0_map :
    oddPrimeLeaf120Entries0.map (·.p) = PrimeTable.chunk18Part3 := rfl

private lemma oddPrimeLeaf120Entries1_map :
    oddPrimeLeaf120Entries1.map (·.p) = PrimeTable.chunk18Part4 := rfl

private lemma oddPrimeLeaf120Entries2_map :
    oddPrimeLeaf120Entries2.map (·.p) = PrimeTable.chunk19Part0 := rfl

private lemma oddPrimeLeaf120Entries3_map :
    oddPrimeLeaf120Entries3.map (·.p) = PrimeTable.chunk19Part1 := rfl

private def oddPrimeLeaf120Init : TreeSummary :=
  ⟨9029, 9029, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf120Acc1 : TreeSummary :=
  ⟨9029, 9103, 8, ⟨16289977984709882, 8128⟩, ⟨1797986288714, 8128⟩, ⟨1798184762528, 8128⟩, ⟨1207858651983519219518262, 8112⟩, ⟨1207858651983519220042154, 8112⟩⟩

private lemma oddPrimeLeaf120Entries0Part0_fold :
    oddPrimeLeaf120Entries0Part0.foldl addEntrySummary oddPrimeLeaf120Init = oddPrimeLeaf120Acc1 := rfl

private lemma oddPrimeLeaf120Entries0Part0_all :
    oddPrimeLeaf120Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf120Acc2 : TreeSummary :=
  ⟨9029, 9161, 15, ⟨30420380828178321, 8128⟩, ⟨3344113827919, 8128⟩, ⟨3344481495798, 8128⟩, ⟨1206933723053879987885373, 8112⟩, ⟨1206933723053879988866918, 8112⟩⟩

private lemma oddPrimeLeaf120Entries0Part1_fold :
    oddPrimeLeaf120Entries0Part1.foldl addEntrySummary oddPrimeLeaf120Acc1 = oddPrimeLeaf120Acc2 := rfl

private lemma oddPrimeLeaf120Entries0Part1_all :
    oddPrimeLeaf120Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf120Acc3 : TreeSummary :=
  ⟨9029, 9199, 19, ⟨38454685597933827, 8128⟩, ⟨4218835864428, 8128⟩, ⟨4219298776735, 8128⟩, ⟨1206408140345263885092067, 8112⟩, ⟨1206408140345263886334814, 8112⟩⟩

private lemma oddPrimeLeaf120Entries1_fold :
    oddPrimeLeaf120Entries1.foldl addEntrySummary oddPrimeLeaf120Acc2 = oddPrimeLeaf120Acc3 := rfl

private lemma oddPrimeLeaf120Entries1_all :
    oddPrimeLeaf120Entries1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf120Acc4 : TreeSummary :=
  ⟨9029, 9277, 27, ⟨54437668018294950, 8128⟩, ⟨5949694519172, 8128⟩, ⟨5950344894288, 8128⟩, ⟨1205363257170298809763053, 8112⟩, ⟨1205363257170298811527533, 8112⟩⟩

private lemma oddPrimeLeaf120Entries2Part0_fold :
    oddPrimeLeaf120Entries2Part0.foldl addEntrySummary oddPrimeLeaf120Acc3 = oddPrimeLeaf120Acc4 := rfl

private lemma oddPrimeLeaf120Entries2Part0_all :
    oddPrimeLeaf120Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf120Acc5 : TreeSummary :=
  ⟨9029, 9337, 34, ⟨68313851317668279, 8128⟩, ⟨7440694389116, 8128⟩, ⟨7441504990541, 8128⟩, ⟨1204456839741967993017494, 8112⟩, ⟨1204456839741967995237759, 8112⟩⟩

private lemma oddPrimeLeaf120Entries2Part1_fold :
    oddPrimeLeaf120Entries2Part1.foldl addEntrySummary oddPrimeLeaf120Acc4 = oddPrimeLeaf120Acc5 := rfl

private lemma oddPrimeLeaf120Entries2Part1_all :
    oddPrimeLeaf120Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf120Acc6 : TreeSummary :=
  ⟨9029, 9403, 42, ⟨84062728810818639, 8128⟩, ⟨9121222631054, 8128⟩, ⟨9122212578205, 8128⟩, ⟨1203428920695027862037670, 8112⟩, ⟨1203428920695027864778008, 8112⟩⟩

private lemma oddPrimeLeaf120Entries3Part0_fold :
    oddPrimeLeaf120Entries3Part0.foldl addEntrySummary oddPrimeLeaf120Acc5 = oddPrimeLeaf120Acc6 := rfl

private lemma oddPrimeLeaf120Entries3Part0_all :
    oddPrimeLeaf120Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf120Entries3Part1_fold :
    oddPrimeLeaf120Entries3Part1.foldl addEntrySummary oddPrimeLeaf120Acc6 = oddPrimeLeaf120Summary := rfl

private lemma oddPrimeLeaf120Entries3Part1_all :
    oddPrimeLeaf120Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf120_summary : leafSummary oddPrimeLeaf120Entries = oddPrimeLeaf120Summary := by
  change oddPrimeLeaf120Entries.foldl addEntrySummary oddPrimeLeaf120Init = oddPrimeLeaf120Summary
  simp only [oddPrimeLeaf120Entries, oddPrimeLeaf120Entries0, oddPrimeLeaf120Entries2, oddPrimeLeaf120Entries3, List.foldl_append,
    oddPrimeLeaf120Entries0Part0_fold, oddPrimeLeaf120Entries0Part1_fold, oddPrimeLeaf120Entries1_fold,
    oddPrimeLeaf120Entries2Part0_fold, oddPrimeLeaf120Entries2Part1_fold, oddPrimeLeaf120Entries3Part0_fold,
    oddPrimeLeaf120Entries3Part1_fold]

private lemma oddPrimeLeaf120_all : oddPrimeLeaf120Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf120Entries, oddPrimeLeaf120Entries0, oddPrimeLeaf120Entries2, oddPrimeLeaf120Entries3, List.all_append,
    oddPrimeLeaf120Entries0Part0_all, oddPrimeLeaf120Entries0Part1_all, oddPrimeLeaf120Entries1_all,
    oddPrimeLeaf120Entries2Part0_all, oddPrimeLeaf120Entries2Part1_all, oddPrimeLeaf120Entries3Part0_all,
    oddPrimeLeaf120Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf120_ne_nil : oddPrimeLeaf120Entries ≠ [] := by
  simp only [oddPrimeLeaf120Entries, oddPrimeLeaf120Entries0, oddPrimeLeaf120Entries2, oddPrimeLeaf120Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf120_strict :
    isStrictIncList (oddPrimeLeaf120Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf120Entries, oddPrimeLeaf120Entries0, oddPrimeLeaf120Entries2, oddPrimeLeaf120Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf120Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf120Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf120Entries1.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf120Entries2Part0.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf120Entries2Part1.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf120Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf120Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf120Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf120Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf120Entries1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf120Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf120Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf120Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf120Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf120Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf120Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf120Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf120Entries2Part0.map (·.p) ++ (oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf120Entries1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries2Part0.map (·.p) ++ (oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf120Entries1.map (·.p) ++ (oddPrimeLeaf120Entries2Part0.map (·.p) ++ (oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf120Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries1.map (·.p) ++ (oddPrimeLeaf120Entries2Part0.map (·.p) ++ (oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf120Entries0Part1.map (·.p) ++ (oddPrimeLeaf120Entries1.map (·.p) ++ (oddPrimeLeaf120Entries2Part0.map (·.p) ++ (oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf120Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf120Entries0Part1.map (·.p) ++ (oddPrimeLeaf120Entries1.map (·.p) ++ (oddPrimeLeaf120Entries2Part0.map (·.p) ++ (oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf120Entries0Part0.map (·.p) ++ (oddPrimeLeaf120Entries0Part1.map (·.p) ++ (oddPrimeLeaf120Entries1.map (·.p) ++ (oddPrimeLeaf120Entries2Part0.map (·.p) ++ (oddPrimeLeaf120Entries2Part1.map (·.p) ++ (oddPrimeLeaf120Entries3Part0.map (·.p) ++ (oddPrimeLeaf120Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf120_ok : checkOddPrimeTree oddPrimeLeaf120 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf120Summary oddPrimeLeaf120Entries
    oddPrimeLeaf120_ne_nil oddPrimeLeaf120_summary oddPrimeLeaf120_all oddPrimeLeaf120_strict

def oddPrimeLeaf120PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk18Part3, PrimeTable.chunk18Part4, PrimeTable.chunk19Part0, PrimeTable.chunk19Part1]

lemma oddPrimeLeaf120_primes :
    (treeFlatten oddPrimeLeaf120).map (·.p) = oddPrimeLeaf120PrimeParts.flatten := by
  change oddPrimeLeaf120Entries.map (·.p) = oddPrimeLeaf120PrimeParts.flatten
  simp only [oddPrimeLeaf120Entries, oddPrimeLeaf120PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf120Entries0_map, oddPrimeLeaf120Entries1_map, oddPrimeLeaf120Entries2_map, oddPrimeLeaf120Entries3_map]

private lemma oddPrimeLeaf125Entries0_map :
    oddPrimeLeaf125Entries0.map (·.p) = PrimeTable.chunk19Part2 := rfl

private lemma oddPrimeLeaf125Entries1_map :
    oddPrimeLeaf125Entries1.map (·.p) = PrimeTable.chunk19Part3 := rfl

private lemma oddPrimeLeaf125Entries2_map :
    oddPrimeLeaf125Entries2.map (·.p) = PrimeTable.chunk19Part4 := rfl

private lemma oddPrimeLeaf125Entries3_map :
    oddPrimeLeaf125Entries3.map (·.p) = PrimeTable.chunk20Part0 := rfl

private def oddPrimeLeaf125Init : TreeSummary :=
  ⟨9433, 9433, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf125Acc1 : TreeSummary :=
  ⟨9433, 9479, 8, ⟨15607255525822722, 8128⟩, ⟨1650436328818, 8128⟩, ⟨1650610878180, 8128⟩, ⟨1207903361045611809680864, 8112⟩, ⟨1207903361045611810204772, 8112⟩⟩

private lemma oddPrimeLeaf125Entries0Part0_fold :
    oddPrimeLeaf125Entries0Part0.foldl addEntrySummary oddPrimeLeaf125Init = oddPrimeLeaf125Acc1 := rfl

private lemma oddPrimeLeaf125Entries0Part0_all :
    oddPrimeLeaf125Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf125Acc2 : TreeSummary :=
  ⟨9433, 9547, 15, ⟨29172724429818184, 8128⟩, ⟨3075414108618, 8128⟩, ⟨3075738360410, 8128⟩, ⟨1207015366280850200515866, 8112⟩, ⟨1207015366280850201497472, 8112⟩⟩

private lemma oddPrimeLeaf125Entries0Part1_fold :
    oddPrimeLeaf125Entries0Part1.foldl addEntrySummary oddPrimeLeaf125Acc1 = oddPrimeLeaf125Acc2 := rfl

private lemma oddPrimeLeaf125Entries0Part1_all :
    oddPrimeLeaf125Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf125Acc3 : TreeSummary :=
  ⟨9433, 9631, 23, ⟨44535915104275656, 8128⟩, ⟨4674644083194, 8128⟩, ⟨4675134825171, 8128⟩, ⟨1206010481523481529925108, 8112⟩, ⟨1206010481523481531428982, 8112⟩⟩

private lemma oddPrimeLeaf125Entries1Part0_fold :
    oddPrimeLeaf125Entries1Part0.foldl addEntrySummary oddPrimeLeaf125Acc2 = oddPrimeLeaf125Acc3 := rfl

private lemma oddPrimeLeaf125Entries1Part0_all :
    oddPrimeLeaf125Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf125Acc4 : TreeSummary :=
  ⟨9433, 9697, 30, ⟨57889742491345602, 8128⟩, ⟨6055506727570, 8128⟩, ⟨6056140274002, 8128⟩, ⟨1205137706355414652650262, 8112⟩, ⟨1205137706355414654610418, 8112⟩⟩

private lemma oddPrimeLeaf125Entries1Part1_fold :
    oddPrimeLeaf125Entries1Part1.foldl addEntrySummary oddPrimeLeaf125Acc3 = oddPrimeLeaf125Acc4 := rfl

private lemma oddPrimeLeaf125Entries1Part1_all :
    oddPrimeLeaf125Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf125Acc5 : TreeSummary :=
  ⟨9433, 9733, 33, ⟨63581232506942533, 8128⟩, ⟨6640790511959, 8128⟩, ⟨6641484252202, 8128⟩, ⟨1204765915875737161230583, 8112⟩, ⟨1204765915875737163386089, 8112⟩⟩

private lemma oddPrimeLeaf125Entries2_fold :
    oddPrimeLeaf125Entries2.foldl addEntrySummary oddPrimeLeaf125Acc4 = oddPrimeLeaf125Acc5 := rfl

private lemma oddPrimeLeaf125Entries2_all :
    oddPrimeLeaf125Entries2.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf125Acc6 : TreeSummary :=
  ⟨9433, 9791, 41, ⟨78694215799260470, 8128⟩, ⟨8188351748555, 8128⟩, ⟨8189203975043, 8128⟩, ⟨1203779233228136106315448, 8112⟩, ⟨1203779233228136108991306, 8112⟩⟩

private lemma oddPrimeLeaf125Entries3Part0_fold :
    oddPrimeLeaf125Entries3Part0.foldl addEntrySummary oddPrimeLeaf125Acc5 = oddPrimeLeaf125Acc6 := rfl

private lemma oddPrimeLeaf125Entries3Part0_all :
    oddPrimeLeaf125Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf125Entries3Part1_fold :
    oddPrimeLeaf125Entries3Part1.foldl addEntrySummary oddPrimeLeaf125Acc6 = oddPrimeLeaf125Summary := rfl

private lemma oddPrimeLeaf125Entries3Part1_all :
    oddPrimeLeaf125Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf125_summary : leafSummary oddPrimeLeaf125Entries = oddPrimeLeaf125Summary := by
  change oddPrimeLeaf125Entries.foldl addEntrySummary oddPrimeLeaf125Init = oddPrimeLeaf125Summary
  simp only [oddPrimeLeaf125Entries, oddPrimeLeaf125Entries0, oddPrimeLeaf125Entries1, oddPrimeLeaf125Entries3, List.foldl_append,
    oddPrimeLeaf125Entries0Part0_fold, oddPrimeLeaf125Entries0Part1_fold, oddPrimeLeaf125Entries1Part0_fold,
    oddPrimeLeaf125Entries1Part1_fold, oddPrimeLeaf125Entries2_fold, oddPrimeLeaf125Entries3Part0_fold,
    oddPrimeLeaf125Entries3Part1_fold]

private lemma oddPrimeLeaf125_all : oddPrimeLeaf125Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf125Entries, oddPrimeLeaf125Entries0, oddPrimeLeaf125Entries1, oddPrimeLeaf125Entries3, List.all_append,
    oddPrimeLeaf125Entries0Part0_all, oddPrimeLeaf125Entries0Part1_all, oddPrimeLeaf125Entries1Part0_all,
    oddPrimeLeaf125Entries1Part1_all, oddPrimeLeaf125Entries2_all, oddPrimeLeaf125Entries3Part0_all,
    oddPrimeLeaf125Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf125_ne_nil : oddPrimeLeaf125Entries ≠ [] := by
  simp only [oddPrimeLeaf125Entries, oddPrimeLeaf125Entries0, oddPrimeLeaf125Entries1, oddPrimeLeaf125Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf125_strict :
    isStrictIncList (oddPrimeLeaf125Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf125Entries, oddPrimeLeaf125Entries0, oddPrimeLeaf125Entries1, oddPrimeLeaf125Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf125Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf125Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf125Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf125Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf125Entries2.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf125Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf125Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf125Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf125Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf125Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf125Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries2.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf125Entries2.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf125Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf125Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf125Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf125Entries2.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf125Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf125Entries1Part1.map (·.p) ++ (oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf125Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries1Part1.map (·.p) ++ (oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf125Entries1Part0.map (·.p) ++ (oddPrimeLeaf125Entries1Part1.map (·.p) ++ (oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf125Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries1Part0.map (·.p) ++ (oddPrimeLeaf125Entries1Part1.map (·.p) ++ (oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf125Entries0Part1.map (·.p) ++ (oddPrimeLeaf125Entries1Part0.map (·.p) ++ (oddPrimeLeaf125Entries1Part1.map (·.p) ++ (oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf125Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf125Entries0Part1.map (·.p) ++ (oddPrimeLeaf125Entries1Part0.map (·.p) ++ (oddPrimeLeaf125Entries1Part1.map (·.p) ++ (oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf125Entries0Part0.map (·.p) ++ (oddPrimeLeaf125Entries0Part1.map (·.p) ++ (oddPrimeLeaf125Entries1Part0.map (·.p) ++ (oddPrimeLeaf125Entries1Part1.map (·.p) ++ (oddPrimeLeaf125Entries2.map (·.p) ++ (oddPrimeLeaf125Entries3Part0.map (·.p) ++ (oddPrimeLeaf125Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf125_ok : checkOddPrimeTree oddPrimeLeaf125 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf125Summary oddPrimeLeaf125Entries
    oddPrimeLeaf125_ne_nil oddPrimeLeaf125_summary oddPrimeLeaf125_all oddPrimeLeaf125_strict

def oddPrimeLeaf125PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk19Part2, PrimeTable.chunk19Part3, PrimeTable.chunk19Part4, PrimeTable.chunk20Part0]

lemma oddPrimeLeaf125_primes :
    (treeFlatten oddPrimeLeaf125).map (·.p) = oddPrimeLeaf125PrimeParts.flatten := by
  change oddPrimeLeaf125Entries.map (·.p) = oddPrimeLeaf125PrimeParts.flatten
  simp only [oddPrimeLeaf125Entries, oddPrimeLeaf125PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf125Entries0_map, oddPrimeLeaf125Entries1_map, oddPrimeLeaf125Entries2_map, oddPrimeLeaf125Entries3_map]

lemma oddPrimeNode120To125_ok : checkOddPrimeTree oddPrimeNode120To125 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode120To125Summary oddPrimeLeaf120 oddPrimeLeaf125
    (by decide) rfl oddPrimeLeaf120_ok oddPrimeLeaf125_ok

def oddPrimeNode120To125PrimeParts : List (List ℕ) :=
  oddPrimeLeaf120PrimeParts ++ oddPrimeLeaf125PrimeParts

lemma oddPrimeNode120To125_primes :
    (treeFlatten oddPrimeNode120To125).map (·.p) = oddPrimeNode120To125PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode120To125Summary oddPrimeLeaf120 oddPrimeLeaf125
    oddPrimeLeaf120PrimeParts oddPrimeLeaf125PrimeParts
    oddPrimeLeaf120_primes oddPrimeLeaf125_primes

private lemma oddPrimeLeaf130Entries0_map :
    oddPrimeLeaf130Entries0.map (·.p) = PrimeTable.chunk20Part1 := rfl

private lemma oddPrimeLeaf130Entries1_map :
    oddPrimeLeaf130Entries1.map (·.p) = PrimeTable.chunk20Part2 := rfl

private lemma oddPrimeLeaf130Entries2_map :
    oddPrimeLeaf130Entries2.map (·.p) = PrimeTable.chunk20Part3 := rfl

private lemma oddPrimeLeaf130Entries3_map :
    oddPrimeLeaf130Entries3.map (·.p) = PrimeTable.chunk20Part4 := rfl

private def oddPrimeLeaf130Init : TreeSummary :=
  ⟨9839, 9839, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf130Acc1 : TreeSummary :=
  ⟨9839, 9901, 8, ⟨14955614229783928, 8128⟩, ⟨1515501838228, 8128⟩, ⟨1515655425197, 8128⟩, ⟨1207946036063452937125354, 8112⟩, ⟨1207946036063452937649278, 8112⟩⟩

private lemma oddPrimeLeaf130Entries0Part0_fold :
    oddPrimeLeaf130Entries0Part0.foldl addEntrySummary oddPrimeLeaf130Init = oddPrimeLeaf130Acc1 := rfl

private lemma oddPrimeLeaf130Entries0Part0_all :
    oddPrimeLeaf130Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf130Acc2 : TreeSummary :=
  ⟨9839, 9967, 15, ⟨27953793453225924, 8128⟩, ⟨2823794689603, 8128⟩, ⟨2824079972556, 8128⟩, ⟨1207095134771559545033352, 8112⟩, ⟨1207095134771559546015017, 8112⟩⟩

private lemma oddPrimeLeaf130Entries0Part1_fold :
    oddPrimeLeaf130Entries0Part1.foldl addEntrySummary oddPrimeLeaf130Acc1 = oddPrimeLeaf130Acc2 := rfl

private lemma oddPrimeLeaf130Entries0Part1_all :
    oddPrimeLeaf130Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf130Acc3 : TreeSummary :=
  ⟨9839, 10069, 23, ⟨42664631246919577, 8128⟩, ⟨4290106113820, 8128⟩, ⟨4290537568284, 8128⟩, ⟨1206132841023313449197423, 8112⟩, ⟨1206132841023313450701445, 8112⟩⟩

private lemma oddPrimeLeaf130Entries1Part0_fold :
    oddPrimeLeaf130Entries1Part0.foldl addEntrySummary oddPrimeLeaf130Acc2 = oddPrimeLeaf130Acc3 := rfl

private lemma oddPrimeLeaf130Entries1Part0_all :
    oddPrimeLeaf130Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf130Acc4 : TreeSummary :=
  ⟨9839, 10133, 30, ⟨55449173543256965, 8128⟩, ⟨5555747563418, 8128⟩, ⟨5556304326306, 8128⟩, ⟨1205297177180422176538474, 8112⟩, ⟨1205297177180422178498882, 8112⟩⟩

private lemma oddPrimeLeaf130Entries1Part1_fold :
    oddPrimeLeaf130Entries1Part1.foldl addEntrySummary oddPrimeLeaf130Acc3 = oddPrimeLeaf130Acc4 := rfl

private lemma oddPrimeLeaf130Entries1Part1_all :
    oddPrimeLeaf130Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf130Acc5 : TreeSummary :=
  ⟨9839, 10181, 38, ⟨69975628626898346, 8128⟩, ⟨6985522666360, 8128⟩, ⟨6986220169867, 8128⟩, ⟨1204348355844738605064145, 8112⟩, ⟨1204348355844738607545372, 8112⟩⟩

private lemma oddPrimeLeaf130Entries2Part0_fold :
    oddPrimeLeaf130Entries2Part0.foldl addEntrySummary oddPrimeLeaf130Acc4 = oddPrimeLeaf130Acc5 := rfl

private lemma oddPrimeLeaf130Entries2Part0_all :
    oddPrimeLeaf130Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf130Acc6 : TreeSummary :=
  ⟨9839, 10259, 45, ⟨82595980618004618, 8128⟩, ⟨8218868414339, 8128⟩, ⟨8219686461062, 8128⟩, ⟨1203524641681859263509427, 8112⟩, ⟨1203524641681859266445711, 8112⟩⟩

private lemma oddPrimeLeaf130Entries2Part1_fold :
    oddPrimeLeaf130Entries2Part1.foldl addEntrySummary oddPrimeLeaf130Acc5 = oddPrimeLeaf130Acc6 := rfl

private lemma oddPrimeLeaf130Entries2Part1_all :
    oddPrimeLeaf130Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf130Entries3_fold :
    oddPrimeLeaf130Entries3.foldl addEntrySummary oddPrimeLeaf130Acc6 = oddPrimeLeaf130Summary := rfl

private lemma oddPrimeLeaf130Entries3_all :
    oddPrimeLeaf130Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf130_summary : leafSummary oddPrimeLeaf130Entries = oddPrimeLeaf130Summary := by
  change oddPrimeLeaf130Entries.foldl addEntrySummary oddPrimeLeaf130Init = oddPrimeLeaf130Summary
  simp only [oddPrimeLeaf130Entries, oddPrimeLeaf130Entries0, oddPrimeLeaf130Entries1, oddPrimeLeaf130Entries2, List.foldl_append,
    oddPrimeLeaf130Entries0Part0_fold, oddPrimeLeaf130Entries0Part1_fold, oddPrimeLeaf130Entries1Part0_fold,
    oddPrimeLeaf130Entries1Part1_fold, oddPrimeLeaf130Entries2Part0_fold, oddPrimeLeaf130Entries2Part1_fold,
    oddPrimeLeaf130Entries3_fold]

private lemma oddPrimeLeaf130_all : oddPrimeLeaf130Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf130Entries, oddPrimeLeaf130Entries0, oddPrimeLeaf130Entries1, oddPrimeLeaf130Entries2, List.all_append,
    oddPrimeLeaf130Entries0Part0_all, oddPrimeLeaf130Entries0Part1_all, oddPrimeLeaf130Entries1Part0_all,
    oddPrimeLeaf130Entries1Part1_all, oddPrimeLeaf130Entries2Part0_all, oddPrimeLeaf130Entries2Part1_all,
    oddPrimeLeaf130Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf130_ne_nil : oddPrimeLeaf130Entries ≠ [] := by
  simp only [oddPrimeLeaf130Entries, oddPrimeLeaf130Entries0, oddPrimeLeaf130Entries1, oddPrimeLeaf130Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf130_strict :
    isStrictIncList (oddPrimeLeaf130Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf130Entries, oddPrimeLeaf130Entries0, oddPrimeLeaf130Entries1, oddPrimeLeaf130Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf130Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf130Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf130Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf130Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf130Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf130Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf130Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf130Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf130Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf130Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf130Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf130Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf130Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf130Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf130Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf130Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf130Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf130Entries1Part1.map (·.p) ++ (oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf130Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries1Part1.map (·.p) ++ (oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf130Entries1Part0.map (·.p) ++ (oddPrimeLeaf130Entries1Part1.map (·.p) ++ (oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf130Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries1Part0.map (·.p) ++ (oddPrimeLeaf130Entries1Part1.map (·.p) ++ (oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf130Entries0Part1.map (·.p) ++ (oddPrimeLeaf130Entries1Part0.map (·.p) ++ (oddPrimeLeaf130Entries1Part1.map (·.p) ++ (oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf130Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf130Entries0Part1.map (·.p) ++ (oddPrimeLeaf130Entries1Part0.map (·.p) ++ (oddPrimeLeaf130Entries1Part1.map (·.p) ++ (oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf130Entries0Part0.map (·.p) ++ (oddPrimeLeaf130Entries0Part1.map (·.p) ++ (oddPrimeLeaf130Entries1Part0.map (·.p) ++ (oddPrimeLeaf130Entries1Part1.map (·.p) ++ (oddPrimeLeaf130Entries2Part0.map (·.p) ++ (oddPrimeLeaf130Entries2Part1.map (·.p) ++ (oddPrimeLeaf130Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf130_ok : checkOddPrimeTree oddPrimeLeaf130 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf130Summary oddPrimeLeaf130Entries
    oddPrimeLeaf130_ne_nil oddPrimeLeaf130_summary oddPrimeLeaf130_all oddPrimeLeaf130_strict

def oddPrimeLeaf130PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk20Part1, PrimeTable.chunk20Part2, PrimeTable.chunk20Part3, PrimeTable.chunk20Part4]

lemma oddPrimeLeaf130_primes :
    (treeFlatten oddPrimeLeaf130).map (·.p) = oddPrimeLeaf130PrimeParts.flatten := by
  change oddPrimeLeaf130Entries.map (·.p) = oddPrimeLeaf130PrimeParts.flatten
  simp only [oddPrimeLeaf130Entries, oddPrimeLeaf130PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf130Entries0_map, oddPrimeLeaf130Entries1_map, oddPrimeLeaf130Entries2_map, oddPrimeLeaf130Entries3_map]

private lemma oddPrimeLeaf135Entries0_map :
    oddPrimeLeaf135Entries0.map (·.p) = PrimeTable.chunk20Part5 := rfl

private lemma oddPrimeLeaf135Entries1_map :
    oddPrimeLeaf135Entries1.map (·.p) = PrimeTable.chunk21Part0 := rfl

private lemma oddPrimeLeaf135Entries2_map :
    oddPrimeLeaf135Entries2.map (·.p) = PrimeTable.chunk21Part1 := rfl

private lemma oddPrimeLeaf135Entries3_map :
    oddPrimeLeaf135Entries3.map (·.p) = PrimeTable.chunk21Part2 := rfl

private def oddPrimeLeaf135Init : TreeSummary :=
  ⟨10271, 10271, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf135Acc1 : TreeSummary :=
  ⟨10271, 10271, 1, ⟨1796177611850979, 8128⟩, ⟨174878552415, 8128⟩, ⟨174895580512, 8128⟩, ⟨18444947896097700637, 8128⟩, ⟨18444947896097700638, 8128⟩⟩

private lemma oddPrimeLeaf135Entries0_fold :
    oddPrimeLeaf135Entries0.foldl addEntrySummary oddPrimeLeaf135Init = oddPrimeLeaf135Acc1 := rfl

private lemma oddPrimeLeaf135Entries0_all :
    oddPrimeLeaf135Entries0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf135Acc2 : TreeSummary :=
  ⟨10271, 10333, 9, ⟨16114065964186869, 8128⟩, ⟨1563895800108, 8128⟩, ⟨1564047594094, 8128⟩, ⟨1207870178098409351762206, 8112⟩, ⟨1207870178098409352351579, 8112⟩⟩

private lemma oddPrimeLeaf135Entries1Part0_fold :
    oddPrimeLeaf135Entries1Part0.foldl addEntrySummary oddPrimeLeaf135Acc1 = oddPrimeLeaf135Acc2 := rfl

private lemma oddPrimeLeaf135Entries1Part0_all :
    oddPrimeLeaf135Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf135Acc3 : TreeSummary :=
  ⟨10271, 10427, 16, ⟨28561709557256559, 8128⟩, ⟨2763721953408, 8128⟩, ⟨2763989410546, 8128⟩, ⟨1207055357334209923292240, 8112⟩, ⟨1207055357334209924339310, 8112⟩⟩

private lemma oddPrimeLeaf135Entries1Part1_fold :
    oddPrimeLeaf135Entries1Part1.foldl addEntrySummary oddPrimeLeaf135Acc2 = oddPrimeLeaf135Acc3 := rfl

private lemma oddPrimeLeaf135Entries1Part1_all :
    oddPrimeLeaf135Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf135Acc4 : TreeSummary :=
  ⟨10271, 10487, 24, ⟨42675221647720199, 8128⟩, ⟨4113369300957, 8128⟩, ⟨4113765834954, 8128⟩, ⟨1206132154354305127792797, 8112⟩, ⟨1206132154354305129362199, 8112⟩⟩

private lemma oddPrimeLeaf135Entries2Part0_fold :
    oddPrimeLeaf135Entries2Part0.foldl addEntrySummary oddPrimeLeaf135Acc3 = oddPrimeLeaf135Acc4 := rfl

private lemma oddPrimeLeaf135Entries2Part0_all :
    oddPrimeLeaf135Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf135Acc5 : TreeSummary :=
  ⟨10271, 10567, 31, ⟨54941077494412835, 8128⟩, ⟨5278404624566, 8128⟩, ⟨5278911827051, 8128⟩, ⟨1205330385336821288017224, 8112⟩, ⟨1205330385336821290043021, 8112⟩⟩

private lemma oddPrimeLeaf135Entries2Part1_fold :
    oddPrimeLeaf135Entries2Part1.foldl addEntrySummary oddPrimeLeaf135Acc4 = oddPrimeLeaf135Acc5 := rfl

private lemma oddPrimeLeaf135Entries2Part1_all :
    oddPrimeLeaf135Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf135Acc6 : TreeSummary :=
  ⟨10271, 10639, 39, ⟨68847439553774388, 8128⟩, ⟨6588725004026, 8128⟩, ⟨6589355682765, 8128⟩, ⟨1204422028099487246901763, 8112⟩, ⟨1204422028099487249448427, 8112⟩⟩

private lemma oddPrimeLeaf135Entries3Part0_fold :
    oddPrimeLeaf135Entries3Part0.foldl addEntrySummary oddPrimeLeaf135Acc5 = oddPrimeLeaf135Acc6 := rfl

private lemma oddPrimeLeaf135Entries3Part0_all :
    oddPrimeLeaf135Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf135Entries3Part1_fold :
    oddPrimeLeaf135Entries3Part1.foldl addEntrySummary oddPrimeLeaf135Acc6 = oddPrimeLeaf135Summary := rfl

private lemma oddPrimeLeaf135Entries3Part1_all :
    oddPrimeLeaf135Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf135_summary : leafSummary oddPrimeLeaf135Entries = oddPrimeLeaf135Summary := by
  change oddPrimeLeaf135Entries.foldl addEntrySummary oddPrimeLeaf135Init = oddPrimeLeaf135Summary
  simp only [oddPrimeLeaf135Entries, oddPrimeLeaf135Entries1, oddPrimeLeaf135Entries2, oddPrimeLeaf135Entries3, List.foldl_append,
    oddPrimeLeaf135Entries0_fold, oddPrimeLeaf135Entries1Part0_fold, oddPrimeLeaf135Entries1Part1_fold,
    oddPrimeLeaf135Entries2Part0_fold, oddPrimeLeaf135Entries2Part1_fold, oddPrimeLeaf135Entries3Part0_fold,
    oddPrimeLeaf135Entries3Part1_fold]

private lemma oddPrimeLeaf135_all : oddPrimeLeaf135Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf135Entries, oddPrimeLeaf135Entries1, oddPrimeLeaf135Entries2, oddPrimeLeaf135Entries3, List.all_append,
    oddPrimeLeaf135Entries0_all, oddPrimeLeaf135Entries1Part0_all, oddPrimeLeaf135Entries1Part1_all,
    oddPrimeLeaf135Entries2Part0_all, oddPrimeLeaf135Entries2Part1_all, oddPrimeLeaf135Entries3Part0_all,
    oddPrimeLeaf135Entries3Part1_all, Bool.and_self]

private lemma oddPrimeLeaf135_ne_nil : oddPrimeLeaf135Entries ≠ [] := by
  simp only [oddPrimeLeaf135Entries, oddPrimeLeaf135Entries1, oddPrimeLeaf135Entries2, oddPrimeLeaf135Entries3, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf135_strict :
    isStrictIncList (oddPrimeLeaf135Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf135Entries, oddPrimeLeaf135Entries1, oddPrimeLeaf135Entries2, oddPrimeLeaf135Entries3, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf135Entries0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf135Entries1Part0.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf135Entries1Part1.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf135Entries2Part0.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf135Entries2Part1.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf135Entries3Part0.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf135Entries3Part1.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf135Entries0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf135Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf135Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf135Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf135Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries3Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf135Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries3Part1.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf135Entries3Part1.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf135Entries3Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries3Part1.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf135Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf135Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf135Entries2Part0.map (·.p) ++ (oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf135Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries2Part0.map (·.p) ++ (oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf135Entries1Part1.map (·.p) ++ (oddPrimeLeaf135Entries2Part0.map (·.p) ++ (oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf135Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries1Part1.map (·.p) ++ (oddPrimeLeaf135Entries2Part0.map (·.p) ++ (oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf135Entries1Part0.map (·.p) ++ (oddPrimeLeaf135Entries1Part1.map (·.p) ++ (oddPrimeLeaf135Entries2Part0.map (·.p) ++ (oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf135Entries0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf135Entries1Part0.map (·.p) ++ (oddPrimeLeaf135Entries1Part1.map (·.p) ++ (oddPrimeLeaf135Entries2Part0.map (·.p) ++ (oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf135Entries0.map (·.p) ++ (oddPrimeLeaf135Entries1Part0.map (·.p) ++ (oddPrimeLeaf135Entries1Part1.map (·.p) ++ (oddPrimeLeaf135Entries2Part0.map (·.p) ++ (oddPrimeLeaf135Entries2Part1.map (·.p) ++ (oddPrimeLeaf135Entries3Part0.map (·.p) ++ (oddPrimeLeaf135Entries3Part1.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf135_ok : checkOddPrimeTree oddPrimeLeaf135 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf135Summary oddPrimeLeaf135Entries
    oddPrimeLeaf135_ne_nil oddPrimeLeaf135_summary oddPrimeLeaf135_all oddPrimeLeaf135_strict

def oddPrimeLeaf135PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk20Part5, PrimeTable.chunk21Part0, PrimeTable.chunk21Part1, PrimeTable.chunk21Part2]

lemma oddPrimeLeaf135_primes :
    (treeFlatten oddPrimeLeaf135).map (·.p) = oddPrimeLeaf135PrimeParts.flatten := by
  change oddPrimeLeaf135Entries.map (·.p) = oddPrimeLeaf135PrimeParts.flatten
  simp only [oddPrimeLeaf135Entries, oddPrimeLeaf135PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf135Entries0_map, oddPrimeLeaf135Entries1_map, oddPrimeLeaf135Entries2_map, oddPrimeLeaf135Entries3_map]

lemma oddPrimeNode130To135_ok : checkOddPrimeTree oddPrimeNode130To135 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode130To135Summary oddPrimeLeaf130 oddPrimeLeaf135
    (by decide) rfl oddPrimeLeaf130_ok oddPrimeLeaf135_ok

def oddPrimeNode130To135PrimeParts : List (List ℕ) :=
  oddPrimeLeaf130PrimeParts ++ oddPrimeLeaf135PrimeParts

lemma oddPrimeNode130To135_primes :
    (treeFlatten oddPrimeNode130To135).map (·.p) = oddPrimeNode130To135PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode130To135Summary oddPrimeLeaf130 oddPrimeLeaf135
    oddPrimeLeaf130PrimeParts oddPrimeLeaf135PrimeParts
    oddPrimeLeaf130_primes oddPrimeLeaf135_primes

lemma oddPrimeNode120To135_ok : checkOddPrimeTree oddPrimeNode120To135 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode120To135Summary oddPrimeNode120To125 oddPrimeNode130To135
    (by decide) rfl oddPrimeNode120To125_ok oddPrimeNode130To135_ok

def oddPrimeNode120To135PrimeParts : List (List ℕ) :=
  oddPrimeNode120To125PrimeParts ++ oddPrimeNode130To135PrimeParts

lemma oddPrimeNode120To135_primes :
    (treeFlatten oddPrimeNode120To135).map (·.p) = oddPrimeNode120To135PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode120To135Summary oddPrimeNode120To125 oddPrimeNode130To135
    oddPrimeNode120To125PrimeParts oddPrimeNode130To135PrimeParts
    oddPrimeNode120To125_primes oddPrimeNode130To135_primes

private lemma oddPrimeLeaf140Entries0_map :
    oddPrimeLeaf140Entries0.map (·.p) = PrimeTable.chunk21Part3 := rfl

private lemma oddPrimeLeaf140Entries1_map :
    oddPrimeLeaf140Entries1.map (·.p) = PrimeTable.chunk22Part0 := rfl

private lemma oddPrimeLeaf140Entries2_map :
    oddPrimeLeaf140Entries2.map (·.p) = PrimeTable.chunk22Part1 := rfl

private lemma oddPrimeLeaf140Entries3_map :
    oddPrimeLeaf140Entries3.map (·.p) = PrimeTable.chunk22Part2 := rfl

private def oddPrimeLeaf140Init : TreeSummary :=
  ⟨10711, 10711, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf140Acc1 : TreeSummary :=
  ⟨10711, 10781, 8, ⟨13738733085309094, 8128⟩, ⟨1278925187443, 8128⟩, ⟨1279044252941, 8128⟩, ⟨1208025731329112605465197, 8112⟩, ⟨1208025731329112605989150, 8112⟩⟩

private lemma oddPrimeLeaf140Entries0Part0_fold :
    oddPrimeLeaf140Entries0Part0.foldl addEntrySummary oddPrimeLeaf140Init = oddPrimeLeaf140Acc1 := rfl

private lemma oddPrimeLeaf140Entries0Part0_all :
    oddPrimeLeaf140Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf140Acc2 : TreeSummary :=
  ⟨10711, 10859, 15, ⟨25662214154199095, 8128⟩, ⟨2379832042221, 8128⟩, ⟨2380052765470, 8128⟩, ⟨1207245112138019043679613, 8112⟩, ⟨1207245112138019044661391, 8112⟩⟩

private lemma oddPrimeLeaf140Entries0Part1_fold :
    oddPrimeLeaf140Entries0Part1.foldl addEntrySummary oddPrimeLeaf140Acc1 = oddPrimeLeaf140Acc2 := rfl

private lemma oddPrimeLeaf140Entries0Part1_all :
    oddPrimeLeaf140Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf140Acc3 : TreeSummary :=
  ⟨10711, 10937, 23, ⟨39211733603251854, 8128⟩, ⟨3623773894022, 8128⟩, ⟨3624108830921, 8128⟩, ⟨1206358650252368707407593, 8112⟩, ⟨1206358650252368708911881, 8112⟩⟩

private lemma oddPrimeLeaf140Entries1Part0_fold :
    oddPrimeLeaf140Entries1Part0.foldl addEntrySummary oddPrimeLeaf140Acc2 = oddPrimeLeaf140Acc3 := rfl

private lemma oddPrimeLeaf140Entries1Part0_all :
    oddPrimeLeaf140Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf140Acc4 : TreeSummary :=
  ⟨10711, 10993, 30, ⟨50985774192495738, 8128⟩, ⟨4697256381407, 8128⟩, ⟨4697689200854, 8128⟩, ⟨1205588875874232027233975, 8112⟩, ⟨1205588875874232029194836, 8112⟩⟩

private lemma oddPrimeLeaf140Entries1Part1_fold :
    oddPrimeLeaf140Entries1Part1.foldl addEntrySummary oddPrimeLeaf140Acc3 = oddPrimeLeaf140Acc4 := rfl

private lemma oddPrimeLeaf140Entries1Part1_all :
    oddPrimeLeaf140Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf140Acc5 : TreeSummary :=
  ⟨10711, 11083, 38, ⟨64339739373340578, 8128⟩, ⟨5905553067241, 8128⟩, ⟨5906095226506, 8128⟩, ⟨1204716402454827785804927, 8112⟩, ⟨1204716402454827788286885, 8112⟩⟩

private lemma oddPrimeLeaf140Entries2Part0_fold :
    oddPrimeLeaf140Entries2Part0.foldl addEntrySummary oddPrimeLeaf140Acc4 = oddPrimeLeaf140Acc5 := rfl

private lemma oddPrimeLeaf140Entries2Part0_all :
    oddPrimeLeaf140Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf140Acc6 : TreeSummary :=
  ⟨10711, 11149, 45, ⟨75957606305944405, 8128⟩, ⟨6950748050836, 8128⟩, ⟨6951384249244, 8128⟩, ⟨1203957869808142151344061, 8112⟩, ⟨1203957869808142154281373, 8112⟩⟩

private lemma oddPrimeLeaf140Entries2Part1_fold :
    oddPrimeLeaf140Entries2Part1.foldl addEntrySummary oddPrimeLeaf140Acc5 = oddPrimeLeaf140Acc6 := rfl

private lemma oddPrimeLeaf140Entries2Part1_all :
    oddPrimeLeaf140Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf140Entries3_fold :
    oddPrimeLeaf140Entries3.foldl addEntrySummary oddPrimeLeaf140Acc6 = oddPrimeLeaf140Summary := rfl

private lemma oddPrimeLeaf140Entries3_all :
    oddPrimeLeaf140Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf140_summary : leafSummary oddPrimeLeaf140Entries = oddPrimeLeaf140Summary := by
  change oddPrimeLeaf140Entries.foldl addEntrySummary oddPrimeLeaf140Init = oddPrimeLeaf140Summary
  simp only [oddPrimeLeaf140Entries, oddPrimeLeaf140Entries0, oddPrimeLeaf140Entries1, oddPrimeLeaf140Entries2, List.foldl_append,
    oddPrimeLeaf140Entries0Part0_fold, oddPrimeLeaf140Entries0Part1_fold, oddPrimeLeaf140Entries1Part0_fold,
    oddPrimeLeaf140Entries1Part1_fold, oddPrimeLeaf140Entries2Part0_fold, oddPrimeLeaf140Entries2Part1_fold,
    oddPrimeLeaf140Entries3_fold]

private lemma oddPrimeLeaf140_all : oddPrimeLeaf140Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf140Entries, oddPrimeLeaf140Entries0, oddPrimeLeaf140Entries1, oddPrimeLeaf140Entries2, List.all_append,
    oddPrimeLeaf140Entries0Part0_all, oddPrimeLeaf140Entries0Part1_all, oddPrimeLeaf140Entries1Part0_all,
    oddPrimeLeaf140Entries1Part1_all, oddPrimeLeaf140Entries2Part0_all, oddPrimeLeaf140Entries2Part1_all,
    oddPrimeLeaf140Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf140_ne_nil : oddPrimeLeaf140Entries ≠ [] := by
  simp only [oddPrimeLeaf140Entries, oddPrimeLeaf140Entries0, oddPrimeLeaf140Entries1, oddPrimeLeaf140Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf140_strict :
    isStrictIncList (oddPrimeLeaf140Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf140Entries, oddPrimeLeaf140Entries0, oddPrimeLeaf140Entries1, oddPrimeLeaf140Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf140Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf140Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf140Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf140Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf140Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf140Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf140Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf140Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf140Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf140Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf140Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf140Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf140Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf140Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf140Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf140Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf140Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf140Entries1Part1.map (·.p) ++ (oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf140Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries1Part1.map (·.p) ++ (oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf140Entries1Part0.map (·.p) ++ (oddPrimeLeaf140Entries1Part1.map (·.p) ++ (oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf140Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries1Part0.map (·.p) ++ (oddPrimeLeaf140Entries1Part1.map (·.p) ++ (oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf140Entries0Part1.map (·.p) ++ (oddPrimeLeaf140Entries1Part0.map (·.p) ++ (oddPrimeLeaf140Entries1Part1.map (·.p) ++ (oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf140Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf140Entries0Part1.map (·.p) ++ (oddPrimeLeaf140Entries1Part0.map (·.p) ++ (oddPrimeLeaf140Entries1Part1.map (·.p) ++ (oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf140Entries0Part0.map (·.p) ++ (oddPrimeLeaf140Entries0Part1.map (·.p) ++ (oddPrimeLeaf140Entries1Part0.map (·.p) ++ (oddPrimeLeaf140Entries1Part1.map (·.p) ++ (oddPrimeLeaf140Entries2Part0.map (·.p) ++ (oddPrimeLeaf140Entries2Part1.map (·.p) ++ (oddPrimeLeaf140Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf140_ok : checkOddPrimeTree oddPrimeLeaf140 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf140Summary oddPrimeLeaf140Entries
    oddPrimeLeaf140_ne_nil oddPrimeLeaf140_summary oddPrimeLeaf140_all oddPrimeLeaf140_strict

def oddPrimeLeaf140PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk21Part3, PrimeTable.chunk22Part0, PrimeTable.chunk22Part1, PrimeTable.chunk22Part2]

lemma oddPrimeLeaf140_primes :
    (treeFlatten oddPrimeLeaf140).map (·.p) = oddPrimeLeaf140PrimeParts.flatten := by
  change oddPrimeLeaf140Entries.map (·.p) = oddPrimeLeaf140PrimeParts.flatten
  simp only [oddPrimeLeaf140Entries, oddPrimeLeaf140PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf140Entries0_map, oddPrimeLeaf140Entries1_map, oddPrimeLeaf140Entries2_map, oddPrimeLeaf140Entries3_map]

private lemma oddPrimeLeaf145Entries0_map :
    oddPrimeLeaf145Entries0.map (·.p) = PrimeTable.chunk22Part3 := rfl

private lemma oddPrimeLeaf145Entries1_map :
    oddPrimeLeaf145Entries1.map (·.p) = PrimeTable.chunk22Part4 := rfl

private lemma oddPrimeLeaf145Entries2_map :
    oddPrimeLeaf145Entries2.map (·.p) = PrimeTable.chunk23Part0 := rfl

private lemma oddPrimeLeaf145Entries3_map :
    oddPrimeLeaf145Entries3.map (·.p) = PrimeTable.chunk23Part1 := rfl

private def oddPrimeLeaf145Init : TreeSummary :=
  ⟨11161, 11161, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf145Acc1 : TreeSummary :=
  ⟨11161, 11243, 8, ⟨13181340581952954, 8128⟩, ⟨1177263621375, 8128⟩, ⟨1177368776324, 8128⟩, ⟨1208062237287977900711251, 8112⟩, ⟨1208062237287977901235217, 8112⟩⟩

private lemma oddPrimeLeaf145Entries0Part0_fold :
    oddPrimeLeaf145Entries0Part0.foldl addEntrySummary oddPrimeLeaf145Init = oddPrimeLeaf145Acc1 := rfl

private lemma oddPrimeLeaf145Entries0Part0_all :
    oddPrimeLeaf145Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf145Acc2 : TreeSummary :=
  ⟨11161, 11299, 15, ⟨24637516475749754, 8128⟩, ⟨2193568306841, 8128⟩, ⟨2193763628784, 8128⟩, ⟨1207312181322854971798516, 8112⟩, ⟨1207312181322854972780344, 8112⟩⟩

private lemma oddPrimeLeaf145Entries0Part1_fold :
    oddPrimeLeaf145Entries0Part1.foldl addEntrySummary oddPrimeLeaf145Acc1 = oddPrimeLeaf145Acc2 := rfl

private lemma oddPrimeLeaf145Entries0Part1_all :
    oddPrimeLeaf145Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf145Acc3 : TreeSummary :=
  ⟨11161, 11383, 23, ⟨37650292672728100, 8128⟩, ⟨3340913087022, 8128⟩, ⟨3341209580478, 8128⟩, ⟨1206460777118711186415021, 8112⟩, ⟨1206460777118711187919429, 8112⟩⟩

private lemma oddPrimeLeaf145Entries1Part0_fold :
    oddPrimeLeaf145Entries1Part0.foldl addEntrySummary oddPrimeLeaf145Acc2 = oddPrimeLeaf145Acc3 := rfl

private lemma oddPrimeLeaf145Entries1Part0_all :
    oddPrimeLeaf145Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf145Acc4 : TreeSummary :=
  ⟨11161, 11443, 29, ⟨47344957247193579, 8128⟩, ⟨4190010854155, 8128⟩, ⟨4190381721723, 8128⟩, ⟨1205826861909359084620422, 8112⟩, ⟨1205826861909359086516289, 8112⟩⟩

private lemma oddPrimeLeaf145Entries1Part1_fold :
    oddPrimeLeaf145Entries1Part1.foldl addEntrySummary oddPrimeLeaf145Acc3 = oddPrimeLeaf145Acc4 := rfl

private lemma oddPrimeLeaf145Entries1Part1_all :
    oddPrimeLeaf145Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf145Acc5 : TreeSummary :=
  ⟨11161, 11503, 37, ⟨60199859969144573, 8128⟩, ⟨5309683386966, 8128⟩, ⟨5310151787641, 8128⟩, ⟨1204986818706509822423816, 8112⟩, ⟨1204986818706509824840995, 8112⟩⟩

private lemma oddPrimeLeaf145Entries2Part0_fold :
    oddPrimeLeaf145Entries2Part0.foldl addEntrySummary oddPrimeLeaf145Acc4 = oddPrimeLeaf145Acc5 := rfl

private lemma oddPrimeLeaf145Entries2Part0_all :
    oddPrimeLeaf145Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf145Acc6 : TreeSummary :=
  ⟨11161, 11593, 44, ⟨71373132603094304, 8128⟩, ⟨6276419250495, 8128⟩, ⟨6276971302958, 8128⟩, ⟨1204257142417624154500830, 8112⟩, ⟨1204257142417624157373574, 8112⟩⟩

private lemma oddPrimeLeaf145Entries2Part1_fold :
    oddPrimeLeaf145Entries2Part1.foldl addEntrySummary oddPrimeLeaf145Acc5 = oddPrimeLeaf145Acc6 := rfl

private lemma oddPrimeLeaf145Entries2Part1_all :
    oddPrimeLeaf145Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf145Entries3_fold :
    oddPrimeLeaf145Entries3.foldl addEntrySummary oddPrimeLeaf145Acc6 = oddPrimeLeaf145Summary := rfl

private lemma oddPrimeLeaf145Entries3_all :
    oddPrimeLeaf145Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf145_summary : leafSummary oddPrimeLeaf145Entries = oddPrimeLeaf145Summary := by
  change oddPrimeLeaf145Entries.foldl addEntrySummary oddPrimeLeaf145Init = oddPrimeLeaf145Summary
  simp only [oddPrimeLeaf145Entries, oddPrimeLeaf145Entries0, oddPrimeLeaf145Entries1, oddPrimeLeaf145Entries2, List.foldl_append,
    oddPrimeLeaf145Entries0Part0_fold, oddPrimeLeaf145Entries0Part1_fold, oddPrimeLeaf145Entries1Part0_fold,
    oddPrimeLeaf145Entries1Part1_fold, oddPrimeLeaf145Entries2Part0_fold, oddPrimeLeaf145Entries2Part1_fold,
    oddPrimeLeaf145Entries3_fold]

private lemma oddPrimeLeaf145_all : oddPrimeLeaf145Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf145Entries, oddPrimeLeaf145Entries0, oddPrimeLeaf145Entries1, oddPrimeLeaf145Entries2, List.all_append,
    oddPrimeLeaf145Entries0Part0_all, oddPrimeLeaf145Entries0Part1_all, oddPrimeLeaf145Entries1Part0_all,
    oddPrimeLeaf145Entries1Part1_all, oddPrimeLeaf145Entries2Part0_all, oddPrimeLeaf145Entries2Part1_all,
    oddPrimeLeaf145Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf145_ne_nil : oddPrimeLeaf145Entries ≠ [] := by
  simp only [oddPrimeLeaf145Entries, oddPrimeLeaf145Entries0, oddPrimeLeaf145Entries1, oddPrimeLeaf145Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf145_strict :
    isStrictIncList (oddPrimeLeaf145Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf145Entries, oddPrimeLeaf145Entries0, oddPrimeLeaf145Entries1, oddPrimeLeaf145Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf145Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf145Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf145Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf145Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf145Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf145Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf145Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf145Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf145Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf145Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf145Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf145Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf145Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf145Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf145Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf145Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf145Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf145Entries1Part1.map (·.p) ++ (oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf145Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries1Part1.map (·.p) ++ (oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf145Entries1Part0.map (·.p) ++ (oddPrimeLeaf145Entries1Part1.map (·.p) ++ (oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf145Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries1Part0.map (·.p) ++ (oddPrimeLeaf145Entries1Part1.map (·.p) ++ (oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf145Entries0Part1.map (·.p) ++ (oddPrimeLeaf145Entries1Part0.map (·.p) ++ (oddPrimeLeaf145Entries1Part1.map (·.p) ++ (oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf145Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf145Entries0Part1.map (·.p) ++ (oddPrimeLeaf145Entries1Part0.map (·.p) ++ (oddPrimeLeaf145Entries1Part1.map (·.p) ++ (oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf145Entries0Part0.map (·.p) ++ (oddPrimeLeaf145Entries0Part1.map (·.p) ++ (oddPrimeLeaf145Entries1Part0.map (·.p) ++ (oddPrimeLeaf145Entries1Part1.map (·.p) ++ (oddPrimeLeaf145Entries2Part0.map (·.p) ++ (oddPrimeLeaf145Entries2Part1.map (·.p) ++ (oddPrimeLeaf145Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf145_ok : checkOddPrimeTree oddPrimeLeaf145 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf145Summary oddPrimeLeaf145Entries
    oddPrimeLeaf145_ne_nil oddPrimeLeaf145_summary oddPrimeLeaf145_all oddPrimeLeaf145_strict

def oddPrimeLeaf145PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk22Part3, PrimeTable.chunk22Part4, PrimeTable.chunk23Part0, PrimeTable.chunk23Part1]

lemma oddPrimeLeaf145_primes :
    (treeFlatten oddPrimeLeaf145).map (·.p) = oddPrimeLeaf145PrimeParts.flatten := by
  change oddPrimeLeaf145Entries.map (·.p) = oddPrimeLeaf145PrimeParts.flatten
  simp only [oddPrimeLeaf145Entries, oddPrimeLeaf145PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf145Entries0_map, oddPrimeLeaf145Entries1_map, oddPrimeLeaf145Entries2_map, oddPrimeLeaf145Entries3_map]

lemma oddPrimeNode140To145_ok : checkOddPrimeTree oddPrimeNode140To145 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode140To145Summary oddPrimeLeaf140 oddPrimeLeaf145
    (by decide) rfl oddPrimeLeaf140_ok oddPrimeLeaf145_ok

def oddPrimeNode140To145PrimeParts : List (List ℕ) :=
  oddPrimeLeaf140PrimeParts ++ oddPrimeLeaf145PrimeParts

lemma oddPrimeNode140To145_primes :
    (treeFlatten oddPrimeNode140To145).map (·.p) = oddPrimeNode140To145PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode140To145Summary oddPrimeLeaf140 oddPrimeLeaf145
    oddPrimeLeaf140PrimeParts oddPrimeLeaf145PrimeParts
    oddPrimeLeaf140_primes oddPrimeLeaf145_primes

private lemma oddPrimeLeaf150Entries0_map :
    oddPrimeLeaf150Entries0.map (·.p) = PrimeTable.chunk23Part2 := rfl

private lemma oddPrimeLeaf150Entries1_map :
    oddPrimeLeaf150Entries1.map (·.p) = PrimeTable.chunk23Part3 := rfl

private lemma oddPrimeLeaf150Entries2_map :
    oddPrimeLeaf150Entries2.map (·.p) = PrimeTable.chunk23Part4 := rfl

private lemma oddPrimeLeaf150Entries3_map :
    oddPrimeLeaf150Entries3.map (·.p) = PrimeTable.chunk24Part0 := rfl

private def oddPrimeLeaf150Init : TreeSummary :=
  ⟨11621, 11621, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf150Acc1 : TreeSummary :=
  ⟨11621, 11701, 8, ⟨12647010472462584, 8128⟩, ⟨1083755555494, 8128⟩, ⟨1083848433849, 8128⟩, ⟨1208097233700877387380739, 8112⟩, ⟨1208097233700877387904721, 8112⟩⟩

private lemma oddPrimeLeaf150Entries0Part0_fold :
    oddPrimeLeaf150Entries0Part0.foldl addEntrySummary oddPrimeLeaf150Init = oddPrimeLeaf150Acc1 := rfl

private lemma oddPrimeLeaf150Entries0Part0_all :
    oddPrimeLeaf150Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf150Acc2 : TreeSummary :=
  ⟨11621, 11783, 15, ⟨23637687345659735, 8128⟩, ⟨2019153590414, 8128⟩, ⟨2019326086120, 8128⟩, ⟨1207377626146723487027377, 8112⟩, ⟨1207377626146723488009257, 8112⟩⟩

private lemma oddPrimeLeaf150Entries0Part1_fold :
    oddPrimeLeaf150Entries0Part1.foldl addEntrySummary oddPrimeLeaf150Acc1 = oddPrimeLeaf150Acc2 := rfl

private lemma oddPrimeLeaf150Entries0Part1_all :
    oddPrimeLeaf150Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf150Acc3 : TreeSummary :=
  ⟨11621, 11833, 23, ⟨36128888845091387, 8128⟩, ⟨3076366899272, 8128⟩, ⟨3076628881669, 8128⟩, ⟨1206560293291405474424644, 8112⟩, ⟨1206560293291405475929175, 8112⟩⟩

private lemma oddPrimeLeaf150Entries1Part0_fold :
    oddPrimeLeaf150Entries1Part0.foldl addEntrySummary oddPrimeLeaf150Acc2 = oddPrimeLeaf150Acc3 := rfl

private lemma oddPrimeLeaf150Entries1Part0_all :
    oddPrimeLeaf150Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf150Acc4 : TreeSummary :=
  ⟨11621, 11909, 30, ⟨46998486232253786, 8128⟩, ⟨3991268294174, 8128⟩, ⟨3991607291225, 8128⟩, ⟨1205849516738706682748483, 8112⟩, ⟨1205849516738706684709758, 8112⟩⟩

private lemma oddPrimeLeaf150Entries1Part1_fold :
    oddPrimeLeaf150Entries1Part1.foldl addEntrySummary oddPrimeLeaf150Acc3 = oddPrimeLeaf150Acc4 := rfl

private lemma oddPrimeLeaf150Entries1Part1_all :
    oddPrimeLeaf150Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf150Acc5 : TreeSummary :=
  ⟨11621, 11969, 38, ⟨59356063384470793, 8128⟩, ⟨5025984553775, 8128⟩, ⟨5026410196378, 8128⟩, ⟨1205041948109860862937614, 8112⟩, ⟨1205041948109860865420231, 8112⟩⟩

private lemma oddPrimeLeaf150Entries2Part0_fold :
    oddPrimeLeaf150Entries2Part0.foldl addEntrySummary oddPrimeLeaf150Acc4 = oddPrimeLeaf150Acc5 := rfl

private lemma oddPrimeLeaf150Entries2Part0_all :
    oddPrimeLeaf150Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf150Acc6 : TreeSummary :=
  ⟨11621, 12011, 43, ⟨67048373117703711, 8128⟩, ⟨5667472185877, 8128⟩, ⟨5667951328845, 8128⟩, ⟨1204539528288048009402351, 8112⟩, ⟨1204539528288048012210457, 8112⟩⟩

private lemma oddPrimeLeaf150Entries2Part1_fold :
    oddPrimeLeaf150Entries2Part1.foldl addEntrySummary oddPrimeLeaf150Acc5 = oddPrimeLeaf150Acc6 := rfl

private lemma oddPrimeLeaf150Entries2Part1_all :
    oddPrimeLeaf150Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf150Entries3_fold :
    oddPrimeLeaf150Entries3.foldl addEntrySummary oddPrimeLeaf150Acc6 = oddPrimeLeaf150Summary := rfl

private lemma oddPrimeLeaf150Entries3_all :
    oddPrimeLeaf150Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf150_summary : leafSummary oddPrimeLeaf150Entries = oddPrimeLeaf150Summary := by
  change oddPrimeLeaf150Entries.foldl addEntrySummary oddPrimeLeaf150Init = oddPrimeLeaf150Summary
  simp only [oddPrimeLeaf150Entries, oddPrimeLeaf150Entries0, oddPrimeLeaf150Entries1, oddPrimeLeaf150Entries2, List.foldl_append,
    oddPrimeLeaf150Entries0Part0_fold, oddPrimeLeaf150Entries0Part1_fold, oddPrimeLeaf150Entries1Part0_fold,
    oddPrimeLeaf150Entries1Part1_fold, oddPrimeLeaf150Entries2Part0_fold, oddPrimeLeaf150Entries2Part1_fold,
    oddPrimeLeaf150Entries3_fold]

private lemma oddPrimeLeaf150_all : oddPrimeLeaf150Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf150Entries, oddPrimeLeaf150Entries0, oddPrimeLeaf150Entries1, oddPrimeLeaf150Entries2, List.all_append,
    oddPrimeLeaf150Entries0Part0_all, oddPrimeLeaf150Entries0Part1_all, oddPrimeLeaf150Entries1Part0_all,
    oddPrimeLeaf150Entries1Part1_all, oddPrimeLeaf150Entries2Part0_all, oddPrimeLeaf150Entries2Part1_all,
    oddPrimeLeaf150Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf150_ne_nil : oddPrimeLeaf150Entries ≠ [] := by
  simp only [oddPrimeLeaf150Entries, oddPrimeLeaf150Entries0, oddPrimeLeaf150Entries1, oddPrimeLeaf150Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf150_strict :
    isStrictIncList (oddPrimeLeaf150Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf150Entries, oddPrimeLeaf150Entries0, oddPrimeLeaf150Entries1, oddPrimeLeaf150Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf150Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf150Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf150Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf150Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf150Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf150Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf150Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf150Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf150Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf150Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf150Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf150Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf150Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf150Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf150Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf150Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf150Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf150Entries1Part1.map (·.p) ++ (oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf150Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries1Part1.map (·.p) ++ (oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf150Entries1Part0.map (·.p) ++ (oddPrimeLeaf150Entries1Part1.map (·.p) ++ (oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf150Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries1Part0.map (·.p) ++ (oddPrimeLeaf150Entries1Part1.map (·.p) ++ (oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf150Entries0Part1.map (·.p) ++ (oddPrimeLeaf150Entries1Part0.map (·.p) ++ (oddPrimeLeaf150Entries1Part1.map (·.p) ++ (oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf150Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf150Entries0Part1.map (·.p) ++ (oddPrimeLeaf150Entries1Part0.map (·.p) ++ (oddPrimeLeaf150Entries1Part1.map (·.p) ++ (oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf150Entries0Part0.map (·.p) ++ (oddPrimeLeaf150Entries0Part1.map (·.p) ++ (oddPrimeLeaf150Entries1Part0.map (·.p) ++ (oddPrimeLeaf150Entries1Part1.map (·.p) ++ (oddPrimeLeaf150Entries2Part0.map (·.p) ++ (oddPrimeLeaf150Entries2Part1.map (·.p) ++ (oddPrimeLeaf150Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf150_ok : checkOddPrimeTree oddPrimeLeaf150 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf150Summary oddPrimeLeaf150Entries
    oddPrimeLeaf150_ne_nil oddPrimeLeaf150_summary oddPrimeLeaf150_all oddPrimeLeaf150_strict

def oddPrimeLeaf150PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk23Part2, PrimeTable.chunk23Part3, PrimeTable.chunk23Part4, PrimeTable.chunk24Part0]

lemma oddPrimeLeaf150_primes :
    (treeFlatten oddPrimeLeaf150).map (·.p) = oddPrimeLeaf150PrimeParts.flatten := by
  change oddPrimeLeaf150Entries.map (·.p) = oddPrimeLeaf150PrimeParts.flatten
  simp only [oddPrimeLeaf150Entries, oddPrimeLeaf150PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf150Entries0_map, oddPrimeLeaf150Entries1_map, oddPrimeLeaf150Entries2_map, oddPrimeLeaf150Entries3_map]

private lemma oddPrimeLeaf155Entries0_map :
    oddPrimeLeaf155Entries0.map (·.p) = PrimeTable.chunk24Part1 := rfl

private lemma oddPrimeLeaf155Entries1_map :
    oddPrimeLeaf155Entries1.map (·.p) = PrimeTable.chunk24Part2 := rfl

private lemma oddPrimeLeaf155Entries2_map :
    oddPrimeLeaf155Entries2.map (·.p) = PrimeTable.chunk24Part3 := rfl

private lemma oddPrimeLeaf155Entries3_map :
    oddPrimeLeaf155Entries3.map (·.p) = PrimeTable.chunk24Part4 := rfl

private def oddPrimeLeaf155Init : TreeSummary :=
  ⟨12049, 12049, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf155Acc1 : TreeSummary :=
  ⟨12049, 12113, 8, ⟨12207330438331665, 8128⟩, ⟨1009711118236, 8128⟩, ⟨1009794642157, 8128⟩, ⟨1208126031590527679678683, 8112⟩, ⟨1208126031590527680202673, 8112⟩⟩

private lemma oddPrimeLeaf155Entries0Part0_fold :
    oddPrimeLeaf155Entries0Part0.foldl addEntrySummary oddPrimeLeaf155Init = oddPrimeLeaf155Acc1 := rfl

private lemma oddPrimeLeaf155Entries0Part0_all :
    oddPrimeLeaf155Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf155Acc2 : TreeSummary :=
  ⟨12049, 12197, 15, ⟨22831121357753433, 8128⟩, ⟨1883702076391, 8128⟩, ⟨1883857507366, 8128⟩, ⟨1207430423150108947418342, 8112⟩, ⟨1207430423150108948400259, 8112⟩⟩

private lemma oddPrimeLeaf155Entries0Part1_fold :
    oddPrimeLeaf155Entries0Part1.foldl addEntrySummary oddPrimeLeaf155Acc1 = oddPrimeLeaf155Acc2 := rfl

private lemma oddPrimeLeaf155Entries0Part1_all :
    oddPrimeLeaf155Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf155Acc3 : TreeSummary :=
  ⟨12049, 12263, 23, ⟨34892774924850482, 8128⟩, ⟨2869458491975, 8128⟩, ⟨2869694492137, 8128⟩, ⟨1206641154217232340669953, 8112⟩, ⟨1206641154217232342174578, 8112⟩⟩

private lemma oddPrimeLeaf155Entries1Part0_fold :
    oddPrimeLeaf155Entries1Part0.foldl addEntrySummary oddPrimeLeaf155Acc2 = oddPrimeLeaf155Acc3 := rfl

private lemma oddPrimeLeaf155Entries1Part0_all :
    oddPrimeLeaf155Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf155Acc4 : TreeSummary :=
  ⟨12049, 12329, 30, ⟨45395589129583686, 8128⟩, ⟨3723658545025, 8128⟩, ⟨3723964023641, 8128⟩, ⟨1205954310195129120143022, 8112⟩, ⟨1205954310195129122104459, 8112⟩⟩

private lemma oddPrimeLeaf155Entries1Part1_fold :
    oddPrimeLeaf155Entries1Part1.foldl addEntrySummary oddPrimeLeaf155Acc3 = oddPrimeLeaf155Acc4 := rfl

private lemma oddPrimeLeaf155Entries1Part1_all :
    oddPrimeLeaf155Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf155Acc5 : TreeSummary :=
  ⟨12049, 12409, 38, ⟨57319349390345643, 8128⟩, ⟨4687006201575, 8128⟩, ⟨4687389517770, 8128⟩, ⟨1205175015798808382655236, 8112⟩, ⟨1205175015798808385138116, 8112⟩⟩

private lemma oddPrimeLeaf155Entries2Part0_fold :
    oddPrimeLeaf155Entries2Part0.foldl addEntrySummary oddPrimeLeaf155Acc4 = oddPrimeLeaf155Acc5 := rfl

private lemma oddPrimeLeaf155Entries2Part0_all :
    oddPrimeLeaf155Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf155Acc6 : TreeSummary :=
  ⟨12049, 12473, 45, ⟨67699613805810539, 8128⟩, ⟨5521388762877, 8128⟩, ⟨5521839153656, 8128⟩, ⟨1204497008952714951075558, 8112⟩, ⟨1204497008952714954014156, 8112⟩⟩

private lemma oddPrimeLeaf155Entries2Part1_fold :
    oddPrimeLeaf155Entries2Part1.foldl addEntrySummary oddPrimeLeaf155Acc5 = oddPrimeLeaf155Acc6 := rfl

private lemma oddPrimeLeaf155Entries2Part1_all :
    oddPrimeLeaf155Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf155Entries3_fold :
    oddPrimeLeaf155Entries3.foldl addEntrySummary oddPrimeLeaf155Acc6 = oddPrimeLeaf155Summary := rfl

private lemma oddPrimeLeaf155Entries3_all :
    oddPrimeLeaf155Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf155_summary : leafSummary oddPrimeLeaf155Entries = oddPrimeLeaf155Summary := by
  change oddPrimeLeaf155Entries.foldl addEntrySummary oddPrimeLeaf155Init = oddPrimeLeaf155Summary
  simp only [oddPrimeLeaf155Entries, oddPrimeLeaf155Entries0, oddPrimeLeaf155Entries1, oddPrimeLeaf155Entries2, List.foldl_append,
    oddPrimeLeaf155Entries0Part0_fold, oddPrimeLeaf155Entries0Part1_fold, oddPrimeLeaf155Entries1Part0_fold,
    oddPrimeLeaf155Entries1Part1_fold, oddPrimeLeaf155Entries2Part0_fold, oddPrimeLeaf155Entries2Part1_fold,
    oddPrimeLeaf155Entries3_fold]

private lemma oddPrimeLeaf155_all : oddPrimeLeaf155Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf155Entries, oddPrimeLeaf155Entries0, oddPrimeLeaf155Entries1, oddPrimeLeaf155Entries2, List.all_append,
    oddPrimeLeaf155Entries0Part0_all, oddPrimeLeaf155Entries0Part1_all, oddPrimeLeaf155Entries1Part0_all,
    oddPrimeLeaf155Entries1Part1_all, oddPrimeLeaf155Entries2Part0_all, oddPrimeLeaf155Entries2Part1_all,
    oddPrimeLeaf155Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf155_ne_nil : oddPrimeLeaf155Entries ≠ [] := by
  simp only [oddPrimeLeaf155Entries, oddPrimeLeaf155Entries0, oddPrimeLeaf155Entries1, oddPrimeLeaf155Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf155_strict :
    isStrictIncList (oddPrimeLeaf155Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf155Entries, oddPrimeLeaf155Entries0, oddPrimeLeaf155Entries1, oddPrimeLeaf155Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf155Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf155Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf155Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf155Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf155Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf155Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf155Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf155Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf155Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf155Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf155Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf155Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf155Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf155Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf155Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf155Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf155Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf155Entries1Part1.map (·.p) ++ (oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf155Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries1Part1.map (·.p) ++ (oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf155Entries1Part0.map (·.p) ++ (oddPrimeLeaf155Entries1Part1.map (·.p) ++ (oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf155Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries1Part0.map (·.p) ++ (oddPrimeLeaf155Entries1Part1.map (·.p) ++ (oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf155Entries0Part1.map (·.p) ++ (oddPrimeLeaf155Entries1Part0.map (·.p) ++ (oddPrimeLeaf155Entries1Part1.map (·.p) ++ (oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf155Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf155Entries0Part1.map (·.p) ++ (oddPrimeLeaf155Entries1Part0.map (·.p) ++ (oddPrimeLeaf155Entries1Part1.map (·.p) ++ (oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf155Entries0Part0.map (·.p) ++ (oddPrimeLeaf155Entries0Part1.map (·.p) ++ (oddPrimeLeaf155Entries1Part0.map (·.p) ++ (oddPrimeLeaf155Entries1Part1.map (·.p) ++ (oddPrimeLeaf155Entries2Part0.map (·.p) ++ (oddPrimeLeaf155Entries2Part1.map (·.p) ++ (oddPrimeLeaf155Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf155_ok : checkOddPrimeTree oddPrimeLeaf155 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf155Summary oddPrimeLeaf155Entries
    oddPrimeLeaf155_ne_nil oddPrimeLeaf155_summary oddPrimeLeaf155_all oddPrimeLeaf155_strict

def oddPrimeLeaf155PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk24Part1, PrimeTable.chunk24Part2, PrimeTable.chunk24Part3, PrimeTable.chunk24Part4]

lemma oddPrimeLeaf155_primes :
    (treeFlatten oddPrimeLeaf155).map (·.p) = oddPrimeLeaf155PrimeParts.flatten := by
  change oddPrimeLeaf155Entries.map (·.p) = oddPrimeLeaf155PrimeParts.flatten
  simp only [oddPrimeLeaf155Entries, oddPrimeLeaf155PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf155Entries0_map, oddPrimeLeaf155Entries1_map, oddPrimeLeaf155Entries2_map, oddPrimeLeaf155Entries3_map]

lemma oddPrimeNode150To155_ok : checkOddPrimeTree oddPrimeNode150To155 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode150To155Summary oddPrimeLeaf150 oddPrimeLeaf155
    (by decide) rfl oddPrimeLeaf150_ok oddPrimeLeaf155_ok

def oddPrimeNode150To155PrimeParts : List (List ℕ) :=
  oddPrimeLeaf150PrimeParts ++ oddPrimeLeaf155PrimeParts

lemma oddPrimeNode150To155_primes :
    (treeFlatten oddPrimeNode150To155).map (·.p) = oddPrimeNode150To155PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode150To155Summary oddPrimeLeaf150 oddPrimeLeaf155
    oddPrimeLeaf150PrimeParts oddPrimeLeaf155PrimeParts
    oddPrimeLeaf150_primes oddPrimeLeaf155_primes

lemma oddPrimeNode140To155_ok : checkOddPrimeTree oddPrimeNode140To155 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode140To155Summary oddPrimeNode140To145 oddPrimeNode150To155
    (by decide) rfl oddPrimeNode140To145_ok oddPrimeNode150To155_ok

def oddPrimeNode140To155PrimeParts : List (List ℕ) :=
  oddPrimeNode140To145PrimeParts ++ oddPrimeNode150To155PrimeParts

lemma oddPrimeNode140To155_primes :
    (treeFlatten oddPrimeNode140To155).map (·.p) = oddPrimeNode140To155PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode140To155Summary oddPrimeNode140To145 oddPrimeNode150To155
    oddPrimeNode140To145PrimeParts oddPrimeNode150To155PrimeParts
    oddPrimeNode140To145_primes oddPrimeNode150To155_primes

lemma oddPrimeNode120To155_ok : checkOddPrimeTree oddPrimeNode120To155 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode120To155Summary oddPrimeNode120To135 oddPrimeNode140To155
    (by decide) rfl oddPrimeNode120To135_ok oddPrimeNode140To155_ok

def oddPrimeNode120To155PrimeParts : List (List ℕ) :=
  oddPrimeNode120To135PrimeParts ++ oddPrimeNode140To155PrimeParts

lemma oddPrimeNode120To155_primes :
    (treeFlatten oddPrimeNode120To155).map (·.p) = oddPrimeNode120To155PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode120To155Summary oddPrimeNode120To135 oddPrimeNode140To155
    oddPrimeNode120To135PrimeParts oddPrimeNode140To155PrimeParts
    oddPrimeNode120To135_primes oddPrimeNode140To155_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
