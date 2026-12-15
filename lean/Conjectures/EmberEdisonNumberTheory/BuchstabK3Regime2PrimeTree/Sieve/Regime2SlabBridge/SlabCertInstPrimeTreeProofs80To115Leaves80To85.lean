import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData80To115

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf80Entries0_map :
    oddPrimeLeaf80Entries0.map (·.p) = PrimeTable.chunk12Part3 := rfl

private lemma oddPrimeLeaf80Entries1_map :
    oddPrimeLeaf80Entries1.map (·.p) = PrimeTable.chunk12Part4 := rfl

private lemma oddPrimeLeaf80Entries2_map :
    oddPrimeLeaf80Entries2.map (·.p) = PrimeTable.chunk13Part0 := rfl

private lemma oddPrimeLeaf80Entries3_map :
    oddPrimeLeaf80Entries3.map (·.p) = PrimeTable.chunk13Part1 := rfl

private def oddPrimeLeaf80Init : TreeSummary :=
  ⟨5737, 5737, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf80Acc1 : TreeSummary :=
  ⟨5737, 5801, 8, ⟨25600919285542553, 8128⟩, ⟨4440517279607, 8128⟩, ⟨4441287640788, 8128⟩, ⟨1207249056119678234422013, 8112⟩, ⟨1207249056119678234945674, 8112⟩⟩

private lemma oddPrimeLeaf80Entries0Part0_fold :
    oddPrimeLeaf80Entries0Part0.foldl addEntrySummary oddPrimeLeaf80Init = oddPrimeLeaf80Acc1 := rfl

private lemma oddPrimeLeaf80Entries0Part0_all :
    oddPrimeLeaf80Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf80Acc2 : TreeSummary :=
  ⟨5737, 5849, 15, ⟨47759582025359720, 8128⟩, ⟨8242389845026, 8128⟩, ⟨8243812628554, 8128⟩, ⟨1205799626517023546839167, 8112⟩, ⟨1205799626517023547819853, 8112⟩⟩

private lemma oddPrimeLeaf80Entries0Part1_fold :
    oddPrimeLeaf80Entries0Part1.foldl addEntrySummary oddPrimeLeaf80Acc1 = oddPrimeLeaf80Acc2 := rfl

private lemma oddPrimeLeaf80Entries0Part1_all :
    oddPrimeLeaf80Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf80Acc3 : TreeSummary :=
  ⟨5737, 5897, 23, ⟨72903302677418417, 8128⟩, ⟨12525683264266, 8128⟩, ⟨12527835845568, 8128⟩, ⟨1204157048549418679798090, 8112⟩, ⟨1204157048549418681299758, 8112⟩⟩

private lemma oddPrimeLeaf80Entries1Part0_fold :
    oddPrimeLeaf80Entries1Part0.foldl addEntrySummary oddPrimeLeaf80Acc2 = oddPrimeLeaf80Acc3 := rfl

private lemma oddPrimeLeaf80Entries1Part0_all :
    oddPrimeLeaf80Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf80Acc4 : TreeSummary :=
  ⟨5737, 5939, 27, ⟨85363169294946357, 8128⟩, ⟨14629344607746, 8128⟩, ⟨14631852422354, 8128⟩, ⟨1203343905793489392672898, 8112⟩, ⟨1203343905793489394434533, 8112⟩⟩

private lemma oddPrimeLeaf80Entries1Part1_fold :
    oddPrimeLeaf80Entries1Part1.foldl addEntrySummary oddPrimeLeaf80Acc3 = oddPrimeLeaf80Acc4 := rfl

private lemma oddPrimeLeaf80Entries1Part1_all :
    oddPrimeLeaf80Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf80Acc5 : TreeSummary :=
  ⟨5737, 6043, 35, ⟨109938918945145978, 8128⟩, ⟨18721401040949, 8128⟩, ⟨18724590344619, 8128⟩, ⟨1201741680097063609934799, 8112⟩, ⟨1201741680097063612215355, 8112⟩⟩

private lemma oddPrimeLeaf80Entries2Part0_fold :
    oddPrimeLeaf80Entries2Part0.foldl addEntrySummary oddPrimeLeaf80Acc4 = oddPrimeLeaf80Acc5 := rfl

private lemma oddPrimeLeaf80Entries2Part0_all :
    oddPrimeLeaf80Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf80Acc6 : TreeSummary :=
  ⟨5737, 6091, 42, ⟨131211074808388260, 8128⟩, ⟨22225179103851, 8128⟩, ⟨22228945620504, 8128⟩, ⟨1200356557291607283282782, 8112⟩, ⟨1200356557291607286016292, 8112⟩⟩

private lemma oddPrimeLeaf80Entries2Part1_fold :
    oddPrimeLeaf80Entries2Part1.foldl addEntrySummary oddPrimeLeaf80Acc5 = oddPrimeLeaf80Acc6 := rfl

private lemma oddPrimeLeaf80Entries2Part1_all :
    oddPrimeLeaf80Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf80Entries3_fold :
    oddPrimeLeaf80Entries3.foldl addEntrySummary oddPrimeLeaf80Acc6 = oddPrimeLeaf80Summary := rfl

private lemma oddPrimeLeaf80Entries3_all :
    oddPrimeLeaf80Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf80_summary : leafSummary oddPrimeLeaf80Entries = oddPrimeLeaf80Summary := by
  change oddPrimeLeaf80Entries.foldl addEntrySummary oddPrimeLeaf80Init = oddPrimeLeaf80Summary
  simp only [oddPrimeLeaf80Entries, oddPrimeLeaf80Entries0, oddPrimeLeaf80Entries1, oddPrimeLeaf80Entries2, List.foldl_append,
    oddPrimeLeaf80Entries0Part0_fold, oddPrimeLeaf80Entries0Part1_fold, oddPrimeLeaf80Entries1Part0_fold,
    oddPrimeLeaf80Entries1Part1_fold, oddPrimeLeaf80Entries2Part0_fold, oddPrimeLeaf80Entries2Part1_fold,
    oddPrimeLeaf80Entries3_fold]

private lemma oddPrimeLeaf80_all : oddPrimeLeaf80Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf80Entries, oddPrimeLeaf80Entries0, oddPrimeLeaf80Entries1, oddPrimeLeaf80Entries2, List.all_append,
    oddPrimeLeaf80Entries0Part0_all, oddPrimeLeaf80Entries0Part1_all, oddPrimeLeaf80Entries1Part0_all,
    oddPrimeLeaf80Entries1Part1_all, oddPrimeLeaf80Entries2Part0_all, oddPrimeLeaf80Entries2Part1_all,
    oddPrimeLeaf80Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf80_ne_nil : oddPrimeLeaf80Entries ≠ [] := by
  simp only [oddPrimeLeaf80Entries, oddPrimeLeaf80Entries0, oddPrimeLeaf80Entries1, oddPrimeLeaf80Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf80_strict :
    isStrictIncList (oddPrimeLeaf80Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf80Entries, oddPrimeLeaf80Entries0, oddPrimeLeaf80Entries1, oddPrimeLeaf80Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf80Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf80Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf80Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf80Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf80Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf80Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf80Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf80Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf80Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf80Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf80Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf80Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf80Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf80Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf80Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf80Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf80Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf80Entries1Part1.map (·.p) ++ (oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf80Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries1Part1.map (·.p) ++ (oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf80Entries1Part0.map (·.p) ++ (oddPrimeLeaf80Entries1Part1.map (·.p) ++ (oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf80Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries1Part0.map (·.p) ++ (oddPrimeLeaf80Entries1Part1.map (·.p) ++ (oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf80Entries0Part1.map (·.p) ++ (oddPrimeLeaf80Entries1Part0.map (·.p) ++ (oddPrimeLeaf80Entries1Part1.map (·.p) ++ (oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf80Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf80Entries0Part1.map (·.p) ++ (oddPrimeLeaf80Entries1Part0.map (·.p) ++ (oddPrimeLeaf80Entries1Part1.map (·.p) ++ (oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf80Entries0Part0.map (·.p) ++ (oddPrimeLeaf80Entries0Part1.map (·.p) ++ (oddPrimeLeaf80Entries1Part0.map (·.p) ++ (oddPrimeLeaf80Entries1Part1.map (·.p) ++ (oddPrimeLeaf80Entries2Part0.map (·.p) ++ (oddPrimeLeaf80Entries2Part1.map (·.p) ++ (oddPrimeLeaf80Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf80_ok : checkOddPrimeTree oddPrimeLeaf80 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf80Summary oddPrimeLeaf80Entries
    oddPrimeLeaf80_ne_nil oddPrimeLeaf80_summary oddPrimeLeaf80_all oddPrimeLeaf80_strict

def oddPrimeLeaf80PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk12Part3, PrimeTable.chunk12Part4, PrimeTable.chunk13Part0, PrimeTable.chunk13Part1]

lemma oddPrimeLeaf80_primes :
    (treeFlatten oddPrimeLeaf80).map (·.p) = oddPrimeLeaf80PrimeParts.flatten := by
  change oddPrimeLeaf80Entries.map (·.p) = oddPrimeLeaf80PrimeParts.flatten
  simp only [oddPrimeLeaf80Entries, oddPrimeLeaf80PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf80Entries0_map, oddPrimeLeaf80Entries1_map, oddPrimeLeaf80Entries2_map, oddPrimeLeaf80Entries3_map]

private lemma oddPrimeLeaf85Entries0_map :
    oddPrimeLeaf85Entries0.map (·.p) = PrimeTable.chunk13Part2 := rfl

private lemma oddPrimeLeaf85Entries1_map :
    oddPrimeLeaf85Entries1.map (·.p) = PrimeTable.chunk13Part3 := rfl

private lemma oddPrimeLeaf85Entries2_map :
    oddPrimeLeaf85Entries2.map (·.p) = PrimeTable.chunk13Part4 := rfl

private lemma oddPrimeLeaf85Entries3_map :
    oddPrimeLeaf85Entries3.map (·.p) = PrimeTable.chunk14Part0 := rfl

private def oddPrimeLeaf85Init : TreeSummary :=
  ⟨6133, 6133, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf85Acc1 : TreeSummary :=
  ⟨6133, 6203, 8, ⟨23921296952189246, 8128⟩, ⟨3877008235081, 8128⟩, ⟨3877636707902, 8128⟩, ⟨1207359002628803259985422, 8112⟩, ⟨1207359002628803260509124, 8112⟩⟩

private lemma oddPrimeLeaf85Entries0Part0_fold :
    oddPrimeLeaf85Entries0Part0.foldl addEntrySummary oddPrimeLeaf85Init = oddPrimeLeaf85Acc1 := rfl

private lemma oddPrimeLeaf85Entries0Part0_all :
    oddPrimeLeaf85Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf85Acc2 : TreeSummary :=
  ⟨6133, 6263, 15, ⟨44634870129181237, 8128⟩, ⟨7199215143086, 8128⟩, ⟨7200376548209, 8128⟩, ⟨1206003929501502195399522, 8112⟩, ⟨1206003929501502196380361, 8112⟩⟩

private lemma oddPrimeLeaf85Entries0Part1_fold :
    oddPrimeLeaf85Entries0Part1.foldl addEntrySummary oddPrimeLeaf85Acc1 = oddPrimeLeaf85Acc2 := rfl

private lemma oddPrimeLeaf85Entries0Part1_all :
    oddPrimeLeaf85Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf85Acc3 : TreeSummary :=
  ⟨6133, 6317, 23, ⟨68094855901018087, 8128⟩, ⟨10928108341446, 8128⟩, ⟨10929862541364, 8128⟩, ⟨1204471024949951027631604, 8112⟩, ⟨1204471024949951029133643, 8112⟩⟩

private lemma oddPrimeLeaf85Entries1Part0_fold :
    oddPrimeLeaf85Entries1Part0.foldl addEntrySummary oddPrimeLeaf85Acc2 = oddPrimeLeaf85Acc3 := rfl

private lemma oddPrimeLeaf85Entries1Part0_all :
    oddPrimeLeaf85Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf85Acc4 : TreeSummary :=
  ⟨6133, 6361, 30, ⟨88453760914848509, 8128⟩, ⟨14137514061435, 8128⟩, ⟨14139774278596, 8128⟩, ⟨1203142328922932572422295, 8112⟩, ⟨1203142328922932574379313, 8112⟩⟩

private lemma oddPrimeLeaf85Entries1Part1_fold :
    oddPrimeLeaf85Entries1Part1.foldl addEntrySummary oddPrimeLeaf85Acc3 = oddPrimeLeaf85Acc4 := rfl

private lemma oddPrimeLeaf85Entries1Part1_all :
    oddPrimeLeaf85Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf85Acc5 : TreeSummary :=
  ⟨6133, 6449, 38, ⟨111515312172981719, 8128⟩, ⟨17740871373271, 8128⟩, ⟨17743694711606, 8128⟩, ⟨1201639019865649283147529, 8112⟩, ⟨1201639019865649285623319, 8112⟩⟩

private lemma oddPrimeLeaf85Entries2Part0_fold :
    oddPrimeLeaf85Entries2Part0.foldl addEntrySummary oddPrimeLeaf85Acc4 = oddPrimeLeaf85Acc5 := rfl

private lemma oddPrimeLeaf85Entries2Part0_all :
    oddPrimeLeaf85Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf85Acc6 : TreeSummary :=
  ⟨6133, 6473, 41, ⟨120077512320261509, 8128⟩, ⟨19065406677880, 8128⟩, ⟨19068434948245, 8128⟩, ⟨1201081356031882980869955, 8112⟩, ⟨1201081356031882983539962, 8112⟩⟩

private lemma oddPrimeLeaf85Entries2Part1_fold :
    oddPrimeLeaf85Entries2Part1.foldl addEntrySummary oddPrimeLeaf85Acc5 = oddPrimeLeaf85Acc6 := rfl

private lemma oddPrimeLeaf85Entries2Part1_all :
    oddPrimeLeaf85Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf85Entries3_fold :
    oddPrimeLeaf85Entries3.foldl addEntrySummary oddPrimeLeaf85Acc6 = oddPrimeLeaf85Summary := rfl

private lemma oddPrimeLeaf85Entries3_all :
    oddPrimeLeaf85Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf85_summary : leafSummary oddPrimeLeaf85Entries = oddPrimeLeaf85Summary := by
  change oddPrimeLeaf85Entries.foldl addEntrySummary oddPrimeLeaf85Init = oddPrimeLeaf85Summary
  simp only [oddPrimeLeaf85Entries, oddPrimeLeaf85Entries0, oddPrimeLeaf85Entries1, oddPrimeLeaf85Entries2, List.foldl_append,
    oddPrimeLeaf85Entries0Part0_fold, oddPrimeLeaf85Entries0Part1_fold, oddPrimeLeaf85Entries1Part0_fold,
    oddPrimeLeaf85Entries1Part1_fold, oddPrimeLeaf85Entries2Part0_fold, oddPrimeLeaf85Entries2Part1_fold,
    oddPrimeLeaf85Entries3_fold]

private lemma oddPrimeLeaf85_all : oddPrimeLeaf85Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf85Entries, oddPrimeLeaf85Entries0, oddPrimeLeaf85Entries1, oddPrimeLeaf85Entries2, List.all_append,
    oddPrimeLeaf85Entries0Part0_all, oddPrimeLeaf85Entries0Part1_all, oddPrimeLeaf85Entries1Part0_all,
    oddPrimeLeaf85Entries1Part1_all, oddPrimeLeaf85Entries2Part0_all, oddPrimeLeaf85Entries2Part1_all,
    oddPrimeLeaf85Entries3_all, Bool.and_self]

private lemma oddPrimeLeaf85_ne_nil : oddPrimeLeaf85Entries ≠ [] := by
  simp only [oddPrimeLeaf85Entries, oddPrimeLeaf85Entries0, oddPrimeLeaf85Entries1, oddPrimeLeaf85Entries2, List.append_assoc]
  exact primeTreeAppendNeNilOfLeft (by decide)

private lemma oddPrimeLeaf85_strict :
    isStrictIncList (oddPrimeLeaf85Entries.map (·.p)) = true := by
  simp only [oddPrimeLeaf85Entries, oddPrimeLeaf85Entries0, oddPrimeLeaf85Entries1, oddPrimeLeaf85Entries2, List.map_append, List.append_assoc]
  have hPart0 : isStrictIncList (oddPrimeLeaf85Entries0Part0.map (·.p)) = true := by decide
  have hPart1 : isStrictIncList (oddPrimeLeaf85Entries0Part1.map (·.p)) = true := by decide
  have hPart2 : isStrictIncList (oddPrimeLeaf85Entries1Part0.map (·.p)) = true := by decide
  have hPart3 : isStrictIncList (oddPrimeLeaf85Entries1Part1.map (·.p)) = true := by decide
  have hPart4 : isStrictIncList (oddPrimeLeaf85Entries2Part0.map (·.p)) = true := by decide
  have hPart5 : isStrictIncList (oddPrimeLeaf85Entries2Part1.map (·.p)) = true := by decide
  have hPart6 : isStrictIncList (oddPrimeLeaf85Entries3.map (·.p)) = true := by decide
  have hAdjacent0 : ∀ leftValue ∈ oddPrimeLeaf85Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries0Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent1 : ∀ leftValue ∈ oddPrimeLeaf85Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries1Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent2 : ∀ leftValue ∈ oddPrimeLeaf85Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries1Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent3 : ∀ leftValue ∈ oddPrimeLeaf85Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries2Part0.map (·.p), leftValue < rightValue := by decide
  have hAdjacent4 : ∀ leftValue ∈ oddPrimeLeaf85Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries2Part1.map (·.p), leftValue < rightValue := by decide
  have hAdjacent5 : ∀ leftValue ∈ oddPrimeLeaf85Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries3.map (·.p), leftValue < rightValue := by decide
  have hTailStrict6 : isStrictIncList (oddPrimeLeaf85Entries3.map (·.p)) = true := hPart6
  have hTailCross5 : ∀ leftValue ∈ oddPrimeLeaf85Entries2Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries3.map (·.p), leftValue < rightValue := hAdjacent5
  have hTailStrict5 : isStrictIncList (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p))) = true := isStrictIncList_append_of_cross hPart5 hPart6 hAdjacent5
  have hTailCross4 : ∀ leftValue ∈ oddPrimeLeaf85Entries2Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p)), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent4 hTailCross5 (by decide)
  have hTailStrict4 : isStrictIncList (oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p)))) = true := isStrictIncList_append_of_cross hPart4 hTailStrict5 hTailCross4
  have hTailCross3 : ∀ leftValue ∈ oddPrimeLeaf85Entries1Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent3 hTailCross4 (by decide)
  have hTailStrict3 : isStrictIncList (oddPrimeLeaf85Entries1Part1.map (·.p) ++ (oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p))))) = true := isStrictIncList_append_of_cross hPart3 hTailStrict4 hTailCross3
  have hTailCross2 : ∀ leftValue ∈ oddPrimeLeaf85Entries1Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries1Part1.map (·.p) ++ (oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p)))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent2 hTailCross3 (by decide)
  have hTailStrict2 : isStrictIncList (oddPrimeLeaf85Entries1Part0.map (·.p) ++ (oddPrimeLeaf85Entries1Part1.map (·.p) ++ (oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p)))))) = true := isStrictIncList_append_of_cross hPart2 hTailStrict3 hTailCross2
  have hTailCross1 : ∀ leftValue ∈ oddPrimeLeaf85Entries0Part1.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries1Part0.map (·.p) ++ (oddPrimeLeaf85Entries1Part1.map (·.p) ++ (oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent1 hTailCross2 (by decide)
  have hTailStrict1 : isStrictIncList (oddPrimeLeaf85Entries0Part1.map (·.p) ++ (oddPrimeLeaf85Entries1Part0.map (·.p) ++ (oddPrimeLeaf85Entries1Part1.map (·.p) ++ (oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p))))))) = true := isStrictIncList_append_of_cross hPart1 hTailStrict2 hTailCross1
  have hTailCross0 : ∀ leftValue ∈ oddPrimeLeaf85Entries0Part0.map (·.p), ∀ rightValue ∈ oddPrimeLeaf85Entries0Part1.map (·.p) ++ (oddPrimeLeaf85Entries1Part0.map (·.p) ++ (oddPrimeLeaf85Entries1Part1.map (·.p) ++ (oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p)))))), leftValue < rightValue := forall_lt_append_right_of_trans hAdjacent0 hTailCross1 (by decide)
  have hTailStrict0 : isStrictIncList (oddPrimeLeaf85Entries0Part0.map (·.p) ++ (oddPrimeLeaf85Entries0Part1.map (·.p) ++ (oddPrimeLeaf85Entries1Part0.map (·.p) ++ (oddPrimeLeaf85Entries1Part1.map (·.p) ++ (oddPrimeLeaf85Entries2Part0.map (·.p) ++ (oddPrimeLeaf85Entries2Part1.map (·.p) ++ (oddPrimeLeaf85Entries3.map (·.p)))))))) = true := isStrictIncList_append_of_cross hPart0 hTailStrict1 hTailCross0
  exact hTailStrict0

lemma oddPrimeLeaf85_ok : checkOddPrimeTree oddPrimeLeaf85 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf85Summary oddPrimeLeaf85Entries
    oddPrimeLeaf85_ne_nil oddPrimeLeaf85_summary oddPrimeLeaf85_all oddPrimeLeaf85_strict

def oddPrimeLeaf85PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk13Part2, PrimeTable.chunk13Part3, PrimeTable.chunk13Part4, PrimeTable.chunk14Part0]

lemma oddPrimeLeaf85_primes :
    (treeFlatten oddPrimeLeaf85).map (·.p) = oddPrimeLeaf85PrimeParts.flatten := by
  change oddPrimeLeaf85Entries.map (·.p) = oddPrimeLeaf85PrimeParts.flatten
  simp only [oddPrimeLeaf85Entries, oddPrimeLeaf85PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf85Entries0_map, oddPrimeLeaf85Entries1_map, oddPrimeLeaf85Entries2_map, oddPrimeLeaf85Entries3_map]

lemma oddPrimeNode80To85_ok : checkOddPrimeTree oddPrimeNode80To85 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode80To85Summary oddPrimeLeaf80 oddPrimeLeaf85
    (by decide) rfl oddPrimeLeaf80_ok oddPrimeLeaf85_ok

def oddPrimeNode80To85PrimeParts : List (List ℕ) :=
  oddPrimeLeaf80PrimeParts ++ oddPrimeLeaf85PrimeParts

lemma oddPrimeNode80To85_primes :
    (treeFlatten oddPrimeNode80To85).map (·.p) = oddPrimeNode80To85PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode80To85Summary oddPrimeLeaf80 oddPrimeLeaf85
    oddPrimeLeaf80PrimeParts oddPrimeLeaf85PrimeParts
    oddPrimeLeaf80_primes oddPrimeLeaf85_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
