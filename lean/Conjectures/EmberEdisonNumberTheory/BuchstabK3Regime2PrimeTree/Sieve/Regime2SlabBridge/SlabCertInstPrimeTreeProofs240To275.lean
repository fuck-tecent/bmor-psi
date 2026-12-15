import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData240To275

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf240Entries0_map :
    oddPrimeLeaf240Entries0.map (·.p) = PrimeTable.chunk37Part1 := rfl

private lemma oddPrimeLeaf240Entries1_map :
    oddPrimeLeaf240Entries1.map (·.p) = PrimeTable.chunk37Part2 := rfl

private lemma oddPrimeLeaf240Entries2_map :
    oddPrimeLeaf240Entries2.map (·.p) = PrimeTable.chunk37Part3 := rfl

private lemma oddPrimeLeaf240Entries3_map :
    oddPrimeLeaf240Entries3.map (·.p) = PrimeTable.chunk37Part4 := rfl

private def oddPrimeLeaf240Init : TreeSummary :=
  ⟨19661, 19661, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf240Acc1 : TreeSummary :=
  ⟨19661, 19727, 8, ⟨7492497303487635, 8128⟩, ⟨380383671545, 8128⟩, ⟨380402984096, 8128⟩, ⟨1208434878557703512489042, 8112⟩, ⟨1208434878557703513013151, 8112⟩⟩

private lemma oddPrimeLeaf240Entries0Part0_fold :
    oddPrimeLeaf240Entries0Part0.foldl addEntrySummary oddPrimeLeaf240Init = oddPrimeLeaf240Acc1 := rfl

private lemma oddPrimeLeaf240Entries0Part0_all :
    oddPrimeLeaf240Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf240Acc2 : TreeSummary :=
  ⟨19661, 19793, 15, ⟨14026901736880346, 8128⟩, ⟨711036763451, 8128⟩, ⟨711072808527, 8128⟩, ⟨1208006878715584801019954, 8112⟩, ⟨1208006878715584802002311, 8112⟩⟩

private lemma oddPrimeLeaf240Entries0Part1_fold :
    oddPrimeLeaf240Entries0Part1.foldl addEntrySummary oddPrimeLeaf240Acc1 = oddPrimeLeaf240Acc2 := rfl

private lemma oddPrimeLeaf240Entries0Part1_all :
    oddPrimeLeaf240Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf240Acc3 : TreeSummary :=
  ⟨19661, 19867, 23, ⟨21466520576709413, 8128⟩, ⟨1086070483227, 8128⟩, ⟨1086125434859, 8128⟩, ⟨1207519772420389182515058, 8112⟩, ⟨1207519772420389184020730, 8112⟩⟩

private lemma oddPrimeLeaf240Entries1Part0_fold :
    oddPrimeLeaf240Entries1Part0.foldl addEntrySummary oddPrimeLeaf240Acc2 = oddPrimeLeaf240Acc3 := rfl

private lemma oddPrimeLeaf240Entries1Part0_all :
    oddPrimeLeaf240Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf240Acc4 : TreeSummary :=
  ⟨19661, 19949, 30, ⟨27949840061199214, 8128⟩, ⟨1411574047326, 8128⟩, ⟨1411645342130, 8128⟩, ⟨1207095439685997215899145, 8112⟩, ⟨1207095439685997217862375, 8112⟩⟩

private lemma oddPrimeLeaf240Entries1Part1_fold :
    oddPrimeLeaf240Entries1Part1.foldl addEntrySummary oddPrimeLeaf240Acc3 = oddPrimeLeaf240Acc4 := rfl

private lemma oddPrimeLeaf240Entries1Part1_all :
    oddPrimeLeaf240Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf240Acc5 : TreeSummary :=
  ⟨19661, 20011, 38, ⟨35335004657101746, 8128⟩, ⟨1781137662226, 8128⟩, ⟨1781227451428, 8128⟩, ⟨1206612262969075259462153, 8112⟩, ⟨1206612262969075261947917, 8112⟩⟩

private lemma oddPrimeLeaf240Entries2Part0_fold :
    oddPrimeLeaf240Entries2Part0.foldl addEntrySummary oddPrimeLeaf240Acc4 = oddPrimeLeaf240Acc5 := rfl

private lemma oddPrimeLeaf240Entries2Part0_all :
    oddPrimeLeaf240Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf240Acc6 : TreeSummary :=
  ⟨19661, 20071, 45, ⟨41777656813727252, 8128⟩, ⟨2102570541975, 8128⟩, ⟨2102676368725, 8128⟩, ⟨1206190908416074493513814, 8112⟩, ⟨1206190908416074496456454, 8112⟩⟩

private lemma oddPrimeLeaf240Entries2Part1_fold :
    oddPrimeLeaf240Entries2Part1.foldl addEntrySummary oddPrimeLeaf240Acc5 = oddPrimeLeaf240Acc6 := rfl

private lemma oddPrimeLeaf240Entries2Part1_all :
    oddPrimeLeaf240Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf240Entries3_fold :
    oddPrimeLeaf240Entries3.foldl addEntrySummary oddPrimeLeaf240Acc6 = oddPrimeLeaf240Summary := rfl

private lemma oddPrimeLeaf240Entries3_all :
    oddPrimeLeaf240Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf240_summary : leafSummary oddPrimeLeaf240Entries = oddPrimeLeaf240Summary := by
  change oddPrimeLeaf240Entries.foldl addEntrySummary oddPrimeLeaf240Init = oddPrimeLeaf240Summary
  simp only [oddPrimeLeaf240Entries, oddPrimeLeaf240Entries0, oddPrimeLeaf240Entries1, oddPrimeLeaf240Entries2, List.foldl_append,
    oddPrimeLeaf240Entries0Part0_fold, oddPrimeLeaf240Entries0Part1_fold, oddPrimeLeaf240Entries1Part0_fold,
    oddPrimeLeaf240Entries1Part1_fold, oddPrimeLeaf240Entries2Part0_fold, oddPrimeLeaf240Entries2Part1_fold,
    oddPrimeLeaf240Entries3_fold]

private lemma oddPrimeLeaf240_all : oddPrimeLeaf240Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf240Entries, oddPrimeLeaf240Entries0, oddPrimeLeaf240Entries1, oddPrimeLeaf240Entries2, List.all_append,
    oddPrimeLeaf240Entries0Part0_all, oddPrimeLeaf240Entries0Part1_all, oddPrimeLeaf240Entries1Part0_all,
    oddPrimeLeaf240Entries1Part1_all, oddPrimeLeaf240Entries2Part0_all, oddPrimeLeaf240Entries2Part1_all,
    oddPrimeLeaf240Entries3_all, Bool.and_self]

lemma oddPrimeLeaf240_ok : checkOddPrimeTree oddPrimeLeaf240 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf240Summary oddPrimeLeaf240Entries
    (by decide) oddPrimeLeaf240_summary oddPrimeLeaf240_all (by decide)

def oddPrimeLeaf240PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk37Part1, PrimeTable.chunk37Part2, PrimeTable.chunk37Part3, PrimeTable.chunk37Part4]

lemma oddPrimeLeaf240_primes :
    (treeFlatten oddPrimeLeaf240).map (·.p) = oddPrimeLeaf240PrimeParts.flatten := by
  change oddPrimeLeaf240Entries.map (·.p) = oddPrimeLeaf240PrimeParts.flatten
  simp only [oddPrimeLeaf240Entries, oddPrimeLeaf240PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf240Entries0_map, oddPrimeLeaf240Entries1_map, oddPrimeLeaf240Entries2_map, oddPrimeLeaf240Entries3_map]

private lemma oddPrimeLeaf245Entries0_map :
    oddPrimeLeaf245Entries0.map (·.p) = PrimeTable.chunk37Part5 := rfl

private lemma oddPrimeLeaf245Entries1_map :
    oddPrimeLeaf245Entries1.map (·.p) = PrimeTable.chunk38Part0 := rfl

private lemma oddPrimeLeaf245Entries2_map :
    oddPrimeLeaf245Entries2.map (·.p) = PrimeTable.chunk38Part1 := rfl

private lemma oddPrimeLeaf245Entries3_map :
    oddPrimeLeaf245Entries3.map (·.p) = PrimeTable.chunk38Part2 := rfl

private def oddPrimeLeaf245Init : TreeSummary :=
  ⟨20101, 20101, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf245Acc1 : TreeSummary :=
  ⟨20101, 20147, 8, ⟨7334146982023254, 8128⟩, ⟨364475364369, 8128⟩, ⟨364493478127, 8128⟩, ⟨1208445252555706122974690, 8112⟩, ⟨1208445252555706123498803, 8112⟩⟩

private lemma oddPrimeLeaf245Entries0Part0_fold :
    oddPrimeLeaf245Entries0Part0.foldl addEntrySummary oddPrimeLeaf245Init = oddPrimeLeaf245Acc1 := rfl

private lemma oddPrimeLeaf245Entries0Part0_all :
    oddPrimeLeaf245Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf245Acc2 : TreeSummary :=
  ⟨20101, 20149, 9, ⟨8249709026579019, 8128⟩, ⟨409914941746, 8128⟩, ⟨409935310794, 8128⟩, ⟨1208385274133403377976275, 8112⟩, ⟨1208385274133403378565873, 8112⟩⟩

private lemma oddPrimeLeaf245Entries0Part1_fold :
    oddPrimeLeaf245Entries0Part1.foldl addEntrySummary oddPrimeLeaf245Acc1 = oddPrimeLeaf245Acc2 := rfl

private lemma oddPrimeLeaf245Entries0Part1_all :
    oddPrimeLeaf245Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf245Acc3 : TreeSummary :=
  ⟨20101, 20233, 17, ⟨15556718874402154, 8128⟩, ⟨771698556376, 8128⟩, ⟨771736838919, 8128⟩, ⟨1207906698996649082401270, 8112⟩, ⟨1207906698996649083514516, 8112⟩⟩

private lemma oddPrimeLeaf245Entries1Part0_fold :
    oddPrimeLeaf245Entries1Part0.foldl addEntrySummary oddPrimeLeaf245Acc2 = oddPrimeLeaf245Acc3 := rfl

private lemma oddPrimeLeaf245Entries1Part0_all :
    oddPrimeLeaf245Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf245Acc4 : TreeSummary :=
  ⟨20101, 20327, 24, ⟨21921887708067623, 8128⟩, ⟨1085446945429, 8128⟩, ⟨1085500693874, 8128⟩, ⟨1207489964577434831198479, 8112⟩, ⟨1207489964577434832769577, 8112⟩⟩

private lemma oddPrimeLeaf245Entries1Part1_fold :
    oddPrimeLeaf245Entries1Part1.foldl addEntrySummary oddPrimeLeaf245Acc3 = oddPrimeLeaf245Acc4 := rfl

private lemma oddPrimeLeaf245Entries1Part1_all :
    oddPrimeLeaf245Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf245Acc5 : TreeSummary :=
  ⟨20101, 20389, 32, ⟨29171902278104462, 8128⟩, ⟨1441608460537, 8128⟩, ⟨1441679706512, 8128⟩, ⟨1207015473541979849386661, 8112⟩, ⟨1207015473541979851480635, 8112⟩⟩

private lemma oddPrimeLeaf245Entries2Part0_fold :
    oddPrimeLeaf245Entries2Part0.foldl addEntrySummary oddPrimeLeaf245Acc4 = oddPrimeLeaf245Acc5 := rfl

private lemma oddPrimeLeaf245Entries2Part0_all :
    oddPrimeLeaf245Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf245Acc6 : TreeSummary :=
  ⟨20101, 20443, 39, ⟨35496446613910917, 8128⟩, ⟨1751364525259, 8128⟩, ⟨1751450942856, 8128⟩, ⟨1206601703976870233872110, 8112⟩, ⟨1206601703976870236423265, 8112⟩⟩

private lemma oddPrimeLeaf245Entries2Part1_fold :
    oddPrimeLeaf245Entries2Part1.foldl addEntrySummary oddPrimeLeaf245Acc5 = oddPrimeLeaf245Acc6 := rfl

private lemma oddPrimeLeaf245Entries2Part1_all :
    oddPrimeLeaf245Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf245Entries3_fold :
    oddPrimeLeaf245Entries3.foldl addEntrySummary oddPrimeLeaf245Acc6 = oddPrimeLeaf245Summary := rfl

private lemma oddPrimeLeaf245Entries3_all :
    oddPrimeLeaf245Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf245_summary : leafSummary oddPrimeLeaf245Entries = oddPrimeLeaf245Summary := by
  change oddPrimeLeaf245Entries.foldl addEntrySummary oddPrimeLeaf245Init = oddPrimeLeaf245Summary
  simp only [oddPrimeLeaf245Entries, oddPrimeLeaf245Entries0, oddPrimeLeaf245Entries1, oddPrimeLeaf245Entries2, List.foldl_append,
    oddPrimeLeaf245Entries0Part0_fold, oddPrimeLeaf245Entries0Part1_fold, oddPrimeLeaf245Entries1Part0_fold,
    oddPrimeLeaf245Entries1Part1_fold, oddPrimeLeaf245Entries2Part0_fold, oddPrimeLeaf245Entries2Part1_fold,
    oddPrimeLeaf245Entries3_fold]

private lemma oddPrimeLeaf245_all : oddPrimeLeaf245Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf245Entries, oddPrimeLeaf245Entries0, oddPrimeLeaf245Entries1, oddPrimeLeaf245Entries2, List.all_append,
    oddPrimeLeaf245Entries0Part0_all, oddPrimeLeaf245Entries0Part1_all, oddPrimeLeaf245Entries1Part0_all,
    oddPrimeLeaf245Entries1Part1_all, oddPrimeLeaf245Entries2Part0_all, oddPrimeLeaf245Entries2Part1_all,
    oddPrimeLeaf245Entries3_all, Bool.and_self]

lemma oddPrimeLeaf245_ok : checkOddPrimeTree oddPrimeLeaf245 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf245Summary oddPrimeLeaf245Entries
    (by decide) oddPrimeLeaf245_summary oddPrimeLeaf245_all (by decide)

def oddPrimeLeaf245PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk37Part5, PrimeTable.chunk38Part0, PrimeTable.chunk38Part1, PrimeTable.chunk38Part2]

lemma oddPrimeLeaf245_primes :
    (treeFlatten oddPrimeLeaf245).map (·.p) = oddPrimeLeaf245PrimeParts.flatten := by
  change oddPrimeLeaf245Entries.map (·.p) = oddPrimeLeaf245PrimeParts.flatten
  simp only [oddPrimeLeaf245Entries, oddPrimeLeaf245PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf245Entries0_map, oddPrimeLeaf245Entries1_map, oddPrimeLeaf245Entries2_map, oddPrimeLeaf245Entries3_map]

lemma oddPrimeNode240To245_ok : checkOddPrimeTree oddPrimeNode240To245 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode240To245Summary oddPrimeLeaf240 oddPrimeLeaf245
    (by decide) rfl oddPrimeLeaf240_ok oddPrimeLeaf245_ok

def oddPrimeNode240To245PrimeParts : List (List ℕ) :=
  oddPrimeLeaf240PrimeParts ++ oddPrimeLeaf245PrimeParts

lemma oddPrimeNode240To245_primes :
    (treeFlatten oddPrimeNode240To245).map (·.p) = oddPrimeNode240To245PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode240To245Summary oddPrimeLeaf240 oddPrimeLeaf245
    oddPrimeLeaf240PrimeParts oddPrimeLeaf245PrimeParts
    oddPrimeLeaf240_primes oddPrimeLeaf245_primes

private lemma oddPrimeLeaf250Entries0_map :
    oddPrimeLeaf250Entries0.map (·.p) = PrimeTable.chunk38Part3 := rfl

private lemma oddPrimeLeaf250Entries1_map :
    oddPrimeLeaf250Entries1.map (·.p) = PrimeTable.chunk38Part4 := rfl

private lemma oddPrimeLeaf250Entries2_map :
    oddPrimeLeaf250Entries2.map (·.p) = PrimeTable.chunk39Part0 := rfl

private lemma oddPrimeLeaf250Entries3_map :
    oddPrimeLeaf250Entries3.map (·.p) = PrimeTable.chunk39Part1 := rfl

private def oddPrimeLeaf250Init : TreeSummary :=
  ⟨20543, 20543, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf250Acc1 : TreeSummary :=
  ⟨20543, 20627, 8, ⟨7171283830400501, 8128⟩, ⟨348468821836, 8128⟩, ⟨348485755581, 8128⟩, ⟨1208455922283827576451418, 8112⟩, ⟨1208455922283827576975534, 8112⟩⟩

private lemma oddPrimeLeaf250Entries0Part0_fold :
    oddPrimeLeaf250Entries0Part0.foldl addEntrySummary oddPrimeLeaf250Init = oddPrimeLeaf250Acc1 := rfl

private lemma oddPrimeLeaf250Entries0Part0_all :
    oddPrimeLeaf250Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf250Acc2 : TreeSummary :=
  ⟨20543, 20717, 15, ⟨13416479732717510, 8128⟩, ⟨650501681132, 8128⟩, ⟨650533222653, 8128⟩, ⟨1208046855567155236588907, 8112⟩, ⟨1208046855567155237571292, 8112⟩⟩

private lemma oddPrimeLeaf250Entries0Part1_fold :
    oddPrimeLeaf250Entries0Part1.foldl addEntrySummary oddPrimeLeaf250Acc1 = oddPrimeLeaf250Acc2 := rfl

private lemma oddPrimeLeaf250Entries0Part1_all :
    oddPrimeLeaf250Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf250Acc3 : TreeSummary :=
  ⟨20543, 20771, 23, ⟨20530023892033187, 8128⟩, ⟨993381282844, 8128⟩, ⟨993429352294, 8128⟩, ⟨1207581079875855183825324, 8112⟩, ⟨1207581079875855185331068, 8112⟩⟩

private lemma oddPrimeLeaf250Entries1_fold :
    oddPrimeLeaf250Entries1.foldl addEntrySummary oddPrimeLeaf250Acc2 = oddPrimeLeaf250Acc3 := rfl

private lemma oddPrimeLeaf250Entries1_all :
    oddPrimeLeaf250Entries1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf250Acc4 : TreeSummary :=
  ⟨20543, 20879, 31, ⟨27615240326951857, 8128⟩, ⟨1333536463084, 8128⟩, ⟨1333600863929, 8128⟩, ⟨1207117337565752348714091, 8112⟩, ⟨1207117337565752350742793, 8112⟩⟩

private lemma oddPrimeLeaf250Entries2Part0_fold :
    oddPrimeLeaf250Entries2Part0.foldl addEntrySummary oddPrimeLeaf250Acc3 = oddPrimeLeaf250Acc4 := rfl

private lemma oddPrimeLeaf250Entries2Part0_all :
    oddPrimeLeaf250Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf250Acc5 : TreeSummary :=
  ⟨20543, 20939, 38, ⟨33790709729275114, 8128⟩, ⟨1628862492674, 8128⟩, ⟨1628941017417, 8128⟩, ⟨1206713285408426013828616, 8112⟩, ⟨1206713285408426016314580, 8112⟩⟩

private lemma oddPrimeLeaf250Entries2Part1_fold :
    oddPrimeLeaf250Entries2Part1.foldl addEntrySummary oddPrimeLeaf250Acc4 = oddPrimeLeaf250Acc5 := rfl

private lemma oddPrimeLeaf250Entries2Part1_all :
    oddPrimeLeaf250Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf250Entries3_fold :
    oddPrimeLeaf250Entries3.foldl addEntrySummary oddPrimeLeaf250Acc5 = oddPrimeLeaf250Summary := rfl

private lemma oddPrimeLeaf250Entries3_all :
    oddPrimeLeaf250Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf250_summary : leafSummary oddPrimeLeaf250Entries = oddPrimeLeaf250Summary := by
  change oddPrimeLeaf250Entries.foldl addEntrySummary oddPrimeLeaf250Init = oddPrimeLeaf250Summary
  simp only [oddPrimeLeaf250Entries, oddPrimeLeaf250Entries0, oddPrimeLeaf250Entries2, List.foldl_append,
    oddPrimeLeaf250Entries0Part0_fold, oddPrimeLeaf250Entries0Part1_fold, oddPrimeLeaf250Entries1_fold,
    oddPrimeLeaf250Entries2Part0_fold, oddPrimeLeaf250Entries2Part1_fold, oddPrimeLeaf250Entries3_fold]

private lemma oddPrimeLeaf250_all : oddPrimeLeaf250Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf250Entries, oddPrimeLeaf250Entries0, oddPrimeLeaf250Entries2, List.all_append,
    oddPrimeLeaf250Entries0Part0_all, oddPrimeLeaf250Entries0Part1_all, oddPrimeLeaf250Entries1_all,
    oddPrimeLeaf250Entries2Part0_all, oddPrimeLeaf250Entries2Part1_all, oddPrimeLeaf250Entries3_all, Bool.and_self]

lemma oddPrimeLeaf250_ok : checkOddPrimeTree oddPrimeLeaf250 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf250Summary oddPrimeLeaf250Entries
    (by decide) oddPrimeLeaf250_summary oddPrimeLeaf250_all (by decide)

def oddPrimeLeaf250PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk38Part3, PrimeTable.chunk38Part4, PrimeTable.chunk39Part0, PrimeTable.chunk39Part1]

lemma oddPrimeLeaf250_primes :
    (treeFlatten oddPrimeLeaf250).map (·.p) = oddPrimeLeaf250PrimeParts.flatten := by
  change oddPrimeLeaf250Entries.map (·.p) = oddPrimeLeaf250PrimeParts.flatten
  simp only [oddPrimeLeaf250Entries, oddPrimeLeaf250PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf250Entries0_map, oddPrimeLeaf250Entries1_map, oddPrimeLeaf250Entries2_map, oddPrimeLeaf250Entries3_map]

private lemma oddPrimeLeaf255Entries0_map :
    oddPrimeLeaf255Entries0.map (·.p) = PrimeTable.chunk39Part2 := rfl

private lemma oddPrimeLeaf255Entries1_map :
    oddPrimeLeaf255Entries1.map (·.p) = PrimeTable.chunk39Part3 := rfl

private lemma oddPrimeLeaf255Entries2_map :
    oddPrimeLeaf255Entries2.map (·.p) = PrimeTable.chunk39Part4 := rfl

private lemma oddPrimeLeaf255Entries3_map :
    oddPrimeLeaf255Entries3.map (·.p) = PrimeTable.chunk40Part0 := rfl

private def oddPrimeLeaf255Init : TreeSummary :=
  ⟨21017, 21017, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf255Acc1 : TreeSummary :=
  ⟨21017, 21089, 8, ⟨7012397917990686, 8128⟩, ⟨333198756401, 8128⟩, ⟨333214589336, 8128⟩, ⟨1208466331528718745878330, 8112⟩, ⟨1208466331528718746402450, 8112⟩⟩

private lemma oddPrimeLeaf255Entries0Part0_fold :
    oddPrimeLeaf255Entries0Part0.foldl addEntrySummary oddPrimeLeaf255Init = oddPrimeLeaf255Acc1 := rfl

private lemma oddPrimeLeaf255Entries0Part0_all :
    oddPrimeLeaf255Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf255Acc2 : TreeSummary :=
  ⟨21017, 21157, 15, ⟨13123487533331567, 8128⟩, ⟨622399480761, 8128⟩, ⟨622429000470, 8128⟩, ⟨1208066044215914711496067, 8112⟩, ⟨1208066044215914712478468, 8112⟩⟩

private lemma oddPrimeLeaf255Entries0Part1_fold :
    oddPrimeLeaf255Entries0Part1.foldl addEntrySummary oddPrimeLeaf255Acc1 = oddPrimeLeaf255Acc2 := rfl

private lemma oddPrimeLeaf255Entries0Part1_all :
    oddPrimeLeaf255Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf255Acc3 : TreeSummary :=
  ⟨21017, 21221, 23, ⟨20088388542640602, 8128⟩, ⟨951099718176, 8128⟩, ⟨951144751247, 8128⟩, ⟨1207609992425785209271412, 8112⟩, ⟨1207609992425785210777192, 8112⟩⟩

private lemma oddPrimeLeaf255Entries1Part0_fold :
    oddPrimeLeaf255Entries1Part0.foldl addEntrySummary oddPrimeLeaf255Acc2 = oddPrimeLeaf255Acc3 := rfl

private lemma oddPrimeLeaf255Entries1Part0_all :
    oddPrimeLeaf255Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf255Acc4 : TreeSummary :=
  ⟨21017, 21317, 30, ⟨26157794040314915, 8128⟩, ⟨1236368999750, 8128⟩, ⟨1236427441475, 8128⟩, ⟨1207212716827961282640228, 8112⟩, ⟨1207212716827961284603643, 8112⟩⟩

private lemma oddPrimeLeaf255Entries1Part1_fold :
    oddPrimeLeaf255Entries1Part1.foldl addEntrySummary oddPrimeLeaf255Acc3 = oddPrimeLeaf255Acc4 := rfl

private lemma oddPrimeLeaf255Entries1Part1_all :
    oddPrimeLeaf255Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf255Acc5 : TreeSummary :=
  ⟨21017, 21383, 37, ⟨32205429575658194, 8128⟩, ⟨1519595388857, 8128⟩, ⟨1519667095445, 8128⟩, ⟨1206816996218079404642761, 8112⟩, ⟨1206816996218079407063513, 8112⟩⟩

private lemma oddPrimeLeaf255Entries2_fold :
    oddPrimeLeaf255Entries2.foldl addEntrySummary oddPrimeLeaf255Acc4 = oddPrimeLeaf255Acc5 := rfl

private lemma oddPrimeLeaf255Entries2_all :
    oddPrimeLeaf255Entries2.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf255Acc6 : TreeSummary :=
  ⟨21017, 21481, 45, ⟨39093858976835665, 8128⟩, ⟨1841117886986, 8128⟩, ⟨1841204601606, 8128⟩, ⟨1206366417208243357533102, 8112⟩, ⟨1206366417208243360476161, 8112⟩⟩

private lemma oddPrimeLeaf255Entries3Part0_fold :
    oddPrimeLeaf255Entries3Part0.foldl addEntrySummary oddPrimeLeaf255Acc5 = oddPrimeLeaf255Acc6 := rfl

private lemma oddPrimeLeaf255Entries3Part0_all :
    oddPrimeLeaf255Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf255Entries3Part1_fold :
    oddPrimeLeaf255Entries3Part1.foldl addEntrySummary oddPrimeLeaf255Acc6 = oddPrimeLeaf255Summary := rfl

private lemma oddPrimeLeaf255Entries3Part1_all :
    oddPrimeLeaf255Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf255_summary : leafSummary oddPrimeLeaf255Entries = oddPrimeLeaf255Summary := by
  change oddPrimeLeaf255Entries.foldl addEntrySummary oddPrimeLeaf255Init = oddPrimeLeaf255Summary
  simp only [oddPrimeLeaf255Entries, oddPrimeLeaf255Entries0, oddPrimeLeaf255Entries1, oddPrimeLeaf255Entries3, List.foldl_append,
    oddPrimeLeaf255Entries0Part0_fold, oddPrimeLeaf255Entries0Part1_fold, oddPrimeLeaf255Entries1Part0_fold,
    oddPrimeLeaf255Entries1Part1_fold, oddPrimeLeaf255Entries2_fold, oddPrimeLeaf255Entries3Part0_fold,
    oddPrimeLeaf255Entries3Part1_fold]

private lemma oddPrimeLeaf255_all : oddPrimeLeaf255Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf255Entries, oddPrimeLeaf255Entries0, oddPrimeLeaf255Entries1, oddPrimeLeaf255Entries3, List.all_append,
    oddPrimeLeaf255Entries0Part0_all, oddPrimeLeaf255Entries0Part1_all, oddPrimeLeaf255Entries1Part0_all,
    oddPrimeLeaf255Entries1Part1_all, oddPrimeLeaf255Entries2_all, oddPrimeLeaf255Entries3Part0_all,
    oddPrimeLeaf255Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf255_ok : checkOddPrimeTree oddPrimeLeaf255 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf255Summary oddPrimeLeaf255Entries
    (by decide) oddPrimeLeaf255_summary oddPrimeLeaf255_all (by decide)

def oddPrimeLeaf255PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk39Part2, PrimeTable.chunk39Part3, PrimeTable.chunk39Part4, PrimeTable.chunk40Part0]

lemma oddPrimeLeaf255_primes :
    (treeFlatten oddPrimeLeaf255).map (·.p) = oddPrimeLeaf255PrimeParts.flatten := by
  change oddPrimeLeaf255Entries.map (·.p) = oddPrimeLeaf255PrimeParts.flatten
  simp only [oddPrimeLeaf255Entries, oddPrimeLeaf255PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf255Entries0_map, oddPrimeLeaf255Entries1_map, oddPrimeLeaf255Entries2_map, oddPrimeLeaf255Entries3_map]

lemma oddPrimeNode250To255_ok : checkOddPrimeTree oddPrimeNode250To255 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode250To255Summary oddPrimeLeaf250 oddPrimeLeaf255
    (by decide) rfl oddPrimeLeaf250_ok oddPrimeLeaf255_ok

def oddPrimeNode250To255PrimeParts : List (List ℕ) :=
  oddPrimeLeaf250PrimeParts ++ oddPrimeLeaf255PrimeParts

lemma oddPrimeNode250To255_primes :
    (treeFlatten oddPrimeNode250To255).map (·.p) = oddPrimeNode250To255PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode250To255Summary oddPrimeLeaf250 oddPrimeLeaf255
    oddPrimeLeaf250PrimeParts oddPrimeLeaf255PrimeParts
    oddPrimeLeaf250_primes oddPrimeLeaf255_primes

lemma oddPrimeNode240To255_ok : checkOddPrimeTree oddPrimeNode240To255 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode240To255Summary oddPrimeNode240To245 oddPrimeNode250To255
    (by decide) rfl oddPrimeNode240To245_ok oddPrimeNode250To255_ok

def oddPrimeNode240To255PrimeParts : List (List ℕ) :=
  oddPrimeNode240To245PrimeParts ++ oddPrimeNode250To255PrimeParts

lemma oddPrimeNode240To255_primes :
    (treeFlatten oddPrimeNode240To255).map (·.p) = oddPrimeNode240To255PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode240To255Summary oddPrimeNode240To245 oddPrimeNode250To255
    oddPrimeNode240To245PrimeParts oddPrimeNode250To255PrimeParts
    oddPrimeNode240To245_primes oddPrimeNode250To255_primes

private lemma oddPrimeLeaf260Entries0_map :
    oddPrimeLeaf260Entries0.map (·.p) = PrimeTable.chunk40Part1 := rfl

private lemma oddPrimeLeaf260Entries1_map :
    oddPrimeLeaf260Entries1.map (·.p) = PrimeTable.chunk40Part2 := rfl

private lemma oddPrimeLeaf260Entries2_map :
    oddPrimeLeaf260Entries2.map (·.p) = PrimeTable.chunk40Part3 := rfl

private lemma oddPrimeLeaf260Entries3_map :
    oddPrimeLeaf260Entries3.map (·.p) = PrimeTable.chunk40Part4 := rfl

private def oddPrimeLeaf260Init : TreeSummary :=
  ⟨21491, 21491, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf260Acc1 : TreeSummary :=
  ⟨21491, 21529, 8, ⟨6861195021531166, 8128⟩, ⟨318984664907, 8128⟩, ⟨318999495558, 8128⟩, ⟨1208476237501688597609319, 8112⟩, ⟨1208476237501688598133443, 8112⟩⟩

private lemma oddPrimeLeaf260Entries0Part0_fold :
    oddPrimeLeaf260Entries0Part0.foldl addEntrySummary oddPrimeLeaf260Init = oddPrimeLeaf260Acc1 := rfl

private lemma oddPrimeLeaf260Entries0Part0_all :
    oddPrimeLeaf260Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf260Acc2 : TreeSummary :=
  ⟨21491, 21589, 15, ⟨12847464297889386, 8128⟩, ⟨596492172919, 8128⟩, ⟨596519868680, 8128⟩, ⟨1208084121793320899867816, 8112⟩, ⟨1208084121793320900850231, 8112⟩⟩

private lemma oddPrimeLeaf260Entries0Part1_fold :
    oddPrimeLeaf260Entries0Part1.foldl addEntrySummary oddPrimeLeaf260Acc1 = oddPrimeLeaf260Acc2 := rfl

private lemma oddPrimeLeaf260Entries0Part1_all :
    oddPrimeLeaf260Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf260Acc3 : TreeSummary :=
  ⟨21491, 21661, 23, ⟨19672095121804503, 8128⟩, ⟨912086362487, 8128⟩, ⟨912128653090, 8128⟩, ⟨1207637246521417903307058, 8112⟩, ⟨1207637246521417904812871, 8112⟩⟩

private lemma oddPrimeLeaf260Entries1Part0_fold :
    oddPrimeLeaf260Entries1Part0.foldl addEntrySummary oddPrimeLeaf260Acc2 = oddPrimeLeaf260Acc3 := rfl

private lemma oddPrimeLeaf260Entries1Part0_all :
    oddPrimeLeaf260Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf260Acc4 : TreeSummary :=
  ⟨21491, 21739, 30, ⟨25620080647567759, 8128⟩, ⟨1186056086311, 8128⟩, ⟨1186110996810, 8128⟩, ⟨1207247908636219488443425, 8112⟩, ⟨1207247908636219490406898, 8112⟩⟩

private lemma oddPrimeLeaf260Entries1Part1_fold :
    oddPrimeLeaf260Entries1Part1.foldl addEntrySummary oddPrimeLeaf260Acc3 = oddPrimeLeaf260Acc4 := rfl

private lemma oddPrimeLeaf260Entries1Part1_all :
    oddPrimeLeaf260Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf260Acc5 : TreeSummary :=
  ⟨21491, 21817, 38, ⟨32395517816240886, 8128⟩, ⟨1497116996867, 8128⟩, ⟨1497186188870, 8128⟩, ⟨1206804561125436308808984, 8112⟩, ⟨1206804561125436311295135, 8112⟩⟩

private lemma oddPrimeLeaf260Entries2Part0_fold :
    oddPrimeLeaf260Entries2Part0.foldl addEntrySummary oddPrimeLeaf260Acc4 = oddPrimeLeaf260Acc5 := rfl

private lemma oddPrimeLeaf260Entries2Part0_all :
    oddPrimeLeaf260Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf260Acc6 : TreeSummary :=
  ⟨21491, 21871, 45, ⟨38305696634528802, 8128⟩, ⟨1767614853077, 8128⟩, ⟨1767696425836, 8128⟩, ⟨1206417964366527769860324, 8112⟩, ⟨1206417964366527772803506, 8112⟩⟩

private lemma oddPrimeLeaf260Entries2Part1_fold :
    oddPrimeLeaf260Entries2Part1.foldl addEntrySummary oddPrimeLeaf260Acc5 = oddPrimeLeaf260Acc6 := rfl

private lemma oddPrimeLeaf260Entries2Part1_all :
    oddPrimeLeaf260Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf260Entries3_fold :
    oddPrimeLeaf260Entries3.foldl addEntrySummary oddPrimeLeaf260Acc6 = oddPrimeLeaf260Summary := rfl

private lemma oddPrimeLeaf260Entries3_all :
    oddPrimeLeaf260Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf260_summary : leafSummary oddPrimeLeaf260Entries = oddPrimeLeaf260Summary := by
  change oddPrimeLeaf260Entries.foldl addEntrySummary oddPrimeLeaf260Init = oddPrimeLeaf260Summary
  simp only [oddPrimeLeaf260Entries, oddPrimeLeaf260Entries0, oddPrimeLeaf260Entries1, oddPrimeLeaf260Entries2, List.foldl_append,
    oddPrimeLeaf260Entries0Part0_fold, oddPrimeLeaf260Entries0Part1_fold, oddPrimeLeaf260Entries1Part0_fold,
    oddPrimeLeaf260Entries1Part1_fold, oddPrimeLeaf260Entries2Part0_fold, oddPrimeLeaf260Entries2Part1_fold,
    oddPrimeLeaf260Entries3_fold]

private lemma oddPrimeLeaf260_all : oddPrimeLeaf260Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf260Entries, oddPrimeLeaf260Entries0, oddPrimeLeaf260Entries1, oddPrimeLeaf260Entries2, List.all_append,
    oddPrimeLeaf260Entries0Part0_all, oddPrimeLeaf260Entries0Part1_all, oddPrimeLeaf260Entries1Part0_all,
    oddPrimeLeaf260Entries1Part1_all, oddPrimeLeaf260Entries2Part0_all, oddPrimeLeaf260Entries2Part1_all,
    oddPrimeLeaf260Entries3_all, Bool.and_self]

lemma oddPrimeLeaf260_ok : checkOddPrimeTree oddPrimeLeaf260 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf260Summary oddPrimeLeaf260Entries
    (by decide) oddPrimeLeaf260_summary oddPrimeLeaf260_all (by decide)

def oddPrimeLeaf260PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk40Part1, PrimeTable.chunk40Part2, PrimeTable.chunk40Part3, PrimeTable.chunk40Part4]

lemma oddPrimeLeaf260_primes :
    (treeFlatten oddPrimeLeaf260).map (·.p) = oddPrimeLeaf260PrimeParts.flatten := by
  change oddPrimeLeaf260Entries.map (·.p) = oddPrimeLeaf260PrimeParts.flatten
  simp only [oddPrimeLeaf260Entries, oddPrimeLeaf260PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf260Entries0_map, oddPrimeLeaf260Entries1_map, oddPrimeLeaf260Entries2_map, oddPrimeLeaf260Entries3_map]

private lemma oddPrimeLeaf265Entries0_map :
    oddPrimeLeaf265Entries0.map (·.p) = PrimeTable.chunk40Part5 := rfl

private lemma oddPrimeLeaf265Entries1_map :
    oddPrimeLeaf265Entries1.map (·.p) = PrimeTable.chunk41Part0 := rfl

private lemma oddPrimeLeaf265Entries2_map :
    oddPrimeLeaf265Entries2.map (·.p) = PrimeTable.chunk41Part1 := rfl

private lemma oddPrimeLeaf265Entries3_map :
    oddPrimeLeaf265Entries3.map (·.p) = PrimeTable.chunk41Part2 := rfl

private def oddPrimeLeaf265Init : TreeSummary :=
  ⟨21893, 21893, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf265Acc1 : TreeSummary :=
  ⟨21893, 21943, 5, ⟨4207438540106464, 8128⟩, ⟨191922692122, 8128⟩, ⟨191931447099, 8128⟩, ⟨1208650106078133893126783, 8112⟩, ⟨1208650106078133893454409, 8112⟩⟩

private lemma oddPrimeLeaf265Entries0_fold :
    oddPrimeLeaf265Entries0.foldl addEntrySummary oddPrimeLeaf265Init = oddPrimeLeaf265Acc1 := rfl

private lemma oddPrimeLeaf265Entries0_all :
    oddPrimeLeaf265Entries0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf265Acc2 : TreeSummary :=
  ⟨21893, 22031, 13, ⟨10915657340816364, 8128⟩, ⟨496842360017, 8128⟩, ⟨496864975652, 8128⟩, ⟨1208210646436981004527785, 8112⟩, ⟨1208210646436981005379301, 8112⟩⟩

private lemma oddPrimeLeaf265Entries1Part0_fold :
    oddPrimeLeaf265Entries1Part0.foldl addEntrySummary oddPrimeLeaf265Acc1 = oddPrimeLeaf265Acc2 := rfl

private lemma oddPrimeLeaf265Entries1Part0_all :
    oddPrimeLeaf265Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf265Acc3 : TreeSummary :=
  ⟨21893, 22079, 20, ⟨16769797119335716, 8128⟩, ⟨762235034551, 8128⟩, ⟨762269682098, 8128⟩, ⟨1207827268641055459830368, 8112⟩, ⟨1207827268641055461139977, 8112⟩⟩

private lemma oddPrimeLeaf265Entries1Part1_fold :
    oddPrimeLeaf265Entries1Part1.foldl addEntrySummary oddPrimeLeaf265Acc2 = oddPrimeLeaf265Acc3 := rfl

private lemma oddPrimeLeaf265Entries1Part1_all :
    oddPrimeLeaf265Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf265Acc4 : TreeSummary :=
  ⟨21893, 22147, 28, ⟨23442525187901858, 8128⟩, ⟨1063936767858, 8128⟩, ⟨1063985057217, 8128⟩, ⟨1207390431249514758679298, 8112⟩, ⟨1207390431249514760512088, 8112⟩⟩

private lemma oddPrimeLeaf265Entries2Part0_fold :
    oddPrimeLeaf265Entries2Part0.foldl addEntrySummary oddPrimeLeaf265Acc3 = oddPrimeLeaf265Acc4 := rfl

private lemma oddPrimeLeaf265Entries2Part0_all :
    oddPrimeLeaf265Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf265Acc5 : TreeSummary :=
  ⟨21893, 22229, 35, ⟨29264918444505998, 8128⟩, ⟨1326459117272, 8128⟩, ⟨1326519243890, 8128⟩, ⟨1207009391050442412169678, 8112⟩, ⟨1207009391050442414459944, 8112⟩⟩

private lemma oddPrimeLeaf265Entries2Part1_fold :
    oddPrimeLeaf265Entries2Part1.foldl addEntrySummary oddPrimeLeaf265Acc4 = oddPrimeLeaf265Acc5 := rfl

private lemma oddPrimeLeaf265Entries2Part1_all :
    oddPrimeLeaf265Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf265Acc6 : TreeSummary :=
  ⟨21893, 22291, 43, ⟨35891055113086140, 8128⟩, ⟨1623962369239, 8128⟩, ⟨1624035853895, 8128⟩, ⟨1206575897074591717569724, 8112⟩, ⟨1206575897074591720382467, 8112⟩⟩

private lemma oddPrimeLeaf265Entries3Part0_fold :
    oddPrimeLeaf265Entries3Part0.foldl addEntrySummary oddPrimeLeaf265Acc5 = oddPrimeLeaf265Acc6 := rfl

private lemma oddPrimeLeaf265Entries3Part0_all :
    oddPrimeLeaf265Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf265Entries3Part1_fold :
    oddPrimeLeaf265Entries3Part1.foldl addEntrySummary oddPrimeLeaf265Acc6 = oddPrimeLeaf265Summary := rfl

private lemma oddPrimeLeaf265Entries3Part1_all :
    oddPrimeLeaf265Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf265_summary : leafSummary oddPrimeLeaf265Entries = oddPrimeLeaf265Summary := by
  change oddPrimeLeaf265Entries.foldl addEntrySummary oddPrimeLeaf265Init = oddPrimeLeaf265Summary
  simp only [oddPrimeLeaf265Entries, oddPrimeLeaf265Entries1, oddPrimeLeaf265Entries2, oddPrimeLeaf265Entries3, List.foldl_append,
    oddPrimeLeaf265Entries0_fold, oddPrimeLeaf265Entries1Part0_fold, oddPrimeLeaf265Entries1Part1_fold,
    oddPrimeLeaf265Entries2Part0_fold, oddPrimeLeaf265Entries2Part1_fold, oddPrimeLeaf265Entries3Part0_fold,
    oddPrimeLeaf265Entries3Part1_fold]

private lemma oddPrimeLeaf265_all : oddPrimeLeaf265Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf265Entries, oddPrimeLeaf265Entries1, oddPrimeLeaf265Entries2, oddPrimeLeaf265Entries3, List.all_append,
    oddPrimeLeaf265Entries0_all, oddPrimeLeaf265Entries1Part0_all, oddPrimeLeaf265Entries1Part1_all,
    oddPrimeLeaf265Entries2Part0_all, oddPrimeLeaf265Entries2Part1_all, oddPrimeLeaf265Entries3Part0_all,
    oddPrimeLeaf265Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf265_ok : checkOddPrimeTree oddPrimeLeaf265 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf265Summary oddPrimeLeaf265Entries
    (by decide) oddPrimeLeaf265_summary oddPrimeLeaf265_all (by decide)

def oddPrimeLeaf265PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk40Part5, PrimeTable.chunk41Part0, PrimeTable.chunk41Part1, PrimeTable.chunk41Part2]

lemma oddPrimeLeaf265_primes :
    (treeFlatten oddPrimeLeaf265).map (·.p) = oddPrimeLeaf265PrimeParts.flatten := by
  change oddPrimeLeaf265Entries.map (·.p) = oddPrimeLeaf265PrimeParts.flatten
  simp only [oddPrimeLeaf265Entries, oddPrimeLeaf265PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf265Entries0_map, oddPrimeLeaf265Entries1_map, oddPrimeLeaf265Entries2_map, oddPrimeLeaf265Entries3_map]

lemma oddPrimeNode260To265_ok : checkOddPrimeTree oddPrimeNode260To265 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode260To265Summary oddPrimeLeaf260 oddPrimeLeaf265
    (by decide) rfl oddPrimeLeaf260_ok oddPrimeLeaf265_ok

def oddPrimeNode260To265PrimeParts : List (List ℕ) :=
  oddPrimeLeaf260PrimeParts ++ oddPrimeLeaf265PrimeParts

lemma oddPrimeNode260To265_primes :
    (treeFlatten oddPrimeNode260To265).map (·.p) = oddPrimeNode260To265PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode260To265Summary oddPrimeLeaf260 oddPrimeLeaf265
    oddPrimeLeaf260PrimeParts oddPrimeLeaf265PrimeParts
    oddPrimeLeaf260_primes oddPrimeLeaf265_primes

private lemma oddPrimeLeaf270Entries0_map :
    oddPrimeLeaf270Entries0.map (·.p) = PrimeTable.chunk41Part3 := rfl

private lemma oddPrimeLeaf270Entries1_map :
    oddPrimeLeaf270Entries1.map (·.p) = PrimeTable.chunk41Part4 := rfl

private lemma oddPrimeLeaf270Entries2_map :
    oddPrimeLeaf270Entries2.map (·.p) = PrimeTable.chunk42Part0 := rfl

private lemma oddPrimeLeaf270Entries3_map :
    oddPrimeLeaf270Entries3.map (·.p) = PrimeTable.chunk42Part1 := rfl

private def oddPrimeLeaf270Init : TreeSummary :=
  ⟨22349, 22349, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf270Acc1 : TreeSummary :=
  ⟨22349, 22433, 8, ⟨6592251122567216, 8128⟩, ⟨294468543934, 8128⟩, ⟨294481698122, 8128⟩, ⟨1208493857385965511920376, 8112⟩, ⟨1208493857385965512444508, 8112⟩⟩

private lemma oddPrimeLeaf270Entries0Part0_fold :
    oddPrimeLeaf270Entries0Part0.foldl addEntrySummary oddPrimeLeaf270Init = oddPrimeLeaf270Acc1 := rfl

private lemma oddPrimeLeaf270Entries0Part0_all :
    oddPrimeLeaf270Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf270Acc2 : TreeSummary :=
  ⟨22349, 22501, 15, ⟨12339708939548406, 8128⟩, ⟨550276970319, 8128⟩, ⟨550301510570, 8128⟩, ⟨1208117376851551320469522, 8112⟩, ⟨1208117376851551321451964, 8112⟩⟩

private lemma oddPrimeLeaf270Entries0Part1_fold :
    oddPrimeLeaf270Entries0Part1.foldl addEntrySummary oddPrimeLeaf270Acc1 = oddPrimeLeaf270Acc2 := rfl

private lemma oddPrimeLeaf270Entries0Part1_all :
    oddPrimeLeaf270Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf270Acc3 : TreeSummary :=
  ⟨22349, 22543, 19, ⟨15614691726045079, 8128⟩, ⟨695628361124, 8128⟩, ⟨695659352698, 8128⟩, ⟨1207902905387570963326591, 8112⟩, ⟨1207902905387570964570797, 8112⟩⟩

private lemma oddPrimeLeaf270Entries1_fold :
    oddPrimeLeaf270Entries1.foldl addEntrySummary oddPrimeLeaf270Acc2 = oddPrimeLeaf270Acc3 := rfl

private lemma oddPrimeLeaf270Entries1_all :
    oddPrimeLeaf270Entries1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf270Acc4 : TreeSummary :=
  ⟨22349, 22637, 27, ⟨22146619710232136, 8128⟩, ⟨984732706272, 8128⟩, ⟨984776494246, 8128⟩, ⟨1207475257419993287814066, 8112⟩, ⟨1207475257419993289581523, 8112⟩⟩

private lemma oddPrimeLeaf270Entries2Part0_fold :
    oddPrimeLeaf270Entries2Part0.foldl addEntrySummary oddPrimeLeaf270Acc3 = oddPrimeLeaf270Acc4 := rfl

private lemma oddPrimeLeaf270Entries2Part0_all :
    oddPrimeLeaf270Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf270Acc5 : TreeSummary :=
  ⟨22349, 22697, 34, ⟨27843581011215318, 8128⟩, ⟨1236065991010, 8128⟩, ⟨1236120867570, 8128⟩, ⟨1207102398698828174236503, 8112⟩, ⟨1207102398698828176461503, 8112⟩⟩

private lemma oddPrimeLeaf270Entries2Part1_fold :
    oddPrimeLeaf270Entries2Part1.foldl addEntrySummary oddPrimeLeaf270Acc4 = oddPrimeLeaf270Acc5 := rfl

private lemma oddPrimeLeaf270Entries2Part1_all :
    oddPrimeLeaf270Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf270Acc6 : TreeSummary :=
  ⟨22349, 22751, 42, ⟨34337630565972359, 8128⟩, ⟨1521826757057, 8128⟩, ⟨1521894208647, 8128⟩, ⟨1206677512034896134181533, 8112⟩, ⟨1206677512034896136929093, 8112⟩⟩

private lemma oddPrimeLeaf270Entries3Part0_fold :
    oddPrimeLeaf270Entries3Part0.foldl addEntrySummary oddPrimeLeaf270Acc5 = oddPrimeLeaf270Acc6 := rfl

private lemma oddPrimeLeaf270Entries3Part0_all :
    oddPrimeLeaf270Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf270Entries3Part1_fold :
    oddPrimeLeaf270Entries3Part1.foldl addEntrySummary oddPrimeLeaf270Acc6 = oddPrimeLeaf270Summary := rfl

private lemma oddPrimeLeaf270Entries3Part1_all :
    oddPrimeLeaf270Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf270_summary : leafSummary oddPrimeLeaf270Entries = oddPrimeLeaf270Summary := by
  change oddPrimeLeaf270Entries.foldl addEntrySummary oddPrimeLeaf270Init = oddPrimeLeaf270Summary
  simp only [oddPrimeLeaf270Entries, oddPrimeLeaf270Entries0, oddPrimeLeaf270Entries2, oddPrimeLeaf270Entries3, List.foldl_append,
    oddPrimeLeaf270Entries0Part0_fold, oddPrimeLeaf270Entries0Part1_fold, oddPrimeLeaf270Entries1_fold,
    oddPrimeLeaf270Entries2Part0_fold, oddPrimeLeaf270Entries2Part1_fold, oddPrimeLeaf270Entries3Part0_fold,
    oddPrimeLeaf270Entries3Part1_fold]

private lemma oddPrimeLeaf270_all : oddPrimeLeaf270Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf270Entries, oddPrimeLeaf270Entries0, oddPrimeLeaf270Entries2, oddPrimeLeaf270Entries3, List.all_append,
    oddPrimeLeaf270Entries0Part0_all, oddPrimeLeaf270Entries0Part1_all, oddPrimeLeaf270Entries1_all,
    oddPrimeLeaf270Entries2Part0_all, oddPrimeLeaf270Entries2Part1_all, oddPrimeLeaf270Entries3Part0_all,
    oddPrimeLeaf270Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf270_ok : checkOddPrimeTree oddPrimeLeaf270 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf270Summary oddPrimeLeaf270Entries
    (by decide) oddPrimeLeaf270_summary oddPrimeLeaf270_all (by decide)

def oddPrimeLeaf270PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk41Part3, PrimeTable.chunk41Part4, PrimeTable.chunk42Part0, PrimeTable.chunk42Part1]

lemma oddPrimeLeaf270_primes :
    (treeFlatten oddPrimeLeaf270).map (·.p) = oddPrimeLeaf270PrimeParts.flatten := by
  change oddPrimeLeaf270Entries.map (·.p) = oddPrimeLeaf270PrimeParts.flatten
  simp only [oddPrimeLeaf270Entries, oddPrimeLeaf270PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf270Entries0_map, oddPrimeLeaf270Entries1_map, oddPrimeLeaf270Entries2_map, oddPrimeLeaf270Entries3_map]

private lemma oddPrimeLeaf275Entries0_map :
    oddPrimeLeaf275Entries0.map (·.p) = PrimeTable.chunk42Part2 := rfl

private lemma oddPrimeLeaf275Entries1_map :
    oddPrimeLeaf275Entries1.map (·.p) = PrimeTable.chunk42Part3 := rfl

private lemma oddPrimeLeaf275Entries2_map :
    oddPrimeLeaf275Entries2.map (·.p) = PrimeTable.chunk42Part4 := rfl

private lemma oddPrimeLeaf275Entries3_map :
    oddPrimeLeaf275Entries3.map (·.p) = PrimeTable.chunk43Part0 := rfl

private def oddPrimeLeaf275Init : TreeSummary :=
  ⟨22807, 22807, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf275Acc1 : TreeSummary :=
  ⟨22807, 22877, 8, ⟨6460225033776090, 8128⟩, ⟨282792022974, 8128⟩, ⟨282804402563, 8128⟩, ⟨1208502507169579702057889, 8112⟩, ⟨1208502507169579702582023, 8112⟩⟩

private lemma oddPrimeLeaf275Entries0Part0_fold :
    oddPrimeLeaf275Entries0Part0.foldl addEntrySummary oddPrimeLeaf275Init = oddPrimeLeaf275Acc1 := rfl

private lemma oddPrimeLeaf275Entries0Part0_all :
    oddPrimeLeaf275Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf275Acc2 : TreeSummary :=
  ⟨22807, 22963, 15, ⟨12091034711197528, 8128⟩, ⟨528322510580, 8128⟩, ⟨528345596960, 8128⟩, ⟨1208133663896227618972364, 8112⟩, ⟨1208133663896227619954814, 8112⟩⟩

private lemma oddPrimeLeaf275Entries0Part1_fold :
    oddPrimeLeaf275Entries0Part1.foldl addEntrySummary oddPrimeLeaf275Acc1 = oddPrimeLeaf275Acc2 := rfl

private lemma oddPrimeLeaf275Entries0Part1_all :
    oddPrimeLeaf275Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf275Acc3 : TreeSummary :=
  ⟨22807, 23029, 23, ⟨18504996684807885, 8128⟩, ⟨807078646664, 8128⟩, ⟨807113848550, 8128⟩, ⟨1207713657813366009325716, 8112⟩, ⟨1207713657813366010831617, 8112⟩⟩

private lemma oddPrimeLeaf275Entries1Part0_fold :
    oddPrimeLeaf275Entries1Part0.foldl addEntrySummary oddPrimeLeaf275Acc2 = oddPrimeLeaf275Acc3 := rfl

private lemma oddPrimeLeaf275Entries1Part0_all :
    oddPrimeLeaf275Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf275Acc4 : TreeSummary :=
  ⟨22807, 23071, 30, ⟨24106143403560085, 8128⟩, ⟨1050028918989, 8128⟩, ⟨1050074659327, 8128⟩, ⟨1207346996838008222251893, 8112⟩, ⟨1207346996838008224215517, 8112⟩⟩

private lemma oddPrimeLeaf275Entries1Part1_fold :
    oddPrimeLeaf275Entries1Part1.foldl addEntrySummary oddPrimeLeaf275Acc3 = oddPrimeLeaf275Acc4 := rfl

private lemma oddPrimeLeaf275Entries1Part1_all :
    oddPrimeLeaf275Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf275Acc5 : TreeSummary :=
  ⟨22807, 23099, 33, ⟨26503069860341117, 8128⟩, ⟨1153841425390, 8128⟩, ⟨1153891662113, 8128⟩, ⟨1207190123809014272805208, 8112⟩, ⟨1207190123809014274964915, 8112⟩⟩

private lemma oddPrimeLeaf275Entries2_fold :
    oddPrimeLeaf275Entries2.foldl addEntrySummary oddPrimeLeaf275Acc4 = oddPrimeLeaf275Acc5 := rfl

private lemma oddPrimeLeaf275Entries2_all :
    oddPrimeLeaf275Entries2.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf275Acc6 : TreeSummary :=
  ⟨22807, 23197, 41, ⟨32875422930070952, 8128⟩, ⟨1428992837614, 8128⟩, ⟨1429054955610, 8128⟩, ⟨1206773167887031183795571, 8112⟩, ⟨1206773167887031186477917, 8112⟩⟩

private lemma oddPrimeLeaf275Entries3Part0_fold :
    oddPrimeLeaf275Entries3Part0.foldl addEntrySummary oddPrimeLeaf275Acc5 = oddPrimeLeaf275Acc6 := rfl

private lemma oddPrimeLeaf275Entries3Part0_all :
    oddPrimeLeaf275Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf275Entries3Part1_fold :
    oddPrimeLeaf275Entries3Part1.foldl addEntrySummary oddPrimeLeaf275Acc6 = oddPrimeLeaf275Summary := rfl

private lemma oddPrimeLeaf275Entries3Part1_all :
    oddPrimeLeaf275Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf275_summary : leafSummary oddPrimeLeaf275Entries = oddPrimeLeaf275Summary := by
  change oddPrimeLeaf275Entries.foldl addEntrySummary oddPrimeLeaf275Init = oddPrimeLeaf275Summary
  simp only [oddPrimeLeaf275Entries, oddPrimeLeaf275Entries0, oddPrimeLeaf275Entries1, oddPrimeLeaf275Entries3, List.foldl_append,
    oddPrimeLeaf275Entries0Part0_fold, oddPrimeLeaf275Entries0Part1_fold, oddPrimeLeaf275Entries1Part0_fold,
    oddPrimeLeaf275Entries1Part1_fold, oddPrimeLeaf275Entries2_fold, oddPrimeLeaf275Entries3Part0_fold,
    oddPrimeLeaf275Entries3Part1_fold]

private lemma oddPrimeLeaf275_all : oddPrimeLeaf275Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf275Entries, oddPrimeLeaf275Entries0, oddPrimeLeaf275Entries1, oddPrimeLeaf275Entries3, List.all_append,
    oddPrimeLeaf275Entries0Part0_all, oddPrimeLeaf275Entries0Part1_all, oddPrimeLeaf275Entries1Part0_all,
    oddPrimeLeaf275Entries1Part1_all, oddPrimeLeaf275Entries2_all, oddPrimeLeaf275Entries3Part0_all,
    oddPrimeLeaf275Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf275_ok : checkOddPrimeTree oddPrimeLeaf275 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf275Summary oddPrimeLeaf275Entries
    (by decide) oddPrimeLeaf275_summary oddPrimeLeaf275_all (by decide)

def oddPrimeLeaf275PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk42Part2, PrimeTable.chunk42Part3, PrimeTable.chunk42Part4, PrimeTable.chunk43Part0]

lemma oddPrimeLeaf275_primes :
    (treeFlatten oddPrimeLeaf275).map (·.p) = oddPrimeLeaf275PrimeParts.flatten := by
  change oddPrimeLeaf275Entries.map (·.p) = oddPrimeLeaf275PrimeParts.flatten
  simp only [oddPrimeLeaf275Entries, oddPrimeLeaf275PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf275Entries0_map, oddPrimeLeaf275Entries1_map, oddPrimeLeaf275Entries2_map, oddPrimeLeaf275Entries3_map]

lemma oddPrimeNode270To275_ok : checkOddPrimeTree oddPrimeNode270To275 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode270To275Summary oddPrimeLeaf270 oddPrimeLeaf275
    (by decide) rfl oddPrimeLeaf270_ok oddPrimeLeaf275_ok

def oddPrimeNode270To275PrimeParts : List (List ℕ) :=
  oddPrimeLeaf270PrimeParts ++ oddPrimeLeaf275PrimeParts

lemma oddPrimeNode270To275_primes :
    (treeFlatten oddPrimeNode270To275).map (·.p) = oddPrimeNode270To275PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode270To275Summary oddPrimeLeaf270 oddPrimeLeaf275
    oddPrimeLeaf270PrimeParts oddPrimeLeaf275PrimeParts
    oddPrimeLeaf270_primes oddPrimeLeaf275_primes

lemma oddPrimeNode260To275_ok : checkOddPrimeTree oddPrimeNode260To275 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode260To275Summary oddPrimeNode260To265 oddPrimeNode270To275
    (by decide) rfl oddPrimeNode260To265_ok oddPrimeNode270To275_ok

def oddPrimeNode260To275PrimeParts : List (List ℕ) :=
  oddPrimeNode260To265PrimeParts ++ oddPrimeNode270To275PrimeParts

lemma oddPrimeNode260To275_primes :
    (treeFlatten oddPrimeNode260To275).map (·.p) = oddPrimeNode260To275PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode260To275Summary oddPrimeNode260To265 oddPrimeNode270To275
    oddPrimeNode260To265PrimeParts oddPrimeNode270To275PrimeParts
    oddPrimeNode260To265_primes oddPrimeNode270To275_primes

lemma oddPrimeNode240To275_ok : checkOddPrimeTree oddPrimeNode240To275 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode240To275Summary oddPrimeNode240To255 oddPrimeNode260To275
    (by decide) rfl oddPrimeNode240To255_ok oddPrimeNode260To275_ok

def oddPrimeNode240To275PrimeParts : List (List ℕ) :=
  oddPrimeNode240To255PrimeParts ++ oddPrimeNode260To275PrimeParts

lemma oddPrimeNode240To275_primes :
    (treeFlatten oddPrimeNode240To275).map (·.p) = oddPrimeNode240To275PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode240To275Summary oddPrimeNode240To255 oddPrimeNode260To275
    oddPrimeNode240To255PrimeParts oddPrimeNode260To275PrimeParts
    oddPrimeNode240To255_primes oddPrimeNode260To275_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
