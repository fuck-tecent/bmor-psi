import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData200To235

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf200Entries0_map :
    oddPrimeLeaf200Entries0.map (·.p) = PrimeTable.chunk30Part5 := rfl

private lemma oddPrimeLeaf200Entries1_map :
    oddPrimeLeaf200Entries1.map (·.p) = PrimeTable.chunk31Part0 := rfl

private lemma oddPrimeLeaf200Entries2_map :
    oddPrimeLeaf200Entries2.map (·.p) = PrimeTable.chunk31Part1 := rfl

private lemma oddPrimeLeaf200Entries3_map :
    oddPrimeLeaf200Entries3.map (·.p) = PrimeTable.chunk31Part2 := rfl

private def oddPrimeLeaf200Init : TreeSummary :=
  ⟨15937, 15937, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf200Acc1 : TreeSummary :=
  ⟨15937, 15971, 3, ⟨3468594893549396, 8128⟩, ⟨217389869697, 8128⟩, ⟨217403495201, 8128⟩, ⟨1208698516027126659191430, 8112⟩, ⟨1208698516027126659388016, 8112⟩⟩

private lemma oddPrimeLeaf200Entries0_fold :
    oddPrimeLeaf200Entries0.foldl addEntrySummary oddPrimeLeaf200Init = oddPrimeLeaf200Acc1 := rfl

private lemma oddPrimeLeaf200Entries0_all :
    oddPrimeLeaf200Entries0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf200Acc2 : TreeSummary :=
  ⟨15937, 16063, 11, ⟨12679196902297863, 8128⟩, ⟨792221993731, 8128⟩, ⟨792271496799, 8128⟩, ⟨1208095135327367174617832, 8112⟩, ⟨1208095135327367175338287, 8112⟩⟩

private lemma oddPrimeLeaf200Entries1Part0_fold :
    oddPrimeLeaf200Entries1Part0.foldl addEntrySummary oddPrimeLeaf200Acc1 = oddPrimeLeaf200Acc2 := rfl

private lemma oddPrimeLeaf200Entries1Part0_all :
    oddPrimeLeaf200Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf200Acc3 : TreeSummary :=
  ⟨15937, 16103, 18, ⟨20708074767602162, 8128⟩, ⟨1291411251503, 8128⟩, ⟨1291491793228, 8128⟩, ⟨1207569414412904451526842, 8112⟩, ⟨1207569414412904452705254, 8112⟩⟩

private lemma oddPrimeLeaf200Entries1Part1_fold :
    oddPrimeLeaf200Entries1Part1.foldl addEntrySummary oddPrimeLeaf200Acc2 = oddPrimeLeaf200Acc3 := rfl

private lemma oddPrimeLeaf200Entries1Part1_all :
    oddPrimeLeaf200Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf200Acc4 : TreeSummary :=
  ⟨15937, 16193, 26, ⟨29841430615000899, 8128⟩, ⟨1856641927926, 8128⟩, ⟨1856757452043, 8128⟩, ⟨1206971651884061813371077, 8112⟩, ⟨1206971651884061815072386, 8112⟩⟩

private lemma oddPrimeLeaf200Entries2Part0_fold :
    oddPrimeLeaf200Entries2Part0.foldl addEntrySummary oddPrimeLeaf200Acc3 = oddPrimeLeaf200Acc4 := rfl

private lemma oddPrimeLeaf200Entries2Part0_all :
    oddPrimeLeaf200Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf200Acc5 : TreeSummary :=
  ⟨15937, 16267, 33, ⟨37793881124323708, 8128⟩, ⟨2346373279747, 8128⟩, ⟨2346518964608, 8128⟩, ⟨1206451418660850886273064, 8112⟩, ⟨1206451418660850888431487, 8112⟩⟩

private lemma oddPrimeLeaf200Entries2Part1_fold :
    oddPrimeLeaf200Entries2Part1.foldl addEntrySummary oddPrimeLeaf200Acc4 = oddPrimeLeaf200Acc5 := rfl

private lemma oddPrimeLeaf200Entries2Part1_all :
    oddPrimeLeaf200Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf200Acc6 : TreeSummary :=
  ⟨15937, 16363, 41, ⟨46831585632744426, 8128⟩, ⟨2899827036286, 8128⟩, ⟨2900006615902, 8128⟩, ⟨1205860462634635142486259, 8112⟩, ⟨1205860462634635145166624, 8112⟩⟩

private lemma oddPrimeLeaf200Entries3Part0_fold :
    oddPrimeLeaf200Entries3Part0.foldl addEntrySummary oddPrimeLeaf200Acc5 = oddPrimeLeaf200Acc6 := rfl

private lemma oddPrimeLeaf200Entries3Part0_all :
    oddPrimeLeaf200Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf200Entries3Part1_fold :
    oddPrimeLeaf200Entries3Part1.foldl addEntrySummary oddPrimeLeaf200Acc6 = oddPrimeLeaf200Summary := rfl

private lemma oddPrimeLeaf200Entries3Part1_all :
    oddPrimeLeaf200Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf200_summary : leafSummary oddPrimeLeaf200Entries = oddPrimeLeaf200Summary := by
  change oddPrimeLeaf200Entries.foldl addEntrySummary oddPrimeLeaf200Init = oddPrimeLeaf200Summary
  simp only [oddPrimeLeaf200Entries, oddPrimeLeaf200Entries1, oddPrimeLeaf200Entries2, oddPrimeLeaf200Entries3, List.foldl_append,
    oddPrimeLeaf200Entries0_fold, oddPrimeLeaf200Entries1Part0_fold, oddPrimeLeaf200Entries1Part1_fold,
    oddPrimeLeaf200Entries2Part0_fold, oddPrimeLeaf200Entries2Part1_fold, oddPrimeLeaf200Entries3Part0_fold,
    oddPrimeLeaf200Entries3Part1_fold]

private lemma oddPrimeLeaf200_all : oddPrimeLeaf200Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf200Entries, oddPrimeLeaf200Entries1, oddPrimeLeaf200Entries2, oddPrimeLeaf200Entries3, List.all_append,
    oddPrimeLeaf200Entries0_all, oddPrimeLeaf200Entries1Part0_all, oddPrimeLeaf200Entries1Part1_all,
    oddPrimeLeaf200Entries2Part0_all, oddPrimeLeaf200Entries2Part1_all, oddPrimeLeaf200Entries3Part0_all,
    oddPrimeLeaf200Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf200_ok : checkOddPrimeTree oddPrimeLeaf200 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf200Summary oddPrimeLeaf200Entries
    (by decide) oddPrimeLeaf200_summary oddPrimeLeaf200_all (by decide)

def oddPrimeLeaf200PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk30Part5, PrimeTable.chunk31Part0, PrimeTable.chunk31Part1, PrimeTable.chunk31Part2]

lemma oddPrimeLeaf200_primes :
    (treeFlatten oddPrimeLeaf200).map (·.p) = oddPrimeLeaf200PrimeParts.flatten := by
  change oddPrimeLeaf200Entries.map (·.p) = oddPrimeLeaf200PrimeParts.flatten
  simp only [oddPrimeLeaf200Entries, oddPrimeLeaf200PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf200Entries0_map, oddPrimeLeaf200Entries1_map, oddPrimeLeaf200Entries2_map, oddPrimeLeaf200Entries3_map]

private lemma oddPrimeLeaf205Entries0_map :
    oddPrimeLeaf205Entries0.map (·.p) = PrimeTable.chunk31Part3 := rfl

private lemma oddPrimeLeaf205Entries1_map :
    oddPrimeLeaf205Entries1.map (·.p) = PrimeTable.chunk31Part4 := rfl

private lemma oddPrimeLeaf205Entries2_map :
    oddPrimeLeaf205Entries2.map (·.p) = PrimeTable.chunk32Part0 := rfl

private lemma oddPrimeLeaf205Entries3_map :
    oddPrimeLeaf205Entries3.map (·.p) = PrimeTable.chunk32Part1 := rfl

private def oddPrimeLeaf205Init : TreeSummary :=
  ⟨16427, 16427, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf205Acc1 : TreeSummary :=
  ⟨16427, 16487, 8, ⟨8967804524370880, 8128⟩, ⟨544925170226, 8128⟩, ⟨544958284460, 8128⟩, ⟨1208338230562249545939465, 8112⟩, ⟨1208338230562249546463537, 8112⟩⟩

private lemma oddPrimeLeaf205Entries0Part0_fold :
    oddPrimeLeaf205Entries0Part0.foldl addEntrySummary oddPrimeLeaf205Init = oddPrimeLeaf205Acc1 := rfl

private lemma oddPrimeLeaf205Entries0Part0_all :
    oddPrimeLeaf205Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf205Acc2 : TreeSummary :=
  ⟨16427, 16567, 15, ⟨16776000797319746, 8128⟩, ⟨1017051652412, 8128⟩, ⟨1017113315797, 8128⟩, ⟨1207826854102613578846796, 8112⟩, ⟨1207826854102613579829016, 8112⟩⟩

private lemma oddPrimeLeaf205Entries0Part1_fold :
    oddPrimeLeaf205Entries0Part1.foldl addEntrySummary oddPrimeLeaf205Acc1 = oddPrimeLeaf205Acc2 := rfl

private lemma oddPrimeLeaf205Entries0Part1_all :
    oddPrimeLeaf205Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf205Acc3 : TreeSummary :=
  ⟨16427, 16603, 17, ⟨19000243777902078, 8128⟩, ⟨1151139343408, 8128⟩, ⟨1151209090715, 8128⟩, ⟨1207681223014050976832361, 8112⟩, ⟨1207681223014050977945409, 8112⟩⟩

private lemma oddPrimeLeaf205Entries1_fold :
    oddPrimeLeaf205Entries1.foldl addEntrySummary oddPrimeLeaf205Acc2 = oddPrimeLeaf205Acc3 := rfl

private lemma oddPrimeLeaf205Entries1_all :
    oddPrimeLeaf205Entries1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf205Acc4 : TreeSummary :=
  ⟨16427, 16661, 25, ⟨27870213677142295, 8128⟩, ⟨1684239714902, 8128⟩, ⟨1684341504417, 8128⟩, ⟨1207100641268130540899183, 8112⟩, ⟨1207100641268130542535233, 8112⟩⟩

private lemma oddPrimeLeaf205Entries2Part0_fold :
    oddPrimeLeaf205Entries2Part0.foldl addEntrySummary oddPrimeLeaf205Acc3 = oddPrimeLeaf205Acc4 := rfl

private lemma oddPrimeLeaf205Entries2Part0_all :
    oddPrimeLeaf205Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf205Acc5 : TreeSummary :=
  ⟨16427, 16741, 32, ⟨35600939909985743, 8128⟩, ⟨2147044192186, 8128⟩, ⟨2147173689468, 8128⟩, ⟨1206594856145765808270287, 8112⟩, ⟨1206594856145765810363554, 8112⟩⟩

private lemma oddPrimeLeaf205Entries2Part1_fold :
    oddPrimeLeaf205Entries2Part1.foldl addEntrySummary oddPrimeLeaf205Acc4 = oddPrimeLeaf205Acc5 := rfl

private lemma oddPrimeLeaf205Entries2Part1_all :
    oddPrimeLeaf205Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf205Acc6 : TreeSummary :=
  ⟨16427, 16831, 40, ⟨44388928003316390, 8128⟩, ⟨2670337188292, 8128⟩, ⟨2670497847753, 8128⟩, ⟨1206020156815714103185730, 8112⟩, ⟨1206020156815714105801066, 8112⟩⟩

private lemma oddPrimeLeaf205Entries3Part0_fold :
    oddPrimeLeaf205Entries3Part0.foldl addEntrySummary oddPrimeLeaf205Acc5 = oddPrimeLeaf205Acc6 := rfl

private lemma oddPrimeLeaf205Entries3Part0_all :
    oddPrimeLeaf205Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf205Entries3Part1_fold :
    oddPrimeLeaf205Entries3Part1.foldl addEntrySummary oddPrimeLeaf205Acc6 = oddPrimeLeaf205Summary := rfl

private lemma oddPrimeLeaf205Entries3Part1_all :
    oddPrimeLeaf205Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf205_summary : leafSummary oddPrimeLeaf205Entries = oddPrimeLeaf205Summary := by
  change oddPrimeLeaf205Entries.foldl addEntrySummary oddPrimeLeaf205Init = oddPrimeLeaf205Summary
  simp only [oddPrimeLeaf205Entries, oddPrimeLeaf205Entries0, oddPrimeLeaf205Entries2, oddPrimeLeaf205Entries3, List.foldl_append,
    oddPrimeLeaf205Entries0Part0_fold, oddPrimeLeaf205Entries0Part1_fold, oddPrimeLeaf205Entries1_fold,
    oddPrimeLeaf205Entries2Part0_fold, oddPrimeLeaf205Entries2Part1_fold, oddPrimeLeaf205Entries3Part0_fold,
    oddPrimeLeaf205Entries3Part1_fold]

private lemma oddPrimeLeaf205_all : oddPrimeLeaf205Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf205Entries, oddPrimeLeaf205Entries0, oddPrimeLeaf205Entries2, oddPrimeLeaf205Entries3, List.all_append,
    oddPrimeLeaf205Entries0Part0_all, oddPrimeLeaf205Entries0Part1_all, oddPrimeLeaf205Entries1_all,
    oddPrimeLeaf205Entries2Part0_all, oddPrimeLeaf205Entries2Part1_all, oddPrimeLeaf205Entries3Part0_all,
    oddPrimeLeaf205Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf205_ok : checkOddPrimeTree oddPrimeLeaf205 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf205Summary oddPrimeLeaf205Entries
    (by decide) oddPrimeLeaf205_summary oddPrimeLeaf205_all (by decide)

def oddPrimeLeaf205PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk31Part3, PrimeTable.chunk31Part4, PrimeTable.chunk32Part0, PrimeTable.chunk32Part1]

lemma oddPrimeLeaf205_primes :
    (treeFlatten oddPrimeLeaf205).map (·.p) = oddPrimeLeaf205PrimeParts.flatten := by
  change oddPrimeLeaf205Entries.map (·.p) = oddPrimeLeaf205PrimeParts.flatten
  simp only [oddPrimeLeaf205Entries, oddPrimeLeaf205PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf205Entries0_map, oddPrimeLeaf205Entries1_map, oddPrimeLeaf205Entries2_map, oddPrimeLeaf205Entries3_map]

lemma oddPrimeNode200To205_ok : checkOddPrimeTree oddPrimeNode200To205 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode200To205Summary oddPrimeLeaf200 oddPrimeLeaf205
    (by decide) rfl oddPrimeLeaf200_ok oddPrimeLeaf205_ok

def oddPrimeNode200To205PrimeParts : List (List ℕ) :=
  oddPrimeLeaf200PrimeParts ++ oddPrimeLeaf205PrimeParts

lemma oddPrimeNode200To205_primes :
    (treeFlatten oddPrimeNode200To205).map (·.p) = oddPrimeNode200To205PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode200To205Summary oddPrimeLeaf200 oddPrimeLeaf205
    oddPrimeLeaf200PrimeParts oddPrimeLeaf205PrimeParts
    oddPrimeLeaf200_primes oddPrimeLeaf205_primes

private lemma oddPrimeLeaf210Entries0_map :
    oddPrimeLeaf210Entries0.map (·.p) = PrimeTable.chunk32Part2 := rfl

private lemma oddPrimeLeaf210Entries1_map :
    oddPrimeLeaf210Entries1.map (·.p) = PrimeTable.chunk32Part3 := rfl

private lemma oddPrimeLeaf210Entries2_map :
    oddPrimeLeaf210Entries2.map (·.p) = PrimeTable.chunk32Part4 := rfl

private lemma oddPrimeLeaf210Entries3_map :
    oddPrimeLeaf210Entries3.map (·.p) = PrimeTable.chunk33Part0 := rfl

private def oddPrimeLeaf210Init : TreeSummary :=
  ⟨16903, 16903, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf210Acc1 : TreeSummary :=
  ⟨16903, 16979, 8, ⟨8713125742879635, 8128⟩, ⟨514414701392, 8128⟩, ⟨514445073798, 8128⟩, ⟨1208354914193128193833281, 8112⟩, ⟨1208354914193128194357359, 8112⟩⟩

private lemma oddPrimeLeaf210Entries0Part0_fold :
    oddPrimeLeaf210Entries0Part0.foldl addEntrySummary oddPrimeLeaf210Init = oddPrimeLeaf210Acc1 := rfl

private lemma oddPrimeLeaf210Entries0Part0_all :
    oddPrimeLeaf210Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf210Acc2 : TreeSummary :=
  ⟨16903, 17029, 15, ⟨16306172878227366, 8128⟩, ⟨960881738601, 8128⟩, ⟨960938364599, 8128⟩, ⟨1207857618986083362060518, 8112⟩, ⟨1207857618986083363042761, 8112⟩⟩

private lemma oddPrimeLeaf210Entries0Part1_fold :
    oddPrimeLeaf210Entries0Part1.foldl addEntrySummary oddPrimeLeaf210Acc1 = oddPrimeLeaf210Acc2 := rfl

private lemma oddPrimeLeaf210Entries0Part1_all :
    oddPrimeLeaf210Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf210Acc3 : TreeSummary :=
  ⟨16903, 17107, 23, ⟨24952556849573795, 8128⟩, ⟨1467446485310, 8128⟩, ⟨1467532791173, 8128⟩, ⟨1207291586338641843125625, 8112⟩, ⟨1207291586338641844631025, 8112⟩⟩

private lemma oddPrimeLeaf210Entries1Part0_fold :
    oddPrimeLeaf210Entries1Part0.foldl addEntrySummary oddPrimeLeaf210Acc2 = oddPrimeLeaf210Acc3 := rfl

private lemma oddPrimeLeaf210Entries1Part0_all :
    oddPrimeLeaf210Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf210Acc4 : TreeSummary :=
  ⟨16903, 17189, 30, ⟨32480729224063412, 8128⟩, ⟨1906317659683, 8128⟩, ⟨1906429552046, 8128⟩, ⟨1206798973134834061463363, 8112⟩, ⟨1206798973134834063426127, 8112⟩⟩

private lemma oddPrimeLeaf210Entries1Part1_fold :
    oddPrimeLeaf210Entries1Part1.foldl addEntrySummary oddPrimeLeaf210Acc3 = oddPrimeLeaf210Acc4 := rfl

private lemma oddPrimeLeaf210Entries1Part1_all :
    oddPrimeLeaf210Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf210Acc5 : TreeSummary :=
  ⟨16903, 17191, 31, ⟨33553838245221618, 8128⟩, ⟨1968740382106, 8128⟩, ⟨1968855905808, 8128⟩, ⟨1206728769587822145542215, 8112⟩, ⟨1206728769587822147570286, 8112⟩⟩

private lemma oddPrimeLeaf210Entries2_fold :
    oddPrimeLeaf210Entries2.foldl addEntrySummary oddPrimeLeaf210Acc4 = oddPrimeLeaf210Acc5 := rfl

private lemma oddPrimeLeaf210Entries2_all :
    oddPrimeLeaf210Entries2.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf210Acc6 : TreeSummary :=
  ⟨16903, 17293, 39, ⟨42113721211625151, 8128⟩, ⟨2465221149165, 8128⟩, ⟨2465365470971, 8128⟩, ⟨1206168922266377359380080, 8112⟩, ⟨1206168922266377361930340, 8112⟩⟩

private lemma oddPrimeLeaf210Entries3Part0_fold :
    oddPrimeLeaf210Entries3Part0.foldl addEntrySummary oddPrimeLeaf210Acc5 = oddPrimeLeaf210Acc6 := rfl

private lemma oddPrimeLeaf210Entries3Part0_all :
    oddPrimeLeaf210Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf210Entries3Part1_fold :
    oddPrimeLeaf210Entries3Part1.foldl addEntrySummary oddPrimeLeaf210Acc6 = oddPrimeLeaf210Summary := rfl

private lemma oddPrimeLeaf210Entries3Part1_all :
    oddPrimeLeaf210Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf210_summary : leafSummary oddPrimeLeaf210Entries = oddPrimeLeaf210Summary := by
  change oddPrimeLeaf210Entries.foldl addEntrySummary oddPrimeLeaf210Init = oddPrimeLeaf210Summary
  simp only [oddPrimeLeaf210Entries, oddPrimeLeaf210Entries0, oddPrimeLeaf210Entries1, oddPrimeLeaf210Entries3, List.foldl_append,
    oddPrimeLeaf210Entries0Part0_fold, oddPrimeLeaf210Entries0Part1_fold, oddPrimeLeaf210Entries1Part0_fold,
    oddPrimeLeaf210Entries1Part1_fold, oddPrimeLeaf210Entries2_fold, oddPrimeLeaf210Entries3Part0_fold,
    oddPrimeLeaf210Entries3Part1_fold]

private lemma oddPrimeLeaf210_all : oddPrimeLeaf210Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf210Entries, oddPrimeLeaf210Entries0, oddPrimeLeaf210Entries1, oddPrimeLeaf210Entries3, List.all_append,
    oddPrimeLeaf210Entries0Part0_all, oddPrimeLeaf210Entries0Part1_all, oddPrimeLeaf210Entries1Part0_all,
    oddPrimeLeaf210Entries1Part1_all, oddPrimeLeaf210Entries2_all, oddPrimeLeaf210Entries3Part0_all,
    oddPrimeLeaf210Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf210_ok : checkOddPrimeTree oddPrimeLeaf210 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf210Summary oddPrimeLeaf210Entries
    (by decide) oddPrimeLeaf210_summary oddPrimeLeaf210_all (by decide)

def oddPrimeLeaf210PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk32Part2, PrimeTable.chunk32Part3, PrimeTable.chunk32Part4, PrimeTable.chunk33Part0]

lemma oddPrimeLeaf210_primes :
    (treeFlatten oddPrimeLeaf210).map (·.p) = oddPrimeLeaf210PrimeParts.flatten := by
  change oddPrimeLeaf210Entries.map (·.p) = oddPrimeLeaf210PrimeParts.flatten
  simp only [oddPrimeLeaf210Entries, oddPrimeLeaf210PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf210Entries0_map, oddPrimeLeaf210Entries1_map, oddPrimeLeaf210Entries2_map, oddPrimeLeaf210Entries3_map]

private lemma oddPrimeLeaf215Entries0_map :
    oddPrimeLeaf215Entries0.map (·.p) = PrimeTable.chunk33Part1 := rfl

private lemma oddPrimeLeaf215Entries1_map :
    oddPrimeLeaf215Entries1.map (·.p) = PrimeTable.chunk33Part2 := rfl

private lemma oddPrimeLeaf215Entries2_map :
    oddPrimeLeaf215Entries2.map (·.p) = PrimeTable.chunk33Part3 := rfl

private lemma oddPrimeLeaf215Entries3_map :
    oddPrimeLeaf215Entries3.map (·.p) = PrimeTable.chunk34Part0 := rfl

private def oddPrimeLeaf215Init : TreeSummary :=
  ⟨17359, 17359, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf215Acc1 : TreeSummary :=
  ⟨17359, 17417, 8, ⟨8487488019219191, 8128⟩, ⟨488117103267, 8128⟩, ⟨488145176615, 8128⟩, ⟨1208369695555604105921086, 8112⟩, ⟨1208369695555604106445168, 8112⟩⟩

private lemma oddPrimeLeaf215Entries0Part0_fold :
    oddPrimeLeaf215Entries0Part0.foldl addEntrySummary oddPrimeLeaf215Init = oddPrimeLeaf215Acc1 := rfl

private lemma oddPrimeLeaf215Entries0Part0_all :
    oddPrimeLeaf215Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf215Acc2 : TreeSummary :=
  ⟨17359, 17477, 15, ⟨15887337855003117, 8128⟩, ⟨912154089625, 8128⟩, ⟨912206463186, 8128⟩, ⟨1207885045411477228821167, 8112⟩, ⟨1207885045411477229803430, 8112⟩⟩

private lemma oddPrimeLeaf215Entries0Part1_fold :
    oddPrimeLeaf215Entries0Part1.foldl addEntrySummary oddPrimeLeaf215Acc1 = oddPrimeLeaf215Acc2 := rfl

private lemma oddPrimeLeaf215Entries0Part1_all :
    oddPrimeLeaf215Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf215Acc3 : TreeSummary :=
  ⟨17359, 17551, 23, ⟨24315935633029063, 8128⟩, ⟨1393521746010, 8128⟩, ⟨1393601612693, 8128⟩, ⟨1207333254685660433324066, 8112⟩, ⟨1207333254685660434829515, 8112⟩⟩

private lemma oddPrimeLeaf215Entries1Part0_fold :
    oddPrimeLeaf215Entries1Part0.foldl addEntrySummary oddPrimeLeaf215Acc2 = oddPrimeLeaf215Acc3 := rfl

private lemma oddPrimeLeaf215Entries1Part0_all :
    oddPrimeLeaf215Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf215Acc4 : TreeSummary :=
  ⟨17359, 17609, 30, ⟨31658673424199643, 8128⟩, ⟨1811038446899, 8128⟩, ⟨1811142055438, 8128⟩, ⟨1206852756919044597759187, 8112⟩, ⟨1206852756919044599722036, 8112⟩⟩

private lemma oddPrimeLeaf215Entries1Part1_fold :
    oddPrimeLeaf215Entries1Part1.foldl addEntrySummary oddPrimeLeaf215Acc3 = oddPrimeLeaf215Acc4 := rfl

private lemma oddPrimeLeaf215Entries1Part1_all :
    oddPrimeLeaf215Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf215Acc5 : TreeSummary :=
  ⟨17359, 17707, 38, ⟨40014023753855254, 8128⟩, ⟨2284076428272, 8128⟩, ⟨2284206819423, 8128⟩, ⟨1206306227973166487020425, 8112⟩, ⟨1206306227973166489505574, 8112⟩⟩

private lemma oddPrimeLeaf215Entries2Part0_fold :
    oddPrimeLeaf215Entries2Part0.foldl addEntrySummary oddPrimeLeaf215Acc4 = oddPrimeLeaf215Acc5 := rfl

private lemma oddPrimeLeaf215Entries2Part0_all :
    oddPrimeLeaf215Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf215Acc6 : TreeSummary :=
  ⟨17359, 17783, 45, ⟨47291031730837116, 8128⟩, ⟨2694152159710, 8128⟩, ⟨2694305660883, 8128⟩, ⟨1205830435820578176854036, 8112⟩, ⟨1205830435820578179795815, 8112⟩⟩

private lemma oddPrimeLeaf215Entries2Part1_fold :
    oddPrimeLeaf215Entries2Part1.foldl addEntrySummary oddPrimeLeaf215Acc5 = oddPrimeLeaf215Acc6 := rfl

private lemma oddPrimeLeaf215Entries2Part1_all :
    oddPrimeLeaf215Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf215Entries3_fold :
    oddPrimeLeaf215Entries3.foldl addEntrySummary oddPrimeLeaf215Acc6 = oddPrimeLeaf215Summary := rfl

private lemma oddPrimeLeaf215Entries3_all :
    oddPrimeLeaf215Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf215_summary : leafSummary oddPrimeLeaf215Entries = oddPrimeLeaf215Summary := by
  change oddPrimeLeaf215Entries.foldl addEntrySummary oddPrimeLeaf215Init = oddPrimeLeaf215Summary
  simp only [oddPrimeLeaf215Entries, oddPrimeLeaf215Entries0, oddPrimeLeaf215Entries1, oddPrimeLeaf215Entries2, List.foldl_append,
    oddPrimeLeaf215Entries0Part0_fold, oddPrimeLeaf215Entries0Part1_fold, oddPrimeLeaf215Entries1Part0_fold,
    oddPrimeLeaf215Entries1Part1_fold, oddPrimeLeaf215Entries2Part0_fold, oddPrimeLeaf215Entries2Part1_fold,
    oddPrimeLeaf215Entries3_fold]

private lemma oddPrimeLeaf215_all : oddPrimeLeaf215Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf215Entries, oddPrimeLeaf215Entries0, oddPrimeLeaf215Entries1, oddPrimeLeaf215Entries2, List.all_append,
    oddPrimeLeaf215Entries0Part0_all, oddPrimeLeaf215Entries0Part1_all, oddPrimeLeaf215Entries1Part0_all,
    oddPrimeLeaf215Entries1Part1_all, oddPrimeLeaf215Entries2Part0_all, oddPrimeLeaf215Entries2Part1_all,
    oddPrimeLeaf215Entries3_all, Bool.and_self]

lemma oddPrimeLeaf215_ok : checkOddPrimeTree oddPrimeLeaf215 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf215Summary oddPrimeLeaf215Entries
    (by decide) oddPrimeLeaf215_summary oddPrimeLeaf215_all (by decide)

def oddPrimeLeaf215PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk33Part1, PrimeTable.chunk33Part2, PrimeTable.chunk33Part3, PrimeTable.chunk34Part0]

lemma oddPrimeLeaf215_primes :
    (treeFlatten oddPrimeLeaf215).map (·.p) = oddPrimeLeaf215PrimeParts.flatten := by
  change oddPrimeLeaf215Entries.map (·.p) = oddPrimeLeaf215PrimeParts.flatten
  simp only [oddPrimeLeaf215Entries, oddPrimeLeaf215PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf215Entries0_map, oddPrimeLeaf215Entries1_map, oddPrimeLeaf215Entries2_map, oddPrimeLeaf215Entries3_map]

lemma oddPrimeNode210To215_ok : checkOddPrimeTree oddPrimeNode210To215 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode210To215Summary oddPrimeLeaf210 oddPrimeLeaf215
    (by decide) rfl oddPrimeLeaf210_ok oddPrimeLeaf215_ok

def oddPrimeNode210To215PrimeParts : List (List ℕ) :=
  oddPrimeLeaf210PrimeParts ++ oddPrimeLeaf215PrimeParts

lemma oddPrimeNode210To215_primes :
    (treeFlatten oddPrimeNode210To215).map (·.p) = oddPrimeNode210To215PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode210To215Summary oddPrimeLeaf210 oddPrimeLeaf215
    oddPrimeLeaf210PrimeParts oddPrimeLeaf215PrimeParts
    oddPrimeLeaf210_primes oddPrimeLeaf215_primes

lemma oddPrimeNode200To215_ok : checkOddPrimeTree oddPrimeNode200To215 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode200To215Summary oddPrimeNode200To205 oddPrimeNode210To215
    (by decide) rfl oddPrimeNode200To205_ok oddPrimeNode210To215_ok

def oddPrimeNode200To215PrimeParts : List (List ℕ) :=
  oddPrimeNode200To205PrimeParts ++ oddPrimeNode210To215PrimeParts

lemma oddPrimeNode200To215_primes :
    (treeFlatten oddPrimeNode200To215).map (·.p) = oddPrimeNode200To215PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode200To215Summary oddPrimeNode200To205 oddPrimeNode210To215
    oddPrimeNode200To205PrimeParts oddPrimeNode210To215PrimeParts
    oddPrimeNode200To205_primes oddPrimeNode210To215_primes

private lemma oddPrimeLeaf220Entries0_map :
    oddPrimeLeaf220Entries0.map (·.p) = PrimeTable.chunk34Part1 := rfl

private lemma oddPrimeLeaf220Entries1_map :
    oddPrimeLeaf220Entries1.map (·.p) = PrimeTable.chunk34Part2 := rfl

private lemma oddPrimeLeaf220Entries2_map :
    oddPrimeLeaf220Entries2.map (·.p) = PrimeTable.chunk34Part3 := rfl

private lemma oddPrimeLeaf220Entries3_map :
    oddPrimeLeaf220Entries3.map (·.p) = PrimeTable.chunk34Part4 := rfl

private def oddPrimeLeaf220Init : TreeSummary :=
  ⟨17791, 17791, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf220Acc1 : TreeSummary :=
  ⟨17791, 17881, 8, ⟨8273956963342376, 8128⟩, ⟨463866990872, 8128⟩, ⟨463892998398, 8128⟩, ⟨1208383683964785861164986, 8112⟩, ⟨1208383683964785861689075, 8112⟩⟩

private lemma oddPrimeLeaf220Entries0Part0_fold :
    oddPrimeLeaf220Entries0Part0.foldl addEntrySummary oddPrimeLeaf220Init = oddPrimeLeaf220Acc1 := rfl

private lemma oddPrimeLeaf220Entries0Part0_all :
    oddPrimeLeaf220Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf220Acc2 : TreeSummary :=
  ⟨17791, 17929, 15, ⟨15483167929541121, 8128⟩, ⟨866337124895, 8128⟩, ⟨866385602471, 8128⟩, ⟨1207911512078459428984447, 8112⟩, ⟨1207911512078459429966734, 8112⟩⟩

private lemma oddPrimeLeaf220Entries0Part1_fold :
    oddPrimeLeaf220Entries0Part1.foldl addEntrySummary oddPrimeLeaf220Acc1 = oddPrimeLeaf220Acc2 := rfl

private lemma oddPrimeLeaf220Entries0Part1_all :
    oddPrimeLeaf220Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf220Acc3 : TreeSummary :=
  ⟨17791, 17989, 23, ⟨23695871531774062, 8128⟩, ⟨1323360874886, 8128⟩, ⟨1323434786533, 8128⟩, ⟨1207373840653018722835577, 8112⟩, ⟨1207373840653018724341079, 8112⟩⟩

private lemma oddPrimeLeaf220Entries1Part0_fold :
    oddPrimeLeaf220Entries1Part0.foldl addEntrySummary oddPrimeLeaf220Acc2 = oddPrimeLeaf220Acc3 := rfl

private lemma oddPrimeLeaf220Entries1Part0_all :
    oddPrimeLeaf220Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf220Acc4 : TreeSummary :=
  ⟨17791, 18061, 30, ⟨30852230384019365, 8128⟩, ⟨1719951714079, 8128⟩, ⟨1720047605217, 8128⟩, ⟨1206905521474740752461987, 8112⟩, ⟨1206905521474740754424924, 8112⟩⟩

private lemma oddPrimeLeaf220Entries1Part1_fold :
    oddPrimeLeaf220Entries1Part1.foldl addEntrySummary oddPrimeLeaf220Acc3 = oddPrimeLeaf220Acc4 := rfl

private lemma oddPrimeLeaf220Entries1Part1_all :
    oddPrimeLeaf220Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf220Acc5 : TreeSummary :=
  ⟨17791, 18133, 38, ⟨39000657646359687, 8128⟩, ⟨2169850081315, 8128⟩, ⟨2169970814051, 8128⟩, ⟨1206372501583771757637365, 8112⟩, ⟨1206372501583771760122652, 8112⟩⟩

private lemma oddPrimeLeaf220Entries2Part0_fold :
    oddPrimeLeaf220Entries2Part0.foldl addEntrySummary oddPrimeLeaf220Acc4 = oddPrimeLeaf220Acc5 := rfl

private lemma oddPrimeLeaf220Entries2Part0_all :
    oddPrimeLeaf220Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf220Acc6 : TreeSummary :=
  ⟨17791, 18211, 45, ⟨46104715979846494, 8128⟩, ⟨2560665875535, 8128⟩, ⟨2560808109451, 8128⟩, ⟨1205907990001929902297131, 8112⟩, ⟨1205907990001929905239099, 8112⟩⟩

private lemma oddPrimeLeaf220Entries2Part1_fold :
    oddPrimeLeaf220Entries2Part1.foldl addEntrySummary oddPrimeLeaf220Acc5 = oddPrimeLeaf220Acc6 := rfl

private lemma oddPrimeLeaf220Entries2Part1_all :
    oddPrimeLeaf220Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf220Entries3_fold :
    oddPrimeLeaf220Entries3.foldl addEntrySummary oddPrimeLeaf220Acc6 = oddPrimeLeaf220Summary := rfl

private lemma oddPrimeLeaf220Entries3_all :
    oddPrimeLeaf220Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf220_summary : leafSummary oddPrimeLeaf220Entries = oddPrimeLeaf220Summary := by
  change oddPrimeLeaf220Entries.foldl addEntrySummary oddPrimeLeaf220Init = oddPrimeLeaf220Summary
  simp only [oddPrimeLeaf220Entries, oddPrimeLeaf220Entries0, oddPrimeLeaf220Entries1, oddPrimeLeaf220Entries2, List.foldl_append,
    oddPrimeLeaf220Entries0Part0_fold, oddPrimeLeaf220Entries0Part1_fold, oddPrimeLeaf220Entries1Part0_fold,
    oddPrimeLeaf220Entries1Part1_fold, oddPrimeLeaf220Entries2Part0_fold, oddPrimeLeaf220Entries2Part1_fold,
    oddPrimeLeaf220Entries3_fold]

private lemma oddPrimeLeaf220_all : oddPrimeLeaf220Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf220Entries, oddPrimeLeaf220Entries0, oddPrimeLeaf220Entries1, oddPrimeLeaf220Entries2, List.all_append,
    oddPrimeLeaf220Entries0Part0_all, oddPrimeLeaf220Entries0Part1_all, oddPrimeLeaf220Entries1Part0_all,
    oddPrimeLeaf220Entries1Part1_all, oddPrimeLeaf220Entries2Part0_all, oddPrimeLeaf220Entries2Part1_all,
    oddPrimeLeaf220Entries3_all, Bool.and_self]

lemma oddPrimeLeaf220_ok : checkOddPrimeTree oddPrimeLeaf220 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf220Summary oddPrimeLeaf220Entries
    (by decide) oddPrimeLeaf220_summary oddPrimeLeaf220_all (by decide)

def oddPrimeLeaf220PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk34Part1, PrimeTable.chunk34Part2, PrimeTable.chunk34Part3, PrimeTable.chunk34Part4]

lemma oddPrimeLeaf220_primes :
    (treeFlatten oddPrimeLeaf220).map (·.p) = oddPrimeLeaf220PrimeParts.flatten := by
  change oddPrimeLeaf220Entries.map (·.p) = oddPrimeLeaf220PrimeParts.flatten
  simp only [oddPrimeLeaf220Entries, oddPrimeLeaf220PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf220Entries0_map, oddPrimeLeaf220Entries1_map, oddPrimeLeaf220Entries2_map, oddPrimeLeaf220Entries3_map]

private lemma oddPrimeLeaf225Entries0_map :
    oddPrimeLeaf225Entries0.map (·.p) = PrimeTable.chunk34Part5 := rfl

private lemma oddPrimeLeaf225Entries1_map :
    oddPrimeLeaf225Entries1.map (·.p) = PrimeTable.chunk35Part0 := rfl

private lemma oddPrimeLeaf225Entries2_map :
    oddPrimeLeaf225Entries2.map (·.p) = PrimeTable.chunk35Part1 := rfl

private lemma oddPrimeLeaf225Entries3_map :
    oddPrimeLeaf225Entries3.map (·.p) = PrimeTable.chunk35Part2 := rfl

private def oddPrimeLeaf225Init : TreeSummary :=
  ⟨18223, 18223, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf225Acc1 : TreeSummary :=
  ⟨18223, 18287, 8, ⟨8086586155756419, 8128⟩, ⟨443095620994, 8128⟩, ⟨443119901292, 8128⟩, ⟨1208395958734116077021561, 8112⟩, ⟨1208395958734116077545655, 8112⟩⟩

private lemma oddPrimeLeaf225Entries0Part0_fold :
    oddPrimeLeaf225Entries0Part0.foldl addEntrySummary oddPrimeLeaf225Init = oddPrimeLeaf225Acc1 := rfl

private lemma oddPrimeLeaf225Entries0Part0_all :
    oddPrimeLeaf225Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf225Acc2 : TreeSummary :=
  ⟨18223, 18313, 13, ⟨13125800113092844, 8128⟩, ⟨718399442058, 8128⟩, ⟨718438763661, 8128⟩, ⟨1208065889622458796755954, 8112⟩, ⟨1208065889622458797607374, 8112⟩⟩

private lemma oddPrimeLeaf225Entries0Part1_fold :
    oddPrimeLeaf225Entries0Part1.foldl addEntrySummary oddPrimeLeaf225Acc1 = oddPrimeLeaf225Acc2 := rfl

private lemma oddPrimeLeaf225Entries0Part1_all :
    oddPrimeLeaf225Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf225Acc3 : TreeSummary :=
  ⟨18223, 18401, 21, ⟨21160875342536977, 8128⟩, ⟨1155868427239, 8128⟩, ⟨1155931568141, 8128⟩, ⟨1207539777770363532553513, 8112⟩, ⟨1207539777770363533928289, 8112⟩⟩

private lemma oddPrimeLeaf225Entries1Part0_fold :
    oddPrimeLeaf225Entries1Part0.foldl addEntrySummary oddPrimeLeaf225Acc2 = oddPrimeLeaf225Acc3 := rfl

private lemma oddPrimeLeaf225Entries1Part0_all :
    oddPrimeLeaf225Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf225Acc4 : TreeSummary :=
  ⟨18223, 18457, 28, ⟨28164741597225860, 8128⟩, ⟨1535738091147, 8128⟩, ⟨1535821836221, 8128⟩, ⟨1207081373241390913989296, 8112⟩, ⟨1207081373241390915821634, 8112⟩⟩

private lemma oddPrimeLeaf225Entries1Part1_fold :
    oddPrimeLeaf225Entries1Part1.foldl addEntrySummary oddPrimeLeaf225Acc3 = oddPrimeLeaf225Acc4 := rfl

private lemma oddPrimeLeaf225Entries1Part1_all :
    oddPrimeLeaf225Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf225Acc5 : TreeSummary :=
  ⟨18223, 18539, 36, ⟨36140108606531696, 8128⟩, ⟨1966729780539, 8128⟩, ⟨1966836817855, 8128⟩, ⟨1206559595729980243748295, 8112⟩, ⟨1206559595729980246103140, 8112⟩⟩

private lemma oddPrimeLeaf225Entries2Part0_fold :
    oddPrimeLeaf225Entries2Part0.foldl addEntrySummary oddPrimeLeaf225Acc4 = oddPrimeLeaf225Acc5 := rfl

private lemma oddPrimeLeaf225Entries2Part0_all :
    oddPrimeLeaf225Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf225Acc6 : TreeSummary :=
  ⟨18223, 18637, 43, ⟨43087573500832735, 8128⟩, ⟨2340506975731, 8128⟩, ⟨2340634123592, 8128⟩, ⟨1206105251185476441698291, 8112⟩, ⟨1206105251185476444509963, 8112⟩⟩

private lemma oddPrimeLeaf225Entries2Part1_fold :
    oddPrimeLeaf225Entries2Part1.foldl addEntrySummary oddPrimeLeaf225Acc5 = oddPrimeLeaf225Acc6 := rfl

private lemma oddPrimeLeaf225Entries2Part1_all :
    oddPrimeLeaf225Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf225Entries3_fold :
    oddPrimeLeaf225Entries3.foldl addEntrySummary oddPrimeLeaf225Acc6 = oddPrimeLeaf225Summary := rfl

private lemma oddPrimeLeaf225Entries3_all :
    oddPrimeLeaf225Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf225_summary : leafSummary oddPrimeLeaf225Entries = oddPrimeLeaf225Summary := by
  change oddPrimeLeaf225Entries.foldl addEntrySummary oddPrimeLeaf225Init = oddPrimeLeaf225Summary
  simp only [oddPrimeLeaf225Entries, oddPrimeLeaf225Entries0, oddPrimeLeaf225Entries1, oddPrimeLeaf225Entries2, List.foldl_append,
    oddPrimeLeaf225Entries0Part0_fold, oddPrimeLeaf225Entries0Part1_fold, oddPrimeLeaf225Entries1Part0_fold,
    oddPrimeLeaf225Entries1Part1_fold, oddPrimeLeaf225Entries2Part0_fold, oddPrimeLeaf225Entries2Part1_fold,
    oddPrimeLeaf225Entries3_fold]

private lemma oddPrimeLeaf225_all : oddPrimeLeaf225Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf225Entries, oddPrimeLeaf225Entries0, oddPrimeLeaf225Entries1, oddPrimeLeaf225Entries2, List.all_append,
    oddPrimeLeaf225Entries0Part0_all, oddPrimeLeaf225Entries0Part1_all, oddPrimeLeaf225Entries1Part0_all,
    oddPrimeLeaf225Entries1Part1_all, oddPrimeLeaf225Entries2Part0_all, oddPrimeLeaf225Entries2Part1_all,
    oddPrimeLeaf225Entries3_all, Bool.and_self]

lemma oddPrimeLeaf225_ok : checkOddPrimeTree oddPrimeLeaf225 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf225Summary oddPrimeLeaf225Entries
    (by decide) oddPrimeLeaf225_summary oddPrimeLeaf225_all (by decide)

def oddPrimeLeaf225PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk34Part5, PrimeTable.chunk35Part0, PrimeTable.chunk35Part1, PrimeTable.chunk35Part2]

lemma oddPrimeLeaf225_primes :
    (treeFlatten oddPrimeLeaf225).map (·.p) = oddPrimeLeaf225PrimeParts.flatten := by
  change oddPrimeLeaf225Entries.map (·.p) = oddPrimeLeaf225PrimeParts.flatten
  simp only [oddPrimeLeaf225Entries, oddPrimeLeaf225PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf225Entries0_map, oddPrimeLeaf225Entries1_map, oddPrimeLeaf225Entries2_map, oddPrimeLeaf225Entries3_map]

lemma oddPrimeNode220To225_ok : checkOddPrimeTree oddPrimeNode220To225 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode220To225Summary oddPrimeLeaf220 oddPrimeLeaf225
    (by decide) rfl oddPrimeLeaf220_ok oddPrimeLeaf225_ok

def oddPrimeNode220To225PrimeParts : List (List ℕ) :=
  oddPrimeLeaf220PrimeParts ++ oddPrimeLeaf225PrimeParts

lemma oddPrimeNode220To225_primes :
    (treeFlatten oddPrimeNode220To225).map (·.p) = oddPrimeNode220To225PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode220To225Summary oddPrimeLeaf220 oddPrimeLeaf225
    oddPrimeLeaf220PrimeParts oddPrimeLeaf225PrimeParts
    oddPrimeLeaf220_primes oddPrimeLeaf225_primes

private lemma oddPrimeLeaf230Entries0_map :
    oddPrimeLeaf230Entries0.map (·.p) = PrimeTable.chunk35Part3 := rfl

private lemma oddPrimeLeaf230Entries1_map :
    oddPrimeLeaf230Entries1.map (·.p) = PrimeTable.chunk35Part4 := rfl

private lemma oddPrimeLeaf230Entries2_map :
    oddPrimeLeaf230Entries2.map (·.p) = PrimeTable.chunk36Part0 := rfl

private lemma oddPrimeLeaf230Entries3_map :
    oddPrimeLeaf230Entries3.map (·.p) = PrimeTable.chunk36Part1 := rfl

private def oddPrimeLeaf230Init : TreeSummary :=
  ⟨18691, 18691, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf230Acc1 : TreeSummary :=
  ⟨18691, 18757, 8, ⟨7881340288313086, 8128⟩, ⟨420889270727, 8128⟩, ⟨420911748817, 8128⟩, ⟨1208409404634083625663165, 8112⟩, ⟨1208409404634083626187264, 8112⟩⟩

private lemma oddPrimeLeaf230Entries0Part0_fold :
    oddPrimeLeaf230Entries0Part0.foldl addEntrySummary oddPrimeLeaf230Init = oddPrimeLeaf230Acc1 := rfl

private lemma oddPrimeLeaf230Entries0Part0_all :
    oddPrimeLeaf230Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf230Acc2 : TreeSummary :=
  ⟨18691, 18859, 15, ⟨14747528646549746, 8128⟩, ⟨785972220233, 8128⟩, ⟨786014111268, 8128⟩, ⟨1207959686077013412127973, 8112⟩, ⟨1207959686077013413110293, 8112⟩⟩

private lemma oddPrimeLeaf230Entries0Part1_fold :
    oddPrimeLeaf230Entries0Part1.foldl addEntrySummary oddPrimeLeaf230Acc1 = oddPrimeLeaf230Acc2 := rfl

private lemma oddPrimeLeaf230Entries0Part1_all :
    oddPrimeLeaf230Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf230Acc3 : TreeSummary :=
  ⟨18691, 18959, 23, ⟨22549187492439248, 8128⟩, ⟨1198394438550, 8128⟩, ⟨1198458132820, 8128⟩, ⟨1207448899687520216639293, 8112⟩, ⟨1207448899687520218144881, 8112⟩⟩

private lemma oddPrimeLeaf230Entries1Part0_fold :
    oddPrimeLeaf230Entries1Part0.foldl addEntrySummary oddPrimeLeaf230Acc2 = oddPrimeLeaf230Acc3 := rfl

private lemma oddPrimeLeaf230Entries1Part0_all :
    oddPrimeLeaf230Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf230Acc4 : TreeSummary :=
  ⟨18691, 19009, 27, ⟨26434862306037122, 8128⟩, ⟨1403006197772, 8128⟩, ⟨1403080667056, 8128⟩, ⟨1207194579295481834052005, 8112⟩, ⟨1207194579295481835819063, 8112⟩⟩

private lemma oddPrimeLeaf230Entries1Part1_fold :
    oddPrimeLeaf230Entries1Part1.foldl addEntrySummary oddPrimeLeaf230Acc3 = oddPrimeLeaf230Acc4 := rfl

private lemma oddPrimeLeaf230Entries1Part1_all :
    oddPrimeLeaf230Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf230Acc5 : TreeSummary :=
  ⟨18691, 19081, 35, ⟨34180216967393369, 8128⟩, ⟨1809497054167, 8128⟩, ⟨1809592858014, 8128⟩, ⟨1206687799740225376994825, 8112⟩, ⟨1206687799740225379284493, 8112⟩⟩

private lemma oddPrimeLeaf230Entries2Part0_fold :
    oddPrimeLeaf230Entries2Part0.foldl addEntrySummary oddPrimeLeaf230Acc4 = oddPrimeLeaf230Acc5 := rfl

private lemma oddPrimeLeaf230Entries2Part0_all :
    oddPrimeLeaf230Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf230Acc6 : TreeSummary :=
  ⟨18691, 19181, 42, ⟨40926589286679156, 8128⟩, ⟨2161949978831, 8128⟩, ⟨2162064196994, 8128⟩, ⟨1206246557140259680058417, 8112⟩, ⟨1206246557140259682805013, 8112⟩⟩

private lemma oddPrimeLeaf230Entries2Part1_fold :
    oddPrimeLeaf230Entries2Part1.foldl addEntrySummary oddPrimeLeaf230Acc5 = oddPrimeLeaf230Acc6 := rfl

private lemma oddPrimeLeaf230Entries2Part1_all :
    oddPrimeLeaf230Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf230Entries3_fold :
    oddPrimeLeaf230Entries3.foldl addEntrySummary oddPrimeLeaf230Acc6 = oddPrimeLeaf230Summary := rfl

private lemma oddPrimeLeaf230Entries3_all :
    oddPrimeLeaf230Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf230_summary : leafSummary oddPrimeLeaf230Entries = oddPrimeLeaf230Summary := by
  change oddPrimeLeaf230Entries.foldl addEntrySummary oddPrimeLeaf230Init = oddPrimeLeaf230Summary
  simp only [oddPrimeLeaf230Entries, oddPrimeLeaf230Entries0, oddPrimeLeaf230Entries1, oddPrimeLeaf230Entries2, List.foldl_append,
    oddPrimeLeaf230Entries0Part0_fold, oddPrimeLeaf230Entries0Part1_fold, oddPrimeLeaf230Entries1Part0_fold,
    oddPrimeLeaf230Entries1Part1_fold, oddPrimeLeaf230Entries2Part0_fold, oddPrimeLeaf230Entries2Part1_fold,
    oddPrimeLeaf230Entries3_fold]

private lemma oddPrimeLeaf230_all : oddPrimeLeaf230Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf230Entries, oddPrimeLeaf230Entries0, oddPrimeLeaf230Entries1, oddPrimeLeaf230Entries2, List.all_append,
    oddPrimeLeaf230Entries0Part0_all, oddPrimeLeaf230Entries0Part1_all, oddPrimeLeaf230Entries1Part0_all,
    oddPrimeLeaf230Entries1Part1_all, oddPrimeLeaf230Entries2Part0_all, oddPrimeLeaf230Entries2Part1_all,
    oddPrimeLeaf230Entries3_all, Bool.and_self]

lemma oddPrimeLeaf230_ok : checkOddPrimeTree oddPrimeLeaf230 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf230Summary oddPrimeLeaf230Entries
    (by decide) oddPrimeLeaf230_summary oddPrimeLeaf230_all (by decide)

def oddPrimeLeaf230PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk35Part3, PrimeTable.chunk35Part4, PrimeTable.chunk36Part0, PrimeTable.chunk36Part1]

lemma oddPrimeLeaf230_primes :
    (treeFlatten oddPrimeLeaf230).map (·.p) = oddPrimeLeaf230PrimeParts.flatten := by
  change oddPrimeLeaf230Entries.map (·.p) = oddPrimeLeaf230PrimeParts.flatten
  simp only [oddPrimeLeaf230Entries, oddPrimeLeaf230PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf230Entries0_map, oddPrimeLeaf230Entries1_map, oddPrimeLeaf230Entries2_map, oddPrimeLeaf230Entries3_map]

private lemma oddPrimeLeaf235Entries0_map :
    oddPrimeLeaf235Entries0.map (·.p) = PrimeTable.chunk36Part2 := rfl

private lemma oddPrimeLeaf235Entries1_map :
    oddPrimeLeaf235Entries1.map (·.p) = PrimeTable.chunk36Part3 := rfl

private lemma oddPrimeLeaf235Entries2_map :
    oddPrimeLeaf235Entries2.map (·.p) = PrimeTable.chunk36Part4 := rfl

private lemma oddPrimeLeaf235Entries3_map :
    oddPrimeLeaf235Entries3.map (·.p) = PrimeTable.chunk37Part0 := rfl

private def oddPrimeLeaf235Init : TreeSummary :=
  ⟨19219, 19219, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf235Acc1 : TreeSummary :=
  ⟨19219, 19289, 8, ⟨7665392878560946, 8128⟩, ⟨398141210721, 8128⟩, ⟨398161891313, 8128⟩, ⟨1208423551746099527724688, 8112⟩, ⟨1208423551746099528248792, 8112⟩⟩

private lemma oddPrimeLeaf235Entries0Part0_fold :
    oddPrimeLeaf235Entries0Part0.foldl addEntrySummary oddPrimeLeaf235Init = oddPrimeLeaf235Acc1 := rfl

private lemma oddPrimeLeaf235Entries0Part0_all :
    oddPrimeLeaf235Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf235Acc2 : TreeSummary :=
  ⟨19219, 19381, 15, ⟨14341708026694173, 8128⟩, ⟨743312480478, 8128⟩, ⟨743351007695, 8128⟩, ⟨1207986262371913072540089, 8112⟩, ⟨1207986262371913073522430, 8112⟩⟩

private lemma oddPrimeLeaf235Entries0Part1_fold :
    oddPrimeLeaf235Entries0Part1.foldl addEntrySummary oddPrimeLeaf235Acc1 = oddPrimeLeaf235Acc2 := rfl

private lemma oddPrimeLeaf235Entries0Part1_all :
    oddPrimeLeaf235Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf235Acc3 : TreeSummary :=
  ⟨19219, 19429, 23, ⟨21944208897963698, 8128⟩, ⟨1134947164655, 8128⟩, ⟨1135005867566, 8128⟩, ⟨1207488501853886394648006, 8112⟩, ⟨1207488501853886396153642, 8112⟩⟩

private lemma oddPrimeLeaf235Entries1Part0_fold :
    oddPrimeLeaf235Entries1Part0.foldl addEntrySummary oddPrimeLeaf235Acc2 = oddPrimeLeaf235Acc3 := rfl

private lemma oddPrimeLeaf235Entries1Part0_all :
    oddPrimeLeaf235Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf235Acc4 : TreeSummary :=
  ⟨19219, 19471, 30, ⟨28581973010071199, 8128⟩, ⟨1476143022041, 8128⟩, ⟨1476219264088, 8128⟩, ⟨1207054073540456872148360, 8112⟩, ⟨1207054073540456874111524, 8112⟩⟩

private lemma oddPrimeLeaf235Entries1Part1_fold :
    oddPrimeLeaf235Entries1Part1.foldl addEntrySummary oddPrimeLeaf235Acc3 = oddPrimeLeaf235Acc4 := rfl

private lemma oddPrimeLeaf235Entries1Part1_all :
    oddPrimeLeaf235Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf235Acc5 : TreeSummary :=
  ⟨19219, 19543, 38, ⟨36146776513732485, 8128⟩, ⟨1863903927544, 8128⟩, ⟨1864000046707, 8128⟩, ⟨1206559162960803489027286, 8112⟩, ⟨1206559162960803491512940, 8112⟩⟩

private lemma oddPrimeLeaf235Entries2Part0_fold :
    oddPrimeLeaf235Entries2Part0.foldl addEntrySummary oddPrimeLeaf235Acc4 = oddPrimeLeaf235Acc5 := rfl

private lemma oddPrimeLeaf235Entries2Part0_all :
    oddPrimeLeaf235Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf235Acc6 : TreeSummary :=
  ⟨19219, 19571, 41, ⟨38976032153817582, 8128⟩, ⟨2008541546690, 8128⟩, ⟨2008645060417, 8128⟩, ⟨1206374117308112187101828, 8112⟩, ⟨1206374117308112189783308, 8112⟩⟩

private lemma oddPrimeLeaf235Entries2Part1_fold :
    oddPrimeLeaf235Entries2Part1.foldl addEntrySummary oddPrimeLeaf235Acc5 = oddPrimeLeaf235Acc6 := rfl

private lemma oddPrimeLeaf235Entries2Part1_all :
    oddPrimeLeaf235Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf235Entries3_fold :
    oddPrimeLeaf235Entries3.foldl addEntrySummary oddPrimeLeaf235Acc6 = oddPrimeLeaf235Summary := rfl

private lemma oddPrimeLeaf235Entries3_all :
    oddPrimeLeaf235Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf235_summary : leafSummary oddPrimeLeaf235Entries = oddPrimeLeaf235Summary := by
  change oddPrimeLeaf235Entries.foldl addEntrySummary oddPrimeLeaf235Init = oddPrimeLeaf235Summary
  simp only [oddPrimeLeaf235Entries, oddPrimeLeaf235Entries0, oddPrimeLeaf235Entries1, oddPrimeLeaf235Entries2, List.foldl_append,
    oddPrimeLeaf235Entries0Part0_fold, oddPrimeLeaf235Entries0Part1_fold, oddPrimeLeaf235Entries1Part0_fold,
    oddPrimeLeaf235Entries1Part1_fold, oddPrimeLeaf235Entries2Part0_fold, oddPrimeLeaf235Entries2Part1_fold,
    oddPrimeLeaf235Entries3_fold]

private lemma oddPrimeLeaf235_all : oddPrimeLeaf235Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf235Entries, oddPrimeLeaf235Entries0, oddPrimeLeaf235Entries1, oddPrimeLeaf235Entries2, List.all_append,
    oddPrimeLeaf235Entries0Part0_all, oddPrimeLeaf235Entries0Part1_all, oddPrimeLeaf235Entries1Part0_all,
    oddPrimeLeaf235Entries1Part1_all, oddPrimeLeaf235Entries2Part0_all, oddPrimeLeaf235Entries2Part1_all,
    oddPrimeLeaf235Entries3_all, Bool.and_self]

lemma oddPrimeLeaf235_ok : checkOddPrimeTree oddPrimeLeaf235 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf235Summary oddPrimeLeaf235Entries
    (by decide) oddPrimeLeaf235_summary oddPrimeLeaf235_all (by decide)

def oddPrimeLeaf235PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk36Part2, PrimeTable.chunk36Part3, PrimeTable.chunk36Part4, PrimeTable.chunk37Part0]

lemma oddPrimeLeaf235_primes :
    (treeFlatten oddPrimeLeaf235).map (·.p) = oddPrimeLeaf235PrimeParts.flatten := by
  change oddPrimeLeaf235Entries.map (·.p) = oddPrimeLeaf235PrimeParts.flatten
  simp only [oddPrimeLeaf235Entries, oddPrimeLeaf235PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf235Entries0_map, oddPrimeLeaf235Entries1_map, oddPrimeLeaf235Entries2_map, oddPrimeLeaf235Entries3_map]

lemma oddPrimeNode230To235_ok : checkOddPrimeTree oddPrimeNode230To235 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode230To235Summary oddPrimeLeaf230 oddPrimeLeaf235
    (by decide) rfl oddPrimeLeaf230_ok oddPrimeLeaf235_ok

def oddPrimeNode230To235PrimeParts : List (List ℕ) :=
  oddPrimeLeaf230PrimeParts ++ oddPrimeLeaf235PrimeParts

lemma oddPrimeNode230To235_primes :
    (treeFlatten oddPrimeNode230To235).map (·.p) = oddPrimeNode230To235PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode230To235Summary oddPrimeLeaf230 oddPrimeLeaf235
    oddPrimeLeaf230PrimeParts oddPrimeLeaf235PrimeParts
    oddPrimeLeaf230_primes oddPrimeLeaf235_primes

lemma oddPrimeNode220To235_ok : checkOddPrimeTree oddPrimeNode220To235 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode220To235Summary oddPrimeNode220To225 oddPrimeNode230To235
    (by decide) rfl oddPrimeNode220To225_ok oddPrimeNode230To235_ok

def oddPrimeNode220To235PrimeParts : List (List ℕ) :=
  oddPrimeNode220To225PrimeParts ++ oddPrimeNode230To235PrimeParts

lemma oddPrimeNode220To235_primes :
    (treeFlatten oddPrimeNode220To235).map (·.p) = oddPrimeNode220To235PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode220To235Summary oddPrimeNode220To225 oddPrimeNode230To235
    oddPrimeNode220To225PrimeParts oddPrimeNode230To235PrimeParts
    oddPrimeNode220To225_primes oddPrimeNode230To235_primes

lemma oddPrimeNode200To235_ok : checkOddPrimeTree oddPrimeNode200To235 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode200To235Summary oddPrimeNode200To215 oddPrimeNode220To235
    (by decide) rfl oddPrimeNode200To215_ok oddPrimeNode220To235_ok

def oddPrimeNode200To235PrimeParts : List (List ℕ) :=
  oddPrimeNode200To215PrimeParts ++ oddPrimeNode220To235PrimeParts

lemma oddPrimeNode200To235_primes :
    (treeFlatten oddPrimeNode200To235).map (·.p) = oddPrimeNode200To235PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode200To235Summary oddPrimeNode200To215 oddPrimeNode220To235
    oddPrimeNode200To215PrimeParts oddPrimeNode220To235PrimeParts
    oddPrimeNode200To215_primes oddPrimeNode220To235_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
