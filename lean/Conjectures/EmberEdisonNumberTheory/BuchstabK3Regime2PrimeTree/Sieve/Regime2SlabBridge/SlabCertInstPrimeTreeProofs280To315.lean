import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData280To315

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf280Entries0_map :
    oddPrimeLeaf280Entries0.map (·.p) = PrimeTable.chunk43Part1 := rfl

private lemma oddPrimeLeaf280Entries1_map :
    oddPrimeLeaf280Entries1.map (·.p) = PrimeTable.chunk43Part2 := rfl

private lemma oddPrimeLeaf280Entries2_map :
    oddPrimeLeaf280Entries2.map (·.p) = PrimeTable.chunk43Part3 := rfl

private lemma oddPrimeLeaf280Entries3_map :
    oddPrimeLeaf280Entries3.map (·.p) = PrimeTable.chunk43Part4 := rfl

private def oddPrimeLeaf280Init : TreeSummary :=
  ⟨23269, 23269, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf280Acc1 : TreeSummary :=
  ⟨23269, 23327, 8, ⟨6334329787424298, 8128⟩, ⟨271877502695, 8128⟩, ⟨271889172532, 8128⟩, ⟨1208510755337131695844508, 8112⟩, ⟨1208510755337131696368645, 8112⟩⟩

private lemma oddPrimeLeaf280Entries0Part0_fold :
    oddPrimeLeaf280Entries0Part0.foldl addEntrySummary oddPrimeLeaf280Init = oddPrimeLeaf280Acc1 := rfl

private lemma oddPrimeLeaf280Entries0Part0_all :
    oddPrimeLeaf280Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf280Acc2 : TreeSummary :=
  ⟨23269, 23417, 15, ⟨11860083683414125, 8128⟩, ⟨508331880909, 8128⟩, ⟨508353669392, 8128⟩, ⟨1208148790334478720203275, 8112⟩, ⟨1208148790334478721185739, 8112⟩⟩

private lemma oddPrimeLeaf280Entries0Part1_fold :
    oddPrimeLeaf280Entries0Part1.foldl addEntrySummary oddPrimeLeaf280Acc1 = oddPrimeLeaf280Acc2 := rfl

private lemma oddPrimeLeaf280Entries0Part1_all :
    oddPrimeLeaf280Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf280Acc3 : TreeSummary :=
  ⟨23269, 23537, 23, ⟨18143986302917616, 8128⟩, ⟨775898385617, 8128⟩, ⟨775931567507, 8128⟩, ⟨1207737294519347517542980, 8112⟩, ⟨1207737294519347519048912, 8112⟩⟩

private lemma oddPrimeLeaf280Entries1Part0_fold :
    oddPrimeLeaf280Entries1Part0.foldl addEntrySummary oddPrimeLeaf280Acc2 = oddPrimeLeaf280Acc3 := rfl

private lemma oddPrimeLeaf280Entries1Part0_all :
    oddPrimeLeaf280Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf280Acc4 : TreeSummary :=
  ⟨23269, 23581, 30, ⟨23625101508100779, 8128⟩, ⟨1008547703538, 8128⟩, ⟨1008590760792, 8128⟩, ⟨1207378482996362215922883, 8112⟩, ⟨1207378482996362217886558, 8112⟩⟩

private lemma oddPrimeLeaf280Entries1Part1_fold :
    oddPrimeLeaf280Entries1Part1.foldl addEntrySummary oddPrimeLeaf280Acc3 = oddPrimeLeaf280Acc4 := rfl

private lemma oddPrimeLeaf280Entries1Part1_all :
    oddPrimeLeaf280Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf280Acc5 : TreeSummary :=
  ⟨23269, 23633, 38, ⟨29874662439277896, 8128⟩, ⟨1273197200401, 8128⟩, ⟨1273251465220, 8128⟩, ⟨1206969496616338434966907, 8112⟩, ⟨1206969496616338437453386, 8112⟩⟩

private lemma oddPrimeLeaf280Entries2Part0_fold :
    oddPrimeLeaf280Entries2Part0.foldl addEntrySummary oddPrimeLeaf280Acc4 = oddPrimeLeaf280Acc5 := rfl

private lemma oddPrimeLeaf280Entries2Part0_all :
    oddPrimeLeaf280Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf280Acc6 : TreeSummary :=
  ⟨23269, 23719, 45, ⟨35327409333176751, 8128⟩, ⟨1503444640672, 8128⟩, ⟨1503508628323, 8128⟩, ⟨1206612768867176070970374, 8112⟩, ⟨1206612768867176073914020, 8112⟩⟩

private lemma oddPrimeLeaf280Entries2Part1_fold :
    oddPrimeLeaf280Entries2Part1.foldl addEntrySummary oddPrimeLeaf280Acc5 = oddPrimeLeaf280Acc6 := rfl

private lemma oddPrimeLeaf280Entries2Part1_all :
    oddPrimeLeaf280Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf280Entries3_fold :
    oddPrimeLeaf280Entries3.foldl addEntrySummary oddPrimeLeaf280Acc6 = oddPrimeLeaf280Summary := rfl

private lemma oddPrimeLeaf280Entries3_all :
    oddPrimeLeaf280Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf280_summary : leafSummary oddPrimeLeaf280Entries = oddPrimeLeaf280Summary := by
  change oddPrimeLeaf280Entries.foldl addEntrySummary oddPrimeLeaf280Init = oddPrimeLeaf280Summary
  simp only [oddPrimeLeaf280Entries, oddPrimeLeaf280Entries0, oddPrimeLeaf280Entries1, oddPrimeLeaf280Entries2, List.foldl_append,
    oddPrimeLeaf280Entries0Part0_fold, oddPrimeLeaf280Entries0Part1_fold, oddPrimeLeaf280Entries1Part0_fold,
    oddPrimeLeaf280Entries1Part1_fold, oddPrimeLeaf280Entries2Part0_fold, oddPrimeLeaf280Entries2Part1_fold,
    oddPrimeLeaf280Entries3_fold]

private lemma oddPrimeLeaf280_all : oddPrimeLeaf280Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf280Entries, oddPrimeLeaf280Entries0, oddPrimeLeaf280Entries1, oddPrimeLeaf280Entries2, List.all_append,
    oddPrimeLeaf280Entries0Part0_all, oddPrimeLeaf280Entries0Part1_all, oddPrimeLeaf280Entries1Part0_all,
    oddPrimeLeaf280Entries1Part1_all, oddPrimeLeaf280Entries2Part0_all, oddPrimeLeaf280Entries2Part1_all,
    oddPrimeLeaf280Entries3_all, Bool.and_self]

lemma oddPrimeLeaf280_ok : checkOddPrimeTree oddPrimeLeaf280 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf280Summary oddPrimeLeaf280Entries
    (by decide) oddPrimeLeaf280_summary oddPrimeLeaf280_all (by decide)

def oddPrimeLeaf280PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk43Part1, PrimeTable.chunk43Part2, PrimeTable.chunk43Part3, PrimeTable.chunk43Part4]

lemma oddPrimeLeaf280_primes :
    (treeFlatten oddPrimeLeaf280).map (·.p) = oddPrimeLeaf280PrimeParts.flatten := by
  change oddPrimeLeaf280Entries.map (·.p) = oddPrimeLeaf280PrimeParts.flatten
  simp only [oddPrimeLeaf280Entries, oddPrimeLeaf280PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf280Entries0_map, oddPrimeLeaf280Entries1_map, oddPrimeLeaf280Entries2_map, oddPrimeLeaf280Entries3_map]

private lemma oddPrimeLeaf285Entries0_map :
    oddPrimeLeaf285Entries0.map (·.p) = PrimeTable.chunk43Part5 := rfl

private lemma oddPrimeLeaf285Entries1_map :
    oddPrimeLeaf285Entries1.map (·.p) = PrimeTable.chunk44Part0 := rfl

private lemma oddPrimeLeaf285Entries2_map :
    oddPrimeLeaf285Entries2.map (·.p) = PrimeTable.chunk44Part1 := rfl

private lemma oddPrimeLeaf285Entries3_map :
    oddPrimeLeaf285Entries3.map (·.p) = PrimeTable.chunk44Part2 := rfl

private def oddPrimeLeaf285Init : TreeSummary :=
  ⟨23743, 23743, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf285Acc1 : TreeSummary :=
  ⟨23743, 23743, 1, ⟨776966728738504, 8128⟩, ⟨32724033557, 8128⟩, ⟨32725411876, 8128⟩, ⟨18445967106980813112, 8128⟩, ⟨18445967106980813113, 8128⟩⟩

private lemma oddPrimeLeaf285Entries0_fold :
    oddPrimeLeaf285Entries0.foldl addEntrySummary oddPrimeLeaf285Init = oddPrimeLeaf285Acc1 := rfl

private lemma oddPrimeLeaf285Entries0_all :
    oddPrimeLeaf285Entries0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf285Acc2 : TreeSummary :=
  ⟨23743, 23813, 9, ⟨6984208860512739, 8128⟩, ⟨293801726328, 8128⟩, ⟨293814086091, 8128⟩, ⟨1208468179516705036196924, 8112⟩, ⟨1208468179516705036786558, 8112⟩⟩

private lemma oddPrimeLeaf285Entries1Part0_fold :
    oddPrimeLeaf285Entries1Part0.foldl addEntrySummary oddPrimeLeaf285Acc1 = oddPrimeLeaf285Acc2 := rfl

private lemma oddPrimeLeaf285Entries1Part0_all :
    oddPrimeLeaf285Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf285Acc3 : TreeSummary :=
  ⟨23743, 23873, 16, ⟨12399908518185624, 8128⟩, ⟨520931190099, 8128⟩, ⟨520953075869, 8128⟩, ⟨1208113435217793044742169, 8112⟩, ⟨1208113435217793045790099, 8112⟩⟩

private lemma oddPrimeLeaf285Entries1Part1_fold :
    oddPrimeLeaf285Entries1Part1.foldl addEntrySummary oddPrimeLeaf285Acc2 = oddPrimeLeaf285Acc3 := rfl

private lemma oddPrimeLeaf285Entries1Part1_all :
    oddPrimeLeaf285Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf285Acc4 : TreeSummary :=
  ⟨23743, 23929, 24, ⟨18574036816292078, 8128⟩, ⟨779230712541, 8128⟩, ⟨779263404931, 8128⟩, ⟨1207709138656232565150339, 8112⟩, ⟨1207709138656232566721708, 8112⟩⟩

private lemma oddPrimeLeaf285Entries2Part0_fold :
    oddPrimeLeaf285Entries2Part0.foldl addEntrySummary oddPrimeLeaf285Acc3 = oddPrimeLeaf285Acc4 := rfl

private lemma oddPrimeLeaf285Entries2Part0_all :
    oddPrimeLeaf285Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf285Acc5 : TreeSummary :=
  ⟨23743, 24007, 31, ⟨23958185470457457, 8128⟩, ⟨1003721443258, 8128⟩, ⟨1003763496128, 8128⟩, ⟨1207356682300137129864911, 8112⟩, ⟨1207356682300137131894004, 8112⟩⟩

private lemma oddPrimeLeaf285Entries2Part1_fold :
    oddPrimeLeaf285Entries2Part1.foldl addEntrySummary oddPrimeLeaf285Acc4 = oddPrimeLeaf285Acc5 := rfl

private lemma oddPrimeLeaf285Entries2Part1_all :
    oddPrimeLeaf285Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf285Acc6 : TreeSummary :=
  ⟨23743, 24077, 39, ⟨30095469379146352, 8128⟩, ⟨1258947478673, 8128⟩, ⟨1259000145861, 8128⟩, ⟨1206955049782579124586175, 8112⟩, ⟨1206955049782579127138058, 8112⟩⟩

private lemma oddPrimeLeaf285Entries3Part0_fold :
    oddPrimeLeaf285Entries3Part0.foldl addEntrySummary oddPrimeLeaf285Acc5 = oddPrimeLeaf285Acc6 := rfl

private lemma oddPrimeLeaf285Entries3Part0_all :
    oddPrimeLeaf285Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf285Entries3Part1_fold :
    oddPrimeLeaf285Entries3Part1.foldl addEntrySummary oddPrimeLeaf285Acc6 = oddPrimeLeaf285Summary := rfl

private lemma oddPrimeLeaf285Entries3Part1_all :
    oddPrimeLeaf285Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf285_summary : leafSummary oddPrimeLeaf285Entries = oddPrimeLeaf285Summary := by
  change oddPrimeLeaf285Entries.foldl addEntrySummary oddPrimeLeaf285Init = oddPrimeLeaf285Summary
  simp only [oddPrimeLeaf285Entries, oddPrimeLeaf285Entries1, oddPrimeLeaf285Entries2, oddPrimeLeaf285Entries3, List.foldl_append,
    oddPrimeLeaf285Entries0_fold, oddPrimeLeaf285Entries1Part0_fold, oddPrimeLeaf285Entries1Part1_fold,
    oddPrimeLeaf285Entries2Part0_fold, oddPrimeLeaf285Entries2Part1_fold, oddPrimeLeaf285Entries3Part0_fold,
    oddPrimeLeaf285Entries3Part1_fold]

private lemma oddPrimeLeaf285_all : oddPrimeLeaf285Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf285Entries, oddPrimeLeaf285Entries1, oddPrimeLeaf285Entries2, oddPrimeLeaf285Entries3, List.all_append,
    oddPrimeLeaf285Entries0_all, oddPrimeLeaf285Entries1Part0_all, oddPrimeLeaf285Entries1Part1_all,
    oddPrimeLeaf285Entries2Part0_all, oddPrimeLeaf285Entries2Part1_all, oddPrimeLeaf285Entries3Part0_all,
    oddPrimeLeaf285Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf285_ok : checkOddPrimeTree oddPrimeLeaf285 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf285Summary oddPrimeLeaf285Entries
    (by decide) oddPrimeLeaf285_summary oddPrimeLeaf285_all (by decide)

def oddPrimeLeaf285PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk43Part5, PrimeTable.chunk44Part0, PrimeTable.chunk44Part1, PrimeTable.chunk44Part2]

lemma oddPrimeLeaf285_primes :
    (treeFlatten oddPrimeLeaf285).map (·.p) = oddPrimeLeaf285PrimeParts.flatten := by
  change oddPrimeLeaf285Entries.map (·.p) = oddPrimeLeaf285PrimeParts.flatten
  simp only [oddPrimeLeaf285Entries, oddPrimeLeaf285PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf285Entries0_map, oddPrimeLeaf285Entries1_map, oddPrimeLeaf285Entries2_map, oddPrimeLeaf285Entries3_map]

lemma oddPrimeNode280To285_ok : checkOddPrimeTree oddPrimeNode280To285 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode280To285Summary oddPrimeLeaf280 oddPrimeLeaf285
    (by decide) rfl oddPrimeLeaf280_ok oddPrimeLeaf285_ok

def oddPrimeNode280To285PrimeParts : List (List ℕ) :=
  oddPrimeLeaf280PrimeParts ++ oddPrimeLeaf285PrimeParts

lemma oddPrimeNode280To285_primes :
    (treeFlatten oddPrimeNode280To285).map (·.p) = oddPrimeNode280To285PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode280To285Summary oddPrimeLeaf280 oddPrimeLeaf285
    oddPrimeLeaf280PrimeParts oddPrimeLeaf285PrimeParts
    oddPrimeLeaf280_primes oddPrimeLeaf285_primes

private lemma oddPrimeLeaf290Entries0_map :
    oddPrimeLeaf290Entries0.map (·.p) = PrimeTable.chunk44Part3 := rfl

private lemma oddPrimeLeaf290Entries1_map :
    oddPrimeLeaf290Entries1.map (·.p) = PrimeTable.chunk45Part0 := rfl

private lemma oddPrimeLeaf290Entries2_map :
    oddPrimeLeaf290Entries2.map (·.p) = PrimeTable.chunk45Part1 := rfl

private lemma oddPrimeLeaf290Entries3_map :
    oddPrimeLeaf290Entries3.map (·.p) = PrimeTable.chunk45Part2 := rfl

private def oddPrimeLeaf290Init : TreeSummary :=
  ⟨24121, 24121, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf290Acc1 : TreeSummary :=
  ⟨24121, 24197, 8, ⟨6108832189173108, 8128⟩, ⟨252865265618, 8128⟩, ⟨252875733012, 8128⟩, ⟨1208525529187029458999174, 8112⟩, ⟨1208525529187029459523316, 8112⟩⟩

private lemma oddPrimeLeaf290Entries0Part0_fold :
    oddPrimeLeaf290Entries0Part0.foldl addEntrySummary oddPrimeLeaf290Init = oddPrimeLeaf290Acc1 := rfl

private lemma oddPrimeLeaf290Entries0Part0_all :
    oddPrimeLeaf290Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf290Acc2 : TreeSummary :=
  ⟨24121, 24281, 15, ⟨11436306497163732, 8128⟩, ⟨472655013264, 8128⟩, ⟨472674548665, 8128⟩, ⟨1208176546632723691110113, 8112⟩, ⟨1208176546632723692092597, 8112⟩⟩

private lemma oddPrimeLeaf290Entries0Part1_fold :
    oddPrimeLeaf290Entries0Part1.foldl addEntrySummary oddPrimeLeaf290Acc1 = oddPrimeLeaf290Acc2 := rfl

private lemma oddPrimeLeaf290Entries0Part1_all :
    oddPrimeLeaf290Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf290Acc3 : TreeSummary :=
  ⟨24121, 24391, 23, ⟨17495351676462186, 8128⟩, ⟨721415437187, 8128⟩, ⟨721445186137, 8128⟩, ⟨1207779764177076767614780, 8112⟩, ⟨1207779764177076769120761, 8112⟩⟩

private lemma oddPrimeLeaf290Entries1Part0_fold :
    oddPrimeLeaf290Entries1Part0.foldl addEntrySummary oddPrimeLeaf290Acc2 = oddPrimeLeaf290Acc3 := rfl

private lemma oddPrimeLeaf290Entries1Part0_all :
    oddPrimeLeaf290Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf290Acc4 : TreeSummary :=
  ⟨24121, 24469, 30, ⟨22781140682013160, 8128⟩, ⟨937779135597, 8128⟩, ⟨937817741352, 8128⟩, ⟨1207433725600511592028050, 8112⟩, ⟨1207433725600511593991811, 8112⟩⟩

private lemma oddPrimeLeaf290Entries1Part1_fold :
    oddPrimeLeaf290Entries1Part1.foldl addEntrySummary oddPrimeLeaf290Acc3 = oddPrimeLeaf290Acc4 := rfl

private lemma oddPrimeLeaf290Entries1Part1_all :
    oddPrimeLeaf290Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf290Acc5 : TreeSummary :=
  ⟨24121, 24547, 38, ⟨28802176912332106, 8128⟩, ⟨1183428398369, 8128⟩, ⟨1183477026664, 8128⟩, ⟨1207039674265285724243156, 8112⟩, ⟨1207039674265285726729776, 8112⟩⟩

private lemma oddPrimeLeaf290Entries2Part0_fold :
    oddPrimeLeaf290Entries2Part0.foldl addEntrySummary oddPrimeLeaf290Acc4 = oddPrimeLeaf290Acc5 := rfl

private lemma oddPrimeLeaf290Entries2Part0_all :
    oddPrimeLeaf290Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf290Acc6 : TreeSummary :=
  ⟨24121, 24659, 45, ⟨34050285287191192, 8128⟩, ⟨1396718653350, 8128⟩, ⟨1396775950421, 8128⟩, ⟨1206696312712089463601563, 8112⟩, ⟨1206696312712089466545408, 8112⟩⟩

private lemma oddPrimeLeaf290Entries2Part1_fold :
    oddPrimeLeaf290Entries2Part1.foldl addEntrySummary oddPrimeLeaf290Acc5 = oddPrimeLeaf290Acc6 := rfl

private lemma oddPrimeLeaf290Entries2Part1_all :
    oddPrimeLeaf290Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf290Entries3_fold :
    oddPrimeLeaf290Entries3.foldl addEntrySummary oddPrimeLeaf290Acc6 = oddPrimeLeaf290Summary := rfl

private lemma oddPrimeLeaf290Entries3_all :
    oddPrimeLeaf290Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf290_summary : leafSummary oddPrimeLeaf290Entries = oddPrimeLeaf290Summary := by
  change oddPrimeLeaf290Entries.foldl addEntrySummary oddPrimeLeaf290Init = oddPrimeLeaf290Summary
  simp only [oddPrimeLeaf290Entries, oddPrimeLeaf290Entries0, oddPrimeLeaf290Entries1, oddPrimeLeaf290Entries2, List.foldl_append,
    oddPrimeLeaf290Entries0Part0_fold, oddPrimeLeaf290Entries0Part1_fold, oddPrimeLeaf290Entries1Part0_fold,
    oddPrimeLeaf290Entries1Part1_fold, oddPrimeLeaf290Entries2Part0_fold, oddPrimeLeaf290Entries2Part1_fold,
    oddPrimeLeaf290Entries3_fold]

private lemma oddPrimeLeaf290_all : oddPrimeLeaf290Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf290Entries, oddPrimeLeaf290Entries0, oddPrimeLeaf290Entries1, oddPrimeLeaf290Entries2, List.all_append,
    oddPrimeLeaf290Entries0Part0_all, oddPrimeLeaf290Entries0Part1_all, oddPrimeLeaf290Entries1Part0_all,
    oddPrimeLeaf290Entries1Part1_all, oddPrimeLeaf290Entries2Part0_all, oddPrimeLeaf290Entries2Part1_all,
    oddPrimeLeaf290Entries3_all, Bool.and_self]

lemma oddPrimeLeaf290_ok : checkOddPrimeTree oddPrimeLeaf290 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf290Summary oddPrimeLeaf290Entries
    (by decide) oddPrimeLeaf290_summary oddPrimeLeaf290_all (by decide)

def oddPrimeLeaf290PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk44Part3, PrimeTable.chunk45Part0, PrimeTable.chunk45Part1, PrimeTable.chunk45Part2]

lemma oddPrimeLeaf290_primes :
    (treeFlatten oddPrimeLeaf290).map (·.p) = oddPrimeLeaf290PrimeParts.flatten := by
  change oddPrimeLeaf290Entries.map (·.p) = oddPrimeLeaf290PrimeParts.flatten
  simp only [oddPrimeLeaf290Entries, oddPrimeLeaf290PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf290Entries0_map, oddPrimeLeaf290Entries1_map, oddPrimeLeaf290Entries2_map, oddPrimeLeaf290Entries3_map]

private lemma oddPrimeLeaf295Entries0_map :
    oddPrimeLeaf295Entries0.map (·.p) = PrimeTable.chunk45Part3 := rfl

private lemma oddPrimeLeaf295Entries1_map :
    oddPrimeLeaf295Entries1.map (·.p) = PrimeTable.chunk45Part4 := rfl

private lemma oddPrimeLeaf295Entries2_map :
    oddPrimeLeaf295Entries2.map (·.p) = PrimeTable.chunk46Part0 := rfl

private lemma oddPrimeLeaf295Entries3_map :
    oddPrimeLeaf295Entries3.map (·.p) = PrimeTable.chunk46Part1 := rfl

private def oddPrimeLeaf295Init : TreeSummary :=
  ⟨24677, 24677, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf295Acc1 : TreeSummary :=
  ⟨24677, 24763, 8, ⟨5971821840997637, 8128⟩, ⟨241650132012, 8128⟩, ⟨241659910808, 8128⟩, ⟨1208534505724862696956894, 8112⟩, ⟨1208534505724862697481040, 8112⟩⟩

private lemma oddPrimeLeaf295Entries0Part0_fold :
    oddPrimeLeaf295Entries0Part0.foldl addEntrySummary oddPrimeLeaf295Init = oddPrimeLeaf295Acc1 := rfl

private lemma oddPrimeLeaf295Entries0Part0_all :
    oddPrimeLeaf295Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf295Acc2 : TreeSummary :=
  ⟨24677, 24841, 15, ⟨11178448607864331, 8128⟩, ⟨451581816907, 8128⟩, ⟨451600060519, 8128⟩, ⟨1208193435941858517783002, 8112⟩, ⟨1208193435941858518765499, 8112⟩⟩

private lemma oddPrimeLeaf295Entries0Part1_fold :
    oddPrimeLeaf295Entries0Part1.foldl addEntrySummary oddPrimeLeaf295Acc1 = oddPrimeLeaf295Acc2 := rfl

private lemma oddPrimeLeaf295Entries0Part1_all :
    oddPrimeLeaf295Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf295Acc3 : TreeSummary :=
  ⟨24677, 24919, 23, ⟨17109348394750385, 8128⟩, ⟨689931475585, 8128⟩, ⟨689959298334, 8128⟩, ⟨1207805038601856908102406, 8112⟩, ⟨1207805038601856909608416, 8112⟩⟩

private lemma oddPrimeLeaf295Entries1Part0_fold :
    oddPrimeLeaf295Entries1Part0.foldl addEntrySummary oddPrimeLeaf295Acc2 = oddPrimeLeaf295Acc3 := rfl

private lemma oddPrimeLeaf295Entries1Part0_all :
    oddPrimeLeaf295Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf295Acc4 : TreeSummary :=
  ⟨24677, 24977, 29, ⟨21544612017828216, 8128⟩, ⟨867657382892, 8128⟩, ⟨867692327604, 8128⟩, ⟨1207514667732505399566979, 8112⟩, ⟨1207514667732505401465407, 8112⟩⟩

private lemma oddPrimeLeaf295Entries1Part1_fold :
    oddPrimeLeaf295Entries1Part1.foldl addEntrySummary oddPrimeLeaf295Acc3 = oddPrimeLeaf295Acc4 := rfl

private lemma oddPrimeLeaf295Entries1Part1_all :
    oddPrimeLeaf295Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf295Acc5 : TreeSummary :=
  ⟨24677, 25073, 37, ⟨27441563609227736, 8128⟩, ⟨1103286349461, 8128⟩, ⟨1103330709767, 8128⟩, ⟨1207128710204419903790766, 8112⟩, ⟨1207128710204419906212126, 8112⟩⟩

private lemma oddPrimeLeaf295Entries2Part0_fold :
    oddPrimeLeaf295Entries2Part0.foldl addEntrySummary oddPrimeLeaf295Acc4 = oddPrimeLeaf295Acc5 := rfl

private lemma oddPrimeLeaf295Entries2Part0_all :
    oddPrimeLeaf295Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf295Acc6 : TreeSummary :=
  ⟨24677, 25147, 44, ⟨32583150280900503, 8128⟩, ⟨1308005983528, 8128⟩, ⟨1308058495367, 8128⟩, ⟨1206792292269966192160496, 8112⟩, ⟨1206792292269966195039149, 8112⟩⟩

private lemma oddPrimeLeaf295Entries2Part1_fold :
    oddPrimeLeaf295Entries2Part1.foldl addEntrySummary oddPrimeLeaf295Acc5 = oddPrimeLeaf295Acc6 := rfl

private lemma oddPrimeLeaf295Entries2Part1_all :
    oddPrimeLeaf295Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf295Entries3_fold :
    oddPrimeLeaf295Entries3.foldl addEntrySummary oddPrimeLeaf295Acc6 = oddPrimeLeaf295Summary := rfl

private lemma oddPrimeLeaf295Entries3_all :
    oddPrimeLeaf295Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf295_summary : leafSummary oddPrimeLeaf295Entries = oddPrimeLeaf295Summary := by
  change oddPrimeLeaf295Entries.foldl addEntrySummary oddPrimeLeaf295Init = oddPrimeLeaf295Summary
  simp only [oddPrimeLeaf295Entries, oddPrimeLeaf295Entries0, oddPrimeLeaf295Entries1, oddPrimeLeaf295Entries2, List.foldl_append,
    oddPrimeLeaf295Entries0Part0_fold, oddPrimeLeaf295Entries0Part1_fold, oddPrimeLeaf295Entries1Part0_fold,
    oddPrimeLeaf295Entries1Part1_fold, oddPrimeLeaf295Entries2Part0_fold, oddPrimeLeaf295Entries2Part1_fold,
    oddPrimeLeaf295Entries3_fold]

private lemma oddPrimeLeaf295_all : oddPrimeLeaf295Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf295Entries, oddPrimeLeaf295Entries0, oddPrimeLeaf295Entries1, oddPrimeLeaf295Entries2, List.all_append,
    oddPrimeLeaf295Entries0Part0_all, oddPrimeLeaf295Entries0Part1_all, oddPrimeLeaf295Entries1Part0_all,
    oddPrimeLeaf295Entries1Part1_all, oddPrimeLeaf295Entries2Part0_all, oddPrimeLeaf295Entries2Part1_all,
    oddPrimeLeaf295Entries3_all, Bool.and_self]

lemma oddPrimeLeaf295_ok : checkOddPrimeTree oddPrimeLeaf295 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf295Summary oddPrimeLeaf295Entries
    (by decide) oddPrimeLeaf295_summary oddPrimeLeaf295_all (by decide)

def oddPrimeLeaf295PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk45Part3, PrimeTable.chunk45Part4, PrimeTable.chunk46Part0, PrimeTable.chunk46Part1]

lemma oddPrimeLeaf295_primes :
    (treeFlatten oddPrimeLeaf295).map (·.p) = oddPrimeLeaf295PrimeParts.flatten := by
  change oddPrimeLeaf295Entries.map (·.p) = oddPrimeLeaf295PrimeParts.flatten
  simp only [oddPrimeLeaf295Entries, oddPrimeLeaf295PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf295Entries0_map, oddPrimeLeaf295Entries1_map, oddPrimeLeaf295Entries2_map, oddPrimeLeaf295Entries3_map]

lemma oddPrimeNode290To295_ok : checkOddPrimeTree oddPrimeNode290To295 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode290To295Summary oddPrimeLeaf290 oddPrimeLeaf295
    (by decide) rfl oddPrimeLeaf290_ok oddPrimeLeaf295_ok

def oddPrimeNode290To295PrimeParts : List (List ℕ) :=
  oddPrimeLeaf290PrimeParts ++ oddPrimeLeaf295PrimeParts

lemma oddPrimeNode290To295_primes :
    (treeFlatten oddPrimeNode290To295).map (·.p) = oddPrimeNode290To295PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode290To295Summary oddPrimeLeaf290 oddPrimeLeaf295
    oddPrimeLeaf290PrimeParts oddPrimeLeaf295PrimeParts
    oddPrimeLeaf290_primes oddPrimeLeaf295_primes

lemma oddPrimeNode280To295_ok : checkOddPrimeTree oddPrimeNode280To295 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode280To295Summary oddPrimeNode280To285 oddPrimeNode290To295
    (by decide) rfl oddPrimeNode280To285_ok oddPrimeNode290To295_ok

def oddPrimeNode280To295PrimeParts : List (List ℕ) :=
  oddPrimeNode280To285PrimeParts ++ oddPrimeNode290To295PrimeParts

lemma oddPrimeNode280To295_primes :
    (treeFlatten oddPrimeNode280To295).map (·.p) = oddPrimeNode280To295PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode280To295Summary oddPrimeNode280To285 oddPrimeNode290To295
    oddPrimeNode280To285PrimeParts oddPrimeNode290To295PrimeParts
    oddPrimeNode280To285_primes oddPrimeNode290To295_primes

private lemma oddPrimeLeaf300Entries0_map :
    oddPrimeLeaf300Entries0.map (·.p) = PrimeTable.chunk46Part2 := rfl

private lemma oddPrimeLeaf300Entries1_map :
    oddPrimeLeaf300Entries1.map (·.p) = PrimeTable.chunk46Part3 := rfl

private lemma oddPrimeLeaf300Entries2_map :
    oddPrimeLeaf300Entries2.map (·.p) = PrimeTable.chunk46Part4 := rfl

private lemma oddPrimeLeaf300Entries3_map :
    oddPrimeLeaf300Entries3.map (·.p) = PrimeTable.chunk47Part0 := rfl

private def oddPrimeLeaf300Init : TreeSummary :=
  ⟨25169, 25169, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf300Acc1 : TreeSummary :=
  ⟨25169, 25243, 8, ⟨5855187246644274, 8128⟩, ⟨232303196460, 8128⟩, ⟨232312413414, 8128⟩, ⟨1208542147345819923830973, 8112⟩, ⟨1208542147345819924355121, 8112⟩⟩

private lemma oddPrimeLeaf300Entries0Part0_fold :
    oddPrimeLeaf300Entries0Part0.foldl addEntrySummary oddPrimeLeaf300Init = oddPrimeLeaf300Acc1 := rfl

private lemma oddPrimeLeaf300Entries0Part0_all :
    oddPrimeLeaf300Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf300Acc2 : TreeSummary :=
  ⟨25169, 25309, 15, ⟨10962668574587747, 8128⟩, ⟨434316089021, 8128⟩, ⟨434333296384, 8128⟩, ⟨1208207569383234323272467, 8112⟩, ⟨1208207569383234324254976, 8112⟩⟩

private lemma oddPrimeLeaf300Entries0Part1_fold :
    oddPrimeLeaf300Entries0Part1.foldl addEntrySummary oddPrimeLeaf300Acc1 = oddPrimeLeaf300Acc2 := rfl

private lemma oddPrimeLeaf300Entries0Part1_all :
    oddPrimeLeaf300Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf300Acc3 : TreeSummary :=
  ⟨25169, 25391, 23, ⟨16783211644696052, 8128⟩, ⟨663878332146, 8128⟩, ⟨663904593810, 8128⟩, ⟨1207826393526389212492130, 8112⟩, ⟨1207826393526389213998170, 8112⟩⟩

private lemma oddPrimeLeaf300Entries1Part0_fold :
    oddPrimeLeaf300Entries1Part0.foldl addEntrySummary oddPrimeLeaf300Acc2 = oddPrimeLeaf300Acc3 := rfl

private lemma oddPrimeLeaf300Entries1Part0_all :
    oddPrimeLeaf300Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf300Acc4 : TreeSummary :=
  ⟨25169, 25457, 30, ⟨21860337838700172, 8128⟩, ⟨863497069581, 8128⟩, ⟨863531180023, 8128⟩, ⟨1207494000790796291646849, 8112⟩, ⟨1207494000790796293610708, 8112⟩⟩

private lemma oddPrimeLeaf300Entries1Part1_fold :
    oddPrimeLeaf300Entries1Part1.foldl addEntrySummary oddPrimeLeaf300Acc3 = oddPrimeLeaf300Acc4 := rfl

private lemma oddPrimeLeaf300Entries1Part1_all :
    oddPrimeLeaf300Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf300Acc5 : TreeSummary :=
  ⟨25169, 25577, 38, ⟨27643768169728594, 8128⟩, ⟨1090141705578, 8128⟩, ⟨1090184698282, 8128⟩, ⟨1207115478728088152223561, 8112⟩, ⟨1207115478728088154710336, 8112⟩⟩

private lemma oddPrimeLeaf300Entries2Part0_fold :
    oddPrimeLeaf300Entries2Part0.foldl addEntrySummary oddPrimeLeaf300Acc4 = oddPrimeLeaf300Acc5 := rfl

private lemma oddPrimeLeaf300Entries2Part0_all :
    oddPrimeLeaf300Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf300Acc6 : TreeSummary :=
  ⟨25169, 25603, 43, ⟨31248056298423952, 8128⟩, ⟨1230983764605, 8128⟩, ⟨1231032261104, 8128⟩, ⟨1206879640254514661529364, 8112⟩, ⟨1206879640254514664342795, 8112⟩⟩

private lemma oddPrimeLeaf300Entries2Part1_fold :
    oddPrimeLeaf300Entries2Part1.foldl addEntrySummary oddPrimeLeaf300Acc5 = oddPrimeLeaf300Acc6 := rfl

private lemma oddPrimeLeaf300Entries2Part1_all :
    oddPrimeLeaf300Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf300Entries3_fold :
    oddPrimeLeaf300Entries3.foldl addEntrySummary oddPrimeLeaf300Acc6 = oddPrimeLeaf300Summary := rfl

private lemma oddPrimeLeaf300Entries3_all :
    oddPrimeLeaf300Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf300_summary : leafSummary oddPrimeLeaf300Entries = oddPrimeLeaf300Summary := by
  change oddPrimeLeaf300Entries.foldl addEntrySummary oddPrimeLeaf300Init = oddPrimeLeaf300Summary
  simp only [oddPrimeLeaf300Entries, oddPrimeLeaf300Entries0, oddPrimeLeaf300Entries1, oddPrimeLeaf300Entries2, List.foldl_append,
    oddPrimeLeaf300Entries0Part0_fold, oddPrimeLeaf300Entries0Part1_fold, oddPrimeLeaf300Entries1Part0_fold,
    oddPrimeLeaf300Entries1Part1_fold, oddPrimeLeaf300Entries2Part0_fold, oddPrimeLeaf300Entries2Part1_fold,
    oddPrimeLeaf300Entries3_fold]

private lemma oddPrimeLeaf300_all : oddPrimeLeaf300Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf300Entries, oddPrimeLeaf300Entries0, oddPrimeLeaf300Entries1, oddPrimeLeaf300Entries2, List.all_append,
    oddPrimeLeaf300Entries0Part0_all, oddPrimeLeaf300Entries0Part1_all, oddPrimeLeaf300Entries1Part0_all,
    oddPrimeLeaf300Entries1Part1_all, oddPrimeLeaf300Entries2Part0_all, oddPrimeLeaf300Entries2Part1_all,
    oddPrimeLeaf300Entries3_all, Bool.and_self]

lemma oddPrimeLeaf300_ok : checkOddPrimeTree oddPrimeLeaf300 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf300Summary oddPrimeLeaf300Entries
    (by decide) oddPrimeLeaf300_summary oddPrimeLeaf300_all (by decide)

def oddPrimeLeaf300PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk46Part2, PrimeTable.chunk46Part3, PrimeTable.chunk46Part4, PrimeTable.chunk47Part0]

lemma oddPrimeLeaf300_primes :
    (treeFlatten oddPrimeLeaf300).map (·.p) = oddPrimeLeaf300PrimeParts.flatten := by
  change oddPrimeLeaf300Entries.map (·.p) = oddPrimeLeaf300PrimeParts.flatten
  simp only [oddPrimeLeaf300Entries, oddPrimeLeaf300PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf300Entries0_map, oddPrimeLeaf300Entries1_map, oddPrimeLeaf300Entries2_map, oddPrimeLeaf300Entries3_map]

private lemma oddPrimeLeaf305Entries0_map :
    oddPrimeLeaf305Entries0.map (·.p) = PrimeTable.chunk47Part1 := rfl

private lemma oddPrimeLeaf305Entries1_map :
    oddPrimeLeaf305Entries1.map (·.p) = PrimeTable.chunk47Part2 := rfl

private lemma oddPrimeLeaf305Entries2_map :
    oddPrimeLeaf305Entries2.map (·.p) = PrimeTable.chunk47Part3 := rfl

private lemma oddPrimeLeaf305Entries3_map :
    oddPrimeLeaf305Entries3.map (·.p) = PrimeTable.chunk47Part4 := rfl

private def oddPrimeLeaf305Init : TreeSummary :=
  ⟨25639, 25639, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf305Acc1 : TreeSummary :=
  ⟨25639, 25703, 8, ⟨5749283748562141, 8128⟩, ⟨223975828623, 8128⟩, ⟨223984554432, 8128⟩, ⟨1208549085927521847322411, 8112⟩, ⟨1208549085927521847846563, 8112⟩⟩

private lemma oddPrimeLeaf305Entries0Part0_fold :
    oddPrimeLeaf305Entries0Part0.foldl addEntrySummary oddPrimeLeaf305Init = oddPrimeLeaf305Acc1 := rfl

private lemma oddPrimeLeaf305Entries0Part0_all :
    oddPrimeLeaf305Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf305Acc2 : TreeSummary :=
  ⟨25639, 25771, 15, ⟨10764658339241418, 8128⟩, ⟨418768367280, 8128⟩, ⟨418784658948, 8128⟩, ⟨1208220539051034556378444, 8112⟩, ⟨1208220539051034557360963, 8112⟩⟩

private lemma oddPrimeLeaf305Entries0Part1_fold :
    oddPrimeLeaf305Entries0Part1.foldl addEntrySummary oddPrimeLeaf305Acc1 = oddPrimeLeaf305Acc2 := rfl

private lemma oddPrimeLeaf305Entries0Part1_all :
    oddPrimeLeaf305Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf305Acc3 : TreeSummary :=
  ⟨25639, 25867, 23, ⟨16478826264009731, 8128⟩, ⟨640016650221, 8128⟩, ⟨640041508796, 8128⟩, ⟨1207846324531036324867385, 8112⟩, ⟨1207846324531036326373451, 8112⟩⟩

private lemma oddPrimeLeaf305Entries1Part0_fold :
    oddPrimeLeaf305Entries1Part0.foldl addEntrySummary oddPrimeLeaf305Acc2 = oddPrimeLeaf305Acc3 := rfl

private lemma oddPrimeLeaf305Entries1Part0_all :
    oddPrimeLeaf305Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf305Acc4 : TreeSummary :=
  ⟨25639, 25933, 30, ⟨21462951340613686, 8128⟩, ⟨832389424610, 8128⟩, ⟨832421708507, 8128⟩, ⟨1207520014366005452713588, 8112⟩, ⟨1207520014366005454677489, 8112⟩⟩

private lemma oddPrimeLeaf305Entries1Part1_fold :
    oddPrimeLeaf305Entries1Part1.foldl addEntrySummary oddPrimeLeaf305Acc3 = oddPrimeLeaf305Acc4 := rfl

private lemma oddPrimeLeaf305Entries1Part1_all :
    oddPrimeLeaf305Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf305Acc5 : TreeSummary :=
  ⟨25639, 26003, 38, ⟨27145051433738998, 8128⟩, ⟨1051161412286, 8128⟩, ⟨1051202119667, 8128⟩, ⟨1207148115401355466655389, 8112⟩, ⟨1207148115401355469142230, 8112⟩⟩

private lemma oddPrimeLeaf305Entries2Part0_fold :
    oddPrimeLeaf305Entries2Part0.foldl addEntrySummary oddPrimeLeaf305Acc4 = oddPrimeLeaf305Acc5 := rfl

private lemma oddPrimeLeaf305Entries2Part0_all :
    oddPrimeLeaf305Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf305Acc6 : TreeSummary :=
  ⟨25639, 26099, 45, ⟨32102336830464612, 8128⟩, ⟨1241468057150, 8128⟩, ⟨1241516070557, 8128⟩, ⟨1206823749836680433611273, 8112⟩, ⟨1206823749836680436555426, 8112⟩⟩

private lemma oddPrimeLeaf305Entries2Part1_fold :
    oddPrimeLeaf305Entries2Part1.foldl addEntrySummary oddPrimeLeaf305Acc5 = oddPrimeLeaf305Acc6 := rfl

private lemma oddPrimeLeaf305Entries2Part1_all :
    oddPrimeLeaf305Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf305Entries3_fold :
    oddPrimeLeaf305Entries3.foldl addEntrySummary oddPrimeLeaf305Acc6 = oddPrimeLeaf305Summary := rfl

private lemma oddPrimeLeaf305Entries3_all :
    oddPrimeLeaf305Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf305_summary : leafSummary oddPrimeLeaf305Entries = oddPrimeLeaf305Summary := by
  change oddPrimeLeaf305Entries.foldl addEntrySummary oddPrimeLeaf305Init = oddPrimeLeaf305Summary
  simp only [oddPrimeLeaf305Entries, oddPrimeLeaf305Entries0, oddPrimeLeaf305Entries1, oddPrimeLeaf305Entries2, List.foldl_append,
    oddPrimeLeaf305Entries0Part0_fold, oddPrimeLeaf305Entries0Part1_fold, oddPrimeLeaf305Entries1Part0_fold,
    oddPrimeLeaf305Entries1Part1_fold, oddPrimeLeaf305Entries2Part0_fold, oddPrimeLeaf305Entries2Part1_fold,
    oddPrimeLeaf305Entries3_fold]

private lemma oddPrimeLeaf305_all : oddPrimeLeaf305Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf305Entries, oddPrimeLeaf305Entries0, oddPrimeLeaf305Entries1, oddPrimeLeaf305Entries2, List.all_append,
    oddPrimeLeaf305Entries0Part0_all, oddPrimeLeaf305Entries0Part1_all, oddPrimeLeaf305Entries1Part0_all,
    oddPrimeLeaf305Entries1Part1_all, oddPrimeLeaf305Entries2Part0_all, oddPrimeLeaf305Entries2Part1_all,
    oddPrimeLeaf305Entries3_all, Bool.and_self]

lemma oddPrimeLeaf305_ok : checkOddPrimeTree oddPrimeLeaf305 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf305Summary oddPrimeLeaf305Entries
    (by decide) oddPrimeLeaf305_summary oddPrimeLeaf305_all (by decide)

def oddPrimeLeaf305PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk47Part1, PrimeTable.chunk47Part2, PrimeTable.chunk47Part3, PrimeTable.chunk47Part4]

lemma oddPrimeLeaf305_primes :
    (treeFlatten oddPrimeLeaf305).map (·.p) = oddPrimeLeaf305PrimeParts.flatten := by
  change oddPrimeLeaf305Entries.map (·.p) = oddPrimeLeaf305PrimeParts.flatten
  simp only [oddPrimeLeaf305Entries, oddPrimeLeaf305PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf305Entries0_map, oddPrimeLeaf305Entries1_map, oddPrimeLeaf305Entries2_map, oddPrimeLeaf305Entries3_map]

lemma oddPrimeNode300To305_ok : checkOddPrimeTree oddPrimeNode300To305 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode300To305Summary oddPrimeLeaf300 oddPrimeLeaf305
    (by decide) rfl oddPrimeLeaf300_ok oddPrimeLeaf305_ok

def oddPrimeNode300To305PrimeParts : List (List ℕ) :=
  oddPrimeLeaf300PrimeParts ++ oddPrimeLeaf305PrimeParts

lemma oddPrimeNode300To305_primes :
    (treeFlatten oddPrimeNode300To305).map (·.p) = oddPrimeNode300To305PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode300To305Summary oddPrimeLeaf300 oddPrimeLeaf305
    oddPrimeLeaf300PrimeParts oddPrimeLeaf305PrimeParts
    oddPrimeLeaf300_primes oddPrimeLeaf305_primes

private lemma oddPrimeLeaf310Entries0_map :
    oddPrimeLeaf310Entries0.map (·.p) = PrimeTable.chunk47Part5 := rfl

private lemma oddPrimeLeaf310Entries1_map :
    oddPrimeLeaf310Entries1.map (·.p) = PrimeTable.chunk48Part0 := rfl

private lemma oddPrimeLeaf310Entries2_map :
    oddPrimeLeaf310Entries2.map (·.p) = PrimeTable.chunk48Part1 := rfl

private lemma oddPrimeLeaf310Entries3_map :
    oddPrimeLeaf310Entries3.map (·.p) = PrimeTable.chunk48Part2 := rfl

private def oddPrimeLeaf310Init : TreeSummary :=
  ⟨26111, 26111, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf310Acc1 : TreeSummary :=
  ⟨26111, 26177, 8, ⟨5645041416958424, 8128⟩, ⟨215927685694, 8128⟩, ⟨215935945438, 8128⟩, ⟨1208555915707011278005691, 8112⟩, ⟨1208555915707011278529844, 8112⟩⟩

private lemma oddPrimeLeaf310Entries0Part0_fold :
    oddPrimeLeaf310Entries0Part0.foldl addEntrySummary oddPrimeLeaf310Init = oddPrimeLeaf310Acc1 := rfl

private lemma oddPrimeLeaf310Entries0Part0_all :
    oddPrimeLeaf310Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf310Acc2 : TreeSummary :=
  ⟨26111, 26203, 11, ⟨7758016950950809, 8128⟩, ⟨296601282889, 8128⟩, ⟨296612622876, 8128⟩, ⟨1208417487398463855732264, 8112⟩, ⟨1208417487398463856452892, 8112⟩⟩

private lemma oddPrimeLeaf310Entries0Part1_fold :
    oddPrimeLeaf310Entries0Part1.foldl addEntrySummary oddPrimeLeaf310Acc1 = oddPrimeLeaf310Acc2 := rfl

private lemma oddPrimeLeaf310Entries0Part1_all :
    oddPrimeLeaf310Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf310Acc3 : TreeSummary :=
  ⟨26111, 26267, 19, ⟨13381062829626569, 8128⟩, ⟨510849500425, 8128⟩, ⟨510869003971, 8128⟩, ⟨1208049179537433396859753, 8112⟩, ⟨1208049179537433398104097, 8112⟩⟩

private lemma oddPrimeLeaf310Entries1Part0_fold :
    oddPrimeLeaf310Entries1Part0.foldl addEntrySummary oddPrimeLeaf310Acc2 = oddPrimeLeaf310Acc3 := rfl

private lemma oddPrimeLeaf310Entries1Part0_all :
    oddPrimeLeaf310Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf310Acc4 : TreeSummary :=
  ⟨26111, 26347, 26, ⟨18287753421330284, 8128⟩, ⟨697291305591, 8128⟩, ⟨697317893726, 8128⟩, ⟨1207727884470684859625083, 8112⟩, ⟨1207727884470684861327418, 8112⟩⟩

private lemma oddPrimeLeaf310Entries1Part1_fold :
    oddPrimeLeaf310Entries1Part1.foldl addEntrySummary oddPrimeLeaf310Acc3 = oddPrimeLeaf310Acc4 := rfl

private lemma oddPrimeLeaf310Entries1Part1_all :
    oddPrimeLeaf310Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf310Acc5 : TreeSummary :=
  ⟨26111, 26423, 34, ⟨23879108999167530, 8128⟩, ⟨909131483923, 8128⟩, ⟨909166098375, 8128⟩, ⟨1207361861036282510607440, 8112⟩, ⟨1207361861036282512832895, 8112⟩⟩

private lemma oddPrimeLeaf310Entries2Part0_fold :
    oddPrimeLeaf310Entries2Part0.foldl addEntrySummary oddPrimeLeaf310Acc4 = oddPrimeLeaf310Acc5 := rfl

private lemma oddPrimeLeaf310Entries2Part0_all :
    oddPrimeLeaf310Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf310Acc6 : TreeSummary :=
  ⟨26111, 26497, 41, ⟨28758835168108977, 8128⟩, ⟨1093529856440, 8128⟩, ⟨1093571439331, 8128⟩, ⟨1207042513223144455912215, 8112⟩, ⟨1207042513223144458595142, 8112⟩⟩

private lemma oddPrimeLeaf310Entries2Part1_fold :
    oddPrimeLeaf310Entries2Part1.foldl addEntrySummary oddPrimeLeaf310Acc5 = oddPrimeLeaf310Acc6 := rfl

private lemma oddPrimeLeaf310Entries2Part1_all :
    oddPrimeLeaf310Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf310Entries3_fold :
    oddPrimeLeaf310Entries3.foldl addEntrySummary oddPrimeLeaf310Acc6 = oddPrimeLeaf310Summary := rfl

private lemma oddPrimeLeaf310Entries3_all :
    oddPrimeLeaf310Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf310_summary : leafSummary oddPrimeLeaf310Entries = oddPrimeLeaf310Summary := by
  change oddPrimeLeaf310Entries.foldl addEntrySummary oddPrimeLeaf310Init = oddPrimeLeaf310Summary
  simp only [oddPrimeLeaf310Entries, oddPrimeLeaf310Entries0, oddPrimeLeaf310Entries1, oddPrimeLeaf310Entries2, List.foldl_append,
    oddPrimeLeaf310Entries0Part0_fold, oddPrimeLeaf310Entries0Part1_fold, oddPrimeLeaf310Entries1Part0_fold,
    oddPrimeLeaf310Entries1Part1_fold, oddPrimeLeaf310Entries2Part0_fold, oddPrimeLeaf310Entries2Part1_fold,
    oddPrimeLeaf310Entries3_fold]

private lemma oddPrimeLeaf310_all : oddPrimeLeaf310Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf310Entries, oddPrimeLeaf310Entries0, oddPrimeLeaf310Entries1, oddPrimeLeaf310Entries2, List.all_append,
    oddPrimeLeaf310Entries0Part0_all, oddPrimeLeaf310Entries0Part1_all, oddPrimeLeaf310Entries1Part0_all,
    oddPrimeLeaf310Entries1Part1_all, oddPrimeLeaf310Entries2Part0_all, oddPrimeLeaf310Entries2Part1_all,
    oddPrimeLeaf310Entries3_all, Bool.and_self]

lemma oddPrimeLeaf310_ok : checkOddPrimeTree oddPrimeLeaf310 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf310Summary oddPrimeLeaf310Entries
    (by decide) oddPrimeLeaf310_summary oddPrimeLeaf310_all (by decide)

def oddPrimeLeaf310PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk47Part5, PrimeTable.chunk48Part0, PrimeTable.chunk48Part1, PrimeTable.chunk48Part2]

lemma oddPrimeLeaf310_primes :
    (treeFlatten oddPrimeLeaf310).map (·.p) = oddPrimeLeaf310PrimeParts.flatten := by
  change oddPrimeLeaf310Entries.map (·.p) = oddPrimeLeaf310PrimeParts.flatten
  simp only [oddPrimeLeaf310Entries, oddPrimeLeaf310PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf310Entries0_map, oddPrimeLeaf310Entries1_map, oddPrimeLeaf310Entries2_map, oddPrimeLeaf310Entries3_map]

private lemma oddPrimeLeaf315Entries0_map :
    oddPrimeLeaf315Entries0.map (·.p) = PrimeTable.chunk48Part3 := rfl

private lemma oddPrimeLeaf315Entries1_map :
    oddPrimeLeaf315Entries1.map (·.p) = PrimeTable.chunk48Part4 := rfl

private lemma oddPrimeLeaf315Entries2_map :
    oddPrimeLeaf315Entries2.map (·.p) = PrimeTable.chunk49Part0 := rfl

private lemma oddPrimeLeaf315Entries3_map :
    oddPrimeLeaf315Entries3.map (·.p) = PrimeTable.chunk49Part1 := rfl

private def oddPrimeLeaf315Init : TreeSummary :=
  ⟨26573, 26573, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf315Acc1 : TreeSummary :=
  ⟨26573, 26669, 8, ⟨5543471601065885, 8128⟩, ⟨208227551542, 8128⟩, ⟨208235373428, 8128⟩, ⟨1208562570420319898926959, 8112⟩, ⟨1208562570420319899451114, 8112⟩⟩

private lemma oddPrimeLeaf315Entries0Part0_fold :
    oddPrimeLeaf315Entries0Part0.foldl addEntrySummary oddPrimeLeaf315Init = oddPrimeLeaf315Acc1 := rfl

private lemma oddPrimeLeaf315Entries0Part0_all :
    oddPrimeLeaf315Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf315Acc2 : TreeSummary :=
  ⟨26573, 26711, 15, ⟨10381043246302187, 8128⟩, ⟨389453695041, 8128⟩, ⟨389468306316, 8128⟩, ⟨1208245666204274099759680, 8112⟩, ⟨1208245666204274100742215, 8112⟩⟩

private lemma oddPrimeLeaf315Entries0Part1_fold :
    oddPrimeLeaf315Entries0Part1.foldl addEntrySummary oddPrimeLeaf315Acc1 = oddPrimeLeaf315Acc2 := rfl

private lemma oddPrimeLeaf315Entries0Part1_all :
    oddPrimeLeaf315Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf315Acc3 : TreeSummary :=
  ⟨26573, 26777, 23, ⟨15900976622215536, 8128⟩, ⟨595916570568, 8128⟩, ⟨595938904497, 8128⟩, ⟨1207884162706246681123776, 8112⟩, ⟨1207884162706246682629878, 8112⟩⟩

private lemma oddPrimeLeaf315Entries1Part0_fold :
    oddPrimeLeaf315Entries1Part0.foldl addEntrySummary oddPrimeLeaf315Acc2 = oddPrimeLeaf315Acc3 := rfl

private lemma oddPrimeLeaf315Entries1Part0_all :
    oddPrimeLeaf315Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf315Acc4 : TreeSummary :=
  ⟨26573, 26801, 25, ⟨17278061923656449, 8128⟩, ⟨647315705096, 8128⟩, ⟨647339957548, 8128⟩, ⟨1207793993488502468491324, 8112⟩, ⟨1207793993488502470128269, 8112⟩⟩

private lemma oddPrimeLeaf315Entries1Part1_fold :
    oddPrimeLeaf315Entries1Part1.foldl addEntrySummary oddPrimeLeaf315Acc3 = oddPrimeLeaf315Acc4 := rfl

private lemma oddPrimeLeaf315Entries1Part1_all :
    oddPrimeLeaf315Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf315Acc5 : TreeSummary :=
  ⟨26573, 26879, 33, ⟨22775581569441871, 8128⟩, ⟨852105333639, 8128⟩, ⟨852137215055, 8128⟩, ⟨1207434092277172157509303, 8112⟩, ⟨1207434092277172159669428, 8112⟩⟩

private lemma oddPrimeLeaf315Entries2Part0_fold :
    oddPrimeLeaf315Entries2Part0.foldl addEntrySummary oddPrimeLeaf315Acc4 = oddPrimeLeaf315Acc5 := rfl

private lemma oddPrimeLeaf315Entries2Part0_all :
    oddPrimeLeaf315Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf315Acc6 : TreeSummary :=
  ⟨26573, 26947, 40, ⟨27574425514322334, 8128⟩, ⟨1030441585946, 8128⟩, ⟨1030480095002, 8128⟩, ⟨1207120018325254111228187, 8112⟩, ⟨1207120018325254113845840, 8112⟩⟩

private lemma oddPrimeLeaf315Entries2Part1_fold :
    oddPrimeLeaf315Entries2Part1.foldl addEntrySummary oddPrimeLeaf315Acc5 = oddPrimeLeaf315Acc6 := rfl

private lemma oddPrimeLeaf315Entries2Part1_all :
    oddPrimeLeaf315Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf315Entries3_fold :
    oddPrimeLeaf315Entries3.foldl addEntrySummary oddPrimeLeaf315Acc6 = oddPrimeLeaf315Summary := rfl

private lemma oddPrimeLeaf315Entries3_all :
    oddPrimeLeaf315Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf315_summary : leafSummary oddPrimeLeaf315Entries = oddPrimeLeaf315Summary := by
  change oddPrimeLeaf315Entries.foldl addEntrySummary oddPrimeLeaf315Init = oddPrimeLeaf315Summary
  simp only [oddPrimeLeaf315Entries, oddPrimeLeaf315Entries0, oddPrimeLeaf315Entries1, oddPrimeLeaf315Entries2, List.foldl_append,
    oddPrimeLeaf315Entries0Part0_fold, oddPrimeLeaf315Entries0Part1_fold, oddPrimeLeaf315Entries1Part0_fold,
    oddPrimeLeaf315Entries1Part1_fold, oddPrimeLeaf315Entries2Part0_fold, oddPrimeLeaf315Entries2Part1_fold,
    oddPrimeLeaf315Entries3_fold]

private lemma oddPrimeLeaf315_all : oddPrimeLeaf315Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf315Entries, oddPrimeLeaf315Entries0, oddPrimeLeaf315Entries1, oddPrimeLeaf315Entries2, List.all_append,
    oddPrimeLeaf315Entries0Part0_all, oddPrimeLeaf315Entries0Part1_all, oddPrimeLeaf315Entries1Part0_all,
    oddPrimeLeaf315Entries1Part1_all, oddPrimeLeaf315Entries2Part0_all, oddPrimeLeaf315Entries2Part1_all,
    oddPrimeLeaf315Entries3_all, Bool.and_self]

lemma oddPrimeLeaf315_ok : checkOddPrimeTree oddPrimeLeaf315 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf315Summary oddPrimeLeaf315Entries
    (by decide) oddPrimeLeaf315_summary oddPrimeLeaf315_all (by decide)

def oddPrimeLeaf315PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk48Part3, PrimeTable.chunk48Part4, PrimeTable.chunk49Part0, PrimeTable.chunk49Part1]

lemma oddPrimeLeaf315_primes :
    (treeFlatten oddPrimeLeaf315).map (·.p) = oddPrimeLeaf315PrimeParts.flatten := by
  change oddPrimeLeaf315Entries.map (·.p) = oddPrimeLeaf315PrimeParts.flatten
  simp only [oddPrimeLeaf315Entries, oddPrimeLeaf315PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf315Entries0_map, oddPrimeLeaf315Entries1_map, oddPrimeLeaf315Entries2_map, oddPrimeLeaf315Entries3_map]

lemma oddPrimeNode310To315_ok : checkOddPrimeTree oddPrimeNode310To315 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode310To315Summary oddPrimeLeaf310 oddPrimeLeaf315
    (by decide) rfl oddPrimeLeaf310_ok oddPrimeLeaf315_ok

def oddPrimeNode310To315PrimeParts : List (List ℕ) :=
  oddPrimeLeaf310PrimeParts ++ oddPrimeLeaf315PrimeParts

lemma oddPrimeNode310To315_primes :
    (treeFlatten oddPrimeNode310To315).map (·.p) = oddPrimeNode310To315PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode310To315Summary oddPrimeLeaf310 oddPrimeLeaf315
    oddPrimeLeaf310PrimeParts oddPrimeLeaf315PrimeParts
    oddPrimeLeaf310_primes oddPrimeLeaf315_primes

lemma oddPrimeNode300To315_ok : checkOddPrimeTree oddPrimeNode300To315 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode300To315Summary oddPrimeNode300To305 oddPrimeNode310To315
    (by decide) rfl oddPrimeNode300To305_ok oddPrimeNode310To315_ok

def oddPrimeNode300To315PrimeParts : List (List ℕ) :=
  oddPrimeNode300To305PrimeParts ++ oddPrimeNode310To315PrimeParts

lemma oddPrimeNode300To315_primes :
    (treeFlatten oddPrimeNode300To315).map (·.p) = oddPrimeNode300To315PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode300To315Summary oddPrimeNode300To305 oddPrimeNode310To315
    oddPrimeNode300To305PrimeParts oddPrimeNode310To315PrimeParts
    oddPrimeNode300To305_primes oddPrimeNode310To315_primes

lemma oddPrimeNode280To315_ok : checkOddPrimeTree oddPrimeNode280To315 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode280To315Summary oddPrimeNode280To295 oddPrimeNode300To315
    (by decide) rfl oddPrimeNode280To295_ok oddPrimeNode300To315_ok

def oddPrimeNode280To315PrimeParts : List (List ℕ) :=
  oddPrimeNode280To295PrimeParts ++ oddPrimeNode300To315PrimeParts

lemma oddPrimeNode280To315_primes :
    (treeFlatten oddPrimeNode280To315).map (·.p) = oddPrimeNode280To315PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode280To315Summary oddPrimeNode280To295 oddPrimeNode300To315
    oddPrimeNode280To295PrimeParts oddPrimeNode300To315PrimeParts
    oddPrimeNode280To295_primes oddPrimeNode300To315_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
