import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTree.Sieve.Regime2SlabBridge.SlabCertInstPrimeTreeData160To195

namespace BuchstabSwitching.SieveInst.PrimeTreeCertificates

open PrimeTreeData

private lemma oddPrimeLeaf160Entries0_map :
    oddPrimeLeaf160Entries0.map (·.p) = PrimeTable.chunk24Part5 := rfl

private lemma oddPrimeLeaf160Entries1_map :
    oddPrimeLeaf160Entries1.map (·.p) = PrimeTable.chunk25Part0 := rfl

private lemma oddPrimeLeaf160Entries2_map :
    oddPrimeLeaf160Entries2.map (·.p) = PrimeTable.chunk25Part1 := rfl

private lemma oddPrimeLeaf160Entries3_map :
    oddPrimeLeaf160Entries3.map (·.p) = PrimeTable.chunk25Part2 := rfl

private def oddPrimeLeaf160Init : TreeSummary :=
  ⟨12487, 12487, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf160Acc1 : TreeSummary :=
  ⟨12487, 12539, 8, ⟨11798386734937303, 8128⟩, ⟨943195273945, 8128⟩, ⟨943270681718, 8128⟩, ⟨1208152816870181674607724, 8112⟩, ⟨1208152816870181675131726, 8112⟩⟩

private lemma oddPrimeLeaf160Entries0Part0_fold :
    oddPrimeLeaf160Entries0Part0.foldl addEntrySummary oddPrimeLeaf160Init = oddPrimeLeaf160Acc1 := rfl

private lemma oddPrimeLeaf160Entries0Part0_all :
    oddPrimeLeaf160Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf160Acc2 : TreeSummary :=
  ⟨12487, 12553, 11, ⟨16209373556168932, 8128⟩, ⟨1294752472178, 8128⟩, ⟨1294855901421, 8128⟩, ⟨1207863946304478320629030, 8112⟩, ⟨1207863946304478321349361, 8112⟩⟩

private lemma oddPrimeLeaf160Entries0Part1_fold :
    oddPrimeLeaf160Entries0Part1.foldl addEntrySummary oddPrimeLeaf160Acc1 = oddPrimeLeaf160Acc2 := rfl

private lemma oddPrimeLeaf160Entries0Part1_all :
    oddPrimeLeaf160Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf160Acc3 : TreeSummary :=
  ⟨12487, 12619, 19, ⟨27926961218967633, 8128⟩, ⟨2225073939637, 8128⟩, ⟨2225251238040, 8128⟩, ⟨1207096910182356586589403, 8112⟩, ⟨1207096910182356587832821, 8112⟩⟩

private lemma oddPrimeLeaf160Entries1Part0_fold :
    oddPrimeLeaf160Entries1Part0.foldl addEntrySummary oddPrimeLeaf160Acc2 = oddPrimeLeaf160Acc3 := rfl

private lemma oddPrimeLeaf160Entries1Part0_all :
    oddPrimeLeaf160Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf160Acc4 : TreeSummary :=
  ⟨12487, 12689, 26, ⟨38130054872944370, 8128⟩, ⟨3031217594784, 8128⟩, ⟨3031458591524, 8128⟩, ⟨1206429410072087921611837, 8112⟩, ⟨1206429410072087923312414, 8112⟩⟩

private lemma oddPrimeLeaf160Entries1Part1_fold :
    oddPrimeLeaf160Entries1Part1.foldl addEntrySummary oddPrimeLeaf160Acc3 = oddPrimeLeaf160Acc4 := rfl

private lemma oddPrimeLeaf160Entries1Part1_all :
    oddPrimeLeaf160Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf160Acc5 : TreeSummary :=
  ⟨12487, 12763, 34, ⟨49724071207409031, 8128⟩, ⟨3942022608651, 8128⟩, ⟨3942335162446, 8128⟩, ⟨1205671362111396824195100, 8112⟩, ⟨1205671362111396826417534, 8112⟩⟩

private lemma oddPrimeLeaf160Entries2Part0_fold :
    oddPrimeLeaf160Entries2Part0.foldl addEntrySummary oddPrimeLeaf160Acc4 = oddPrimeLeaf160Acc5 := rfl

private lemma oddPrimeLeaf160Entries2Part0_all :
    oddPrimeLeaf160Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf160Acc6 : TreeSummary :=
  ⟨12487, 12829, 41, ⟨59806974879213186, 8128⟩, ⟨4729286431982, 8128⟩, ⟨4729660459515, 8128⟩, ⟨1205012502164896188393819, 8112⟩, ⟨1205012502164896191072347, 8112⟩⟩

private lemma oddPrimeLeaf160Entries2Part1_fold :
    oddPrimeLeaf160Entries2Part1.foldl addEntrySummary oddPrimeLeaf160Acc5 = oddPrimeLeaf160Acc6 := rfl

private lemma oddPrimeLeaf160Entries2Part1_all :
    oddPrimeLeaf160Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf160Entries3_fold :
    oddPrimeLeaf160Entries3.foldl addEntrySummary oddPrimeLeaf160Acc6 = oddPrimeLeaf160Summary := rfl

private lemma oddPrimeLeaf160Entries3_all :
    oddPrimeLeaf160Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf160_summary : leafSummary oddPrimeLeaf160Entries = oddPrimeLeaf160Summary := by
  change oddPrimeLeaf160Entries.foldl addEntrySummary oddPrimeLeaf160Init = oddPrimeLeaf160Summary
  simp only [oddPrimeLeaf160Entries, oddPrimeLeaf160Entries0, oddPrimeLeaf160Entries1, oddPrimeLeaf160Entries2, List.foldl_append,
    oddPrimeLeaf160Entries0Part0_fold, oddPrimeLeaf160Entries0Part1_fold, oddPrimeLeaf160Entries1Part0_fold,
    oddPrimeLeaf160Entries1Part1_fold, oddPrimeLeaf160Entries2Part0_fold, oddPrimeLeaf160Entries2Part1_fold,
    oddPrimeLeaf160Entries3_fold]

private lemma oddPrimeLeaf160_all : oddPrimeLeaf160Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf160Entries, oddPrimeLeaf160Entries0, oddPrimeLeaf160Entries1, oddPrimeLeaf160Entries2, List.all_append,
    oddPrimeLeaf160Entries0Part0_all, oddPrimeLeaf160Entries0Part1_all, oddPrimeLeaf160Entries1Part0_all,
    oddPrimeLeaf160Entries1Part1_all, oddPrimeLeaf160Entries2Part0_all, oddPrimeLeaf160Entries2Part1_all,
    oddPrimeLeaf160Entries3_all, Bool.and_self]

lemma oddPrimeLeaf160_ok : checkOddPrimeTree oddPrimeLeaf160 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf160Summary oddPrimeLeaf160Entries
    (by decide) oddPrimeLeaf160_summary oddPrimeLeaf160_all (by decide)

def oddPrimeLeaf160PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk24Part5, PrimeTable.chunk25Part0, PrimeTable.chunk25Part1, PrimeTable.chunk25Part2]

lemma oddPrimeLeaf160_primes :
    (treeFlatten oddPrimeLeaf160).map (·.p) = oddPrimeLeaf160PrimeParts.flatten := by
  change oddPrimeLeaf160Entries.map (·.p) = oddPrimeLeaf160PrimeParts.flatten
  simp only [oddPrimeLeaf160Entries, oddPrimeLeaf160PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf160Entries0_map, oddPrimeLeaf160Entries1_map, oddPrimeLeaf160Entries2_map, oddPrimeLeaf160Entries3_map]

private lemma oddPrimeLeaf165Entries0_map :
    oddPrimeLeaf165Entries0.map (·.p) = PrimeTable.chunk25Part3 := rfl

private lemma oddPrimeLeaf165Entries1_map :
    oddPrimeLeaf165Entries1.map (·.p) = PrimeTable.chunk25Part4 := rfl

private lemma oddPrimeLeaf165Entries2_map :
    oddPrimeLeaf165Entries2.map (·.p) = PrimeTable.chunk26Part0 := rfl

private lemma oddPrimeLeaf165Entries3_map :
    oddPrimeLeaf165Entries3.map (·.p) = PrimeTable.chunk26Part1 := rfl

private def oddPrimeLeaf165Init : TreeSummary :=
  ⟨12907, 12907, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf165Acc1 : TreeSummary :=
  ⟨12907, 12959, 8, ⟨11415308249181624, 8128⟩, ⟨882943395692, 8128⟩, ⟨883011694409, 8128⟩, ⟨1208177908483101798897073, 8112⟩, ⟨1208177908483101799421083, 8112⟩⟩

private lemma oddPrimeLeaf165Entries0Part0_fold :
    oddPrimeLeaf165Entries0Part0.foldl addEntrySummary oddPrimeLeaf165Init = oddPrimeLeaf165Acc1 := rfl

private lemma oddPrimeLeaf165Entries0Part0_all :
    oddPrimeLeaf165Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf165Acc2 : TreeSummary :=
  ⟨12907, 13007, 15, ⟨21358454221060401, 8128⟩, ⟨1648534693676, 8128⟩, ⟨1648661945156, 8128⟩, ⟨1207526828027320037172887, 8112⟩, ⟨1207526828027320038154879, 8112⟩⟩

private lemma oddPrimeLeaf165Entries0Part1_fold :
    oddPrimeLeaf165Entries0Part1.foldl addEntrySummary oddPrimeLeaf165Acc1 = oddPrimeLeaf165Acc2 := rfl

private lemma oddPrimeLeaf165Entries0Part1_all :
    oddPrimeLeaf165Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf165Acc3 : TreeSummary :=
  ⟨12907, 13099, 23, ⟨32664907780568772, 8128⟩, ⟨2514722169839, 8128⟩, ⟨2514915785347, 8128⟩, ⟨1206786904198881024738577, 8112⟩, ⟨1206786904198881026243375, 8112⟩⟩

private lemma oddPrimeLeaf165Entries1Part0_fold :
    oddPrimeLeaf165Entries1Part0.foldl addEntrySummary oddPrimeLeaf165Acc2 = oddPrimeLeaf165Acc3 := rfl

private lemma oddPrimeLeaf165Entries1Part0_all :
    oddPrimeLeaf165Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf165Acc4 : TreeSummary :=
  ⟨12907, 13109, 25, ⟨35480130220920048, 8128⟩, ⟨2729526285160, 8128⟩, ⟨2729736291674, 8128⟩, ⟨1206602739235211842269322, 8112⟩, ⟨1206602739235211843904722, 8112⟩⟩

private lemma oddPrimeLeaf165Entries1Part1_fold :
    oddPrimeLeaf165Entries1Part1.foldl addEntrySummary oddPrimeLeaf165Acc3 = oddPrimeLeaf165Acc4 := rfl

private lemma oddPrimeLeaf165Entries1Part1_all :
    oddPrimeLeaf165Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf165Acc5 : TreeSummary :=
  ⟨12907, 13177, 33, ⟨46701653146897770, 8128⟩, ⟨3582747685717, 8128⟩, ⟨3583022571442, 8128⟩, ⟨1205868934002074935906514, 8112⟩, ⟨1205868934002074938063930, 8112⟩⟩

private lemma oddPrimeLeaf165Entries2Part0_fold :
    oddPrimeLeaf165Entries2Part0.foldl addEntrySummary oddPrimeLeaf165Acc4 = oddPrimeLeaf165Acc5 := rfl

private lemma oddPrimeLeaf165Entries2Part0_all :
    oddPrimeLeaf165Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf165Acc6 : TreeSummary :=
  ⟨12907, 13249, 40, ⟨56471571101138906, 8128⟩, ⟨4321897655103, 8128⟩, ⟨4322228466140, 8128⟩, ⟨1205230416619694424045834, 8112⟩, ⟨1205230416619694426659499, 8112⟩⟩

private lemma oddPrimeLeaf165Entries2Part1_fold :
    oddPrimeLeaf165Entries2Part1.foldl addEntrySummary oddPrimeLeaf165Acc5 = oddPrimeLeaf165Acc6 := rfl

private lemma oddPrimeLeaf165Entries2Part1_all :
    oddPrimeLeaf165Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf165Entries3_fold :
    oddPrimeLeaf165Entries3.foldl addEntrySummary oddPrimeLeaf165Acc6 = oddPrimeLeaf165Summary := rfl

private lemma oddPrimeLeaf165Entries3_all :
    oddPrimeLeaf165Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf165_summary : leafSummary oddPrimeLeaf165Entries = oddPrimeLeaf165Summary := by
  change oddPrimeLeaf165Entries.foldl addEntrySummary oddPrimeLeaf165Init = oddPrimeLeaf165Summary
  simp only [oddPrimeLeaf165Entries, oddPrimeLeaf165Entries0, oddPrimeLeaf165Entries1, oddPrimeLeaf165Entries2, List.foldl_append,
    oddPrimeLeaf165Entries0Part0_fold, oddPrimeLeaf165Entries0Part1_fold, oddPrimeLeaf165Entries1Part0_fold,
    oddPrimeLeaf165Entries1Part1_fold, oddPrimeLeaf165Entries2Part0_fold, oddPrimeLeaf165Entries2Part1_fold,
    oddPrimeLeaf165Entries3_fold]

private lemma oddPrimeLeaf165_all : oddPrimeLeaf165Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf165Entries, oddPrimeLeaf165Entries0, oddPrimeLeaf165Entries1, oddPrimeLeaf165Entries2, List.all_append,
    oddPrimeLeaf165Entries0Part0_all, oddPrimeLeaf165Entries0Part1_all, oddPrimeLeaf165Entries1Part0_all,
    oddPrimeLeaf165Entries1Part1_all, oddPrimeLeaf165Entries2Part0_all, oddPrimeLeaf165Entries2Part1_all,
    oddPrimeLeaf165Entries3_all, Bool.and_self]

lemma oddPrimeLeaf165_ok : checkOddPrimeTree oddPrimeLeaf165 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf165Summary oddPrimeLeaf165Entries
    (by decide) oddPrimeLeaf165_summary oddPrimeLeaf165_all (by decide)

def oddPrimeLeaf165PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk25Part3, PrimeTable.chunk25Part4, PrimeTable.chunk26Part0, PrimeTable.chunk26Part1]

lemma oddPrimeLeaf165_primes :
    (treeFlatten oddPrimeLeaf165).map (·.p) = oddPrimeLeaf165PrimeParts.flatten := by
  change oddPrimeLeaf165Entries.map (·.p) = oddPrimeLeaf165PrimeParts.flatten
  simp only [oddPrimeLeaf165Entries, oddPrimeLeaf165PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf165Entries0_map, oddPrimeLeaf165Entries1_map, oddPrimeLeaf165Entries2_map, oddPrimeLeaf165Entries3_map]

lemma oddPrimeNode160To165_ok : checkOddPrimeTree oddPrimeNode160To165 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode160To165Summary oddPrimeLeaf160 oddPrimeLeaf165
    (by decide) rfl oddPrimeLeaf160_ok oddPrimeLeaf165_ok

def oddPrimeNode160To165PrimeParts : List (List ℕ) :=
  oddPrimeLeaf160PrimeParts ++ oddPrimeLeaf165PrimeParts

lemma oddPrimeNode160To165_primes :
    (treeFlatten oddPrimeNode160To165).map (·.p) = oddPrimeNode160To165PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode160To165Summary oddPrimeLeaf160 oddPrimeLeaf165
    oddPrimeLeaf160PrimeParts oddPrimeLeaf165PrimeParts
    oddPrimeLeaf160_primes oddPrimeLeaf165_primes

private lemma oddPrimeLeaf170Entries0_map :
    oddPrimeLeaf170Entries0.map (·.p) = PrimeTable.chunk26Part2 := rfl

private lemma oddPrimeLeaf170Entries1_map :
    oddPrimeLeaf170Entries1.map (·.p) = PrimeTable.chunk26Part3 := rfl

private lemma oddPrimeLeaf170Entries2_map :
    oddPrimeLeaf170Entries2.map (·.p) = PrimeTable.chunk26Part4 := rfl

private lemma oddPrimeLeaf170Entries3_map :
    oddPrimeLeaf170Entries3.map (·.p) = PrimeTable.chunk27Part0 := rfl

private def oddPrimeLeaf170Init : TreeSummary :=
  ⟨13327, 13327, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf170Acc1 : TreeSummary :=
  ⟨13327, 13399, 8, ⟨11047036688821359, 8128⟩, ⟨826896744724, 8128⟩, ⟨826958644800, 8128⟩, ⟨1208202030673308314640451, 8112⟩, ⟨1208202030673308315164471, 8112⟩⟩

private lemma oddPrimeLeaf170Entries0Part0_fold :
    oddPrimeLeaf170Entries0Part0.foldl addEntrySummary oddPrimeLeaf170Init = oddPrimeLeaf170Acc1 := rfl

private lemma oddPrimeLeaf170Entries0Part0_all :
    oddPrimeLeaf170Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf170Acc2 : TreeSummary :=
  ⟨13327, 13463, 15, ⟨20657391733345277, 8128⟩, ⟨1542100327547, 8128⟩, ⟨1542215457216, 8128⟩, ⟨1207572724046755223277913, 8112⟩, ⟨1207572724046755224259939, 8112⟩⟩

private lemma oddPrimeLeaf170Entries0Part1_fold :
    oddPrimeLeaf170Entries0Part1.foldl addEntrySummary oddPrimeLeaf170Acc1 = oddPrimeLeaf170Acc2 := rfl

private lemma oddPrimeLeaf170Entries0Part1_all :
    oddPrimeLeaf170Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf170Acc3 : TreeSummary :=
  ⟨13327, 13553, 23, ⟨31583782904852817, 8128⟩, ⟨2351034987219, 8128⟩, ⟨2351210010998, 8128⟩, ⟨1206857638869568916233646, 8112⟩, ⟨1206857638869568917738527, 8112⟩⟩

private lemma oddPrimeLeaf170Entries1Part0_fold :
    oddPrimeLeaf170Entries1Part0.foldl addEntrySummary oddPrimeLeaf170Acc2 = oddPrimeLeaf170Acc3 := rfl

private lemma oddPrimeLeaf170Entries1Part0_all :
    oddPrimeLeaf170Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf170Acc4 : TreeSummary :=
  ⟨13327, 13627, 30, ⟨41080048286127094, 8128⟩, ⟨3049359002252, 8128⟩, ⟨3049585382367, 8128⟩, ⟨1206236493361829481496319, 8112⟩, ⟨1206236493361829483458197, 8112⟩⟩

private lemma oddPrimeLeaf170Entries1Part1_fold :
    oddPrimeLeaf170Entries1Part1.foldl addEntrySummary oddPrimeLeaf170Acc3 = oddPrimeLeaf170Acc4 := rfl

private lemma oddPrimeLeaf170Entries1Part1_all :
    oddPrimeLeaf170Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf170Acc5 : TreeSummary :=
  ⟨13327, 13693, 38, ⟨51874150720198323, 8128⟩, ⟨3838823366490, 8128⟩, ⟨3839107491186, 8128⟩, ⟨1205530845390215329700418, 8112⟩, ⟨1205530845390215332184012, 8112⟩⟩

private lemma oddPrimeLeaf170Entries2Part0_fold :
    oddPrimeLeaf170Entries2Part0.foldl addEntrySummary oddPrimeLeaf170Acc4 = oddPrimeLeaf170Acc5 := rfl

private lemma oddPrimeLeaf170Entries2Part0_all :
    oddPrimeLeaf170Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf170Acc6 : TreeSummary :=
  ⟨13327, 13697, 39, ⟨53221021636795107, 8128⟩, ⟨3937156645062, 8128⟩, ⟨3937447949466, 8128⟩, ⟨1205442824738536721678839, 8112⟩, ⟨1205442824738536724227604, 8112⟩⟩

private lemma oddPrimeLeaf170Entries2Part1_fold :
    oddPrimeLeaf170Entries2Part1.foldl addEntrySummary oddPrimeLeaf170Acc5 = oddPrimeLeaf170Acc6 := rfl

private lemma oddPrimeLeaf170Entries2Part1_all :
    oddPrimeLeaf170Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf170Entries3_fold :
    oddPrimeLeaf170Entries3.foldl addEntrySummary oddPrimeLeaf170Acc6 = oddPrimeLeaf170Summary := rfl

private lemma oddPrimeLeaf170Entries3_all :
    oddPrimeLeaf170Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf170_summary : leafSummary oddPrimeLeaf170Entries = oddPrimeLeaf170Summary := by
  change oddPrimeLeaf170Entries.foldl addEntrySummary oddPrimeLeaf170Init = oddPrimeLeaf170Summary
  simp only [oddPrimeLeaf170Entries, oddPrimeLeaf170Entries0, oddPrimeLeaf170Entries1, oddPrimeLeaf170Entries2, List.foldl_append,
    oddPrimeLeaf170Entries0Part0_fold, oddPrimeLeaf170Entries0Part1_fold, oddPrimeLeaf170Entries1Part0_fold,
    oddPrimeLeaf170Entries1Part1_fold, oddPrimeLeaf170Entries2Part0_fold, oddPrimeLeaf170Entries2Part1_fold,
    oddPrimeLeaf170Entries3_fold]

private lemma oddPrimeLeaf170_all : oddPrimeLeaf170Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf170Entries, oddPrimeLeaf170Entries0, oddPrimeLeaf170Entries1, oddPrimeLeaf170Entries2, List.all_append,
    oddPrimeLeaf170Entries0Part0_all, oddPrimeLeaf170Entries0Part1_all, oddPrimeLeaf170Entries1Part0_all,
    oddPrimeLeaf170Entries1Part1_all, oddPrimeLeaf170Entries2Part0_all, oddPrimeLeaf170Entries2Part1_all,
    oddPrimeLeaf170Entries3_all, Bool.and_self]

lemma oddPrimeLeaf170_ok : checkOddPrimeTree oddPrimeLeaf170 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf170Summary oddPrimeLeaf170Entries
    (by decide) oddPrimeLeaf170_summary oddPrimeLeaf170_all (by decide)

def oddPrimeLeaf170PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk26Part2, PrimeTable.chunk26Part3, PrimeTable.chunk26Part4, PrimeTable.chunk27Part0]

lemma oddPrimeLeaf170_primes :
    (treeFlatten oddPrimeLeaf170).map (·.p) = oddPrimeLeaf170PrimeParts.flatten := by
  change oddPrimeLeaf170Entries.map (·.p) = oddPrimeLeaf170PrimeParts.flatten
  simp only [oddPrimeLeaf170Entries, oddPrimeLeaf170PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf170Entries0_map, oddPrimeLeaf170Entries1_map, oddPrimeLeaf170Entries2_map, oddPrimeLeaf170Entries3_map]

private lemma oddPrimeLeaf175Entries0_map :
    oddPrimeLeaf175Entries0.map (·.p) = PrimeTable.chunk27Part1 := rfl

private lemma oddPrimeLeaf175Entries1_map :
    oddPrimeLeaf175Entries1.map (·.p) = PrimeTable.chunk27Part2 := rfl

private lemma oddPrimeLeaf175Entries2_map :
    oddPrimeLeaf175Entries2.map (·.p) = PrimeTable.chunk27Part3 := rfl

private lemma oddPrimeLeaf175Entries3_map :
    oddPrimeLeaf175Entries3.map (·.p) = PrimeTable.chunk27Part4 := rfl

private def oddPrimeLeaf175Init : TreeSummary :=
  ⟨13759, 13759, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf175Acc1 : TreeSummary :=
  ⟨13759, 13831, 8, ⟨10698646353407953, 8128⟩, ⟨775564538488, 8128⟩, ⟨775620764853, 8128⟩, ⟨1208224851009518045401202, 8112⟩, ⟨1208224851009518045925232, 8112⟩⟩

private lemma oddPrimeLeaf175Entries0Part0_fold :
    oddPrimeLeaf175Entries0Part0.foldl addEntrySummary oddPrimeLeaf175Init = oddPrimeLeaf175Acc1 := rfl

private lemma oddPrimeLeaf175Entries0Part0_all :
    oddPrimeLeaf175Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf175Acc2 : TreeSummary :=
  ⟨13759, 13901, 15, ⟨20006947659105161, 8128⟩, ⟨1446518146986, 8128⟩, ⟨1446622740064, 8128⟩, ⟨1207615307718504399909131, 8112⟩, ⟨1207615307718504400891194, 8112⟩⟩

private lemma oddPrimeLeaf175Entries0Part1_fold :
    oddPrimeLeaf175Entries0Part1.foldl addEntrySummary oddPrimeLeaf175Acc1 = oddPrimeLeaf175Acc2 := rfl

private lemma oddPrimeLeaf175Entries0Part1_all :
    oddPrimeLeaf175Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf175Acc3 : TreeSummary :=
  ⟨13759, 13967, 23, ⟨30601892764809469, 8128⟩, ⟨2207120522300, 8128⟩, ⟨2207279722458, 8128⟩, ⟨1206921884354430278294687, 8112⟩, ⟨1206921884354430279799652, 8112⟩⟩

private lemma oddPrimeLeaf175Entries1Part0_fold :
    oddPrimeLeaf175Entries1Part0.foldl addEntrySummary oddPrimeLeaf175Acc2 = oddPrimeLeaf175Acc3 := rfl

private lemma oddPrimeLeaf175Entries1Part0_all :
    oddPrimeLeaf175Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf175Acc4 : TreeSummary :=
  ⟨13759, 14051, 30, ⟨39813812755723758, 8128⟩, ⟨2864252068855, 8128⟩, ⟨2864458148862, 8128⟩, ⟨1206319301666226060791631, 8112⟩, ⟨1206319301666226062753648, 8112⟩⟩

private lemma oddPrimeLeaf175Entries1Part1_fold :
    oddPrimeLeaf175Entries1Part1.foldl addEntrySummary oddPrimeLeaf175Acc3 = oddPrimeLeaf175Acc4 := rfl

private lemma oddPrimeLeaf175Entries1Part1_all :
    oddPrimeLeaf175Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf175Acc5 : TreeSummary :=
  ⟨13759, 14149, 38, ⟨50282885799302843, 8128⟩, ⟨3606891582262, 8128⟩, ⟨3607150346518, 8128⟩, ⟨1205634849734704202050011, 8112⟩, ⟨1205634849734704204533819, 8112⟩⟩

private lemma oddPrimeLeaf175Entries2Part0_fold :
    oddPrimeLeaf175Entries2Part0.foldl addEntrySummary oddPrimeLeaf175Acc4 = oddPrimeLeaf175Acc5 := rfl

private lemma oddPrimeLeaf175Entries2Part0_all :
    oddPrimeLeaf175Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf175Acc6 : TreeSummary :=
  ⟨13759, 14221, 45, ⟨59387367192927107, 8128⟩, ⟨4248785441375, 8128⟩, ⟨4249089464429, 8128⟩, ⟨1205039928568089557831690, 8112⟩, ⟨1205039928568089560771590, 8112⟩⟩

private lemma oddPrimeLeaf175Entries2Part1_fold :
    oddPrimeLeaf175Entries2Part1.foldl addEntrySummary oddPrimeLeaf175Acc5 = oddPrimeLeaf175Acc6 := rfl

private lemma oddPrimeLeaf175Entries2Part1_all :
    oddPrimeLeaf175Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf175Entries3_fold :
    oddPrimeLeaf175Entries3.foldl addEntrySummary oddPrimeLeaf175Acc6 = oddPrimeLeaf175Summary := rfl

private lemma oddPrimeLeaf175Entries3_all :
    oddPrimeLeaf175Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf175_summary : leafSummary oddPrimeLeaf175Entries = oddPrimeLeaf175Summary := by
  change oddPrimeLeaf175Entries.foldl addEntrySummary oddPrimeLeaf175Init = oddPrimeLeaf175Summary
  simp only [oddPrimeLeaf175Entries, oddPrimeLeaf175Entries0, oddPrimeLeaf175Entries1, oddPrimeLeaf175Entries2, List.foldl_append,
    oddPrimeLeaf175Entries0Part0_fold, oddPrimeLeaf175Entries0Part1_fold, oddPrimeLeaf175Entries1Part0_fold,
    oddPrimeLeaf175Entries1Part1_fold, oddPrimeLeaf175Entries2Part0_fold, oddPrimeLeaf175Entries2Part1_fold,
    oddPrimeLeaf175Entries3_fold]

private lemma oddPrimeLeaf175_all : oddPrimeLeaf175Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf175Entries, oddPrimeLeaf175Entries0, oddPrimeLeaf175Entries1, oddPrimeLeaf175Entries2, List.all_append,
    oddPrimeLeaf175Entries0Part0_all, oddPrimeLeaf175Entries0Part1_all, oddPrimeLeaf175Entries1Part0_all,
    oddPrimeLeaf175Entries1Part1_all, oddPrimeLeaf175Entries2Part0_all, oddPrimeLeaf175Entries2Part1_all,
    oddPrimeLeaf175Entries3_all, Bool.and_self]

lemma oddPrimeLeaf175_ok : checkOddPrimeTree oddPrimeLeaf175 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf175Summary oddPrimeLeaf175Entries
    (by decide) oddPrimeLeaf175_summary oddPrimeLeaf175_all (by decide)

def oddPrimeLeaf175PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk27Part1, PrimeTable.chunk27Part2, PrimeTable.chunk27Part3, PrimeTable.chunk27Part4]

lemma oddPrimeLeaf175_primes :
    (treeFlatten oddPrimeLeaf175).map (·.p) = oddPrimeLeaf175PrimeParts.flatten := by
  change oddPrimeLeaf175Entries.map (·.p) = oddPrimeLeaf175PrimeParts.flatten
  simp only [oddPrimeLeaf175Entries, oddPrimeLeaf175PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf175Entries0_map, oddPrimeLeaf175Entries1_map, oddPrimeLeaf175Entries2_map, oddPrimeLeaf175Entries3_map]

lemma oddPrimeNode170To175_ok : checkOddPrimeTree oddPrimeNode170To175 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode170To175Summary oddPrimeLeaf170 oddPrimeLeaf175
    (by decide) rfl oddPrimeLeaf170_ok oddPrimeLeaf175_ok

def oddPrimeNode170To175PrimeParts : List (List ℕ) :=
  oddPrimeLeaf170PrimeParts ++ oddPrimeLeaf175PrimeParts

lemma oddPrimeNode170To175_primes :
    (treeFlatten oddPrimeNode170To175).map (·.p) = oddPrimeNode170To175PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode170To175Summary oddPrimeLeaf170 oddPrimeLeaf175
    oddPrimeLeaf170PrimeParts oddPrimeLeaf175PrimeParts
    oddPrimeLeaf170_primes oddPrimeLeaf175_primes

lemma oddPrimeNode160To175_ok : checkOddPrimeTree oddPrimeNode160To175 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode160To175Summary oddPrimeNode160To165 oddPrimeNode170To175
    (by decide) rfl oddPrimeNode160To165_ok oddPrimeNode170To175_ok

def oddPrimeNode160To175PrimeParts : List (List ℕ) :=
  oddPrimeNode160To165PrimeParts ++ oddPrimeNode170To175PrimeParts

lemma oddPrimeNode160To175_primes :
    (treeFlatten oddPrimeNode160To175).map (·.p) = oddPrimeNode160To175PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode160To175Summary oddPrimeNode160To165 oddPrimeNode170To175
    oddPrimeNode160To165PrimeParts oddPrimeNode170To175PrimeParts
    oddPrimeNode160To165_primes oddPrimeNode170To175_primes

private lemma oddPrimeLeaf180Entries0_map :
    oddPrimeLeaf180Entries0.map (·.p) = PrimeTable.chunk27Part5 := rfl

private lemma oddPrimeLeaf180Entries1_map :
    oddPrimeLeaf180Entries1.map (·.p) = PrimeTable.chunk28Part0 := rfl

private lemma oddPrimeLeaf180Entries2_map :
    oddPrimeLeaf180Entries2.map (·.p) = PrimeTable.chunk28Part1 := rfl

private lemma oddPrimeLeaf180Entries3_map :
    oddPrimeLeaf180Entries3.map (·.p) = PrimeTable.chunk28Part2 := rfl

private def oddPrimeLeaf180Init : TreeSummary :=
  ⟨14249, 14249, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf180Acc1 : TreeSummary :=
  ⟨14249, 14323, 7, ⟨9037674126000025, 8128⟩, ⟨632509234550, 8128⟩, ⟨632553504510, 8128⟩, ⟨1208333650953121906738451, 8112⟩, ⟨1208333650953121907197016, 8112⟩⟩

private lemma oddPrimeLeaf180Entries0_fold :
    oddPrimeLeaf180Entries0.foldl addEntrySummary oddPrimeLeaf180Init = oddPrimeLeaf180Acc1 := rfl

private lemma oddPrimeLeaf180Entries0_all :
    oddPrimeLeaf180Entries0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf180Acc2 : TreeSummary :=
  ⟨14249, 14407, 15, ⟨19307298760611105, 8128⟩, ⟨1347122112454, 8128⟩, ⟨1347216112471, 8128⟩, ⟨1207661114326355050238044, 8112⟩, ⟨1207661114326355051220139, 8112⟩⟩

private lemma oddPrimeLeaf180Entries1Part0_fold :
    oddPrimeLeaf180Entries1Part0.foldl addEntrySummary oddPrimeLeaf180Acc1 = oddPrimeLeaf180Acc2 := rfl

private lemma oddPrimeLeaf180Entries1Part0_all :
    oddPrimeLeaf180Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf180Acc3 : TreeSummary :=
  ⟨14249, 14449, 22, ⟨28255830773879084, 8128⟩, ⟨1967214070114, 8128⟩, ⟨1967351042655, 8128⟩, ⟨1207075398623751131138819, 8112⟩, ⟨1207075398623751132578526, 8112⟩⟩

private lemma oddPrimeLeaf180Entries1Part1_fold :
    oddPrimeLeaf180Entries1Part1.foldl addEntrySummary oddPrimeLeaf180Acc2 = oddPrimeLeaf180Acc3 := rfl

private lemma oddPrimeLeaf180Entries1Part1_all :
    oddPrimeLeaf180Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf180Acc4 : TreeSummary :=
  ⟨14249, 14543, 30, ⟨38428471606181828, 8128⟩, ⟨2668393859962, 8128⟩, ⟨2668579166935, 8128⟩, ⟨1206409905443146312801185, 8112⟩, ⟨1206409905443146314763338, 8112⟩⟩

private lemma oddPrimeLeaf180Entries2Part0_fold :
    oddPrimeLeaf180Entries2Part0.foldl addEntrySummary oddPrimeLeaf180Acc3 = oddPrimeLeaf180Acc4 := rfl

private lemma oddPrimeLeaf180Entries2Part0_all :
    oddPrimeLeaf180Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf180Acc5 : TreeSummary :=
  ⟨14249, 14593, 37, ⟨47293805025916430, 8128⟩, ⟨3277009554972, 8128⟩, ⟨3277236647061, 8128⟩, ⟨1205830235481112347421440, 8112⟩, ⟨1205830235481112349840266, 8112⟩⟩

private lemma oddPrimeLeaf180Entries2Part1_fold :
    oddPrimeLeaf180Entries2Part1.foldl addEntrySummary oddPrimeLeaf180Acc4 = oddPrimeLeaf180Acc5 := rfl

private lemma oddPrimeLeaf180Entries2Part1_all :
    oddPrimeLeaf180Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf180Acc6 : TreeSummary :=
  ⟨14249, 14669, 45, ⟨57374004749205656, 8128⟩, ⟨3965502357705, 8128⟩, ⟨3965776478154, 8128⟩, ⟨1205171468598416772038262, 8112⟩, ⟨1205171468598416774978470, 8112⟩⟩

private lemma oddPrimeLeaf180Entries3Part0_fold :
    oddPrimeLeaf180Entries3Part0.foldl addEntrySummary oddPrimeLeaf180Acc5 = oddPrimeLeaf180Acc6 := rfl

private lemma oddPrimeLeaf180Entries3Part0_all :
    oddPrimeLeaf180Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf180Entries3Part1_fold :
    oddPrimeLeaf180Entries3Part1.foldl addEntrySummary oddPrimeLeaf180Acc6 = oddPrimeLeaf180Summary := rfl

private lemma oddPrimeLeaf180Entries3Part1_all :
    oddPrimeLeaf180Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf180_summary : leafSummary oddPrimeLeaf180Entries = oddPrimeLeaf180Summary := by
  change oddPrimeLeaf180Entries.foldl addEntrySummary oddPrimeLeaf180Init = oddPrimeLeaf180Summary
  simp only [oddPrimeLeaf180Entries, oddPrimeLeaf180Entries1, oddPrimeLeaf180Entries2, oddPrimeLeaf180Entries3, List.foldl_append,
    oddPrimeLeaf180Entries0_fold, oddPrimeLeaf180Entries1Part0_fold, oddPrimeLeaf180Entries1Part1_fold,
    oddPrimeLeaf180Entries2Part0_fold, oddPrimeLeaf180Entries2Part1_fold, oddPrimeLeaf180Entries3Part0_fold,
    oddPrimeLeaf180Entries3Part1_fold]

private lemma oddPrimeLeaf180_all : oddPrimeLeaf180Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf180Entries, oddPrimeLeaf180Entries1, oddPrimeLeaf180Entries2, oddPrimeLeaf180Entries3, List.all_append,
    oddPrimeLeaf180Entries0_all, oddPrimeLeaf180Entries1Part0_all, oddPrimeLeaf180Entries1Part1_all,
    oddPrimeLeaf180Entries2Part0_all, oddPrimeLeaf180Entries2Part1_all, oddPrimeLeaf180Entries3Part0_all,
    oddPrimeLeaf180Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf180_ok : checkOddPrimeTree oddPrimeLeaf180 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf180Summary oddPrimeLeaf180Entries
    (by decide) oddPrimeLeaf180_summary oddPrimeLeaf180_all (by decide)

def oddPrimeLeaf180PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk27Part5, PrimeTable.chunk28Part0, PrimeTable.chunk28Part1, PrimeTable.chunk28Part2]

lemma oddPrimeLeaf180_primes :
    (treeFlatten oddPrimeLeaf180).map (·.p) = oddPrimeLeaf180PrimeParts.flatten := by
  change oddPrimeLeaf180Entries.map (·.p) = oddPrimeLeaf180PrimeParts.flatten
  simp only [oddPrimeLeaf180Entries, oddPrimeLeaf180PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf180Entries0_map, oddPrimeLeaf180Entries1_map, oddPrimeLeaf180Entries2_map, oddPrimeLeaf180Entries3_map]

private lemma oddPrimeLeaf185Entries0_map :
    oddPrimeLeaf185Entries0.map (·.p) = PrimeTable.chunk28Part3 := rfl

private lemma oddPrimeLeaf185Entries1_map :
    oddPrimeLeaf185Entries1.map (·.p) = PrimeTable.chunk28Part4 := rfl

private lemma oddPrimeLeaf185Entries2_map :
    oddPrimeLeaf185Entries2.map (·.p) = PrimeTable.chunk29Part0 := rfl

private lemma oddPrimeLeaf185Entries3_map :
    oddPrimeLeaf185Entries3.map (·.p) = PrimeTable.chunk29Part1 := rfl

private def oddPrimeLeaf185Init : TreeSummary :=
  ⟨14699, 14699, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf185Acc1 : TreeSummary :=
  ⟨14699, 14747, 8, ⟨10022010579075699, 8128⟩, ⟨680567118486, 8128⟩, ⟨680613337110, 8128⟩, ⟨1208269173224295966097492, 8112⟩, ⟨1208269173224295966621536, 8112⟩⟩

private lemma oddPrimeLeaf185Entries0Part0_fold :
    oddPrimeLeaf185Entries0Part0.foldl addEntrySummary oddPrimeLeaf185Init = oddPrimeLeaf185Acc1 := rfl

private lemma oddPrimeLeaf185Entries0Part0_all :
    oddPrimeLeaf185Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf185Acc2 : TreeSummary :=
  ⟨14699, 14797, 15, ⟨18763536437155812, 8128⟩, ⟨1272302740274, 8128⟩, ⟨1272389017699, 8128⟩, ⟨1207696716028037178897797, 8112⟩, ⟨1207696716028037179879915, 8112⟩⟩

private lemma oddPrimeLeaf185Entries0Part1_fold :
    oddPrimeLeaf185Entries0Part1.foldl addEntrySummary oddPrimeLeaf185Acc1 = oddPrimeLeaf185Acc2 := rfl

private lemma oddPrimeLeaf185Entries0Part1_all :
    oddPrimeLeaf185Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf185Acc3 : TreeSummary :=
  ⟨14699, 14851, 21, ⟨26226823487747968, 8128⟩, ⟨1775525596251, 8128⟩, ⟨1775645806512, 8128⟩, ⟨1207208181687787205539822, 8112⟩, ⟨1207208181687787206914233, 8112⟩⟩

private lemma oddPrimeLeaf185Entries1_fold :
    oddPrimeLeaf185Entries1.foldl addEntrySummary oddPrimeLeaf185Acc2 = oddPrimeLeaf185Acc3 := rfl

private lemma oddPrimeLeaf185Entries1_all :
    oddPrimeLeaf185Entries1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf185Acc4 : TreeSummary :=
  ⟨14699, 14929, 29, ⟨36136623214888683, 8128⟩, ⟨2440939371749, 8128⟩, ⟨2441104265672, 8128⟩, ⟨1206559808189903697460440, 8112⟩, ⟨1206559808189903699357414, 8112⟩⟩

private lemma oddPrimeLeaf185Entries2Part0_fold :
    oddPrimeLeaf185Entries2Part0.foldl addEntrySummary oddPrimeLeaf185Acc3 = oddPrimeLeaf185Acc4 := rfl

private lemma oddPrimeLeaf185Entries2Part0_all :
    oddPrimeLeaf185Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf185Acc5 : TreeSummary :=
  ⟨14699, 15013, 36, ⟨44765505777772823, 8128⟩, ⟨3017524466646, 8128⟩, ⟨3017727890867, 8128⟩, ⟨1205995525631735757826557, 8112⟩, ⟨1205995525631735760180321, 8112⟩⟩

private lemma oddPrimeLeaf185Entries2Part1_fold :
    oddPrimeLeaf185Entries2Part1.foldl addEntrySummary oddPrimeLeaf185Acc4 = oddPrimeLeaf185Acc5 := rfl

private lemma oddPrimeLeaf185Entries2Part1_all :
    oddPrimeLeaf185Entries2Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf185Acc6 : TreeSummary :=
  ⟨14699, 15091, 44, ⟨54564761003455211, 8128⟩, ⟨3668176385189, 8128⟩, ⟨3668423014441, 8128⟩, ⟨1205355027140055977539893, 8112⟩, ⟨1205355027140055980415187, 8112⟩⟩

private lemma oddPrimeLeaf185Entries3Part0_fold :
    oddPrimeLeaf185Entries3Part0.foldl addEntrySummary oddPrimeLeaf185Acc5 = oddPrimeLeaf185Acc6 := rfl

private lemma oddPrimeLeaf185Entries3Part0_all :
    oddPrimeLeaf185Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf185Entries3Part1_fold :
    oddPrimeLeaf185Entries3Part1.foldl addEntrySummary oddPrimeLeaf185Acc6 = oddPrimeLeaf185Summary := rfl

private lemma oddPrimeLeaf185Entries3Part1_all :
    oddPrimeLeaf185Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf185_summary : leafSummary oddPrimeLeaf185Entries = oddPrimeLeaf185Summary := by
  change oddPrimeLeaf185Entries.foldl addEntrySummary oddPrimeLeaf185Init = oddPrimeLeaf185Summary
  simp only [oddPrimeLeaf185Entries, oddPrimeLeaf185Entries0, oddPrimeLeaf185Entries2, oddPrimeLeaf185Entries3, List.foldl_append,
    oddPrimeLeaf185Entries0Part0_fold, oddPrimeLeaf185Entries0Part1_fold, oddPrimeLeaf185Entries1_fold,
    oddPrimeLeaf185Entries2Part0_fold, oddPrimeLeaf185Entries2Part1_fold, oddPrimeLeaf185Entries3Part0_fold,
    oddPrimeLeaf185Entries3Part1_fold]

private lemma oddPrimeLeaf185_all : oddPrimeLeaf185Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf185Entries, oddPrimeLeaf185Entries0, oddPrimeLeaf185Entries2, oddPrimeLeaf185Entries3, List.all_append,
    oddPrimeLeaf185Entries0Part0_all, oddPrimeLeaf185Entries0Part1_all, oddPrimeLeaf185Entries1_all,
    oddPrimeLeaf185Entries2Part0_all, oddPrimeLeaf185Entries2Part1_all, oddPrimeLeaf185Entries3Part0_all,
    oddPrimeLeaf185Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf185_ok : checkOddPrimeTree oddPrimeLeaf185 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf185Summary oddPrimeLeaf185Entries
    (by decide) oddPrimeLeaf185_summary oddPrimeLeaf185_all (by decide)

def oddPrimeLeaf185PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk28Part3, PrimeTable.chunk28Part4, PrimeTable.chunk29Part0, PrimeTable.chunk29Part1]

lemma oddPrimeLeaf185_primes :
    (treeFlatten oddPrimeLeaf185).map (·.p) = oddPrimeLeaf185PrimeParts.flatten := by
  change oddPrimeLeaf185Entries.map (·.p) = oddPrimeLeaf185PrimeParts.flatten
  simp only [oddPrimeLeaf185Entries, oddPrimeLeaf185PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf185Entries0_map, oddPrimeLeaf185Entries1_map, oddPrimeLeaf185Entries2_map, oddPrimeLeaf185Entries3_map]

lemma oddPrimeNode180To185_ok : checkOddPrimeTree oddPrimeNode180To185 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode180To185Summary oddPrimeLeaf180 oddPrimeLeaf185
    (by decide) rfl oddPrimeLeaf180_ok oddPrimeLeaf185_ok

def oddPrimeNode180To185PrimeParts : List (List ℕ) :=
  oddPrimeLeaf180PrimeParts ++ oddPrimeLeaf185PrimeParts

lemma oddPrimeNode180To185_primes :
    (treeFlatten oddPrimeNode180To185).map (·.p) = oddPrimeNode180To185PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode180To185Summary oddPrimeLeaf180 oddPrimeLeaf185
    oddPrimeLeaf180PrimeParts oddPrimeLeaf185PrimeParts
    oddPrimeLeaf180_primes oddPrimeLeaf185_primes

private lemma oddPrimeLeaf190Entries0_map :
    oddPrimeLeaf190Entries0.map (·.p) = PrimeTable.chunk29Part2 := rfl

private lemma oddPrimeLeaf190Entries1_map :
    oddPrimeLeaf190Entries1.map (·.p) = PrimeTable.chunk29Part3 := rfl

private lemma oddPrimeLeaf190Entries2_map :
    oddPrimeLeaf190Entries2.map (·.p) = PrimeTable.chunk29Part4 := rfl

private lemma oddPrimeLeaf190Entries3_map :
    oddPrimeLeaf190Entries3.map (·.p) = PrimeTable.chunk30Part0 := rfl

private def oddPrimeLeaf190Init : TreeSummary :=
  ⟨15121, 15121, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf190Acc1 : TreeSummary :=
  ⟨15121, 15187, 8, ⟨9741677345461601, 8128⟩, ⟨643028074683, 8128⟩, ⟨643070522524, 8128⟩, ⟨1208287536533266540904297, 8112⟩, ⟨1208287536533266541428350, 8112⟩⟩

private lemma oddPrimeLeaf190Entries0Part0_fold :
    oddPrimeLeaf190Entries0Part0.foldl addEntrySummary oddPrimeLeaf190Init = oddPrimeLeaf190Acc1 := rfl

private lemma oddPrimeLeaf190Entries0Part0_all :
    oddPrimeLeaf190Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf190Acc2 : TreeSummary :=
  ⟨15121, 15259, 15, ⟨18223990592684353, 8128⟩, ⟨1200192257480, 8128⟩, ⟨1200271305353, 8128⟩, ⟨1207732042632219228139266, 8112⟩, ⟨1207732042632219229121415, 8112⟩⟩

private lemma oddPrimeLeaf190Entries0Part1_fold :
    oddPrimeLeaf190Entries0Part1.foldl addEntrySummary oddPrimeLeaf190Acc1 = oddPrimeLeaf190Acc2 := rfl

private lemma oddPrimeLeaf190Entries0Part1_all :
    oddPrimeLeaf190Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf190Acc3 : TreeSummary :=
  ⟨15121, 15307, 23, ⟨27880874368384033, 8128⟩, ⟨1832074668888, 8128⟩, ⟨1832195065696, 8128⟩, ⟨1207099938826118835205380, 8112⟩, ⟨1207099938826118836710553, 8112⟩⟩

private lemma oddPrimeLeaf190Entries1Part0_fold :
    oddPrimeLeaf190Entries1Part0.foldl addEntrySummary oddPrimeLeaf190Acc2 = oddPrimeLeaf190Acc3 := rfl

private lemma oddPrimeLeaf190Entries1Part0_all :
    oddPrimeLeaf190Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf190Acc4 : TreeSummary :=
  ⟨15121, 15361, 30, ⟨36300604133179813, 8128⟩, ⟨2381047443617, 8128⟩, ⟨2381203636250, 8128⟩, ⟨1206549084575746704430011, 8112⟩, ⟨1206549084575746706392384, 8112⟩⟩

private lemma oddPrimeLeaf190Entries1Part1_fold :
    oddPrimeLeaf190Entries1Part1.foldl addEntrySummary oddPrimeLeaf190Acc3 = oddPrimeLeaf190Acc4 := rfl

private lemma oddPrimeLeaf190Entries1Part1_all :
    oddPrimeLeaf190Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf190Acc5 : TreeSummary :=
  ⟨15121, 15401, 35, ⟨42296038327261982, 8128⟩, ⟨2770741255685, 8128⟩, ⟨2770922779461, 8128⟩, ⟨1206156991248020097339794, 8112⟩, ⟨1206156991248020099628484, 8112⟩⟩

private lemma oddPrimeLeaf190Entries2_fold :
    oddPrimeLeaf190Entries2.foldl addEntrySummary oddPrimeLeaf190Acc4 = oddPrimeLeaf190Acc5 := rfl

private lemma oddPrimeLeaf190Entries2_all :
    oddPrimeLeaf190Entries2.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf190Acc6 : TreeSummary :=
  ⟨15121, 15473, 43, ⟨51850393326349124, 8128⟩, ⟨3389278118359, 8128⟩, ⟨3389499688082, 8128⟩, ⟨1205532412676179110924676, 8112⟩, ⟨1205532412676179113735040, 8112⟩⟩

private lemma oddPrimeLeaf190Entries3Part0_fold :
    oddPrimeLeaf190Entries3Part0.foldl addEntrySummary oddPrimeLeaf190Acc5 = oddPrimeLeaf190Acc6 := rfl

private lemma oddPrimeLeaf190Entries3Part0_all :
    oddPrimeLeaf190Entries3Part0.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf190Entries3Part1_fold :
    oddPrimeLeaf190Entries3Part1.foldl addEntrySummary oddPrimeLeaf190Acc6 = oddPrimeLeaf190Summary := rfl

private lemma oddPrimeLeaf190Entries3Part1_all :
    oddPrimeLeaf190Entries3Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf190_summary : leafSummary oddPrimeLeaf190Entries = oddPrimeLeaf190Summary := by
  change oddPrimeLeaf190Entries.foldl addEntrySummary oddPrimeLeaf190Init = oddPrimeLeaf190Summary
  simp only [oddPrimeLeaf190Entries, oddPrimeLeaf190Entries0, oddPrimeLeaf190Entries1, oddPrimeLeaf190Entries3, List.foldl_append,
    oddPrimeLeaf190Entries0Part0_fold, oddPrimeLeaf190Entries0Part1_fold, oddPrimeLeaf190Entries1Part0_fold,
    oddPrimeLeaf190Entries1Part1_fold, oddPrimeLeaf190Entries2_fold, oddPrimeLeaf190Entries3Part0_fold,
    oddPrimeLeaf190Entries3Part1_fold]

private lemma oddPrimeLeaf190_all : oddPrimeLeaf190Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf190Entries, oddPrimeLeaf190Entries0, oddPrimeLeaf190Entries1, oddPrimeLeaf190Entries3, List.all_append,
    oddPrimeLeaf190Entries0Part0_all, oddPrimeLeaf190Entries0Part1_all, oddPrimeLeaf190Entries1Part0_all,
    oddPrimeLeaf190Entries1Part1_all, oddPrimeLeaf190Entries2_all, oddPrimeLeaf190Entries3Part0_all,
    oddPrimeLeaf190Entries3Part1_all, Bool.and_self]

lemma oddPrimeLeaf190_ok : checkOddPrimeTree oddPrimeLeaf190 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf190Summary oddPrimeLeaf190Entries
    (by decide) oddPrimeLeaf190_summary oddPrimeLeaf190_all (by decide)

def oddPrimeLeaf190PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk29Part2, PrimeTable.chunk29Part3, PrimeTable.chunk29Part4, PrimeTable.chunk30Part0]

lemma oddPrimeLeaf190_primes :
    (treeFlatten oddPrimeLeaf190).map (·.p) = oddPrimeLeaf190PrimeParts.flatten := by
  change oddPrimeLeaf190Entries.map (·.p) = oddPrimeLeaf190PrimeParts.flatten
  simp only [oddPrimeLeaf190Entries, oddPrimeLeaf190PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf190Entries0_map, oddPrimeLeaf190Entries1_map, oddPrimeLeaf190Entries2_map, oddPrimeLeaf190Entries3_map]

private lemma oddPrimeLeaf195Entries0_map :
    oddPrimeLeaf195Entries0.map (·.p) = PrimeTable.chunk30Part1 := rfl

private lemma oddPrimeLeaf195Entries1_map :
    oddPrimeLeaf195Entries1.map (·.p) = PrimeTable.chunk30Part2 := rfl

private lemma oddPrimeLeaf195Entries2_map :
    oddPrimeLeaf195Entries2.map (·.p) = PrimeTable.chunk30Part3 := rfl

private lemma oddPrimeLeaf195Entries3_map :
    oddPrimeLeaf195Entries3.map (·.p) = PrimeTable.chunk30Part4 := rfl

private def oddPrimeLeaf195Init : TreeSummary :=
  ⟨15527, 15527, 0, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨0, 8192⟩, ⟨1, 8192⟩, ⟨1, 8192⟩⟩

private def oddPrimeLeaf195Acc1 : TreeSummary :=
  ⟨15527, 15601, 8, ⟨9482379207474564, 8128⟩, ⟨609253385205, 8128⟩, ⟨609292533011, 8128⟩, ⟨1208304522149672496300476, 8112⟩, ⟨1208304522149672496824534, 8112⟩⟩

private lemma oddPrimeLeaf195Entries0Part0_fold :
    oddPrimeLeaf195Entries0Part0.foldl addEntrySummary oddPrimeLeaf195Init = oddPrimeLeaf195Acc1 := rfl

private lemma oddPrimeLeaf195Entries0Part0_all :
    oddPrimeLeaf195Entries0Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf195Acc2 : TreeSummary :=
  ⟨15527, 15649, 15, ⟨17742525181100881, 8128⟩, ⟨1137613813033, 8128⟩, ⟨1137686759618, 8128⟩, ⟨1207763567251808965799570, 8112⟩, ⟨1207763567251808966781741, 8112⟩⟩

private lemma oddPrimeLeaf195Entries0Part1_fold :
    oddPrimeLeaf195Entries0Part1.foldl addEntrySummary oddPrimeLeaf195Acc1 = oddPrimeLeaf195Acc2 := rfl

private lemma oddPrimeLeaf195Entries0Part1_all :
    oddPrimeLeaf195Entries0Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf195Acc3 : TreeSummary :=
  ⟨15527, 15733, 23, ⟨27146364600216389, 8128⟩, ⟨1736817523949, 8128⟩, ⟨1736928653788, 8128⟩, ⟨1207148007029849469904259, 8112⟩, ⟨1207148007029849471409487, 8112⟩⟩

private lemma oddPrimeLeaf195Entries1Part0_fold :
    oddPrimeLeaf195Entries1Part0.foldl addEntrySummary oddPrimeLeaf195Acc2 = oddPrimeLeaf195Acc3 := rfl

private lemma oddPrimeLeaf195Entries1Part0_all :
    oddPrimeLeaf195Entries1Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf195Acc4 : TreeSummary :=
  ⟨15527, 15787, 30, ⟨35340764869467324, 8128⟩, ⟨2256800988727, 8128⟩, ⟨2256945116745, 8128⟩, ⟨1206611870630627076902200, 8112⟩, ⟨1206611870630627078864669, 8112⟩⟩

private lemma oddPrimeLeaf195Entries1Part1_fold :
    oddPrimeLeaf195Entries1Part1.foldl addEntrySummary oddPrimeLeaf195Acc3 = oddPrimeLeaf195Acc4 := rfl

private lemma oddPrimeLeaf195Entries1Part1_all :
    oddPrimeLeaf195Entries1Part1.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf195Acc5 : TreeSummary :=
  ⟨15527, 15877, 38, ⟨44668521239012498, 8128⟩, ⟨2846348271830, 8128⟩, ⟨2846529663803, 8128⟩, ⟨1206001871817726701856654, 8112⟩, ⟨1206001871817726704341192, 8112⟩⟩

private lemma oddPrimeLeaf195Entries2Part0_fold :
    oddPrimeLeaf195Entries2Part0.foldl addEntrySummary oddPrimeLeaf195Acc4 = oddPrimeLeaf195Acc5 := rfl

private lemma oddPrimeLeaf195Entries2Part0_all :
    oddPrimeLeaf195Entries2Part0.all checkPrimeLeafEntry = true := rfl

private def oddPrimeLeaf195Acc6 : TreeSummary :=
  ⟨15527, 15919, 45, ⟨52790464700282014, 8128⟩, ⟨3357176804906, 8128⟩, ⟨3357390327415, 8128⟩, ⟨1205470979706010246199359, 8112⟩, ⟨1205470979706010249140279, 8112⟩⟩

private lemma oddPrimeLeaf195Entries2Part1_fold :
    oddPrimeLeaf195Entries2Part1.foldl addEntrySummary oddPrimeLeaf195Acc5 = oddPrimeLeaf195Acc6 := rfl

private lemma oddPrimeLeaf195Entries2Part1_all :
    oddPrimeLeaf195Entries2Part1.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf195Entries3_fold :
    oddPrimeLeaf195Entries3.foldl addEntrySummary oddPrimeLeaf195Acc6 = oddPrimeLeaf195Summary := rfl

private lemma oddPrimeLeaf195Entries3_all :
    oddPrimeLeaf195Entries3.all checkPrimeLeafEntry = true := rfl

private lemma oddPrimeLeaf195_summary : leafSummary oddPrimeLeaf195Entries = oddPrimeLeaf195Summary := by
  change oddPrimeLeaf195Entries.foldl addEntrySummary oddPrimeLeaf195Init = oddPrimeLeaf195Summary
  simp only [oddPrimeLeaf195Entries, oddPrimeLeaf195Entries0, oddPrimeLeaf195Entries1, oddPrimeLeaf195Entries2, List.foldl_append,
    oddPrimeLeaf195Entries0Part0_fold, oddPrimeLeaf195Entries0Part1_fold, oddPrimeLeaf195Entries1Part0_fold,
    oddPrimeLeaf195Entries1Part1_fold, oddPrimeLeaf195Entries2Part0_fold, oddPrimeLeaf195Entries2Part1_fold,
    oddPrimeLeaf195Entries3_fold]

private lemma oddPrimeLeaf195_all : oddPrimeLeaf195Entries.all checkPrimeLeafEntry = true := by
  simp only [oddPrimeLeaf195Entries, oddPrimeLeaf195Entries0, oddPrimeLeaf195Entries1, oddPrimeLeaf195Entries2, List.all_append,
    oddPrimeLeaf195Entries0Part0_all, oddPrimeLeaf195Entries0Part1_all, oddPrimeLeaf195Entries1Part0_all,
    oddPrimeLeaf195Entries1Part1_all, oddPrimeLeaf195Entries2Part0_all, oddPrimeLeaf195Entries2Part1_all,
    oddPrimeLeaf195Entries3_all, Bool.and_self]

lemma oddPrimeLeaf195_ok : checkOddPrimeTree oddPrimeLeaf195 = true :=
  checkOddPrimeTree_leaf_ok oddPrimeLeaf195Summary oddPrimeLeaf195Entries
    (by decide) oddPrimeLeaf195_summary oddPrimeLeaf195_all (by decide)

def oddPrimeLeaf195PrimeParts : List (List ℕ) :=
  [PrimeTable.chunk30Part1, PrimeTable.chunk30Part2, PrimeTable.chunk30Part3, PrimeTable.chunk30Part4]

lemma oddPrimeLeaf195_primes :
    (treeFlatten oddPrimeLeaf195).map (·.p) = oddPrimeLeaf195PrimeParts.flatten := by
  change oddPrimeLeaf195Entries.map (·.p) = oddPrimeLeaf195PrimeParts.flatten
  simp only [oddPrimeLeaf195Entries, oddPrimeLeaf195PrimeParts, List.map_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, oddPrimeLeaf195Entries0_map, oddPrimeLeaf195Entries1_map, oddPrimeLeaf195Entries2_map, oddPrimeLeaf195Entries3_map]

lemma oddPrimeNode190To195_ok : checkOddPrimeTree oddPrimeNode190To195 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode190To195Summary oddPrimeLeaf190 oddPrimeLeaf195
    (by decide) rfl oddPrimeLeaf190_ok oddPrimeLeaf195_ok

def oddPrimeNode190To195PrimeParts : List (List ℕ) :=
  oddPrimeLeaf190PrimeParts ++ oddPrimeLeaf195PrimeParts

lemma oddPrimeNode190To195_primes :
    (treeFlatten oddPrimeNode190To195).map (·.p) = oddPrimeNode190To195PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode190To195Summary oddPrimeLeaf190 oddPrimeLeaf195
    oddPrimeLeaf190PrimeParts oddPrimeLeaf195PrimeParts
    oddPrimeLeaf190_primes oddPrimeLeaf195_primes

lemma oddPrimeNode180To195_ok : checkOddPrimeTree oddPrimeNode180To195 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode180To195Summary oddPrimeNode180To185 oddPrimeNode190To195
    (by decide) rfl oddPrimeNode180To185_ok oddPrimeNode190To195_ok

def oddPrimeNode180To195PrimeParts : List (List ℕ) :=
  oddPrimeNode180To185PrimeParts ++ oddPrimeNode190To195PrimeParts

lemma oddPrimeNode180To195_primes :
    (treeFlatten oddPrimeNode180To195).map (·.p) = oddPrimeNode180To195PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode180To195Summary oddPrimeNode180To185 oddPrimeNode190To195
    oddPrimeNode180To185PrimeParts oddPrimeNode190To195PrimeParts
    oddPrimeNode180To185_primes oddPrimeNode190To195_primes

lemma oddPrimeNode160To195_ok : checkOddPrimeTree oddPrimeNode160To195 = true :=
  checkOddPrimeTree_node_ok oddPrimeNode160To195Summary oddPrimeNode160To175 oddPrimeNode180To195
    (by decide) rfl oddPrimeNode160To175_ok oddPrimeNode180To195_ok

def oddPrimeNode160To195PrimeParts : List (List ℕ) :=
  oddPrimeNode160To175PrimeParts ++ oddPrimeNode180To195PrimeParts

lemma oddPrimeNode160To195_primes :
    (treeFlatten oddPrimeNode160To195).map (·.p) = oddPrimeNode160To195PrimeParts.flatten :=
  treeFlatten_map_node oddPrimeNode160To195Summary oddPrimeNode160To175 oddPrimeNode180To195
    oddPrimeNode160To175PrimeParts oddPrimeNode180To195PrimeParts
    oddPrimeNode160To175_primes oddPrimeNode180To195_primes

end BuchstabSwitching.SieveInst.PrimeTreeCertificates
