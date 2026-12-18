import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTreeBounds05.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaTrees05

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTreeBounds05 :
  (∀ d ∈ ([BuchstabSwitchingK2.FiniteSlabs.d231,BuchstabSwitchingK2.FiniteSlabs.d521,BuchstabSwitchingK2.FiniteSlabs.d582,BuchstabSwitchingK2.FiniteSlabs.d214,
    BuchstabSwitchingK2.FiniteSlabs.d398,BuchstabSwitchingK2.FiniteSlabs.d533,BuchstabSwitchingK2.FiniteSlabs.d367,BuchstabSwitchingK2.FiniteSlabs.d419,
    BuchstabSwitchingK2.FiniteSlabs.d586,BuchstabSwitchingK2.FiniteSlabs.d324,BuchstabSwitchingK2.FiniteSlabs.d289,BuchstabSwitchingK2.FiniteSlabs.d337,
    BuchstabSwitchingK2.FiniteSlabs.d496,BuchstabSwitchingK2.FiniteSlabs.d313,BuchstabSwitchingK2.FiniteSlabs.d245,BuchstabSwitchingK2.FiniteSlabs.d255,
    BuchstabSwitchingK2.FiniteSlabs.d486,BuchstabSwitchingK2.FiniteSlabs.d355,BuchstabSwitchingK2.FiniteSlabs.d390,BuchstabSwitchingK2.FiniteSlabs.d472,
    BuchstabSwitchingK2.FiniteSlabs.d225,BuchstabSwitchingK2.FiniteSlabs.d598,BuchstabSwitchingK2.FiniteSlabs.d463,BuchstabSwitchingK2.FiniteSlabs.d450,
    BuchstabSwitchingK2.FiniteSlabs.d424,BuchstabSwitchingK2.FiniteSlabs.d336,BuchstabSwitchingK2.FiniteSlabs.d312,BuchstabSwitchingK2.FiniteSlabs.d296,
    BuchstabSwitchingK2.FiniteSlabs.d280,BuchstabSwitchingK2.FiniteSlabs.d264,BuchstabSwitchingK2.FiniteSlabs.d447,BuchstabSwitchingK2.FiniteSlabs.d524,
    BuchstabSwitchingK2.FiniteSlabs.d530,BuchstabSwitchingK2.FiniteSlabs.d459,BuchstabSwitchingK2.FiniteSlabs.d596,BuchstabSwitchingK2.FiniteSlabs.d468,
    BuchstabSwitchingK2.FiniteSlabs.d556,BuchstabSwitchingK2.FiniteSlabs.d401,BuchstabSwitchingK2.FiniteSlabs.d385,BuchstabSwitchingK2.FiniteSlabs.d483,
    BuchstabSwitchingK2.FiniteSlabs.d372,BuchstabSwitchingK2.FiniteSlabs.d331,BuchstabSwitchingK2.FiniteSlabs.d308,BuchstabSwitchingK2.FiniteSlabs.d497,
    BuchstabSwitchingK2.FiniteSlabs.d565,BuchstabSwitchingK2.FiniteSlabs.d415,BuchstabSwitchingK2.FiniteSlabs.d365,BuchstabSwitchingK2.FiniteSlabs.d538,
    BuchstabSwitchingK2.FiniteSlabs.d396,BuchstabSwitchingK2.FiniteSlabs.d412,BuchstabSwitchingK2.FiniteSlabs.d230,BuchstabSwitchingK2.FiniteSlabs.d244,
    BuchstabSwitchingK2.FiniteSlabs.d455,BuchstabSwitchingK2.FiniteSlabs.d532,BuchstabSwitchingK2.FiniteSlabs.d479,BuchstabSwitchingK2.FiniteSlabs.d321,
    BuchstabSwitchingK2.FiniteSlabs.d446,BuchstabSwitchingK2.FiniteSlabs.d427,BuchstabSwitchingK2.FiniteSlabs.d458,BuchstabSwitchingK2.FiniteSlabs.d595,
    BuchstabSwitchingK2.FiniteSlabs.d467,BuchstabSwitchingK2.FiniteSlabs.d481,BuchstabSwitchingK2.FiniteSlabs.d384,BuchstabSwitchingK2.FiniteSlabs.d371,
    BuchstabSwitchingK2.FiniteSlabs.d589,BuchstabSwitchingK2.FiniteSlabs.d330,BuchstabSwitchingK2.FiniteSlabs.d422,BuchstabSwitchingK2.FiniteSlabs.d584,
    BuchstabSwitchingK2.FiniteSlabs.d488,BuchstabSwitchingK2.FiniteSlabs.d491,BuchstabSwitchingK2.FiniteSlabs.d344,BuchstabSwitchingK2.FiniteSlabs.d498,
    BuchstabSwitchingK2.FiniteSlabs.d507,BuchstabSwitchingK2.FiniteSlabs.d383,BuchstabSwitchingK2.FiniteSlabs.d370,BuchstabSwitchingK2.FiniteSlabs.d350] : List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree),
  ∃ (aM lA pM lP : Int) (rW rC : Nat), BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.TreeBounds d aM lA pM lP rW rC) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d231⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d521⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d582⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d214⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d398⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d533⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d367⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d419⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d586⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d324⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d289⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d337⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d496⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d313⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d245⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d255⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d486⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d355⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d390⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d472⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d225⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d598⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d463⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d450⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d424⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d336⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d312⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d296⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d280⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d264⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d447⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d524⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d530⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d459⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d596⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d468⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d556⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d401⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d385⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d483⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d372⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d331⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d308⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d497⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d565⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d415⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d365⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d538⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d396⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d412⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d230⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d244⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d455⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d532⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d479⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d321⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d446⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d427⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d458⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d595⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d467⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d481⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d384⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d371⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d589⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d330⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d422⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d584⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d488⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d491⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d344⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d498⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d507⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d383⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d370⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d350⟩, ?_⟩
  exact fun _ h => nomatch h
