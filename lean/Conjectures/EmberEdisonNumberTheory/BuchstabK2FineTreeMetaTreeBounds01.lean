import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTreeBounds01.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaTrees01

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTreeBounds01 :
  (∀ d ∈ ([BuchstabSwitchingK2.FiniteSlabs.d0,BuchstabSwitchingK2.FiniteSlabs.d1,BuchstabSwitchingK2.FiniteSlabs.d5,BuchstabSwitchingK2.FiniteSlabs.d4,
    BuchstabSwitchingK2.FiniteSlabs.d3,BuchstabSwitchingK2.FiniteSlabs.d2,BuchstabSwitchingK2.FiniteSlabs.d7,BuchstabSwitchingK2.FiniteSlabs.d8,
    BuchstabSwitchingK2.FiniteSlabs.d9,BuchstabSwitchingK2.FiniteSlabs.d10,BuchstabSwitchingK2.FiniteSlabs.d11,BuchstabSwitchingK2.FiniteSlabs.d12,
    BuchstabSwitchingK2.FiniteSlabs.d13,BuchstabSwitchingK2.FiniteSlabs.d14,BuchstabSwitchingK2.FiniteSlabs.d15,BuchstabSwitchingK2.FiniteSlabs.d476,
    BuchstabSwitchingK2.FiniteSlabs.d16,BuchstabSwitchingK2.FiniteSlabs.d426,BuchstabSwitchingK2.FiniteSlabs.d17,BuchstabSwitchingK2.FiniteSlabs.d18,
    BuchstabSwitchingK2.FiniteSlabs.d272,BuchstabSwitchingK2.FiniteSlabs.d20,BuchstabSwitchingK2.FiniteSlabs.d19,BuchstabSwitchingK2.FiniteSlabs.d22,
    BuchstabSwitchingK2.FiniteSlabs.d21,BuchstabSwitchingK2.FiniteSlabs.d23,BuchstabSwitchingK2.FiniteSlabs.d421,BuchstabSwitchingK2.FiniteSlabs.d46,
    BuchstabSwitchingK2.FiniteSlabs.d124,BuchstabSwitchingK2.FiniteSlabs.d162,BuchstabSwitchingK2.FiniteSlabs.d75,BuchstabSwitchingK2.FiniteSlabs.d105,
    BuchstabSwitchingK2.FiniteSlabs.d62,BuchstabSwitchingK2.FiniteSlabs.d102,BuchstabSwitchingK2.FiniteSlabs.d94,BuchstabSwitchingK2.FiniteSlabs.d79,
    BuchstabSwitchingK2.FiniteSlabs.d64,BuchstabSwitchingK2.FiniteSlabs.d133,BuchstabSwitchingK2.FiniteSlabs.d445,BuchstabSwitchingK2.FiniteSlabs.d253,
    BuchstabSwitchingK2.FiniteSlabs.d85,BuchstabSwitchingK2.FiniteSlabs.d185,BuchstabSwitchingK2.FiniteSlabs.d69,BuchstabSwitchingK2.FiniteSlabs.d174,
    BuchstabSwitchingK2.FiniteSlabs.d118,BuchstabSwitchingK2.FiniteSlabs.d87,BuchstabSwitchingK2.FiniteSlabs.d78,BuchstabSwitchingK2.FiniteSlabs.d70,
    BuchstabSwitchingK2.FiniteSlabs.d144,BuchstabSwitchingK2.FiniteSlabs.d252,BuchstabSwitchingK2.FiniteSlabs.d89,BuchstabSwitchingK2.FiniteSlabs.d74,
    BuchstabSwitchingK2.FiniteSlabs.d151,BuchstabSwitchingK2.FiniteSlabs.d123,BuchstabSwitchingK2.FiniteSlabs.d139,BuchstabSwitchingK2.FiniteSlabs.d117,
    BuchstabSwitchingK2.FiniteSlabs.d128,BuchstabSwitchingK2.FiniteSlabs.d553,BuchstabSwitchingK2.FiniteSlabs.d77,BuchstabSwitchingK2.FiniteSlabs.d155,
    BuchstabSwitchingK2.FiniteSlabs.d320,BuchstabSwitchingK2.FiniteSlabs.d97,BuchstabSwitchingK2.FiniteSlabs.d197,BuchstabSwitchingK2.FiniteSlabs.d84,
    BuchstabSwitchingK2.FiniteSlabs.d173,BuchstabSwitchingK2.FiniteSlabs.d150,BuchstabSwitchingK2.FiniteSlabs.d138,BuchstabSwitchingK2.FiniteSlabs.d101,
    BuchstabSwitchingK2.FiniteSlabs.d86,BuchstabSwitchingK2.FiniteSlabs.d93,BuchstabSwitchingK2.FiniteSlabs.d143,BuchstabSwitchingK2.FiniteSlabs.d122,
    BuchstabSwitchingK2.FiniteSlabs.d104,BuchstabSwitchingK2.FiniteSlabs.d88,BuchstabSwitchingK2.FiniteSlabs.d172,BuchstabSwitchingK2.FiniteSlabs.d161] : List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree),
  ∃ (aM lA pM lP : Int) (rW rC : Nat), BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.TreeBounds d aM lA pM lP rW rC) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d0⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d1⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d5⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d4⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d3⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d2⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d7⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d8⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d9⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d10⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d11⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d12⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d13⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d14⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d15⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d476⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d16⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d426⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d17⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d18⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d272⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d20⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d19⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d22⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d21⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d23⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d421⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d46⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d124⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d162⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d75⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d105⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d62⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d102⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d94⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d79⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d64⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d133⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d445⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d253⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d85⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d185⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d69⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d174⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d118⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d87⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d78⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d70⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d144⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d252⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d89⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d74⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d151⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d123⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d139⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d117⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d128⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d553⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d77⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d155⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d320⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d97⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d197⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d84⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d173⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d150⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d138⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d101⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d86⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d93⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d143⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d122⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d104⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d88⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d172⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, _, _, _, _, _, BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.bounds_d161⟩, ?_⟩
  exact fun _ h => nomatch h
