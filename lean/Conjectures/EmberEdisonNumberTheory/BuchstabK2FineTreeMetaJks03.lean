import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaJks03.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaJks03

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaJks03 :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d3 := BuchstabSwitchingK2.FiniteSlabs.d3
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let d213 := BuchstabSwitchingK2.FiniteSlabs.d213
let d261 := BuchstabSwitchingK2.FiniteSlabs.d261
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.JksSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(24,22,d1),(24,22,d5),(24,22,d213),(24,23,d1),(24,23,d5),(24,23,d213),(25,0,d0),(25,1,d1),(25,2,d5),(25,3,d4),(25,4,d3),(25,4,d4),
      (25,5,d3),(25,5,d4),(25,6,d4),(25,6,d261),(25,7,d4),(25,7,d5),(25,7,d261),(25,8,d4),(25,8,d5),(25,9,d4),(25,9,d5),(25,10,d4),
      (25,10,d5),(25,11,d5),(25,11,d213),(25,12,d5),(25,12,d213),(25,13,d5),(25,13,d213),(25,14,d5),(25,14,d213),(25,15,d5),(25,15,d213),(25,16,d5),
      (25,16,d213),(25,17,d5),(25,17,d213),(25,18,d5),(25,18,d213),(25,19,d5),(25,19,d213),(25,20,d5),(25,20,d213),(25,21,d1),(25,21,d5),(25,21,d213),
      (25,22,d1),(25,22,d5),(25,22,d213),(25,23,d1),(25,23,d5),(25,23,d213),(25,24,d1),(25,24,d5),(25,24,d213),(26,0,d0),(26,1,d1),(26,2,d5),
      (26,3,d4),(26,4,d3),(26,4,d4),(26,5,d3),(26,5,d4),(26,6,d4),(26,6,d261),(26,7,d4),(26,7,d261),(26,8,d4),(26,8,d5),(26,9,d4),
      (26,9,d5),(26,10,d4),(26,10,d5),(26,11,d5),(26,11,d213),(26,12,d5),(26,12,d213),(26,13,d5),(26,13,d213),(26,14,d5),(26,14,d213),(26,15,d5),
      (26,15,d213),(26,16,d5),(26,16,d213),(26,17,d5),(26,17,d213),(26,18,d5),(26,18,d213),(26,19,d5),(26,19,d213),(26,20,d5),(26,20,d213),(26,21,d5),
      (26,21,d213),(26,22,d1),(26,22,d5),(26,22,d213),(26,23,d1),(26,23,d5),(26,23,d213),(26,24,d1),(26,24,d5),(26,24,d213),(26,25,d1),(26,25,d5),
      (26,25,d213),(27,0,d0),(27,1,d1),(27,2,d5),(27,3,d4),(27,4,d3),(27,4,d4),(27,5,d3),(27,5,d4),(27,6,d4),(27,6,d261),(27,7,d4),
      (27,7,d261),(27,8,d4),(27,8,d5),(27,9,d4),(27,9,d5),(27,10,d4),(27,10,d5),(27,11,d5),(27,11,d213),(27,12,d5),(27,12,d213),(27,13,d5),
      (27,13,d213),(27,14,d5),(27,14,d213),(27,15,d5),(27,15,d213),(27,16,d5),(27,16,d213),(27,17,d5),(27,17,d213),(27,18,d5),(27,18,d213),(27,19,d5),
      (27,19,d213),(27,20,d5),(27,20,d213),(27,21,d5),(27,21,d213),(27,22,d5),(27,22,d213),(27,23,d1),(27,23,d5),(27,23,d213),(27,24,d1),(27,24,d5),
      (27,24,d213),(27,25,d1),(27,25,d5),(27,25,d213),(27,26,d1),(27,26,d5),(27,26,d213),(28,0,d0),(28,1,d1),(28,2,d5),(28,3,d4),(28,4,d3),
      (28,4,d4),(28,5,d4),(28,5,d261),(28,6,d4),(28,6,d261),(28,7,d4),(28,7,d261),(28,8,d4),(28,8,d5),(28,9,d4),(28,9,d5),(28,10,d4),
      (28,10,d5),(28,11,d5),(28,11,d213),(28,12,d5),(28,12,d213),(28,13,d5),(28,13,d213),(28,14,d5),(28,14,d213),(28,15,d5),(28,15,d213),(28,16,d5),
      (28,16,d213),(28,17,d5),(28,17,d213),(28,18,d5),(28,18,d213),(28,19,d5),(28,19,d213),(28,20,d5),(28,20,d213),(28,21,d5),(28,21,d213),(28,22,d5),
      (28,22,d213),(28,23,d5),(28,23,d213),(28,24,d5),(28,24,d213),(28,25,d5),(28,25,d213),(28,26,d1),(28,26,d5),(28,27,d1),(28,27,d5),(29,0,d0),
      (29,1,d1),(29,2,d5),(29,3,d4),(29,4,d3),(29,4,d4),(29,5,d4),(29,5,d261),(29,6,d4),(29,6,d261),(29,7,d4),(29,8,d4),(29,8,d5),
      (29,9,d4),(29,9,d5),(29,10,d5),(29,10,d213),(29,11,d5),(29,11,d213),(29,12,d5),(29,12,d213),(29,13,d5),(29,13,d213),(29,14,d5),(29,14,d213),
      (29,15,d5),(29,15,d213),(29,16,d5),(29,16,d213),(29,17,d5),(29,17,d213),(29,18,d5),(29,18,d213),(29,19,d5),(29,19,d213),(29,20,d5),(29,20,d213),
      (29,21,d5),(29,21,d213),(29,22,d5),(29,22,d213),(29,23,d5),(29,24,d5),(29,25,d5),(29,26,d5),(29,27,d5),(29,28,d1),(29,28,d5),(30,0,d0),
      (30,1,d1),(30,2,d5),(30,3,d4),(30,4,d3),(30,4,d4),(30,5,d4),(30,5,d261),(30,6,d4),(30,6,d261),(30,7,d4),(30,8,d4),(30,9,d4),
      (30,9,d5),(30,10,d5),(30,10,d213),(30,11,d5),(30,11,d213),(30,12,d5),(30,12,d213),(30,13,d5),(30,13,d213),(30,14,d5),(30,14,d213),(30,15,d5),
      (30,15,d213),(30,16,d5),(30,16,d213),(30,17,d5),(30,17,d213),(30,18,d5),(30,18,d213),(30,19,d5),(30,19,d213),(30,20,d5),(30,20,d213),(30,21,d5),
      (30,21,d213),(30,22,d5),(30,22,d213),(30,23,d5),(30,24,d5),(30,25,d5),(30,26,d5),(30,27,d5),(30,28,d5),(30,29,d1),(30,29,d5),(31,0,d0),
      (31,1,d1),(31,2,d5),(31,3,d4),(31,4,d3),(31,4,d4),(31,5,d4),(31,5,d261),(31,6,d4),(31,6,d261),(31,7,d4),(31,8,d4),(31,9,d5),
      (31,9,d213),(31,10,d5),(31,10,d213),(31,11,d5),(31,11,d213),(31,12,d5),(31,12,d213),(31,13,d5),(31,13,d213),(31,14,d5),(31,14,d213),(31,15,d5),
      (31,15,d213),(31,16,d5),(31,16,d213),(31,17,d5),(31,17,d213),(31,18,d5),(31,18,d213),(31,19,d5),(31,19,d213),(31,20,d5),(31,20,d213),(31,21,d5),
      (31,21,d213),(31,22,d5),(31,23,d5),(31,24,d5),(31,25,d5),(31,26,d5),(31,27,d5),(31,28,d5),(31,29,d5),(31,30,d1),(31,30,d5),(32,0,d0),
      (32,1,d1),(32,2,d5),(32,3,d4),(32,4,d3),(32,4,d4),(32,5,d4),(32,5,d261),(32,6,d4),(32,6,d261),(32,7,d4),(32,8,d4),(32,9,d213),
      (32,10,d5),(32,10,d213),(32,11,d5),(32,11,d213),(32,12,d5),(32,12,d213),(32,13,d5),(32,13,d213),(32,14,d5),(32,14,d213),(32,15,d5),(32,15,d213),
      (32,16,d5),(32,16,d213),(32,17,d5),(32,17,d213),(32,18,d5),(32,18,d213),(32,19,d5),(32,19,d213),(32,20,d5),(32,20,d213),(32,21,d5),(32,21,d213),
      (32,22,d5),(32,23,d5),(32,24,d5),(32,25,d5),(32,26,d5),(32,27,d5),(32,28,d5)] : List (Nat × Nat × BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2.1 x.2.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_806⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_807⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_808⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_809⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_810⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_811⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_812⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_813⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_814⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_815⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_816⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_817⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_818⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_819⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_820⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_821⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_822⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_823⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_824⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_825⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_826⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_827⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_828⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_829⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_830⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_831⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_832⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_833⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_834⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_835⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_836⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_837⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_838⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_839⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_840⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_841⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_842⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_843⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_844⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_845⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_846⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_847⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_848⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_849⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_850⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_851⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_852⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_853⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_854⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_855⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_856⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_857⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_858⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_859⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_860⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_861⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_862⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_863⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_864⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_865⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_866⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_867⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_868⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_869⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_870⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_871⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_872⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_873⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_874⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_875⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_876⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_877⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_878⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_879⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_880⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_881⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_882⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_883⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_884⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_885⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_886⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_887⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_888⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_889⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_890⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_891⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_892⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_893⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_894⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_895⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_896⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_897⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_898⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_899⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_900⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_901⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_902⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_903⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_904⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_905⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_906⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_907⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_908⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_909⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_910⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_911⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_912⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_913⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_914⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_915⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_916⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_917⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_918⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_919⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_920⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_921⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_922⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_923⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_924⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_925⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_926⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_927⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_928⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_929⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_930⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_931⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_932⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_933⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_934⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_935⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_936⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_937⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_938⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_939⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_940⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_941⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_942⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_943⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_944⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_945⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_946⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_947⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_948⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_949⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_950⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_951⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_952⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_953⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_954⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_955⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_956⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_957⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_958⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_959⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_960⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_961⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_962⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_963⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_964⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_965⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_966⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_967⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_968⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_969⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_970⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_971⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_972⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_973⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_974⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_975⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_976⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_977⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_978⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_979⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_980⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_981⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_982⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_983⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_984⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_985⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_986⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_987⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_988⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_989⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_990⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_991⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_992⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_993⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_994⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_995⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_996⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_997⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_998⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_999⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1000⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1001⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1002⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1003⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1004⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1005⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1006⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1007⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1008⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1009⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1010⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1011⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1012⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1013⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1014⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1015⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1016⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1017⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1018⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1019⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1020⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1021⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1022⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1023⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1024⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1025⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1026⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1027⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1028⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1029⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1030⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1031⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1032⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1033⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1034⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1035⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1036⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1037⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1038⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1039⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1040⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1041⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1042⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1043⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1044⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1045⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1046⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1047⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1048⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1049⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1050⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1051⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1052⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1053⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1054⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1055⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1056⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1057⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1058⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1059⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1060⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1061⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1062⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1063⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1064⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1065⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1066⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1067⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1068⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1069⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1070⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1071⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1072⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1073⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1074⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1075⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1076⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1077⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1078⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1079⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1080⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1081⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1082⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1083⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1084⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1085⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1086⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1087⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1088⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1089⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1090⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1091⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1092⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1093⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1094⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1095⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1096⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1097⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1098⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1099⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1100⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1101⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1102⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1103⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1104⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1105⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1106⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1107⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1108⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1109⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1110⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1111⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1112⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1113⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1114⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1115⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1116⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1117⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1118⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1119⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1120⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1121⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1122⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1123⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1124⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1125⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1126⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1127⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1128⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1129⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1130⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1131⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1132⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1133⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1134⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1135⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1136⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1137⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1138⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1139⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1140⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1141⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1142⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1143⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1144⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1145⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1146⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1147⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1148⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1149⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1150⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1151⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1152⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1153⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1154⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1155⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1156⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1157⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1158⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1159⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1160⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1161⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1162⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1163⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1164⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1165⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1166⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1167⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1168⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1169⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1170⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1171⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1172⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1173⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1174⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1175⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1176⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1177⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1178⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1179⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1180⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1181⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1182⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1183⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1184⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1185⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1186⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1187⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1188⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1189⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1190⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1191⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1192⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1193⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1194⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1195⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1196⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1197⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1198⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1199⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1200⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1201⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1202⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1203⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1204⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1205⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1206⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1207⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_1208⟩, ?_⟩
  exact fun _ h => nomatch h
