import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaJks02.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaJks02

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaJks02 :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d3 := BuchstabSwitchingK2.FiniteSlabs.d3
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let d213 := BuchstabSwitchingK2.FiniteSlabs.d213
let d260 := BuchstabSwitchingK2.FiniteSlabs.d260
let d261 := BuchstabSwitchingK2.FiniteSlabs.d261
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.JksSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(16,10,d261),(16,11,d1),(16,11,d4),(16,11,d5),(16,11,d261),(16,12,d1),(16,12,d4),(16,12,d5),(16,12,d261),(16,13,d1),(16,13,d4),(16,13,d5),
      (16,14,d1),(16,14,d4),(16,14,d5),(16,15,d1),(16,15,d4),(16,15,d5),(17,0,d0),(17,1,d1),(17,2,d5),(17,3,d4),(17,3,d5),(17,4,d3),
      (17,4,d4),(17,4,d5),(17,5,d3),(17,5,d4),(17,5,d5),(17,5,d260),(17,6,d3),(17,6,d4),(17,6,d5),(17,6,d260),(17,7,d3),(17,7,d4),
      (17,7,d5),(17,7,d260),(17,8,d4),(17,8,d5),(17,8,d261),(17,9,d4),(17,9,d5),(17,9,d261),(17,10,d1),(17,10,d4),(17,10,d5),(17,10,d261),
      (17,11,d1),(17,11,d4),(17,11,d5),(17,12,d1),(17,12,d4),(17,12,d5),(17,13,d1),(17,13,d4),(17,13,d5),(17,14,d1),(17,14,d4),(17,14,d5),
      (17,15,d1),(17,15,d4),(17,15,d5),(17,16,d1),(17,16,d4),(17,16,d5),(18,0,d0),(18,1,d1),(18,2,d5),(18,3,d4),(18,4,d3),(18,4,d4),
      (18,4,d5),(18,5,d3),(18,5,d4),(18,5,d5),(18,5,d260),(18,6,d3),(18,6,d4),(18,6,d5),(18,6,d260),(18,7,d3),(18,7,d4),(18,7,d5),
      (18,8,d4),(18,8,d5),(18,8,d261),(18,9,d4),(18,9,d5),(18,9,d261),(18,10,d4),(18,10,d5),(18,10,d261),(18,11,d4),(18,11,d5),(18,12,d1),
      (18,12,d4),(18,12,d5),(18,13,d1),(18,13,d4),(18,13,d5),(18,14,d1),(18,14,d4),(18,14,d5),(18,15,d1),(18,15,d4),(18,15,d5),(18,16,d1),
      (18,16,d5),(18,16,d213),(18,17,d1),(18,17,d5),(18,17,d213),(19,0,d0),(19,1,d1),(19,2,d5),(19,3,d4),(19,4,d3),(19,4,d4),(19,4,d5),
      (19,5,d3),(19,5,d4),(19,5,d5),(19,5,d260),(19,6,d3),(19,6,d4),(19,6,d5),(19,6,d260),(19,7,d3),(19,7,d4),(19,7,d5),(19,8,d4),
      (19,8,d5),(19,8,d261),(19,9,d4),(19,9,d5),(19,9,d261),(19,10,d4),(19,10,d5),(19,11,d4),(19,11,d5),(19,12,d4),(19,12,d5),(19,13,d1),
      (19,13,d4),(19,13,d5),(19,14,d1),(19,14,d4),(19,14,d5),(19,15,d1),(19,15,d5),(19,15,d213),(19,16,d1),(19,16,d5),(19,16,d213),(19,17,d1),
      (19,17,d5),(19,17,d213),(19,18,d1),(19,18,d5),(19,18,d213),(20,0,d0),(20,1,d1),(20,2,d5),(20,3,d4),(20,4,d3),(20,4,d4),(20,5,d3),
      (20,5,d4),(20,5,d5),(20,5,d260),(20,6,d3),(20,6,d4),(20,6,d5),(20,6,d260),(20,7,d3),(20,7,d4),(20,7,d5),(20,8,d4),(20,8,d5),
      (20,8,d261),(20,9,d4),(20,9,d5),(20,9,d261),(20,10,d4),(20,10,d5),(20,11,d4),(20,11,d5),(20,12,d4),(20,12,d5),(20,13,d4),(20,13,d5),
      (20,14,d1),(20,14,d4),(20,14,d5),(20,15,d1),(20,15,d5),(20,15,d213),(20,16,d1),(20,16,d5),(20,16,d213),(20,17,d1),(20,17,d5),(20,17,d213),
      (20,18,d1),(20,18,d5),(20,18,d213),(20,19,d1),(20,19,d5),(20,19,d213),(21,0,d0),(21,1,d1),(21,2,d5),(21,3,d4),(21,4,d3),(21,4,d4),
      (21,5,d3),(21,5,d4),(21,5,d5),(21,5,d260),(21,6,d3),(21,6,d4),(21,6,d5),(21,6,d260),(21,7,d3),(21,7,d4),(21,7,d5),(21,8,d4),
      (21,8,d5),(21,8,d261),(21,9,d4),(21,9,d5),(21,9,d261),(21,10,d4),(21,10,d5),(21,11,d4),(21,11,d5),(21,12,d4),(21,12,d5),(21,13,d4),
      (21,13,d5),(21,14,d5),(21,14,d213),(21,15,d1),(21,15,d5),(21,15,d213),(21,16,d1),(21,16,d5),(21,16,d213),(21,17,d1),(21,17,d5),(21,17,d213),
      (21,18,d1),(21,18,d5),(21,18,d213),(21,19,d1),(21,19,d5),(21,19,d213),(21,20,d1),(21,20,d5),(21,20,d213),(22,0,d0),(22,1,d1),(22,2,d5),
      (22,3,d4),(22,4,d3),(22,4,d4),(22,5,d3),(22,5,d4),(22,5,d5),(22,5,d260),(22,6,d3),(22,6,d4),(22,6,d5),(22,7,d4),(22,7,d5),
      (22,7,d261),(22,8,d4),(22,8,d5),(22,8,d261),(22,9,d4),(22,9,d5),(22,10,d4),(22,10,d5),(22,11,d4),(22,11,d5),(22,12,d4),(22,12,d5),
      (22,13,d4),(22,13,d5),(22,14,d5),(22,14,d213),(22,15,d5),(22,15,d213),(22,16,d5),(22,16,d213),(22,17,d1),(22,17,d5),(22,17,d213),(22,18,d1),
      (22,18,d5),(22,18,d213),(22,19,d1),(22,19,d5),(22,19,d213),(22,20,d1),(22,20,d5),(22,20,d213),(22,21,d1),(22,21,d5),(22,21,d213),(23,0,d0),
      (23,1,d1),(23,2,d5),(23,3,d4),(23,4,d3),(23,4,d4),(23,5,d3),(23,5,d4),(23,6,d3),(23,6,d4),(23,6,d5),(23,7,d4),(23,7,d5),
      (23,7,d261),(23,8,d4),(23,8,d5),(23,9,d4),(23,9,d5),(23,10,d4),(23,10,d5),(23,11,d4),(23,11,d5),(23,12,d4),(23,12,d5),(23,13,d5),
      (23,13,d213),(23,14,d5),(23,14,d213),(23,15,d5),(23,15,d213),(23,16,d5),(23,16,d213),(23,17,d5),(23,17,d213),(23,18,d1),(23,18,d5),(23,18,d213),
      (23,19,d1),(23,19,d5),(23,19,d213),(23,20,d1),(23,20,d5),(23,20,d213),(23,21,d1),(23,21,d5),(23,21,d213),(23,22,d1),(23,22,d5),(23,22,d213),
      (24,0,d0),(24,1,d1),(24,2,d5),(24,3,d4),(24,4,d3),(24,4,d4),(24,5,d3),(24,5,d4),(24,6,d4),(24,6,d261),(24,7,d4),(24,7,d5),
      (24,7,d261),(24,8,d4),(24,8,d5),(24,9,d4),(24,9,d5),(24,10,d4),(24,10,d5),(24,11,d4),(24,11,d5),(24,12,d5),(24,12,d213),(24,13,d5),
      (24,13,d213),(24,14,d5),(24,14,d213),(24,15,d5),(24,15,d213),(24,16,d5),(24,16,d213),(24,17,d5),(24,17,d213),(24,18,d5),(24,18,d213),(24,19,d5),
      (24,19,d213),(24,20,d1),(24,20,d5),(24,20,d213),(24,21,d1),(24,21,d5),(24,21,d213)] : List (Nat × Nat × BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2.1 x.2.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_403⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_404⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_405⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_406⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_407⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_408⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_409⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_410⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_411⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_412⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_413⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_414⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_415⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_416⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_417⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_418⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_419⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_420⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_421⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_422⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_423⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_424⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_425⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_426⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_427⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_428⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_429⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_430⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_431⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_432⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_433⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_434⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_435⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_436⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_437⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_438⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_439⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_440⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_441⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_442⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_443⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_444⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_445⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_446⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_447⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_448⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_449⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_450⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_451⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_452⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_453⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_454⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_455⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_456⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_457⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_458⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_459⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_460⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_461⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_462⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_463⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_464⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_465⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_466⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_467⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_468⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_469⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_470⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_471⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_472⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_473⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_474⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_475⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_476⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_477⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_478⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_479⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_480⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_481⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_482⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_483⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_484⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_485⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_486⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_487⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_488⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_489⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_490⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_491⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_492⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_493⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_494⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_495⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_496⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_497⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_498⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_499⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_500⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_501⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_502⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_503⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_504⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_505⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_506⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_507⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_508⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_509⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_510⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_511⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_512⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_513⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_514⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_515⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_516⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_517⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_518⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_519⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_520⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_521⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_522⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_523⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_524⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_525⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_526⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_527⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_528⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_529⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_530⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_531⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_532⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_533⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_534⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_535⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_536⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_537⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_538⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_539⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_540⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_541⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_542⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_543⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_544⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_545⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_546⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_547⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_548⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_549⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_550⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_551⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_552⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_553⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_554⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_555⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_556⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_557⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_558⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_559⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_560⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_561⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_562⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_563⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_564⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_565⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_566⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_567⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_568⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_569⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_570⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_571⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_572⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_573⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_574⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_575⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_576⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_577⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_578⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_579⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_580⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_581⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_582⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_583⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_584⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_585⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_586⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_587⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_588⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_589⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_590⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_591⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_592⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_593⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_594⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_595⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_596⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_597⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_598⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_599⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_600⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_601⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_602⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_603⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_604⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_605⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_606⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_607⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_608⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_609⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_610⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_611⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_612⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_613⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_614⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_615⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_616⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_617⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_618⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_619⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_620⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_621⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_622⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_623⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_624⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_625⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_626⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_627⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_628⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_629⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_630⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_631⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_632⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_633⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_634⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_635⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_636⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_637⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_638⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_639⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_640⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_641⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_642⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_643⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_644⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_645⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_646⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_647⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_648⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_649⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_650⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_651⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_652⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_653⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_654⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_655⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_656⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_657⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_658⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_659⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_660⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_661⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_662⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_663⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_664⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_665⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_666⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_667⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_668⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_669⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_670⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_671⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_672⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_673⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_674⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_675⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_676⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_677⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_678⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_679⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_680⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_681⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_682⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_683⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_684⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_685⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_686⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_687⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_688⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_689⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_690⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_691⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_692⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_693⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_694⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_695⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_696⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_697⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_698⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_699⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_700⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_701⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_702⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_703⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_704⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_705⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_706⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_707⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_708⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_709⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_710⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_711⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_712⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_713⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_714⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_715⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_716⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_717⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_718⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_719⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_720⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_721⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_722⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_723⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_724⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_725⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_726⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_727⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_728⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_729⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_730⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_731⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_732⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_733⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_734⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_735⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_736⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_737⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_738⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_739⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_740⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_741⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_742⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_743⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_744⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_745⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_746⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_747⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_748⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_749⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_750⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_751⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_752⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_753⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_754⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_755⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_756⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_757⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_758⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_759⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_760⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_761⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_762⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_763⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_764⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_765⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_766⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_767⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_768⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_769⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_770⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_771⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_772⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_773⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_774⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_775⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_776⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_777⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_778⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_779⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_780⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_781⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_782⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_783⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_784⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_785⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_786⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_787⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_788⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_789⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_790⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_791⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_792⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_793⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_794⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_795⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_796⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_797⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_798⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_799⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_800⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_801⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_802⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_803⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_804⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, jksSpec_805⟩, ?_⟩
  exact fun _ h => nomatch h
