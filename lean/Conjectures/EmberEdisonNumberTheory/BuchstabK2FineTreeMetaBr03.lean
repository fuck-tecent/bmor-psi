import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr03.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr03

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr03 :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d3 := BuchstabSwitchingK2.FiniteSlabs.d3
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.BranchSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(20,(d0 :: d1 :: d5 :: BuchstabSwitchingK2.FiniteSlabs.dl365)),(20,BuchstabSwitchingK2.FiniteSlabs.dl1043),(20,BuchstabSwitchingK2.FiniteSlabs.dl1061),(20,BuchstabSwitchingK2.FiniteSlabs.dl1095),(20,BuchstabSwitchingK2.FiniteSlabs.dl1098),
    (20,BuchstabSwitchingK2.FiniteSlabs.dl1140),(20,BuchstabSwitchingK2.FiniteSlabs.dl1189),(20,BuchstabSwitchingK2.FiniteSlabs.dl290),(20,BuchstabSwitchingK2.FiniteSlabs.dl320),(20,BuchstabSwitchingK2.FiniteSlabs.dl334),
    (20,BuchstabSwitchingK2.FiniteSlabs.dl353),(20,BuchstabSwitchingK2.FiniteSlabs.dl356),(20,BuchstabSwitchingK2.FiniteSlabs.dl381),(20,BuchstabSwitchingK2.FiniteSlabs.dl418),(20,BuchstabSwitchingK2.FiniteSlabs.dl433),
    (20,BuchstabSwitchingK2.FiniteSlabs.dl507),(20,BuchstabSwitchingK2.FiniteSlabs.dl527),(20,BuchstabSwitchingK2.FiniteSlabs.dl590),(20,BuchstabSwitchingK2.FiniteSlabs.dl616),(20,BuchstabSwitchingK2.FiniteSlabs.dl641),
    (20,BuchstabSwitchingK2.FiniteSlabs.dl669),(20,BuchstabSwitchingK2.FiniteSlabs.dl685),(20,BuchstabSwitchingK2.FiniteSlabs.dl734),(20,BuchstabSwitchingK2.FiniteSlabs.dl764),(20,BuchstabSwitchingK2.FiniteSlabs.dl820),
    (20,BuchstabSwitchingK2.FiniteSlabs.dl840),(20,BuchstabSwitchingK2.FiniteSlabs.dl851),(20,BuchstabSwitchingK2.FiniteSlabs.dl878),(20,BuchstabSwitchingK2.FiniteSlabs.dl904),(20,BuchstabSwitchingK2.FiniteSlabs.dl924),
    (21,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl352)),(21,BuchstabSwitchingK2.FiniteSlabs.dl1100),(21,BuchstabSwitchingK2.FiniteSlabs.dl1142),(21,BuchstabSwitchingK2.FiniteSlabs.dl1224),(21,BuchstabSwitchingK2.FiniteSlabs.dl1293),
    (21,BuchstabSwitchingK2.FiniteSlabs.dl1327),(21,BuchstabSwitchingK2.FiniteSlabs.dl1331),(21,BuchstabSwitchingK2.FiniteSlabs.dl322),(21,BuchstabSwitchingK2.FiniteSlabs.dl337),(21,BuchstabSwitchingK2.FiniteSlabs.dl354),
    (21,BuchstabSwitchingK2.FiniteSlabs.dl367),(21,BuchstabSwitchingK2.FiniteSlabs.dl397),(21,BuchstabSwitchingK2.FiniteSlabs.dl412),(21,BuchstabSwitchingK2.FiniteSlabs.dl419),(21,BuchstabSwitchingK2.FiniteSlabs.dl449),
    (21,BuchstabSwitchingK2.FiniteSlabs.dl456),(21,BuchstabSwitchingK2.FiniteSlabs.dl529),(21,BuchstabSwitchingK2.FiniteSlabs.dl544),(21,BuchstabSwitchingK2.FiniteSlabs.dl618),(21,BuchstabSwitchingK2.FiniteSlabs.dl642),
    (21,BuchstabSwitchingK2.FiniteSlabs.dl670),(21,BuchstabSwitchingK2.FiniteSlabs.dl687),(21,BuchstabSwitchingK2.FiniteSlabs.dl705),(21,BuchstabSwitchingK2.FiniteSlabs.dl748),(21,BuchstabSwitchingK2.FiniteSlabs.dl785),
    (21,BuchstabSwitchingK2.FiniteSlabs.dl855),(21,BuchstabSwitchingK2.FiniteSlabs.dl879),(21,BuchstabSwitchingK2.FiniteSlabs.dl906),(21,BuchstabSwitchingK2.FiniteSlabs.dl932),(21,BuchstabSwitchingK2.FiniteSlabs.dl977),
    (22,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl366)),(22,BuchstabSwitchingK2.FiniteSlabs.dl1042),(22,BuchstabSwitchingK2.FiniteSlabs.dl1064),(22,BuchstabSwitchingK2.FiniteSlabs.dl1144),(22,BuchstabSwitchingK2.FiniteSlabs.dl1181),
    (22,BuchstabSwitchingK2.FiniteSlabs.dl1190),(22,BuchstabSwitchingK2.FiniteSlabs.dl1261),(22,BuchstabSwitchingK2.FiniteSlabs.dl1393),(22,BuchstabSwitchingK2.FiniteSlabs.dl369),(22,BuchstabSwitchingK2.FiniteSlabs.dl385),
    (22,BuchstabSwitchingK2.FiniteSlabs.dl400),(22,BuchstabSwitchingK2.FiniteSlabs.dl415),(22,BuchstabSwitchingK2.FiniteSlabs.dl436),(22,BuchstabSwitchingK2.FiniteSlabs.dl452),(22,BuchstabSwitchingK2.FiniteSlabs.dl457),
    (22,BuchstabSwitchingK2.FiniteSlabs.dl468),(22,BuchstabSwitchingK2.FiniteSlabs.dl546),(22,BuchstabSwitchingK2.FiniteSlabs.dl567),(22,BuchstabSwitchingK2.FiniteSlabs.dl643),(22,BuchstabSwitchingK2.FiniteSlabs.dl671),
    (22,BuchstabSwitchingK2.FiniteSlabs.dl688),(22,BuchstabSwitchingK2.FiniteSlabs.dl706),(22,BuchstabSwitchingK2.FiniteSlabs.dl735),(22,BuchstabSwitchingK2.FiniteSlabs.dl765),(22,BuchstabSwitchingK2.FiniteSlabs.dl822),
    (22,BuchstabSwitchingK2.FiniteSlabs.dl882),(22,BuchstabSwitchingK2.FiniteSlabs.dl934),(22,BuchstabSwitchingK2.FiniteSlabs.dl981),(23,(d0 :: d1 :: d5 :: d4 :: d3 :: d3 :: d3 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl1067)),(23,(d0 :: d1 :: d5 :: d4 :: d3 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl787)),
    (23,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl435)),(23,BuchstabSwitchingK2.FiniteSlabs.dl1019),(23,BuchstabSwitchingK2.FiniteSlabs.dl1068),(23,BuchstabSwitchingK2.FiniteSlabs.dl1102),(23,BuchstabSwitchingK2.FiniteSlabs.dl1147),
    (23,BuchstabSwitchingK2.FiniteSlabs.dl1192),(23,BuchstabSwitchingK2.FiniteSlabs.dl416),(23,BuchstabSwitchingK2.FiniteSlabs.dl437),(23,BuchstabSwitchingK2.FiniteSlabs.dl471)] : List (Nat × List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_394⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_395⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_396⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_397⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_398⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_399⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_400⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_401⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_402⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_403⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_404⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_405⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_406⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_407⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_408⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_409⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_410⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_411⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_412⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_413⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_414⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_415⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_416⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_417⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_418⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_419⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_420⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_421⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_422⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_423⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_424⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_425⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_426⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_427⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_428⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_429⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_430⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_431⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_432⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_433⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_434⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_435⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_436⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_437⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_438⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_439⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_440⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_441⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_442⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_443⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_444⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_445⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_446⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_447⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_448⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_449⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_450⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_451⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_452⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_453⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_454⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_455⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_456⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_457⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_458⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_459⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_460⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_461⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_462⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_463⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_464⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_465⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_466⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_467⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_468⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_469⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_470⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_471⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_472⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_473⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_474⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_475⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_476⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_477⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_478⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_479⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_480⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_481⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_482⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_483⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_484⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_485⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_486⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_487⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_488⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_489⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_490⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_491⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_492⟩, ?_⟩
  exact fun _ h => nomatch h
