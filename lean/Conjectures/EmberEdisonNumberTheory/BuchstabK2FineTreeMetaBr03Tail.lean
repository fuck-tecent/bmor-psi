import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr03.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr03

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr03Tail :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d3 := BuchstabSwitchingK2.FiniteSlabs.d3
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.BranchSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(23,BuchstabSwitchingK2.FiniteSlabs.dl509),(23,BuchstabSwitchingK2.FiniteSlabs.dl512),(23,BuchstabSwitchingK2.FiniteSlabs.dl552),(23,BuchstabSwitchingK2.FiniteSlabs.dl569),(23,BuchstabSwitchingK2.FiniteSlabs.dl620),
    (23,BuchstabSwitchingK2.FiniteSlabs.dl653),(23,BuchstabSwitchingK2.FiniteSlabs.dl689),(23,BuchstabSwitchingK2.FiniteSlabs.dl707),(23,BuchstabSwitchingK2.FiniteSlabs.dl736),(23,BuchstabSwitchingK2.FiniteSlabs.dl788),
    (23,BuchstabSwitchingK2.FiniteSlabs.dl805),(23,BuchstabSwitchingK2.FiniteSlabs.dl857),(23,BuchstabSwitchingK2.FiniteSlabs.dl908),(23,BuchstabSwitchingK2.FiniteSlabs.dl937),(23,BuchstabSwitchingK2.FiniteSlabs.dl983),
    (24,BuchstabSwitchingK2.FiniteSlabs.dl1021),(24,BuchstabSwitchingK2.FiniteSlabs.dl1040),(24,BuchstabSwitchingK2.FiniteSlabs.dl1071),(24,BuchstabSwitchingK2.FiniteSlabs.dl1103),(24,BuchstabSwitchingK2.FiniteSlabs.dl1127),
    (24,BuchstabSwitchingK2.FiniteSlabs.dl1149),(24,BuchstabSwitchingK2.FiniteSlabs.dl1194),(24,BuchstabSwitchingK2.FiniteSlabs.dl1216),(24,BuchstabSwitchingK2.FiniteSlabs.dl1226),(24,BuchstabSwitchingK2.FiniteSlabs.dl1262),
    (24,BuchstabSwitchingK2.FiniteSlabs.dl1266),(24,BuchstabSwitchingK2.FiniteSlabs.dl455),(24,BuchstabSwitchingK2.FiniteSlabs.dl474),(24,BuchstabSwitchingK2.FiniteSlabs.dl491),(24,BuchstabSwitchingK2.FiniteSlabs.dl510),
    (24,BuchstabSwitchingK2.FiniteSlabs.dl549),(24,BuchstabSwitchingK2.FiniteSlabs.dl592),(24,BuchstabSwitchingK2.FiniteSlabs.dl622),(24,BuchstabSwitchingK2.FiniteSlabs.dl652),(24,BuchstabSwitchingK2.FiniteSlabs.dl690),
    (24,BuchstabSwitchingK2.FiniteSlabs.dl708),(24,BuchstabSwitchingK2.FiniteSlabs.dl737),(24,BuchstabSwitchingK2.FiniteSlabs.dl790),(24,BuchstabSwitchingK2.FiniteSlabs.dl825),(24,BuchstabSwitchingK2.FiniteSlabs.dl884),
    (24,BuchstabSwitchingK2.FiniteSlabs.dl939),(25,(d0 :: d1 :: d5 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl473)),(25,BuchstabSwitchingK2.FiniteSlabs.dl1023),(25,BuchstabSwitchingK2.FiniteSlabs.dl1073),(25,BuchstabSwitchingK2.FiniteSlabs.dl1107),
    (25,BuchstabSwitchingK2.FiniteSlabs.dl1151),(25,BuchstabSwitchingK2.FiniteSlabs.dl1196),(25,BuchstabSwitchingK2.FiniteSlabs.dl1228),(25,BuchstabSwitchingK2.FiniteSlabs.dl1297),(25,BuchstabSwitchingK2.FiniteSlabs.dl1377),
    (25,BuchstabSwitchingK2.FiniteSlabs.dl1389),(25,BuchstabSwitchingK2.FiniteSlabs.dl1398),(25,BuchstabSwitchingK2.FiniteSlabs.dl494),(25,BuchstabSwitchingK2.FiniteSlabs.dl530),(25,BuchstabSwitchingK2.FiniteSlabs.dl551),
    (25,BuchstabSwitchingK2.FiniteSlabs.dl572),(25,BuchstabSwitchingK2.FiniteSlabs.dl578),(25,BuchstabSwitchingK2.FiniteSlabs.dl624),(25,BuchstabSwitchingK2.FiniteSlabs.dl645),(25,BuchstabSwitchingK2.FiniteSlabs.dl709),
    (25,BuchstabSwitchingK2.FiniteSlabs.dl738),(25,BuchstabSwitchingK2.FiniteSlabs.dl767),(25,BuchstabSwitchingK2.FiniteSlabs.dl792),(25,BuchstabSwitchingK2.FiniteSlabs.dl828),(25,BuchstabSwitchingK2.FiniteSlabs.dl886),
    (25,BuchstabSwitchingK2.FiniteSlabs.dl896),(25,BuchstabSwitchingK2.FiniteSlabs.dl942),(25,BuchstabSwitchingK2.FiniteSlabs.dl986),(26,(d0 :: d1 :: d5 :: d4 :: d3 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl859)),(26,BuchstabSwitchingK2.FiniteSlabs.dl1075),
    (26,BuchstabSwitchingK2.FiniteSlabs.dl1110),(26,BuchstabSwitchingK2.FiniteSlabs.dl1152),(26,BuchstabSwitchingK2.FiniteSlabs.dl1183),(26,BuchstabSwitchingK2.FiniteSlabs.dl1198),(26,BuchstabSwitchingK2.FiniteSlabs.dl1213),
    (26,BuchstabSwitchingK2.FiniteSlabs.dl1230),(26,BuchstabSwitchingK2.FiniteSlabs.dl1268),(26,BuchstabSwitchingK2.FiniteSlabs.dl1299),(26,BuchstabSwitchingK2.FiniteSlabs.dl1333),(26,BuchstabSwitchingK2.FiniteSlabs.dl1385),
    (26,BuchstabSwitchingK2.FiniteSlabs.dl1394),(26,BuchstabSwitchingK2.FiniteSlabs.dl531),(26,BuchstabSwitchingK2.FiniteSlabs.dl574),(26,BuchstabSwitchingK2.FiniteSlabs.dl595),(26,BuchstabSwitchingK2.FiniteSlabs.dl626),
    (26,BuchstabSwitchingK2.FiniteSlabs.dl632),(26,BuchstabSwitchingK2.FiniteSlabs.dl647),(26,BuchstabSwitchingK2.FiniteSlabs.dl676),(26,BuchstabSwitchingK2.FiniteSlabs.dl710),(26,BuchstabSwitchingK2.FiniteSlabs.dl739),
    (26,BuchstabSwitchingK2.FiniteSlabs.dl794),(26,BuchstabSwitchingK2.FiniteSlabs.dl860),(26,BuchstabSwitchingK2.FiniteSlabs.dl910),(26,BuchstabSwitchingK2.FiniteSlabs.dl923),(26,BuchstabSwitchingK2.FiniteSlabs.dl988),
    (27,(d0 :: d1 :: d5 :: d4 :: d3 :: d3 :: BuchstabSwitchingK2.FiniteSlabs.d261 :: BuchstabSwitchingK2.FiniteSlabs.dl990)),(27,(d0 :: d1 :: d5 :: d4 :: d3 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl862)),(27,BuchstabSwitchingK2.FiniteSlabs.dl1005)] : List (Nat × List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_493⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_494⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_495⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_496⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_497⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_498⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_499⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_500⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_501⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_502⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_503⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_504⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_505⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_506⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_507⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_508⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_509⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_510⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_511⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_512⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_513⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_514⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_515⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_516⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_517⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_518⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_519⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_520⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_521⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_522⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_523⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_524⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_525⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_526⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_527⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_528⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_529⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_530⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_531⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_532⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_533⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_534⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_535⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_536⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_537⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_538⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_539⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_540⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_541⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_542⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_543⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_544⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_545⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_546⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_547⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_548⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_549⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_550⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_551⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_552⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_553⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_554⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_555⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_556⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_557⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_558⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_559⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_560⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_561⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_562⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_563⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_564⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_565⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_566⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_567⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_568⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_569⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_570⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_571⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_572⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_573⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_574⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_575⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_576⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_577⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_578⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_579⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_580⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_581⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_582⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_583⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_584⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_585⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_586⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_587⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_588⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_589⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_590⟩, ?_⟩
  exact fun _ h => nomatch h
