import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr04b.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr04b

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr04b :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d4 := BuchstabSwitchingK2.FiniteSlabs.d4
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let d213 := BuchstabSwitchingK2.FiniteSlabs.d213
let d261 := BuchstabSwitchingK2.FiniteSlabs.d261
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.BranchSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(31,BuchstabSwitchingK2.FiniteSlabs.dl1363),(31,BuchstabSwitchingK2.FiniteSlabs.dl1392),(31,BuchstabSwitchingK2.FiniteSlabs.dl753),(31,BuchstabSwitchingK2.FiniteSlabs.dl771),(31,BuchstabSwitchingK2.FiniteSlabs.dl838),
    (31,BuchstabSwitchingK2.FiniteSlabs.dl867),(31,BuchstabSwitchingK2.FiniteSlabs.dl916),(31,BuchstabSwitchingK2.FiniteSlabs.dl951),(31,BuchstabSwitchingK2.FiniteSlabs.dl993),(32,(d0 :: d1 :: d5 :: d4 :: d4 :: d4 :: d4 :: d4 :: d4 :: d213 :: BuchstabSwitchingK2.FiniteSlabs.dl752)),
    (32,BuchstabSwitchingK2.FiniteSlabs.dl1003),(32,BuchstabSwitchingK2.FiniteSlabs.dl1084),(32,BuchstabSwitchingK2.FiniteSlabs.dl1121),(32,BuchstabSwitchingK2.FiniteSlabs.dl1167),(32,BuchstabSwitchingK2.FiniteSlabs.dl1207),
    (32,BuchstabSwitchingK2.FiniteSlabs.dl1243),(32,BuchstabSwitchingK2.FiniteSlabs.dl1277),(32,BuchstabSwitchingK2.FiniteSlabs.dl1311),(32,BuchstabSwitchingK2.FiniteSlabs.dl1341),(32,BuchstabSwitchingK2.FiniteSlabs.dl1364),
    (32,BuchstabSwitchingK2.FiniteSlabs.dl1395),(32,BuchstabSwitchingK2.FiniteSlabs.dl803),(32,BuchstabSwitchingK2.FiniteSlabs.dl869),(32,BuchstabSwitchingK2.FiniteSlabs.dl918),(32,BuchstabSwitchingK2.FiniteSlabs.dl953),
    (32,BuchstabSwitchingK2.FiniteSlabs.dl995),(33,BuchstabSwitchingK2.FiniteSlabs.dl1086),(33,BuchstabSwitchingK2.FiniteSlabs.dl1170),(33,BuchstabSwitchingK2.FiniteSlabs.dl1209),(33,BuchstabSwitchingK2.FiniteSlabs.dl1245),
    (33,BuchstabSwitchingK2.FiniteSlabs.dl1294),(33,BuchstabSwitchingK2.FiniteSlabs.dl1313),(33,BuchstabSwitchingK2.FiniteSlabs.dl1343),(33,BuchstabSwitchingK2.FiniteSlabs.dl1365),(33,BuchstabSwitchingK2.FiniteSlabs.dl1379),
    (33,BuchstabSwitchingK2.FiniteSlabs.dl1396),(33,BuchstabSwitchingK2.FiniteSlabs.dl872),(33,BuchstabSwitchingK2.FiniteSlabs.dl895),(33,BuchstabSwitchingK2.FiniteSlabs.dl955),(33,BuchstabSwitchingK2.FiniteSlabs.dl997),
    (34,(d0 :: d1 :: d5 :: d4 :: d261 :: d261 :: d4 :: d4 :: d213 :: BuchstabSwitchingK2.FiniteSlabs.dl1342)),(34,(d0 :: d1 :: d5 :: d4 :: d4 :: d4 :: d4 :: d4 :: BuchstabSwitchingK2.FiniteSlabs.dl959)),(34,BuchstabSwitchingK2.FiniteSlabs.dl1041),(34,BuchstabSwitchingK2.FiniteSlabs.dl1088),(34,BuchstabSwitchingK2.FiniteSlabs.dl1173),
    (34,BuchstabSwitchingK2.FiniteSlabs.dl1247),(34,BuchstabSwitchingK2.FiniteSlabs.dl1315),(34,BuchstabSwitchingK2.FiniteSlabs.dl1344),(34,BuchstabSwitchingK2.FiniteSlabs.dl1383),(34,BuchstabSwitchingK2.FiniteSlabs.dl1386),
    (34,BuchstabSwitchingK2.FiniteSlabs.dl1390),(34,BuchstabSwitchingK2.FiniteSlabs.dl921),(34,BuchstabSwitchingK2.FiniteSlabs.dl957),(34,BuchstabSwitchingK2.FiniteSlabs.dl999),(35,(d0 :: d1 :: d5 :: d4 :: d261 :: BuchstabSwitchingK2.FiniteSlabs.dl961)),
    (35,BuchstabSwitchingK2.FiniteSlabs.dl1001),(35,BuchstabSwitchingK2.FiniteSlabs.dl1036),(35,BuchstabSwitchingK2.FiniteSlabs.dl1090),(35,BuchstabSwitchingK2.FiniteSlabs.dl1176),(35,BuchstabSwitchingK2.FiniteSlabs.dl1210),
    (35,BuchstabSwitchingK2.FiniteSlabs.dl1249),(35,BuchstabSwitchingK2.FiniteSlabs.dl1280),(35,BuchstabSwitchingK2.FiniteSlabs.dl1317),(35,BuchstabSwitchingK2.FiniteSlabs.dl1346),(35,BuchstabSwitchingK2.FiniteSlabs.dl1368),
    (35,BuchstabSwitchingK2.FiniteSlabs.dl962),(36,(d0 :: d1 :: d5 :: d4 :: d261 :: d4 :: d4 :: d4 :: d213 :: BuchstabSwitchingK2.FiniteSlabs.dl1345)),(36,BuchstabSwitchingK2.FiniteSlabs.dl1038),(36,BuchstabSwitchingK2.FiniteSlabs.dl1092),(36,BuchstabSwitchingK2.FiniteSlabs.dl1123),
    (36,BuchstabSwitchingK2.FiniteSlabs.dl1212),(36,BuchstabSwitchingK2.FiniteSlabs.dl1282),(36,BuchstabSwitchingK2.FiniteSlabs.dl1319),(36,BuchstabSwitchingK2.FiniteSlabs.dl1348),(36,BuchstabSwitchingK2.FiniteSlabs.dl1381),
    (37,BuchstabSwitchingK2.FiniteSlabs.dl1094),(37,BuchstabSwitchingK2.FiniteSlabs.dl1125),(37,BuchstabSwitchingK2.FiniteSlabs.dl1251),(37,BuchstabSwitchingK2.FiniteSlabs.dl1284),(37,BuchstabSwitchingK2.FiniteSlabs.dl1321),
    (37,BuchstabSwitchingK2.FiniteSlabs.dl1369),(37,BuchstabSwitchingK2.FiniteSlabs.dl1382),(38,BuchstabSwitchingK2.FiniteSlabs.dl1177),(38,BuchstabSwitchingK2.FiniteSlabs.dl1252),(38,BuchstabSwitchingK2.FiniteSlabs.dl1322),
    (38,BuchstabSwitchingK2.FiniteSlabs.dl1370),(38,BuchstabSwitchingK2.FiniteSlabs.dl1380),(38,BuchstabSwitchingK2.FiniteSlabs.dl1400),(39,BuchstabSwitchingK2.FiniteSlabs.dl1257),(39,BuchstabSwitchingK2.FiniteSlabs.dl1286),
    (39,BuchstabSwitchingK2.FiniteSlabs.dl1324),(39,BuchstabSwitchingK2.FiniteSlabs.dl1350),(40,BuchstabSwitchingK2.FiniteSlabs.dl1290),(40,BuchstabSwitchingK2.FiniteSlabs.dl1352),(40,BuchstabSwitchingK2.FiniteSlabs.dl1388),
    (41,BuchstabSwitchingK2.FiniteSlabs.dl1356),(41,BuchstabSwitchingK2.FiniteSlabs.dl1372),(41,BuchstabSwitchingK2.FiniteSlabs.dl1404)] : List (Nat × List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_689⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_690⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_691⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_692⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_693⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_694⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_695⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_696⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_697⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_698⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_699⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_700⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_701⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_702⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_703⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_704⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_705⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_706⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_707⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_708⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_709⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_710⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_711⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_712⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_713⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_714⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_715⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_716⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_717⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_718⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_719⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_720⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_721⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_722⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_723⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_724⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_725⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_726⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_727⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_728⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_729⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_730⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_731⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_732⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_733⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_734⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_735⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_736⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_737⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_738⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_739⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_740⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_741⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_742⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_743⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_744⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_745⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_746⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_747⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_748⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_749⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_750⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_751⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_752⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_753⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_754⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_755⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_756⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_757⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_758⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_759⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_760⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_761⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_762⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_763⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_764⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_765⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_766⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_767⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_768⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_769⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_770⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_771⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_772⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_773⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_774⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_775⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_776⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_777⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_778⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_779⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_780⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_781⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_782⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_783⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_784⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_785⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_786⟩, ?_⟩
  exact fun _ h => nomatch h
