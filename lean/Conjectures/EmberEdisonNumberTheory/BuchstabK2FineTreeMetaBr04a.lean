import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr04a.BuchstabSwitchingK2.FiniteSlabs.OrdMetaShards.TreeMetaBr04a

open BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore

set_option maxRecDepth 12000 in
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaBr04a :
  (let d0 := BuchstabSwitchingK2.FiniteSlabs.d0
let d1 := BuchstabSwitchingK2.FiniteSlabs.d1
let d5 := BuchstabSwitchingK2.FiniteSlabs.d5
let d261 := BuchstabSwitchingK2.FiniteSlabs.d261
let spec := BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.BranchSpec BuchstabSwitchingK2.FiniteSlabs.TreeMetaCore.lt6548
∀ x ∈ ([(27,BuchstabSwitchingK2.FiniteSlabs.dl1026),(27,BuchstabSwitchingK2.FiniteSlabs.dl1077),(27,BuchstabSwitchingK2.FiniteSlabs.dl1112),(27,BuchstabSwitchingK2.FiniteSlabs.dl1156),(27,BuchstabSwitchingK2.FiniteSlabs.dl1200),
    (27,BuchstabSwitchingK2.FiniteSlabs.dl1232),(27,BuchstabSwitchingK2.FiniteSlabs.dl1270),(27,BuchstabSwitchingK2.FiniteSlabs.dl1301),(27,BuchstabSwitchingK2.FiniteSlabs.dl1335),(27,BuchstabSwitchingK2.FiniteSlabs.dl1359),
    (27,BuchstabSwitchingK2.FiniteSlabs.dl1399),(27,BuchstabSwitchingK2.FiniteSlabs.dl1402),(27,BuchstabSwitchingK2.FiniteSlabs.dl575),(27,BuchstabSwitchingK2.FiniteSlabs.dl597),(27,BuchstabSwitchingK2.FiniteSlabs.dl628),
    (27,BuchstabSwitchingK2.FiniteSlabs.dl673),(27,BuchstabSwitchingK2.FiniteSlabs.dl717),(27,BuchstabSwitchingK2.FiniteSlabs.dl740),(27,BuchstabSwitchingK2.FiniteSlabs.dl749),(27,BuchstabSwitchingK2.FiniteSlabs.dl796),
    (27,BuchstabSwitchingK2.FiniteSlabs.dl831),(27,BuchstabSwitchingK2.FiniteSlabs.dl863),(27,BuchstabSwitchingK2.FiniteSlabs.dl899),(27,BuchstabSwitchingK2.FiniteSlabs.dl912),(27,BuchstabSwitchingK2.FiniteSlabs.dl991),
    (28,(d0 :: d1 :: d5 :: BuchstabSwitchingK2.FiniteSlabs.d4 :: BuchstabSwitchingK2.FiniteSlabs.d3 :: d261 :: d261 :: BuchstabSwitchingK2.FiniteSlabs.dl1214)),(28,BuchstabSwitchingK2.FiniteSlabs.dl1028),(28,BuchstabSwitchingK2.FiniteSlabs.dl1114),(28,BuchstabSwitchingK2.FiniteSlabs.dl1159),(28,BuchstabSwitchingK2.FiniteSlabs.dl1215),
    (28,BuchstabSwitchingK2.FiniteSlabs.dl1234),(28,BuchstabSwitchingK2.FiniteSlabs.dl1291),(28,BuchstabSwitchingK2.FiniteSlabs.dl1302),(28,BuchstabSwitchingK2.FiniteSlabs.dl1328),(28,BuchstabSwitchingK2.FiniteSlabs.dl1336),
    (28,BuchstabSwitchingK2.FiniteSlabs.dl1360),(28,BuchstabSwitchingK2.FiniteSlabs.dl1373),(28,BuchstabSwitchingK2.FiniteSlabs.dl1391),(28,BuchstabSwitchingK2.FiniteSlabs.dl1405),(28,BuchstabSwitchingK2.FiniteSlabs.dl631),
    (28,BuchstabSwitchingK2.FiniteSlabs.dl651),(28,BuchstabSwitchingK2.FiniteSlabs.dl674),(28,BuchstabSwitchingK2.FiniteSlabs.dl720),(28,BuchstabSwitchingK2.FiniteSlabs.dl741),(28,BuchstabSwitchingK2.FiniteSlabs.dl750),
    (28,BuchstabSwitchingK2.FiniteSlabs.dl798),(28,BuchstabSwitchingK2.FiniteSlabs.dl833),(28,BuchstabSwitchingK2.FiniteSlabs.dl888),(28,BuchstabSwitchingK2.FiniteSlabs.dl898),(28,BuchstabSwitchingK2.FiniteSlabs.dl945),
    (29,(d0 :: d1 :: d5 :: BuchstabSwitchingK2.FiniteSlabs.dl742)),(29,BuchstabSwitchingK2.FiniteSlabs.dl1031),(29,BuchstabSwitchingK2.FiniteSlabs.dl1045),(29,BuchstabSwitchingK2.FiniteSlabs.dl1117),(29,BuchstabSwitchingK2.FiniteSlabs.dl1202),
    (29,BuchstabSwitchingK2.FiniteSlabs.dl1237),(29,BuchstabSwitchingK2.FiniteSlabs.dl1292),(29,BuchstabSwitchingK2.FiniteSlabs.dl1305),(29,BuchstabSwitchingK2.FiniteSlabs.dl1358),(29,BuchstabSwitchingK2.FiniteSlabs.dl1361),
    (29,BuchstabSwitchingK2.FiniteSlabs.dl1374),(29,BuchstabSwitchingK2.FiniteSlabs.dl1375),(29,BuchstabSwitchingK2.FiniteSlabs.dl1378),(29,BuchstabSwitchingK2.FiniteSlabs.dl694),(29,BuchstabSwitchingK2.FiniteSlabs.dl711),
    (29,BuchstabSwitchingK2.FiniteSlabs.dl799),(29,BuchstabSwitchingK2.FiniteSlabs.dl835),(29,BuchstabSwitchingK2.FiniteSlabs.dl865),(29,BuchstabSwitchingK2.FiniteSlabs.dl890),(29,BuchstabSwitchingK2.FiniteSlabs.dl947),
    (30,BuchstabSwitchingK2.FiniteSlabs.dl1034),(30,BuchstabSwitchingK2.FiniteSlabs.dl1044),(30,BuchstabSwitchingK2.FiniteSlabs.dl1078),(30,BuchstabSwitchingK2.FiniteSlabs.dl1120),(30,BuchstabSwitchingK2.FiniteSlabs.dl1162),
    (30,BuchstabSwitchingK2.FiniteSlabs.dl1204),(30,BuchstabSwitchingK2.FiniteSlabs.dl1239),(30,BuchstabSwitchingK2.FiniteSlabs.dl1273),(30,BuchstabSwitchingK2.FiniteSlabs.dl1307),(30,BuchstabSwitchingK2.FiniteSlabs.dl1338),
    (30,BuchstabSwitchingK2.FiniteSlabs.dl1362),(30,BuchstabSwitchingK2.FiniteSlabs.dl1397),(30,BuchstabSwitchingK2.FiniteSlabs.dl714),(30,BuchstabSwitchingK2.FiniteSlabs.dl743),(30,BuchstabSwitchingK2.FiniteSlabs.dl751),
    (30,BuchstabSwitchingK2.FiniteSlabs.dl837),(30,BuchstabSwitchingK2.FiniteSlabs.dl892),(30,BuchstabSwitchingK2.FiniteSlabs.dl914),(30,BuchstabSwitchingK2.FiniteSlabs.dl949),(31,BuchstabSwitchingK2.FiniteSlabs.dl1081),
    (31,BuchstabSwitchingK2.FiniteSlabs.dl1164),(31,BuchstabSwitchingK2.FiniteSlabs.dl1218),(31,BuchstabSwitchingK2.FiniteSlabs.dl1241),(31,BuchstabSwitchingK2.FiniteSlabs.dl1263),(31,BuchstabSwitchingK2.FiniteSlabs.dl1275),
    (31,BuchstabSwitchingK2.FiniteSlabs.dl1309),(31,BuchstabSwitchingK2.FiniteSlabs.dl1330),(31,BuchstabSwitchingK2.FiniteSlabs.dl1340)] : List (Nat × List BuchstabSwitchingK2.FiniteSlabs.OddStoppingTree)),
  ∃ bd, spec x.1 x.2 bd) := by
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_591⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_592⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_593⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_594⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_595⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_596⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_597⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_598⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_599⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_600⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_601⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_602⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_603⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_604⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_605⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_606⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_607⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_608⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_609⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_610⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_611⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_612⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_613⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_614⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_615⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_616⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_617⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_618⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_619⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_620⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_621⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_622⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_623⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_624⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_625⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_626⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_627⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_628⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_629⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_630⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_631⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_632⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_633⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_634⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_635⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_636⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_637⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_638⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_639⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_640⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_641⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_642⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_643⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_644⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_645⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_646⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_647⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_648⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_649⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_650⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_651⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_652⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_653⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_654⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_655⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_656⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_657⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_658⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_659⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_660⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_661⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_662⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_663⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_664⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_665⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_666⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_667⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_668⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_669⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_670⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_671⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_672⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_673⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_674⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_675⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_676⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_677⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_678⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_679⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_680⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_681⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_682⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_683⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_684⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_685⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_686⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_687⟩, ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨_, brSpec_688⟩, ?_⟩
  exact fun _ h => nomatch h
