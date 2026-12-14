import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
-- S1 stream file S1x24 (agent L2, gen_bundle3.py, round 13): segment boxes Pilot.S<q>.b<i> : {v // v = Q<q>.sg h hu
-- cmin j0} (plan batch i of q) and Pilot.S<q>.l24 (the box values of q in this file, plan order) for q69 125..138, q75 0..128.
-- PREDICTION: compile 298 s, replay 150 s, .olean 99 MB.

namespace Pilot.S69
open Pilot.Q69

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125 : {v : Nat // v = sg 13 6 50 2258311} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126 : {v : Nat // v = sg 13 6 54 2266502} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127 : {v : Nat // v = sg 13 6 58 2274693} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128 : {v : Nat // v = sg 12 7 62 2282884} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b129 : {v : Nat // v = sg 9 7 64 2286979} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b130 : {v : Nat // v = sg 8 7 64 2287490} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b131 : {v : Nat // v = sg 5 7 64 2287745} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b132 : {v : Nat // v = sg 5 7 64 2287776} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b133 : {v : Nat // v = sg 3 7 64 2287807} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b134 : {v : Nat // v = sg 3 7 64 2287814} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b135 : {v : Nat // v = sg 3 7 64 2287821} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b136 : {v : Nat // v = sg 3 7 64 2287828} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b137 : {v : Nat // v = sg 3 7 64 2287835} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b138 : {v : Nat // v = sg 3 7 36 2287842} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
noncomputable def s24 : List (SegBox sg) := [
  ⟨_, _, _, _, b125⟩, ⟨_, _, _, _, b126⟩, ⟨_, _, _, _, b127⟩, ⟨_, _, _, _, b128⟩, ⟨_, _, _, _, b129⟩,
  ⟨_, _, _, _, b130⟩, ⟨_, _, _, _, b131⟩, ⟨_, _, _, _, b132⟩, ⟨_, _, _, _, b133⟩, ⟨_, _, _, _, b134⟩,
  ⟨_, _, _, _, b135⟩, ⟨_, _, _, _, b136⟩, ⟨_, _, _, _, b137⟩, ⟨_, _, _, _, b138⟩]

noncomputable def l24 : List Nat := s24.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k125 : okS 13 b125.val = true ∧ okS 13 b126.val = true ∧ okS 13 b127.val = true ∧ okS 12 b128.val = true ∧ okS 9 b129.val = true ∧ okS 8 b130.val = true ∧ okS 5 b131.val = true ∧ okS 5 b132.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k133 : okS 3 b133.val = true ∧ okS 3 b134.val = true ∧ okS 3 b135.val = true ∧ okS 3 b136.val = true ∧ okS 3 b137.val = true ∧ okS 3 b138.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
theorem ok24 : s24.all (fun x => okS x.1 x.2.2.2.2.val) = true :=
  okc k125.1 (okc k125.2.1 (okc k125.2.2.1 (okc k125.2.2.2.1 (okc k125.2.2.2.2.1 (okc k125.2.2.2.2.2.1 (okc k125.2.2.2.2.2.2.1 (okc k125.2.2.2.2.2.2.2 (okc k133.1 (okc k133.2.1 (okc k133.2.2.1 (okc k133.2.2.2.1 (okc k133.2.2.2.2.1 (okc k133.2.2.2.2.2 rfl)))))))))))))

end Pilot.S69

namespace Pilot.S75
open Pilot.Q75

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b0 : {v : Nat // v = sg 14 0 0 475039} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b1 : {v : Nat // v = sg 14 0 0 491422} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b2 : {v : Nat // v = sg 14 0 0 507805} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b3 : {v : Nat // v = sg 14 0 0 524188} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b4 : {v : Nat // v = sg 14 0 0 540571} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b5 : {v : Nat // v = sg 14 0 0 556954} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b6 : {v : Nat // v = sg 14 0 0 573337} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b7 : {v : Nat // v = sg 14 0 0 589720} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b8 : {v : Nat // v = sg 14 0 0 606103} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b9 : {v : Nat // v = sg 14 0 0 622486} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b10 : {v : Nat // v = sg 14 0 0 638869} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b11 : {v : Nat // v = sg 14 0 0 655252} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b12 : {v : Nat // v = sg 14 0 0 671635} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b13 : {v : Nat // v = sg 14 0 0 688018} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b14 : {v : Nat // v = sg 14 0 0 704401} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b15 : {v : Nat // v = sg 14 0 0 720784} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b16 : {v : Nat // v = sg 14 0 0 737167} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b17 : {v : Nat // v = sg 14 0 0 753550} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b18 : {v : Nat // v = sg 14 0 0 769933} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b19 : {v : Nat // v = sg 14 0 0 786316} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b20 : {v : Nat // v = sg 14 0 0 802699} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b21 : {v : Nat // v = sg 14 0 0 819082} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b22 : {v : Nat // v = sg 14 0 0 835465} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b23 : {v : Nat // v = sg 14 0 0 851848} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b24 : {v : Nat // v = sg 14 0 0 868231} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b25 : {v : Nat // v = sg 14 0 0 884614} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b26 : {v : Nat // v = sg 14 0 0 900997} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b27 : {v : Nat // v = sg 14 0 0 917380} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b28 : {v : Nat // v = sg 14 0 0 933763} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b29 : {v : Nat // v = sg 14 0 0 950146} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b30 : {v : Nat // v = sg 14 0 0 966529} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b31 : {v : Nat // v = sg 14 0 0 982912} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b32 : {v : Nat // v = sg 14 0 0 999295} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b33 : {v : Nat // v = sg 14 0 0 1015678} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b34 : {v : Nat // v = sg 14 0 0 1032061} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b35 : {v : Nat // v = sg 14 0 0 1048444} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b36 : {v : Nat // v = sg 14 0 0 1064827} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b37 : {v : Nat // v = sg 14 0 0 1081210} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b38 : {v : Nat // v = sg 14 0 0 1097593} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b39 : {v : Nat // v = sg 14 0 0 1113976} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b40 : {v : Nat // v = sg 14 0 0 1130359} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b41 : {v : Nat // v = sg 14 0 0 1146742} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b42 : {v : Nat // v = sg 14 0 0 1163125} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b43 : {v : Nat // v = sg 14 0 0 1179508} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b44 : {v : Nat // v = sg 14 0 0 1195891} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b45 : {v : Nat // v = sg 14 0 0 1212274} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b46 : {v : Nat // v = sg 14 0 0 1228657} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b47 : {v : Nat // v = sg 14 0 0 1245040} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b48 : {v : Nat // v = sg 14 0 0 1261423} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b49 : {v : Nat // v = sg 14 0 0 1277806} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b50 : {v : Nat // v = sg 14 0 0 1294189} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b51 : {v : Nat // v = sg 14 0 0 1310572} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b52 : {v : Nat // v = sg 14 0 0 1326955} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b53 : {v : Nat // v = sg 14 0 0 1343338} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b54 : {v : Nat // v = sg 14 0 0 1359721} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b55 : {v : Nat // v = sg 14 0 0 1376104} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b56 : {v : Nat // v = sg 14 0 0 1392487} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b57 : {v : Nat // v = sg 14 0 0 1408870} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b58 : {v : Nat // v = sg 14 0 0 1425253} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b59 : {v : Nat // v = sg 14 0 0 1441636} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b60 : {v : Nat // v = sg 14 0 0 1458019} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b61 : {v : Nat // v = sg 14 0 0 1474402} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b62 : {v : Nat // v = sg 14 0 0 1490785} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b63 : {v : Nat // v = sg 14 0 0 1507168} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b64 : {v : Nat // v = sg 14 0 0 1523551} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b65 : {v : Nat // v = sg 14 0 0 1539934} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b66 : {v : Nat // v = sg 14 0 0 1556317} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b67 : {v : Nat // v = sg 14 0 0 1572700} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b68 : {v : Nat // v = sg 14 0 0 1589083} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b69 : {v : Nat // v = sg 14 0 0 1605466} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b70 : {v : Nat // v = sg 14 0 0 1621849} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b71 : {v : Nat // v = sg 14 0 0 1638232} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b72 : {v : Nat // v = sg 14 0 0 1654615} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b73 : {v : Nat // v = sg 14 0 0 1670998} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b74 : {v : Nat // v = sg 14 0 0 1687381} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b75 : {v : Nat // v = sg 14 0 0 1703764} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b76 : {v : Nat // v = sg 14 0 0 1720147} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b77 : {v : Nat // v = sg 14 0 0 1736530} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b78 : {v : Nat // v = sg 14 0 0 1752913} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b79 : {v : Nat // v = sg 14 0 0 1769296} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b80 : {v : Nat // v = sg 14 0 0 1785679} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b81 : {v : Nat // v = sg 14 0 0 1802062} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b82 : {v : Nat // v = sg 14 0 0 1818445} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b83 : {v : Nat // v = sg 14 0 0 1834828} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b84 : {v : Nat // v = sg 14 0 0 1851211} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b85 : {v : Nat // v = sg 14 0 0 1867594} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b86 : {v : Nat // v = sg 14 0 0 1883977} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b87 : {v : Nat // v = sg 14 0 0 1900360} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b88 : {v : Nat // v = sg 14 0 0 1916743} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b89 : {v : Nat // v = sg 14 0 0 1933126} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b90 : {v : Nat // v = sg 14 0 0 1949509} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b91 : {v : Nat // v = sg 14 0 0 1965892} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b92 : {v : Nat // v = sg 14 0 0 1982275} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b93 : {v : Nat // v = sg 14 0 0 1998658} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b94 : {v : Nat // v = sg 14 0 0 2015041} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b95 : {v : Nat // v = sg 14 0 0 2031424} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b96 : {v : Nat // v = sg 14 0 0 2047807} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b97 : {v : Nat // v = sg 14 0 0 2064190} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b98 : {v : Nat // v = sg 14 0 0 2080573} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b99 : {v : Nat // v = sg 14 0 0 2096956} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b100 : {v : Nat // v = sg 14 1 0 2113339} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b101 : {v : Nat // v = sg 14 1 1 2129722} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b102 : {v : Nat // v = sg 14 1 1 2146105} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b103 : {v : Nat // v = sg 14 1 1 2162488} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b104 : {v : Nat // v = sg 14 1 1 2178871} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b105 : {v : Nat // v = sg 14 2 1 2195254} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b106 : {v : Nat // v = sg 14 2 2 2211637} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b107 : {v : Nat // v = sg 14 2 2 2228020} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b108 : {v : Nat // v = sg 14 2 2 2244403} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b109 : {v : Nat // v = sg 14 2 3 2260786} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b110 : {v : Nat // v = sg 14 3 3 2277169} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b111 : {v : Nat // v = sg 14 3 4 2293552} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b112 : {v : Nat // v = sg 14 3 4 2309935} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b113 : {v : Nat // v = sg 14 3 5 2326318} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b114 : {v : Nat // v = sg 14 3 6 2342701} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b115 : {v : Nat // v = sg 14 3 6 2359084} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b116 : {v : Nat // v = sg 13 4 7 2375467} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b117 : {v : Nat // v = sg 13 4 8 2383658} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b118 : {v : Nat // v = sg 13 4 8 2391849} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b119 : {v : Nat // v = sg 13 4 9 2400040} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b120 : {v : Nat // v = sg 13 4 10 2408231} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b121 : {v : Nat // v = sg 13 4 10 2416422} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b122 : {v : Nat // v = sg 13 4 11 2424613} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b123 : {v : Nat // v = sg 13 4 12 2432804} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b124 : {v : Nat // v = sg 13 4 13 2440995} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b125 : {v : Nat // v = sg 13 4 13 2449186} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b126 : {v : Nat // v = sg 13 4 14 2457377} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b127 : {v : Nat // v = sg 13 5 15 2465568} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def b128 : {v : Nat // v = sg 13 5 16 2473759} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
noncomputable def s24 : List (SegBox sg) := [
  ⟨_, _, _, _, b0⟩, ⟨_, _, _, _, b1⟩, ⟨_, _, _, _, b2⟩, ⟨_, _, _, _, b3⟩, ⟨_, _, _, _, b4⟩, ⟨_, _, _, _, b5⟩,
  ⟨_, _, _, _, b6⟩, ⟨_, _, _, _, b7⟩, ⟨_, _, _, _, b8⟩, ⟨_, _, _, _, b9⟩, ⟨_, _, _, _, b10⟩, ⟨_, _, _, _, b11⟩,
  ⟨_, _, _, _, b12⟩, ⟨_, _, _, _, b13⟩, ⟨_, _, _, _, b14⟩, ⟨_, _, _, _, b15⟩, ⟨_, _, _, _, b16⟩,
  ⟨_, _, _, _, b17⟩, ⟨_, _, _, _, b18⟩, ⟨_, _, _, _, b19⟩, ⟨_, _, _, _, b20⟩, ⟨_, _, _, _, b21⟩,
  ⟨_, _, _, _, b22⟩, ⟨_, _, _, _, b23⟩, ⟨_, _, _, _, b24⟩, ⟨_, _, _, _, b25⟩, ⟨_, _, _, _, b26⟩,
  ⟨_, _, _, _, b27⟩, ⟨_, _, _, _, b28⟩, ⟨_, _, _, _, b29⟩, ⟨_, _, _, _, b30⟩, ⟨_, _, _, _, b31⟩,
  ⟨_, _, _, _, b32⟩, ⟨_, _, _, _, b33⟩, ⟨_, _, _, _, b34⟩, ⟨_, _, _, _, b35⟩, ⟨_, _, _, _, b36⟩,
  ⟨_, _, _, _, b37⟩, ⟨_, _, _, _, b38⟩, ⟨_, _, _, _, b39⟩, ⟨_, _, _, _, b40⟩, ⟨_, _, _, _, b41⟩,
  ⟨_, _, _, _, b42⟩, ⟨_, _, _, _, b43⟩, ⟨_, _, _, _, b44⟩, ⟨_, _, _, _, b45⟩, ⟨_, _, _, _, b46⟩,
  ⟨_, _, _, _, b47⟩, ⟨_, _, _, _, b48⟩, ⟨_, _, _, _, b49⟩, ⟨_, _, _, _, b50⟩, ⟨_, _, _, _, b51⟩,
  ⟨_, _, _, _, b52⟩, ⟨_, _, _, _, b53⟩, ⟨_, _, _, _, b54⟩, ⟨_, _, _, _, b55⟩, ⟨_, _, _, _, b56⟩,
  ⟨_, _, _, _, b57⟩, ⟨_, _, _, _, b58⟩, ⟨_, _, _, _, b59⟩, ⟨_, _, _, _, b60⟩, ⟨_, _, _, _, b61⟩,
  ⟨_, _, _, _, b62⟩, ⟨_, _, _, _, b63⟩, ⟨_, _, _, _, b64⟩, ⟨_, _, _, _, b65⟩, ⟨_, _, _, _, b66⟩,
  ⟨_, _, _, _, b67⟩, ⟨_, _, _, _, b68⟩, ⟨_, _, _, _, b69⟩, ⟨_, _, _, _, b70⟩, ⟨_, _, _, _, b71⟩,
  ⟨_, _, _, _, b72⟩, ⟨_, _, _, _, b73⟩, ⟨_, _, _, _, b74⟩, ⟨_, _, _, _, b75⟩, ⟨_, _, _, _, b76⟩,
  ⟨_, _, _, _, b77⟩, ⟨_, _, _, _, b78⟩, ⟨_, _, _, _, b79⟩, ⟨_, _, _, _, b80⟩, ⟨_, _, _, _, b81⟩,
  ⟨_, _, _, _, b82⟩, ⟨_, _, _, _, b83⟩, ⟨_, _, _, _, b84⟩, ⟨_, _, _, _, b85⟩, ⟨_, _, _, _, b86⟩,
  ⟨_, _, _, _, b87⟩, ⟨_, _, _, _, b88⟩, ⟨_, _, _, _, b89⟩, ⟨_, _, _, _, b90⟩, ⟨_, _, _, _, b91⟩,
  ⟨_, _, _, _, b92⟩, ⟨_, _, _, _, b93⟩, ⟨_, _, _, _, b94⟩, ⟨_, _, _, _, b95⟩, ⟨_, _, _, _, b96⟩,
  ⟨_, _, _, _, b97⟩, ⟨_, _, _, _, b98⟩, ⟨_, _, _, _, b99⟩, ⟨_, _, _, _, b100⟩, ⟨_, _, _, _, b101⟩,
  ⟨_, _, _, _, b102⟩, ⟨_, _, _, _, b103⟩, ⟨_, _, _, _, b104⟩, ⟨_, _, _, _, b105⟩, ⟨_, _, _, _, b106⟩,
  ⟨_, _, _, _, b107⟩, ⟨_, _, _, _, b108⟩, ⟨_, _, _, _, b109⟩, ⟨_, _, _, _, b110⟩, ⟨_, _, _, _, b111⟩,
  ⟨_, _, _, _, b112⟩, ⟨_, _, _, _, b113⟩, ⟨_, _, _, _, b114⟩, ⟨_, _, _, _, b115⟩, ⟨_, _, _, _, b116⟩,
  ⟨_, _, _, _, b117⟩, ⟨_, _, _, _, b118⟩, ⟨_, _, _, _, b119⟩, ⟨_, _, _, _, b120⟩, ⟨_, _, _, _, b121⟩,
  ⟨_, _, _, _, b122⟩, ⟨_, _, _, _, b123⟩, ⟨_, _, _, _, b124⟩, ⟨_, _, _, _, b125⟩, ⟨_, _, _, _, b126⟩,
  ⟨_, _, _, _, b127⟩, ⟨_, _, _, _, b128⟩]

noncomputable def l24 : List Nat := s24.map (fun x => x.2.2.2.2.val)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k0 : okS 14 b0.val = true ∧ okS 14 b1.val = true ∧ okS 14 b2.val = true ∧ okS 14 b3.val = true ∧ okS 14 b4.val = true ∧ okS 14 b5.val = true ∧ okS 14 b6.val = true ∧ okS 14 b7.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k8 : okS 14 b8.val = true ∧ okS 14 b9.val = true ∧ okS 14 b10.val = true ∧ okS 14 b11.val = true ∧ okS 14 b12.val = true ∧ okS 14 b13.val = true ∧ okS 14 b14.val = true ∧ okS 14 b15.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k16 : okS 14 b16.val = true ∧ okS 14 b17.val = true ∧ okS 14 b18.val = true ∧ okS 14 b19.val = true ∧ okS 14 b20.val = true ∧ okS 14 b21.val = true ∧ okS 14 b22.val = true ∧ okS 14 b23.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k24 : okS 14 b24.val = true ∧ okS 14 b25.val = true ∧ okS 14 b26.val = true ∧ okS 14 b27.val = true ∧ okS 14 b28.val = true ∧ okS 14 b29.val = true ∧ okS 14 b30.val = true ∧ okS 14 b31.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k32 : okS 14 b32.val = true ∧ okS 14 b33.val = true ∧ okS 14 b34.val = true ∧ okS 14 b35.val = true ∧ okS 14 b36.val = true ∧ okS 14 b37.val = true ∧ okS 14 b38.val = true ∧ okS 14 b39.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k40 : okS 14 b40.val = true ∧ okS 14 b41.val = true ∧ okS 14 b42.val = true ∧ okS 14 b43.val = true ∧ okS 14 b44.val = true ∧ okS 14 b45.val = true ∧ okS 14 b46.val = true ∧ okS 14 b47.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k48 : okS 14 b48.val = true ∧ okS 14 b49.val = true ∧ okS 14 b50.val = true ∧ okS 14 b51.val = true ∧ okS 14 b52.val = true ∧ okS 14 b53.val = true ∧ okS 14 b54.val = true ∧ okS 14 b55.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k56 : okS 14 b56.val = true ∧ okS 14 b57.val = true ∧ okS 14 b58.val = true ∧ okS 14 b59.val = true ∧ okS 14 b60.val = true ∧ okS 14 b61.val = true ∧ okS 14 b62.val = true ∧ okS 14 b63.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k64 : okS 14 b64.val = true ∧ okS 14 b65.val = true ∧ okS 14 b66.val = true ∧ okS 14 b67.val = true ∧ okS 14 b68.val = true ∧ okS 14 b69.val = true ∧ okS 14 b70.val = true ∧ okS 14 b71.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k72 : okS 14 b72.val = true ∧ okS 14 b73.val = true ∧ okS 14 b74.val = true ∧ okS 14 b75.val = true ∧ okS 14 b76.val = true ∧ okS 14 b77.val = true ∧ okS 14 b78.val = true ∧ okS 14 b79.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k80 : okS 14 b80.val = true ∧ okS 14 b81.val = true ∧ okS 14 b82.val = true ∧ okS 14 b83.val = true ∧ okS 14 b84.val = true ∧ okS 14 b85.val = true ∧ okS 14 b86.val = true ∧ okS 14 b87.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k88 : okS 14 b88.val = true ∧ okS 14 b89.val = true ∧ okS 14 b90.val = true ∧ okS 14 b91.val = true ∧ okS 14 b92.val = true ∧ okS 14 b93.val = true ∧ okS 14 b94.val = true ∧ okS 14 b95.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k96 : okS 14 b96.val = true ∧ okS 14 b97.val = true ∧ okS 14 b98.val = true ∧ okS 14 b99.val = true ∧ okS 14 b100.val = true ∧ okS 14 b101.val = true ∧ okS 14 b102.val = true ∧ okS 14 b103.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k104 : okS 14 b104.val = true ∧ okS 14 b105.val = true ∧ okS 14 b106.val = true ∧ okS 14 b107.val = true ∧ okS 14 b108.val = true ∧ okS 14 b109.val = true ∧ okS 14 b110.val = true ∧ okS 14 b111.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k112 : okS 14 b112.val = true ∧ okS 14 b113.val = true ∧ okS 14 b114.val = true ∧ okS 14 b115.val = true ∧ okS 13 b116.val = true ∧ okS 13 b117.val = true ∧ okS 13 b118.val = true ∧ okS 13 b119.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k120 : okS 13 b120.val = true ∧ okS 13 b121.val = true ∧ okS 13 b122.val = true ∧ okS 13 b123.val = true ∧ okS 13 b124.val = true ∧ okS 13 b125.val = true ∧ okS 13 b126.val = true ∧ okS 13 b127.val = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def k128 : okS 13 b128.val = true := rfl

set_option maxRecDepth 65536 in
theorem ok24 : s24.all (fun x => okS x.1 x.2.2.2.2.val) = true :=
  okc k0.1 (okc k0.2.1 (okc k0.2.2.1 (okc k0.2.2.2.1 (okc k0.2.2.2.2.1 (okc k0.2.2.2.2.2.1 (okc k0.2.2.2.2.2.2.1 (okc k0.2.2.2.2.2.2.2 (okc k8.1 (okc k8.2.1 (okc k8.2.2.1 (okc k8.2.2.2.1 (okc k8.2.2.2.2.1 (okc k8.2.2.2.2.2.1 (okc k8.2.2.2.2.2.2.1 (okc k8.2.2.2.2.2.2.2 (okc k16.1 (okc k16.2.1 (okc k16.2.2.1 (okc k16.2.2.2.1 (okc k16.2.2.2.2.1 (okc k16.2.2.2.2.2.1 (okc k16.2.2.2.2.2.2.1 (okc k16.2.2.2.2.2.2.2 (okc k24.1 (okc k24.2.1 (okc k24.2.2.1 (okc k24.2.2.2.1 (okc k24.2.2.2.2.1 (okc k24.2.2.2.2.2.1 (okc k24.2.2.2.2.2.2.1 (okc k24.2.2.2.2.2.2.2 (okc k32.1 (okc k32.2.1 (okc k32.2.2.1 (okc k32.2.2.2.1 (okc k32.2.2.2.2.1 (okc k32.2.2.2.2.2.1 (okc k32.2.2.2.2.2.2.1 (okc k32.2.2.2.2.2.2.2 (okc k40.1 (okc k40.2.1 (okc k40.2.2.1 (okc k40.2.2.2.1 (okc k40.2.2.2.2.1 (okc k40.2.2.2.2.2.1 (okc k40.2.2.2.2.2.2.1 (okc k40.2.2.2.2.2.2.2 (okc k48.1 (okc k48.2.1 (okc k48.2.2.1 (okc k48.2.2.2.1 (okc k48.2.2.2.2.1 (okc k48.2.2.2.2.2.1 (okc k48.2.2.2.2.2.2.1 (okc k48.2.2.2.2.2.2.2 (okc k56.1 (okc k56.2.1 (okc k56.2.2.1 (okc k56.2.2.2.1 (okc k56.2.2.2.2.1 (okc k56.2.2.2.2.2.1 (okc k56.2.2.2.2.2.2.1 (okc k56.2.2.2.2.2.2.2 (okc k64.1 (okc k64.2.1 (okc k64.2.2.1 (okc k64.2.2.2.1 (okc k64.2.2.2.2.1 (okc k64.2.2.2.2.2.1 (okc k64.2.2.2.2.2.2.1 (okc k64.2.2.2.2.2.2.2 (okc k72.1 (okc k72.2.1 (okc k72.2.2.1 (okc k72.2.2.2.1 (okc k72.2.2.2.2.1 (okc k72.2.2.2.2.2.1 (okc k72.2.2.2.2.2.2.1 (okc k72.2.2.2.2.2.2.2 (okc k80.1 (okc k80.2.1 (okc k80.2.2.1 (okc k80.2.2.2.1 (okc k80.2.2.2.2.1 (okc k80.2.2.2.2.2.1 (okc k80.2.2.2.2.2.2.1 (okc k80.2.2.2.2.2.2.2 (okc k88.1 (okc k88.2.1 (okc k88.2.2.1 (okc k88.2.2.2.1 (okc k88.2.2.2.2.1 (okc k88.2.2.2.2.2.1 (okc k88.2.2.2.2.2.2.1 (okc k88.2.2.2.2.2.2.2 (okc k96.1 (okc k96.2.1 (okc k96.2.2.1 (okc k96.2.2.2.1 (okc k96.2.2.2.2.1 (okc k96.2.2.2.2.2.1 (okc k96.2.2.2.2.2.2.1 (okc k96.2.2.2.2.2.2.2 (okc k104.1 (okc k104.2.1 (okc k104.2.2.1 (okc k104.2.2.2.1 (okc k104.2.2.2.2.1 (okc k104.2.2.2.2.2.1 (okc k104.2.2.2.2.2.2.1 (okc k104.2.2.2.2.2.2.2 (okc k112.1 (okc k112.2.1 (okc k112.2.2.1 (okc k112.2.2.2.1 (okc k112.2.2.2.2.1 (okc k112.2.2.2.2.2.1 (okc k112.2.2.2.2.2.2.1 (okc k112.2.2.2.2.2.2.2 (okc k120.1 (okc k120.2.1 (okc k120.2.2.1 (okc k120.2.2.2.1 (okc k120.2.2.2.2.1 (okc k120.2.2.2.2.2.1 (okc k120.2.2.2.2.2.2.1 (okc k120.2.2.2.2.2.2.2 (okc k128 rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Pilot.S75

