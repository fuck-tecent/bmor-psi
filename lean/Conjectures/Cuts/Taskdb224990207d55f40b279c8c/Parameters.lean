import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge

namespace Even4AP

def Good (q : ℕ) : Prop :=
  q = 12 ∨ q = 20 ∨ q = 24 ∨ q = 28 ∨ q = 36 ∨ q = 40 ∨ q = 44 ∨
  q = 48 ∨ q = 52 ∨ q = 56 ∨ q = 60 ∨ q = 68 ∨ q = 72 ∨ q = 76 ∨
  q = 80 ∨ q = 84 ∨ q = 88 ∨ q = 92 ∨ q = 96 ∨ q = 100 ∨ q = 104

def Good20 (q : ℕ) : Prop :=
  q = 20 ∨ q = 24 ∨ q = 28 ∨ q = 36 ∨ q = 40 ∨ q = 44 ∨
  q = 48 ∨ q = 52 ∨ q = 56 ∨ q = 60 ∨ q = 68 ∨ q = 72 ∨ q = 76 ∨
  q = 80 ∨ q = 84 ∨ q = 88 ∨ q = 92 ∨ q = 96 ∨ q = 100 ∨ q = 104

theorem good_of_good20 {q : ℕ} (h : Good20 q) : Good q := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Good]

theorem modulus_cases {q : ℕ} (h3 : 3 ≤ q) (h105 : q ≤ 105) (h4 : 4 ∣ q)
    (hnp : ¬∃ k : ℕ, q = 2 ^ k) : Good q := by
  interval_cases q <;> first
    | (exfalso; exact absurd h4 (by decide))
    | (exfalso; apply hnp; first | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩)
    | simp [Good]

theorem good_mod_bounds {q : ℕ} (hq : Good q) : 3 ≤ q ∧ q ≤ 105 ∧ 4 ∣ q := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def threshold : ℕ → ℕ
  | 12 => 11960000000000
  | 20 => 11610000000000
  | 24 => 11710000000000
  | 28 => 11610000000000
  | 36 => 11710000000000
  | 40 => 11460000000000
  | 44 => 11680000000000
  | 48 => 11630000000000
  | 52 => 11710000000000
  | 56 => 11460000000000
  | 60 => 11240000000000
  | 68 => 11750000000000
  | 72 => 11570000000000
  | 76 => 11760000000000
  | 80 => 11380000000000
  | 84 => 11270000000000
  | 88 => 11490000000000
  | 92 => 11770000000000
  | 96 => 11580000000000
  | 100 => 11510000000000
  | 104 => 11500000000000
  | _ => 12000000000000

def refMod : ℕ → ℕ
  | 20 => 9
  | 24 => 9
  | 28 => 9
  | 36 => 9
  | 40 => 25
  | 44 => 25
  | 48 => 25
  | 52 => 25
  | 56 => 25
  | 60 => 25
  | 68 => 49
  | 72 => 25
  | 76 => 49
  | 80 => 49
  | 84 => 25
  | 88 => 49
  | 96 => 49
  | 100 => 49
  | 104 => 49
  | _ => 49

theorem refGood20 {q : ℕ} (hm : Good20 q) : PrimePowerAP.HistBank.Good (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def rate (q : ℕ) : ℕ+ :=
  if q = 12 then ⟨1048576, by decide⟩ else PrimePowerAP.Mesh.rate (refMod q)

def baseBin (q : ℕ) : ℕ :=
  if q = 12 then 3943904 else PrimePowerAP.Mesh.baseBin (refMod q)

def capBin (q : ℕ) : ℕ :=
  if q = 12 then 21729919 else PrimePowerAP.Mesh.capBin (refMod q)

def startBin (q : ℕ) : ℕ :=
  if q = 12 then 28973225 else PrimePowerAP.Mesh.startBin (refMod q)

def seed (q : ℕ) : ℕ := PrimePowerAP.Mesh.seed (refMod q)
def width (q : ℕ) : ℕ := PrimePowerAP.PackedPower.width (refMod q)
def depth (q : ℕ) : ℕ := PrimePowerAP.TileEdges.depth (refMod q)
def gridDepth (q : ℕ) : ℕ := PrimePowerAP.NodeMoments.gridDepth (refMod q)

def topBin : ℕ → ℕ
  | 12 => 31575337
  | 20 => 15772097
  | 24 => 15776593
  | 28 => 15772097
  | 36 => 15776593
  | 40 => 7882639
  | 44 => 7887624
  | 48 => 7886499
  | 52 => 7888296
  | 56 => 7882639
  | 60 => 7877558
  | 68 => 3944595
  | 72 => 7885143
  | 76 => 3944706
  | 80 => 3940401
  | 84 => 7878257
  | 88 => 3941662
  | 92 => 3944818
  | 96 => 3942685
  | 100 => 3941890
  | 104 => 3941776
  | _ => 1

def cellCount : ℕ → ℕ
  | 12 => 650529
  | 20 => 321372
  | 24 => 322496
  | 28 => 321372
  | 36 => 322496
  | 40 => 159834
  | 44 => 161080
  | 48 => 160799
  | 52 => 161248
  | 56 => 159834
  | 60 => 158564
  | 68 => 80736
  | 72 => 160460
  | 76 => 80764
  | 80 => 79688
  | 84 => 158738
  | 88 => 80003
  | 92 => 80792
  | 96 => 80259
  | 100 => 80060
  | 104 => 80031
  | _ => 1

def nodeBin (q i : ℕ) : ℕ := startBin q + 4 * i
def node20 (q i : ℕ) : ℕ := PrimePowerAP.Edges.up (PrimePowerAP.Edges.atIndex (seed q) (nodeBin q i)).1
def baseLength (q : ℕ) : ℕ := capBin q + 1 - baseBin q
def span (q k : ℕ) : ℕ := nodeBin q (cellCount q) + 1 - k * baseBin q

def uniformNum : ℕ → ℕ
  | 12 => 4738197120
  | 20 => 4318381440
  | 24 => 9476394240
  | 28 => 4437285120
  | 36 => 14214591360
  | 40 => 14651712
  | 44 => 49780224
  | 48 => 9526560
  | 52 => 6222871680
  | 56 => 12067153920
  | 60 => 3429669120
  | 68 => 99924896
  | 72 => 39603225600
  | 76 => 641306048
  | 80 => 148764128
  | 84 => 5299900800
  | 88 => 19914912
  | 92 => 5720728320
  | 96 => 955239392
  | 100 => 36805856
  | 104 => 176306528
  | _ => 0

def uniformDen : ℕ → ℕ
  | 12 => 19399380
  | 20 => 19399380
  | 24 => 38798760
  | 28 => 19399380
  | 36 => 58198140
  | 40 => 70499
  | 44 => 204631
  | 48 => 39767
  | 52 => 19399380
  | 56 => 38798760
  | 60 => 19399380
  | 68 => 384047
  | 72 => 116396280
  | 76 => 2593367
  | 80 => 527527
  | 84 => 19399380
  | 88 => 84847
  | 92 => 23483460
  | 96 => 3380195
  | 100 => 128557
  | 104 => 629629
  | _ => 1

noncomputable def uniform (q : ℕ) : ℝ := (uniformNum q : ℝ) / (uniformDen q : ℝ)

def errNum : ℕ → ℕ
  | 12 => 8032876807946760
  | 20 => 26287892619579360
  | 24 => 48193911593538480
  | 28 => 33589898944232400
  | 36 => 40891905268885440
  | 40 => 74967934783932960
  | 44 => 100524956920218600
  | 48 => 80808200141998560
  | 52 => 70099930567497600
  | 56 => 92005949541456720
  | 60 => 45759909485320800
  | 68 => 153828263388528960
  | 72 => 208838050735905360
  | 76 => 227093066547537960
  | 80 => 401124217285102080
  | 84 => 97846214899522320
  | 88 => 228310067601646800
  | 92 => 353661176174857320
  | 96 => 251188347717236160
  | 100 => 264820099224912000
  | 104 => 382624461560990880
  | _ => 0

noncomputable def endpointError (q : ℕ) : ℝ := (errNum q : ℝ) / (PrimePowerAP.Rank.denominator q : ℝ)

def allowance : ℕ → ℕ
  | 12 => 333
  | 20 => 308
  | 24 => 346
  | 28 => 315
  | 36 => 337
  | 40 => 293
  | 44 => 341
  | 48 => 337
  | 52 => 438
  | 56 => 428
  | 60 => 246
  | 68 => 363
  | 72 => 483
  | 76 => 351
  | 80 => 418
  | 84 => 378
  | 88 => 332
  | 92 => 352
  | 96 => 403
  | 100 => 404
  | 104 => 400
  | _ => 0

def slabDen (n : ℕ) : ℕ :=
  if 8000000000000 ≤ n then 3735
  else if 4000000000000 ≤ n then 3910
  else if 2000000000000 ≤ n then 4185
  else if 1500000000000 ≤ n then 4345
  else if 1200000000000 ≤ n then 4500
  else 4645

theorem slabDen_antitone {m n : ℕ} (hmn : m ≤ n) : slabDen n ≤ slabDen m := by
  unfold slabDen
  split_ifs <;> omega

theorem slabDen_pos (n : ℕ) : 0 < slabDen n := by
  unfold slabDen
  split_ifs <;> decide

theorem allowance_covers {q : ℕ} (hm : Good q) :
    4 * uniform q + 3 * endpointError q ≤ 3 * (allowance q : ℝ) := by
  unfold uniform endpointError PrimePowerAP.Rank.denominator
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 12 = 4 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 20 = 8 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 24 = 8 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 28 = 12 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 36 = 12 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 40 = 16 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 44 = 20 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 48 = 16 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 52 = 24 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 56 = 24 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 60 = 16 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 68 = 32 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 72 = 24 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 76 = 36 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 80 = 32 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 84 = 24 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 88 = 40 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 92 = 44 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 96 = 32 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 100 = 40 by decide]
  · norm_num [uniformNum, uniformDen, errNum, allowance, show Nat.totient 104 = 48 by decide]

theorem seed20_ok {q : ℕ} (hm : Good20 q) :
    PrimePowerAP.Edges.Covers (rate q) 1 (PrimePowerAP.Edges.unit (seed q)) := by
  have h12 : q ≠ 12 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simpa [rate, seed, h12] using PrimePowerAP.Mesh.seed_ok (refGood20 hm)

private def pinsQuick (s n j : ℕ) : Bool :=
  let l := PrimePowerAP.TileEdges.quick s j
  let u := PrimePowerAP.TileEdges.quick s (j + 1)
  PrimePowerAP.Edges.exactEdge l && PrimePowerAP.Edges.exactEdge u &&
    decide (PrimePowerAP.Edges.up l.1 ≤ n) && decide (n < PrimePowerAP.Edges.up u.1)

private theorem pinsQuick_eq (s n j : ℕ) : pinsQuick s n j = PrimePowerAP.Mesh.pins s n j := by
  simp only [pinsQuick, PrimePowerAP.Mesh.pins, PrimePowerAP.TileEdges.quick_eq]

theorem pin_constants20 {q : ℕ} (hm : Good20 q) :
    PrimePowerAP.BinTransfer.logBin (rate q) 43 = baseBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) 1000000000 = capBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) 1000000000000 = startBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) (threshold q) = topBin q := by
  have h12 : q ≠ 12 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hr := PrimePowerAP.Mesh.pin_constants (refGood20 hm)
  have ht : PrimePowerAP.Mesh.pins (seed q) (threshold q) (topBin q) = true := by
    rw [← pinsQuick_eq]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hpos : 0 < threshold q := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have htb := PrimePowerAP.Mesh.pins_sound (seed20_ok hm) hpos ht
  simp [rate, h12] at htb
  simpa [rate, baseBin, capBin, startBin, seed, h12] using ⟨hr.1, hr.2.1, hr.2.2.1, htb⟩

set_option maxHeartbeats 0 in
theorem endpoints20 {q : ℕ} (hm : Good20 q) :
    node20 q 0 ≤ 1000000000000 ∧ threshold q ≤ node20 q (cellCount q) ∧
    (node20 q (cellCount q)) ^ 2 ≤ 1000000000 ^ 3 ∧ node20 q (cellCount q) < 43 ^ 7 * 47 := by
  have h12 : q ≠ 12 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [node20, nodeBin, startBin, seed, h12, if_neg, not_false_eq_true, ← PrimePowerAP.TileEdges.quick_eq]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Even4AP
