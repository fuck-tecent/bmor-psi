import Conjectures.Cuts.Task4791bc7b846a11d507c88136.BaseLow2

namespace Task4791Rank
open Low43 Low43.LogShort Low43.Density Low43.SharpLong Low43.Rank Low43.CRTBase
def mods26 : List ℕ := [9, 15, 21, 25, 27, 33, 35, 39, 45, 49, 51, 55, 57, 63, 65, 69, 75, 77, 81, 85, 87, 91, 93, 95, 99, 105]
abbrev numerator : ℕ := 1854081073152000
abbrev primorial43 : ℕ := 13082761331670030
def phi26 : ℕ → ℕ
  | 9 => 6
  | 15 => 8
  | 21 => 12
  | 25 => 20
  | 27 => 18
  | 33 => 20
  | 35 => 24
  | 39 => 24
  | 45 => 24
  | 49 => 42
  | 51 => 32
  | 55 => 40
  | 57 => 36
  | 63 => 36
  | 65 => 48
  | 69 => 44
  | 75 => 40
  | 77 => 60
  | 81 => 54
  | 85 => 64
  | 87 => 56
  | 91 => 72
  | 93 => 60
  | 95 => 72
  | 99 => 60
  | 105 => 48
  | q => q.totient
theorem phi26_eq_totient {q : ℕ} (hq : q ∈ mods26) : phi26 q = q.totient := by
  simp only [mods26, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
def denominator (q : ℕ) : ℕ := primorial43 * phi26 q
def errNum : ℕ → ℕ
  | 9 => 1085836474210700520
  | 15 => 1556815882150821600
  | 21 => 2341781562051023400
  | 25 => 6528265188185433000
  | 27 => 4225699193811507720
  | 33 => 5743299508285231200
  | 35 => 5664868372931034960
  | 39 => 4094937013130631360
  | 45 => 4408923285090712080
  | 49 => 7915037889342456180
  | 51 => 8464513865272597440
  | 55 => 12546335400753646800
  | 57 => 13645287352613929320
  | 63 => 9406472681152839600
  | 65 => 16000184392314534720
  | 69 => 11185728222259963680
  | 75 => 14639577213820851600
  | 77 => 20422223155054828800
  | 81 => 14613477123793335480
  | 85 => 24791800007196794880
  | 87 => 12049255902786009600
  | 91 => 20736209427014909520
  | 93 => 23535854919356472000
  | 95 => 16968374163493940880
  | 99 => 18852291795254425200
  | 105 => 16654387891533860160
  | _ => 0
def uniformNum : ℕ → ℕ
  | 9 => 259429088
  | 15 => 185545632
  | 21 => 224227456
  | 25 => 1682888352
  | 27 => 302695584
  | 33 => 1279738112
  | 35 => 192661536
  | 39 => 208189760
  | 45 => 315345120
  | 49 => 2017287840
  | 51 => 252302144
  | 55 => 1283271232
  | 57 => 269224192
  | 63 => 307669984
  | 65 => 295766496
  | 69 => 2488820736
  | 75 => 1425292864
  | 77 => 1094868864
  | 81 => 324328832
  | 85 => 287693600
  | 87 => 5157066272
  | 91 => 200136320
  | 93 => 5535478224
  | 95 => 219671904
  | 99 => 1279738112
  | 105 => 189224544
  | _ => 0
def uniformDen : ℕ → ℕ
  | 9 => 676039
  | 15 => 676039
  | 21 => 676039
  | 25 => 3380195
  | 27 => 676039
  | 33 => 3380195
  | 35 => 676039
  | 39 => 676039
  | 45 => 676039
  | 49 => 4732273
  | 51 => 676039
  | 55 => 3380195
  | 57 => 676039
  | 63 => 676039
  | 65 => 676039
  | 69 => 7436429
  | 75 => 3380195
  | 77 => 3380195
  | 81 => 676039
  | 85 => 676039
  | 87 => 19605131
  | 91 => 676039
  | 93 => 20957209
  | 95 => 676039
  | 99 => 3380195
  | 105 => 676039
  | _ => 1
def longD : ℕ → ℕ
  | 9 => 526
  | 15 => 381
  | 21 => 458
  | 25 => 689
  | 27 => 615
  | 33 => 527
  | 35 => 399
  | 39 => 424
  | 45 => 636
  | 49 => 583
  | 51 => 518
  | 55 => 531
  | 57 => 560
  | 63 => 627
  | 65 => 609
  | 69 => 466
  | 75 => 591
  | 77 => 458
  | 81 => 661
  | 85 => 598
  | 87 => 368
  | 91 => 417
  | 93 => 383
  | 95 => 452
  | 99 => 529
  | 105 => 400
  | _ => 0
noncomputable def rho (q : ℕ) : ℝ := (numerator : ℝ) / denominator q
noncomputable def endpointError (q : ℕ) : ℝ := (errNum q : ℝ) / denominator q
noncomputable def uniform (q : ℕ) : ℝ := (uniformNum q : ℝ) / uniformDen q
-- 在递归之前规约商和剩余类，避免把未计算的算术表达式层层传下去。
def stepFast (q p z : ℕ) (f : ℕ → ℕ → ℕ) (a n : ℕ) : ℕ :=
  if Nat.ble p n then
    Nat.sub (f a n) (Nat.casesOn (Nat.div n p) 0 fun m =>
      Nat.casesOn (Nat.mod (Nat.mul a z) q) (f 0 m.succ) (fun b => f b.succ m.succ))
  else f a n

theorem extendFast {q w p z : ℕ} {f : ℕ → ℕ → ℕ} (hq : 0 < q) (hp : p.Prime) (cw : p.Coprime w)
    (cq : p.Coprime q) (hz : UnitInv q p z) (hf : RankCorrect q w f) :
    RankCorrect q (w * p) (stepFast q p z f) := by
  intro a ha hc n
  rw [Rank.extend hq hp cw cq hz hf a ha hc n]
  unfold step stepFast
  simp only [Nat.ble_eq, ← Nat.not_lt]
  by_cases hlt : n < p
  · simp only [hlt, not_true_eq_false, ite_false, Nat.div_eq_of_lt hlt]
    have cop : (Nat.mod (a * z) q).Coprime q := (hz ⟨a, ha⟩ hc).1
    rw [← hf (Nat.mod (a * z) q) (Nat.mod_lt _ hq) cop 0]
    simp [count, points]
  · simp only [hlt, not_false_eq_true, ite_true]
    change f a n - f (Nat.mod (a * z) q) (n / p) =
      f a n - Nat.casesOn (n / p) 0 (fun m =>
        Nat.casesOn (Nat.mod (a * z) q) (f 0 m.succ) (fun b => f b.succ m.succ))
    have hpos := (Nat.le_div_iff_mul_le hp.pos).2 (show 1 * p ≤ n by simpa using Nat.le_of_not_lt hlt)
    cases hd : n / p with
    | zero => omega
    | succ m => cases Nat.mod (a * z) q <;> rfl

def rank_9 : ℕ → ℕ → ℕ := (stepFast 9 43 4 (stepFast 9 41 2 (stepFast 9 37 1 (stepFast 9 31 7 (stepFast 9 29 5 (stepFast 9 23 2 (stepFast 9 19 1 (stepFast 9 17 8 (stepFast 9 13 7 (stepFast 9 11 5 (stepFast 9 7 4 (stepFast 9 5 2 (stepFast 9 2 5 (rank0 9))))))))))))))
theorem correct_9 : RankCorrect 9 39248283995010090 rank_9 := by
  have h0 := initial (q := 9) (by decide)
  have h1 := extendFast (p := 2) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 29) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 37) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 41) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extendFast (p := 43) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_9 : AtEndpoint 9 wheel43 (rho 9) 1000000000 (endpointError 9) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 78496567990020180) (err := 1085836474210700520) correct_9 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 9 = 78496567990020180 by decide] using h
def rank_15 : ℕ → ℕ → ℕ := (stepFast 15 43 7 (stepFast 15 41 11 (stepFast 15 37 13 (stepFast 15 31 1 (stepFast 15 29 14 (stepFast 15 23 2 (stepFast 15 19 4 (stepFast 15 17 8 (stepFast 15 13 7 (stepFast 15 11 11 (stepFast 15 7 13 (stepFast 15 2 8 (rank0 15)))))))))))))
theorem correct_15 : RankCorrect 15 13082761331670030 rank_15 := by
  have h0 := initial (q := 15) (by decide)
  have h1 := extendFast (p := 2) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 7) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 11) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_15 : AtEndpoint 15 wheel43 (rho 15) 1000000000 (endpointError 15) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 104662090653360240) (err := 1556815882150821600) correct_15 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 15 = 104662090653360240 by decide] using h
def rank_21 : ℕ → ℕ → ℕ := (stepFast 21 43 1 (stepFast 21 41 20 (stepFast 21 37 4 (stepFast 21 31 19 (stepFast 21 29 8 (stepFast 21 23 11 (stepFast 21 19 10 (stepFast 21 17 5 (stepFast 21 13 13 (stepFast 21 11 2 (stepFast 21 5 17 (stepFast 21 2 11 (rank0 21)))))))))))))
theorem correct_21 : RankCorrect 21 13082761331670030 rank_21 := by
  have h0 := initial (q := 21) (by decide)
  have h1 := extendFast (p := 2) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 11) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_21 : AtEndpoint 21 wheel43 (rho 21) 1000000000 (endpointError 21) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 156993135980040360) (err := 2341781562051023400) correct_21 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 21 = 156993135980040360 by decide] using h
def rank_25 : ℕ → ℕ → ℕ := (stepFast 25 43 7 (stepFast 25 41 11 (stepFast 25 37 23 (stepFast 25 31 21 (stepFast 25 29 19 (stepFast 25 23 12 (stepFast 25 19 4 (stepFast 25 17 3 (stepFast 25 13 2 (stepFast 25 11 16 (stepFast 25 7 18 (stepFast 25 3 17 (stepFast 25 2 13 (rank0 25))))))))))))))
theorem correct_25 : RankCorrect 25 65413806658350150 rank_25 := by
  have h0 := initial (q := 25) (by decide)
  have h1 := extendFast (p := 2) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 19) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 23) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 29) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 31) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 37) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 41) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extendFast (p := 43) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_25 : AtEndpoint 25 wheel43 (rho 25) 1000000000 (endpointError 25) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 261655226633400600) (err := 6528265188185433000) correct_25 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 25 = 261655226633400600 by decide] using h
def rank_27 : ℕ → ℕ → ℕ := (stepFast 27 43 22 (stepFast 27 41 2 (stepFast 27 37 19 (stepFast 27 31 7 (stepFast 27 29 14 (stepFast 27 23 20 (stepFast 27 19 10 (stepFast 27 17 8 (stepFast 27 13 25 (stepFast 27 11 5 (stepFast 27 7 4 (stepFast 27 5 11 (stepFast 27 2 14 (rank0 27))))))))))))))
theorem correct_27 : RankCorrect 27 117744851985030270 rank_27 := by
  have h0 := initial (q := 27) (by decide)
  have h1 := extendFast (p := 2) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 19) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 23) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 29) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 31) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 37) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 41) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extendFast (p := 43) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_27 : AtEndpoint 27 wheel43 (rho 27) 1000000000 (endpointError 27) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 235489703970060540) (err := 4225699193811507720) correct_27 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 27 = 235489703970060540 by decide] using h
def rank_33 : ℕ → ℕ → ℕ := (stepFast 33 43 10 (stepFast 33 41 29 (stepFast 33 37 25 (stepFast 33 31 16 (stepFast 33 29 8 (stepFast 33 23 23 (stepFast 33 19 7 (stepFast 33 17 2 (stepFast 33 13 28 (stepFast 33 7 19 (stepFast 33 5 20 (stepFast 33 2 17 (rank0 33)))))))))))))
theorem correct_33 : RankCorrect 33 13082761331670030 rank_33 := by
  have h0 := initial (q := 33) (by decide)
  have h1 := extendFast (p := 2) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_33 : AtEndpoint 33 wheel43 (rho 33) 1000000000 (endpointError 33) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 261655226633400600) (err := 5743299508285231200) correct_33 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 33 = 261655226633400600 by decide] using h
def rank_35 : ℕ → ℕ → ℕ := (stepFast 35 43 22 (stepFast 35 41 6 (stepFast 35 37 18 (stepFast 35 31 26 (stepFast 35 29 29 (stepFast 35 23 32 (stepFast 35 19 24 (stepFast 35 17 33 (stepFast 35 13 27 (stepFast 35 11 16 (stepFast 35 3 12 (stepFast 35 2 18 (rank0 35)))))))))))))
theorem correct_35 : RankCorrect 35 13082761331670030 rank_35 := by
  have h0 := initial (q := 35) (by decide)
  have h1 := extendFast (p := 2) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 11) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 27) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_35 : AtEndpoint 35 wheel43 (rho 35) 1000000000 (endpointError 35) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 313986271960080720) (err := 5664868372931034960) correct_35 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 35 = 313986271960080720 by decide] using h
def rank_39 : ℕ → ℕ → ℕ := (stepFast 39 43 10 (stepFast 39 41 20 (stepFast 39 37 19 (stepFast 39 31 34 (stepFast 39 29 35 (stepFast 39 23 17 (stepFast 39 19 37 (stepFast 39 17 23 (stepFast 39 11 32 (stepFast 39 7 28 (stepFast 39 5 8 (stepFast 39 2 20 (rank0 39)))))))))))))
theorem correct_39 : RankCorrect 39 13082761331670030 rank_39 := by
  have h0 := initial (q := 39) (by decide)
  have h1 := extendFast (p := 2) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_39 : AtEndpoint 39 wheel43 (rho 39) 1000000000 (endpointError 39) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 313986271960080720) (err := 4094937013130631360) correct_39 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 39 = 313986271960080720 by decide] using h
def rank_45 : ℕ → ℕ → ℕ := (stepFast 45 43 22 (stepFast 45 41 11 (stepFast 45 37 28 (stepFast 45 31 16 (stepFast 45 29 14 (stepFast 45 23 2 (stepFast 45 19 19 (stepFast 45 17 8 (stepFast 45 13 7 (stepFast 45 11 41 (stepFast 45 7 13 (stepFast 45 2 23 (rank0 45)))))))))))))
theorem correct_45 : RankCorrect 45 39248283995010090 rank_45 := by
  have h0 := initial (q := 45) (by decide)
  have h1 := extendFast (p := 2) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 7) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 11) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_45 : AtEndpoint 45 wheel43 (rho 45) 1000000000 (endpointError 45) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 313986271960080720) (err := 4408923285090712080) correct_45 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 45 = 313986271960080720 by decide] using h
def rank_49 : ℕ → ℕ → ℕ := (stepFast 49 43 8 (stepFast 49 41 6 (stepFast 49 37 4 (stepFast 49 31 19 (stepFast 49 29 22 (stepFast 49 23 32 (stepFast 49 19 31 (stepFast 49 17 26 (stepFast 49 13 34 (stepFast 49 11 9 (stepFast 49 5 10 (stepFast 49 3 33 (stepFast 49 2 25 (rank0 49))))))))))))))
theorem correct_49 : RankCorrect 49 91579329321690210 rank_49 := by
  have h0 := initial (q := 49) (by decide)
  have h1 := extendFast (p := 2) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 5) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 19) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 23) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 29) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 31) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 37) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 41) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extendFast (p := 43) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_49 : AtEndpoint 49 wheel43 (rho 49) 1000000000 (endpointError 49) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 549475975930141260) (err := 7915037889342456180) correct_49 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 49 = 549475975930141260 by decide] using h
def rank_51 : ℕ → ℕ → ℕ := (stepFast 51 43 19 (stepFast 51 41 5 (stepFast 51 37 40 (stepFast 51 31 28 (stepFast 51 29 44 (stepFast 51 23 20 (stepFast 51 19 43 (stepFast 51 13 4 (stepFast 51 11 14 (stepFast 51 7 22 (stepFast 51 5 41 (stepFast 51 2 26 (rank0 51)))))))))))))
theorem correct_51 : RankCorrect 51 13082761331670030 rank_51 := by
  have h0 := initial (q := 51) (by decide)
  have h1 := extendFast (p := 2) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_51 : AtEndpoint 51 wheel43 (rho 51) 1000000000 (endpointError 51) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 418648362613440960) (err := 8464513865272597440) correct_51 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 51 = 418648362613440960 by decide] using h
def rank_55 : ℕ → ℕ → ℕ := (stepFast 55 43 32 (stepFast 55 41 51 (stepFast 55 37 3 (stepFast 55 31 16 (stepFast 55 29 19 (stepFast 55 23 12 (stepFast 55 19 29 (stepFast 55 17 13 (stepFast 55 13 17 (stepFast 55 7 8 (stepFast 55 3 37 (stepFast 55 2 28 (rank0 55)))))))))))))
theorem correct_55 : RankCorrect 55 13082761331670030 rank_55 := by
  have h0 := initial (q := 55) (by decide)
  have h1 := extendFast (p := 2) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 12) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 3) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_55 : AtEndpoint 55 wheel43 (rho 55) 1000000000 (endpointError 55) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 523310453266801200) (err := 12546335400753646800) correct_55 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 55 = 523310453266801200 by decide] using h
def rank_57 : ℕ → ℕ → ℕ := (stepFast 57 43 4 (stepFast 57 41 32 (stepFast 57 37 37 (stepFast 57 31 46 (stepFast 57 29 2 (stepFast 57 23 5 (stepFast 57 17 47 (stepFast 57 13 22 (stepFast 57 11 26 (stepFast 57 7 49 (stepFast 57 5 23 (stepFast 57 2 29 (rank0 57)))))))))))))
theorem correct_57 : RankCorrect 57 13082761331670030 rank_57 := by
  have h0 := initial (q := 57) (by decide)
  have h1 := extendFast (p := 2) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_57 : AtEndpoint 57 wheel43 (rho 57) 1000000000 (endpointError 57) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 470979407940121080) (err := 13645287352613929320) correct_57 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 57 = 470979407940121080 by decide] using h
def rank_63 : ℕ → ℕ → ℕ := (stepFast 63 43 22 (stepFast 63 41 20 (stepFast 63 37 46 (stepFast 63 31 61 (stepFast 63 29 50 (stepFast 63 23 11 (stepFast 63 19 10 (stepFast 63 17 26 (stepFast 63 13 34 (stepFast 63 11 23 (stepFast 63 5 38 (stepFast 63 2 32 (rank0 63)))))))))))))
theorem correct_63 : RankCorrect 63 39248283995010090 rank_63 := by
  have h0 := initial (q := 63) (by decide)
  have h1 := extendFast (p := 2) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 11) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_63 : AtEndpoint 63 wheel43 (rho 63) 1000000000 (endpointError 63) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 470979407940121080) (err := 9406472681152839600) correct_63 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 63 = 470979407940121080 by decide] using h
def rank_65 : ℕ → ℕ → ℕ := (stepFast 65 43 62 (stepFast 65 41 46 (stepFast 65 37 58 (stepFast 65 31 21 (stepFast 65 29 9 (stepFast 65 23 17 (stepFast 65 19 24 (stepFast 65 17 23 (stepFast 65 11 6 (stepFast 65 7 28 (stepFast 65 3 22 (stepFast 65 2 33 (rank0 65)))))))))))))
theorem correct_65 : RankCorrect 65 13082761331670030 rank_65 := by
  have h0 := initial (q := 65) (by decide)
  have h1 := extendFast (p := 2) (z := 33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 21) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_65 : AtEndpoint 65 wheel43 (rho 65) 1000000000 (endpointError 65) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 627972543920161440) (err := 16000184392314534720) correct_65 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 65 = 627972543920161440 by decide] using h
def rank_69 : ℕ → ℕ → ℕ := (stepFast 69 43 61 (stepFast 69 41 32 (stepFast 69 37 28 (stepFast 69 31 49 (stepFast 69 29 50 (stepFast 69 19 40 (stepFast 69 17 65 (stepFast 69 13 16 (stepFast 69 11 44 (stepFast 69 7 10 (stepFast 69 5 14 (stepFast 69 2 35 (rank0 69)))))))))))))
theorem correct_69 : RankCorrect 69 13082761331670030 rank_69 := by
  have h0 := initial (q := 69) (by decide)
  have h1 := extendFast (p := 2) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 19) (z := 40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_69 : AtEndpoint 69 wheel43 (rho 69) 1000000000 (endpointError 69) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 575641498593481320) (err := 11185728222259963680) correct_69 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 69 = 575641498593481320 by decide] using h
def rank_75 : ℕ → ℕ → ℕ := (stepFast 75 43 7 (stepFast 75 41 11 (stepFast 75 37 73 (stepFast 75 31 46 (stepFast 75 29 44 (stepFast 75 23 62 (stepFast 75 19 4 (stepFast 75 17 53 (stepFast 75 13 52 (stepFast 75 11 41 (stepFast 75 7 43 (stepFast 75 2 38 (rank0 75)))))))))))))
theorem correct_75 : RankCorrect 75 65413806658350150 rank_75 := by
  have h0 := initial (q := 75) (by decide)
  have h1 := extendFast (p := 2) (z := 38) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 7) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 11) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 52) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_75 : AtEndpoint 75 wheel43 (rho 75) 1000000000 (endpointError 75) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 523310453266801200) (err := 14639577213820851600) correct_75 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 75 = 523310453266801200 by decide] using h
def rank_77 : ℕ → ℕ → ℕ := (stepFast 77 43 43 (stepFast 77 41 62 (stepFast 77 37 25 (stepFast 77 31 5 (stepFast 77 29 8 (stepFast 77 23 67 (stepFast 77 19 73 (stepFast 77 17 68 (stepFast 77 13 6 (stepFast 77 5 31 (stepFast 77 3 26 (stepFast 77 2 39 (rank0 77)))))))))))))
theorem correct_77 : RankCorrect 77 13082761331670030 rank_77 := by
  have h0 := initial (q := 77) (by decide)
  have h1 := extendFast (p := 2) (z := 39) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 5) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 5) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_77 : AtEndpoint 77 wheel43 (rho 77) 1000000000 (endpointError 77) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 784965679900201800) (err := 20422223155054828800) correct_77 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 77 = 784965679900201800 by decide] using h
def rank_81 : ℕ → ℕ → ℕ := (stepFast 81 43 49 (stepFast 81 41 2 (stepFast 81 37 46 (stepFast 81 31 34 (stepFast 81 29 14 (stepFast 81 23 74 (stepFast 81 19 64 (stepFast 81 17 62 (stepFast 81 13 25 (stepFast 81 11 59 (stepFast 81 7 58 (stepFast 81 5 65 (stepFast 81 2 41 (rank0 81))))))))))))))
theorem correct_81 : RankCorrect 81 353234555955090810 rank_81 := by
  have h0 := initial (q := 81) (by decide)
  have h1 := extendFast (p := 2) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 19) (z := 64) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 23) (z := 74) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 29) (z := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 31) (z := 34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 37) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 41) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  have h13 := extendFast (p := 43) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h12
  exact h13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_81 : AtEndpoint 81 wheel43 (rho 81) 1000000000 (endpointError 81) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 706469111910181620) (err := 14613477123793335480) correct_81 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 81 = 706469111910181620 by decide] using h
def rank_85 : ℕ → ℕ → ℕ := (stepFast 85 43 2 (stepFast 85 41 56 (stepFast 85 37 23 (stepFast 85 31 11 (stepFast 85 29 44 (stepFast 85 23 37 (stepFast 85 19 9 (stepFast 85 13 72 (stepFast 85 11 31 (stepFast 85 7 73 (stepFast 85 3 57 (stepFast 85 2 43 (rank0 85)))))))))))))
theorem correct_85 : RankCorrect 85 13082761331670030 rank_85 := by
  have h0 := initial (q := 85) (by decide)
  have h1 := extendFast (p := 2) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 72) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_85 : AtEndpoint 85 wheel43 (rho 85) 1000000000 (endpointError 85) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 837296725226881920) (err := 24791800007196794880) correct_85 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 85 = 837296725226881920 by decide] using h
def rank_87 : ℕ → ℕ → ℕ := (stepFast 87 43 85 (stepFast 87 41 17 (stepFast 87 37 40 (stepFast 87 31 73 (stepFast 87 23 53 (stepFast 87 19 55 (stepFast 87 17 41 (stepFast 87 13 67 (stepFast 87 11 8 (stepFast 87 7 25 (stepFast 87 5 35 (stepFast 87 2 44 (rank0 87)))))))))))))
theorem correct_87 : RankCorrect 87 13082761331670030 rank_87 := by
  have h0 := initial (q := 87) (by decide)
  have h1 := extendFast (p := 2) (z := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 67) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 19) (z := 55) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 23) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_87 : AtEndpoint 87 wheel43 (rho 87) 1000000000 (endpointError 87) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 732634634573521680) (err := 12049255902786009600) correct_87 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 87 = 732634634573521680 by decide] using h
def rank_91 : ℕ → ℕ → ℕ := (stepFast 91 43 36 (stepFast 91 41 20 (stepFast 91 37 32 (stepFast 91 31 47 (stepFast 91 29 22 (stepFast 91 23 4 (stepFast 91 19 24 (stepFast 91 17 75 (stepFast 91 11 58 (stepFast 91 5 73 (stepFast 91 3 61 (stepFast 91 2 46 (rank0 91)))))))))))))
theorem correct_91 : RankCorrect 91 13082761331670030 rank_91 := by
  have h0 := initial (q := 91) (by decide)
  have h1 := extendFast (p := 2) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 5) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 75) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 36) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_91 : AtEndpoint 91 wheel43 (rho 91) 1000000000 (endpointError 91) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 941958815880242160) (err := 20736209427014909520) correct_91 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 91 = 941958815880242160 by decide] using h
def rank_93 : ℕ → ℕ → ℕ := (stepFast 93 43 13 (stepFast 93 41 59 (stepFast 93 37 88 (stepFast 93 29 77 (stepFast 93 23 89 (stepFast 93 19 49 (stepFast 93 17 11 (stepFast 93 13 43 (stepFast 93 11 17 (stepFast 93 7 40 (stepFast 93 5 56 (stepFast 93 2 47 (rank0 93)))))))))))))
theorem correct_93 : RankCorrect 93 13082761331670030 rank_93 := by
  have h0 := initial (q := 93) (by decide)
  have h1 := extendFast (p := 2) (z := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 19) (z := 49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 23) (z := 89) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 29) (z := 77) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 88) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_93 : AtEndpoint 93 wheel43 (rho 93) 1000000000 (endpointError 93) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 784965679900201800) (err := 23535854919356472000) correct_93 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 93 = 784965679900201800 by decide] using h
def rank_95 : ℕ → ℕ → ℕ := (stepFast 95 43 42 (stepFast 95 41 51 (stepFast 95 37 18 (stepFast 95 31 46 (stepFast 95 29 59 (stepFast 95 23 62 (stepFast 95 17 28 (stepFast 95 13 22 (stepFast 95 11 26 (stepFast 95 7 68 (stepFast 95 3 32 (stepFast 95 2 48 (rank0 95)))))))))))))
theorem correct_95 : RankCorrect 95 13082761331670030 rank_95 := by
  have h0 := initial (q := 95) (by decide)
  have h1 := extendFast (p := 2) (z := 48) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 3) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 11) (z := 26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 13) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 17) (z := 28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 62) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 59) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 18) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 51) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 42) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_95 : AtEndpoint 95 wheel43 (rho 95) 1000000000 (endpointError 95) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 941958815880242160) (err := 16968374163493940880) correct_95 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 95 = 941958815880242160 by decide] using h
def rank_99 : ℕ → ℕ → ℕ := (stepFast 99 43 76 (stepFast 99 41 29 (stepFast 99 37 91 (stepFast 99 31 16 (stepFast 99 29 41 (stepFast 99 23 56 (stepFast 99 19 73 (stepFast 99 17 35 (stepFast 99 13 61 (stepFast 99 7 85 (stepFast 99 5 20 (stepFast 99 2 50 (rank0 99)))))))))))))
theorem correct_99 : RankCorrect 99 39248283995010090 rank_99 := by
  have h0 := initial (q := 99) (by decide)
  have h1 := extendFast (p := 2) (z := 50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 5) (z := 20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 7) (z := 85) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 13) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 17) (z := 35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 19) (z := 73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 23) (z := 56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 29) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 31) (z := 16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 37) (z := 91) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 41) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extendFast (p := 43) (z := 76) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_99 : AtEndpoint 99 wheel43 (rho 99) 1000000000 (endpointError 99) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 784965679900201800) (err := 18852291795254425200) correct_99 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 99 = 784965679900201800 by decide] using h
def rank_105 : ℕ → ℕ → ℕ := (stepFast 105 43 22 (stepFast 105 41 41 (stepFast 105 37 88 (stepFast 105 31 61 (stepFast 105 29 29 (stepFast 105 23 32 (stepFast 105 19 94 (stepFast 105 17 68 (stepFast 105 13 97 (stepFast 105 11 86 (stepFast 105 2 53 (rank0 105))))))))))))
theorem correct_105 : RankCorrect 105 13082761331670030 rank_105 := by
  have h0 := initial (q := 105) (by decide)
  have h1 := extendFast (p := 2) (z := 53) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extendFast (p := 11) (z := 86) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extendFast (p := 13) (z := 97) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extendFast (p := 17) (z := 68) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extendFast (p := 19) (z := 94) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extendFast (p := 23) (z := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extendFast (p := 29) (z := 29) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extendFast (p := 31) (z := 61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extendFast (p := 37) (z := 88) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extendFast (p := 41) (z := 41) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extendFast (p := 43) (z := 22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem endpoint_105 : AtEndpoint 105 wheel43 (rho 105) 1000000000 (endpointError 105) := by
  have h := endpoint_of_rank (k := 4) (B := 1000000000) (num := numerator) (den := 627972543920161440) (err := 16654387891533860160) correct_105 (by decide) (by decide) (by decide) (by decide +kernel)
  simpa only [rho, endpointError, errNum, Nat.cast_ofNat, show denominator 105 = 627972543920161440 by decide] using h
theorem endpoint_all {q : ℕ} (hq : q ∈ mods26) : AtEndpoint q wheel43 (rho q) 1000000000 (endpointError q) := by
  simp only [mods26, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact endpoint_9
  · exact endpoint_15
  · exact endpoint_21
  · exact endpoint_25
  · exact endpoint_27
  · exact endpoint_33
  · exact endpoint_35
  · exact endpoint_39
  · exact endpoint_45
  · exact endpoint_49
  · exact endpoint_51
  · exact endpoint_55
  · exact endpoint_57
  · exact endpoint_63
  · exact endpoint_65
  · exact endpoint_69
  · exact endpoint_75
  · exact endpoint_77
  · exact endpoint_81
  · exact endpoint_85
  · exact endpoint_87
  · exact endpoint_91
  · exact endpoint_93
  · exact endpoint_95
  · exact endpoint_99
  · exact endpoint_105
private def psV_2124694 : List ℕ := [2, 11, 13, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_2124694 : CRTBase.Bounds 2124694 760320 12967790 13728110 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_2124694)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_2124694, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_2124694 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 19 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (rank0 2))))))
theorem correctV_2124694 : RankCorrect 2 2124694 rankV_2124694 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 19) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
private def psV_2348346 : List ℕ := [2, 3, 7, 11, 13, 17, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_2348346 : CRTBase.Bounds 2348346 506880 15305268 15812148 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_2348346)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_2348346, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
private def rankV_2348346 : ℕ → ℕ → ℕ := (stepFast 2 23 1 (stepFast 2 17 1 (stepFast 2 13 1 (stepFast 2 11 1 (stepFast 2 7 1 (stepFast 2 3 1 (rank0 2)))))))
theorem correctV_2348346 : RankCorrect 2 2348346 rankV_2348346 := by
  have a0 := initial (q := 2) (by decide)
  have a1 := extendFast (p := 3) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extendFast (p := 7) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extendFast (p := 11) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extendFast (p := 13) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extendFast (p := 17) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extendFast (p := 23) (z := 1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
private def psV_2451570 : List ℕ := [2, 3, 5, 11, 17, 19, 23]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bounds_2451570 : CRTBase.Bounds 2451570 506880 16165710 16672590 :=
  bounds_of_chunks (w := 48) (chunkLen := 262144) (ps := psV_2451570)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by intro p hp; simp only [psV_2451570, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide +kernel)
end Task4791Rank
