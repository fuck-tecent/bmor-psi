import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.JacobiEstimates

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
open Filter
namespace JacobiSeamData

/-! All exponents below are in units of one hundred-thousandth of a power of L.
Integer powers allow the costs of divisions and the decaying tails to be tracked
with the same arithmetic as the positive powers. -/

private class Scale (R : ℝ) : Prop where
  big : 1000000 ≤ R

private structure Up (R x : ℝ) (i : ℤ) : Prop where
  nn : 0 ≤ x
  le : x ≤ R ^ i

private structure Lo (R x : ℝ) (i : ℤ) : Prop where
  le : R ^ i ≤ x

variable {R x y : ℝ} {i j : ℤ} [Scale R]

private lemma large (R : ℝ) [Scale R] : 1 < R :=
  lt_of_lt_of_le (by norm_num) (Scale.big (R := R))

private lemma pos (R : ℝ) [Scale R] : 0 < R := zero_lt_one.trans (large R)

private lemma Lo.pos' (a : Lo R x i) : 0 < x := (zpow_pos (pos R) i).trans_le a.le

private lemma Up.weaken (a : Up R x i) (h : i ≤ j) : Up R x j :=
  ⟨a.nn, a.le.trans (zpow_le_zpow_right₀ (large R).le h)⟩

private lemma Lo.weaken (a : Lo R x i) (h : j ≤ i) : Lo R x j :=
  ⟨(zpow_le_zpow_right₀ (large R).le h).trans a.le⟩

private lemma Up.toLo (a : Up R x i) (b : Lo R y j) (h : i ≤ j) : x ≤ y :=
  (a.weaken h).le.trans b.le

private lemma Up.ltLo (a : Up R x i) (b : Lo R y j) (h : i < j) : x < y :=
  a.le.trans_lt ((zpow_lt_zpow_right₀ (large R) h).trans_le b.le)

private lemma Up.mul (a : Up R x i) (b : Up R y j) : Up R (x * y) (i + j) :=
  ⟨mul_nonneg a.nn b.nn, by
    rw [zpow_add₀ (pos R).ne']
    exact mul_le_mul a.le b.le b.nn (a.nn.trans a.le)⟩

private lemma Lo.mul (a : Lo R x i) (b : Lo R y j) : Lo R (x * y) (i + j) :=
  ⟨by
    rw [zpow_add₀ (pos R).ne']
    exact mul_le_mul a.le b.le (zpow_pos (pos R) j).le a.pos'.le⟩

private lemma Up.div (a : Up R x i) (b : Lo R y j) : Up R (x / y) (i - j) :=
  ⟨div_nonneg a.nn b.pos'.le, by
    rw [zpow_sub₀ (pos R).ne']
    exact div_le_div₀ (a.nn.trans a.le) a.le (zpow_pos (pos R) j) b.le⟩

private lemma Lo.div (a : Lo R x i) (b : Up R y j) (hy : 0 < y) : Lo R (x / y) (i - j) :=
  ⟨by
    rw [zpow_sub₀ (pos R).ne']
    exact div_le_div₀ a.pos'.le a.le hy b.le⟩

private lemma Up.add (a : Up R x i) (b : Up R y j) : Up R (x + y) (max i j + 1) := by
  refine ⟨add_nonneg a.nn b.nn, ?_⟩
  rw [zpow_add₀ (pos R).ne', zpow_one]
  have h : 2 ≤ R := le_trans (by norm_num) (Scale.big (R := R))
  calc
    _ ≤ R ^ max i j + R ^ max i j :=
      by exact add_le_add (a.weaken (le_max_left _ _)).le (b.weaken (le_max_right _ _)).le
    _ ≤ _ := by rw [← mul_two]; exact mul_le_mul_of_nonneg_left h (zpow_pos (pos R) _).le

omit [Scale R] in
private lemma Up.pow (a : Up R x i) (n : ℕ) : Up R (x ^ n) (i * n) :=
  ⟨pow_nonneg a.nn _, by rw [zpow_mul, zpow_natCast]; exact pow_le_pow_left₀ a.nn a.le _⟩

private lemma Lo.pow (a : Lo R x i) (n : ℕ) : Lo R (x ^ n) (i * n) :=
  ⟨by rw [zpow_mul, zpow_natCast]; exact pow_le_pow_left₀ (zpow_pos (pos R) _).le a.le _⟩

private lemma num (R t : ℝ) [Scale R] (h : 0 ≤ t := by norm_num)
    (h' : t ≤ 1000000 := by norm_num) : Up R t 1 :=
  ⟨h, by rw [zpow_one]; exact h'.trans Scale.big⟩

private lemma selfUp (R : ℝ) [Scale R] : Up R R 1 :=
  ⟨(pos R).le, by rw [zpow_one]⟩

private lemma ceilLo (R : ℝ) (i : ℤ) : Lo R ↑⌈R ^ i⌉₊ i := ⟨Nat.le_ceil _⟩

private lemma ceilUp (R : ℝ) [Scale R] (i : ℤ) (hi : 1 ≤ i := by decide) :
    Up R ↑⌈R ^ i⌉₊ (i + 1) := by
  have a : Up R (R ^ i) i := ⟨(zpow_pos (pos R) _).le, le_rfl⟩
  refine ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one a.nn).le.trans ?_⟩
  simpa only [max_eq_left hi] using (a.add (num R 1)).le

private lemma Lo.natPos {n : ℕ} (h : Lo R ↑n i) : 1 ≤ n :=
  Nat.cast_pos.mp h.pos'

private lemma Up.smallPow (a : Up R x i) (h : i ≤ 200001)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) : Up R (x ^ ε) 1 := by
  refine ⟨Real.rpow_nonneg a.nn _, (Real.rpow_le_rpow a.nn (a.weaken h).le hε.le).trans ?_⟩
  rw [← Real.rpow_intCast_mul (pos R).le, zpow_one]
  exact (Real.rpow_le_rpow_of_exponent_le (large R).le
    (show (↑(200001 : ℤ) : ℝ) * ε ≤ 1 by norm_num; linarith)).trans_eq (Real.rpow_one R)

private lemma Up.log {m : ℕ} (a : Up R ↑m i) (hm : 1 ≤ m) (h : i ≤ 200000) :
    Up R ↑(Nat.log 2 m + 1) 2 := by
  have hp : (2 : ℝ) ^ Nat.log 2 m ≤ m := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hm)
  have ht := Real.log_le_log (by positivity) (hp.trans (a.weaken h).le)
  rw [Real.log_pow, Real.log_zpow] at ht
  have h₂ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (Nat.log 2 m))
  have h₃ := Real.log_le_sub_one_of_pos (pos R)
  refine ⟨Nat.cast_nonneg _, ?_⟩
  push_cast
  calc
    _ ≤ 1000000 * R := by norm_num at ht; linarith [large R]
    _ ≤ R ^ (2 : ℤ) := by
      rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add₀ (pos R).ne', zpow_one]
      exact mul_le_mul_of_nonneg_right Scale.big (pos R).le

private lemma Up.natDiv {m n : ℕ} (a : Up R ↑m i) (b : Lo R ↑n j) :
    Up R ↑(m / n) (i - j) :=
  ⟨Nat.cast_nonneg _, Nat.cast_div_le.trans (a.div b).le⟩

private lemma Lo.natDivSucc {m n : ℕ} (a : Lo R ↑m i) (b : Up R ↑n j) (hn : 1 ≤ n) :
    Lo R ↑(m / n + 1) (i - j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨(a.div b hn').le.trans ((div_le_iff₀ hn').mpr ?_)⟩
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := m) hn).le

private lemma Lo.log {m : ℕ} (a : Lo R ↑m i) :
    Lo R ((2 : ℝ) ^ Nat.log 2 m) (i - 1) := by
  have h := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  rw [pow_succ] at h
  refine ⟨(a.div (num R 2) (by norm_num)).le.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_)⟩
  exact_mod_cast h

private lemma expUp (hc : 1000000 ≤ Real.log R) :
    Up R (Real.exp (-(Real.log R) ^ 2)) (-500000) := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos (pos R), Real.exp_le_exp]
  norm_num
  nlinarith

private lemma Lo.half {m : ℕ} (a : Lo R ↑m i) (hm : 2 ≤ m) :
    Lo R ↑(m / 2) (i - 1) := by
  have h : m ≤ m / 2 * 4 := by omega
  refine ⟨(a.div (num R 4) (by norm_num)).le.trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 4)).mpr ?_)⟩
  exact_mod_cast h
private lemma size_bounds {L p K : ℕ} (hL : Lo R ↑L 100000) (hL' : Up R ↑L 100000)
    (hp : Lo R ↑p 8000) (hp' : Up R ↑p 8002) (hK : Lo R ↑K 200) (hK' : Up R ↑K 201) :
    Lo R ↑(4 * (L * K / p + 1)) 92198 ∧ Up R ↑(4 * (L * K / p + 1)) 92204 := by
  have hlk : Lo R ↑(L * K) (100000 + 200) := by rw [Nat.cast_mul]; exact hL.mul hK
  have hlk' : Up R ↑(L * K) (100000 + 201) := by rw [Nat.cast_mul]; exact hL'.mul hK'
  have low := hlk.natDivSucc hp' hp.natPos
  have high := (hlk'.natDiv hp).add (num R 1)
  constructor
  · refine ⟨low.le.trans ?_⟩
    exact_mod_cast (show L * K / p + 1 ≤ 4 * (L * K / p + 1) by omega)
  · rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    exact ((num R 4).mul high).weaken (by decide)

private lemma s_bound {M J : ℕ} (hM : Up R ↑M 92204) (hJ : Lo R ↑J 1200) :
    Up R ↑(2 * M / J + 1) 91006 := by
  have hb : Up R ↑(2 * M) (1 + 92204) := by push_cast; exact (num R 2).mul hM
  rw [Nat.cast_add, Nat.cast_one]
  exact ((hb.natDiv hJ).add (num R 1)).weaken (by decide)

variable {L D p : ℕ} {a : JacobiSeamData L D p}

private structure Bounds (R : ℝ) (a : JacobiSeamData L D p) : Prop where
  hL : Lo R ↑L 100000
  hL' : Up R ↑L 100000
  hD' : Up R ↑D 101000
  hp : Lo R ↑p 8000
  hp' : Up R ↑p 8002
  hK : Lo R ↑a.K 200
  hK' : Up R ↑a.K 201
  hE : Lo R ↑a.E 200
  hE' : Up R ↑a.E 201
  hG : Lo R ↑a.G 200
  hG' : Up R ↑a.G 201
  hB : Lo R ↑a.B 200
  hB' : Up R ↑a.B 201
  hU : Lo R ↑a.U 1200
  hU' : Up R ↑a.U 1201
  hJ : Lo R ↑a.J 1200
  hJ' : Up R ↑a.J 1201
  hΔ : Lo R ↑a.Δ 183600
  hΔ' : Up R ↑a.Δ 183601
  hd : Lo R ↑a.d₀ 8000
  hd' : Up R ↑a.d₀ 8001
  hhi : Up R ↑a.hi 85301
  hi : Lo R ((2 : ℝ) ^ a.i) 79379
  hj : Up R ↑(a.j + 1) 2
  ht : Up R ↑a.T 3
  hτ : Up R a.τ 2
  hc : Up R (Real.exp (-a.c ^ 2)) (-500000)
  hF : Up R a.F 2
  hF' : Up R (Real.exp (-(a.F ^ 2) / 4)) (-500000)

private lemma Bounds.qls (b : Bounds R a) {C ε : ℝ} (hC : Up R C 1)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) : Up R (a.qlsCost C ε) 177600 := by
  let M := 4 * (L * a.K / p + 1)
  let f := 2 * M + 2
  obtain ⟨hM, hM'⟩ := size_bounds b.hL b.hL' b.hp b.hp' b.hK b.hK'
  have hf : Lo R ↑f 92198 := by
    refine ⟨hM.le.trans ?_⟩
    exact_mod_cast (show M ≤ f by unfold f; omega)
  have hf' : Up R ↑f 92206 := by
    unfold f
    push_cast
    exact ((((num R 2).mul hM').add (num R 2))).weaken (by decide)
  have hfour : Lo R 4 0 := ⟨by norm_num⟩
  have hsqrt : Up R (Real.sqrt M) 46102 := by
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨(zpow_pos (pos R) _).le, ?_⟩⟩
    rw [← zpow_natCast, ← zpow_mul]
    exact hM'.le
  have hH := (num R 2).mul b.hhi
  have hscale := (hM'.mul hH).smallPow (by decide) hε hε'
  have hsum := hf'.add ((num R 12).mul b.hhi)
  have hline := (((num R 2).div b.hd).mul (hsum.pow 2)).add
    (((num R 48).mul b.hhi).mul hsum)
  have hfac := hf'.add ((b.hd'.pow 6).div (hfour.mul hf))
  have hdiag := (((num R 4).mul b.hd').mul hM').add
    (((hM'.log hM.natPos (by decide)).mul hsqrt).mul hH)
  have hinner := b.hd'.add ((((num R 4).mul hC).mul hscale).mul hdiag)
  exact ((((num R 8).mul b.ht).mul hline).add
    ((((num R 4).mul hfac).mul (b.ht.div b.hi)).mul hinner)).weaken (by decide)

private lemma Bounds.cap (b : Bounds R a) : Up R (capacity L p) 184001 :=
  (((num R 50).mul (b.hL'.pow 2)).div (b.hp.pow 2)).weaken (by decide)

private lemma Bounds.bad (b : Bounds R a) : Up R a.badCost 21 :=
  (((num R 2).mul b.hj).mul (b.hτ.pow 9)).weaken (by decide)

private lemma Bounds.main (b : Bounds R a) {C ε : ℝ} (hC : Up R C 1)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) :
    Up R (a.mainCost C ε (capacity L p)) 367700 := by
  have hM := (size_bounds b.hL b.hL' b.hp b.hp' b.hK b.hK').2
  have hs := s_bound hM b.hJ
  have hlog := b.hE'.log a.hE (by decide)
  have h1 := ((num R 4).mul b.cap).mul (b.hτ.pow 4)
  have h2 := (b.hc.mul (b.hτ.pow 4)).mul (b.cap.pow 2)
  have h3 := (((num R 162).mul (hM.pow 4)).div b.hU).mul (b.hτ.pow 4)
  have h4a := ((((((num R 2).mul hlog).mul b.hj).mul (b.hG'.pow 2)).mul
    (b.hB'.pow 2)).mul b.hU').mul (b.hτ.pow 2)
  have h4b := ((((num R 2).mul b.hF).mul (b.qls hC hε hε')).mul (b.hJ'.pow 2)).mul b.cap
  have h5a := ((num R 4).mul b.hF').add
    (((((num R 8).mul (b.hF.pow 2)).mul hM).mul hs).div (b.hΔ.half a.hΔ))
  have h5 := h5a.mul (b.bad.mul (b.cap.pow 2))
  exact ((((h1.add h2).add h3).add (h4a.mul h4b)).add h5).weaken (by decide)

private lemma Bounds.allBad (b : Bounds R a) : Up R a.allBadCost 383805 := by
  have h1 := ((num R 240).mul (b.hL'.pow 4)).div (b.hp.pow 3)
  have h2 := ((num R 120).mul (b.hL'.pow 2)).mul b.hΔ'
  have h3 := ((num R 432).mul (b.hL'.pow 4)).div (b.hG.mul (b.hp.pow 2))
  have h4 := ((num R 240).mul (b.hL'.pow 4)).div (b.hE.mul (b.hp.pow 2))
  have h5 := ((num R 480).mul (b.hL'.pow 4)).div (b.hB.mul (b.hp.pow 2))
  exact ((((h1.add h2).add h3).add h4).add h5).weaken (by decide)

private lemma Bounds.total (b : Bounds R a) {C ε : ℝ} (hC : Up R C 1)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) : Up R (a.totalCost C ε) 399900 := by
  have hfix := (num R 2).mul ((b.main hC hε hε').add (((num R 20).mul b.hD').mul b.cap))
  have hex := (num R 2).mul (b.bad.add b.hτ)
  have hgood := (num R 64).mul (((b.hp'.pow 2).mul hfix).add (hex.mul b.allBad))
  have hbad1 := ((((num R 1800).mul (b.hL'.pow 2)).mul b.hD').mul
    (b.hp'.pow 2)).div (b.hK.pow 2)
  have hbad2 := (((num R 22500).mul (b.hL'.pow 4)).mul b.hτ).div (b.hK.pow 2)
  have hrem := (((num R 36).mul (b.hL'.pow 2)).mul b.hD').add
    ((((num R 240).mul (b.hL'.pow 4)).mul b.hτ).div b.hp)
  exact (((num R 3).mul hrem).add
    ((num R 2).mul ((hbad1.add hbad2).add ((b.hp'.pow 2).mul hgood)))).weaken (by decide)

private lemma choose_prime (R : ℝ) [Scale R] :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ Lo R ↑p 8000 ∧ Up R ↑p 8002 := by
  have h := ceilLo R 8000
  obtain ⟨p, hp, hp₁, hp₂⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (Nat.ne_of_gt h.natPos)
  have lo : Lo R ↑p 8000 := ⟨h.le.trans (Nat.cast_le.mpr hp₁.le)⟩
  have h2 : 2 < p := by exact_mod_cast (num R 2).ltLo lo (by decide)
  refine ⟨p, hp, hp.odd_of_ne_two h2.ne', lo, Nat.cast_nonneg _, (Nat.cast_le.mpr hp₂).trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact ((num R 2).mul (ceilUp R 8000)).le

private lemma choose_divisors {Cτ : ℝ} (hCτ : Up R Cτ 1)
    (ht : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (1 / 1000000 : ℝ))
    (hL' : Up R ↑L 100000) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 2 * L ^ 2) :
    (m.divisors.card : ℝ) ≤ R ^ (2 : ℕ) ∧ m.divisors.card ≤ ⌊R ^ (2 : ℕ)⌋₊ := by
  have h : Up R ↑m 200001 := by
    refine ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr hm').trans ?_⟩
    push_cast
    exact ((num R 2).mul (hL'.pow 2)).le
  have b := (ht m hm).trans (hCτ.mul (h.smallPow le_rfl (by norm_num) le_rfl)).le
  have b' : (m.divisors.card : ℝ) ≤ R ^ (2 : ℕ) := by rw [← zpow_natCast]; exact b
  exact ⟨b', Nat.le_floor b'⟩

private lemma choose_i {G U lo : ℕ} (hG : Up R ↑G 201) (hU : Up R ↑U 1201)
    (hl : Lo R ↑lo 81200) (r : ℕ) (hr : lo ≤ G * G * G * U * r) :
    Nat.log 2 ⌈R ^ (79380 : ℤ)⌉₊ ≤ Nat.log 2 r := by
  apply Nat.log_mono_right
  apply Nat.ceil_le.mpr
  have hr' : R ^ (81200 : ℤ) ≤ (G : ℝ) * G * G * U * r := by
    refine hl.le.trans ?_
    exact_mod_cast hr
  have hG' := (((hG.mul hG).mul hG).mul hU).le
  have h₀ : R ^ (81200 : ℤ) ≤ R ^ (1804 : ℤ) * r :=
    hr'.trans (mul_le_mul_of_nonneg_right hG' (Nat.cast_nonneg _))
  refine (zpow_le_zpow_right₀ (large R).le (show (79380 : ℤ) ≤ 81200 - 1804 by decide)).trans ?_
  rw [zpow_sub₀ (pos R).ne', div_le_iff₀ (zpow_pos (pos R) _), mul_comm]
  exact h₀

private lemma choose_small {K J Δ : ℕ}
    (hM : Up R ↑(4 * (L * K / p + 1)) 92204)
    (hJ : Lo R ↑J 1200) (hΔ : Lo R ↑Δ 183600) :
    let M := 4 * (L * K / p + 1)
    8 * M * (2 * M / J + 1) < Δ := by
  have h := (((num R 8).mul hM).mul (s_bound hM hJ)).ltLo hΔ (by decide)
  dsimp only
  exact_mod_cast h

private lemma F_bounds (hc : 1000000 ≤ Real.log R) :
    1 ≤ 2 * Real.log R ∧ Up R (2 * Real.log R) 2 ∧
      Up R (Real.exp (-((2 * Real.log R) ^ 2) / 4)) (-500000) := by
  have h : Up R (Real.log R) 1 := by
    refine ⟨by linarith, ?_⟩
    rw [zpow_one]
    linarith [Real.log_le_sub_one_of_pos (pos R)]
  refine ⟨by linarith, (num R 2).mul h, ?_⟩
  rw [show -((2 * Real.log R) ^ 2) / 4 = -(Real.log R) ^ 2 by ring]
  exact expUp hc

set_option maxHeartbeats 800000 in
private lemma choose_data {Cτ : ℝ} (hCτ : Up R Cτ 1)
    (ht : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ (1 / 1000000 : ℝ))
    (hc : 1000000 ≤ Real.log R) (hL : Lo R ↑L 100000) (hL' : Up R ↑L 100000)
    (hD : Lo R ↑D 99000) (hD' : Up R ↑D 101000) :
    ∃ p : ℕ, ∃ a : JacobiSeamData L D p, Bounds R a := by
  obtain ⟨p, hp, hodd, hp₁, hp₂⟩ := choose_prime R
  have hk := ceilLo R 200
  have hk' := ceilUp R 200
  have hU := ceilLo R 1200
  have hU' := ceilUp R 1200
  have hΔ := ceilLo R 183600
  have hΔ' := ceilUp R 183600
  have hd := ceilLo R 8000
  have hd' := ceilUp R 8000
  have hi := (ceilLo R 79380).log
  have hl := ceilLo R 81200
  have hl' := ceilUp R 81200
  have hh := ceilLo R 85300
  have hh' := ceilUp R 85300
  have h₂ : Lo R 2 0 := ⟨by norm_num⟩
  have h₂L := h₂.mul (hL.pow 2)
  have hM := (size_bounds hL hL' hp₁ hp₂ hk hk').2
  obtain ⟨hF, hF', hF''⟩ := F_bounds hc
  have hτ := (selfUp R).pow 2
  have hT : Up R ↑⌊R ^ (2 : ℕ)⌋₊ 3 :=
    ⟨Nat.cast_nonneg _, (Nat.floor_le hτ.nn).trans (hτ.weaken (by decide)).le⟩
  have hkg := ((hk'.mul hk').mul (hk'.pow 2)).mul hD'
  have hkg₀ := (((hk.mul hk).mul (hk.pow 2)).mul hD).pos'
  let a : JacobiSeamData L D p := {
    K := ⌈R ^ (200 : ℤ)⌉₊
    E := ⌈R ^ (200 : ℤ)⌉₊
    G := ⌈R ^ (200 : ℤ)⌉₊
    B := ⌈R ^ (200 : ℤ)⌉₊
    U := ⌈R ^ (1200 : ℤ)⌉₊
    Δ := ⌈R ^ (183600 : ℤ)⌉₊
    lo := ⌈R ^ (81200 : ℤ)⌉₊
    hi := ⌈R ^ (85300 : ℤ)⌉₊
    J := ⌈R ^ (1200 : ℤ)⌉₊
    d₀ := ⌈R ^ (8000 : ℤ)⌉₊
    T := ⌊R ^ (2 : ℕ)⌋₊
    i := Nat.log 2 ⌈R ^ (79380 : ℤ)⌉₊
    j := Nat.log 2 ⌈R ^ (85300 : ℤ)⌉₊
    c := Real.log R
    F := 2 * Real.log R
    τ := R ^ (2 : ℕ)
    hL := hL.natPos
    hD := hD.natPos
    hDL := by exact_mod_cast hD'.toLo (hL.pow 2) (by decide)
    hp := hp
    hodd := hodd
    hpL := by exact_mod_cast (hp₂.pow 2).toLo hL (by decide)
    hK := hk.natPos
    hKp := by exact_mod_cast hk'.toLo hp₁ (by decide)
    hE := hk.natPos
    hG := hk.natPos
    hGL := by exact_mod_cast hk'.toLo hL (by decide)
    hB := hk.natPos
    hU := hU.natPos
    hΔ := by exact_mod_cast (num R 2).toLo hΔ (by decide)
    hJ := hU.natPos
    hd₀ := hd.natPos
    hhi := by exact_mod_cast hh'.toLo h₂L (by decide)
    hGB := by exact_mod_cast ((hk'.mul hk').mul hk').toLo h₂L (by decide)
    hiLog := choose_i hk' hU' hl
    hjLog := le_rfl
    hdi := by exact_mod_cast hd'.toLo (h₂.mul hi) (by decide)
    hj := Nat.pow_log_le_self _ (Nat.ne_of_gt hh.natPos)
    hc := by linarith
    hF := hF
    hτ := one_le_pow₀ (large R).le
    hloExp := by
      rw [Real.exp_log (pos R)]
      exact (hl'.mul (selfUp R)).toLo (hΔ.div hkg hkg₀) (by decide)
    hhiExp := by
      rw [Real.exp_log (pos R)]
      exact (((((num R 2).mul (hL'.pow 2)).div (hp₁.pow 2)).div hD).mul
        (selfUp R)).toLo hh (by decide)
    hdiv := choose_divisors hCτ ht hL'
    hsmall := choose_small hM hU hΔ }
  exact ⟨p, a, hL, hL', hD', hp₁, hp₂, hk, hk', hk, hk', hk, hk', hk, hk', hU, hU', hU, hU',
    hΔ, hΔ', hd, hd', hh', hi, hh'.log hh.natPos (by decide), hT, hτ, expUp hc, hF', hF''⟩

private lemma root_power {x : ℝ} (hx : 0 ≤ x) (n : ℤ) (e : ℝ)
    (he : (1 / 100000 : ℝ) * n = e) :
    (x ^ (1 / 100000 : ℝ)) ^ n = x ^ e := by
  rw [← Real.rpow_mul_intCast hx, he]

/-- Uniform power saving for the lattice estimate at every central dyadic scale.
The bound on the divisor count in the returned data covers every modulus up to
twice the square of the box radius. -/
theorem eventually_lattice_savings {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000)
    {C : ℝ} (hC : 0 < C) :
    ∀ᶠ L : ℕ in atTop, ∀ D : ℕ, (L : ℝ) ^ (99 / 100 : ℝ) ≤ D →
      (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
      ∃ p : ℕ, ∃ a : JacobiSeamData L D p, a.totalCost C ε ≤ (L : ℝ) ^ (3999 / 1000 : ℝ) := by
  obtain ⟨Cτ, hCτ, ht⟩ := divisors_card_le_rpow (by norm_num : (0 : ℝ) < 1 / 1000000)
  let root (n : ℕ) := (n : ℝ) ^ (1 / 100000 : ℝ)
  have hroot : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hroot.eventually (eventually_ge_atTop 1000000),
    hroot.eventually (eventually_ge_atTop C), hroot.eventually (eventually_ge_atTop Cτ),
    (Real.tendsto_log_atTop.comp hroot).eventually (eventually_ge_atTop 1000000)]
    with L hR hC' hCτ' hc
  intro D hD hD'
  let : Scale (root L) := ⟨hR⟩
  have heq : (root L) ^ (100000 : ℤ) = L :=
    (root_power (Nat.cast_nonneg L) _ 1 (by norm_num)).trans (Real.rpow_one _)
  have lo : Lo (root L) ↑D 99000 :=
    ⟨(root_power (Nat.cast_nonneg L) _ _ (by norm_num)).le.trans hD⟩
  have hi : Up (root L) ↑D 101000 :=
    ⟨Nat.cast_nonneg _, hD'.trans_eq (root_power (Nat.cast_nonneg L) _ _ (by norm_num)).symm⟩
  have hC₁ : Up (root L) C 1 := ⟨hC.le, by rw [zpow_one]; exact hC'⟩
  have hC₂ : Up (root L) Cτ 1 := ⟨hCτ.le, by rw [zpow_one]; exact hCτ'⟩
  obtain ⟨p, a, b⟩ := choose_data hC₂ ht hc (L := L) ⟨heq.le⟩ ⟨Nat.cast_nonneg _, heq.ge⟩ lo hi
  exact ⟨p, a, (b.total hC₁ hε hε').le.trans_eq
    (root_power (Nat.cast_nonneg L) _ _ (by norm_num))⟩

private lemma block_budget {A : Finset ℕ} {P : ℝ} (hD' : Up R ↑D 101000)
    (hL' : Up R ↑L 100000) (hL : 1 ≤ L) (hA : ∀ n ∈ A, D ≤ n ∧ n < 2 * D)
    (hP : P ≤ R ^ (399900 : ℤ)) :
    P + 2 * ((boxPrimOdd L).card : ℝ) * A.card ≤ R ^ (399950 : ℤ) := by
  have hcard : A.card ≤ 2 * D := by
    rw [← Finset.card_range (2 * D)]
    exact Finset.card_le_card (fun n hn => Finset.mem_range.mpr (hA n hn).2)
  have hbox : Up R ↑(boxPrimOdd L).card 200001 :=
    ⟨Nat.cast_nonneg _, (card_boxPrimOdd_le hL).trans ((num R 9).mul (hL'.pow 2)).le⟩
  have hca : Up R ↑A.card 101001 := by
    refine ⟨Nat.cast_nonneg _, (Nat.cast_le.mpr hcard).trans ?_⟩
    push_cast
    exact ((num R 2).mul hD').le
  have hpp : Up R (R ^ (399900 : ℤ)) 399900 := ⟨(zpow_pos (pos R) _).le, le_rfl⟩
  exact (add_le_add_left hP _).trans
    ((hpp.add (((num R 2).mul hbox).mul hca)).weaken (by decide)).le

theorem eventually_block_budget :
    ∀ᶠ L : ℕ in atTop, ∀ {D : ℕ} {A : Finset ℕ} {P : ℝ},
      (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) → (∀ n ∈ A, D ≤ n ∧ n < 2 * D) →
      P ≤ (L : ℝ) ^ (3999 / 1000 : ℝ) →
      P + 2 * ((boxPrimOdd L).card : ℝ) * A.card ≤
        (L : ℝ) ^ 4 / (L : ℝ) ^ ((1 : ℝ) / 2000) := by
  let root (n : ℕ) := (n : ℝ) ^ (1 / 100000 : ℝ)
  have hroot : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hroot.eventually (eventually_ge_atTop 1000000), eventually_ge_atTop 1]
    with L hR hL
  intro D A P hD hA hP
  let : Scale (root L) := ⟨hR⟩
  have hL' : Up (root L) ↑L 100000 :=
    ⟨Nat.cast_nonneg _, ((root_power (Nat.cast_nonneg L) _ 1 (by norm_num)).trans
      (Real.rpow_one _)).ge⟩
  have hi : Up (root L) ↑D 101000 :=
    ⟨Nat.cast_nonneg _, hD.trans_eq (root_power (Nat.cast_nonneg L) _ _ (by norm_num)).symm⟩
  have hP' : P ≤ root L ^ (399900 : ℤ) :=
    hP.trans_eq (root_power (Nat.cast_nonneg L) _ _ (by norm_num)).symm
  refine (block_budget hi hL' hL hA hP').trans_eq ?_
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [← Real.rpow_natCast, ← Real.rpow_sub hp]
  exact root_power hp.le _ _ (by norm_num)

end JacobiSeamData

namespace WeightedJacobi

theorem eventually_lattice_block {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ 1 / 1000000) :
    ∀ᶠ L : ℕ in atTop, ∀ {D b : ℕ} {A : Finset ℕ},
    (L : ℝ) ^ (99 / 100 : ℝ) ≤ D → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
    1 ≤ b → (∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
    (∀ n ∈ A, D ≤ n ∧ n < 2 * D) →
    ∃ v : Block L, v.b = b ∧ v.A = A ∧ v.D = D ∧
      v.cost C ε ≤ (L : ℝ) ^ 4 / (L : ℝ) ^ ((1 : ℝ) / 2000) := by
  filter_upwards [JacobiSeamData.eventually_lattice_savings hε hε' hC,
    JacobiSeamData.eventually_block_budget] with L h hbudget
  intro D b A hlo hhi hb hA hdy
  obtain ⟨p, a, hc⟩ := h D hlo hhi
  have hmod : A ⊆ oddSqfDyadicDiv D a.T := by
    intro n hn
    obtain ⟨ho, hs, _⟩ := hA n hn
    obtain ⟨hl, hu⟩ := hdy n hn
    have hD := a.hDL
    have h1 := a.hD.trans hl
    exact Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨h1, by omega,
      (Nat.odd_mul.mp ho).2, (Nat.squarefree_mul_iff.mp hs).2.2⟩, hl,
      (a.hdiv n h1 (by omega)).2⟩
  exact ⟨⟨b, A, D, LineMethod.lattice a, hb, hA, hmod⟩, rfl, rfl, rfl, hbudget hhi hdy hc⟩

/-- The dyadic Jacobi block contribution throughout the central range. -/
theorem eventually_selected_lattice :
    ∀ᶠ L : ℕ in atTop, ∀ {X z₀ H M g D b : ℕ} {A : Finset ℕ} {α : ℕ → ℝ},
    (L : ℝ) ^ (99 / 100 : ℝ) ≤ D → (D : ℝ) ≤ (L : ℝ) ^ (101 / 100 : ℝ) →
    100000 ≤ X → TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L →
    ∀ z : ℝ × ℝ, 1 ≤ b → (∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
    (∀ n ∈ A, D ≤ n ∧ n < 2 * D) →
    |selectedSum X z₀ H M g α z (block b A)| ≤
      z8EvenOdd.card * ((L : ℝ) ^ 4 / (L : ℝ) ^ ((1 : ℝ) / 2000)) / (boxP1 X : ℝ) ^ 2 := by
  have hε : (0 : ℝ) < 1 / 1000000 := by norm_num
  obtain ⟨C, hC, hsum⟩ := selected_block_bound hε
  filter_upwards [eventually_lattice_block hC hε le_rfl] with L h
  intro X z₀ H M g D b A α hlo hhi hX hα hL z hb hA hdy
  obtain ⟨v, hv, hA', _, hc⟩ := h hlo hhi hb hA hdy
  rw [← hv, ← hA']
  exact (hsum hX hα hL z v).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _))

end WeightedJacobi
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Filter MeasureTheory GaussianChen

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi.SmallJacobi

noncomputable section

/- Real rotations and the full horizontal interval. These extend the angular
   estimates of RoughFISpinTypeIIModel and RoughFISpinTypeIIModelMain. -/

def phase (z : ℂ) (k : ℤ) := Complex.exp (Complex.I * k * (Complex.arg z : ℂ))

lemma phase_poly (K : ℕ) (u v : ℝ) {w : GaussianInt} {z : ℂ}
    (hw : w ≠ 0) (hz : z ≠ 0) :
    fejerIntervalPoly K u v (Complex.arg (gToC w * z)) =
      ∑ k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)),
        (fejerIntervalCoeff K u v k * phase z k) * gAngleCharM k w := by
  have hne : gToC w ≠ 0 := by
    intro he
    apply hw
    have hn := norm_gToC_sq w
    rw [he, norm_zero, zero_pow (by norm_num)] at hn
    have hn' : w.norm = 0 := Int.natAbs_eq_zero.mp (by exact_mod_cast hn.symm)
    rw [gnorm_eq] at hn'
    exact Zsqrtd.ext (show w.re = 0 by nlinarith) (show w.im = 0 by nlinarith)
  have hpolar (x : ℂ) (hx : x ≠ 0) (k : ℤ) :
      phase x k = (x / (‖x‖ : ℂ)) ^ k := by
    have hn : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hx).ne'
    rw [show x / (‖x‖ : ℂ) = Complex.exp ((Complex.arg x : ℂ) * Complex.I) by
      rw [div_eq_iff hn]
      exact (Complex.norm_mul_exp_arg_mul_I x).symm.trans (mul_comm _ _),
      ← Complex.exp_int_mul]
    unfold phase
    congr 1
    ring
  unfold fejerIntervalPoly
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [mul_assoc]
  congr 1
  change phase (gToC w * z) k = _
  unfold gAngleCharM angleUnit
  rw [ite_eq_right hw, ite_eq_right hne, hpolar _ (mul_ne_zero hne hz), hpolar _ hz,
    norm_mul, Complex.ofReal_mul, mul_div_mul_comm, mul_zpow, mul_comm]

def upperAngle (X J j : ℕ) (r_sin r_cos : ℝ) : ℝ :=
  min (Real.arcsin (min 1 (((subRight X J j : ℝ) ^ 2) / r_sin)))
    (Real.arccos (min 1 (((2 : ℝ)) / r_cos)))

lemma bin_sandwich {X J j : ℕ} {w : GaussianInt} {z : ℂ} {r_lo r_hi : ℝ}
    (hr_lo : 0 < r_lo) (hr1 : r_lo ≤ ‖gToC w * z‖) (hr2 : ‖gToC w * z‖ ≤ r_hi)
    (hL0 : 1 ≤ subLeft X J j) :
    let θ := Complex.arg (gToC w * z)
    let inBin : Prop :=
      ((2 : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
      reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
      (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
      imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2
    (inBin → binAngleLo X J j r_hi r_lo ≤ θ ∧ θ ≤ upperAngle X J j r_lo r_hi) ∧
    ((binAngleLo X J j r_lo r_hi < θ ∧ θ ≤ upperAngle X J j r_hi r_lo ∧
      (subLeft X J j : ℝ) ^ 2 < r_lo ∧ (2 : ℝ) < r_lo) → inBin) := by
  intro θ inBin
  have hr_pos : 0 < ‖gToC w * z‖ := lt_of_lt_of_le hr_lo hr1
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr_pos hr2
  have hre_eq : reProdR w ((z.re : ℝ), (z.im : ℝ)) = ‖gToC w * z‖ * Real.cos θ := by
    have h1 : (gToC w * z).re = ‖gToC w * z‖ * Real.cos θ := by
      have := Complex.norm_mul_cos_arg (gToC w * z); linarith
    have h2 : (gToC w * z).re = reProdR w ((z.re : ℝ), (z.im : ℝ)) := by
      unfold gToC reProdR; simp
    linarith
  have him_eq : imProdR w ((z.re : ℝ), (z.im : ℝ)) = ‖gToC w * z‖ * Real.sin θ := by
    have h1 : (gToC w * z).im = ‖gToC w * z‖ * Real.sin θ := by
      have := Complex.norm_mul_sin_arg (gToC w * z); linarith
    have h2 : (gToC w * z).im = imProdR w ((z.re : ℝ), (z.im : ℝ)) := by
      unfold gToC imProdR; simp
    linarith
  constructor
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    have hre_pos : 0 < (gToC w * z).re := by
      have : (gToC w * z).re = reProdR w ((z.re : ℝ), (z.im : ℝ)) := by unfold gToC reProdR; simp
      linarith
    have him_pos : 0 < (gToC w * z).im := by
      have : (gToC w * z).im = imProdR w ((z.re : ℝ), (z.im : ℝ)) := by unfold gToC imProdR; simp
      have : (1 : ℝ) ≤ (subLeft X J j : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (subLeft X J j : ℝ) := by exact_mod_cast hL0
        nlinarith
      linarith
    have hθ_lo : 0 < θ := by
      by_contra h; push Not at h
      have hsin_le : Real.sin θ ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le h (Complex.neg_pi_lt_arg (gToC w * z)).le
      have h2 : (gToC w * z).im = ‖gToC w * z‖ * Real.sin θ := by
        have := Complex.norm_mul_sin_arg (gToC w * z); linarith
      nlinarith
    have hθ_hi : θ < Real.pi / 2 := (Complex.arg_lt_pi_div_two_iff.2 (Or.inl hre_pos))
    have hsin_eq : Real.sin θ = imProdR w ((z.re : ℝ), (z.im : ℝ)) / ‖gToC w * z‖ := by
      rw [him_eq, mul_div_cancel_left₀ _ hr_pos.ne']
    have hcos_eq : Real.cos θ = reProdR w ((z.re : ℝ), (z.im : ℝ)) / ‖gToC w * z‖ := by
      rw [hre_eq, mul_div_cancel_left₀ _ hr_pos.ne']
    have hsin_le1 : Real.sin θ ≤ 1 := Real.sin_le_one θ
    have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have harcsin_θ : Real.arcsin (Real.sin θ) = θ := Real.arcsin_sin (by linarith) (by linarith)
    have harccos_θ : Real.arccos (Real.cos θ) = θ := Real.arccos_cos (by linarith) (by linarith)
    constructor
    · refine max_le ?_ ?_
      · rw [← harcsin_θ]; refine Real.arcsin_le_arcsin ((min_le_right _ _).trans ?_)
        rw [hsin_eq]
        exact (div_le_div_of_nonneg_left (by positivity) hr_pos hr2).trans
          (div_le_div_of_nonneg_right hy1.le hr_pos.le)
      · rw [← harccos_θ]; refine Real.arccos_le_arccos (le_min hcos_le1 ?_)
        rw [hcos_eq]
        exact (div_le_div_of_nonneg_right hx2 hr_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hr_lo hr1)
    · refine le_min ?_ ?_
      · rw [← harcsin_θ]; refine Real.arcsin_le_arcsin (le_min hsin_le1 ?_)
        rw [hsin_eq]
        exact (div_le_div_of_nonneg_right hy2 hr_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hr_lo hr1)
      · rw [← harccos_θ]; refine Real.arccos_le_arccos ((min_le_right _ _).trans ?_)
        rw [hcos_eq]
        exact (div_le_div_of_nonneg_left (by positivity) hr_pos hr2).trans
          (div_le_div_of_nonneg_right hx1 hr_pos.le)
  · rintro ⟨hlo, hhi, hL_lt, hK_lt⟩
    have hθ_pos : 0 < θ := lt_of_le_of_lt (le_trans (Real.arcsin_nonneg.2 (by positivity)) (le_max_left _ _)) hlo
    have hθ_lt_pi2 : θ < Real.pi / 2 := by
      have h1 : θ ≤ Real.arccos (min 1 (((2 : ℝ)) / r_lo)) := hhi.trans (min_le_right _ _)
      have hpos : 0 < min 1 (((2 : ℝ)) / r_lo) := lt_min (by norm_num) (by
        positivity)
      have hlt : Real.arccos (min 1 (((2 : ℝ)) / r_lo)) < Real.pi / 2 := by
        rw [Real.arccos_eq_pi_div_two_sub_arcsin]
        have : 0 < Real.arcsin (min 1 (((2 : ℝ)) / r_lo)) := Real.arcsin_pos.2 hpos
        linarith
      linarith
    have h1 := lt_of_le_of_lt (le_max_left _ _) hlo
    have h2 := lt_of_le_of_lt (le_max_right _ _) hlo
    have h3 := hhi.trans (min_le_left _ _)
    have h4 := hhi.trans (min_le_right _ _)
    have hsin_mono : Real.sin (Real.arcsin (min 1 (((subLeft X J j : ℝ) ^ 2) / r_lo))) < Real.sin θ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.arcsin_nonneg.2 (show 0 ≤ min 1 (((subLeft X J j : ℝ) ^ 2) / r_lo) by positivity)]) hθ_lt_pi2.le h1
    rw [Real.sin_arcsin (by linarith [min_le_left (1 : ℝ) (((subLeft X J j : ℝ) ^ 2) / r_lo), show 0 ≤ min (1 : ℝ) (((subLeft X J j : ℝ) ^ 2) / r_lo) by positivity]) (min_le_left _ _),
      min_eq_right ((div_lt_one hr_lo).2 hL_lt).le] at hsin_mono
    have hsin_hi : Real.sin θ ≤ min 1 (((subRight X J j : ℝ) ^ 2) / r_hi) := by
      have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (Real.arcsin_le_pi_div_two _) h3
      rwa [Real.sin_arcsin (by linarith [show 0 ≤ min (1 : ℝ) (((subRight X J j : ℝ) ^ 2) / r_hi) by positivity]) (min_le_left _ _)] at this
    have hcos_hi : Real.cos θ ≤ min 1 ((2 * (boxK X : ℝ)) / r_hi) := by
      have hnn : 0 ≤ min (1 : ℝ) ((2 * (boxK X : ℝ)) / r_hi) := by positivity
      have := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith) h2.le
      rwa [Real.cos_arccos (by linarith) (min_le_left _ _)] at this
    have hcos_lo : min 1 (((2 : ℝ)) / r_lo) ≤ Real.cos θ := by
      have hnn : 0 ≤ min (1 : ℝ) (((2 : ℝ)) / r_lo) := by positivity
      have := Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le (Real.arccos_le_pi _) h4
      rwa [Real.cos_arccos (by linarith) (min_le_left _ _)] at this
    rw [min_eq_right ((div_lt_one hr_lo).2 hK_lt).le] at hcos_lo
    dsimp only [inBin]
    rw [hre_eq, him_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc ((2 : ℝ)) = r_lo * (((2 : ℝ)) / r_lo) := by field_simp [hr_lo.ne']
        _ ≤ ‖gToC w * z‖ * Real.cos θ := mul_le_mul hr1 hcos_lo (by positivity) hr_pos.le
    · calc ‖gToC w * z‖ * Real.cos θ ≤ r_hi * ((2 * (boxK X : ℝ)) / r_hi) :=
            mul_le_mul hr2 (hcos_hi.trans (min_le_right _ _)) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩) hr_hi_pos.le
        _ = 2 * (boxK X : ℝ) := by field_simp [hr_hi_pos.ne']
    · calc (subLeft X J j : ℝ) ^ 2 = r_lo * (((subLeft X J j : ℝ) ^ 2) / r_lo) := by field_simp [hr_lo.ne']
        _ < ‖gToC w * z‖ * Real.sin θ :=
            lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr1 (by positivity))
              (mul_lt_mul_of_pos_left hsin_mono hr_pos)
    · calc ‖gToC w * z‖ * Real.sin θ ≤ r_hi * (((subRight X J j : ℝ) ^ 2) / r_hi) :=
            mul_le_mul hr2 (hsin_hi.trans (min_le_right _ _)) (Real.sin_nonneg_of_nonneg_of_le_pi hθ_pos.le (by linarith)) hr_hi_pos.le
        _ = (subRight X J j : ℝ) ^ 2 := by field_simp [hr_hi_pos.ne']

lemma fejer_ap {M L₁ L₂ K : ℕ} {α : ℕ → ℝ} {d a₀ : GaussianInt} {z : ℂ}
    {u v E_sw : ℝ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hz : z ≠ 0) (huv : |v - u| ≤ 2 * Real.pi)
    (hsw : ∀ k : ℤ, k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)) →
      ‖(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀),
          (α w.norm.natAbs : ℂ) * gAngleCharM k w) -
        (if k = 0 then (((4 / (gPhi d : ℝ)) *
          ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) : ℝ) : ℂ) else 0)‖ ≤ E_sw) :
    |(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀),
          α w.norm.natAbs * (fejerIntervalPoly K u v (Complex.arg (gToC w * z))).re) -
      (((v - u) / (2 * Real.pi)) * ((4 / (gPhi d : ℝ)) *
        ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ)))| ≤
      (2 * (K : ℝ)) * E_sw := by
  set W := (primaryPrimitiveSet M).filter (fun w =>
      L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀)
  set I_K := Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ))
  set MT : ℝ := (4 / (gPhi d : ℝ)) * ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ)
  have hsum_re : (∑ w ∈ W, α w.norm.natAbs * (fejerIntervalPoly K u v (Complex.arg (gToC w * z))).re) =
      (∑ k ∈ I_K, (fejerIntervalCoeff K u v k * phase z k) *
        ∑ w ∈ W, (α w.norm.natAbs : ℂ) * gAngleCharM k w).re := by
    have hswap : (∑ k ∈ I_K, (fejerIntervalCoeff K u v k * phase z k) *
        ∑ w ∈ W, (α w.norm.natAbs : ℂ) * gAngleCharM k w) =
      ∑ w ∈ W, (α w.norm.natAbs : ℂ) * fejerIntervalPoly K u v (Complex.arg (gToC w * z)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hw0 : w ≠ 0 := by
        intro h0; have := (mem_primaryPrimitiveSet_iff.1 (Finset.mem_filter.1 hw).1).1
        rw [h0] at this; simp at this; omega
      rw [phase_poly K u v hw0 hz, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hswap, Complex.re_sum]
    refine Finset.sum_congr rfl fun w _ => by simp [Complex.mul_re]
  have hmain_eq : (((v - u) / (2 * Real.pi)) * MT) =
      (∑ k ∈ I_K, (fejerIntervalCoeff K u v k * phase z k) *
        (if k = 0 then (MT : ℂ) else 0)).re := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · have hc0 : fejerIntervalCoeff K u v 0 = (((v - u) / (2 * Real.pi) : ℝ) : ℂ) := by
        unfold fejerIntervalCoeff; simp
      have hg0 : phase z 0 = 1 := by simp [phase]
      rw [ite_eq_left rfl, hc0, hg0, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    · intro k _ hk0; rw [ite_eq_right hk0, mul_zero]
    · intro h0; exfalso; exact h0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  rw [hsum_re, hmain_eq, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ I_K,
      ‖(fejerIntervalCoeff K u v k * phase z k) *
          (∑ w ∈ W, (α w.norm.natAbs : ℂ) * gAngleCharM k w) -
        (fejerIntervalCoeff K u v k * phase z k) *
          (if k = 0 then (MT : ℂ) else 0)‖ ≤ E_sw := fun k hk => by
    rw [← mul_sub, norm_mul, norm_mul]
    have hc_le : ‖fejerIntervalCoeff K u v k‖ ≤ 1 := by
      by_cases hk0 : k = 0
      · subst hk0; unfold fejerIntervalCoeff; rw [ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs,
          abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        exact (div_le_one (by positivity)).2 huv
      · exact norm_fejerIntervalCoeff_le hK u v hk hk0
    have hg_le : ‖phase z k‖ ≤ 1 := by
      simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    have hprod1 : ‖fejerIntervalCoeff K u v k‖ * ‖phase z k‖ ≤ 1 :=
      (mul_le_mul hc_le hg_le (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
    exact (mul_le_mul hprod1 (hsw k hk) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (I_K.card : ℝ) ≤ 2 * (K : ℝ) := by
    have hnat : I_K.card ≤ 2 * K := by dsimp [I_K]; rw [Int.card_Icc]; omega
    exact_mod_cast hnat
  have hE_nn : 0 ≤ E_sw := (norm_nonneg _).trans (hsw 0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  exact mul_le_mul_of_nonneg_right hcard hE_nn

private lemma min_one_div_sub_le {c r₁ r₂ : ℝ} (hc : 0 ≤ c) (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) :
    min 1 (c / r₁) - min 1 (c / r₂) ≤ 1 - r₁ / r₂ := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  by_cases h1 : c / r₁ ≤ 1
  · have h2 : c / r₂ ≤ 1 := (div_le_div_of_nonneg_left hc hr₁ h12).trans h1
    rw [min_eq_right h1, min_eq_right h2]
    have hid : c / r₁ - c / r₂ = (c / r₁) * (1 - r₁ / r₂) := by field_simp [hr₁.ne', hr₂.ne']
    rw [hid]
    exact (mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 ((div_le_one hr₂).2 h12))).trans_eq (one_mul _)
  · push Not at h1
    rw [min_eq_left h1.le]
    by_cases h2 : c / r₂ ≤ 1
    · rw [min_eq_right h2]
      have hge : r₁ / r₂ ≤ c / r₂ := by
        rw [div_le_div_iff_of_pos_right hr₂]; linarith [(one_lt_div hr₁).1 h1]
      linarith
    · push Not at h2
      rw [min_eq_left h2.le, sub_self]
      exact sub_nonneg.2 ((div_le_one hr₂).2 h12)

lemma angle_bounds {X J j : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    0 ≤ binAngleLo X J j r₁ r₂ ∧ binAngleLo X J j r₁ r₂ ≤ Real.pi / 2 ∧
      0 ≤ upperAngle X J j r₁ r₂ ∧ upperAngle X J j r₁ r₂ ≤ Real.pi / 2 := by
  have ha_ge : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.arcsin (min 1 x) := fun x hx =>
    Real.arcsin_nonneg.2 (le_min zero_le_one hx)
  have hc_le : ∀ x : ℝ, 0 ≤ x → Real.arccos (min 1 x) ≤ Real.pi / 2 := fun x hx => by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    linarith [Real.arcsin_nonneg.2 (le_min zero_le_one hx)]
  unfold binAngleLo upperAngle
  refine ⟨le_trans (Real.arccos_nonneg _) (le_max_right _ _),
    max_le (Real.arcsin_le_pi_div_two _) (hc_le _ (by positivity)),
    le_min (ha_ge _ (by positivity)) (Real.arccos_nonneg _),
    le_trans (min_le_left _ _) (Real.arcsin_le_pi_div_two _)⟩

lemma angle_lipschitz {X J j : ℕ} {r_lo r_hi : ℝ} (hr_lo : 0 < r_lo) (hle : r_lo ≤ r_hi) :
    binAngleLo X J j r_hi r_lo ≤ binAngleLo X J j r_lo r_hi ∧
      binAngleLo X J j r_lo r_hi - binAngleLo X J j r_hi r_lo ≤ 3 * Real.sqrt (1 - r_lo / r_hi) ∧
      upperAngle X J j r_hi r_lo ≤ upperAngle X J j r_lo r_hi ∧
      upperAngle X J j r_lo r_hi - upperAngle X J j r_hi r_lo ≤ 3 * Real.sqrt (1 - r_lo / r_hi) := by
  have hr_hi : 0 < r_hi := lt_of_lt_of_le hr_lo hle
  have hsin_step : ∀ c : ℝ, 0 ≤ c →
      Real.arcsin (min 1 (c / r_hi)) ≤ Real.arcsin (min 1 (c / r_lo)) ∧
      Real.arcsin (min 1 (c / r_lo)) - Real.arcsin (min 1 (c / r_hi)) ≤ 3 * Real.sqrt (1 - r_lo / r_hi) := by
    intro c hc
    have h1 : min (1 : ℝ) (c / r_hi) ≤ min 1 (c / r_lo) :=
      min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr_lo hle)
    refine ⟨Real.arcsin_le_arcsin h1, ?_⟩
    exact (arcsin_sub_le_three_sqrt (le_min zero_le_one (div_nonneg hc hr_hi.le)) h1 (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_one_div_sub_le hc hr_lo hle)) (by norm_num))
  have hcos_step : ∀ c : ℝ, 0 ≤ c →
      Real.arccos (min 1 (c / r_lo)) ≤ Real.arccos (min 1 (c / r_hi)) ∧
      Real.arccos (min 1 (c / r_hi)) - Real.arccos (min 1 (c / r_lo)) ≤ 3 * Real.sqrt (1 - r_lo / r_hi) := by
    intro c hc
    have h1 : min (1 : ℝ) (c / r_hi) ≤ min 1 (c / r_lo) :=
      min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr_lo hle)
    refine ⟨Real.arccos_le_arccos h1, ?_⟩
    exact (arccos_sub_le_three_sqrt (le_min zero_le_one (div_nonneg hc hr_hi.le)) h1 (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (min_one_div_sub_le hc hr_lo hle)) (by norm_num))
  obtain ⟨ha1, ha2⟩ := hsin_step ((subLeft X J j : ℝ) ^ 2) (by positivity)
  obtain ⟨hc1, hc2⟩ := hcos_step (2 * (boxK X : ℝ)) (by positivity)
  obtain ⟨hb1, hb2⟩ := hsin_step ((subRight X J j : ℝ) ^ 2) (by positivity)
  obtain ⟨hd1, hd2⟩ := hcos_step ((2 : ℝ)) (by positivity)
  unfold binAngleLo upperAngle
  refine ⟨max_le_max ha1 hc1, ?_, min_le_min hb1 hd1, ?_⟩
  · have : max (Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / r_lo))) (Real.arccos (min 1 (2 * (boxK X : ℝ) / r_hi))) ≤
        max (Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / r_hi))) (Real.arccos (min 1 (2 * (boxK X : ℝ) / r_lo))) +
          3 * Real.sqrt (1 - r_lo / r_hi) := max_le
      (by linarith [le_max_left (Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / r_hi))) (Real.arccos (min 1 (2 * (boxK X : ℝ) / r_lo)))])
      (by linarith [le_max_right (Real.arcsin (min 1 ((subLeft X J j : ℝ) ^ 2 / r_hi))) (Real.arccos (min 1 (2 * (boxK X : ℝ) / r_lo)))])
    linarith
  · have hmin : min (Real.arcsin (min 1 ((subRight X J j : ℝ) ^ 2 / r_lo))) (Real.arccos (min 1 ((2 : ℝ) / r_hi))) ≤
        min (Real.arcsin (min 1 ((subRight X J j : ℝ) ^ 2 / r_hi))) (Real.arccos (min 1 ((2 : ℝ) / r_lo))) +
          3 * Real.sqrt (1 - r_lo / r_hi) := by
      rcases min_cases (Real.arcsin (min 1 ((subRight X J j : ℝ) ^ 2 / r_hi)))
        (Real.arccos (min 1 ((2 : ℝ) / r_lo))) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact (min_le_left _ _).trans (by linarith [hb2])
      · rw [hm]; exact (min_le_right _ _).trans (by linarith [hd2])
    linarith

lemma angle_mid {X J j : ℕ} {r_lo r r_hi : ℝ} (hr_lo : 0 < r_lo) (h1 : r_lo ≤ r) (h2 : r ≤ r_hi) :
    binAngleLo X J j r_hi r_lo ≤ binAngleLo X J j r r ∧
      binAngleLo X J j r r ≤ binAngleLo X J j r_lo r_hi ∧
      upperAngle X J j r_hi r_lo ≤ upperAngle X J j r r ∧
      upperAngle X J j r r ≤ upperAngle X J j r_lo r_hi := by
  have hr : 0 < r := lt_of_lt_of_le hr_lo h1
  unfold binAngleLo upperAngle
  have hs1 : ∀ c : ℝ, 0 ≤ c → Real.arcsin (min 1 (c / r_hi)) ≤ Real.arcsin (min 1 (c / r)) :=
    fun c hc => Real.arcsin_le_arcsin (min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr h2))
  have hs2 : ∀ c : ℝ, 0 ≤ c → Real.arcsin (min 1 (c / r)) ≤ Real.arcsin (min 1 (c / r_lo)) :=
    fun c hc => Real.arcsin_le_arcsin (min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr_lo h1))
  have hc1 : ∀ c : ℝ, 0 ≤ c → Real.arccos (min 1 (c / r_lo)) ≤ Real.arccos (min 1 (c / r)) :=
    fun c hc => Real.arccos_le_arccos (min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr_lo h1))
  have hc2 : ∀ c : ℝ, 0 ≤ c → Real.arccos (min 1 (c / r)) ≤ Real.arccos (min 1 (c / r_hi)) :=
    fun c hc => Real.arccos_le_arccos (min_le_min_left (1 : ℝ) (div_le_div_of_nonneg_left hc hr h2))
  exact ⟨max_le_max (hs1 _ (by positivity)) (hc1 _ (by positivity)),
    max_le_max (hs2 _ (by positivity)) (hc2 _ (by positivity)),
    min_le_min (hs1 _ (by positivity)) (hc1 _ (by positivity)),
    min_le_min (hs2 _ (by positivity)) (hc2 _ (by positivity))⟩

set_option maxHeartbeats 1400000 in
lemma bin_ap {X J j M L₁ L₂ K : ℕ} {α : ℕ → ℝ} {d a₀ : GaussianInt} {z : ℂ}
    {δ_ang E_sw : ℝ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hL1 : 1 ≤ L₁) (hL12 : L₁ ≤ L₂)
    (hL0 : 1 ≤ subLeft X J j)
    (hz : z ≠ 0)
    (hα_nn : ∀ n, 0 ≤ α n)
    (hδ : 0 < δ_ang) (hδ_le : δ_ang ≤ Real.pi / 4)
    (hsw : ∀ k : ℤ, k ∈ Finset.Icc (-(K - 1 : ℤ)) ((K - 1 : ℤ)) →
      ‖(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀),
          (α w.norm.natAbs : ℂ) * gAngleCharM k w) -
        (if k = 0 then (((4 / (gPhi d : ℝ)) *
          ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) : ℝ) : ℂ) else 0)‖ ≤ E_sw) :
    let W := (primaryPrimitiveSet M).filter (fun w =>
        L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀)
    let m := ‖z‖ ^ 2
    let r_lo := Real.sqrt ((L₁ : ℝ) * (m : ℝ))
    let r_hi := Real.sqrt ((L₂ : ℝ) * (m : ℝ))
    let S_rho := ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ)
    |(∑ w ∈ W, if ((2 : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
          reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
          (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
          imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0) -
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) *
        ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) *
          max 0 (upperAngle X J j (Real.sqrt ((n : ℝ) * m)) (Real.sqrt ((n : ℝ) * m)) -
            binAngleLo X J j (Real.sqrt ((n : ℝ) * m)) (Real.sqrt ((n : ℝ) * m)))| ≤
      (4 / (gPhi d : ℝ)) * S_rho *
        ((6 * Real.sqrt (1 - r_lo / r_hi) + 2 * δ_ang) / (2 * Real.pi) +
          Real.pi ^ 2 / ((K : ℝ) * δ_ang ^ 2)) +
      (2 * (K : ℝ) + Real.pi ^ 2 / ((K : ℝ) * δ_ang ^ 2)) * E_sw := by
  dsimp only
  set W := (primaryPrimitiveSet M).filter (fun w =>
      L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a₀)
  set m := ‖z‖ ^ 2
  set r_lo := Real.sqrt ((L₁ : ℝ) * (m : ℝ))
  set r_hi := Real.sqrt ((L₂ : ℝ) * (m : ℝ))
  set S_rho := ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ)
  have hr_lo_pos : 0 < r_lo := Real.sqrt_pos.2 (mul_pos (by exact_mod_cast hL1) (pow_pos (norm_pos_iff.mpr hz) 2))
  have hr_le : r_lo ≤ r_hi := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast hL12) (sq_nonneg _))
  have hr_hi_pos : 0 < r_hi := lt_of_lt_of_le hr_lo_pos hr_le
  have hS_rho_nn : 0 ≤ S_rho := Finset.sum_nonneg fun n _ => mul_nonneg (hα_nn n) (Nat.cast_nonneg _)
  have hE_nn : 0 ≤ E_sw := (norm_nonneg _).trans (hsw 0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
  have hpi := Real.pi_pos
  have hsum_α_le : (∑ w ∈ W, α w.norm.natAbs) ≤ (4 / (gPhi d : ℝ)) * S_rho + E_sw := by
    have h0 := hsw 0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hrew : (∑ w ∈ W, (α w.norm.natAbs : ℂ) * gAngleCharM 0 w) = ((∑ w ∈ W, α w.norm.natAbs : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun w hw => ?_
      have hw0 : w ≠ 0 := by
        intro h0; have := (mem_primaryPrimitiveSet_iff.1 (Finset.mem_filter.1 hw).1).1
        rw [h0] at this; simp at this; omega
      unfold gAngleCharM; rw [ite_eq_right hw0]; simp
    rw [hrew, ite_eq_left rfl, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h0
    linarith [(abs_le.1 h0).2]
  set a_out := binAngleLo X J j r_hi r_lo
  set b_out := upperAngle X J j r_lo r_hi
  set a_in := binAngleLo X J j r_lo r_hi
  set b_in := upperAngle X J j r_hi r_lo
  have hnorm_wz : ∀ w ∈ W, r_lo ≤ ‖gToC w * z‖ ∧ ‖gToC w * z‖ ≤ r_hi := fun w hw => by
    rcases (Finset.mem_filter.1 hw).2 with ⟨h1, h2, _⟩
    have hsq : ‖gToC w * z‖ ^ 2 = ((w.norm.natAbs : ℝ) * (m : ℝ)) := by
      rw [norm_mul, mul_pow, norm_gToC_sq]; rfl
    have hrt : ‖gToC w * z‖ = Real.sqrt ((w.norm.natAbs : ℝ) * (m : ℝ)) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hrt]
    exact ⟨Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (sq_nonneg _)),
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (sq_nonneg _))⟩
  obtain ⟨hlo_le, hlo_lip, hhi_le, hhi_lip⟩ := angle_lipschitz (X := X) (J := J) (j := j) hr_lo_pos hr_le
  have hprof_lo : max 0 (b_in - a_in) * S_rho ≤
      ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) *
        max 0 (upperAngle X J j (Real.sqrt ((n : ℝ) * m)) (Real.sqrt ((n : ℝ) * m)) -
          binAngleLo X J j (Real.sqrt ((n : ℝ) * m)) (Real.sqrt ((n : ℝ) * m))) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_Icc.1 hn with ⟨h1, h2⟩
    have hr1 : r_lo ≤ Real.sqrt ((n : ℝ) * m) := by
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (sq_nonneg _))
    have hr2 : Real.sqrt ((n : ℝ) * m) ≤ r_hi := by
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (sq_nonneg _))
    obtain ⟨_, hlo2, hhi1, _⟩ := angle_mid (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2
    rw [mul_comm (max 0 (b_in - a_in))]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (mul_nonneg (hα_nn n) (Nat.cast_nonneg _))
  have hprof_hi : (∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) *
        max 0 (upperAngle X J j (Real.sqrt ((n : ℝ) * m)) (Real.sqrt ((n : ℝ) * m)) -
          binAngleLo X J j (Real.sqrt ((n : ℝ) * m)) (Real.sqrt ((n : ℝ) * m)))) ≤
      max 0 (b_out - a_out) * S_rho := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_Icc.1 hn with ⟨h1, h2⟩
    have hr1 : r_lo ≤ Real.sqrt ((n : ℝ) * m) := by
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (sq_nonneg _))
    have hr2 : Real.sqrt ((n : ℝ) * m) ≤ r_hi := by
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (sq_nonneg _))
    obtain ⟨hlo1, _, _, hhi2⟩ := angle_mid (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2
    rw [mul_comm (max 0 (b_out - a_out))]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (mul_nonneg (hα_nn n) (Nat.cast_nonneg _))
  have hgap_max : max 0 (b_out - a_out) - max 0 (b_in - a_in) ≤ 6 * Real.sqrt (1 - r_lo / r_hi) := by
    have hnn : 0 ≤ 6 * Real.sqrt (1 - r_lo / r_hi) := by positivity
    have h1 : max 0 (b_out - a_out) ≤ max 0 (b_in - a_in) + 6 * Real.sqrt (1 - r_lo / r_hi) :=
      max_le (by linarith [le_max_left (0 : ℝ) (b_in - a_in)])
        (by linarith [le_max_right (0 : ℝ) (b_in - a_in)])
    linarith
  set S_ind := ∑ w ∈ W, if ((2 : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
        reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
        (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
        imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0
  set T_ker := Real.pi ^ 2 / ((K : ℝ) * δ_ang ^ 2)
  have hTker_nn : 0 ≤ T_ker := by positivity
  have hS_upper : S_ind ≤
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) + 2 * δ_ang) * S_rho +
      T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) + 2 * (K : ℝ) * E_sw := by
    by_cases hab : a_out ≤ b_out
    · have ha0 : 0 ≤ a_out := (angle_bounds hr_hi_pos hr_lo_pos).1
      have hb_pi : b_out ≤ Real.pi / 2 := (angle_bounds hr_lo_pos hr_hi_pos).2.2.2
      have hfs := (fejerIntervalPoly_sandwich hK ha0 hab hb_pi hδ hδ_le).1
      have hpt : S_ind ≤ (∑ w ∈ W, α w.norm.natAbs *
            (fejerIntervalPoly K (a_out - δ_ang) (b_out + δ_ang) (Complex.arg (gToC w * z))).re) +
          T_ker * (∑ w ∈ W, α w.norm.natAbs) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hr1, hr2⟩ := hnorm_wz w hw
        have hsand := (bin_sandwich (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2 hL0).1
        have harg := hfs (Complex.arg (gToC w * z)) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
        split_ifs with hin
        · rw [ite_eq_left (hsand hin)] at harg
          linarith [mul_le_mul_of_nonneg_left harg (hα_nn w.norm.natAbs)]
        · have h0 : (0 : ℝ) ≤ if a_out ≤ Complex.arg (gToC w * z) ∧ Complex.arg (gToC w * z) ≤ b_out then 1 else 0 := by
            split_ifs <;> norm_num
          linarith [mul_nonneg (hα_nn w.norm.natAbs) (show 0 ≤ (fejerIntervalPoly K (a_out - δ_ang) (b_out + δ_ang) (Complex.arg (gToC w * z))).re + T_ker by linarith)]
      have huv : |(b_out + δ_ang) - (a_out - δ_ang)| ≤ 2 * Real.pi := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hsw_up := (abs_le.1 (fejer_ap hK hM hz huv hsw)).2
      have hmax_eq : b_out + δ_ang - (a_out - δ_ang) = max 0 (b_out - a_out) + 2 * δ_ang := by
        rw [max_eq_right (sub_nonneg.2 hab)]; ring
      have hrew : ((b_out + δ_ang - (a_out - δ_ang)) / (2 * Real.pi)) * ((4 / (gPhi d : ℝ)) * S_rho) =
          ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) + 2 * δ_ang) * S_rho := by
        rw [hmax_eq]; ring
      linarith [mul_le_mul_of_nonneg_left hsum_α_le hTker_nn]
    · push Not at hab
      have hS0 : S_ind = 0 := Finset.sum_eq_zero fun w hw => ite_eq_right fun hin => by
        obtain ⟨hr1, hr2⟩ := hnorm_wz w hw
        linarith [(bin_sandwich (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2 hL0).1 hin]
      rw [hS0]
      have hnn1 : 0 ≤ ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) + 2 * δ_ang) * S_rho :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith [le_max_left (0 : ℝ) (b_out - a_out)])) hS_rho_nn
      linarith [show 0 ≤ T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) by positivity,
        show 0 ≤ 2 * (K : ℝ) * E_sw by positivity]
  have hS_lower : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) - 2 * δ_ang) * S_rho -
      T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) - 2 * (K : ℝ) * E_sw ≤ S_ind := by
    by_cases hab : a_in + 2 * δ_ang < b_in
    · have ha_lt_b : a_in < b_in := by linarith
      have ha0 : 0 ≤ a_in := (angle_bounds hr_lo_pos hr_hi_pos).1
      have hb_pi : b_in ≤ Real.pi / 2 := (angle_bounds hr_hi_pos hr_lo_pos).2.2.2
      have hL2_lt : (subLeft X J j : ℝ) ^ 2 < r_lo := by
        by_contra hge; push Not at hge
        have ha_eq : Real.arcsin (min 1 (((subLeft X J j : ℝ) ^ 2) / r_lo)) = Real.pi / 2 := by
          rw [min_eq_left ((one_le_div hr_lo_pos).2 hge), Real.arcsin_one]
        have ha_ge : Real.pi / 2 ≤ a_in := by
          dsimp [a_in]; unfold binAngleLo; rw [← ha_eq]; exact le_max_left _ _
        linarith
      have hK2_lt : (2 : ℝ) < r_lo := by
        by_contra hge; push Not at hge
        have hb_eq : Real.arccos (min 1 (((2 : ℝ)) / r_lo)) = 0 := by
          rw [min_eq_left ((one_le_div hr_lo_pos).2 hge), Real.arccos_one]
        have hb_le0 : b_in ≤ 0 := by
          dsimp [b_in]; unfold upperAngle; rw [← hb_eq]; exact min_le_right _ _
        linarith
      have hfs := (fejerIntervalPoly_sandwich hK ha0 ha_lt_b.le hb_pi hδ hδ_le).2 (by linarith)
      have hpt : (∑ w ∈ W, α w.norm.natAbs *
            (fejerIntervalPoly K (a_in + δ_ang) (b_in - δ_ang) (Complex.arg (gToC w * z))).re) -
          T_ker * (∑ w ∈ W, α w.norm.natAbs) ≤ S_ind := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun w hw => ?_
        obtain ⟨hr1, hr2⟩ := hnorm_wz w hw
        have hsand := (bin_sandwich (X := X) (J := J) (j := j) hr_lo_pos hr1 hr2 hL0).2
        set θ := Complex.arg (gToC w * z)
        by_cases hgt : a_in < θ ∧ θ ≤ b_in
        · rw [ite_eq_left (hsand ⟨hgt.1, hgt.2, hL2_lt, hK2_lt⟩)]
          have harg := hfs θ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
          rw [ite_eq_left ⟨hgt.1.le, hgt.2⟩] at harg
          linarith [mul_le_mul_of_nonneg_left harg (hα_nn w.norm.natAbs)]
        · have hle_ker : (fejerIntervalPoly K (a_in + δ_ang) (b_in - δ_ang) θ).re ≤ T_ker := by
            by_cases heq : θ = a_in
            · rw [fejerIntervalPoly_eq_integral hK, Complex.ofReal_re]
              have hbd : ∀ t ∈ Set.Icc (a_in + δ_ang) (b_in - δ_ang), fejerKernel2Pi K (θ - t) ≤ T_ker := fun t ht => by
                refine fejerKernel2Pi_le_of_dist hK hδ (by linarith) fun n => ?_
                have hsub_hi : θ - t ≤ -δ_ang := by linarith [ht.1]
                have hsub_lo : -(Real.pi / 2) ≤ θ - t := by linarith [ht.2]
                by_cases hn0 : n = 0
                · subst hn0; simp; rw [abs_of_neg (by linarith)]; linarith
                · by_cases hpos : 1 ≤ n
                  · have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
                    have hng : θ - t - 2 * Real.pi * (n : ℝ) < 0 := by nlinarith [hpi, hsub_hi, hnr, hδ]
                    rw [abs_of_neg hng]; nlinarith [hpi, hsub_hi, hnr, hδ]
                  · have hnr : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
                    have hnn : 0 ≤ θ - t - 2 * Real.pi * (n : ℝ) := by nlinarith [hpi, hsub_lo, hnr]
                    rw [abs_of_nonneg hnn]; nlinarith [hpi, hsub_lo, hnr, hδ_le]
              have hint : ∫ t in (a_in + δ_ang)..(b_in - δ_ang), fejerKernel2Pi K (θ - t) ≤
                  ∫ _t in (a_in + δ_ang)..(b_in - δ_ang), T_ker := by
                refine intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const hbd
                exact (show Continuous (fun t : ℝ => fejerKernel2Pi K (θ - t)) by unfold fejerKernel2Pi; fun_prop).intervalIntegrable (μ := MeasureTheory.volume) _ _
              rw [intervalIntegral.integral_const, smul_eq_mul] at hint
              calc (1 / (2 * Real.pi)) * ∫ t in (a_in + δ_ang)..(b_in - δ_ang), fejerKernel2Pi K (θ - t)
                  ≤ (1 / (2 * Real.pi)) * (((b_in - δ_ang) - (a_in + δ_ang)) * T_ker) :=
                    mul_le_mul_of_nonneg_left hint (by positivity)
                _ ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * T_ker) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hTker_nn) (by positivity)
                _ = T_ker := by field_simp [hpi.ne']
            · have hnot : ¬ (a_in ≤ θ ∧ θ ≤ b_in) := fun h => hgt ⟨lt_of_le_of_ne h.1 (Ne.symm heq), h.2⟩
              have harg := hfs θ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
              rw [ite_eq_right hnot] at harg; linarith
          have h0 : (0 : ℝ) ≤ if ((2 : ℝ)) ≤ reProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              reProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (2 * (boxK X : ℝ)) ∧
              (subLeft X J j : ℝ) ^ 2 < imProdR w ((z.re : ℝ), (z.im : ℝ)) ∧
              imProdR w ((z.re : ℝ), (z.im : ℝ)) ≤ (subRight X J j : ℝ) ^ 2 then α w.norm.natAbs else 0 := by
            split_ifs; exact hα_nn _; exact le_rfl
          linarith [mul_le_mul_of_nonneg_left hle_ker (hα_nn w.norm.natAbs)]
      have huv : |(b_in - δ_ang) - (a_in + δ_ang)| ≤ 2 * Real.pi := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hsw_lo := (abs_le.1 (fejer_ap hK hM hz huv hsw)).1
      have hmax_eq : b_in - δ_ang - (a_in + δ_ang) = max 0 (b_in - a_in) - 2 * δ_ang := by
        rw [max_eq_right (sub_nonneg.2 ha_lt_b.le)]; ring
      have hrew : ((b_in - δ_ang - (a_in + δ_ang)) / (2 * Real.pi)) * ((4 / (gPhi d : ℝ)) * S_rho) =
          ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) - 2 * δ_ang) * S_rho := by
        rw [hmax_eq]; ring
      linarith [mul_le_mul_of_nonneg_left hsum_α_le hTker_nn]
    · push Not at hab
      have hS_nn : 0 ≤ S_ind := Finset.sum_nonneg fun w _ => by split_ifs; exact hα_nn _; exact le_rfl
      have hnp : max 0 (b_in - a_in) - 2 * δ_ang ≤ 0 := by linarith [max_le (by linarith : (0 : ℝ) ≤ 2 * δ_ang) (by linarith : b_in - a_in ≤ 2 * δ_ang)]
      have h1 : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) - 2 * δ_ang) * S_rho ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnp) hS_rho_nn
      linarith [show 0 ≤ T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) by positivity,
        show 0 ≤ 2 * (K : ℝ) * E_sw by positivity]
  rw [abs_le]
  have h4p_nn : 0 ≤ (4 / (gPhi d : ℝ)) / (2 * Real.pi) := by positivity
  have hmain_lo := mul_le_mul_of_nonneg_left hprof_lo h4p_nn
  have hmain_hi := mul_le_mul_of_nonneg_left hprof_hi h4p_nn
  have hgap_mul : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) * S_rho ≤
      (4 / (gPhi d : ℝ)) * S_rho * (6 * Real.sqrt (1 - r_lo / r_hi) / (2 * Real.pi)) := by
    rw [show ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) * S_rho =
        ((4 / (gPhi d : ℝ)) * S_rho / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) by ring,
      show (4 / (gPhi d : ℝ)) * S_rho * (6 * Real.sqrt (1 - r_lo / r_hi) / (2 * Real.pi)) =
        ((4 / (gPhi d : ℝ)) * S_rho / (2 * Real.pi)) * (6 * Real.sqrt (1 - r_lo / r_hi)) by ring]
    exact mul_le_mul_of_nonneg_left hgap_max (by positivity)
  have hrew_rhs : (4 / (gPhi d : ℝ)) * S_rho *
        ((6 * Real.sqrt (1 - r_lo / r_hi) + 2 * δ_ang) / (2 * Real.pi) + T_ker) +
        (2 * (K : ℝ) + T_ker) * E_sw =
      (4 / (gPhi d : ℝ)) * S_rho * (6 * Real.sqrt (1 - r_lo / r_hi) / (2 * Real.pi)) +
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (2 * δ_ang) * S_rho +
      T_ker * ((4 / (gPhi d : ℝ)) * S_rho + E_sw) + 2 * (K : ℝ) * E_sw := by ring
  have hrew_up : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) + 2 * δ_ang) * S_rho -
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) * S_rho) =
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) * S_rho +
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (2 * δ_ang) * S_rho := by ring
  have hrew_lo : ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) * S_rho) -
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_in - a_in) - 2 * δ_ang) * S_rho =
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (max 0 (b_out - a_out) - max 0 (b_in - a_in)) * S_rho +
      ((4 / (gPhi d : ℝ)) / (2 * Real.pi)) * (2 * δ_ang) * S_rho := by ring
  constructor <;> linarith only [hS_upper, hS_lower, hmain_lo, hmain_hi, hgap_mul, hrew_rhs, hrew_up, hrew_lo]

private lemma sum_rhoCM_Icc_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc M (2 * M), (rhoCM d : ℝ) ≤ 14000 * (M : ℝ) := by
  have h1 : ∑ d ∈ Finset.Icc M (2 * M), (rhoCM d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 (2 * M), (rhoCM d : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_Icc.2 ⟨hM.trans (Finset.mem_Icc.1 hn).1, (Finset.mem_Icc.1 hn).2⟩)
      fun _ _ _ => Nat.cast_nonneg _
  have ha := (abs_le.1 (sum_rhoCM_asymptotic (Y := 2 * M) (by omega))).2
  have hC2 := C2Const_bounds.2
  have h34 : ((2 * M : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ ((2 * M : ℕ) : ℝ) := by
    conv_rhs => rw [← Real.rpow_one ((2 * M : ℕ) : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ 2 * M)) (by norm_num)
  have hcast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  rw [hcast] at ha h34; nlinarith [Nat.cast_nonneg (α := ℝ) M]

lemma nonresidue {d : ℕ} (hd : 2 ≤ d) (ho : Odd d) (hs : Squarefree d) :
    ∃ a : ℕ, jacobiSym a d = -1 := by
  have h := sum_jacobi_eExp_eq_mul_gaussSum (by omega : 1 ≤ d) ho hs 0
  simp only [zero_mul, Int.cast_zero, zero_div, eExp_zero, mul_one,
    jacobiSym.zero_left hd, Int.cast_zero] at h
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.intCast_re, Complex.zero_re] at hr
  by_contra! hn
  have hp : 0 < ∑ x ∈ Finset.range d, (jacobiSym x d : ℝ) := by
    refine Finset.sum_pos' (fun x _ => ?_) ⟨1, Finset.mem_range.mpr hd, by simp⟩
    rcases jacobiSym.trichotomy x d with e | e | e <;> first | exact (hn x e).elim | rw [e]; norm_num
  exact hp.ne' hr

lemma lift_unit {d g : ℕ} (hd : 2 ≤ d) (ho : Odd d) (hs : Squarefree d) (hg : 1 ≤ g) :
    ∃ u : ℕ, u.Coprime (8 * g * d) ∧ (8 : ℤ) ∣ (u : ℤ) - 1 ∧ jacobiSym u d = -1 := by
  obtain ⟨a,ha⟩ := nonresidue hd ho hs
  have hc : Nat.Coprime a d := by
    simpa using (coprime_of_jacobiSym_ne_zero (by omega : 1 ≤ d)
      (show jacobiSym a d ≠ 0 by rw [ha]; norm_num)).symm
  have hgo : Nat.Coprime 8 d := (Nat.coprime_two_left.mpr ho).pow_left 3
  obtain ⟨c,h8,hcd⟩ := Nat.chineseRemainder hgo 1 a
  have hcu : Nat.Coprime c (8 * d) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨by rw [Nat.Coprime, h8.gcd_eq]; simp, hcd.gcd_eq.trans hc⟩
  let : NeZero (8 * g * d) := ⟨by positivity⟩
  have hdiv : 8 * d ∣ 8 * g * d := mul_dvd_mul (dvd_mul_right _ _) dvd_rfl
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective hdiv (ZMod.unitOfCoprime c hcu)
  let u := v.val.val
  have hu : u ≡ c [MOD 8 * d] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have h := congrArg Units.val hv
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.coe_unitOfCoprime] at h
    exact h
  have hu8 := (hu.of_dvd (dvd_mul_right 8 d)).trans h8
  have hud := (hu.of_dvd (dvd_mul_left d 8)).trans hcd
  refine ⟨u, ZMod.val_coe_unit_coprime v, ?_, ?_⟩
  · exact Int.ModEq.dvd (by exact_mod_cast (Int.natCast_modEq_iff.mpr hu8.symm))
  · rw [jacobiSym.mod_left, show (u : ℤ) % d = (a : ℤ) % d from
      Int.natCast_modEq_iff.mpr hud, ← jacobiSym.mod_left, ha]

def linear (x y : GaussianInt) : ℤ :=
  x.re.gcdA x.im * y.re + x.re.gcdB x.im * y.im

lemma sym_congr {d : ℕ} {a b : ℤ} (h : (d : ℤ) ∣ a - b) :
    jacobiSym a d = jacobiSym b d := by
  rw [jacobiSym.mod_left, (Int.modEq_iff_dvd.mpr h).symm.eq, ← jacobiSym.mod_left]

lemma linear_eq {M d : ℕ} {x y : GaussianInt} (hx : x ∈ primaryPrimitiveSet M)
    (hy : y ∈ primaryPrimitiveSet M) (hn : detIm x y ≠ 0)
    (hd : (d : ℤ) ∣ detIm x y) :
    jacobiSym (linear x y) d = jacobiSym (canonicalLam2 x y) d := by
  obtain ⟨_,_,_,_,_,hr,hi⟩ := canonicalLam2_spec hx hy hn
  have hd' : (d : ℤ) ∣ (detIm x y).natAbs := by
    exact_mod_cast Int.natCast_dvd.mp hd
  have hr' := (hd'.trans (by exact_mod_cast dvd_mul_left (detIm x y).natAbs 2)).trans hr
  have he := Int.gcd_eq_gcd_ab x.re x.im
  have hp : x.re.gcd x.im = 1 := (mem_primaryPrimitiveSet_iff.mp hx).2.2.2
  rw [hp, Nat.cast_one] at he
  apply sym_congr
  convert dvd_add (dvd_mul_of_dvd_right hr' (x.re.gcdA x.im))
    (dvd_mul_of_dvd_right (hd'.trans hi) (x.re.gcdB x.im)) using 1
  unfold linear
  linear_combination -(canonicalLam2 x y : ℤ) * he

def kernel (g d : ℕ) (x y : GaussianInt) : ℝ :=
  if (g : ℤ) ∣ detIm x y ∧ (d : ℤ) ∣ detIm x y then
    dispC8 x y * (jacobiSym (linear x y) d : ℝ) else 0

lemma kernel_le {x y : GaussianInt} (hx : IsPrimary x) (hy : IsPrimary y) (g d : ℕ) :
    |kernel g d x y| ≤ 4 := by
  unfold kernel
  split
  · rw [abs_mul, abs_of_nonneg (dispC8_nonneg _ _)]
    refine (mul_le_of_le_one_right (dispC8_nonneg _ _) ?_).trans (dispC8_le_four hx hy)
    rcases jacobiSym.trichotomy (linear x y) d with e | e | e <;> rw [e] <;> norm_num
  · norm_num

lemma kernel_mod {q g d : ℕ} (h8 : 8 ∣ q) (hg : g ∣ q) (hd : d ∣ q)
    {x y a : GaussianInt} (h : gModMk q y = gModMk q a) :
    kernel g d x y = kernel g d x a := by
  obtain ⟨hr,hi⟩ := (natCast_dvd_gaussian_iff _).mp (gModMk_eq_iff.mp h)
  change (q : ℤ) ∣ y.re - a.re at hr
  change (q : ℤ) ∣ y.im - a.im at hi
  have ht : (q : ℤ) ∣ detIm x y - detIm x a := by
    unfold detIm
    convert dvd_sub (dvd_mul_of_dvd_right hr x.im) (dvd_mul_of_dvd_right hi x.re) using 1
    ring
  have he (n : ℕ) (hn : n ∣ q) : (n : ℤ) ∣ detIm x y ↔ (n : ℤ) ∣ detIm x a :=
    dvd_iff_dvd_of_dvd_sub (dvd_trans (by exact_mod_cast hn : (n : ℤ) ∣ q) ht)
  have hl : jacobiSym (linear x y) d = jacobiSym (linear x a) d := by
    apply sym_congr
    refine dvd_trans (by exact_mod_cast hd : (d : ℤ) ∣ q) ?_
    unfold linear
    convert dvd_add (dvd_mul_of_dvd_right hr (x.re.gcdA x.im))
      (dvd_mul_of_dvd_right hi (x.re.gcdB x.im)) using 1
    ring
  have hcast {u v : ℤ} (h : (q : ℤ) ∣ u - v) : (u : ZMod 8) = v := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact dvd_trans (by exact_mod_cast h8 : ((8 : ℕ) : ℤ) ∣ q) h
  have hc : dispC8 x y = dispC8 x a := by
    have hp (u) : imMod8Pred y u ↔ imMod8Pred a u := by
      unfold imMod8Pred
      rw [hcast hr, hcast hi]
    simp only [dispC8, hp]
  simp only [kernel, he g hg, he d hd, hc, hl]

lemma kernel_neg {g d u : ℕ} (hu : u.Coprime (8 * g * d))
    (h8 : (8 : ℤ) ∣ (u : ℤ) - 1) (hj : jacobiSym u d = -1) (x a : GaussianInt) :
    kernel g d x (u * a) = - kernel g d x a := by
  have hr : ((u : GaussianInt) * a).re = (u : ℤ) * a.re := by simp
  have hi : ((u : GaussianInt) * a).im = (u : ℤ) * a.im := by simp
  have ht : detIm x (u * a) = (u : ℤ) * detIm x a := by
    unfold detIm
    rw [hr, hi]
    ring
  have hl : linear x (u * a) = (u : ℤ) * linear x a := by
    unfold linear
    rw [hr, hi]
    ring
  have hu8 : ((u : ℤ) : ZMod 8) = 1 := by
    rw [← sub_eq_zero, ← Int.cast_one (R := ZMod 8), ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h8
  have hc : dispC8 x (u * a) = dispC8 x a := by
    have hp (z) : imMod8Pred (u * a) z ↔ imMod8Pred a z := by
      unfold imMod8Pred
      rw [hr, hi, Int.cast_mul, Int.cast_mul, hu8, one_mul, one_mul]
    simp only [dispC8, hp]
  have hdiv (n : ℕ) (hn : n ∣ 8 * g * d) : (n : ℤ) ∣ detIm x (u * a) ↔ (n : ℤ) ∣ detIm x a := by
    rw [ht]
    exact ⟨(hu.of_dvd_right hn).symm.isCoprime.dvd_of_dvd_mul_left,
      fun h => dvd_mul_of_dvd_right h _⟩
  simp only [kernel, hdiv g (dvd_mul_of_dvd_left (dvd_mul_left _ _) _),
    hdiv d (dvd_mul_left _ _), hc, hl, jacobiSym.mul_left, hj]
  split <;> push_cast <;> ring

abbrev Residue (q : ℕ) := GMod (q : GaussianInt)

def rep {q : ℕ} (r : Residue q) : GaussianInt :=
  (gModMk_surjective q r).choose

lemma rep_spec {q : ℕ} (r : Residue q) : gModMk q (rep r) = r :=
  (gModMk_surjective q r).choose_spec

def good {q : ℕ} (r : Residue q) := IsUnit r ∧ IsPrimary (rep r)

lemma four_dvd (g d : ℕ) : (⟨4,0⟩ : GaussianInt) ∣ ((8 * g * d : ℕ) : GaussianInt) :=
  ⟨((2 * g * d : ℕ) : GaussianInt), by apply Zsqrtd.ext <;> simp; ring⟩

lemma good_scale {g d u : ℕ} (hu : u.Coprime (8 * g * d))
    (h8 : (8 : ℤ) ∣ (u : ℤ) - 1) :
    let q := 8 * g * d
    let v := gModMk q (u : GaussianInt)
    IsUnit v ∧ ∀ r : Residue q, good r ↔ good (v * r) := by
  intro q v
  have hv : IsUnit v := by
    apply isUnit_gModMk_iff.mpr
    simpa [q] using hu.isCoprime.map (Int.castRingHom GaussianInt)
  refine ⟨hv, fun r => ?_⟩
  have he : gModMk q (rep (v * r)) = gModMk q (u * rep r) := by
    rw [rep_spec, map_mul, rep_spec]
  have hf : (⟨4,0⟩ : GaussianInt) ∣ rep (v * r) - rep r := by
    have h4u : (⟨4,0⟩ : GaussianInt) ∣ (u : GaussianInt) - 1 := by
      change ((4 : ℕ) : GaussianInt) ∣ (u : GaussianInt) - 1
      rw [natCast_dvd_gaussian_iff]
      simp only [Zsqrtd.re_sub, Zsqrtd.re_natCast, Zsqrtd.re_one,
        Zsqrtd.im_sub, Zsqrtd.im_natCast, Zsqrtd.im_one, sub_zero, dvd_zero, and_true]
      exact dvd_trans (by norm_num : ((4 : ℕ) : ℤ) ∣ 8) h8
    have h := dvd_add ((four_dvd g d).trans (gModMk_eq_iff.mp he)) (dvd_mul_of_dvd_left h4u (rep r))
    rwa [sub_mul, one_mul, sub_add_sub_cancel] at h
  have he' := gModMk_eq_iff.mpr hf
  exact and_congr ⟨fun h => hv.mul h, fun h => isUnit_of_mul_isUnit_right h⟩
    ⟨fun h => isPrimary_of_gModMk_eq dvd_rfl h he', fun h => isPrimary_of_gModMk_eq dvd_rfl h he'.symm⟩

theorem mean_zero {g d : ℕ} (hd : 2 ≤ d) (ho : Odd d) (hs : Squarefree d) (hg : 1 ≤ g)
    [Fintype (Residue (8 * g * d))] (x : GaussianInt) :
    ∑ r ∈ (Finset.univ : Finset (Residue (8 * g * d))).filter good, kernel g d x (rep r) = 0 := by
  obtain ⟨u,hu,h8,hj⟩ := lift_unit hd ho hs hg
  obtain ⟨hv,he⟩ := good_scale hu h8
  let v := gModMk ((8 * g * d : ℕ) : GaussianInt) (u : GaussianInt)
  let S := (Finset.univ : Finset (Residue (8 * g * d))).filter good
  have hh : (∑ r ∈ S, kernel g d x (rep r)) = ∑ r ∈ S, - kernel g d x (rep r) := by
    refine Finset.sum_bijective (fun r => v * r) hv.unit.mulLeft.bijective
      (fun r => by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact he r) ?_
    intro r _
    have hm : gModMk ((8 * g * d : ℕ) : GaussianInt) (rep (v * r)) =
        gModMk ((8 * g * d : ℕ) : GaussianInt) (u * rep r) := by
      rw [rep_spec, map_mul, rep_spec]
    rw [kernel_mod (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_left _ _) hm,
      kernel_neg hu h8 hj, neg_neg]
  rw [Finset.sum_neg_distrib] at hh
  exact eq_zero_of_neg_eq hh.symm

lemma radial_gap {T M L R : ℕ} (ht : 10 ≤ T) (hm : T ^ 48 ≤ M)
    (hl : M ≤ L) (hr : L ≤ R) (hw : R - L ≤ M / T ^ 24 + T ^ 24)
    {m : ℝ} (h : 0 < m) :
    Real.sqrt (1 - Real.sqrt (L * m) / Real.sqrt (R * m)) ≤ 1 / (T : ℝ) ^ 11 := by
  have ht' : (10 : ℝ) ≤ T := by exact_mod_cast ht
  have hT : 0 < (T : ℝ) := by linarith
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hR : (0 : ℝ) < R := by exact_mod_cast hM.trans_le (hl.trans hr)
  have hp : (R - L) * T ^ 24 ≤ 2 * R := by
    refine (Nat.mul_le_mul_right _ hw).trans ?_
    rw [Nat.add_mul, ← pow_add]
    exact (Nat.add_le_add (Nat.div_mul_le_self _ _) hm).trans (by omega)
  have hp' : ((R : ℝ) - L) * (T : ℝ) ^ 24 ≤ 2 * R := by
    rw [← Nat.cast_sub hr]
    exact_mod_cast hp
  have he : Real.sqrt (L * m) / Real.sqrt (R * m) = Real.sqrt ((L : ℝ) / R) := by
    rw [← Real.sqrt_div (by positivity), mul_div_mul_right _ _ h.ne']
  rw [he]
  have hle : (L : ℝ) / R ≤ Real.sqrt ((L : ℝ) / R) :=
    Real.le_sqrt_of_sq_le (by
      have hu : (L : ℝ) / R ≤ 1 := (div_le_one hR).mpr (by exact_mod_cast hr)
      nlinarith [show 0 ≤ (L : ℝ) / R by positivity])
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (sub_le_sub_left hle _).trans ?_⟩
  field_simp
  have hp2 : ((R : ℝ) - L) * (T : ℝ) ^ 22 * 2 ≤ 2 * R := by
    refine le_trans ?_ hp'
    rw [show 24 = 22 + 2 by decide, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg
      (sub_nonneg.mpr (by exact_mod_cast hr)) (by positivity))
  linarith only [hp2]

lemma numerical {t m s p a e : ℝ} (ht : 10 ≤ t) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (ha : a ≤ 1 / t ^ 11) (he : e = m / t ^ 80) :
    (4 / p) * s * ((6 * a + 2 * (1 / t ^ 11)) / (2 * Real.pi) +
        Real.pi ^ 2 / (t ^ 36 * (1 / t ^ 11) ^ 2)) +
      (2 * t ^ 36 + Real.pi ^ 2 / (t ^ 36 * (1 / t ^ 11) ^ 2)) * e ≤
      (4 / p) * s * (10 / t ^ 11) + 3 * t ^ 36 * (m / t ^ 80) := by
  subst e
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hπ := Real.pi_gt_three
  have hker : Real.pi ^ 2 / (t ^ 36 * (1 / t ^ 11) ^ 2) ≤ 1 / t ^ 11 := by
    field_simp
    nlinarith only [Real.pi_lt_d2, hπ, ht, le_self_pow₀ ht1 (by decide : 3 ≠ 0)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · have hh : (6 * a + 2 * (1 / t ^ 11)) / (2 * Real.pi) ≤ 8 / t ^ 11 := by
      rw [div_le_iff₀ (by positivity)]
      have hpos : 0 < 1 / t ^ 11 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hπ.le hpos.le
      simp only [div_eq_mul_inv] at hmul hpos ha ⊢
      linarith
    have hpos : 0 < 1 / t ^ 11 := by positivity
    rw [show 10 / t ^ 11 = 8 / t ^ 11 + 1 / t ^ 11 + 1 / t ^ 11 by ring]
    exact (add_le_add hh hker).trans (le_add_of_nonneg_right hpos.le)
  · have h1 : 1 / t ^ 11 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ ht1)
    linarith [one_le_pow₀ (n := 36) ht1]

def SW (T M q : ℕ) (α : ℕ → ℝ) : Prop :=
  ∀ L R : ℕ, M ≤ L → L ≤ R → R ≤ 2 * M →
    ∀ a : GaussianInt, IsPrimary a → IsCoprime a (q : GaussianInt) →
    ∀ k : ℤ, k.natAbs ≤ T ^ 36 →
      ‖(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ R ∧ gModMk q w = gModMk q a),
          (α w.norm.natAbs : ℂ) * gAngleCharM k w) -
        (if k = 0 then (((4 / (gPhi q : ℝ)) *
          ∑ n ∈ Finset.Icc L R, α n * (rhoCM n : ℝ) : ℝ) : ℂ) else 0)‖ ≤
        (M : ℝ) / (T : ℝ) ^ 80

def bin (X T j : ℕ) (z : ℝ × ℝ) (w : GaussianInt) : Prop :=
  2 ≤ reProdR w z ∧ reProdR w z ≤ 2 * (boxK X : ℝ) ∧
    (subLeft X T j : ℝ) ^ 2 < imProdR w z ∧ imProdR w z ≤ (subRight X T j : ℝ) ^ 2

instance (X T j : ℕ) (z : ℝ × ℝ) (w : GaussianInt) : Decidable (bin X T j z w) := by
  unfold bin
  infer_instance

lemma sum_rad {T M : ℕ} (ht : 1 ≤ T) (hm : T ≤ M) (f : GaussianInt → ℝ) :
    (∑ y ∈ primaryPrimitiveSet M, f y) =
    ∑ i ∈ Finset.range T, ∑ y ∈ (primaryPrimitiveSet M).filter (fun y =>
      radL M T i ≤ y.norm.natAbs ∧ y.norm.natAbs ≤ radR M T i), f y := by
  simp only [Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨hl,hr,_,_⟩ := mem_primaryPrimitiveSet_iff.mp hy
  have hy' : y.norm.natAbs ∈ Finset.Icc M (2 * M) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [rad_partition_Icc ht hm] at hy'
  obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp hy'
  rw [Finset.sum_eq_single_of_mem i hi]
  · rw [ite_eq_left (Finset.mem_Icc.mp hni)]
  · intro j hj hji
    exact ite_eq_right fun h => Finset.disjoint_left.mp
      (rad_pairwiseDisjoint ht hm hj hi hji) (Finset.mem_Icc.mpr h) hni

lemma abs_sum_bound {ι : Type} {A : Finset ι} {f : ι → ℝ} {B : ℝ}
    (h : ∀ i ∈ A, |f i| ≤ B) : |∑ i ∈ A, f i| ≤ A.card * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma bin_uniform {X M T q : ℕ} {α : ℕ → ℝ} {z : ℂ}
    (ht : 10 ≤ T) (hm : T ^ 48 ≤ M) (hX : 100000 ≤ X) (hz : z ≠ 0)
    (hα : TypeIIAlphaSpec X M α) (hsw : SW T M q α) (j : ℕ) :
    ∃ main : ℝ, ∀ r : Residue q, good r →
      |(∑ y ∈ (primaryPrimitiveSet M).filter (fun y => gModMk q y = r),
        if bin X T j (z.re,z.im) y then α y.norm.natAbs else 0) - main| ≤
      600000 * M / (T : ℝ) ^ 11 := by
  have ht' : (10 : ℝ) ≤ T := by exact_mod_cast ht
  have hT : 1 ≤ T := by omega
  have ht0 : (0 : ℝ) < T := by linarith
  have hN : 1 ≤ T ^ 24 := one_le_pow₀ hT
  have hNM : T ^ 24 ≤ M := (Nat.pow_le_pow_right hT (by decide : 24 ≤ 48)).trans hm
  have hM := hN.trans hNM
  have hp : 1 ≤ subLeft X T j := by
    have := boxP1_le_subLeft_add_one (H := T) (j := j) hX
    have := (box_params_ge hX).1
    omega
  let S (i : ℕ) := Finset.Icc (radL M (T ^ 24) i) (radR M (T ^ 24) i)
  let p := (gPhi q : ℝ)
  let f (n : ℕ) := α n * (rhoCM n : ℝ)
  let angle (n : ℕ) :=
    let r := Real.sqrt ((n : ℝ) * ‖z‖ ^ 2)
    max 0 (upperAngle X T j r r - binAngleLo X T j r r)
  let c i := ((4 / p) / (2 * Real.pi)) * ∑ n ∈ S i, f n * angle n
  let I := Finset.range (T ^ 24)
  refine ⟨∑ i ∈ I, c i, fun r hr => ?_⟩
  rw [Finset.sum_filter, sum_rad hN hNM, ← Finset.sum_sub_distrib]
  have hf (n : ℕ) : 0 ≤ f n := mul_nonneg (typeIIAlphaSpec_nonneg hα n) (Nat.cast_nonneg _)
  have hα0 := typeIIAlphaSpec_nonneg hα
  have hδ : 1 / (T : ℝ) ^ 11 ≤ Real.pi / 4 := by
    have h11 : (10 : ℝ) ≤ (T : ℝ) ^ 11 := ht'.trans (le_self_pow₀ (by linarith) (by decide))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, ((4 / p) * (∑ n ∈ S i, f n) * (10 / (T : ℝ) ^ 11) +
        3 * (T : ℝ) ^ 36 * (M / (T : ℝ) ^ 80)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hl,hlr,hR,hw⟩ := rad_bounds hN hNM (Finset.mem_range.mp hi)
      have hs := hsw _ _ hl hlr hR (rep r) hr.2
        (isUnit_gModMk_iff.mp (by rw [rep_spec]; exact hr.1))
      have h := bin_ap (K := T ^ 36) (one_le_pow₀ hT) hM (hM.trans hl) hlr hp hz hα0
        (by positivity) hδ (fun k hk => hs k (by obtain ⟨_,_⟩ := Finset.mem_Icc.mp hk; omega))
      dsimp only at h
      rw [rep_spec, Nat.cast_pow] at h
      simp only [Finset.sum_filter, bin, ite_and] at h ⊢
      refine h.trans ?_
      exact numerical ht' (Nat.cast_nonneg _) (Finset.sum_nonneg fun n _ => hf n)
        (Nat.cast_nonneg _) (radial_gap ht hm hl hlr hw (pow_pos (norm_pos_iff.mpr hz) 2)) rfl
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, show I.card = T ^ 24 from Finset.card_range _, Nat.cast_pow]
      have hsum : (∑ i ∈ I, ∑ n ∈ S i, f n) ≤ 14000 * (M : ℝ) := by
        rw [← Finset.sum_biUnion (rad_pairwiseDisjoint hN hNM), ← rad_partition_Icc hN hNM]
        refine le_trans (Finset.sum_le_sum fun n _ => ?_) (sum_rhoCM_Icc_le hM)
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) ((le_abs_self _).trans (typeIIAlphaSpec_abs_le_one hα _))
      have hp4 : 4 / p ≤ 4 := by
        unfold p
        rcases (gPhi q).eq_zero_or_pos with hh | hh
        · simp [hh]
        · exact div_le_self (by norm_num) (by exact_mod_cast hh)
      refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hp4 hsum
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun n _ => hf n) (by norm_num))
        (by positivity)) le_rfl) ?_
      field_simp
      nlinarith only [one_le_pow₀ (n := 9) (show 1 ≤ (T : ℝ) by linarith), Nat.cast_nonneg (α := ℝ) M,
        mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 9) (show 1 ≤ (T : ℝ) by linarith)) (Nat.cast_nonneg (α := ℝ) M)]

lemma mod_norm (q : ℕ) : gnorm (q : GaussianInt) = q ^ 2 := by
  unfold gnorm
  rw [gnorm_eq]
  simp

lemma cast_ne {q : ℕ} (hq : 1 ≤ q) : (q : GaussianInt) ≠ 0 := by
  intro h
  have hh := congrArg Zsqrtd.re h
  simp at hh
  omega

set_option maxHeartbeats 1000000 in
lemma bin_kernel {X M T g d : ℕ} {α : ℕ → ℝ} {z : ℂ} {x : GaussianInt}
    (ht : 10 ≤ T) (hm : T ^ 48 ≤ M) (hX : 100000 ≤ X) (hz : z ≠ 0)
    (hα : TypeIIAlphaSpec X M α) (hx : IsPrimary x)
    (hd : 2 ≤ d) (ho : Odd d) (hs : Squarefree d) (hg : 1 ≤ g)
    (hsw : SW T M (8 * g * d) α)
    (hc : ∀ y ∈ primaryPrimitiveSet M, α y.norm.natAbs ≠ 0 →
      IsCoprime y ((8 * g * d : ℕ) : GaussianInt)) (j : ℕ) :
    |∑ y ∈ primaryPrimitiveSet M,
      (if bin X T j (z.re,z.im) y then α y.norm.natAbs else 0) * kernel g d x y| ≤
      ((8 * g * d : ℕ) : ℝ) ^ 2 * (600000 * M / (T : ℝ) ^ 11 * 4) := by
  let q := 8 * g * d
  have hq : 1 ≤ q := by unfold q; exact Nat.succ_le_of_lt (by positivity)
  let : Fintype (Residue q) := fintypeGMod (cast_ne hq)
  let R := (Finset.univ : Finset (Residue q)).filter good
  let b (y : GaussianInt) := if bin X T j (z.re,z.im) y then α y.norm.natAbs else 0
  let U (r : Residue q) := (primaryPrimitiveSet M).filter fun y => gModMk q y = r
  obtain ⟨main,hmain⟩ := bin_uniform ht hm hX hz hα hsw j
  have heq : (∑ y ∈ primaryPrimitiveSet M, b y * kernel g d x y) =
      ∑ r ∈ R, ((∑ y ∈ U r, b y) - main) * kernel g d x (rep r) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show (∑ r ∈ R, kernel g d x (rep r)) = 0 from mean_zero hd ho hs hg x, mul_zero, sub_zero]
    rw [← Finset.sum_fiberwise (primaryPrimitiveSet M) (gModMk q)]
    refine (Finset.sum_subset (Finset.filter_subset good Finset.univ) ?_).symm.trans ?_
    · intro r _ hr
      refine Finset.sum_eq_zero fun y hy => ?_
      obtain ⟨hy',he⟩ := Finset.mem_filter.mp hy
      have ha : α y.norm.natAbs = 0 := by
        by_contra hn
        apply hr
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [← he]
          exact isUnit_gModMk_iff.mpr (hc y hy' hn)
        · exact isPrimary_of_gModMk_eq (four_dvd g d) (mem_primaryPrimitiveSet_iff.mp hy').2.2.1
            ((rep_spec r).trans he.symm)
      simp [b, ha]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y hy => ?_
      have h : gModMk q y = gModMk q (rep r) := (Finset.mem_filter.mp hy).2.trans (rep_spec r).symm
      rw [kernel_mod (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_left _ _) h]
  rw [heq]
  have hr : (R.card : ℝ) ≤ (q : ℝ) ^ 2 := by
    have h := Finset.card_le_card (Finset.filter_subset good (Finset.univ : Finset (Residue q)))
    rw [Finset.card_univ, card_gMod (cast_ne hq), mod_norm] at h
    exact_mod_cast h
  refine le_trans (abs_sum_bound ?_) (mul_le_mul_of_nonneg_right hr (by positivity))
  intro r hr
  rw [abs_mul]
  exact mul_le_mul (hmain r (Finset.mem_filter.mp hr).2)
    (kernel_le hx (Finset.mem_filter.mp hr).2.2 g d) (abs_nonneg _) (by positivity)

def coeff (X z₀ T j : ℕ) : ℝ :=
  (boxP1 X : ℝ) * (allPrimesProd z₀ / ((subLeft X T j : ℝ) + subRight X T j))

def approx (X z₀ T : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) (y : GaussianInt) : ℝ :=
  ∑ j ∈ Finset.range T, coeff X z₀ T j * (if bin X T j z y then α y.norm.natAbs else 0)

def tight (X z₀ H : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) (y : GaussianInt) :=
  (boxP1 X : ℝ) * factor X z₀ H α z y

lemma coeff_bound {X : ℕ} (hX : 100000 ≤ X) (z₀ T j : ℕ) : |coeff X z₀ T j| ≤ 1 := by
  have hpp : |allPrimesProd z₀| ≤ 1 := by
    unfold allPrimesProd
    rw [Finset.abs_prod]
    refine le_trans (b := ∏ _p ∈ allPrimesLt z₀, (1 : ℝ)) ?_ (by simp)
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have hp1 : 1 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    rw [abs_of_nonneg (by linarith)]
    exact sub_le_self _ (by positivity)
  have hp := (box_params_ge hX).1
  have hp0 : 0 < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have he : (boxP1 X : ℝ) ≤ (subLeft X T j : ℝ) + subRight X T j := by
    exact_mod_cast (show boxP1 X ≤ subLeft X T j + subRight X T j by
      have := boxP1_le_subLeft_add_one (H := T) (j := j) hX
      have := subLeft_le_subRight X T j
      omega)
  rw [coeff, abs_mul, abs_div, abs_of_pos hp0, abs_of_pos (hp0.trans_le he),
    ← mul_div_assoc, div_le_one (hp0.trans_le he)]
  exact (mul_le_of_le_one_right hp0.le hpp).trans he

structure Data (X z₀ H T M g : ℕ) (α : ℕ → ℝ) : Prop where
  hX : 100000 ≤ X
  hl : 10000000000 ≤ Real.log X
  ht : 10 ≤ T
  hM : T ^ 48 ≤ M
  hMX : M ≤ X
  hα : TypeIIAlphaSpec X M α
  hg : 1 ≤ g
  hgt : g ≤ T
  hlow : (Real.log X) ^ 50 ≤ (T : ℝ)
  hh : (Real.log X) ^ 50 ≤ (H : ℝ)
  hp : 16 ≤ boxP1 X
  htp : T ≤ boxP1 X
  hhp : H ≤ boxP1 X
  hbrun : ∀ j ∈ Finset.range H,
      |((subRoughs X z₀ H j).card : ℝ) / ((subRight X H j : ℝ) - (subLeft X H j : ℝ)) -
        allPrimesProd z₀| ≤ 1 / (Real.log (X : ℝ)) ^ 50
  sw : ∀ d : ℕ, 2 ≤ d → d ≤ T → SW T M (8 * g * d) α
  cop : ∀ d : ℕ, 2 ≤ d → d ≤ T → ∀ y ∈ primaryPrimitiveSet M, α y.norm.natAbs ≠ 0 →
      IsCoprime y ((8 * g * d : ℕ) : GaussianInt)

variable {X z₀ H T M g : ℕ} {α : ℕ → ℝ}

lemma Data.pos (a : Data X z₀ H T M g α) : 1 ≤ M :=
  (one_le_pow₀ (show 1 ≤ T by have := a.ht; omega)).trans a.hM

set_option maxHeartbeats 800000 in
lemma density (a : Data X z₀ H T M g α) (z : ℝ × ℝ) (y : GaussianInt) :
    |tight X z₀ H α z y - approx X z₀ T α z y| ≤ 18 / (Real.log X) ^ 50 := by
  have hl : 1 ≤ Real.log X := by linarith only [a.hl]
  have hp : 0 < (boxP1 X : ℝ) := by exact_mod_cast (by have := a.hp; omega : 0 < boxP1 X)
  have hH : 1 ≤ H := by exact_mod_cast (one_le_pow₀ hl).trans a.hh
  have hT : 1 ≤ T := by have := a.ht; omega
  have hlog : 0 < (Real.log X) ^ 50 := by positivity
  have hK : 1 ≤ boxK X := (box_params_ge a.hX).2.2
  have hk : (boxK0Cut X : ℝ) ≤ boxK X := by
    unfold boxK0Cut
    exact Nat.cast_le.mpr (max_le hK (Nat.floor_le_of_le
      (div_le_self (by positivity) (one_le_pow₀ hl))))
  let u : ℝ × ℝ := (2 * (boxK X : ℝ), imProdR y z)
  have hre : reProdR 1 u = 2 * (boxK X : ℝ) := by simp [u,reProdR]
  have him : imProdR 1 u = imProdR y z := by simp [u,imProdR]
  have hre' : 2 * (boxK0Cut X : ℝ) ≤ reProdR 1 u ∧ reProdR 1 u ≤ 2 * (boxK X : ℝ) :=
    by rw [hre]; exact ⟨by linarith,le_rfl⟩
  have hre2 : 2 ≤ reProdR 1 u ∧ reProdR 1 u ≤ 2 * (boxK X : ℝ) :=
    by rw [hre]; exact ⟨by linarith [show (1 : ℝ) ≤ boxK X by exact_mod_cast hK],le_rfl⟩
  by_cases h : 2 ≤ reProdR y z ∧ reProdR y z ≤ 2 * (boxK X : ℝ)
  · have he : tight X z₀ H α z y - approx X z₀ T α z y =
        (boxP1 X : ℝ) * (α y.norm.natAbs *
          (boxDensityF X z₀ H 1 u - coarseBoxDensity X z₀ T 1 u)) := by
      unfold tight factor boxDensityF coarseBoxDensity
      rw [ite_eq_left h, ite_eq_left hre2, ite_eq_left hre', him, mul_sub, mul_sub]
      congr 1
      simp only [approx, Finset.mul_sum, coeff, bin, h.1, h.2, true_and]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hb := abs_boxDensityF_sub_coarse_le a.hX hH hT a.hp (Nat.cast_le.mpr a.hhp)
      (Nat.cast_le.mpr a.htp) a.hbrun hre'
    rw [he, abs_mul, abs_mul, abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
      (typeIIAlphaSpec_abs_le_one a.hα _)).trans hb) hp.le).trans ?_
    split
    · rw [← mul_assoc, mul_div_cancel₀ _ hp.ne']
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hlog a.hh
      have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hlog a.hlow
      simp only [div_eq_mul_inv] at h1 h2 ⊢
      linarith
    · rw [mul_zero]; positivity
  · have hn (j) : ¬ bin X T j z y := fun h' => h ⟨h'.1,h'.2.1⟩
    simp only [tight, factor, boxDensityF, ite_eq_right h, approx, ite_eq_right (hn _),
      mul_zero, Finset.sum_const_zero, sub_zero, abs_zero]
    positivity

lemma approx_sum (a : Data X z₀ H T M g α) {z : ℂ} (hz : z ≠ 0) {x : GaussianInt}
    (hx : IsPrimary x) {d : ℕ} (hd : 2 ≤ d) (ho : Odd d) (hs : Squarefree d) (hdt : d ≤ T) :
    |∑ y ∈ primaryPrimitiveSet M, approx X z₀ T α (z.re,z.im) y * kernel g d x y| ≤
      2400000 * (M : ℝ) / (T : ℝ) ^ 4 := by
  have ht : (10 : ℝ) ≤ T := by exact_mod_cast a.ht
  have ht0 : 0 < (T : ℝ) := by linarith
  have hq : ((8 * g * d : ℕ) : ℝ) ≤ (T : ℝ) ^ 3 := by
    push_cast
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (by linarith) (Nat.cast_le.mpr a.hgt) (by positivity)
      ht0.le) (Nat.cast_le.mpr hdt) (by positivity) (by positivity)
  unfold approx
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  refine (abs_sum_bound (B := (T : ℝ) ^ 6 * (600000 * M / (T : ℝ) ^ 11 * 4)) ?_).trans ?_
  · intro j _
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (coeff_bound a.hX _ _ _)).trans
      ((bin_kernel a.ht a.hM a.hX hz a.hα hx hd ho hs a.hg (a.sw d hd hdt) (a.cop d hd hdt) j).trans ?_)
    rw [show (T : ℝ) ^ 6 = ((T : ℝ) ^ 3) ^ 2 by ring]
    gcongr
  · rw [Finset.card_range]
    exact le_of_eq (by field_simp; ring)

def select (A : Finset ℕ) (x y : GaussianInt) := (admissible x y).filter (· ∈ A)

def row (A : Finset ℕ) (g : ℕ) (x y : GaussianInt) := ∑ d ∈ A, kernel g d x y

lemma row_eq {A : Finset ℕ} (ha : ∀ d ∈ A, 2 ≤ d ∧ Odd d ∧ Squarefree d)
    {x y : GaussianInt} (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hn : detIm x y ≠ 0) (g : ℕ) :
    row A g x y = if (g : ℤ) ∣ detIm x y then dispC8 x y *
      ∑ d ∈ select A x y, (jacobiSym (canonicalLam2 x y) d : ℝ) else 0 := by
  have hq : 0 < (detIm x y).natAbs := Int.natAbs_pos.mpr hn
  have hp : 1 ≤ oddPart x y :=
    Nat.div_pos (Nat.le_of_dvd hq (Nat.ordProj_dvd _ 2)) (by positivity)
  have he : select A x y = A.filter fun d : ℕ => (d : ℤ) ∣ detIm x y := by
    ext d
    simp only [select, admissible, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hd,_⟩,_⟩,hm⟩
      exact ⟨hm, Int.natCast_dvd.mpr (hd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ 2)))⟩
    · rintro ⟨hm,hd⟩
      obtain ⟨h2,ho,hs⟩ := ha d hm
      exact ⟨⟨⟨oddPart_dvd ho hd, by omega⟩,hs,h2⟩,hm⟩
  by_cases h : (g : ℤ) ∣ detIm x y
  · rw [ite_eq_left h, he, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : (d : ℤ) ∣ detIm x y
    · simp [kernel,h,hd,linear_eq hx hy hn hd]
    · simp [kernel,h,hd]
  · simp [row,kernel,h]

lemma row_tau {A : Finset ℕ} (ha : ∀ d ∈ A, 2 ≤ d ∧ Odd d ∧ Squarefree d)
    {x y : GaussianInt} (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hn : detIm x y ≠ 0) (g : ℕ) :
    |row A g x y| ≤ 4 * ((detIm x y).natAbs.divisors.card : ℝ) := by
  rw [row_eq ha hx hy hn]
  split
  · rw [abs_mul, abs_of_nonneg (dispC8_nonneg _ _)]
    refine mul_le_mul (dispC8_le_four (mem_primaryPrimitiveSet_iff.mp hx).2.2.1
      (mem_primaryPrimitiveSet_iff.mp hy).2.2.1) ?_ (abs_nonneg _) (by norm_num)
    have hs : select A x y ⊆ (detIm x y).natAbs.divisors := by
      exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans
        (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr hn)
          (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ 2))))
    refine (abs_sum_bound (B := 1) ?_).trans ?_
    · intro d _
      rcases jacobiSym.trichotomy (canonicalLam2 x y) d with e | e | e <;> rw [e] <;> norm_num
    · rw [mul_one]
      exact Nat.cast_le.mpr (Finset.card_le_card hs)
  · rw [abs_zero]; positivity

def off (M : ℕ) (x : GaussianInt) :=
  (primaryPrimitiveSet M).filter fun y => detIm x y ≠ 0

lemma row_compare (a : Data X z₀ H T M g α) {A : Finset ℕ}
    (ha : ∀ d ∈ A, 2 ≤ d ∧ Odd d ∧ Squarefree d) (z : ℝ × ℝ)
    {x : GaussianInt} (hx : x ∈ primaryPrimitiveSet M) :
    |(∑ y ∈ off M x, tight X z₀ H α z y * row A g x y) -
      (∑ y ∈ off M x, approx X z₀ T α z y * row A g x y)| ≤
      18 / (Real.log X) ^ 50 * 4 * (36 * (M : ℝ) * (Real.log (2 * M) + 1) ^ 2) := by
  have h := sum_w2_dvd_detIm_tau_quot_le a.pos (le_refl 1) hx
  simp only [one_dvd, and_true, Nat.div_one, Nat.cast_one, div_one] at h
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  rw [← sub_mul, abs_mul, mul_assoc]
  obtain ⟨hy',hn⟩ := Finset.mem_filter.mp hy
  exact mul_le_mul (density a z y) (row_tau ha hx hy' hn g) (abs_nonneg _) (by positivity)

lemma row_model (a : Data X z₀ H T M g α) {A : Finset ℕ}
    (ha : ∀ d ∈ A, 2 ≤ d ∧ Odd d ∧ Squarefree d) (ht : ∀ d ∈ A, d ≤ T)
    (z : ℝ × ℝ) (hz : 0 < z.1 ^ 2 + z.2 ^ 2)
    {x : GaussianInt} (hx : x ∈ primaryPrimitiveSet M) :
    |∑ y ∈ off M x, approx X z₀ T α z y * row A g x y| ≤
      (T : ℝ) * (2400000 * M / (T : ℝ) ^ 4 + 18 * (T * 4 : ℝ)) := by
  let w : ℂ := ⟨z.1,z.2⟩
  have hw : w ≠ 0 := by
    intro he
    have h1 : z.1 = 0 := congrArg Complex.re he
    have h2 : z.2 = 0 := congrArg Complex.im he
    simp [h1,h2] at hz
  have hcard : (A.card : ℝ) ≤ T := by
    have hsub : A ⊆ Finset.Icc 1 T := fun d hd => Finset.mem_Icc.mpr
      ⟨le_trans (by decide) (ha d hd).1, ht d hd⟩
    exact Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by simp))
  unfold row
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (abs_sum_bound ?_) (mul_le_mul_of_nonneg_right hcard (by positivity))
  intro d hd
  obtain ⟨h2,ho,hs⟩ := ha d hd
  have hx' := (mem_primaryPrimitiveSet_iff.mp hx).2.2.1
  let B := (primaryPrimitiveSet M).filter fun y => (detIm x y).natAbs = 0
  let f y := approx X z₀ T α z y * kernel g d x y
  have he : ∑ y ∈ off M x, f y = (∑ y ∈ primaryPrimitiveSet M, f y) - ∑ y ∈ B, f y := by
    rw [← Finset.sum_filter_add_sum_filter_not (primaryPrimitiveSet M) (fun y => detIm x y ≠ 0) f]
    simp [B,off]
  change |∑ y ∈ off M x, f y| ≤ _
  rw [he]
  refine (abs_sub _ _).trans (add_le_add (approx_sum a hw hx' h2 ho hs (ht d hd)) ?_)
  have hh : (B.card : ℝ) ≤ 18 := by exact_mod_cast card_w2_of_detIm_eq_le (m := 0) a.pos hx
  refine le_trans (abs_sum_bound ?_) (mul_le_mul_of_nonneg_right hh (by positivity))
  intro y hy
  dsimp only [f]
  rw [abs_mul]
  refine mul_le_mul ?_ (kernel_le hx' (mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hy).1).2.2.1 g d)
    (abs_nonneg _) (by positivity)
  refine (abs_sum_bound (B := 1) ?_).trans (by simp)
  intro j _
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (coeff_bound a.hX _ _ _)).trans ?_
  split
  · exact typeIIAlphaSpec_abs_le_one a.hα _
  · norm_num

lemma row_arith {t m l r : ℝ} (hl : 10000000000 ≤ l) (ht : l ^ 50 ≤ t)
    (hm : t ^ 48 ≤ m) (hr : r ^ 2 ≤ (3 * l) ^ 2) :
    18 / l ^ 50 * 4 * (36 * m * r ^ 2) +
      t * (2400000 * m / t ^ 4 + 18 * (t * 4)) ≤ m / (128 * l ^ 16) := by
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have ht1 : 1 ≤ t := (one_le_pow₀ hl1).trans ht
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have ht5 : t ^ 5 ≤ m := (pow_le_pow_right₀ ht1 (by decide : 5 ≤ 48)).trans hm
  have ht3 : l ^ 48 ≤ t ^ 3 :=
    ((pow_le_pow_right₀ hl1 (by decide : 48 ≤ 50)).trans ht).trans (le_self_pow₀ ht1 (by decide))
  have h1 : 18 / l ^ 50 * 4 * (36 * m * r ^ 2) ≤ 23328 * m / l ^ 48 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
      (show 0 ≤ 36 * m by positivity)) (show 0 ≤ 18 / l ^ 50 * 4 by positivity)).trans_eq ?_
    field_simp
    ring
  have h2 : t * (2400000 * m / t ^ 4 + 18 * (t * 4)) ≤ 2400072 * m / l ^ 48 := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) ht3)
    field_simp
    linarith only [ht5]
  refine (add_le_add h1 h2).trans ?_
  rw [← add_div]
  field_simp
  have h32 : 10000000000 ≤ l ^ 32 := hl.trans (le_self_pow₀ hl1 (by decide))
  nlinarith only [hm0, h32, mul_le_mul_of_nonneg_right h32 hm0.le]

theorem finite_bound (a : Data X z₀ H T M g α) {A : GaussianInt → Finset ℕ}
    (ha : ∀ x, ∀ d ∈ A x, 2 ≤ d ∧ Odd d ∧ Squarefree d) (ht : ∀ x, ∀ d ∈ A x, d ≤ T)
    (z : ℝ × ℝ) (hz : 0 < z.1 ^ 2 + z.2 ^ 2) :
    |selectedSum X z₀ H M g α z (fun x => select (A x) x)| ≤
      (1 / 8 * ((M : ℝ) ^ 2 / (Real.log X) ^ 16)) / (boxP1 X : ℝ) ^ 2 := by
  let b := tight X z₀ H α z
  have hp : (0 : ℝ) < boxP1 X := by exact_mod_cast (by have := a.hp; omega : 0 < boxP1 X)
  have he : (boxP1 X : ℝ) ^ 2 * selectedSum X z₀ H M g α z (fun x => select (A x) x) =
      ∑ x ∈ primaryPrimitiveSet M, b x * ∑ y ∈ off M x, b y * row (A x) g x y := by
    simp only [selectedSum, off, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    by_cases hn : detIm x y = 0
    · simp [hn]
    · rw [row_eq (ha x) hx hy hn]
      by_cases hg : (g : ℤ) ∣ detIm x y <;> simp [b,tight, hn, hg, ← Finset.mul_sum]; ring
  have hl : 0 < Real.log X := by linarith only [a.hl]
  have hlog : (Real.log (2 * M) + 1) ^ 2 ≤ (3 * Real.log X) ^ 2 := by
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast a.pos
    have hu : Real.log (M : ℝ) ≤ Real.log X :=
      Real.log_le_log (by linarith) (by exact_mod_cast a.hMX)
    apply pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * M by linarith)])
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith [a.hl,Real.log_two_lt_d9]
  rw [le_div_iff₀ (pow_pos hp 2), mul_comm, ← abs_of_nonneg (sq_nonneg (boxP1 X : ℝ)),
    ← abs_mul, he]
  have hc : ((primaryPrimitiveSet M).card : ℝ) ≤ 16 * M :=
    by exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul a.pos
  refine (abs_sum_bound (B := (M : ℝ) / (128 * (Real.log X) ^ 16)) ?_).trans ?_
  · intro x hx
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (factor_le a.hX a.hα z x)).trans ?_
    have h1 := row_compare a (ha x) z hx
    have h2 := row_model a (ha x) (ht x) z hz hx
    have hr := row_arith a.hl a.hlow (show (T : ℝ) ^ 48 ≤ M by exact_mod_cast a.hM) hlog
    have htri (v w : ℝ) : |v| ≤ |v - w| + |w| :=
      le_trans (le_of_eq (congrArg abs (sub_add_cancel v w).symm)) (abs_add_le _ _)
    exact (htri _ _).trans ((add_le_add h1 h2).trans hr)
  · exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

lemma setup_sw (A : ℝ) (ha : 1 ≤ A) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∀ T : ℕ, 10 ≤ T → (T : ℝ) ≤ (Real.log X) ^ A → T ^ 48 ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊ →
      ∀ M : ℕ, ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M → M ≤ X → ∀ α : ℕ → ℝ, TypeIIAlphaSpec X M α →
      ∀ q : ℕ, 1 ≤ q → 4 ∣ q → q ≤ T ^ 3 →
        SW T M q α ∧ (∀ y ∈ primaryPrimitiveSet M, α y.norm.natAbs ≠ 0 → IsCoprime y (q : GaussianInt)) := by
  obtain ⟨Y,C,hY,hC,hs⟩ := typeIIAlphaSpec_ap_angle_sw (A * 80 + 1) (A * 36)
    (by linarith) (by linarith)
  let N := ⌈Real.exp (max C 1)⌉₊
  have hN (n : ℕ) (hn : N ≤ n) : max C 1 ≤ Real.log n := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (max C 1))
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  refine ⟨max Y N, hY.trans (le_max_left _ _), ?_⟩
  intro X hX T ht htl htz M hlo hhi α hα q hq h4 hqt
  have lx : max C 1 ≤ Real.log X := hN X ((le_max_right _ _).trans hX)
  have hl := (le_max_right C 1).trans lx
  have hl0 : 0 < Real.log X := by linarith
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (by have := hY.trans ((le_max_left _ _).trans hX); omega : 1 ≤ X)
  let Z := ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊
  have hzm : Z ≤ M := (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx (by norm_num :
    (1 : ℝ) / 200 ≤ 1 / 4))).trans hlo
  have hqz : q < Z :=
    lt_of_le_of_lt hqt ((pow_lt_pow_right₀ (by omega : 1 < T) (by decide : 3 < 48)).trans_le htz)
  have hz3 : 3 ≤ Z := by
    have h := (le_self_pow₀ (by omega : 1 ≤ T) (by decide : 48 ≠ 0)).trans htz
    omega
  have h36 : (T : ℝ) ^ 36 ≤ (Real.log X) ^ (A * 36) := by
    rw [Real.rpow_mul hl0.le, show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) htl _
  constructor
  · intro L R hL hLR hR a hpa hca k hk
    have hg : (gnorm (q : GaussianInt) : ℝ) ≤ (Real.log X) ^ (A * 36) := by
      rw [mod_norm, Nat.cast_pow]
      refine le_trans ?_ h36
      exact_mod_cast (show q ^ 2 ≤ T ^ 36 from (Nat.pow_le_pow_left hqt 2).trans
        (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by decide)))
    have hp : ∀ p : ℕ, Nat.Prime p → Odd p → p ∣ gnorm (q : GaussianInt) → p < Z := by
      intro p hp _ hd
      rw [mod_norm] at hd
      exact (Nat.le_of_dvd hq (hp.dvd_of_dvd_pow hd)).trans_lt hqz
    have h4' : (⟨4,0⟩ : GaussianInt) ∣ (q : GaussianInt) := by
      change ((4 : ℕ) : GaussianInt) ∣ (q : GaussianInt)
      exact Nat.cast_dvd_cast h4
    have hs' := hs X ((le_max_left _ _).trans hX) M α hlo hhi hα L R hL hLR hR q
      (cast_ne hq) h4' hg hp a hpa hca k ((by exact_mod_cast hk : (k.natAbs : ℝ) ≤ (T : ℝ) ^ 36).trans h36)
    refine hs'.trans ?_
    have h80 : (T : ℝ) ^ 80 ≤ (Real.log X) ^ (A * 80) := by
      rw [Real.rpow_mul hl0.le, show (80 : ℝ) = ((80 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) htl _
    rw [Real.rpow_add hl0, Real.rpow_one, div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans lx)
      (Nat.cast_nonneg (α := ℝ) M)) h80 (by positivity) (by positivity)) ?_
    exact le_of_eq (by ring)
  · intro y hy hn
    rw [isCoprime_natCast_iff hq]
    obtain ⟨hy1,_,_,_,_,hrough⟩ := typeIIAlphaSpec_support_props hα hzm hz3 _ hn
    by_contra h
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show y.norm.natAbs.gcd q ≠ 1 from h)
    have hu := hrough p (Nat.mem_primeFactors.mpr
      ⟨hp,hpd.trans (Nat.gcd_dvd_left _ _),by omega⟩)
    exact (not_le.mpr ((Nat.le_of_dvd hq (hpd.trans (Nat.gcd_dvd_right _ _))).trans_lt hqz)) hu

lemma large_log_floor {l : ℝ} (hl : 10000000000 ≤ l) :
    l ^ 50 ≤ (⌊l ^ 51⌋₊ : ℝ) := by
  have h : 1 ≤ l ^ 50 := one_le_pow₀ (by linarith)
  have h1 : l ^ 50 + 1 ≤ l ^ 51 := by
    rw [pow_succ]
    nlinarith
  linarith only [h1,Nat.lt_floor_add_one (l ^ 51)]

lemma eventual_data (A δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := ⌊(Real.log X) ^ 30⌋₊
      let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
      let T := ⌊(Real.log X) ^ (max A 51)⌋₊
      ∀ (M : ℕ) (α : ℕ → ℝ),
        ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
        M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo ⌊(Real.log X) ^ 28⌋₊,
          Data X z₀ H T M g α ∧ ⌊(Real.log X) ^ A⌋₊ ≤ T := by
  let B : ℝ := max A 51
  have hB : 51 ≤ B := le_max_right _ _
  obtain ⟨W,hW,hSW⟩ := setup_sw B (by linarith)
  obtain ⟨Y,hY,hBrun⟩ := subRoughs_density_approx
  obtain ⟨U,hU⟩ := eventually_atTop.mp
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (a := B * 48) (s := δ / 100) (by positivity))
  let V : ℕ := ⌈Real.exp 10000000000⌉₊
  refine ⟨max (max W Y) (max V ⌈U⌉₊), (hW.trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
  intro X hX
  obtain ⟨hWY,hVU⟩ := max_le_iff.mp hX
  obtain ⟨hw,hy⟩ := max_le_iff.mp hWY
  obtain ⟨hv,hu⟩ := max_le_iff.mp hVU
  have hx := hW.trans hw
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hx0 : (0 : ℝ) < X := by linarith
  let l := Real.log X
  have hl : 10000000000 ≤ l := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 10000000000)
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hv))
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
  let T := ⌊l ^ B⌋₊
  have htl : (T : ℝ) ≤ l ^ B := Nat.floor_le (by positivity)
  have hlt : l ^ 50 ≤ (T : ℝ) := by
    refine (large_log_floor hl).trans (Nat.cast_le.mpr (Nat.floor_mono ?_))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num; exact hB)
  have ht : 16 ≤ T := by
    have h := (le_self_pow₀ hl1 (by decide : 50 ≠ 0)).trans hlt
    exact_mod_cast (by linarith : (16 : ℝ) ≤ T)
  have hth : T ^ 48 ≤ H := by
    apply Nat.le_floor
    rw [Nat.cast_pow]
    have hr : l ^ (B * 48) ≤ (X : ℝ) ^ (δ / 100) :=
      hU X ((Nat.le_ceil U).trans (Nat.cast_le.mpr hu))
    rw [Real.rpow_mul hl0.le, show (48 : ℝ) = ((48 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hr
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) htl 48).trans hr
  have hT := (le_self_pow₀ (by omega : 1 ≤ T) (by decide : 48 ≠ 0)).trans hth
  have hH : 1 ≤ H := by omega
  have hh : (H : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 50) :=
    (Nat.floor_le (by positivity : 0 ≤ (X : ℝ) ^ (δ / 100))).trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have hp : H ≤ boxP1 X := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (boxP1_ge_rpow_quarter_div_8 hx)
    have h8 : (8 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 50) := by
      have h8' : (8 : ℝ) ≤ H := by exact_mod_cast (by omega : 8 ≤ H)
      exact h8'.trans hh
    rw [le_div_iff₀ (by norm_num)]
    refine (mul_le_mul hh h8 (by norm_num) (by positivity)).trans ?_
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have htz : T ^ 48 ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 200)⌋₊ :=
    hth.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)))
  dsimp only
  intro M α hlo hhi hα g hg
  have hM : ⌊(X : ℝ) ^ ((1 : ℝ) / 4)⌋₊ ≤ M :=
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (1 : ℝ) / 4 ≤ 1 / 4 + δ))).trans hlo
  have hMX : M ≤ X := hhi.trans (Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (1 : ℝ) / 2 - δ ≤ 1)).trans_eq (Real.rpow_one _)))
  have htm := htz.trans ((Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (1 : ℝ) / 200 ≤ 1 / 4))).trans hM)
  obtain ⟨hg1,hg2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1
  have hgt : g ≤ T := hg2.trans (Nat.floor_mono (by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl1 (by norm_num; linarith)))
  have hq (d : ℕ) (hd : 2 ≤ d) (hdt : d ≤ T) :=
    hSW X hw T (by omega) htl htz M hM hMX α hα (8 * g * d) (by
      exact Nat.succ_le_of_lt (by positivity)) (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 4 ∣ 8) g) d)
      (by rw [pow_succ, sq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hgt) hdt)
  refine ⟨⟨hx,hl,show 10 ≤ T by omega,htm,hMX,hα,hg1,hgt,hlt,hlt.trans (Nat.cast_le.mpr hT),
    by omega,hT.trans hp,hp,hBrun X hy H hH hh,
    fun d hd hdt => (hq d hd hdt).1,fun d hd hdt => (hq d hd hdt).2⟩,
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _))⟩

/-- The small moduli may depend on the first Gaussian integer. -/
theorem subset_bound (A δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := ⌊(Real.log X) ^ 30⌋₊
      let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
      ∀ (M : ℕ) (α : ℕ → ℝ),
        ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
        M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo ⌊(Real.log X) ^ 28⌋₊,
        ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 →
        ∀ S : GaussianInt → Finset ℕ, (∀ x, ∀ d ∈ S x, d ≤ ⌊(Real.log X) ^ A⌋₊) →
          |selectedSum X z₀ H M g α z (fun x => select (S x) x)| ≤
            (1 / 8 * ((M : ℝ) ^ 2 / (Real.log X) ^ 16)) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨N,hN,h⟩ := eventual_data A δ hδ hδ'
  refine ⟨N,hN,?_⟩
  intro X hX
  dsimp only
  intro M α hlo hhi hα g hg z hz S hS
  obtain ⟨a, hAT⟩ := h X hX M α hlo hhi hα g hg
  let U (x : GaussianInt) := (S x).filter (fun d => 2 ≤ d ∧ Odd d ∧ Squarefree d)
  have he : (fun x => select (S x) x) = (fun x => select (U x) x) := by
    funext x y
    ext d
    simp only [select, Finset.mem_filter, U]
    refine ⟨fun ⟨hd,hm⟩ => ⟨hd,hm,?_⟩, fun h => ⟨h.1,h.2.1⟩⟩
    obtain ⟨hm,hs,h2⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdv,hne⟩ := Nat.mem_divisors.mp hm
    have hno : (detIm x y).natAbs ≠ 0 := by
      intro he
      simp [oddPart,he] at hne
    have ho : Odd (oddPart x y) := by
      have hh : ¬ 2 ∣ oddPart x y := Nat.not_dvd_ordCompl Nat.prime_two hno
      exact Nat.odd_iff.mpr (by omega)
    exact ⟨h2, ho.of_dvd_nat hdv, hs⟩
  rw [he]
  exact finite_bound a (A := U) (fun _ _ hd => (Finset.mem_filter.mp hd).2)
    (fun x d hd => (hS x d (Finset.mem_filter.mp hd).1).trans hAT) z hz

def low (D : ℕ) (x y : GaussianInt) := (admissible x y).filter fun d => d ≤ D

/-- The full contribution of all odd squarefree moduli from 2 through D. -/
theorem low_bound (A δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := ⌊(Real.log X) ^ 30⌋₊
      let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
      ∀ (M : ℕ) (α : ℕ → ℝ),
        ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
        M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo ⌊(Real.log X) ^ 28⌋₊,
        ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / M →
        ∀ D : ℕ, D ≤ ⌊(Real.log X) ^ A⌋₊ →
          |selectedSum X z₀ H M g α z (low D)| ≤
            (1 / 8 * ((M : ℝ) ^ 2 / (Real.log X) ^ 16)) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨N,hN,h⟩ := subset_bound A δ hδ hδ'
  refine ⟨N,hN,?_⟩
  intro X hX
  dsimp only
  intro M α hlo hhi hα g hg z hz _ D hD
  have he : low D = select (Finset.Iic D) := by funext x y; simp [select,low]
  rw [he]
  exact h X hX M α hlo hhi hα g hg z hz (fun _ => Finset.Iic D) (fun _ d hd => (Finset.mem_Iic.mp hd).trans hD)

def lowResidual {L : ℕ} (s : Finset (Block L)) (B D : ℕ) (x y : GaussianInt) :=
  (residual s B x y).filter fun d => d ≤ D

def highResidual {L : ℕ} (s : Finset (Block L)) (B D : ℕ) (x y : GaussianInt) :=
  (residual s B x y).filter fun d => D < d

lemma residual_split {L : ℕ} (s : Finset (Block L)) (B D : ℕ) (z : ℝ × ℝ) :
    selectedSum X z₀ H M g α z (residual s B) =
      selectedSum X z₀ H M g α z (lowResidual s B D) +
        selectedSum X z₀ H M g α z (highResidual s B D) := by
  unfold selectedSum
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_add]
  congr 1
  simpa only [lowResidual, highResidual, not_le] using
    (Finset.sum_filter_add_sum_filter_not (residual s B x y) (fun d => d ≤ D)
      (fun d => (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ))).symm

theorem residual_low_bound (A δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 1000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₀ := ⌊(Real.log X) ^ 30⌋₊
      let H := ⌊(X : ℝ) ^ (δ / 100)⌋₊
      ∀ (M : ℕ) (α : ℕ → ℝ),
        ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
        M ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo ⌊(Real.log X) ^ 28⌋₊,
        ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / M →
        ∀ D : ℕ, D ≤ ⌊(Real.log X) ^ A⌋₊ → ∀ L B : ℕ, ∀ s : Finset (Block L),
          |selectedSum X z₀ H M g α z (lowResidual s B D)| ≤
            (1 / 8 * ((M : ℝ) ^ 2 / (Real.log X) ^ 16)) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨N,hN,h⟩ := subset_bound A δ hδ hδ'
  refine ⟨N,hN,?_⟩
  intro X hX
  dsimp only
  intro M α hlo hhi hα g hg z hz _ D hD L B s
  let S (x : GaussianInt) := (Finset.Iic D).filter fun d =>
    part x d ≤ B ∧ ¬ ∃ v ∈ s, part x d = v.b ∧ d / v.b ∈ v.A
  have he : lowResidual s B D = fun x => select (S x) x := by
    funext x y
    ext d
    by_cases hd : d ∈ admissible x y <;>
      simp [lowResidual,residual,remaining,block,blockDivisors,select,S,hd]
    tauto
  rw [he]
  exact h X hX M α hlo hhi hα g hg z hz S
    (fun _ _ hd => (Finset.mem_Iic.mp (Finset.mem_filter.mp hd).1).trans hD)

def HighBudget (A : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ ε > 0, ∃ η > 0, ∀ C > 0, ∀ Cτ > 0,
        ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
          let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
          let H := Nat.floor ((X : ℝ) ^ (δ / 100))
          let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
          ∀ (M : ℕ) (α : ℕ → ℝ),
            Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
            M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
            TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo G₀,
            ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) →
            ∃ D : ℕ, D ≤ ⌊(Real.log X) ^ A⌋₊ ∧ ∃ L : ℕ, ∃ s : Finset (Block L), ∃ R : ℝ,
              Nat.sqrt (2 * M) ≤ L ∧ Separated s ∧
              |selectedSum X z₀ H M g α z (highResidual s (tailCutoff X L Cτ η) D)| ≤ R / (boxP1 X : ℝ) ^ 2 ∧
              R + z8EvenOdd.card * (∑ v ∈ s, v.cost C ε) ≤
                5 / 8 * ((M : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 16)


theorem small_part_of_high {A : ℝ} (high : HighBudget A) : SmallPartBudget := by
  intro δ hδ hδ'
  obtain ⟨N,hN,hlow⟩ := residual_low_bound A δ hδ hδ'
  obtain ⟨ε,he,η,hn,h⟩ := high δ hδ hδ'
  refine ⟨ε,he,η,hn,?_⟩
  intro C hC Cτ hCτ
  obtain ⟨Y,_,hhi⟩ := h C hC Cτ hCτ
  refine ⟨max N Y,hN.trans (le_max_left _ _),?_⟩
  intro X hX
  dsimp only
  intro M α hm hm' hα g hg z hz hz'
  obtain ⟨D,hD,L,s,R,hL,hs,hr,hc⟩ := hhi X ((le_max_right _ _).trans hX)
    M α hm hm' hα g hg z hz hz'
  have hl := hlow X ((le_max_left _ _).trans hX)
    M α hm hm' hα g hg z hz hz' D hD L (tailCutoff X L Cτ η) s
  refine ⟨L,s,1 / 8 * ((M : ℝ) ^ 2 / (Real.log X) ^ 16) + R,hL,hs,?_,?_⟩
  · rw [residual_split s _ D, add_div]
    exact (abs_add_le _ _).trans (add_le_add hl hr)
  · rw [add_assoc]
    exact (add_le_add le_rfl hc).trans_eq (by ring)

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi.SmallJacobi
