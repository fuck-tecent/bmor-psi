import Conjectures.BenGreen.PyjamaDouble.Part006

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)











namespace OMA.Port25

open Complex ComplexConjugate

section

variable {c ε : ℝ}


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Bp (c ε : ℝ) : ℕ := (Kp c ε + 1) ^ 5

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma one_le_Bp : 1 ≤ Bp c ε := by unfold Bp; exact Nat.one_le_pow _ _ (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Kp_le_Bp : Kp c ε ≤ Bp c ε := by
  unfold Bp
  calc Kp c ε ≤ Kp c ε + 1 := Nat.le_succ _
    _ = (Kp c ε + 1) ^ 1 := (pow_one _).symm
    _ ≤ (Kp c ε + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Gp_le_Kp : Gp c ε ≤ Kp c ε := by
  unfold Kp
  have hG := (Gp_ge (c := c) (ε := ε)).2
  calc Gp c ε = Gp c ε ^ 1 := (pow_one _).symm
    _ ≤ Gp c ε ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Gp_le_Bp : Gp c ε ≤ Bp c ε := Gp_le_Kp.trans Kp_le_Bp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Bp_lt_pow : (Bp c ε : ℝ) < 65 ^ Bp c ε := by
  have h : Bp c ε < 65 ^ Bp c ε := Nat.lt_pow_self (by norm_num)
  exact_mod_cast h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Lp_le : (Lp c ε : ℝ) ≤ 65 ^ Bp c ε := by
  have h1 := commonDen_le (Kp c ε)
  have h2 : 4 * 65 ^ Kp c ε ≤ 65 ^ (Kp c ε + 1) := by rw [pow_succ]; omega
  have h3 : (4 * 65 ^ Kp c ε) ^ ((Kp c ε + 1) ^ 4) ≤ 65 ^ Bp c ε := by
    calc (4 * 65 ^ Kp c ε) ^ ((Kp c ε + 1) ^ 4) ≤ (65 ^ (Kp c ε + 1)) ^ ((Kp c ε + 1) ^ 4) :=
          Nat.pow_le_pow_left h2 _
      _ = 65 ^ Bp c ε := by rw [← pow_mul, Bp]; ring_nf
  have h4 : Lp c ε ≤ 65 ^ Bp c ε := by unfold Lp; exact h1.trans h3
  exact_mod_cast h4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Hp_le : Hp c ε ≤ 65 ^ Bp c ε := by
  unfold Hp
  have h1 : Real.sqrt 65 ≤ 65 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc Real.sqrt 65 ^ Kp c ε ≤ 65 ^ Kp c ε := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 _
    _ ≤ 65 ^ Bp c ε := pow_le_pow_right₀ (by norm_num) Kp_le_Bp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Rp_le : Rp c ε ≤ 65 ^ (2 * Bp c ε + 1) := by
  unfold Rp
  have hL := Lp_le (c := c) (ε := ε)
  have hH := Hp_le (c := c) (ε := ε)
  have hH0 : 0 ≤ Hp c ε := le_trans zero_le_one Hp_ge_one
  have hpow : (65 : ℝ) ^ (2 * Bp c ε + 1) = 65 * (65 ^ Bp c ε * 65 ^ Bp c ε) := by
    rw [pow_succ, two_mul, pow_add]; ring
  have h1 : (1 : ℝ) ≤ 65 ^ Bp c ε := one_le_pow₀ (by norm_num)
  have h2 : 2 * (Lp c ε : ℝ) * Hp c ε ≤ 2 * (65 ^ Bp c ε * 65 ^ Bp c ε) := by
    have : (Lp c ε : ℝ) * Hp c ε ≤ 65 ^ Bp c ε * 65 ^ Bp c ε := by
      apply mul_le_mul hL hH hH0 (by positivity)
    nlinarith
  rw [hpow]
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma inv_ε_le : 1 / ε ≤ Bp c ε := by
  obtain ⟨_, _, h1, _⟩ := X0_ge (c := c) (ε := ε)
  have h2 := (Gp_ge (c := c) (ε := ε)).1
  have h3 : (Gp c ε : ℝ) ≤ Bp c ε := by exact_mod_cast Gp_le_Bp
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cη_le : c * ηKL c ε ^ (-5 : ℝ) ≤ Bp c ε := by
  obtain ⟨_, _, _, h1⟩ := X0_ge (c := c) (ε := ε)
  have h2 := (Gp_ge (c := c) (ε := ε)).1
  have h3 : (Gp c ε : ℝ) ≤ Bp c ε := by exact_mod_cast Gp_le_Bp
  linarith



set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Q_le_aux {B : ℕ} {R x : ℝ} (hR : R ≤ 65 ^ (2 * B + 1)) (hR0 : 0 ≤ R)
    (hx : x ≤ B) (hx0 : 0 ≤ x) : 128 * R * x + 4 ≤ (65 : ℝ) ^ (3 * B + 3) := by
  have hB : (B : ℝ) < 65 ^ B := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 65)
  have hpow : (65 : ℝ) ^ (3 * B + 3) = 65 ^ 2 * (65 ^ (2 * B + 1) * 65 ^ B) := by
    rw [show 3 * B + 3 = 2 + ((2 * B + 1) + B) by ring, pow_add, pow_add]
  have h1 : (1 : ℝ) ≤ 65 ^ (2 * B + 1) * 65 ^ B := by
    have h1a : (1 : ℝ) ≤ 65 ^ (2 * B + 1) := one_le_pow₀ (by norm_num)
    have h1b : (1 : ℝ) ≤ 65 ^ B := one_le_pow₀ (by norm_num)
    nlinarith
  have h3 : R * x ≤ 65 ^ (2 * B + 1) * 65 ^ B :=
    mul_le_mul hR (hx.trans hB.le) hx0 (by positivity)
  rw [hpow]
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Qp_le (hε : 0 < ε) : Qp c ε ≤ 65 ^ (3 * Bp c ε + 3) := by
  have h := Q_le_aux (B := Bp c ε) (Rp_le (c := c) (ε := ε))
    (by linarith [(Rp_ge (c := c) (ε := ε)).1]) (inv_ε_le (c := c) (ε := ε)) (by positivity)
  unfold Qp
  calc 128 * Rp c ε / ε + 4 = 128 * Rp c ε * (1 / ε) + 4 := by ring
    _ ≤ _ := h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma X_le_aux {B : ℕ} {L H Q : ℝ} (hL : L ≤ 65 ^ B) (hH : H ≤ 65 ^ B)
    (hQ : Q ≤ 65 ^ (3 * B + 3)) (hL0 : 0 ≤ L) (hH0 : 0 ≤ H) (hQ0 : 0 ≤ Q) :
    2 * L * H * Q ≤ (65 : ℝ) ^ (5 * B + 4) := by
  have hpow : (65 : ℝ) ^ (5 * B + 4) = 65 * (65 ^ B * 65 ^ B * 65 ^ (3 * B + 3)) := by
    rw [show 5 * B + 4 = 1 + (B + B + (3 * B + 3)) by ring, pow_add, pow_add, pow_add, pow_one]
  have h1 : L * H * Q ≤ 65 ^ B * 65 ^ B * 65 ^ (3 * B + 3) :=
    mul_le_mul (mul_le_mul hL hH hH0 (by positivity)) hQ hQ0 (by positivity)
  rw [hpow]
  have h2 : 0 ≤ L * H * Q := by positivity
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Qp_nonneg (hε : 0 < ε) : 0 ≤ Qp c ε := by
  unfold Qp; have := (Rp_ge (c := c) (ε := ε)).1; positivity

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma X_le (hε : 0 < ε) :
    2 * (Lp c ε : ℝ) * Hp c ε * Qp c ε ≤ 65 ^ (5 * Bp c ε + 4) :=
  X_le_aux Lp_le Hp_le (Qp_le (c := c) hε) (by positivity) (le_trans zero_le_one Hp_ge_one)
    (Qp_nonneg (c := c) hε)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma clog_aux {B : ℕ} {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ (65 : ℝ) ^ (5 * B + 4)) :
    Nat.clog 65 (⌈X⌉₊ + 1) ≤ 5 * B + 5 := by
  apply Nat.clog_le_of_le_pow
  have hceil : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one hX0
  have h4 : (1 : ℝ) ≤ 65 ^ (5 * B + 4) := one_le_pow₀ (by norm_num)
  have h3 : (65 : ℝ) ^ (5 * B + 5) = 65 * 65 ^ (5 * B + 4) := by
    rw [show 5 * B + 5 = (5 * B + 4) + 1 by ring, pow_succ]; ring
  have h2 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ ((65 ^ (5 * B + 5) : ℕ) : ℝ) := by
    push_cast
    rw [h3]; linarith
  exact_mod_cast h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hp_le (hε : 0 < ε) : hp c ε ≤ 10 * Bp c ε + 10 := by
  have hX0 : 0 ≤ 2 * (Lp c ε : ℝ) * Hp c ε * Qp c ε := by
    have hH0 : 0 ≤ Hp c ε := le_trans zero_le_one Hp_ge_one
    have hQ0 := Qp_nonneg (c := c) hε
    positivity
  have h := clog_aux hX0 (X_le (c := c) hε)
  unfold hp
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma logb_bound (h : ℕ) : Real.logb 5 (2 * 13 ^ h) ≤ 1 + 2 * h := by
  rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
  have h1 : Real.logb 5 2 ≤ 1 := by
    rw [← Real.logb_self_eq_one (b := 5) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.logb 5 13 ≤ 2 := by
    have : Real.logb 5 25 = 2 := by
      rw [show (25 : ℝ) = 5 ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      norm_num
    rw [← this]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) ≤ h := by positivity
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma T_le_aux {B K h : ℕ} {t : ℝ} (hK : K ≤ B) (hh : h ≤ 10 * B + 10) (ht0 : 0 ≤ t)
    (ht : t ≤ B) (hB1 : 1 ≤ B) :
    (⌈(K : ℝ) + Real.logb 5 (2 * 13 ^ h) + t⌉₊ : ℝ) ≤ 44 * B := by
  have hKr : (K : ℝ) ≤ B := by exact_mod_cast hK
  have hhr : (h : ℝ) ≤ 10 * B + 10 := by exact_mod_cast hh
  have hB1r : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hlog := logb_bound h
  have hlog0 : 0 ≤ Real.logb 5 (2 * 13 ^ h) :=
    Real.logb_nonneg (by norm_num) (by
      have : (1 : ℝ) ≤ 13 ^ h := one_le_pow₀ (by norm_num)
      linarith)
  have hnn : 0 ≤ (K : ℝ) + Real.logb 5 (2 * 13 ^ h) + t := by positivity
  have hT := Nat.ceil_lt_add_one hnn
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Tp_le (hc : 0 ≤ c) (hε : 0 < ε) : (Tp c ε : ℝ) ≤ 44 * Bp c ε := by
  unfold Tp
  exact T_le_aux Kp_le_Bp (hp_le (c := c) hε)
    (by have := ηKL_pos c ε; positivity) (cη_le (c := c) (ε := ε)) one_le_Bp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma U_le_aux {B : ℕ} {ε R : ℝ} (hB1 : 1 ≤ B) (hε : 0 < ε) (hiε : 1 / ε ≤ B)
    (hR16 : 16 ≤ R) (hR : R ≤ (65 : ℝ) ^ (2 * B + 1)) :
    3 + 16 * Real.pi / ε + 17 * (4 / ε + 2) * ((Nat.log 2 ⌊R⌋₊ : ℝ) + 1) ≤ 2200 * (B : ℝ) ^ 2 := by
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hfl0 : ⌊R⌋₊ ≠ 0 := by
    have : 16 ≤ ⌊R⌋₊ := Nat.le_floor (by exact_mod_cast hR16)
    omega
  have hlt : ⌊R⌋₊ < 2 ^ (7 * (2 * B + 1)) := by
    have h1 : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le (by linarith)
    have h2 : (65 : ℝ) ^ (2 * B + 1) < 2 ^ (7 * (2 * B + 1)) := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    have h3 : (⌊R⌋₊ : ℝ) < ((2 ^ (7 * (2 * B + 1)) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hlog : Nat.log 2 ⌊R⌋₊ < 7 * (2 * B + 1) := Nat.log_lt_of_lt_pow hfl0 hlt
  have hlogr : (Nat.log 2 ⌊R⌋₊ : ℝ) + 1 ≤ 21 * B := by
    have : Nat.log 2 ⌊R⌋₊ + 1 ≤ 21 * B := by omega
    exact_mod_cast this
  have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
  have h1 : 16 * Real.pi / ε ≤ 51 * B := by
    have : 16 * Real.pi / ε = 16 * Real.pi * (1 / ε) := by ring
    rw [this]
    have hpi0 := Real.pi_pos
    nlinarith
  have h2 : 4 / ε + 2 ≤ 6 * B := by
    have : 4 / ε = 4 * (1 / ε) := by ring
    rw [this]; linarith
  have h3 : 17 * (4 / ε + 2) * ((Nat.log 2 ⌊R⌋₊ : ℝ) + 1) ≤ 17 * (6 * B) * (21 * B) := by
    have h4 : 0 ≤ 4 / ε + 2 := by positivity
    have h5 : 0 ≤ (Nat.log 2 ⌊R⌋₊ : ℝ) + 1 := by positivity
    gcongr
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma card_discSet_le (hε : 0 < ε) (hε1 : ε < 1 / 10) :
    ((discSet ε (Rp c ε)).card : ℝ) ≤ 2200 * (Bp c ε : ℝ) ^ 2 := by
  obtain ⟨_, _, _, hcard⟩ := disc_cover hε hε1 (Rp_ge (c := c) (ε := ε)).1
  exact hcard.trans (U_le_aux one_le_Bp hε inv_ε_le (Rp_ge (c := c) (ε := ε)).1 Rp_le)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma final_aux {B G : ℕ} {m T U : ℝ} (hG : 66 ≤ G) (hB : B ≤ 32 * G ^ 20) (hB1 : 1 ≤ B)
    (hm : m ≤ (2 * (T + 1) ^ 2 + 1) * U) (hT : T ≤ 44 * B) (hT0 : 0 ≤ T)
    (hU : U ≤ 2200 * (B : ℝ) ^ 2) (hU0 : 0 ≤ U) : m ≤ (G : ℝ) ^ 88 := by
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hGr : (66 : ℝ) ≤ G := by exact_mod_cast hG
  have hBG : (B : ℝ) ≤ 32 * (G : ℝ) ^ 20 := by exact_mod_cast hB
  have h1 : (2 * (T + 1) ^ 2 + 1) ≤ 4051 * (B : ℝ) ^ 2 := by
    have : T + 1 ≤ 45 * B := by linarith
    have h2 : (T + 1) ^ 2 ≤ (45 * (B : ℝ)) ^ 2 := by gcongr
    nlinarith
  have h2 : m ≤ 4051 * (B : ℝ) ^ 2 * (2200 * (B : ℝ) ^ 2) := by
    calc m ≤ (2 * (T + 1) ^ 2 + 1) * U := hm
      _ ≤ 4051 * (B : ℝ) ^ 2 * (2200 * (B : ℝ) ^ 2) := by
          apply mul_le_mul h1 hU hU0 (by positivity)
  have h3 : 4051 * (B : ℝ) ^ 2 * (2200 * (B : ℝ) ^ 2) ≤ 10 ^ 7 * (B : ℝ) ^ 4 := by nlinarith
  have h4 : (B : ℝ) ^ 4 ≤ (32 * (G : ℝ) ^ 20) ^ 4 := by gcongr
  have h5 : (10 : ℝ) ^ 7 * (32 * (G : ℝ) ^ 20) ^ 4 ≤ (G : ℝ) ^ 88 := by
    have hG8 : (10 : ℝ) ^ 7 * 32 ^ 4 ≤ (G : ℝ) ^ 8 := by
      calc (10 : ℝ) ^ 7 * 32 ^ 4 ≤ 66 ^ 8 := by norm_num
        _ ≤ (G : ℝ) ^ 8 := by gcongr
    have : (10 : ℝ) ^ 7 * (32 * (G : ℝ) ^ 20) ^ 4 = (10 ^ 7 * 32 ^ 4) * (G : ℝ) ^ 80 := by ring
    rw [this]
    calc (10 ^ 7 * 32 ^ 4) * (G : ℝ) ^ 80 ≤ (G : ℝ) ^ 8 * (G : ℝ) ^ 80 := by gcongr
      _ = (G : ℝ) ^ 88 := by ring
  calc m ≤ 4051 * (B : ℝ) ^ 2 * (2200 * (B : ℝ) ^ 2) := h2
    _ ≤ 10 ^ 7 * (B : ℝ) ^ 4 := h3
    _ ≤ 10 ^ 7 * (32 * (G : ℝ) ^ 20) ^ 4 := by gcongr
    _ ≤ (G : ℝ) ^ 88 := h5

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Bp_le_G (c ε : ℝ) : Bp c ε ≤ 32 * Gp c ε ^ 20 := by
  have hG := (Gp_ge (c := c) (ε := ε)).2
  unfold Bp Kp
  calc (Gp c ε ^ 4 + 1) ^ 5 ≤ (2 * Gp c ε ^ 4) ^ 5 := by
        apply Nat.pow_le_pow_left
        have : 1 ≤ Gp c ε ^ 4 := Nat.one_le_pow _ _ (by omega)
        omega
    _ = 32 * Gp c ε ^ 20 := by ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem minCopies_le_G_pow (hKL : KL57With c) (hc : 0 ≤ c) (hε : 0 < ε) (hε1 : ε < 1 / 10) :
    (minCopies ε : ℝ) ≤ (Gp c ε : ℝ) ^ 88 :=
  final_aux (Gp_ge (c := c) (ε := ε)).2 (Bp_le_G c ε) one_le_Bp
    (minCopies_le_param hKL hε hε1) (Tp_le hc hε) (by positivity)
    (card_discSet_le hε hε1) (by positivity)

end

end OMA.Port25
