import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev045

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.Eq177 -/
section
open Real Finset

namespace Matveev

lemma MData.Valid.G_big {P : MData} (hP : P.Valid) : 185000 ≤ P.G := by
  have h1 := hP.W0N_le_e1G
  have h2 := hP.W0N_ge
  have h3 : P.e1 ≤ 0.0001 := eps1_le_1e4 _ _ hP.hn hP.hκ
  have hG := hP.G_pos
  have h4 : P.e1 * P.G ≤ 0.0001 * P.G := mul_le_mul_of_nonneg_right h3 hG.le
  linarith

lemma MData.Valid.two_n_e1_le {P : MData} (hP : P.Valid) :
    (2 * (P.n : ℝ) - 0.1) * P.e1 ≤ 0.1 := by
  have h := eps1_decay _ _ hP.hn hP.hκ
  have hn := hP.n_ge
  have he1 := hP.e1_pos
  have hq : (15 : ℝ) ≤ ((P.n : ℝ) + 1) * (P.n + 3) := by nlinarith
  have hne : 0 ≤ (P.n : ℝ) * P.e1 := by positivity
  have h' : 15 * ((P.n : ℝ) * P.e1) ≤ ((P.n : ℝ) + 1) * (P.n + 3) * ((P.n : ℝ) * P.e1) :=
    mul_le_mul_of_nonneg_right hq hne
  have e : ((P.n : ℝ) + 1) * (P.n + 3) * ((P.n : ℝ) * P.e1) =
      (P.n : ℝ) * (P.n + 1) * (P.n + 3) * eps1 P.n P.κ := by unfold MData.e1; ring
  have : (2 * (P.n : ℝ) - 0.1) * P.e1 ≤ 2 * ((P.n : ℝ) * P.e1) := by nlinarith
  linarith

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

def LamSmall (A : AuxSetup K ι) (a : ι → ℝ) (s ν : ℕ) : Prop :=
  A.P.R s ν * (A.P.L / a A.j₀ * ‖A.Lam‖) *
      exp (((A.P.Xset s ν).card * ((A.P.T s : ℝ) + 1)) * (((A.P.n : ℝ) + 0.53) / A.P.κ) +
        3 * ((A.P.Xset s ν).card * ((A.P.T s : ℝ) + 1)) / A.P.eta +
        ((A.P.Xset s ν).card * ((A.P.T s : ℝ) + 1)) * log (2 * exp 1) +
        ((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) + 1) *
      (((A.P.Xset s ν).card * ((A.P.T s : ℝ) + 1)) * ((A.P.T s : ℝ) + 1) + 1) ≤ 1

lemma final177 {n N D G e1 Lz c J κY : ℝ} (hzL : Lz ≤ n * N) (hc : c ≤ 2 * G + 0.4 * (e1 * G))
    (hJ : J ≤ (2 * n - 1) * (e1 * G) / 2) (hne1 : (2 * n - 0.1) * e1 ≤ 0.1)
    (h4 : 4 * D * G ≤ N) (hκY : κY ≤ 6 - N * (n + 0.53)) (hG : 185000 ≤ G) (hD : 1 ≤ D)
    (_he1 : 0 ≤ e1) : Lz + D * (c + J) + D * (n * e1 * G) + κY < 0 := by
  have hG0 : 0 ≤ G := by linarith
  have hp : (2 * n - 0.1) * e1 * G ≤ 0.1 * G := mul_le_mul_of_nonneg_right hne1 hG0
  have h1 : c + J + n * e1 * G ≤ 2.1 * G := by linarith
  have h2 : D * (c + J + n * e1 * G) ≤ D * (2.1 * G) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hDG : G ≤ D * G := le_mul_of_one_le_left hG0 hD
  have e : D * (c + J) + D * (n * e1 * G) = D * (c + J + n * e1 * G) := by ring
  nlinarith

set_option maxHeartbeats 4000000 in 

theorem Hyp.phiS_eq_zero_177 (hA : A.Hyp a) {s ν : ℕ} (hs : s ≤ A.P.S) (hν : ν + 1 ≤ A.P.n)
    (M : ℕ) (hM : M ≤ A.P.M0) (X : ℕ) (hX : 1 ≤ X) (hXc : (X : ℝ) = (A.P.Xset s ν).card)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hnodes : ∀ k < X, ∃ x : ℤ, (x : ℝ) = apPt X δ k ∧
      ∀ m' : ι → ℕ, ∑ j, m' j ≤ M → A.phiS s x m' = 0)
    (m : ι → ℕ) (hmT : ∑ j, m j + A.P.T s ≤ M) (z : ℤ) (hzn : ∀ k < X, (z : ℝ) ≠ apPt X δ k)
    {z₀ : ℝ} (hzz : |(z : ℝ)| ≤ z₀) (hz₀ : (X : ℝ) / 2 * δ ≤ z₀) (hz₀X : z₀ ≤ X)
    (hzδ : z₀ ≤ δ * X) (hp : A.p ≠ 0)
    (hLp : log (wLen (fun u ↦ (A.P.qw u)⁻¹) A.p) ≤ A.P.D * (A.P.n * A.P.e1 * A.P.G))
    (hL₀c : (A.L₀.card : ℝ) ≤ A.P.Xc + 1) (hκ : A.kapSigma = A.P.κ)
    (hΛ : A.LamSmall a s ν) :
    A.phiS s z m = 0 := by
  
  set T := A.P.T s with hTdef
  set R := A.P.R s ν with hRdef
  set η := A.P.eta with hηdef
  set d := ((2 : ℝ) ^ s)⁻¹ * (A.P.L / η) with hd
  set k := A.P.L / a A.j₀ * ‖A.Lam‖ with hk
  set W := R * k with hW
  set N : ℝ := (X : ℝ) * ((T : ℝ) + 1) with hN
  set κ : ℝ := (A.P.κ : ℝ) with hκdef
  set q : ℝ := ((A.P.n : ℝ) + 0.53) / κ with hq
  have hNc : ((X * (T + 1) : ℕ) : ℝ) = N := by rw [hN]; push_cast; ring
  
  have hL := A.hP.L_nonneg
  have hL1 : 1 ≤ A.P.L := by
    unfold MData.L; rw [le_div_iff₀ A.hP.c1_pos]; linarith [A.hP.c1_le_mu]
  have hLpos : 0 < A.P.L := by linarith
  have hκ12 : κ = 1 ∨ κ = 2 := by
    rcases A.hP.hκ with h | h <;> [left; right] <;> rw [hκdef, h] <;> norm_num
  have hκ0 : 0 < κ := by rcases hκ12 with h | h <;> rw [h] <;> norm_num
  have hκ2 : κ ≤ 2 := by rcases hκ12 with h | h <;> rw [h] <;> norm_num
  have hn := A.hP.n_ge
  have hq0 : 0 < q := by rw [hq]; positivity
  have hlogη : log η = 1 + q := by
    rw [hηdef, hq]; unfold MData.eta etaP; rw [log_exp]
  have hη0 : 0 < η := by rw [hηdef]; unfold MData.eta etaP; positivity
  have hη2 : 2 ≤ η := by
    have : (1 : ℝ) + q ≥ 1 := by linarith
    have h := add_one_le_exp (1 + q)
    have : η = exp (1 + q) := by rw [← hlogη, exp_log hη0]
    rw [this]; linarith
  have ha0 := hA.ha A.j₀
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hT1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hN0 : 0 < N := by rw [hN]; positivity
  
  have hLT : A.P.L < 2 ^ s * ((T : ℝ) + 1) := by
    have h := MData.lt_T_add_one (P := A.P) s
    have e : ((2 : ℝ) ^ s)⁻¹ * A.P.mu / A.P.c1 = ((2 : ℝ) ^ s)⁻¹ * A.P.L := by
      unfold MData.L; ring
    rw [e, inv_mul_lt_iff₀ (by positivity)] at h
    exact h
  
  have hR : R = 2 ^ s * η * X * ((T : ℝ) + 1) / A.P.L := by
    rw [hRdef]; unfold MData.R; rw [← hXc]
  have hRd : R * d = N := by
    rw [hR, hd, hN]; field_simp
  have hXR : (X : ℝ) * η ≤ R := by
    rw [hR, le_div_iff₀ hLpos]
    have : (X : ℝ) * η * A.P.L ≤ (X : ℝ) * η * (2 ^ s * ((T : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hLT.le (by positivity)
    linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hXR
  have hz₀0 : 0 ≤ z₀ := (abs_nonneg _).trans hzz
  have hz₀R : z₀ * η ≤ R := le_trans (mul_le_mul_of_nonneg_right hz₀X hη0.le) hXR
  have hz₀lt : z₀ < R := by nlinarith
  have hzR : |(z : ℝ)| ≤ R := by linarith
  have hm : ∑ j, m j ≤ A.P.M0 := by omega
  
  have hY := hA.fS_add_delta0_le (A.hP.polyOK_R hs hν) M hM X T hX hδ hδ2 hnodes m hmT hzn hzz hz₀ hz₀lt
  set Y₁ := R / (R - z₀) * ((z₀ / R) ^ (X * (T + 1)) * exp (R * (d + k))) with hY₁
  set Y₂ := X * ((T : ℝ) + 1) * (((T : ℝ) + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀) *
    (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) with hY₂
  set Y₃ := exp (z₀ * d) * A.errX a s z₀ with hY₃
  
  have hY₁le : Y₁ ≤ 2 * exp (-(N * q)) * exp W := by
    have h1 : R / (R - z₀) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 : (z₀ / R) ^ (X * (T + 1)) ≤ exp (-(N * (1 + q))) := by
      have hzR' : z₀ / R ≤ η⁻¹ := by
        rw [div_le_iff₀ hR0, inv_mul_eq_div, le_div_iff₀ hη0]; linarith
      calc (z₀ / R) ^ (X * (T + 1)) ≤ η⁻¹ ^ (X * (T + 1)) :=
            pow_le_pow_left₀ (by positivity) hzR' _
        _ = exp (-(N * (1 + q))) := by
            rw [inv_pow, ← exp_log hη0, ← exp_nat_mul, ← exp_neg, hlogη, hNc]
    have h3 : exp (R * (d + k)) = exp N * exp W := by
      rw [← exp_add, mul_add, hRd, hW]
    calc Y₁ ≤ 2 * (exp (-(N * (1 + q))) * exp (R * (d + k))) := by
          rw [hY₁]; gcongr
      _ = 2 * exp (-(N * q)) * exp W := by
          rw [h3]
          have e : exp (-(N * (1 + q))) * (exp N * exp W) = exp (-(N * q)) * exp W := by
            rw [← mul_assoc, ← exp_add]; congr 2; ring
          rw [e]; ring
  
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hz₀η : z₀ ≤ R / η := by rw [le_div_iff₀ hη0]; exact hz₀R
  have hz₀d : z₀ * d ≤ N / η := by
    have e : N / η = R / η * d := by rw [← hRd]; ring
    rw [e]; exact mul_le_mul_of_nonneg_right hz₀η hd0
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hz₀k : z₀ * k ≤ W := by rw [hW]; exact mul_le_mul_of_nonneg_right hz₀lt.le hk0
  have hErr : A.errX a s z₀ ≤ exp (2 * (N / η)) * (W * exp W) := by
    unfold errX
    rw [abs_of_nonneg hz₀0]
    have e1 : z₀ * (A.P.L / a A.j₀) * ‖A.Lam‖ = z₀ * k := by rw [hk]; ring
    rw [e1]
    have h1 : z₀ * (2 * d) ≤ 2 * (N / η) := by nlinarith
    have h0 : 0 ≤ z₀ * k := by positivity
    rw [← hd]
    gcongr
  
  have hΛ' : W * exp (N * q + 3 * N / η + N * log (2 * exp 1) + d + 1) *
      (N * ((T : ℝ) + 1) + 1) ≤ 1 := by
    have h := hΛ
    unfold LamSmall at h
    rw [← hXc] at h
    exact h
  have hK1 : 1 ≤ exp (N * q + 3 * N / η + N * log (2 * exp 1) + d + 1) *
      (N * ((T : ℝ) + 1) + 1) := by
    have hl : 0 ≤ log (2 * exp 1) := log_nonneg (by have := add_one_le_exp (1 : ℝ); linarith)
    have h1 : 1 ≤ exp (N * q + 3 * N / η + N * log (2 * exp 1) + d + 1) :=
      one_le_exp (by positivity)
    have h2 : 1 ≤ N * ((T : ℝ) + 1) + 1 := by
      have : 0 ≤ N * ((T : ℝ) + 1) := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hW1 : W ≤ 1 := by
    calc W = W * 1 := (mul_one W).symm
      _ ≤ W * (exp (N * q + 3 * N / η + N * log (2 * exp 1) + d + 1) *
          (N * ((T : ℝ) + 1) + 1)) := mul_le_mul_of_nonneg_left hK1 hW0
      _ ≤ 1 := by rw [← mul_assoc]; exact hΛ'
  have hexpW : exp W ≤ exp 1 := exp_le_exp.mpr hW1
  have h2e : (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1)) ≤ exp (N * log (2 * exp 1)) := by
    have hr : 2 * exp 1 * z₀ / (δ * X) ≤ 2 * exp 1 := by
      rw [div_le_iff₀ (by positivity)]
      have := exp_pos 1
      nlinarith
    calc (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1)) ≤ (2 * exp 1) ^ (X * (T + 1)) :=
          pow_le_pow_left₀ (by positivity) hr _
      _ = exp (N * log (2 * exp 1)) := by
          rw [← hNc, ← exp_log (show (0 : ℝ) < 2 * exp 1 by positivity), ← exp_nat_mul,
            log_exp]
  have hY23 : Y₂ + Y₃ ≤ exp (-(N * q)) := by
    have hE0 : 0 ≤ A.errX a s z₀ := by
      unfold errX; rw [abs_of_nonneg hz₀0]; positivity
    have hY₂le : Y₂ ≤ N * ((T : ℝ) + 1) * (exp (N / η) * exp d *
        (exp (2 * (N / η)) * (W * exp 1)) * exp (N * log (2 * exp 1))) := by
      rw [hY₂, ← hN]
      have : N * (((T : ℝ) + 1) * (exp (z₀ * d) * exp d * A.errX a s z₀) *
          (2 * exp 1 * z₀ / (δ * X)) ^ (X * (T + 1))) ≤
          N * (((T : ℝ) + 1) * (exp (N / η) * exp d * (exp (2 * (N / η)) * (W * exp 1))) *
            exp (N * log (2 * exp 1))) := by
        gcongr
        exact hErr.trans (by gcongr)
      linarith
    have hY₃le : Y₃ ≤ exp (N / η) * (exp (2 * (N / η)) * (W * exp 1)) := by
      rw [hY₃]
      gcongr
      exact hErr.trans (by gcongr)
    have hsum : Y₂ + Y₃ ≤ W * exp (3 * N / η + N * log (2 * exp 1) + d + 1) *
        (N * ((T : ℝ) + 1) + 1) := by
      have e1 : exp (N / η) * exp d * (exp (2 * (N / η)) * (W * exp 1)) *
          exp (N * log (2 * exp 1)) = W * exp (3 * N / η + N * log (2 * exp 1) + d + 1) := by
        rw [show 3 * N / η + N * log (2 * exp 1) + d + 1 =
          N / η + d + 2 * (N / η) + 1 + N * log (2 * exp 1) by ring]
        rw [exp_add, exp_add, exp_add, exp_add]; ring
      have e2 : exp (N / η) * (exp (2 * (N / η)) * (W * exp 1)) ≤
          W * exp (3 * N / η + N * log (2 * exp 1) + d + 1) := by
        have hl : 0 ≤ log (2 * exp 1) := log_nonneg (by have := add_one_le_exp (1 : ℝ); linarith)
        have : exp (N / η) * (exp (2 * (N / η)) * (W * exp 1)) =
            W * exp (3 * N / η + 1) := by
          rw [show 3 * N / η + 1 = N / η + 2 * (N / η) + 1 by ring, exp_add, exp_add]; ring
        rw [this]
        gcongr
        have : 0 ≤ N * log (2 * exp 1) := by positivity
        linarith
      rw [e1] at hY₂le
      have e4 : W * exp (3 * N / η + N * log (2 * exp 1) + d + 1) * (N * ((T : ℝ) + 1) + 1) =
          N * ((T : ℝ) + 1) * (W * exp (3 * N / η + N * log (2 * exp 1) + d + 1)) +
            W * exp (3 * N / η + N * log (2 * exp 1) + d + 1) := by ring
      linarith [hY₃le.trans e2]
    have h1e : exp (-(N * q)) * exp (N * q) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have hsplit : exp (N * q + 3 * N / η + N * log (2 * exp 1) + d + 1) =
        exp (N * q) * exp (3 * N / η + N * log (2 * exp 1) + d + 1) := by
      rw [← exp_add]; congr 1; ring
    have e3 : W * exp (3 * N / η + N * log (2 * exp 1) + d + 1) * (N * ((T : ℝ) + 1) + 1) =
        exp (-(N * q)) * (W * exp (N * q + 3 * N / η + N * log (2 * exp 1) + d + 1) *
          (N * ((T : ℝ) + 1) + 1)) := by
      rw [hsplit]
      linear_combination (-(W * exp (3 * N / η + N * log (2 * exp 1) + d + 1) *
        (N * ((T : ℝ) + 1) + 1))) * h1e
    rw [e3] at hsum
    calc Y₂ + Y₃ ≤ _ := hsum
      _ ≤ exp (-(N * q)) * 1 := mul_le_mul_of_nonneg_left hΛ' (exp_pos _).le
      _ = exp (-(N * q)) := mul_one _
  
  set Y := Y₁ + Y₂ + Y₃ with hYdef
  have hz₀pos : 0 < z₀ := lt_of_lt_of_le (by positivity) hz₀
  have hY₁0 : 0 < Y₁ := by
    rw [hY₁]
    have : 0 < R - z₀ := by linarith
    positivity
  have hY₂0 : 0 ≤ Y₂ := by
    have hE0 : 0 ≤ A.errX a s z₀ := by
      unfold errX; rw [abs_of_nonneg hz₀0]; positivity
    rw [hY₂]; positivity
  have hY₃0 : 0 ≤ Y₃ := by
    have hE0 : 0 ≤ A.errX a s z₀ := by
      unfold errX; rw [abs_of_nonneg hz₀0]; positivity
    rw [hY₃]; positivity
  have hY0 : 0 < Y := by rw [hYdef]; linarith
  have hYle : Y ≤ 3 * exp 1 * exp (-(N * q)) := by
    have := exp_pos (-(N * q))
    have he1 : 1 ≤ exp 1 := one_le_exp (by norm_num)
    rw [hYdef]
    have h1 : 2 * exp (-(N * q)) * exp W ≤ 2 * exp (-(N * q)) * exp 1 := by gcongr
    have h3 : exp (-(N * q)) ≤ exp 1 * exp (-(N * q)) := le_mul_of_one_le_left this.le he1
    linarith
  have hlogY : log Y ≤ 3 - N * q := by
    have h := log_le_log hY0 hYle
    rw [log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (exp_pos _).ne',
      log_exp, log_exp] at h
    have : log 3 ≤ 2 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  
  have hG := A.hP.G_pos
  have he1 := A.hP.e1_pos
  have hGbig : 185000 ≤ A.P.G := A.hP.G_big
  have hne1 : (2 * (A.P.n : ℝ) - 0.1) * A.P.e1 ≤ 0.1 := A.hP.two_n_e1_le
  have hD1 : 1 ≤ A.P.D := A.hP.hD
  have h4DG : 4 * A.P.D * A.P.G ≤ N := by
    have h := (A.hP.eq115 s ν).1
    rw [← hXc] at h
    have h2 : (4 : ℝ) ≤ 2 ^ (ν + 2) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (ν + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hN]
    have : 0 ≤ A.P.D * A.P.G := by positivity
    have h3 : 4 * (A.P.D * A.P.G) ≤ 2 ^ (ν + 2) * (A.P.D * A.P.G) :=
      mul_le_mul_of_nonneg_right h2 this
    calc 4 * A.P.D * A.P.G = 4 * (A.P.D * A.P.G) := by ring
      _ ≤ 2 ^ (ν + 2) * (A.P.D * A.P.G) := h3
      _ = 2 ^ (ν + 2) * A.P.D * A.P.G := by ring
      _ ≤ _ := h
  
  have hlogc : log A.cTerm ≤ 2 * A.P.G + 0.4 * (A.P.e1 * A.P.G) := by
    have hle : A.cTerm ≤ exp (2 * A.P.G + 0.4 * (A.P.e1 * A.P.G)) := by
      unfold cTerm
      rw [show 2 * A.P.G + 0.4 * (A.P.e1 * A.P.G) = A.P.G + 0.4 * (A.P.e1 * A.P.G) + A.P.G by
        ring, exp_add, exp_add]
      have h1 := exp_pos A.P.G; have h2 := exp_pos (0.4 * (A.P.e1 * A.P.G))
      have : 0 ≤ exp A.P.G * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G := by positivity
      calc 0.01 * exp A.P.G * (1.6 * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G)
          = 0.016 * (exp A.P.G * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G) := by ring
        _ ≤ 1 * (exp A.P.G * exp (0.4 * (A.P.e1 * A.P.G)) * exp A.P.G) := by gcongr; norm_num
        _ = _ := by ring
    have := log_le_log A.cTerm_pos hle
    rwa [log_exp] at this
  
  have hlogJ : log √A.cardJ ≤ (2 * A.P.n - 1) * (A.P.e1 * A.P.G) / 2 := by
    have hJ : A.cardJ = ((A.P.L0 : ℝ) + 1) * A.L₀.card := by
      unfold cardJ; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]; push_cast; ring
    have hJle := A.hP.J_le (Nat.cast_nonneg _) hL₀c
    rw [← hJ] at hJle
    have hJ0 : 0 < A.cardJ := by
      have : Nonempty (Fin (A.P.L0 + 1) × {l // l ∈ A.L₀}) := ⟨(0, ⟨A.v₀, hA.hv₀⟩)⟩
      exact_mod_cast Fintype.card_pos
    rw [log_sqrt hJ0.le]
    have := log_le_log hJ0 hJle
    rw [log_exp] at this
    linarith
  
  have hzL : (A.P.n : ℝ) * (|(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * A.P.L)) ≤ A.P.n * N := by
    have h1 : ((2 : ℝ) ^ s)⁻¹ * A.P.L ≤ (T : ℝ) + 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; exact hLT.le
    have h2 : |(z : ℝ)| * (((2 : ℝ) ^ s)⁻¹ * A.P.L) ≤ X * ((T : ℝ) + 1) :=
      mul_le_mul (hzz.trans hz₀X) h1 (by positivity) (by positivity)
    rw [hN]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  
  have hκY : A.kapSigma * log Y ≤ 6 - N * ((A.P.n : ℝ) + 0.53) := by
    rw [hκ]
    have hκq : κ * q = (A.P.n : ℝ) + 0.53 := by rw [hq]; field_simp
    have h1 := mul_le_mul_of_nonneg_left hlogY hκ0.le
    have h2 : κ * (3 - N * q) = 3 * κ - N * (κ * q) := by ring
    rw [h2, hκq] at h1
    linarith
  have hzc : ((z : ℝ) : ℂ) = (z : ℂ) := by push_cast; rfl
  rw [hzc] at hY
  refine hA.phiS_eq_zero (A.hP.polyOK_R hs hν) z hzR m hm hp hLp hY0 hY ?_
  exact final177 hzL hlogc hlogJ hne1 h4DG hκY hGbig hD1 he1.le

end AuxSetup

end Matveev
end
