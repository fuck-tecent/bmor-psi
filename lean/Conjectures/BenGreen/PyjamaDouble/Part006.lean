import Conjectures.BenGreen.PyjamaDouble.Part005

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)















namespace OMA.Port25

open Complex ComplexConjugate

section Params

variable (c ε : ℝ)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def X0 : ℝ :=
  max (max (20 / ηKL c ε) (2 / δKL c ε)) (max (1 / ε) (c * ηKL c ε ^ (-5 : ℝ)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Gp : ℕ := ⌈X0 c ε⌉₊ + 66

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def up : ℕ := Nat.clog 5 (Gp c ε)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def vp : ℕ := Nat.clog 13 (Gp c ε)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Kp : ℕ := Gp c ε ^ 4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Lp : ℕ := commonDen (Kp c ε)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Hp : ℝ := Real.sqrt 65 ^ Kp c ε

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Rp : ℝ := 2 * Lp c ε * Hp c ε + 16

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Qp : ℝ := 128 * Rp c ε / ε + 4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def hp : ℕ := 2 * Nat.clog 65 (⌈2 * (Lp c ε : ℝ) * Hp c ε * Qp c ε⌉₊ + 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Tp : ℕ :=
  ⌈(Kp c ε : ℝ) + Real.logb 5 (2 * 13 ^ hp c ε) + c * ηKL c ε ^ (-5 : ℝ)⌉₊

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Θp : Finset ℂ := by
  classical
  exact (labels (Tp c ε)).image (fun p => rot p.1 p.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Ωp : Finset ℂ := endgameSet (Θp c ε) (discSet ε (Rp c ε)) (Lp c ε)

end Params

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cnorm_gD (h : ℕ) : ‖(gD h : ℂ)‖ = Real.sqrt 65 ^ h := by
  have e : (gD h : ℂ) = (gPb : ℂ) ^ h * (gQb : ℂ) ^ h := by simp only [gD, map_mul, map_pow]
  rw [e, norm_mul, norm_pow, norm_pow, cnorm_gPb, cnorm_gQb, ← mul_pow,
    ← Real.sqrt_mul (by norm_num)]
  norm_num

section Bounds

variable {c ε : ℝ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma X0_ge :
    20 / ηKL c ε ≤ X0 c ε ∧ 2 / δKL c ε ≤ X0 c ε ∧ 1 / ε ≤ X0 c ε ∧
      c * ηKL c ε ^ (-5 : ℝ) ≤ X0 c ε := by
  unfold X0
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Gp_ge : X0 c ε ≤ Gp c ε ∧ 66 ≤ Gp c ε := by
  constructor
  · unfold Gp; push_cast
    have := Nat.le_ceil (X0 c ε)
    linarith
  · unfold Gp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma up_bounds : Gp c ε ≤ 5 ^ up c ε ∧ 5 ^ up c ε < 5 * Gp c ε := by
  have hG := (Gp_ge (c := c) (ε := ε)).2
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  have hpos : 0 < up c ε := Nat.clog_pos (by norm_num) (by omega)
  have hlt := Nat.pow_pred_clog_lt_self (b := 5) (show 1 < Gp c ε by omega)
  unfold up at hpos ⊢
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 5 (Gp c ε) = m + 1 := ⟨Nat.clog 5 (Gp c ε) - 1, by omega⟩
  rw [hm] at hlt ⊢
  have hlt' : 5 ^ m < Gp c ε := by simpa using hlt
  rw [pow_succ]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma vp_bounds : Gp c ε ≤ 13 ^ vp c ε ∧ 13 ^ vp c ε < 13 * Gp c ε := by
  have hG := (Gp_ge (c := c) (ε := ε)).2
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  have hpos : 0 < vp c ε := Nat.clog_pos (by norm_num) (by omega)
  have hlt := Nat.pow_pred_clog_lt_self (b := 13) (show 1 < Gp c ε by omega)
  unfold vp at hpos ⊢
  obtain ⟨m, hm⟩ : ∃ m, Nat.clog 13 (Gp c ε) = m + 1 := ⟨Nat.clog 13 (Gp c ε) - 1, by omega⟩
  rw [hm] at hlt ⊢
  have hlt' : 13 ^ m < Gp c ε := by simpa using hlt
  rw [pow_succ]
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hK_param :
    (5 ^ up c ε * 13 ^ vp c ε) ^ 2 * Gp c ε ^ 2 < (Kp c ε + 1) ^ 2 := by
  have hG := (Gp_ge (c := c) (ε := ε)).2
  obtain ⟨_, hu⟩ := up_bounds (c := c) (ε := ε)
  obtain ⟨_, hv⟩ := vp_bounds (c := c) (ε := ε)
  set G := Gp c ε
  have hM : 5 ^ up c ε * 13 ^ vp c ε < 65 * G ^ 2 := by
    calc 5 ^ up c ε * 13 ^ vp c ε < (5 * G) * (13 * G) := Nat.mul_lt_mul'' hu hv
      _ = 65 * G ^ 2 := by ring
  have h1 : (5 ^ up c ε * 13 ^ vp c ε) ^ 2 * G ^ 2 < (65 * G ^ 2) ^ 2 * G ^ 2 := by
    have hG0 : 0 < G ^ 2 := by positivity
    have := Nat.pow_lt_pow_left hM (two_ne_zero)
    exact Nat.mul_lt_mul_of_pos_right this hG0
  have h2 : (65 * G ^ 2) ^ 2 * G ^ 2 ≤ G ^ 8 := by
    have : 65 * 65 ≤ G ^ 2 := by nlinarith
    calc (65 * G ^ 2) ^ 2 * G ^ 2 = (65 * 65) * G ^ 6 := by ring
      _ ≤ G ^ 2 * G ^ 6 := Nat.mul_le_mul_right _ this
      _ = G ^ 8 := by ring
  have h3 : G ^ 8 < (Kp c ε + 1) ^ 2 := by
    unfold Kp
    have : G ^ 8 = (G ^ 4) ^ 2 := by ring
    rw [this]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) two_ne_zero
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Hp_ge_one : 1 ≤ Hp c ε := by
  unfold Hp
  exact one_le_pow₀ (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Lp_pos : 0 < Lp c ε := commonDen_pos _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma Rp_ge : 16 ≤ Rp c ε ∧ 2 * (Lp c ε : ℝ) * Hp c ε ≤ Rp c ε := by
  unfold Rp
  have h1 : (0 : ℝ) ≤ 2 * Lp c ε * Hp c ε := by
    have := Hp_ge_one (c := c) (ε := ε)
    positivity
  constructor <;> linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma hp_spec (hε : 0 < ε) : 1 ≤ hp c ε ∧
    2 * (Lp c ε : ℝ) * Hp c ε * Qp c ε < ‖(gD (hp c ε) : ℂ)‖ := by
  set X := 2 * (Lp c ε : ℝ) * Hp c ε * Qp c ε with hX
  have hXpos : 0 < X := by
    have hL : (0 : ℝ) < Lp c ε := by exact_mod_cast Lp_pos
    have hH := Hp_ge_one (c := c) (ε := ε)
    have hQ : 0 < Qp c ε := by
      unfold Qp
      have := (Rp_ge (c := c) (ε := ε)).1
      positivity
    rw [hX]; positivity
  have hceil : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; rw [Nat.ceil_eq_zero] at h0; linarith)
  set m := Nat.clog 65 (⌈X⌉₊ + 1) with hm
  have hm1 : 0 < m := Nat.clog_pos (by norm_num) (by omega)
  constructor
  · unfold hp; rw [← hm]; omega
  · rw [cnorm_gD]
    unfold hp
    rw [← hm, pow_mul, Real.sq_sqrt (by norm_num)]
    have h1 : ⌈X⌉₊ + 1 ≤ 65 ^ m := Nat.le_pow_clog (by norm_num) _
    have h2 : X < ⌈X⌉₊ + 1 := by
      have := Nat.le_ceil X; linarith
    have h3 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ ((65 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith

end Bounds


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem minCopies_le_param {c ε : ℝ} (hKL : KL57With c) (hε : 0 < ε) (hε1 : ε < 1 / 10) :
    (minCopies ε : ℝ) ≤ (2 * ((Tp c ε : ℝ) + 1) ^ 2 + 1) * (discSet ε (Rp c ε)).card := by
  classical
  obtain ⟨hX20, hX2, _, hXc⟩ := X0_ge (c := c) (ε := ε)
  obtain ⟨hGX, hG66⟩ := Gp_ge (c := c) (ε := ε)
  obtain ⟨hu, _⟩ := up_bounds (c := c) (ε := ε)
  obtain ⟨hv, _⟩ := vp_bounds (c := c) (ε := ε)
  obtain ⟨hR16, hRLH⟩ := Rp_ge (c := c) (ε := ε)
  obtain ⟨hh1, hD⟩ := hp_spec (c := c) hε
  obtain ⟨hU1, hU2, hU3, _⟩ := disc_cover hε hε1 hR16
  have hGr : (66 : ℝ) ≤ Gp c ε := by exact_mod_cast hG66
  
  have hconf : ∀ w : ℂ, (∀ θ ∈ Θp c ε, ¬ InStripe ε θ w) →
      ∃ k : GaussianInt, ‖w - (gD (hp c ε) : ℂ) / (Lp c ε : ℂ) * k‖ ≤ Hp c ε := by
    intro w hw
    have hw' : ∀ s t : ℕ, s ≤ Tp c ε → t ≤ Tp c ε → ¬ InStripe ε (rot s t) w := by
      intro s t hs ht
      apply hw
      unfold Θp
      exact Finset.mem_image.mpr ⟨(s, t), mem_labels.mpr ⟨hs, ht⟩, rfl⟩
    exact confinement hKL hε hε1 (by linarith) (by linarith) (by omega) hu hv
      (hK_param (c := c) (ε := ε)) hh1 (Nat.le_ceil _) w hw'
  
  have hcov : ∀ z : ℂ, ∃ v ∈ Ωp c ε, InStripe ε v z := by
    intro z
    unfold Ωp
    refine endgame_cover (Q := Qp c ε) Lp_pos (Θp c ε) (discSet ε (Rp c ε)) hconf ?_ hU1 ?_ hD z
    · intro p hp
      obtain ⟨h1, h2, h3⟩ := hU2 p hp
      exact ⟨h1, h2, by unfold Qp; exact h3⟩
    · intro e he
      exact hU3 e (he.trans hRLH)
  have hunit : ∀ v ∈ Ωp c ε, ‖v‖ = 1 := by
    unfold Ωp
    refine norm_of_mem_endgameSet Lp_pos ?_ ?_
    · intro θ hθ
      unfold Θp at hθ
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hθ
      exact norm_rot _ _
    · intro p hp
      obtain ⟨h1, h2, _⟩ := hU2 p hp
      exact ⟨h1, h2⟩
  have hmin := minCopies_le_of_cover (Ωp c ε) hunit hcov
  have hcard := card_endgameSet_le (Θp c ε) (discSet ε (Rp c ε)) (Lp c ε)
  have hΘ : (Θp c ε).card ≤ (Tp c ε + 1) ^ 2 := by
    unfold Θp
    exact Finset.card_image_le.trans (by rw [card_labels])
  have h1 : (minCopies ε : ℝ) ≤ (Ωp c ε).card := by exact_mod_cast hmin
  have h2 : ((Ωp c ε).card : ℝ) ≤
      2 * (Θp c ε).card * (discSet ε (Rp c ε)).card + (discSet ε (Rp c ε)).card := by
    unfold Ωp; exact_mod_cast hcard
  have h3 : ((Θp c ε).card : ℝ) ≤ ((Tp c ε : ℝ) + 1) ^ 2 := by exact_mod_cast hΘ
  have hU0 : (0 : ℝ) ≤ (discSet ε (Rp c ε)).card := by positivity
  calc (minCopies ε : ℝ) ≤ (Ωp c ε).card := h1
    _ ≤ 2 * (Θp c ε).card * (discSet ε (Rp c ε)).card + (discSet ε (Rp c ε)).card := h2
    _ ≤ 2 * ((Tp c ε : ℝ) + 1) ^ 2 * (discSet ε (Rp c ε)).card + (discSet ε (Rp c ε)).card := by
        gcongr
    _ = (2 * ((Tp c ε : ℝ) + 1) ^ 2 + 1) * (discSet ε (Rp c ε)).card := by ring

end OMA.Port25
