import Mathlib
import Conjectures.Goldbach.GouReciprocalRatiosChowla.SpectralBound

open Complex Real Set Filter Topology MeasureTheory
open scoped BigOperators Classical

namespace GouChowla

noncomputable section

/-! ### Part 1: Full and tail `L¹` bounds for `invZeta(1/2+η+it) * (sincC(ρ*(1/2+η+it)))^m` -/

private lemma integrable_invZeta_sincC_unit {η C_z E ρ : ℝ} {m : ℕ}
    (hC_z : 0 < C_z) (hE : 0 ≤ E) (hρ : 0 < ρ) (hm : E + 2 ≤ (m : ℝ))
    (hcont : Continuous (fun t : ℝ => invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)))
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E) :
    Integrable (fun t : ℝ =>
      invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m) volume := by
  have h1 := integrable_invZeta_sincC_vertical (σ := 1 / 2 + η) (y := 1) hC_z hE hρ zero_lt_one hm
    (by simpa using hcont)
    (fun t => by simpa using hpoly ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) (by simp))
  simpa using h1

lemma invZeta_sincC_L1_tail {η ρ C_z E C₁ U : ℝ} {m : ℕ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hm : E + 2 ≤ (m : ℝ))
    (hρ : 0 < ρ) (hmρ : (m : ℝ) * ρ ≤ 1 / 2)
    (hC_z : 0 < C_z) (hE : 0 ≤ E)
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E)
    (hcont : Continuous (fun x : ℝ => invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)))
    (hC₁ : 0 < C₁)
    (hL1 : ∀ V : ℝ, 2 ≤ V →
      ∫ x in (0 : ℝ)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ C₁ * V)
    (hU : 2 ≤ U) :
    ∫ t in {t : ℝ | U ≤ |t|},
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
      8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)) := by
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hexp1 : Real.exp (ρ * |1 / 2 + η|) ≤ 2 := by
    have harg : ρ * |1 / 2 + η| ≤ 1 / 2 := by
      rw [abs_of_pos (by linarith)]
      have hρ1 : ρ ≤ (m : ℝ) * ρ := le_mul_of_one_le_left hρ.le hm1
      nlinarith
    have hpow : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    exact (Real.exp_le_exp.mpr harg).trans he2
  have hg_int : Integrable (fun t : ℝ =>
      invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m) volume :=
    integrable_invZeta_sincC_unit hC_z hE hρ hm hcont hpoly
  have hpow_int : IntegrableOn (fun t : ℝ =>
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ * |t| ^ (-(m : ℝ))) {t : ℝ | U ≤ |t|} := by
    have hdom_pos : IntegrableOn (fun t : ℝ => (C_z * (2 : ℝ) ^ E) * t ^ (E - (m : ℝ))) (Set.Ici U) := by
      have hlt : E - (m : ℝ) < -1 := by linarith
      have hUpos : 0 < U := by linarith
      exact ((integrableOn_Ioi_rpow_of_lt hlt hUpos).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul _
    have hdom_abs : IntegrableOn (fun t : ℝ => (C_z * (2 : ℝ) ^ E) * |t| ^ (E - (m : ℝ))) {t : ℝ | U ≤ |t|} := by
      have hset : {t : ℝ | U ≤ |t|} = Set.Iic (-U) ∪ Set.Ici U := by
        ext t; simp [le_abs]
        constructor
        · rintro (h | h); exact Or.inr h; exact Or.inl (by linarith)
        · rintro (h | h); exact Or.inr (by linarith); exact Or.inl h
      rw [hset]
      have hp1 : IntegrableOn (fun t : ℝ => (C_z * (2 : ℝ) ^ E) * |t| ^ (E - (m : ℝ))) (Set.Ici U) :=
        hdom_pos.congr_fun (fun t ht => by rw [abs_of_nonneg (by linarith [Set.mem_Ici.mp ht])]) measurableSet_Ici
      have hp2 : IntegrableOn (fun t : ℝ => (C_z * (2 : ℝ) ^ E) * |t| ^ (E - (m : ℝ))) (Set.Iic (-U)) := by
        rw [← integrable_indicator_iff measurableSet_Iic]
        rw [← integrable_indicator_iff measurableSet_Ici] at hp1
        refine hp1.comp_neg.congr (Filter.Eventually.of_forall fun t => ?_)
        dsimp only
        by_cases ht : t ∈ Set.Iic (-U)
        · have ht' : -t ∈ Set.Ici U := by simp at ht ⊢; linarith
          rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht', abs_neg]
        · have ht' : -t ∉ Set.Ici U := by simp at ht ⊢; linarith
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht']
      exact hp2.union hp1
    refine hdom_abs.mono'
      ((hcont.norm.aestronglyMeasurable.mul
        ((continuous_abs.measurable.pow_const (-(m : ℝ))).aestronglyMeasurable)).restrict)
      (ae_restrict_of_forall_mem (measurableSet_le measurable_const continuous_abs.measurable) fun t ht => ?_)
    have habs : U ≤ |t| := ht
    have ht_pos : 0 < |t| := by linarith
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
    have hp : ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_z * (1 + |t|) ^ E := by
      have := hpoly ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) (by simp)
      simpa using this
    have h1t : (1 + |t|) ^ E ≤ (2 : ℝ) ^ E * |t| ^ E := by
      rw [← Real.mul_rpow (by norm_num) ht_pos.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hE
    have hrpow : |t| ^ E * |t| ^ (-(m : ℝ)) = |t| ^ (E - (m : ℝ)) := by
      rw [← Real.rpow_add ht_pos, sub_eq_add_neg]
    calc
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ * |t| ^ (-(m : ℝ))
        ≤ (C_z * ((2 : ℝ) ^ E * |t| ^ E)) * |t| ^ (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_left h1t hC_z.le)) (by positivity)
      _ = (C_z * (2 : ℝ) ^ E) * (|t| ^ E * |t| ^ (-(m : ℝ))) := by ring
      _ = (C_z * (2 : ℝ) ^ E) * |t| ^ (E - (m : ℝ)) := by rw [hrpow]
  have hpt : ∀ t ∈ {t : ℝ | U ≤ |t|},
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
      (2 / ρ) ^ m * (‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ * |t| ^ (-(m : ℝ))) := by
    intro t ht
    have habs : U ≤ |t| := ht
    have ht_ne : t ≠ 0 := by intro h0; rw [h0, abs_zero] at habs; linarith
    rw [norm_mul]
    have hsc := norm_sincC_pow_vertical_le_div (m := m) hρ (1 / 2 + η) ht_ne
    have hsc' : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
        (2 / (ρ * |t|)) ^ m := by
      have harg : (1 / 2 + η : ℂ) + (t : ℂ) * Complex.I =
          ((1 / 2 + η : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; rfl
      rw [harg]
      exact hsc.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right hexp1 (by positivity)) m)
    have hdiv : (2 / (ρ * |t|)) ^ m = (2 / ρ) ^ m * |t| ^ (-(m : ℝ)) := by
      rw [show 2 / (ρ * |t|) = (2 / ρ) * |t|⁻¹ by ring, mul_pow,
        Real.rpow_neg (abs_nonneg t), Real.rpow_natCast, inv_pow]
    rw [hdiv] at hsc'
    calc
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ *
          ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖
        ≤ ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ * ((2 / ρ) ^ m * |t| ^ (-(m : ℝ))) :=
          mul_le_mul_of_nonneg_left hsc' (norm_nonneg _)
      _ = (2 / ρ) ^ m * (‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ * |t| ^ (-(m : ℝ))) := by ring
  have hle1 : ∫ t in {t : ℝ | U ≤ |t|},
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
      (2 / ρ) ^ m * ∫ t in {t : ℝ | U ≤ |t|},
        ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ * |t| ^ (-(m : ℝ)) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hg_int.norm.integrableOn (hpow_int.const_mul _)
      (measurableSet_le measurable_const continuous_abs.measurable) hpt
  have htail := invZeta_L1_tail_bound hm2 hC₁ hcont hL1 hU hpow_int
  calc
    ∫ t in {t : ℝ | U ≤ |t|},
        ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖
      ≤ (2 / ρ) ^ m * (8 * C₁ * U ^ (1 - (m : ℝ))) :=
        hle1.trans (mul_le_mul_of_nonneg_left htail (by positivity))
    _ = 8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)) := by ring

lemma invZeta_sincC_L1_full {η ρ C_z E C₁ : ℝ} {m : ℕ}
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hm : E + 2 ≤ (m : ℝ))
    (hρ : 0 < ρ) (hmρ : (m : ℝ) * ρ ≤ 1 / 2) (hρinv : 2 ≤ 1 / ρ)
    (hC_z : 0 < C_z) (hE : 0 ≤ E)
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E)
    (hcont : Continuous (fun x : ℝ => invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)))
    (hC₁ : 0 < C₁)
    (hL1 : ∀ V : ℝ, 2 ≤ V →
      ∫ x in (0 : ℝ)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ C₁ * V)
    (hL1_sym : ∀ V : ℝ, 0 ≤ V →
      ∫ x in (-V)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ 4 * C₁ * (1 + V)) :
    ∫ t : ℝ,
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
      (16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ) := by
  let V : ℝ := 1 / ρ
  have hVpos : 0 < V := by dsimp [V]; positivity
  have hg_int : Integrable (fun t : ℝ =>
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖) volume :=
    (integrable_invZeta_sincC_unit hC_z hE hρ hm hcont hpoly).norm
  have hcompl : ({t : ℝ | V ≤ |t|} : Set ℝ)ᶜ = Set.Ioo (-V) V := by
    ext t; simp [abs_lt]
  have hsplit := integral_add_compl (s := {t : ℝ | V ≤ |t|})
    (measurableSet_le measurable_const continuous_abs.measurable) hg_int
  rw [← hsplit, hcompl]
  -- Tail `V ≤ |t|`
  have htail := invZeta_sincC_L1_tail hη hηu hm hρ hmρ hC_z hE hpoly hcont hC₁ hL1 hρinv
  have htail_eq : 8 * C₁ * (2 / ρ) ^ m * V ^ (1 - (m : ℝ)) = 8 * (2 : ℝ) ^ m * C₁ * V := by
    have h1 : (2 / ρ) ^ m = (2 : ℝ) ^ m * V ^ (m : ℝ) := by
      dsimp [V]
      rw [show 2 / ρ = 2 * (1 / ρ) by ring, mul_pow, Real.rpow_natCast]
    rw [h1]
    have h2 : V ^ (m : ℝ) * V ^ (1 - (m : ℝ)) = V := by
      rw [← Real.rpow_add hVpos, add_sub_cancel, Real.rpow_one]
    calc
      8 * C₁ * ((2 : ℝ) ^ m * V ^ (m : ℝ)) * V ^ (1 - (m : ℝ))
        = 8 * (2 : ℝ) ^ m * C₁ * (V ^ (m : ℝ) * V ^ (1 - (m : ℝ))) := by ring
      _ = 8 * (2 : ℝ) ^ m * C₁ * V := by rw [h2]
  rw [htail_eq] at htail
  -- Bulk `t ∈ (-V, V)`
  have hexp_le : Real.exp ((m : ℝ) * ρ * |1 / 2 + η|) ≤ 2 := by
    have harg : (m : ℝ) * ρ * |1 / 2 + η| ≤ 1 / 2 := by
      rw [abs_of_pos (by linarith)]; nlinarith
    have hpow : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    exact (Real.exp_le_exp.mpr harg).trans he2
  have hbulk : ∫ t in Set.Ioo (-V) V,
      ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤ 16 * C₁ * V := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : -V ≤ V)]
    have hmono : ∫ t in (-V)..V,
        ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
          (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
        ∫ t in (-V)..V, 2 * ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖ := by
      refine intervalIntegral.integral_mono_on (by linarith : -V ≤ V)
        hg_int.intervalIntegrable
        ((continuous_const.mul hcont.norm).intervalIntegrable (-V) V) fun t _ => ?_
      rw [norm_mul]
      have hsc := norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) t
      have hsc' : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
        simpa using hsc.trans hexp_le
      nlinarith [norm_nonneg (invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))]
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsym := hL1_sym V hVpos.le
    have hV2 : 1 + V ≤ 2 * V := by dsimp [V] at hρinv ⊢; linarith
    nlinarith
  dsimp [V] at htail hbulk ⊢
  linarith

/-! ### Part 2: Four-region bound on each `(k, l)` spectral double integral -/

private lemma oscKernel_continuous_prod {r : ℕ} {δ η X h : ℝ}
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη : 0 < η) (hηu : η ≤ 1 / 16)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) :
    Continuous (fun p : ℝ × ℝ =>
      oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X h (-p.2) (p.1 + p.2)) := by
  let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
  have hXpos : 0 < X := by linarith
  have hhX : 1 + h / X ≤ 2 := by
    have : h / X ≤ 1 := (div_le_one hXpos).mpr (by linarith)
    linarith
  unfold oscKernel
  have hρW : 0 < δ / ((r + 1 : ℕ) : ℝ) := by positivity
  have hW_cont : Continuous W := smoothBump_continuous r (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
  have hsuppW : ∀ u : ℝ, u ∉ Set.Icc (-1 / 4 : ℝ) 1 → W u = 0 := by
    intro u hu
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    have hmul : ((r + 1 : ℕ) : ℝ) * (δ / ((r + 1 : ℕ) : ℝ)) = δ := by field_simp
    rcases hu with hlt | hgt
    · exact smoothBump_eq_zero_of_lt (r + 1) hρW (by rw [hmul]; linarith)
    · have hlog2 : Real.log 2 ≤ 3 / 4 := by have := Real.log_two_lt_d9; linarith
      exact smoothBump_eq_zero_of_gt (r + 1) hρW (by rw [hmul]; linarith)
  have hXpow : Continuous (fun p : ℝ × ℝ =>
      (X : ℂ) ^ ((1 + 2 * η : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I)) := by
    have heq : (fun p : ℝ × ℝ => (X : ℂ) ^ ((1 + 2 * η : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I)) =
        fun p => Complex.exp (Complex.log (X : ℂ) * ((1 + 2 * η : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I)) := by
      funext p; exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hXpos.ne') _
    rw [heq]
    exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_fst.add continuous_snd)).mul continuous_const)))
  refine hXpow.mul ?_
  have hlog_cont : Continuous (fun u : ℝ => Real.log (1 + h / X * Real.exp (-u))) :=
    (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).log
      fun u => ne_of_gt (by change 0 < 1 + h / X * Real.exp (-u); positivity)
  have hint_cont : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      (W q.2 : ℂ) * Complex.exp (((1 + 2 * η : ℂ) + ((q.1.1 + q.1.2 : ℝ) : ℂ) * Complex.I) * (q.2 : ℂ)) *
        shiftPow (h / X) ((1 / 2 + η : ℂ) - ((-q.1.2 : ℝ) : ℂ) * Complex.I) q.2) := by
    unfold shiftPow
    exact (((Complex.continuous_ofReal.comp (hW_cont.comp continuous_snd)).mul
      (Complex.continuous_exp.comp ((continuous_const.add
        ((Complex.continuous_ofReal.comp
          ((continuous_fst.comp continuous_fst).add (continuous_snd.comp continuous_fst))).mul
          continuous_const)).mul (Complex.continuous_ofReal.comp continuous_snd)))).mul
      (Complex.continuous_exp.comp ((continuous_const.sub
        ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst).neg).mul
          continuous_const)).mul
        (Complex.continuous_ofReal.comp (hlog_cont.comp continuous_snd)))))
  refine continuous_of_dominated
    (bound := Set.indicator (Set.Icc (-1 / 4 : ℝ) 1) (fun _ => (40 : ℝ)))
    (fun p => (hint_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun p => Filter.Eventually.of_forall fun u => ?_)
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
    (Filter.Eventually.of_forall fun u => by
      unfold shiftPow
      exact (continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.add ((Complex.continuous_ofReal.comp
          (continuous_fst.add continuous_snd)).mul continuous_const)).mul continuous_const))).mul
        (Complex.continuous_exp.comp ((continuous_const.sub
          ((Complex.continuous_ofReal.comp continuous_snd.neg).mul continuous_const)).mul
          continuous_const)))
  by_cases hu : u ∈ Set.Icc (-1 / 4 : ℝ) 1
  · rw [Set.indicator_of_mem hu, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hWb := smoothBump_bounds (r + 1) hρW 0 (Real.log 2) u
    have hW1 : |W u| ≤ 1 := by rw [abs_of_nonneg hWb.1]; exact hWb.2
    have hre : (((1 + 2 * η : ℂ) + ((p.1 + p.2 : ℝ) : ℂ) * Complex.I) * (u : ℂ)).re = (1 + 2 * η) * u := by
      simp
    rw [hre]
    have hexp2 : Real.exp ((1 + 2 * η) * u) ≤ 10 := by
      have harg : (1 + 2 * η) * u ≤ 2 := by nlinarith [hu.1, hu.2]
      have h2 : Real.exp 2 ≤ 10 := by
        have := Real.exp_one_lt_d9
        have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [heq]; nlinarith [Real.exp_pos 1]
      exact (Real.exp_le_exp.mpr harg).trans h2
    have hsp := norm_shiftPow_le (α := h / X) (s := (1 / 2 + η : ℂ) - ((-p.2 : ℝ) : ℂ) * Complex.I)
      (by positivity) (by simp; linarith) hu.1
    have hsp4 : 1 + 2 * (h / X) ≤ 4 := by linarith
    calc
      |W u| * Real.exp ((1 + 2 * η) * u) *
          ‖shiftPow (h / X) ((1 / 2 + η : ℂ) - ((-p.2 : ℝ) : ℂ) * Complex.I) u‖
        ≤ 1 * 10 * 4 :=
          mul_le_mul (mul_le_mul hW1 hexp2 (Real.exp_nonneg _) zero_le_one)
            (hsp.trans hsp4) (norm_nonneg _) (by norm_num)
      _ = 40 := by norm_num
  · have hW0 : smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2) u = 0 := hsuppW u hu
    rw [Set.indicator_of_notMem hu, hW0]; simp

private lemma spectral_box_integral_bound {F : ℝ × ℝ → ℂ} {iz : ℝ → ℝ}
    {S : Set (ℝ × ℝ)} {a b K A_bd B_bd : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hK : 0 ≤ K) (hA0 : 0 ≤ A_bd)
    (hS_meas : MeasurableSet S) (hsub : S ⊆ Set.Icc (-a) a ×ˢ Set.Icc (-b) b)
    (hF_int : Integrable F volume) (hiz_cont : Continuous iz) (hiz_nn : ∀ t, 0 ≤ iz t)
    (hpt : ∀ p ∈ S, ‖F p‖ ≤ K * (iz p.1 * iz p.2))
    (hA : ∫ t in (-a)..a, iz t ≤ A_bd) (hB : ∫ t in (-b)..b, iz t ≤ B_bd) :
    ∫ p in S, ‖F p‖ ≤ K * (A_bd * B_bd) := by
  let B_box : Set (ℝ × ℝ) := Set.Icc (-a) a ×ˢ Set.Icc (-b) b
  have hint_B : IntegrableOn (fun p : ℝ × ℝ => K * (iz p.1 * iz p.2)) B_box volume := by
    rw [Measure.volume_eq_prod]
    exact ((continuous_const.mul ((hiz_cont.comp continuous_fst).mul
      (hiz_cont.comp continuous_snd))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc))
  have h1 : ∫ p in S, ‖F p‖ ≤ ∫ p in B_box, K * (iz p.1 * iz p.2) :=
    (setIntegral_mono_on hF_int.norm.integrableOn (hint_B.mono_set hsub) hS_meas hpt).trans
      (setIntegral_mono_set hint_B
        (Filter.Eventually.of_forall fun p => mul_nonneg hK (mul_nonneg (hiz_nn p.1) (hiz_nn p.2)))
        (Filter.Eventually.of_forall hsub))
  have hbox_eq : ∫ p in B_box, K * (iz p.1 * iz p.2) =
      K * ((∫ t in (-a)..a, iz t) * (∫ t in (-b)..b, iz t)) := by
    dsimp [B_box]
    rw [integral_const_mul, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod_mul (f := iz) (g := iz),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      ← intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
  rw [hbox_eq] at h1
  have hnn_b : 0 ≤ ∫ t in (-b)..b, iz t := intervalIntegral.integral_nonneg (by linarith) fun t _ => hiz_nn t
  exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hA hB hnn_b hA0) hK)

private lemma spectral_tailB_bound {F : ℝ × ℝ → ℂ} {g : ℝ → ℝ} {U K F_bd T_bd : ℝ}
    (hK : 0 ≤ K) (hF_bd : 0 ≤ F_bd)
    (hF_int : Integrable F volume) (hg_int : Integrable g volume) (hg_nn : ∀ t, 0 ≤ g t)
    (hpt : ∀ p : ℝ × ℝ, ‖F p‖ ≤ K * (g p.1 * g p.2))
    (hfull : ∫ t : ℝ, g t ≤ F_bd) (htail : ∫ t in {t : ℝ | U ≤ |t|}, g t ≤ T_bd) :
    ∫ p in {p : ℝ × ℝ | U ≤ |p.1| ∨ U ≤ |p.2|}, ‖F p‖ ≤ 2 * K * F_bd * T_bd := by
  let T_U : Set ℝ := {t : ℝ | U ≤ |t|}
  let S_B : Set (ℝ × ℝ) := {p : ℝ × ℝ | U ≤ |p.1| ∨ U ≤ |p.2|}
  have hTU_meas : MeasurableSet T_U := measurableSet_le measurable_const continuous_abs.measurable
  have hSB_meas : MeasurableSet S_B :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_fst)).union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd))
  have hdom1 : Integrable (fun p : ℝ × ℝ => T_U.indicator g p.1 * g p.2) volume := by
    rw [Measure.volume_eq_prod]; exact (hg_int.indicator hTU_meas).mul_prod hg_int
  have hdom2 : Integrable (fun p : ℝ × ℝ => g p.1 * T_U.indicator g p.2) volume := by
    rw [Measure.volume_eq_prod]; exact hg_int.mul_prod (hg_int.indicator hTU_meas)
  have h1 : ∫ p in S_B, ‖F p‖ ≤ K *
      ((∫ p : ℝ × ℝ, T_U.indicator g p.1 * g p.2) + (∫ p : ℝ × ℝ, g p.1 * T_U.indicator g p.2)) := by
    rw [← integral_indicator hSB_meas, ← integral_add hdom1 hdom2, ← integral_const_mul]
    refine integral_mono (hF_int.norm.indicator hSB_meas) ((hdom1.add hdom2).const_mul K) fun p => ?_
    by_cases hp : p ∈ S_B
    · rw [Set.indicator_of_mem hp]
      refine (hpt p).trans (mul_le_mul_of_nonneg_left ?_ hK)
      have hnn1 : 0 ≤ T_U.indicator g p.1 * g p.2 :=
        mul_nonneg (Set.indicator_nonneg (fun t _ => hg_nn t) p.1) (hg_nn p.2)
      have hnn2 : 0 ≤ g p.1 * T_U.indicator g p.2 :=
        mul_nonneg (hg_nn p.1) (Set.indicator_nonneg (fun t _ => hg_nn t) p.2)
      rcases hp with h1 | h2
      · rw [Set.indicator_of_mem (s := T_U) (a := p.1) h1]; linarith only [hnn2]
      · rw [Set.indicator_of_mem (s := T_U) (a := p.2) h2]; linarith only [hnn1]
    · rw [Set.indicator_of_notMem hp]
      exact mul_nonneg hK (add_nonneg
        (mul_nonneg (Set.indicator_nonneg (fun t _ => hg_nn t) p.1) (hg_nn p.2))
        (mul_nonneg (hg_nn p.1) (Set.indicator_nonneg (fun t _ => hg_nn t) p.2)))
  have hprod1 : (∫ p : ℝ × ℝ, T_U.indicator g p.1 * g p.2) = (∫ t in T_U, g t) * (∫ t : ℝ, g t) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (f := T_U.indicator g) (g := g),
      integral_indicator hTU_meas]
  have hprod2 : (∫ p : ℝ × ℝ, g p.1 * T_U.indicator g p.2) = (∫ t : ℝ, g t) * (∫ t in T_U, g t) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul (f := g) (g := T_U.indicator g),
      integral_indicator hTU_meas]
  rw [hprod1, hprod2] at h1
  have hnn_t : 0 ≤ ∫ t in T_U, g t := setIntegral_nonneg hTU_meas fun t _ => hg_nn t
  have hprod_le : (∫ t : ℝ, g t) * (∫ t in T_U, g t) ≤ F_bd * T_bd :=
    mul_le_mul hfull htail hnn_t hF_bd
  have hsum_eq : (∫ t in T_U, g t) * (∫ t : ℝ, g t) + (∫ t : ℝ, g t) * (∫ t in T_U, g t) =
      2 * ((∫ t : ℝ, g t) * (∫ t in T_U, g t)) := by ring
  rw [hsum_eq] at h1
  calc
    ∫ p in S_B, ‖F p‖ ≤ K * (2 * (F_bd * T_bd)) :=
      h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) hK)
    _ = 2 * K * F_bd * T_bd := by ring

lemma spectral_pair_kl_bound {r m k l : ℕ}
    {η ω θ ν A B ε C_R C₁ C_r δ_z C_z E δ X h U₀ U T₁ M : ℝ}
    (hm : E + 2 ≤ (m : ℝ)) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hη : 0 < η) (hηu : η ≤ 1 / 16) (hωu : ω ≤ 1 / 2) (hε : 0 < ε)
    (hCR : 0 < C_R) (hC₁ : 0 < C₁) (hCr : 0 < C_r)
    (hθ : 0 < θ) (hν : 0 < ν) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hδz : 0 < δ_z) (hC_z : 0 < C_z) (hE : 0 ≤ E)
    (hzero : ∀ z : ℂ, 1 / 2 + η - δ_z ≤ z.re → z ≠ 1 → riemannZeta z ≠ 0)
    (hpoly : ∀ s : ℂ, 1 / 2 + η ≤ s.re → ‖invZeta s‖ ≤ C_z * (1 + |s.im|) ^ E)
    (hRat_all : ∀ V : ℝ, 2 ≤ V →
      ∀ a b : ℂ, a.re = η → b.re = η → |a.im| ≤ V ^ θ → |b.im| ≤ V ^ θ →
      ∀ k' l' : ℕ, 1 ≤ k' → 1 ≤ l' → (k' : ℝ) ≤ V ^ ν → (l' : ℝ) ≤ V ^ ν →
        ‖(∫ x in (0 : ℝ)..V,
            ((l' : ℂ) / (k' : ℂ)) ^ (2 * Complex.I * (x : ℂ)) /
              (riemannZeta (1 / 2 + a + (x : ℂ) * Complex.I) *
                riemannZeta (1 / 2 + b + ((-x : ℝ) : ℂ) * Complex.I))) -
          (if k' = l' then (V : ℂ) * (riemannZeta (1 + (a + b)) / riemannZeta (2 + 2 * (a + b))) else 0)‖ ≤
          C_R * V ^ (1 - ω + ε) * ((k' : ℝ) * (l' : ℝ)) ^ A * (1 + |a.im| + |b.im|) ^ B)
    (hL1_0U : ∀ V : ℝ, 2 ≤ V →
      ∫ x in (0 : ℝ)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ C₁ * V)
    (hL1_sym : ∀ V : ℝ, 0 ≤ V →
      ∫ x in (-V)..V, ‖invZeta ((1 / 2 + η : ℂ) + (x : ℂ) * Complex.I)‖ ≤ 4 * C₁ * (1 + V))
    (hOsc_ibp : ∀ {x τ : ℝ}, τ ≠ 0 → (1 + |x|) * (h * Real.exp 1 / X) ≤ M →
      ‖oscKernel (smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)) η X h x τ‖ ≤
        C_r * (1 + h / X) * X ^ (1 + 2 * η) * (M / |τ|) ^ r)
    (hh : 1 ≤ h) (hX : 24 * h ≤ X) (hU₀ : 2 ≤ U₀) (hU₀U : U₀ ≤ U)
    (hT₁ : 1 ≤ T₁) (hT₁U : T₁ ≤ U₀ ^ θ)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hkU : (k : ℝ) ≤ U₀ ^ ν) (hlU : (l : ℝ) ≤ U₀ ^ ν)
    (hM1 : 1 ≤ M) (hMU : (1 + U) * (h * Real.exp 1 / X) ≤ M) :
    let ρ : ℝ := 1 / (24 * X * (m : ℝ))
    let W : ℝ → ℝ := smoothBump (r + 1) (δ / ((r + 1 : ℕ) : ℝ)) 0 (Real.log 2)
    ‖∫ t₁ : ℝ, ∫ t₂ : ℝ,
      invZeta ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I) *
      invZeta ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I) *
      (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t₁ : ℂ) * Complex.I))) ^ m *
      (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t₂ : ℂ) * Complex.I))) ^ m *
      ((k : ℂ) ^ (-2 * Complex.I * (t₁ : ℂ))) *
      ((l : ℂ) ^ (-2 * Complex.I * (t₂ : ℂ))) *
      oscKernel W η X h (-t₂) (t₁ + t₂)‖ ≤
    4 * T₁ * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + T₁) ^ B *
      (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) +
    4 * T₁ * (1 + 1 / (2 * η)) *
      (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) +
    5120 * C₁ ^ 2 * (1 + U₀ + T₁) * (1 + U₀) * X ^ (1 + 2 * η) +
    128 * C_r * C₁ ^ 2 * (1 + U) ^ 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r +
    160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ)) *
      (8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) := by
  intro ρ W
  have hXpos : 0 < X := by linarith only [hh, hX]
  have hX1 : 1 ≤ X := by linarith only [hh, hX]
  have hU₀pos : 0 < U₀ := by linarith only [hU₀]
  have hUpos : 0 < U := by linarith only [hU₀, hU₀U]
  have hT₁pos : 0 < T₁ := by linarith only [hT₁]
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hmρ : (m : ℝ) * ρ = 1 / (24 * X) := by dsimp [ρ]; field_simp [hmpos.ne', hXpos.ne']
  have hmρ_half : (m : ℝ) * ρ ≤ 1 / 2 := by
    rw [hmρ, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hρinv : 2 ≤ 1 / ρ := by
    dsimp [ρ]; rw [one_div_one_div]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  have hcont_iz : Continuous (fun t : ℝ => invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)) := by
    have hdiff : DifferentiableOn ℂ invZeta {s : ℂ | 1 / 2 + η - δ_z < s.re} :=
      differentiableOn_invZeta fun z hz hne => hzero z hz.le hne
    have hopen : IsOpen {s : ℂ | 1 / 2 + η - δ_z < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    rw [continuous_iff_continuousAt]
    intro t
    have hmem : (1 / 2 + η : ℂ) + (t : ℂ) * Complex.I ∈ {s : ℂ | 1 / 2 + η - δ_z < s.re} := by
      change 1 / 2 + η - δ_z < ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I).re; simp; linarith
    exact ContinuousAt.comp (g := invZeta)
      (f := fun u : ℝ => (1 / 2 + η : ℂ) + (u : ℂ) * Complex.I)
      (hdiff.differentiableAt (hopen.mem_nhds hmem)).continuousAt
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  let g : ℝ → ℂ := fun t =>
    invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I) *
      (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I))) ^ m
  have hg_int : Integrable g volume :=
    integrable_invZeta_sincC_unit hC_z hE hρ hm hcont_iz hpoly
  have hexp_le : Real.exp ((m : ℝ) * ρ * |1 / 2 + η|) ≤ 2 := by
    have harg : (m : ℝ) * ρ * |1 / 2 + η| ≤ 1 / 2 := by
      rw [hmρ, abs_of_pos (by linarith)]
      have h1 : 1 / (24 * X) ≤ 1 / 24 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hpow : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (1 / 2 : ℝ) = 1 := by norm_num
      rw [this]; have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (1 / 2 : ℝ) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by norm_num : (0 : ℝ) ≤ 2) hpow
    exact (Real.exp_le_exp.mpr harg).trans he2
  let F : ℝ × ℝ → ℂ := fun p =>
    invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I) *
    invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I) *
    (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m *
    (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m *
    ((k : ℂ) ^ (-2 * Complex.I * (p.1 : ℂ))) *
    ((l : ℂ) ^ (-2 * Complex.I * (p.2 : ℂ))) *
    oscKernel W η X h (-p.2) (p.1 + p.2)
  have hhX : 1 + h / X ≤ 2 := by
    have : h / X ≤ 1 := (div_le_one hXpos).mpr (by linarith)
    linarith
  have hosc_unif : ∀ x τ : ℝ, ‖oscKernel W η X h x τ‖ ≤ 80 * X ^ (1 + 2 * η) := by
    intro x τ
    have h1 := norm_oscKernel_le (r := r) hδ hδ4 hη hηu hX1 (by linarith : 0 < h) x τ
    calc
      ‖oscKernel W η X h x τ‖ ≤ 40 * (1 + h / X) * X ^ (1 + 2 * η) := h1
      _ ≤ 40 * 2 * X ^ (1 + 2 * η) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 80 * X ^ (1 + 2 * η) := by ring
  have hF_norm_g : ∀ p : ℝ × ℝ, ‖F p‖ ≤ (80 * X ^ (1 + 2 * η)) * (‖g p.1‖ * ‖g p.2‖) := by
    intro p
    dsimp [F, g]
    have hrew : invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I) *
        invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I) *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m *
        (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m *
        ((k : ℂ) ^ (-2 * Complex.I * (p.1 : ℂ))) *
        ((l : ℂ) ^ (-2 * Complex.I * (p.2 : ℂ))) *
        oscKernel W η X h (-p.2) (p.1 + p.2) =
        oscKernel W η X h (-p.2) (p.1 + p.2) *
          ((k : ℂ) ^ (-2 * Complex.I * (p.1 : ℂ)) * (l : ℂ) ^ (-2 * Complex.I * (p.2 : ℂ))) *
          ((invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I) *
              (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m) *
           (invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I) *
              (sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m)) := by ring
    rw [hrew, norm_mul, norm_mul, norm_mul, norm_mul,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < k),
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < l)]
    have hre1 : (-2 * Complex.I * (p.1 : ℂ)).re = 0 := by simp
    have hre2 : (-2 * Complex.I * (p.2 : ℂ)).re = 0 := by simp
    rw [hre1, hre2, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
    exact mul_le_mul_of_nonneg_right (hosc_unif (-p.2) (p.1 + p.2)) (by positivity)
  -- Continuity and product integrability of `F`
  have hF_cont : Continuous F := by
    have hcp : ∀ (c : ℕ), 1 ≤ c → Continuous (fun t : ℝ => (c : ℂ) ^ (-2 * Complex.I * (t : ℂ))) := by
      intro c hc
      have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have heq : (fun t : ℝ => (c : ℂ) ^ (-2 * Complex.I * (t : ℂ))) =
          fun t : ℝ => Complex.exp (Complex.log (c : ℂ) * (-2 * Complex.I * (t : ℂ))) := by
        funext t; exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hcpos.ne') _
      rw [heq]
      exact Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal))
    have hosc_cont : Continuous (fun p : ℝ × ℝ => oscKernel W η X h (-p.2) (p.1 + p.2)) :=
      oscKernel_continuous_prod hδ hδ4 hη hηu hh hX
    exact ((((((hcont_iz.comp continuous_fst).mul (hcont_iz.comp continuous_snd)).mul
      ((differentiable_sincC.continuous.comp (continuous_const.mul
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)))).pow m)).mul
      ((differentiable_sincC.continuous.comp (continuous_const.mul
        (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)))).pow m)).mul
      ((hcp k hk).comp continuous_fst)).mul ((hcp l hl).comp continuous_snd)).mul hosc_cont
  have hF_int : Integrable F (volume.prod volume) :=
    ((hg_int.norm.mul_prod hg_int.norm).const_mul (80 * X ^ (1 + 2 * η))).mono'
      hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall hF_norm_g)
  -- Convert iterated integral to product integral and split into `R_main` and `R_mainᶜ`
  rw [← MeasureTheory.integral_prod F hF_int]
  let R_main : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 + p.2| ≤ T₁ ∧ U₀ ≤ |p.2| ∧ |p.2| ≤ U}
  have hR_meas : MeasurableSet R_main :=
    (measurableSet_le (continuous_abs.measurable.comp (measurable_fst.add measurable_snd)) measurable_const).inter
      ((measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd)).inter
       (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const))
  rw [← integral_add_compl hR_meas hF_int]
  refine (norm_add_le _ _).trans ?_
  -- Bound 1: Main region `R_main`
  have hMain_bd : ‖∫ p in R_main, F p‖ ≤
      4 * T₁ * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + T₁) ^ B *
        (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) +
      4 * T₁ * (1 + 1 / (2 * η)) *
        (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) := by
    rw [← integral_indicator hR_meas]
    change ‖∫ p : ℝ × ℝ, R_main.indicator F p ∂(volume.prod volume)‖ ≤ _
    have hind_int : Integrable (R_main.indicator F) (volume.prod volume) := hF_int.indicator hR_meas
    rw [MeasureTheory.integral_prod _ hind_int,
      MeasureTheory.integral_integral_swap (f := fun t₁ t₂ => R_main.indicator F (t₁, t₂)) hind_int]
    -- Change `t₂ ↦ -x`, then `t₁ ↦ x + τ`
    have hch1 : ∫ t₂ : ℝ, ∫ t₁ : ℝ, R_main.indicator F (t₁, t₂) =
        ∫ x : ℝ, ∫ τ : ℝ, R_main.indicator F (x + τ, -x) := by
      rw [← integral_neg_eq_self (fun t₂ : ℝ => ∫ t₁ : ℝ, R_main.indicator F (t₁, t₂))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_add_left_eq_self (fun t₁ : ℝ => R_main.indicator F (t₁, -x)) x]
    rw [hch1]
    -- Swap `∫ x, ∫ τ` to `∫ τ, ∫ x` using compact box integrability on `[-U, U] × [-T₁, T₁]`
    have hch_int : Integrable (fun q : ℝ × ℝ => R_main.indicator F (q.1 + q.2, -q.1)) (volume.prod volume) := by
      have hbox_meas : MeasurableSet (Set.Icc (-U) U ×ˢ Set.Icc (-T₁) T₁) :=
        measurableSet_Icc.prod measurableSet_Icc
      have hcomp_cont : Continuous (fun q : ℝ × ℝ => F (q.1 + q.2, -q.1)) :=
        hF_cont.comp ((continuous_fst.add continuous_snd).prodMk continuous_fst.neg)
      have hbox_int : IntegrableOn (fun q : ℝ × ℝ => ‖F (q.1 + q.2, -q.1)‖)
          (Set.Icc (-U) U ×ˢ Set.Icc (-T₁) T₁) (volume.prod volume) :=
        hcomp_cont.norm.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      have hmeas_ch : Measurable (fun q : ℝ × ℝ => R_main.indicator F (q.1 + q.2, -q.1)) :=
        (hF_cont.measurable.indicator hR_meas).comp ((measurable_fst.add measurable_snd).prodMk measurable_fst.neg)
      refine (hbox_int.integrable_indicator hbox_meas).mono' hmeas_ch.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => ?_)
      by_cases hq : (q.1 + q.2, -q.1) ∈ R_main
      · have hqbox : q ∈ Set.Icc (-U) U ×ˢ Set.Icc (-T₁) T₁ := by
          simp only [R_main, Set.mem_ofPred_eq, add_neg_cancel_comm, abs_neg] at hq
          exact ⟨abs_le.mp hq.2.2, abs_le.mp hq.1⟩
        rw [Set.indicator_of_mem hq, Set.indicator_of_mem hqbox]
      · rw [Set.indicator_of_notMem hq, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) q
    rw [MeasureTheory.integral_integral_swap hch_int]
    -- Restrict outer `τ`-integral to `[-T₁, T₁]`
    have houter : (fun τ : ℝ => ∫ x : ℝ, R_main.indicator F (x + τ, -x)) =
        Set.indicator (Set.Icc (-T₁) T₁) (fun τ : ℝ =>
          (∫ x in U₀..U, F (x + τ, -x)) + (∫ x in (-U)..(-U₀), F (x + τ, -x))) := by
      funext τ
      by_cases hτ : τ ∈ Set.Icc (-T₁) T₁
      · rw [Set.indicator_of_mem hτ]
        have hτabs : |τ| ≤ T₁ := abs_le.mpr hτ
        have hset_x : (fun x : ℝ => R_main.indicator F (x + τ, -x)) =
            Set.indicator (Set.Icc (-U) (-U₀) ∪ Set.Icc U₀ U) (fun x => F (x + τ, -x)) := by
          funext x
          have hiff : (x + τ, -x) ∈ R_main ↔ x ∈ Set.Icc (-U) (-U₀) ∪ Set.Icc U₀ U := by
            have hsum : (x + τ) + (-x) = τ := by ring
            change (|(x + τ) + (-x)| ≤ T₁ ∧ U₀ ≤ |-x| ∧ |-x| ≤ U) ↔ _
            rw [hsum, abs_neg]
            constructor
            · rintro ⟨_, h1, h2⟩
              rcases le_abs.mp h1 with h1 | h1
              · right; exact ⟨h1, (abs_le.mp h2).2⟩
              · left; exact ⟨(abs_le.mp h2).1, by linarith⟩
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · exact ⟨hτabs, le_abs.mpr (Or.inr (by linarith)), abs_le.mpr ⟨h1, by linarith⟩⟩
              · exact ⟨hτabs, le_abs.mpr (Or.inl h1), abs_le.mpr ⟨by linarith, h2⟩⟩
          by_cases hx : (x + τ, -x) ∈ R_main
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
        rw [hset_x, integral_indicator (measurableSet_Icc.union measurableSet_Icc)]
        have hdisj : Disjoint (Set.Icc (-U) (-U₀)) (Set.Icc U₀ U) := by
          rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
        have hFτ_cont : Continuous (fun x : ℝ => F (x + τ, -x)) :=
          hF_cont.comp ((continuous_id.add continuous_const).prodMk continuous_neg)
        rw [setIntegral_union hdisj measurableSet_Icc
          (hFτ_cont.continuousOn.integrableOn_compact isCompact_Icc)
          (hFτ_cont.continuousOn.integrableOn_compact isCompact_Icc),
          ← setIntegral_congr_set Ioc_ae_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by linarith : -U ≤ -U₀),
          ← intervalIntegral.integral_of_le hU₀U, add_comm]
      · rw [Set.indicator_of_notMem hτ]
        have h0 : ∀ x : ℝ, R_main.indicator F (x + τ, -x) = 0 := by
          intro x
          refine Set.indicator_of_notMem ?_ _
          intro hm_mem
          simp only [R_main, Set.mem_ofPred_eq, add_neg_cancel_comm] at hm_mem
          exact hτ (abs_le.mp hm_mem.1)
        simp_rw [h0, integral_zero]
    rw [houter, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -T₁ ≤ T₁)]
    -- Apply `ratios_main_region_tau_bound` for each `τ ∈ [-T₁, T₁]`
    let C_tau : ℝ :=
      2 * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + T₁) ^ B *
        (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) +
      2 * (1 + 1 / (2 * η)) *
        (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))
    have htau_bd : ∀ τ ∈ Set.uIoc (-T₁) T₁,
        ‖(∫ x in U₀..U, F (x + τ, -x)) + (∫ x in (-U)..(-U₀), F (x + τ, -x))‖ ≤ C_tau := by
      intro τ hτ
      rw [Set.uIoc_of_le (by linarith : -T₁ ≤ T₁)] at hτ
      have hτabs : |τ| ≤ T₁ := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
      have hFeq : ∀ x : ℝ, F (x + τ, -x) =
          invZeta ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) *
          invZeta ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) *
          ((k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ))) *
          ((l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ))) *
          psiKernel W m ρ η X h τ x := by
        intro x
        dsimp [F, psiKernel]
        have harg1 : (1 / 2 + η : ℂ) + ((-x : ℝ) : ℂ) * Complex.I =
            (1 / 2 + η : ℂ) - (x : ℂ) * Complex.I := by push_cast; ring
        have harg2 : -(-x : ℝ) = x := neg_neg x
        have harg3 : x + τ + -x = τ := by ring
        rw [harg1, harg2, harg3]
        ring
      have hbd1 := ratios_main_region_tau_bound (r := r) hm2 hδ hδ4 hη hηu hωu hε hCR hθ hν hA hB
        hδz hzero hRat_all hh hX hU₀ hU₀U hk hl hkU hlU (hτabs.trans hT₁U)
      have hrew1 : (∫ x in U₀..U, F (x + τ, -x)) + (∫ x in (-U)..(-U₀), F (x + τ, -x)) =
          (∫ x in U₀..U,
            invZeta ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) *
            invZeta ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) *
            ((k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ))) *
            ((l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ))) *
            psiKernel W m ρ η X h τ x) +
          (∫ x in (-U)..(-U₀),
            invZeta ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) *
            invZeta ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) *
            ((k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ))) *
            ((l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ))) *
            psiKernel W m ρ η X h τ x) :=
        congrArg₂ (· + ·) (intervalIntegral.integral_congr fun x _ => hFeq x)
          (intervalIntegral.integral_congr fun x _ => hFeq x)
      rw [hrew1]
      have hτB : (1 + |τ|) ^ B ≤ (1 + T₁) ^ B :=
        Real.rpow_le_rpow (by positivity) (by linarith) hB
      have hbd1' : ‖(∫ x in U₀..U,
            invZeta ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) *
            invZeta ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) *
            ((k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ))) *
            ((l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ))) *
            psiKernel W m ρ η X h τ x) +
          (∫ x in (-U)..(-U₀),
            invZeta ((1 / 2 + η : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) *
            invZeta ((1 / 2 + η : ℂ) - (x : ℂ) * Complex.I) *
            ((k : ℂ) ^ (-2 * Complex.I * ((x + τ : ℝ) : ℂ))) *
            ((l : ℂ) ^ (-2 * Complex.I * ((-x : ℝ) : ℂ))) *
            psiKernel W m ρ η X h τ x)‖ ≤
          2 * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |τ|) ^ B *
            (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) +
          2 * (1 + 1 / (2 * η)) *
            (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) := hbd1
      have hnn_big : 0 ≤ 640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) +
          800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η) := by
        have h1 : 0 ≤ U ^ (1 - ω + ε) := Real.rpow_nonneg hUpos.le _
        have h2 : 0 ≤ U ^ (2 - ω + ε) := Real.rpow_nonneg hUpos.le _
        have h3 : 0 ≤ X ^ (1 + 2 * η) := Real.rpow_nonneg hXpos.le _
        have h4 : 0 ≤ X ^ (2 * η) := Real.rpow_nonneg hXpos.le _
        have hh0 : 0 ≤ 1 + h := by linarith only [hh]
        positivity
      have hterm_le : 2 * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + |τ|) ^ B *
            (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) ≤
          2 * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + T₁) ^ B *
            (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) := by
        have hpref_nn : 0 ≤ 2 * C_R * ((k : ℝ) * (l : ℝ)) ^ A :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) A)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτB hpref_nn) hnn_big
      dsimp [C_tau]
      linarith only [hbd1', hterm_le]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T₁) (b := T₁)
      (C := C_tau) htau_bd
    have hlen : |T₁ - (-T₁)| = 2 * T₁ := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
    rw [hlen] at hint_le
    calc
      ‖∫ τ in (-T₁)..T₁, ((∫ x in U₀..U, F (x + τ, -x)) + (∫ x in (-U)..(-U₀), F (x + τ, -x)))‖
        ≤ C_tau * (2 * T₁) := hint_le
      _ = 4 * T₁ * C_R * ((k : ℝ) * (l : ℝ)) ^ A * (1 + T₁) ^ B *
            (640 * U ^ (1 - ω + ε) * X ^ (1 + 2 * η) + 800 * (1 + h) * U ^ (2 - ω + ε) * X ^ (2 * η)) +
          4 * T₁ * (1 + 1 / (2 * η)) *
            (640 * U₀ * X ^ (1 + 2 * η) + 320 * X ^ (1 + 2 * η) * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) := by
          dsimp [C_tau]; ring
  -- Bound 2: Complement `R_mainᶜ`, covered by Small `x`, Tail A, and Tail B
  let S_small : Set (ℝ × ℝ) := Set.Icc (-(U₀ + T₁)) (U₀ + T₁) ×ˢ Set.Icc (-U₀) U₀
  let S_tailA : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ U ∧ |p.2| ≤ U ∧ T₁ < |p.1 + p.2|}
  let S_tailB : Set (ℝ × ℝ) := {p : ℝ × ℝ | U ≤ |p.1| ∨ U ≤ |p.2|}
  have hSm_meas : MeasurableSet S_small := measurableSet_Icc.prod measurableSet_Icc
  have hSA_meas : MeasurableSet S_tailA :=
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const).inter
       (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_fst.add measurable_snd))))
  have hSB_meas : MeasurableSet S_tailB :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_fst)).union
      (measurableSet_le measurable_const (continuous_abs.measurable.comp measurable_snd))
  have hcover : R_mainᶜ ⊆ S_small ∪ S_tailA ∪ S_tailB := by
    intro p hp
    simp only [Set.mem_compl_iff, R_main, Set.mem_ofPred_eq, not_and_or, not_le] at hp
    by_cases hB : U ≤ |p.1| ∨ U ≤ |p.2|
    · exact Or.inr hB
    · have hp1 : |p.1| ≤ U := le_of_not_ge (fun h => hB (Or.inl h))
      have hp2 : |p.2| ≤ U := le_of_not_ge (fun h => hB (Or.inr h))
      by_cases hτ : T₁ < |p.1 + p.2|
      · exact Or.inl (Or.inr ⟨hp1, hp2, hτ⟩)
      · have hτle : |p.1 + p.2| ≤ T₁ := le_of_not_gt hτ
        rcases hp with h1 | h2 | h3
        · exact False.elim (hτ h1)
        · left; left
          refine ⟨abs_le.mp ?_, abs_le.mp h2.le⟩
          have htri : |p.1| ≤ |p.1 + p.2| + |p.2| := by
            have := abs_sub_abs_le_abs_sub (p.1 + p.2) p.2
            have hsub : p.1 + p.2 - p.2 = p.1 := by ring
            have htri2 := abs_add_le (p.1 + p.2) (-p.2)
            rw [add_neg_cancel_right, abs_neg] at htri2
            exact htri2
          linarith
        · exact False.elim ((not_lt_of_ge hp2) h3)
  have hcompl_split : ‖∫ p in R_mainᶜ, F p‖ ≤
      (∫ p in S_small, ‖F p‖) + (∫ p in S_tailA, ‖F p‖) + (∫ p in S_tailB, ‖F p‖) := by
    have hF_int' : Integrable F volume := by rw [Measure.volume_eq_prod]; exact hF_int
    have h1 : ‖∫ p in R_mainᶜ, F p‖ ≤ ∫ p : ℝ × ℝ, R_mainᶜ.indicator (fun q => ‖F q‖) p := by
      rw [integral_indicator hR_meas.compl]
      exact norm_integral_le_integral_norm _
    have hsum_int : Integrable (fun p : ℝ × ℝ =>
        S_small.indicator (fun q => ‖F q‖) p + S_tailA.indicator (fun q => ‖F q‖) p) volume :=
      (hF_int'.norm.indicator hSm_meas).add (hF_int'.norm.indicator hSA_meas)
    rw [← integral_indicator hSm_meas, ← integral_indicator hSA_meas, ← integral_indicator hSB_meas,
      ← integral_add (hF_int'.norm.indicator hSm_meas) (hF_int'.norm.indicator hSA_meas),
      ← integral_add hsum_int (hF_int'.norm.indicator hSB_meas)]
    refine h1.trans (integral_mono (hF_int'.norm.indicator hR_meas.compl)
      (hsum_int.add (hF_int'.norm.indicator hSB_meas)) fun p => ?_)
    by_cases hp : p ∈ R_mainᶜ
    · rw [Set.indicator_of_mem hp]
      have hnn1 : 0 ≤ S_small.indicator (fun q => ‖F q‖) p :=
        Set.indicator_nonneg (fun _ _ => norm_nonneg _) p
      have hnn2 : 0 ≤ S_tailA.indicator (fun q => ‖F q‖) p :=
        Set.indicator_nonneg (fun _ _ => norm_nonneg _) p
      have hnn3 : 0 ≤ S_tailB.indicator (fun q => ‖F q‖) p :=
        Set.indicator_nonneg (fun _ _ => norm_nonneg _) p
      rcases hcover hp with (hm | hA') | hB'
      · rw [Set.indicator_of_mem hm]; linarith
      · rw [Set.indicator_of_mem hA']; linarith
      · rw [Set.indicator_of_mem hB']; linarith
    · rw [Set.indicator_of_notMem hp]
      exact add_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ => norm_nonneg _) p)
        (Set.indicator_nonneg (fun _ _ => norm_nonneg _) p))
        (Set.indicator_nonneg (fun _ _ => norm_nonneg _) p)
  -- Helper: pointwise bound `‖F p‖ ≤ 320 * X^{1+2η} * ‖iz p.1‖ * ‖iz p.2‖`
  have hF_norm_iz : ∀ p : ℝ × ℝ,
      ‖F p‖ ≤ (320 * X ^ (1 + 2 * η)) *
        (‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
         ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖) := by
    intro p
    have h1 := hF_norm_g p
    have hg1 : ‖g p.1‖ ≤ 2 * ‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ := by
      dsimp [g]; rw [norm_mul]
      have hsc := (norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) p.1).trans hexp_le
      have hsc' : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
        simpa using hsc
      calc
        ‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
            ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m‖
          ≤ ‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ * 2 :=
            mul_le_mul_of_nonneg_left hsc' (norm_nonneg _)
        _ = 2 * ‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ := mul_comm _ _
    have hg2 : ‖g p.2‖ ≤ 2 * ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖ := by
      dsimp [g]; rw [norm_mul]
      have hsc := (norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) p.2).trans hexp_le
      have hsc' : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
        simpa using hsc
      calc
        ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
            ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m‖
          ≤ ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖ * 2 :=
            mul_le_mul_of_nonneg_left hsc' (norm_nonneg _)
        _ = 2 * ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖ := mul_comm _ _
    have hprod : ‖g p.1‖ * ‖g p.2‖ ≤
        4 * (‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
             ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖) := by
      have := mul_le_mul hg1 hg2 (norm_nonneg _) (by positivity)
      linarith
    calc
      ‖F p‖ ≤ (80 * X ^ (1 + 2 * η)) * (‖g p.1‖ * ‖g p.2‖) := h1
      _ ≤ (80 * X ^ (1 + 2 * η)) *
            (4 * (‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
                  ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  -- Sub-bound 2a: Small `x` (`S_small`)
  have hF_int_vol : Integrable F volume := by rw [Measure.volume_eq_prod]; exact hF_int
  have hSmall_bd : ∫ p in S_small, ‖F p‖ ≤
      5120 * C₁ ^ 2 * (1 + U₀ + T₁) * (1 + U₀) * X ^ (1 + 2 * η) := by
    have h1 := spectral_box_integral_bound (F := F)
      (iz := fun t : ℝ => ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖)
      (S := S_small) (a := U₀ + T₁) (b := U₀) (K := 320 * X ^ (1 + 2 * η))
      (A_bd := 4 * C₁ * (1 + (U₀ + T₁))) (B_bd := 4 * C₁ * (1 + U₀))
      (by linarith only [hU₀pos, hT₁pos]) hU₀pos.le (by positivity) (by positivity)
      hSm_meas (Set.Subset.rfl) hF_int_vol hcont_iz.norm (fun _ => norm_nonneg _)
      (fun p _ => hF_norm_iz p)
      (hL1_sym (U₀ + T₁) (by linarith only [hU₀pos, hT₁pos]))
      (hL1_sym U₀ hU₀pos.le)
    exact h1.trans_eq (by ring)
  -- Sub-bound 2b: Tail A (`S_tailA`)
  have hTailA_bd : ∫ p in S_tailA, ‖F p‖ ≤
      128 * C_r * C₁ ^ 2 * (1 + U) ^ 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r := by
    let K_A : ℝ := 8 * C_r * X ^ (1 + 2 * η) * (M / T₁) ^ r
    have hptA : ∀ p ∈ S_tailA, ‖F p‖ ≤ K_A *
        (‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
         ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖) := by
      intro p hp
      have hτne : p.1 + p.2 ≠ 0 := by
        intro h0
        have hp' : T₁ < |p.1 + p.2| := hp.2.2
        rw [h0, abs_zero] at hp'
        linarith only [hT₁pos, hp']
      have hxM : (1 + |-p.2|) * (h * Real.exp 1 / X) ≤ M := by
        rw [abs_neg]
        exact (mul_le_mul_of_nonneg_right (by linarith only [hp.2.1]) (by positivity)).trans hMU
      have hosc := hOsc_ibp hτne hxM
      have hM_div : (M / |p.1 + p.2|) ^ r ≤ (M / T₁) ^ r :=
        pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by linarith only [hM1]) hT₁pos hp.2.2.le) r
      have hosc' : ‖oscKernel W η X h (-p.2) (p.1 + p.2)‖ ≤ 2 * C_r * X ^ (1 + 2 * η) * (M / T₁) ^ r := by
        calc
          ‖oscKernel W η X h (-p.2) (p.1 + p.2)‖
            ≤ C_r * (1 + h / X) * X ^ (1 + 2 * η) * (M / |p.1 + p.2|) ^ r := hosc
          _ ≤ C_r * 2 * X ^ (1 + 2 * η) * (M / T₁) ^ r :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhX hCr.le) (by positivity))
                hM_div (by positivity) (by positivity)
          _ = 2 * C_r * X ^ (1 + 2 * η) * (M / T₁) ^ r := by ring
      dsimp [F]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast_cpow_of_pos (by omega : 0 < k),
        Complex.norm_natCast_cpow_of_pos (by omega : 0 < l)]
      have hre1 : (-2 * Complex.I * (p.1 : ℂ)).re = 0 := by simp
      have hre2 : (-2 * Complex.I * (p.2 : ℂ)).re = 0 := by simp
      rw [hre1, hre2, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
      have hsc1 : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
        simpa using (norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) p.1).trans hexp_le
      have hsc2 : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m‖ ≤ 2 := by
        simpa using (norm_sincC_pow_vertical_le_exp (m := m) hρ (1 / 2 + η) p.2).trans hexp_le
      have hsc_prod : ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m‖ *
          ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m‖ ≤ 4 := by
        have := mul_le_mul hsc1 hsc2 (norm_nonneg _) (by norm_num); linarith only [this]
      have hrest : (‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m‖ *
          ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m‖) *
          ‖oscKernel W η X h (-p.2) (p.1 + p.2)‖ ≤ K_A := by
        dsimp [K_A]
        have := mul_le_mul hsc_prod hosc' (norm_nonneg _) (by norm_num)
        linarith only [this]
      have hnn_iz : 0 ≤ ‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
          ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖ := by positivity
      calc
        ‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
            ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
            ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m‖ *
            ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m‖ *
            ‖oscKernel W η X h (-p.2) (p.1 + p.2)‖
          = (‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I))) ^ m‖ *
              ‖(sincC ((ρ : ℂ) * ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I))) ^ m‖ *
              ‖oscKernel W η X h (-p.2) (p.1 + p.2)‖) *
              (‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
               ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖) := by ring
        _ ≤ K_A * (‖invZeta ((1 / 2 + η : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
              ‖invZeta ((1 / 2 + η : ℂ) + (p.2 : ℂ) * Complex.I)‖) :=
            mul_le_mul_of_nonneg_right hrest hnn_iz
    have h1 := spectral_box_integral_bound (F := F)
      (iz := fun t : ℝ => ‖invZeta ((1 / 2 + η : ℂ) + (t : ℂ) * Complex.I)‖)
      (S := S_tailA) (a := U) (b := U) (K := K_A)
      (A_bd := 4 * C₁ * (1 + U)) (B_bd := 4 * C₁ * (1 + U))
      hUpos.le hUpos.le (by dsimp [K_A]; positivity) (by positivity)
      hSA_meas (fun p hp => ⟨abs_le.mp hp.1, abs_le.mp hp.2.1⟩)
      hF_int_vol hcont_iz.norm (fun _ => norm_nonneg _) hptA
      (hL1_sym U hUpos.le) (hL1_sym U hUpos.le)
    exact h1.trans_eq (by dsimp [K_A]; ring)
  -- Sub-bound 2c: Tail B (`S_tailB`)
  have hTailB_bd : ∫ p in S_tailB, ‖F p‖ ≤
      160 * X ^ (1 + 2 * η) * ((16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ)) *
        (8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ))) := by
    have hfull := invZeta_sincC_L1_full hη hηu hm hρ hmρ_half hρinv hC_z hE hpoly hcont_iz hC₁ hL1_0U hL1_sym
    have htail := invZeta_sincC_L1_tail (U := U) hη hηu hm hρ hmρ_half hC_z hE hpoly hcont_iz hC₁ hL1_0U
      (by linarith only [hU₀, hU₀U])
    have h1 := spectral_tailB_bound (F := F) (g := fun t => ‖g t‖) (U := U)
      (K := 80 * X ^ (1 + 2 * η))
      (F_bd := (16 + 8 * (2 : ℝ) ^ m) * C₁ * (1 / ρ))
      (T_bd := 8 * C₁ * (2 / ρ) ^ m * U ^ (1 - (m : ℝ)))
      (by positivity) (by positivity) hF_int_vol hg_int.norm (fun _ => norm_nonneg _)
      hF_norm_g hfull htail
    exact h1.trans_eq (by ring)
  change ‖∫ p in R_main, F p‖ + ‖∫ p in R_mainᶜ, F p‖ ≤ _
  linarith only [hMain_bd, hcompl_split, hSmall_bd, hTailA_bd, hTailB_bd]

end

end GouChowla
