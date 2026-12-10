import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.LindelofMellinB

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators


/-!
Section 1: Elementary Gaussian, Jensen, separation, and series helpers
-/

/-- Norm of `Complex.exp ((x : ℂ) * Complex.I * (y : ℂ))` is `1`. -/
lemma en_norm_cexp_real_mul_I (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I * (y : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : ((x : ℂ) * Complex.I * (y : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

/-- Conjugation of `Complex.exp ((x : ℂ) * Complex.I * (y : ℂ))`. -/
lemma en_star_cexp_real_mul_I (x y : ℝ) :
    star (Complex.exp ((x : ℂ) * Complex.I * (y : ℂ))) =
      Complex.exp (-(x : ℂ) * Complex.I * (y : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

/-- Ring-endomorphism conjugation of `Complex.exp ((x : ℂ) * Complex.I * (y : ℂ))`. -/
lemma en_conj_cexp_real_mul_I (x y : ℝ) :
    (starRingEnd ℂ) (Complex.exp ((x : ℂ) * Complex.I * (y : ℂ))) =
      Complex.exp (-(x : ℂ) * Complex.I * (y : ℂ)) := by
  simpa [Complex.star_def] using en_star_cexp_real_mul_I x y

/-- 1D Gaussian Fourier integral for real `a > 0` and real frequency `ξ`. -/
lemma en_gaussian_fourier (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    ∫ s : ℝ, Complex.exp (-(a : ℂ) * (s : ℂ) ^ 2 + (ξ : ℂ) * Complex.I * (s : ℂ)) =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * Complex.exp (-((ξ ^ 2 / (4 * a) : ℝ) : ℂ)) := by
  have hb : (0 : ℝ) < ((a : ℂ)).re := by simpa using ha
  have hfg := fourierIntegral_gaussian hb (ξ : ℂ)
  have heq :
      (fun s : ℝ => Complex.exp (-(a : ℂ) * (s : ℂ) ^ 2 + (ξ : ℂ) * Complex.I * (s : ℂ))) =
      (fun s : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (s : ℂ)) *
        Complex.exp (-(a : ℂ) * (s : ℂ) ^ 2)) := by
    funext s
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [heq, hfg]
  have hpi_nonneg : 0 ≤ Real.pi / a := div_nonneg Real.pi_pos.le ha.le
  have hsqrt : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow]
    have hdiv : ((Real.pi / a : ℝ) : ℂ) = (Real.pi : ℂ) / (a : ℂ) := by simp
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [← hdiv, ← hhalf, ← Complex.ofReal_cpow hpi_nonneg]
  have hexp : -(ξ : ℂ) ^ 2 / (4 * (a : ℂ)) = -((ξ ^ 2 / (4 * a) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsqrt, hexp]

/-- Normalized real Gaussian probability density integrates to `1`. -/
lemma en_integral_gaussian_prob (a : ℝ) (ha : 0 < a) :
    ∫ s : ℝ, (1 / Real.sqrt (Real.pi / a)) * Real.exp (-a * s ^ 2) = 1 := by
  rw [integral_const_mul, integral_gaussian a]
  have hpos : 0 < Real.sqrt (Real.pi / a) := Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  exact one_div_mul_cancel hpos.ne'

/-- Integrability of `exp (-a * s ^ 2) * f s` for continuous bounded `f : ℝ → ℝ`. -/
lemma en_integrable_gaussian_mul_real {a C : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hcont : Continuous f) (_hC : 0 ≤ C) (hbound : ∀ s, |f s| ≤ C) :
    Integrable (fun s : ℝ => Real.exp (-a * s ^ 2) * f s) := by
  have hint : Integrable (fun s : ℝ => C * Real.exp (-a * s ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
      hcont).aestronglyMeasurable
  · filter_upwards with s
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-a * s ^ 2) * |f s|
        ≤ Real.exp (-a * s ^ 2) * C := mul_le_mul_of_nonneg_left (hbound s) (Real.exp_pos _).le
      _ = C * Real.exp (-a * s ^ 2) := mul_comm _ _

/-- Integrability of `((exp (-a * s ^ 2) : ℝ) : ℂ) * f s` for continuous bounded `f : ℝ → ℂ`. -/
lemma en_integrable_gaussian_mul_complex {a C : ℝ} (ha : 0 < a) {f : ℝ → ℂ}
    (hcont : Continuous f) (_hC : 0 ≤ C) (hbound : ∀ s, ‖f s‖ ≤ C) :
    Integrable (fun s : ℝ => ((Real.exp (-a * s ^ 2) : ℝ) : ℂ) * f s) := by
  have hint : Integrable (fun s : ℝ => C * Real.exp (-a * s ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).mul
      hcont).aestronglyMeasurable
  · filter_upwards with s
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-a * s ^ 2) * ‖f s‖
        ≤ Real.exp (-a * s ^ 2) * C := mul_le_mul_of_nonneg_left (hbound s) (Real.exp_pos _).le
      _ = C * Real.exp (-a * s ^ 2) := mul_comm _ _

/-- Elementary `L²` Jensen inequality against a probability density `p`. -/
lemma en_jensen_sq {p f : ℝ → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hp_int : Integrable p) (hp1 : ∫ s, p s = 1)
    (hpf : Integrable (fun s => p s * f s))
    (hpf2 : Integrable (fun s => p s * f s ^ 2)) :
    (∫ s, p s * f s) ^ 2 ≤ ∫ s, p s * f s ^ 2 := by
  set A : ℝ := ∫ s, p s * f s
  have hpt : ∀ s, 0 ≤ p s * f s ^ 2 - 2 * A * (p s * f s) + A ^ 2 * p s := by
    intro s
    have hsq : 0 ≤ p s * (f s - A) ^ 2 := mul_nonneg (hp s) (sq_nonneg _)
    linarith
  have hint1 : Integrable (fun s => p s * f s ^ 2 - 2 * A * (p s * f s)) :=
    hpf2.sub (hpf.const_mul (2 * A))
  have hint2 : Integrable (fun s => p s * f s ^ 2 - 2 * A * (p s * f s) + A ^ 2 * p s) :=
    hint1.add (hp_int.const_mul (A ^ 2))
  have hnonneg : 0 ≤ ∫ s, (p s * f s ^ 2 - 2 * A * (p s * f s) + A ^ 2 * p s) :=
    integral_nonneg hpt
  rw [integral_add hint1 (hp_int.const_mul (A ^ 2)),
    integral_sub hpf2 (hpf.const_mul (2 * A)),
    integral_const_mul, integral_const_mul, hp1] at hnonneg
  change 0 ≤ (∫ s, p s * f s ^ 2) - 2 * A * A + A ^ 2 * 1 at hnonneg
  nlinarith

/-- Elementary `L³` Jensen inequality against a probability density `p` for `f ≥ 0`. -/
lemma en_jensen_cube {p f : ℝ → ℝ} (hp : ∀ s, 0 ≤ p s)
    (hp_int : Integrable p) (hp1 : ∫ s, p s = 1)
    (hf : ∀ s, 0 ≤ f s)
    (hpf : Integrable (fun s => p s * f s))
    (hpf3 : Integrable (fun s => p s * f s ^ 3)) :
    (∫ s, p s * f s) ^ 3 ≤ ∫ s, p s * f s ^ 3 := by
  set A : ℝ := ∫ s, p s * f s
  have hA : 0 ≤ A := integral_nonneg (fun s => mul_nonneg (hp s) (hf s))
  have hpt : ∀ s, 0 ≤ p s * f s ^ 3 - 3 * A ^ 2 * (p s * f s) + 2 * A ^ 3 * p s := by
    intro s
    have hfac : 0 ≤ p s * ((f s - A) ^ 2 * (f s + 2 * A)) :=
      mul_nonneg (hp s) (mul_nonneg (sq_nonneg _) (by linarith [hf s]))
    linarith
  have hint1 : Integrable (fun s => p s * f s ^ 3 - 3 * A ^ 2 * (p s * f s)) :=
    hpf3.sub (hpf.const_mul (3 * A ^ 2))
  have hnonneg : 0 ≤ ∫ s, (p s * f s ^ 3 - 3 * A ^ 2 * (p s * f s) + 2 * A ^ 3 * p s) :=
    integral_nonneg hpt
  rw [integral_add hint1 (hp_int.const_mul (2 * A ^ 3)),
    integral_sub hpf3 (hpf.const_mul (3 * A ^ 2)),
    integral_const_mul, integral_const_mul, hp1] at hnonneg
  change 0 ≤ (∫ s, p s * f s ^ 3) - 3 * A ^ 2 * A + 2 * A ^ 3 * 1 at hnonneg
  nlinarith

/-- Finite Gaussian-decay series bound `∑_{k < K} exp(-c k²) ≤ 1 / (1 - exp(-c))`. -/
lemma en_geom_exp_sum_le {c : ℝ} (hc : 0 < c) (K : ℕ) :
    Finset.sum (Finset.range K) (fun k => Real.exp (-(c * (k : ℝ) ^ 2))) ≤
      1 / (1 - Real.exp (-c)) := by
  set r : ℝ := Real.exp (-c)
  have hr_pos : 0 < r := Real.exp_pos (-c)
  have hr_lt : r < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1 : Finset.sum (Finset.range K) (fun k => Real.exp (-(c * (k : ℝ) ^ 2))) ≤
      Finset.sum (Finset.range K) (fun k => r ^ k) := by
    apply Finset.sum_le_sum
    intro k _
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hnat : k ≤ k * k := Nat.le_mul_self k
      have hcast : (k : ℝ) ≤ (k : ℝ) * (k : ℝ) := by exact_mod_cast hnat
      linarith [sq (k : ℝ)]
    have hexp : -(c * (k : ℝ) ^ 2) ≤ (k : ℝ) * (-c) := by nlinarith
    calc Real.exp (-(c * (k : ℝ) ^ 2))
        ≤ Real.exp ((k : ℝ) * (-c)) := Real.exp_le_exp.mpr hexp
      _ = r ^ k := by rw [← Real.exp_nat_mul]
  have hgeom : Finset.sum (Finset.range K) (fun k => r ^ k) = (1 - r ^ K) / (1 - r) := by
    rw [geom_sum_eq hr_lt.ne]
    have hne1 : r - 1 ≠ 0 := by linarith
    have hne2 : 1 - r ≠ 0 := by linarith
    rw [div_eq_div_iff hne1 hne2]
    ring
  rw [hgeom] at h1
  have hrK : 0 ≤ r ^ K := pow_nonneg hr_pos.le K
  have hden : 0 < 1 - r := sub_pos.mpr hr_lt
  calc Finset.sum (Finset.range K) (fun k => Real.exp (-(c * (k : ℝ) ^ 2)))
      ≤ (1 - r ^ K) / (1 - r) := h1
    _ ≤ 1 / (1 - r) := by
        apply div_le_div_of_nonneg_right _ hden.le
        linarith

/-- Gaussian sum over a `δ`-separated finite set of real points. -/
lemma en_gaussian_sum_sep {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    {δ c T : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hT : 0 < T)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → δ ≤ |f a - f b|) (u : ℝ) :
    Finset.sum S (fun a => Real.exp (-(c * (T * (u - f a)) ^ 2))) ≤
      (2 / (1 - Real.exp (-c))) * (1 / (T * δ) + 1) := by
  let g : α → ℕ := fun a => Nat.floor (T * |u - f a|)
  let K : ℕ := S.sup g + 1
  have hmaps : ∀ a ∈ S, g a ∈ Finset.range K := by
    intro a ha
    rw [Finset.mem_range]
    have hle : g a ≤ S.sup g := Finset.le_sup (f := g) ha
    omega
  have hpart : Finset.sum S (fun a => Real.exp (-(c * (T * (u - f a)) ^ 2))) =
      Finset.sum (Finset.range K) (fun k =>
        Finset.sum (S.filter (fun a => g a = k))
          (fun a => Real.exp (-(c * (T * (u - f a)) ^ 2)))) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to hmaps _
  rw [hpart]
  have hshell : ∀ k ∈ Finset.range K,
      Finset.sum (S.filter (fun a => g a = k))
        (fun a => Real.exp (-(c * (T * (u - f a)) ^ 2))) ≤
      (2 * (1 / (T * δ) + 1)) * Real.exp (-(c * (k : ℝ) ^ 2)) := by
    intro k _
    let Sk := S.filter (fun a => g a = k)
    have hterm : ∀ a ∈ Sk,
        Real.exp (-(c * (T * (u - f a)) ^ 2)) ≤ Real.exp (-(c * (k : ℝ) ^ 2)) := by
      intro a ha
      have hga : g a = k := (Finset.mem_filter.mp ha).2
      have hfl : (k : ℝ) ≤ T * |u - f a| := by
        rw [← hga]
        exact Nat.floor_le (mul_nonneg hT.le (abs_nonneg _))
      have hsq : (k : ℝ) ^ 2 ≤ (T * (u - f a)) ^ 2 := by
        have hab : (T * |u - f a|) ^ 2 = (T * (u - f a)) ^ 2 := by
          rw [mul_pow, mul_pow, sq_abs]
        rw [← hab]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hsum_le : Finset.sum Sk (fun a => Real.exp (-(c * (T * (u - f a)) ^ 2))) ≤
        (Sk.card : ℝ) * Real.exp (-(c * (k : ℝ) ^ 2)) := by
      calc Finset.sum Sk (fun a => Real.exp (-(c * (T * (u - f a)) ^ 2)))
          ≤ Finset.sum Sk (fun _ => Real.exp (-(c * (k : ℝ) ^ 2))) := Finset.sum_le_sum hterm
        _ = (Sk.card : ℝ) * Real.exp (-(c * (k : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    -- Split `Sk` into points with `u ≤ f a` and `f a < u`
    let Spos := Sk.filter (fun a => u ≤ f a)
    let Sneg := Sk.filter (fun a => ¬ u ≤ f a)
    have hcard_split : Sk.card = Spos.card + Sneg.card :=
      (Finset.card_filter_add_card_filter_not (s := Sk) (p := fun a => u ≤ f a)).symm
    have hpos_card : (Spos.card : ℝ) ≤ 1 / (T * δ) + 1 := by
      let e := Spos.equivFin
      let pts : Fin Spos.card → ℝ := fun i => f (e.symm i).1 - (u + (k : ℝ) / T)
      have hI : InIcc (1 / T) pts := by
        intro i
        have hmem := (e.symm i).2
        have hSk := (Finset.mem_filter.mp hmem).1
        have hge : u ≤ f (e.symm i).1 := (Finset.mem_filter.mp hmem).2
        have hga : g (e.symm i).1 = k := (Finset.mem_filter.mp hSk).2
        have hfl1 : (k : ℝ) ≤ T * |u - f (e.symm i).1| := by
          rw [← hga]; exact Nat.floor_le (mul_nonneg hT.le (abs_nonneg _))
        have hfl2 : T * |u - f (e.symm i).1| < (k : ℝ) + 1 := by
          rw [← hga]; exact Nat.lt_floor_add_one _
        have habs : |u - f (e.symm i).1| = f (e.symm i).1 - u := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
        rw [habs] at hfl1 hfl2
        have h1 : (k : ℝ) / T ≤ f (e.symm i).1 - u := (div_le_iff₀ hT).mpr (by linarith)
        have h2 : f (e.symm i).1 - u ≤ ((k : ℝ) + 1) / T :=
          (le_div_iff₀ hT).mpr (by linarith)
        constructor
        · dsimp [pts]; linarith
        · dsimp [pts]
          have hdiv : ((k : ℝ) + 1) / T = (k : ℝ) / T + 1 / T := by ring
          linarith
      have hS' : IsSep δ pts := by
        intro i j hij
        have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h =>
          hij (e.symm.injective (Subtype.ext h))
        have hiS : (e.symm i).1 ∈ S :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (e.symm i).2).1).1
        have hjS : (e.symm j).1 ∈ S :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (e.symm j).2).1).1
        have heq : pts i - pts j = f (e.symm i).1 - f (e.symm j).1 := by dsimp [pts]; ring
        rw [heq]
        exact hsep _ hiS _ hjS hne
      have hc' := card_le_of_isSep_inIcc (div_nonneg zero_le_one hT.le) hδ hI hS'
      have hdiv_eq : (1 / T) / δ = 1 / (T * δ) := by rw [div_div]
      rwa [hdiv_eq] at hc'
    have hneg_card : (Sneg.card : ℝ) ≤ 1 / (T * δ) + 1 := by
      let e := Sneg.equivFin
      let pts : Fin Sneg.card → ℝ := fun i => f (e.symm i).1 - (u - ((k : ℝ) + 1) / T)
      have hI : InIcc (1 / T) pts := by
        intro i
        have hmem := (e.symm i).2
        have hSk := (Finset.mem_filter.mp hmem).1
        have hlt : f (e.symm i).1 < u := lt_of_not_ge (Finset.mem_filter.mp hmem).2
        have hga : g (e.symm i).1 = k := (Finset.mem_filter.mp hSk).2
        have hfl1 : (k : ℝ) ≤ T * |u - f (e.symm i).1| := by
          rw [← hga]; exact Nat.floor_le (mul_nonneg hT.le (abs_nonneg _))
        have hfl2 : T * |u - f (e.symm i).1| < (k : ℝ) + 1 := by
          rw [← hga]; exact Nat.lt_floor_add_one _
        have habs : |u - f (e.symm i).1| = u - f (e.symm i).1 :=
          abs_of_pos (sub_pos.mpr hlt)
        rw [habs] at hfl1 hfl2
        have h1 : (k : ℝ) / T ≤ u - f (e.symm i).1 := (div_le_iff₀ hT).mpr (by linarith)
        have h2 : u - f (e.symm i).1 ≤ ((k : ℝ) + 1) / T :=
          (le_div_iff₀ hT).mpr (by linarith)
        constructor
        · dsimp [pts]; linarith
        · dsimp [pts]
          have hdiv : ((k : ℝ) + 1) / T = (k : ℝ) / T + 1 / T := by ring
          linarith
      have hS' : IsSep δ pts := by
        intro i j hij
        have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h =>
          hij (e.symm.injective (Subtype.ext h))
        have hiS : (e.symm i).1 ∈ S :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (e.symm i).2).1).1
        have hjS : (e.symm j).1 ∈ S :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (e.symm j).2).1).1
        have heq : pts i - pts j = f (e.symm i).1 - f (e.symm j).1 := by dsimp [pts]; ring
        rw [heq]
        exact hsep _ hiS _ hjS hne
      have hc' := card_le_of_isSep_inIcc (div_nonneg zero_le_one hT.le) hδ hI hS'
      have hdiv_eq : (1 / T) / δ = 1 / (T * δ) := by rw [div_div]
      rwa [hdiv_eq] at hc'
    have hSk_card : (Sk.card : ℝ) ≤ 2 * (1 / (T * δ) + 1) := by
      have hcast : (Sk.card : ℝ) = (Spos.card : ℝ) + (Sneg.card : ℝ) := by exact_mod_cast hcard_split
      linarith
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hSk_card (Real.exp_pos _).le)
  calc Finset.sum (Finset.range K) (fun k =>
          Finset.sum (S.filter (fun a => g a = k))
            (fun a => Real.exp (-(c * (T * (u - f a)) ^ 2))))
      ≤ Finset.sum (Finset.range K)
          (fun k => (2 * (1 / (T * δ) + 1)) * Real.exp (-(c * (k : ℝ) ^ 2))) :=
        Finset.sum_le_sum hshell
    _ = (2 * (1 / (T * δ) + 1)) *
          Finset.sum (Finset.range K) (fun k => Real.exp (-(c * (k : ℝ) ^ 2))) := by
        rw [← Finset.mul_sum]
    _ ≤ (2 * (1 / (T * δ) + 1)) * (1 / (1 - Real.exp (-c))) := by
        apply mul_le_mul_of_nonneg_left (en_geom_exp_sum_le hc K)
        positivity
    _ = (2 / (1 - Real.exp (-c))) * (1 / (T * δ) + 1) := by ring

/-- Telescoping tail bound `∑_{d = a + 1}^b 1 / d² ≤ 1 / a - 1 / max a b` for `a ≥ 1`. -/
lemma en_sum_inv_sq_telescope (a b : ℕ) (ha : 1 ≤ a) :
    Finset.sum (Finset.Icc (a + 1) b) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) ≤
      1 / (a : ℝ) - 1 / max (a : ℝ) (b : ℝ) := by
  induction b with
  | zero =>
    have hmax : max (a : ℝ) ((0 : ℕ) : ℝ) = (a : ℝ) := max_eq_left (Nat.cast_nonneg a)
    rw [hmax, sub_self]
    have hemp : Finset.Icc (a + 1) 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
  | succ b ih =>
    by_cases hba : b + 1 ≤ a
    · have hmax : max (a : ℝ) ((b + 1 : ℕ) : ℝ) = (a : ℝ) :=
        max_eq_left (by exact_mod_cast hba)
      have hemp : Finset.Icc (a + 1) (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hmax, hemp, Finset.sum_empty, sub_self]
    · have hab : a ≤ b := by omega
      have hb1 : 1 ≤ b := le_trans ha hab
      have hmax1 : max (a : ℝ) (b : ℝ) = (b : ℝ) := max_eq_right (by exact_mod_cast hab)
      have hmax2 : max (a : ℝ) ((b + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (by omega : a ≤ b + 1))
      rw [hmax1] at ih
      rw [hmax2]
      have hins : Finset.Icc (a + 1) (b + 1) = insert (b + 1) (Finset.Icc (a + 1) b) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : b + 1 ∉ Finset.Icc (a + 1) b := by
        simp only [Finset.mem_Icc]
        omega
      rw [hins, Finset.sum_insert hnot]
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b + 1)
      have hstep : (1 : ℝ) / ((b + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (b : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
        have hcast : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        rw [div_sub_div _ _ hb_pos.ne' (by linarith)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

/-- Bound `∑_{d = D + 1}^N 1 / d² ≤ 1 / D` for `D ≥ 1`. -/
lemma en_sum_inv_sq_Icc_le (D N : ℕ) (hD : 1 ≤ D) :
    Finset.sum (Finset.Icc (D + 1) N) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) ≤ 1 / (D : ℝ) := by
  have h1 := en_sum_inv_sq_telescope D N hD
  have hpos : (0 : ℝ) ≤ 1 / max (D : ℝ) (N : ℝ) := by positivity
  linarith

/-- Bound `∑_{d = 1}^D 1 / d² ≤ 2`. -/
lemma en_sum_inv_sq_one_to_le (D : ℕ) :
    Finset.sum (Finset.Icc 1 D) (fun d => (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 := by
  cases D with
  | zero =>
    simp
  | succ D =>
    have hins : Finset.Icc 1 (D + 1) = insert 1 (Finset.Icc 2 (D + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 (D + 1) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnot]
    have htail := en_sum_inv_sq_Icc_le 1 (D + 1) le_rfl
    norm_num at htail ⊢
    linarith

/-- Elementary log-to-power bound `1 + log x ≤ (1 + 1 / ε) * x ^ ε` for `x ≥ 1`, `ε > 0`. -/
lemma en_one_add_log_le_rpow {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have hxpos : 0 < x := by linarith
  have hpow_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
  have hpow_ge : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have hlog : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos hpow_pos
  rw [Real.log_rpow hxpos] at hlog
  have hlogx : Real.log x ≤ (x ^ ε - 1) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hlogx2 : Real.log x ≤ (1 / ε) * x ^ ε := by
    have : (x ^ ε - 1) / ε ≤ x ^ ε / ε := div_le_div_of_nonneg_right (by linarith) hε.le
    linarith [show x ^ ε / ε = (1 / ε) * x ^ ε by ring]
  linarith

/-- Bound `((Nat.log 2 R : ℝ) + 1) ^ 2 ≤ C * T ^ ε` when `1 ≤ R`, `(R : ℝ) ≤ 2 * T`, `2 ≤ T`. -/
lemma en_log2_sq_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) (T : ℝ), 1 ≤ R → 2 ≤ T → (R : ℝ) ≤ 2 * T →
      ((Nat.log 2 R : ℝ) + 1) ^ 2 ≤ C * T ^ ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (1 / Real.log 2 + 1) * (1 + 2 / ε) * (2 : ℝ) ^ (ε / 2)
  have hA_pos : 0 < A := by positivity
  refine ⟨A ^ 2, sq_pos_of_pos hA_pos, ?_⟩
  intro R T hR hT hRT
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hpow : 2 ^ Nat.log 2 R ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log 2 R ≤ (R : ℝ) := by exact_mod_cast hpow
  have hlog_le : (Nat.log 2 R : ℝ) * Real.log 2 ≤ Real.log (R : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hpow_r
    rwa [Real.log_pow] at h1
  have hnatlog : (Nat.log 2 R : ℝ) ≤ Real.log (R : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hlogR_nonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg hR1
  have hlin : (Nat.log 2 R : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * (1 + Real.log (R : ℝ)) := by
    have h1 : Real.log (R : ℝ) / Real.log 2 = (1 / Real.log 2) * Real.log (R : ℝ) := by ring
    nlinarith [div_pos one_pos hlog2_pos]
  have h2T : (1 : ℝ) ≤ 2 * T := by linarith
  have hlogR_le : Real.log (R : ℝ) ≤ Real.log (2 * T) :=
    Real.log_le_log (by linarith) hRT
  have hrpow := en_one_add_log_le_rpow (ε := ε / 2) (by linarith) h2T
  have hdiv2 : 1 + 1 / (ε / 2) = 1 + 2 / ε := by field_simp
  rw [hdiv2] at hrpow
  have hmul_rpow : (2 * T) ^ (ε / 2) = (2 : ℝ) ^ (ε / 2) * T ^ (ε / 2) :=
    Real.mul_rpow (by norm_num) (by linarith)
  rw [hmul_rpow] at hrpow
  have hbound : (Nat.log 2 R : ℝ) + 1 ≤ A * T ^ (ε / 2) := by
    calc (Nat.log 2 R : ℝ) + 1
        ≤ (1 / Real.log 2 + 1) * (1 + Real.log (R : ℝ)) := hlin
      _ ≤ (1 / Real.log 2 + 1) * (1 + Real.log (2 * T)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (1 / Real.log 2 + 1) * ((1 + 2 / ε) * ((2 : ℝ) ^ (ε / 2) * T ^ (ε / 2))) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = A * T ^ (ε / 2) := by dsimp [A]; ring
  have hsq : ((Nat.log 2 R : ℝ) + 1) ^ 2 ≤ (A * T ^ (ε / 2)) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 R)]
  have hTsq : (T ^ (ε / 2)) ^ 2 = T ^ ε := by
    rw [sq, ← Real.rpow_add (by linarith)]
    congr 1
    ring
  calc ((Nat.log 2 R : ℝ) + 1) ^ 2
      ≤ (A * T ^ (ε / 2)) ^ 2 := hsq
    _ = A ^ 2 * (T ^ (ε / 2)) ^ 2 := by ring
    _ = A ^ 2 * T ^ ε := by rw [hTsq]

/-!
Section 2: Gaussian shift inequality for Dirichlet polynomials
-/

/-- Gaussian shift inequality: for any `S ⊆ [M + 1, 3 M]`, `|τ₀ - τ| ≤ 1`,
    `‖F(τ)‖²` is controlled by a Gaussian average of `‖Ftilde(τ₀ - s)‖²` where
    `ctilde n = c n * exp((log (n / M))²)`. -/
lemma en_dirPoly_sq_shift_le {M : ℕ} (hM : 1 ≤ M) (S : Finset ℕ)
    (hS : ∀ n ∈ S, M + 1 ≤ n ∧ n ≤ 3 * M) (c : ℕ → ℂ) (τ τ₀ : ℝ) (hτ : |τ₀ - τ| ≤ 1) :
    let ctilde : ℕ → ℂ := fun n =>
      c n * ((Real.exp ((Real.log ((n : ℝ) / (M : ℝ))) ^ 2) : ℝ) : ℂ)
    let F : ℝ → ℂ := fun u =>
      Finset.sum S (fun n => c n * Complex.exp ((u : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
    let Ftilde : ℝ → ℂ := fun u =>
      Finset.sum S (fun n =>
        ctilde n * Complex.exp ((u : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
    ‖F τ‖ ^ 2 ≤ (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
      ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (τ₀ - s)‖ ^ 2 := by
  intro ctilde F Ftilde
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsqrt4pi_pos : 0 < Real.sqrt (4 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpi_div : Real.pi / ((1 : ℝ) / 4) = 4 * Real.pi := by ring
  -- Continuity and uniform bound on `Ftilde`
  have hFtilde_cont : Continuous Ftilde := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  let B : ℝ := Finset.sum S (fun n => ‖ctilde n‖)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hFtilde_bound : ∀ u : ℝ, ‖Ftilde u‖ ≤ B := by
    intro u
    calc ‖Ftilde u‖
        ≤ Finset.sum S (fun n =>
            ‖ctilde n * Complex.exp ((u : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖) :=
          norm_sum_le S _
      _ = B := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [norm_mul, en_norm_cexp_real_mul_I, mul_one]
  -- Exact Gaussian convolution identity for `F τ`
  have hconv :
      F τ = ∫ s : ℝ,
        ((((1 / Real.sqrt (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) : ℝ) : ℂ) *
          Complex.exp ((s : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ))) * Ftilde (τ - s) := by
    have hterm_eq : ∀ s : ℝ,
        ((((1 / Real.sqrt (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) : ℝ) : ℂ) *
          Complex.exp ((s : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ))) * Ftilde (τ - s) =
        Finset.sum S (fun n =>
          (((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) * ctilde n *
            Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) *
          Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (s : ℂ) ^ 2 +
            ((-Real.log ((n : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I * (s : ℂ))) := by
      intro s
      dsimp [Ftilde]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have h1 := (hS n hn).1
        exact_mod_cast (by omega : 0 < n)
      have hlog_div : Real.log ((n : ℝ) / (M : ℝ)) = Real.log (n : ℝ) - Real.log (M : ℝ) :=
        Real.log_div hn_pos.ne' hM_pos.ne'
      have hexp_real : ((Real.exp (-(1 / 4 : ℝ) * s ^ 2) : ℝ) : ℂ) =
          Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (s : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]
        congr 1
        push_cast
        ring
      rw [Complex.ofReal_mul, hexp_real]
      have hrearr :
          (((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
            Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
            Complex.exp ((s : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ))) *
            (ctilde n * Complex.exp (((τ - s : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) =
          (((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) * ctilde n) *
            (Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
              Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (s : ℂ) ^ 2 +
                ((-Real.log ((n : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I * (s : ℂ))) := by
        have hcomb :
            Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
              Complex.exp ((s : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ)) *
              Complex.exp (((τ - s : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) =
            Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
              Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (s : ℂ) ^ 2 +
                ((-Real.log ((n : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I * (s : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          rw [hlog_div]
          push_cast
          ring
        calc (((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
              Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
              Complex.exp ((s : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ))) *
              (ctilde n * Complex.exp (((τ - s : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
            = (((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) * ctilde n) *
                (Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (s : ℂ) ^ 2) *
                  Complex.exp ((s : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ)) *
                  Complex.exp (((τ - s : ℝ) : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hcomb]
      rw [hrearr]
      ring
    simp_rw [hterm_eq]
    rw [integral_finsetSum]
    · dsimp [F]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [integral_const_mul, en_gaussian_fourier (1 / 4) (by norm_num)]
      rw [hpi_div]
      have hsq_eq : (-Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / (4 * ((1 : ℝ) / 4)) =
          (Real.log ((n : ℝ) / (M : ℝ))) ^ 2 := by ring
      rw [hsq_eq]
      dsimp [ctilde]
      have hcancel_sqrt :
          ((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, one_div_mul_cancel hsqrt4pi_pos.ne', Complex.ofReal_one]
      have hcancel_exp :
          ((Real.exp ((Real.log ((n : ℝ) / (M : ℝ))) ^ 2) : ℝ) : ℂ) *
            Complex.exp (-(((Real.log ((n : ℝ) / (M : ℝ))) ^ 2 : ℝ) : ℂ)) = 1 := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        simp
      symm
      calc ((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
            (c n * ((Real.exp ((Real.log ((n : ℝ) / (M : ℝ))) ^ 2) : ℝ) : ℂ)) *
            Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) *
            (((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
              Complex.exp (-(((Real.log ((n : ℝ) / (M : ℝ))) ^ 2 : ℝ) : ℂ)))
          = (((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ) * ((Real.sqrt (4 * Real.pi) : ℝ) : ℂ)) *
            (((Real.exp ((Real.log ((n : ℝ) / (M : ℝ))) ^ 2) : ℝ) : ℂ) *
              Complex.exp (-(((Real.log ((n : ℝ) / (M : ℝ))) ^ 2 : ℝ) : ℂ))) *
            (c n * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))) := by ring
        _ = c n * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)) := by
            rw [hcancel_sqrt, hcancel_exp, one_mul, one_mul]
    · intro n _
      apply Integrable.const_mul
      have hq := integrable_cexp_quadratic (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num)
        (((-Real.log ((n : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I) 0
      refine hq.congr (Filter.Eventually.of_forall (fun s => ?_))
      simp only [add_zero]
  -- Bound `‖F τ‖` by the real integral and apply `L²` Jensen
  let p : ℝ → ℝ := fun s => (1 / Real.sqrt (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * s ^ 2)
  have hp_nonneg : ∀ s, 0 ≤ p s := fun s => by dsimp [p]; positivity
  have hp_int : Integrable p := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  have hp1 : ∫ s, p s = 1 := by
    have h := en_integral_gaussian_prob (1 / 4) (by norm_num)
    rwa [hpi_div] at h
  have hnorm_le : ‖F τ‖ ≤ ∫ s : ℝ, p s * ‖Ftilde (τ - s)‖ := by
    rw [hconv]
    calc ‖∫ s : ℝ,
            ((((1 / Real.sqrt (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) : ℝ) : ℂ) *
              Complex.exp ((s : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ))) * Ftilde (τ - s)‖
        ≤ ∫ s : ℝ,
            ‖((((1 / Real.sqrt (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * s ^ 2) : ℝ) : ℂ) *
              Complex.exp ((s : ℂ) * Complex.I * (Real.log (M : ℝ) : ℂ))) * Ftilde (τ - s)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ s : ℝ, p s * ‖Ftilde (τ - s)‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            en_norm_cexp_real_mul_I, mul_one, abs_of_nonneg (hp_nonneg s)]
  have hpf : Integrable (fun s => p s * ‖Ftilde (τ - s)‖) := by
    have h1 := en_integrable_gaussian_mul_real (a := 1 / 4) (by norm_num)
      (f := fun s => ‖Ftilde (τ - s)‖)
      (continuous_norm.comp (hFtilde_cont.comp (continuous_const.sub continuous_id)))
      hB_nonneg (fun s => by rw [abs_of_nonneg (norm_nonneg _)]; exact hFtilde_bound _)
    simpa [p, mul_assoc] using h1.const_mul (1 / Real.sqrt (4 * Real.pi))
  have hpf2 : Integrable (fun s => p s * ‖Ftilde (τ - s)‖ ^ 2) := by
    have h1 := en_integrable_gaussian_mul_real (a := 1 / 4) (by norm_num)
      (f := fun s => ‖Ftilde (τ - s)‖ ^ 2)
      ((continuous_norm.comp (hFtilde_cont.comp (continuous_const.sub continuous_id))).pow 2)
      (sq_nonneg B)
      (fun s => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (Ftilde (τ - s)), hFtilde_bound (τ - s)])
    simpa [p, mul_assoc] using h1.const_mul (1 / Real.sqrt (4 * Real.pi))
  have hsq1 : ‖F τ‖ ^ 2 ≤ ∫ s : ℝ, p s * ‖Ftilde (τ - s)‖ ^ 2 := by
    calc ‖F τ‖ ^ 2
        ≤ (∫ s : ℝ, p s * ‖Ftilde (τ - s)‖) ^ 2 := by
          nlinarith [norm_nonneg (F τ)]
      _ ≤ ∫ s : ℝ, p s * ‖Ftilde (τ - s)‖ ^ 2 := en_jensen_sq hp_nonneg hp_int hp1 hpf hpf2
  -- Change variables `u = τ - s`, shift Gaussian center from `τ` to `τ₀`, change back `s = τ₀ - u`
  have hsub1 : ∫ s : ℝ, p s * ‖Ftilde (τ - s)‖ ^ 2 =
      ∫ u : ℝ, p (τ - u) * ‖Ftilde u‖ ^ 2 := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ => p (τ - u) * ‖Ftilde u‖ ^ 2) volume τ
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
    dsimp only
    rw [sub_sub_cancel]
  have hint_left : Integrable (fun u : ℝ => p (τ - u) * ‖Ftilde u‖ ^ 2) := by
    have h := hpf2.comp_sub_left τ
    refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
    dsimp only [Function.comp_apply]
    rw [sub_sub_cancel]
  have hint_right : Integrable (fun u : ℝ =>
      (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
        (Real.exp (-((τ₀ - u) ^ 2 / 8)) * ‖Ftilde u‖ ^ 2)) := by
    have h1 := en_integrable_gaussian_mul_real (a := 1 / 8) (by norm_num)
      (f := fun s => ‖Ftilde (τ₀ - s)‖ ^ 2)
      ((continuous_norm.comp (hFtilde_cont.comp (continuous_const.sub continuous_id))).pow 2)
      (sq_nonneg B)
      (fun s => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (Ftilde (τ₀ - s)), hFtilde_bound (τ₀ - s)])
    have h2 : Integrable (fun u : ℝ => Real.exp (-((τ₀ - u) ^ 2 / 8)) * ‖Ftilde u‖ ^ 2) := by
      have h3 := h1.comp_sub_left τ₀
      refine h3.congr (Filter.Eventually.of_forall (fun u => ?_))
      dsimp only [Function.comp_apply]
      have hring : -(1 / 8 : ℝ) * (τ₀ - u) ^ 2 = -((τ₀ - u) ^ 2 / 8) := by ring
      rw [sub_sub_cancel, hring]
    exact h2.const_mul _
  have hshift_pt : ∀ u : ℝ,
      p (τ - u) * ‖Ftilde u‖ ^ 2 ≤
        (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          (Real.exp (-((τ₀ - u) ^ 2 / 8)) * ‖Ftilde u‖ ^ 2) := by
    intro u
    have hdiff_sq : (τ₀ - τ) ^ 2 ≤ 1 := by
      have hab : |τ₀ - τ| ^ 2 ≤ 1 ^ 2 := by nlinarith [abs_nonneg (τ₀ - τ)]
      rwa [sq_abs, one_pow] at hab
    have hquad : -(1 / 4 : ℝ) * (τ - u) ^ 2 ≤ 1 / 4 - (τ₀ - u) ^ 2 / 8 := by
      have hdecomp : (τ₀ - u) = (τ₀ - τ) + (τ - u) := by ring
      nlinarith [sq_nonneg ((τ₀ - τ) - (τ - u))]
    have hexp_le : Real.exp (-(1 / 4 : ℝ) * (τ - u) ^ 2) ≤
        Real.exp (1 / 4) * Real.exp (-((τ₀ - u) ^ 2 / 8)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    dsimp [p]
    have h1 : (1 / Real.sqrt (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * (τ - u) ^ 2) ≤
        (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) * Real.exp (-((τ₀ - u) ^ 2 / 8)) := by
      calc (1 / Real.sqrt (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * (τ - u) ^ 2)
          ≤ (1 / Real.sqrt (4 * Real.pi)) *
              (Real.exp (1 / 4) * Real.exp (-((τ₀ - u) ^ 2 / 8))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) * Real.exp (-((τ₀ - u) ^ 2 / 8)) := by
            ring
    calc (1 / Real.sqrt (4 * Real.pi)) * Real.exp (-(1 / 4 : ℝ) * (τ - u) ^ 2) * ‖Ftilde u‖ ^ 2
        ≤ ((Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            Real.exp (-((τ₀ - u) ^ 2 / 8))) * ‖Ftilde u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            (Real.exp (-((τ₀ - u) ^ 2 / 8)) * ‖Ftilde u‖ ^ 2) := by ring
  have hsub2 : ∫ u : ℝ, Real.exp (-((τ₀ - u) ^ 2 / 8)) * ‖Ftilde u‖ ^ 2 =
      ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (τ₀ - s)‖ ^ 2 := by
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun u : ℝ => Real.exp (-((τ₀ - u) ^ 2 / 8)) * ‖Ftilde u‖ ^ 2) volume τ₀
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
    dsimp only
    rw [sub_sub_cancel]
  calc ‖F τ‖ ^ 2
      ≤ ∫ s : ℝ, p s * ‖Ftilde (τ - s)‖ ^ 2 := hsq1
    _ = ∫ u : ℝ, p (τ - u) * ‖Ftilde u‖ ^ 2 := hsub1
    _ ≤ ∫ u : ℝ, (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          (Real.exp (-((τ₀ - u) ^ 2 / 8)) * ‖Ftilde u‖ ^ 2) :=
        integral_mono hint_left hint_right hshift_pt
    _ = (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          ∫ u : ℝ, Real.exp (-((τ₀ - u) ^ 2 / 8)) * ‖Ftilde u‖ ^ 2 := integral_const_mul _ _
    _ = (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (τ₀ - s)‖ ^ 2 := by rw [hsub2]

/-!
Section 3: Step 1 (`en_energy_le_discrete_third`)
-/

/-- Energy is bounded by a discrete third moment of `gmR`. -/
lemma en_energy_le_discrete_third {N R : ℕ} {σ : ℝ} {b : ℕ → ℂ} {t : Fin R → ℝ}
    (hN : 2 ≤ N)
    (hb : ∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖b n‖ ≤ 1)
    (hS : IsSep 1 t)
    (hlarge : ∀ i : Fin R, (N : ℝ) ^ σ ≤ ‖posDirPoly N b (t i)‖) :
    (N : ℝ) ^ (2 * σ) * gmEnergy t ≤
      (3 * Real.sqrt 2 * Real.exp (33 / 4)) *
        Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n₁ =>
          Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n₂ =>
            ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) := by
  let S := Finset.Icc (N + 1) (2 * N)
  have hS_sub : ∀ n ∈ S, N + 1 ≤ n ∧ n ≤ 3 * N := by
    intro n hn
    have hmem := Finset.mem_Icc.mp hn
    omega
  let ctilde : ℕ → ℂ := fun n =>
    b n * ((Real.exp ((Real.log ((n : ℝ) / (N : ℝ))) ^ 2) : ℝ) : ℂ)
  let F : ℝ → ℂ := fun u =>
    Finset.sum S (fun n => b n * Complex.exp ((u : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
  let Ftilde : ℝ → ℂ := fun u =>
    Finset.sum S (fun n =>
      ctilde n * Complex.exp ((u : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ)))
  -- `F τ = posDirPoly N b τ`
  have hF_eq : ∀ τ : ℝ, F τ = posDirPoly N b τ := by
    intro τ
    dsimp [F, posDirPoly, S]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have h1 := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : 0 < n)
    have hn_ne : (n : ℂ) ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : n ≠ 0)
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    congr 2
    ring
  -- Bound `‖ctilde n‖ ≤ Real.exp 4` on `S`
  have hctilde_le : ∀ n ∈ S, ‖ctilde n‖ ≤ Real.exp 4 := by
    intro n hn
    have hmem := Finset.mem_Icc.mp hn
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hratio_ge : (1 : ℝ) ≤ (n : ℝ) / (N : ℝ) := by
      rw [one_le_div hN_pos]
      exact_mod_cast (by omega : N ≤ n)
    have hratio_le : (n : ℝ) / (N : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hN_pos]
      exact_mod_cast (by omega : n ≤ 2 * N)
    have hlog_ge : 0 ≤ Real.log ((n : ℝ) / (N : ℝ)) := Real.log_nonneg hratio_ge
    have hlog_le : Real.log ((n : ℝ) / (N : ℝ)) ≤ 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < (n : ℝ) / (N : ℝ))
      linarith
    have hsq_le : (Real.log ((n : ℝ) / (N : ℝ))) ^ 2 ≤ 4 := by nlinarith
    dsimp [ctilde]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc ‖b n‖ * Real.exp ((Real.log ((n : ℝ) / (N : ℝ))) ^ 2)
        ≤ 1 * Real.exp 4 := mul_le_mul (hb n hn) (Real.exp_le_exp.mpr hsq_le)
          (Real.exp_pos _).le zero_le_one
      _ = Real.exp 4 := one_mul _
  -- Continuity and integrability of `s ↦ exp(-(s^2/8)) * ‖Ftilde (τ₀ - s)‖²`
  have hFtilde_cont : Continuous Ftilde := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const))
  let B : ℝ := Finset.sum S (fun n => ‖ctilde n‖)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hFtilde_bound : ∀ u : ℝ, ‖Ftilde u‖ ≤ B := by
    intro u
    calc ‖Ftilde u‖
        ≤ Finset.sum S (fun n =>
            ‖ctilde n * Complex.exp ((u : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))‖) :=
          norm_sum_le S _
      _ = B := by
          refine Finset.sum_congr rfl (fun n _ => ?_)
          rw [norm_mul, en_norm_cexp_real_mul_I, mul_one]
  have hint_shift : ∀ τ₀ : ℝ,
      Integrable (fun s : ℝ => Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (τ₀ - s)‖ ^ 2) := by
    intro τ₀
    have h1 := en_integrable_gaussian_mul_real (a := 1 / 8) (by norm_num)
      (f := fun s => ‖Ftilde (τ₀ - s)‖ ^ 2)
      ((continuous_norm.comp (hFtilde_cont.comp (continuous_const.sub continuous_id))).pow 2)
      (sq_nonneg B)
      (fun s => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (Ftilde (τ₀ - s)), hFtilde_bound (τ₀ - s)])
    refine h1.congr (Filter.Eventually.of_forall (fun s => ?_))
    dsimp only
    have hring : -(1 / 8 : ℝ) * s ^ 2 = -(s ^ 2 / 8) := by ring
    rw [hring]
  -- For each `(i, j, k)`, at most 3 choices of `l` satisfy `|t i + t j - t k - t l| ≤ 1`
  have hl_card : ∀ (i j k : Fin R),
      (((Finset.univ : Finset (Fin R)).filter
        (fun l => |t i + t j - t k - t l| ≤ 1)).card : ℝ) ≤ 3 := by
    intro i j k
    let L := (Finset.univ : Finset (Fin R)).filter (fun l => |t i + t j - t k - t l| ≤ 1)
    let e := L.equivFin
    let pts : Fin L.card → ℝ := fun idx => t (e.symm idx).1 - (t i + t j - t k - 1)
    have hI : InIcc 2 pts := by
      intro idx
      have hle := abs_le.mp (Finset.mem_filter.mp (e.symm idx).2).2
      exact ⟨by dsimp [pts]; linarith, by dsimp [pts]; linarith⟩
    have hS' : IsSep 1 pts := by
      intro a b hab
      have hne : (e.symm a).1 ≠ (e.symm b).1 := fun h =>
        hab (e.symm.injective (Subtype.ext h))
      have heq : pts a - pts b = t (e.symm a).1 - t (e.symm b).1 := by dsimp [pts]; ring
      rw [heq]
      exact hS _ _ hne
    have hc := card_le_of_isSep_inIcc (T := 2) (δ := 1) (by norm_num) zero_lt_one hI hS'
    linarith
  -- Step A: bound `(N : ℝ)^(2*σ) * gmEnergy t` by triple sum of Gaussian integrals
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN2σ : ((N : ℝ) ^ σ) ^ 2 = (N : ℝ) ^ (2 * σ) := by
    rw [sq, ← Real.rpow_add hN_pos]
    congr 1
    ring
  let Eset := (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
    (fun q => |t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2| ≤ 1)
  have hE_eq : gmEnergy t = (Eset.card : ℝ) := rfl
  have hstepA : (N : ℝ) ^ (2 * σ) * gmEnergy t ≤
      3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) := by
    have hsum1 : (N : ℝ) ^ (2 * σ) * gmEnergy t ≤
        Finset.sum Eset (fun q => ‖F (t q.2.2.2)‖ ^ 2) := by
      have hconst : (N : ℝ) ^ (2 * σ) * gmEnergy t =
          Finset.sum Eset (fun _ => (N : ℝ) ^ (2 * σ)) := by
        rw [hE_eq, mul_comm, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      apply Finset.sum_le_sum
      intro q _
      rw [hF_eq, ← hN2σ]
      have h1 := hlarge q.2.2.2
      nlinarith [Real.rpow_nonneg hN_pos.le σ]
    have hsum2 : Finset.sum Eset (fun q => ‖F (t q.2.2.2)‖ ^ 2) ≤
        Finset.sum Eset (fun q =>
          (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t q.1 + t q.2.1 - t q.2.2.1 - s)‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro q hq
      have hcond := (Finset.mem_filter.mp hq).2
      exact en_dirPoly_sq_shift_le (by omega) S hS_sub b (t q.2.2.2)
        (t q.1 + t q.2.1 - t q.2.2.1) hcond
    have hsum3 : Finset.sum Eset (fun q =>
          (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
            ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t q.1 + t q.2.1 - t q.2.2.1 - s)‖ ^ 2) ≤
        3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
                ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) := by
      -- Rewrite sum over `Eset` as 4-fold sum with indicator
      have h4 : Finset.sum Eset (fun q =>
            (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
              ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t q.1 + t q.2.1 - t q.2.2.1 - s)‖ ^ 2) =
          Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
                Finset.sum ((Finset.univ : Finset (Fin R)).filter
                    (fun l => |t i + t j - t k - t l| ≤ 1)) (fun _ =>
                  (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
                    ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) *
                      ‖Ftilde (t i + t j - t k - s)‖ ^ 2)))) := by
        rw [Finset.sum_filter]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun k _ => ?_)))
        rw [Finset.sum_filter]
      rw [h4, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hfac_nonneg : 0 ≤ (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2 := by
        apply mul_nonneg (by positivity)
        exact integral_nonneg (fun s => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      calc (((Finset.univ : Finset (Fin R)).filter
              (fun l => |t i + t j - t k - t l| ≤ 1)).card : ℝ) *
            ((Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
              ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2)
          ≤ 3 * ((Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
              ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hl_card i j k) hfac_nonneg
        _ = 3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
              ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2 := by ring
    exact hsum1.trans (hsum2.trans hsum3)
  -- Step B: pointwise bound on triple sum for every `s : ℝ`
  have hpt_triple : ∀ s : ℝ,
      Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
            ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) ≤
      Real.exp 8 * Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
        ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) := by
    intro s
    -- Complex identity for the triple sum
    have hcomp :
        ((Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
                ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) : ℝ) : ℂ) =
        Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
          ctilde n₁ * star (ctilde n₂) *
            Complex.exp (-(s : ℂ) * Complex.I * (Real.log ((n₁ : ℝ) / (n₂ : ℝ)) : ℂ)) *
            gmR t ((n₁ : ℝ) / (n₂ : ℝ)) * gmR t ((n₁ : ℝ) / (n₂ : ℝ)) *
            star (gmR t ((n₁ : ℝ) / (n₂ : ℝ))))) := by
      have hnorm_sq : ∀ u : ℝ,
          ((‖Ftilde u‖ ^ 2 : ℝ) : ℂ) =
            Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
              ctilde n₁ * star (ctilde n₂) *
                Complex.exp ((u : ℂ) * Complex.I * (Real.log ((n₁ : ℝ) / (n₂ : ℝ)) : ℂ)))) := by
        intro u
        have h1 : ((‖Ftilde u‖ ^ 2 : ℝ) : ℂ) = Ftilde u * (starRingEnd ℂ) (Ftilde u) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1]
        dsimp [Ftilde]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun n₁ hn₁ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n₂ hn₂ => ?_)
        have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by
          have := (Finset.mem_Icc.mp hn₁).1; exact_mod_cast (by omega : 0 < n₁)
        have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by
          have := (Finset.mem_Icc.mp hn₂).1; exact_mod_cast (by omega : 0 < n₂)
        rw [map_mul, en_conj_cexp_real_mul_I]
        have hexp :
            Complex.exp ((u : ℂ) * Complex.I * (Real.log (n₁ : ℝ) : ℂ)) *
              Complex.exp (-(u : ℂ) * Complex.I * (Real.log (n₂ : ℝ) : ℂ)) =
            Complex.exp ((u : ℂ) * Complex.I * (Real.log ((n₁ : ℝ) / (n₂ : ℝ)) : ℂ)) := by
          rw [← Complex.exp_add, Real.log_div hn₁_pos.ne' hn₂_pos.ne']
          congr 1
          push_cast
          ring
        calc (ctilde n₁ * Complex.exp ((u : ℂ) * Complex.I * (Real.log (n₁ : ℝ) : ℂ))) *
              ((starRingEnd ℂ) (ctilde n₂) * Complex.exp (-(u : ℂ) * Complex.I * (Real.log (n₂ : ℝ) : ℂ)))
            = ctilde n₁ * (starRingEnd ℂ) (ctilde n₂) *
                (Complex.exp ((u : ℂ) * Complex.I * (Real.log (n₁ : ℝ) : ℂ)) *
                  Complex.exp (-(u : ℂ) * Complex.I * (Real.log (n₂ : ℝ) : ℂ))) := by ring
          _ = ctilde n₁ * star (ctilde n₂) *
                Complex.exp ((u : ℂ) * Complex.I * (Real.log ((n₁ : ℝ) / (n₂ : ℝ)) : ℂ)) := by
              rw [hexp, Complex.star_def]
      simp only [Complex.ofReal_sum]
      simp_rw [hnorm_sq]
      trans Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              ctilde n₁ * star (ctilde n₂) *
                Complex.exp (((t i + t j - t k - s : ℝ) : ℂ) * Complex.I *
                  (Real.log ((n₁ : ℝ) / (n₂ : ℝ)) : ℂ)))))))
      · conv_lhs =>
          arg 2; ext i; arg 2; ext j
          rw [Finset.sum_comm]
          arg 2; ext n₁
          rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
          arg 2; ext n₁
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun n₁ _ => ?_)
        rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl (fun n₁ hn₁ => Finset.sum_congr rfl (fun n₂ hn₂ => ?_))
        have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by
          have := (Finset.mem_Icc.mp hn₁).1; exact_mod_cast (by omega : 0 < n₁)
        have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by
          have := (Finset.mem_Icc.mp hn₂).1; exact_mod_cast (by omega : 0 < n₂)
        have habs_eq : |(n₁ : ℝ) / (n₂ : ℝ)| = (n₁ : ℝ) / (n₂ : ℝ) :=
          abs_of_pos (div_pos hn₁_pos hn₂_pos)
        set L : ℝ := Real.log ((n₁ : ℝ) / (n₂ : ℝ))
        have hfactor : ∀ (i j k : Fin R),
            ctilde n₁ * star (ctilde n₂) *
              Complex.exp (((t i + t j - t k - s : ℝ) : ℂ) * Complex.I * (L : ℂ)) =
            (ctilde n₁ * star (ctilde n₂) * Complex.exp (-(s : ℂ) * Complex.I * (L : ℂ))) *
              Complex.exp ((t i : ℂ) * Complex.I * (L : ℂ)) *
              Complex.exp ((t j : ℂ) * Complex.I * (L : ℂ)) *
              star (Complex.exp ((t k : ℂ) * Complex.I * (L : ℂ))) := by
          intro i j k
          rw [en_star_cexp_real_mul_I]
          have hexp :
              Complex.exp (-(s : ℂ) * Complex.I * (L : ℂ)) *
                Complex.exp ((t i : ℂ) * Complex.I * (L : ℂ)) *
                Complex.exp ((t j : ℂ) * Complex.I * (L : ℂ)) *
                Complex.exp (-(t k : ℂ) * Complex.I * (L : ℂ)) =
              Complex.exp (((t i + t j - t k - s : ℝ) : ℂ) * Complex.I * (L : ℂ)) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          calc ctilde n₁ * star (ctilde n₂) *
                Complex.exp (((t i + t j - t k - s : ℝ) : ℂ) * Complex.I * (L : ℂ))
              = ctilde n₁ * star (ctilde n₂) *
                  (Complex.exp (-(s : ℂ) * Complex.I * (L : ℂ)) *
                    Complex.exp ((t i : ℂ) * Complex.I * (L : ℂ)) *
                    Complex.exp ((t j : ℂ) * Complex.I * (L : ℂ)) *
                    Complex.exp (-(t k : ℂ) * Complex.I * (L : ℂ))) := by rw [hexp]
            _ = _ := by ring
        simp_rw [hfactor]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        have hgmR : Finset.sum (Finset.univ : Finset (Fin R))
            (fun i => Complex.exp ((t i : ℂ) * Complex.I * (L : ℂ))) =
            gmR t ((n₁ : ℝ) / (n₂ : ℝ)) := by
          dsimp [gmR, L]
          rw [habs_eq]
        have hgmR_star : Finset.sum (Finset.univ : Finset (Fin R))
            (fun k => star (Complex.exp ((t k : ℂ) * Complex.I * (L : ℂ)))) =
            star (gmR t ((n₁ : ℝ) / (n₂ : ℝ))) := by
          rw [← star_sum, hgmR]
        rw [hgmR_star]
        have hinner_j : ∀ i : Fin R,
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              ctilde n₁ * star (ctilde n₂) * Complex.exp (-(s : ℂ) * Complex.I * (L : ℂ)) *
                Complex.exp ((t i : ℂ) * Complex.I * (L : ℂ)) *
                Complex.exp ((t j : ℂ) * Complex.I * (L : ℂ))) =
            ctilde n₁ * star (ctilde n₂) * Complex.exp (-(s : ℂ) * Complex.I * (L : ℂ)) *
              Complex.exp ((t i : ℂ) * Complex.I * (L : ℂ)) * gmR t ((n₁ : ℝ) / (n₂ : ℝ)) := by
          intro i
          rw [← Finset.mul_sum, hgmR]
        simp_rw [hinner_j]
        rw [← Finset.sum_mul, ← Finset.mul_sum, hgmR]
    -- Take norm of both sides of `hcomp`
    have hnonneg : 0 ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
            ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have hnorm_lhs :
        ‖((Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
              Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
                ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) : ℝ) : ℂ)‖ =
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    rw [← hnorm_lhs, hcomp]
    calc ‖Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
            ctilde n₁ * star (ctilde n₂) *
              Complex.exp (-(s : ℂ) * Complex.I * (Real.log ((n₁ : ℝ) / (n₂ : ℝ)) : ℂ)) *
              gmR t ((n₁ : ℝ) / (n₂ : ℝ)) * gmR t ((n₁ : ℝ) / (n₂ : ℝ)) *
              star (gmR t ((n₁ : ℝ) / (n₂ : ℝ)))))‖
        ≤ Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
            ‖ctilde n₁ * star (ctilde n₂) *
              Complex.exp (-(s : ℂ) * Complex.I * (Real.log ((n₁ : ℝ) / (n₂ : ℝ)) : ℂ)) *
              gmR t ((n₁ : ℝ) / (n₂ : ℝ)) * gmR t ((n₁ : ℝ) / (n₂ : ℝ)) *
              star (gmR t ((n₁ : ℝ) / (n₂ : ℝ)))‖)) := by
          exact (norm_sum_le S _).trans (Finset.sum_le_sum (fun n₁ _ => norm_sum_le S _))
      _ ≤ Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
            Real.exp 8 * ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) := by
          refine Finset.sum_le_sum (fun n₁ hn₁ => Finset.sum_le_sum (fun n₂ hn₂ => ?_))
          simp only [norm_mul, norm_star]
          have hexp1 : ‖Complex.exp (-(s : ℂ) * Complex.I *
              (Real.log ((n₁ : ℝ) / (n₂ : ℝ)) : ℂ))‖ = 1 := by
            have := en_norm_cexp_real_mul_I (-s) (Real.log ((n₁ : ℝ) / (n₂ : ℝ)))
            simpa using this
          rw [hexp1, mul_one]
          have hc1 := hctilde_le n₁ hn₁
          have hc2 := hctilde_le n₂ hn₂
          have hprod : ‖ctilde n₁‖ * ‖ctilde n₂‖ ≤ Real.exp 8 := by
            calc ‖ctilde n₁‖ * ‖ctilde n₂‖
                ≤ Real.exp 4 * Real.exp 4 :=
                  mul_le_mul hc1 hc2 (norm_nonneg _) (Real.exp_pos _).le
              _ = Real.exp 8 := by rw [← Real.exp_add]; norm_num
          have hcube : ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ * ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ *
              ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ = ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3 := by ring
          calc ‖ctilde n₁‖ * ‖ctilde n₂‖ * ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ *
                ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ * ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖
              = (‖ctilde n₁‖ * ‖ctilde n₂‖) * ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3 := by
                rw [← hcube]; ring
            _ ≤ Real.exp 8 * ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3 :=
                mul_le_mul_of_nonneg_right hprod (pow_nonneg (norm_nonneg _) 3)
      _ = Real.exp 8 * Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
            ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) := by
          simp_rw [← Finset.mul_sum]
  -- Step C: combine triple sum of integrals into one integral and plug in `hpt_triple`
  have hswap :
      Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
            ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) =
      ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) *
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) := by
    have h1 : ∀ i j : Fin R,
        Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
          ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2) =
        ∫ s : ℝ, Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
          Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2) := fun i j =>
      (integral_finsetSum _ (fun k _ => hint_shift _)).symm
    have h2 : ∀ i : Fin R,
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          ∫ s : ℝ, Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
            Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2)) =
        ∫ s : ℝ, Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
            Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2)) := fun i =>
      (integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun k _ => hint_shift _))).symm
    have h3 :
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          ∫ s : ℝ, Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) =
        ∫ s : ℝ, Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) :=
      (integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ (fun j _ =>
          integrable_finsetSum _ (fun k _ => hint_shift _)))).symm
    simp_rw [h1, h2, h3]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun s => ?_))
    simp_rw [← Finset.mul_sum]
  have hint_sum : Integrable (fun s : ℝ => Real.exp (-(s ^ 2 / 8)) *
      Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
            ‖Ftilde (t i + t j - t k - s)‖ ^ 2)))) := by
    have heq : (fun s : ℝ => Real.exp (-(s ^ 2 / 8)) *
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              ‖Ftilde (t i + t j - t k - s)‖ ^ 2)))) =
        (fun s : ℝ => Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              Real.exp (-(s ^ 2 / 8)) * ‖Ftilde (t i + t j - t k - s)‖ ^ 2)))) := by
      funext s; simp_rw [Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => hint_shift _)))
  set M3 : ℝ := Real.exp 8 * Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
      ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3))
  have hint_M3 : Integrable (fun s : ℝ => Real.exp (-(s ^ 2 / 8)) * M3) := by
    have h1 := (integrable_exp_neg_mul_sq (b := 1 / 8) (by norm_num)).mul_const M3
    refine h1.congr (Filter.Eventually.of_forall (fun s => ?_))
    dsimp only
    have hring : -(1 / 8 : ℝ) * s ^ 2 = -(s ^ 2 / 8) := by ring
    rw [hring]
  have hint_val : ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) = Real.sqrt (8 * Real.pi) := by
    have h1 := integral_gaussian (1 / 8 : ℝ)
    have hring : (fun s : ℝ => Real.exp (-(s ^ 2 / 8))) =
        (fun s : ℝ => Real.exp (-(1 / 8 : ℝ) * s ^ 2)) := by
      funext s; congr 1; ring
    rw [hring, h1]
    congr 1
    ring
  have hconst_eq :
      3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) * Real.sqrt (8 * Real.pi) * Real.exp 8 =
      3 * Real.sqrt 2 * Real.exp (33 / 4) := by
    have hsq8 : Real.sqrt (8 * Real.pi) = Real.sqrt 2 * Real.sqrt (4 * Real.pi) := by
      rw [← Real.sqrt_mul (by norm_num)]
      congr 1
      ring
    have hexp : Real.exp (1 / 4) * Real.exp 8 = Real.exp (33 / 4) := by
      rw [← Real.exp_add]; norm_num
    have hpos : Real.sqrt (4 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [hsq8]
    calc 3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          (Real.sqrt 2 * Real.sqrt (4 * Real.pi)) * Real.exp 8
        = 3 * Real.sqrt 2 * (Real.exp (1 / 4) * Real.exp 8) *
            (Real.sqrt (4 * Real.pi) / Real.sqrt (4 * Real.pi)) := by ring
      _ = 3 * Real.sqrt 2 * Real.exp (33 / 4) := by rw [hexp, div_self hpos, mul_one]
  calc (N : ℝ) ^ (2 * σ) * gmEnergy t
      ≤ 3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) *
            Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
              Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
                Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
                  ‖Ftilde (t i + t j - t k - s)‖ ^ 2))) := by
        rw [← hswap]; exact hstepA
    _ ≤ 3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) *
          ∫ s : ℝ, Real.exp (-(s ^ 2 / 8)) * M3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact integral_mono hint_sum hint_M3
          (fun s => mul_le_mul_of_nonneg_left (hpt_triple s) (Real.exp_pos _).le)
    _ = 3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) * (Real.sqrt (8 * Real.pi) * M3) := by
        rw [integral_mul_const, hint_val]
    _ = (3 * (Real.exp (1 / 4) / Real.sqrt (4 * Real.pi)) * Real.sqrt (8 * Real.pi) *
          Real.exp 8) * Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
            ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) := by
        dsimp [M3]; ring
    _ = (3 * Real.sqrt 2 * Real.exp (33 / 4)) *
          Finset.sum S (fun n₁ => Finset.sum S (fun n₂ =>
            ‖gmR t ((n₁ : ℝ) / (n₂ : ℝ))‖ ^ 3)) := by rw [hconst_eq]

/-!
Section 4: Weighted Gaussian `L²`, `L⁴`, `L³` moments and small-gcd bound (Piece 1)
-/

/-- Energy is at least `R²` (via diagonal quadruples `(i, j, i, j)`). -/
lemma en_energy_ge_sq {R : ℕ} (t : Fin R → ℝ) :
    (R : ℝ) ^ 2 ≤ gmEnergy t := by
  let Eset := (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
    (fun q => |t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2| ≤ 1)
  let φ : Fin R × Fin R → Fin R × Fin R × Fin R × Fin R := fun p => (p.1, p.2, p.1, p.2)
  have hmaps : Set.MapsTo φ (↑(Finset.univ : Finset (Fin R × Fin R))) (↑Eset) := by
    intro p _
    simp only [Finset.mem_coe, Eset, Finset.mem_filter, Finset.mem_univ, true_and, φ]
    have h0 : t p.1 + t p.2 - t p.1 - t p.2 = 0 := by ring
    rw [h0, abs_zero]
    exact zero_le_one
  have hinj : Set.InjOn φ (↑(Finset.univ : Finset (Fin R × Fin R))) := by
    intro p₁ _ p₂ _ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  have hcard : (Finset.univ : Finset (Fin R × Fin R)).card ≤ Eset.card :=
    Finset.card_le_card_of_injOn φ hmaps hinj
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  have hcast : (R : ℝ) * (R : ℝ) ≤ (Eset.card : ℝ) := by exact_mod_cast hcard
  dsimp [gmEnergy]
  linarith [sq (R : ℝ)]

/-- Energy is at most `3 * R³` for `1`-separated `t`. -/
lemma en_energy_le_cube {R : ℕ} {t : Fin R → ℝ} (hS : IsSep 1 t) :
    gmEnergy t ≤ 3 * (R : ℝ) ^ 3 := by
  let Eset := (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
    (fun q => |t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2| ≤ 1)
  have hcard_eq : (Eset.card : ℝ) =
      Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
            (((Finset.univ : Finset (Fin R)).filter
              (fun l => |t i + t j - t k - t l| ≤ 1)).card : ℝ)))) := by
    have hnat : Eset.card =
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              ((Finset.univ : Finset (Fin R)).filter
                (fun l => |t i + t j - t k - t l| ≤ 1)).card))) := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => ?_)))
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hnat
  have hl_le : ∀ (i j k : Fin R),
      (((Finset.univ : Finset (Fin R)).filter
        (fun l => |t i + t j - t k - t l| ≤ 1)).card : ℝ) ≤ 3 := by
    intro i j k
    let L := (Finset.univ : Finset (Fin R)).filter (fun l => |t i + t j - t k - t l| ≤ 1)
    let e := L.equivFin
    let pts : Fin L.card → ℝ := fun idx => t (e.symm idx).1 - (t i + t j - t k - 1)
    have hI : InIcc 2 pts := by
      intro idx
      have hle := abs_le.mp (Finset.mem_filter.mp (e.symm idx).2).2
      exact ⟨by dsimp [pts]; linarith, by dsimp [pts]; linarith⟩
    have hS' : IsSep 1 pts := by
      intro a b hab
      have hne : (e.symm a).1 ≠ (e.symm b).1 := fun h =>
        hab (e.symm.injective (Subtype.ext h))
      have heq : pts a - pts b = t (e.symm a).1 - t (e.symm b).1 := by dsimp [pts]; ring
      rw [heq]
      exact hS _ _ hne
    have hc := card_le_of_isSep_inIcc (T := 2) (δ := 1) (by norm_num) zero_lt_one hI hS'
    linarith
  dsimp [gmEnergy]
  change (Eset.card : ℝ) ≤ 3 * (R : ℝ) ^ 3
  rw [hcard_eq]
  calc Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun k =>
              (((Finset.univ : Finset (Fin R)).filter
                (fun l => |t i + t j - t k - t l| ≤ 1)).card : ℝ))))
      ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun _ =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun _ =>
            Finset.sum (Finset.univ : Finset (Fin R)) (fun _ => (3 : ℝ)))) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
          Finset.sum_le_sum (fun k _ => hl_le i j k)))
    _ = 3 * (R : ℝ) ^ 3 := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- Weighted Gaussian `L²` moment of `∑ c_i exp(i t_i u)` for `1`-separated `t`. -/
lemma en_weighted_R_l2 {R : ℕ} {t : Fin R → ℝ} {c : Fin R → ℂ} {C₀ : ℝ}
    (hC₀ : 0 ≤ C₀) (hc : ∀ i, ‖c i‖ ≤ C₀) (hS : IsSep 1 t) :
    ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) *
        ‖Finset.sum (Finset.univ : Finset (Fin R))
          (fun i => c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)))‖ ^ 2 ≤
      (Real.sqrt (4 * Real.pi) * (4 / (1 - Real.exp (-1)))) * C₀ ^ 2 * (R : ℝ) := by
  let F : ℝ → ℂ := fun u => Finset.sum (Finset.univ : Finset (Fin R))
    (fun i => c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)))
  have hpi_div : Real.pi / ((1 : ℝ) / 4) = 4 * Real.pi := by ring
  -- Complex expansion of the integral
  have hcomp :
      ((∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 2 : ℝ) : ℂ) =
      Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
        Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
          c i * star (c j) *
            (((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
              Complex.exp (-(((t i - t j) ^ 2 : ℝ) : ℂ))))) := by
    rw [← integral_complex_ofReal]
    have hpt : ∀ u : ℝ,
        ((Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 2 : ℝ) : ℂ) =
        Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            (c i * star (c j)) *
              Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (u : ℂ) ^ 2 +
                ((t i - t j : ℝ) : ℂ) * Complex.I * (u : ℂ)))) := by
      intro u
      rw [Complex.ofReal_mul]
      have hsq : ((‖F u‖ ^ 2 : ℝ) : ℂ) = F u * (starRingEnd ℂ) (F u) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsq]
      dsimp [F]
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, en_conj_cexp_real_mul_I, Complex.ofReal_exp]
      have hexp :
          Complex.exp ((-(u ^ 2 / 4) : ℝ) : ℂ) *
            Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)) *
            Complex.exp (-(t j : ℂ) * Complex.I * (u : ℂ)) =
          Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (u : ℂ) ^ 2 +
            ((t i - t j : ℝ) : ℂ) * Complex.I * (u : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc Complex.exp ((-(u ^ 2 / 4) : ℝ) : ℂ) *
            ((c i * Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ))) *
              ((starRingEnd ℂ) (c j) * Complex.exp (-(t j : ℂ) * Complex.I * (u : ℂ))))
          = c i * (starRingEnd ℂ) (c j) *
              (Complex.exp ((-(u ^ 2 / 4) : ℝ) : ℂ) *
                Complex.exp ((t i : ℂ) * Complex.I * (u : ℂ)) *
                Complex.exp (-(t j : ℂ) * Complex.I * (u : ℂ))) := by ring
        _ = _ := by rw [hexp]
    simp_rw [hpt]
    have hint_ij : ∀ i j : Fin R,
        Integrable (fun u : ℝ =>
          (c i * star (c j)) *
            Complex.exp (-(((1 / 4 : ℝ) : ℂ)) * (u : ℂ) ^ 2 +
              ((t i - t j : ℝ) : ℂ) * Complex.I * (u : ℂ))) := by
      intro i j
      apply Integrable.const_mul
      have hq := integrable_cexp_quadratic (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num)
        (((t i - t j : ℝ) : ℂ) * Complex.I) 0
      refine hq.congr (Filter.Eventually.of_forall (fun u => ?_))
      simp only [add_zero]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint_ij i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => hint_ij i j)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [integral_const_mul, en_gaussian_fourier (1 / 4) (by norm_num), hpi_div]
    congr 3
    ring
  have hnonneg : 0 ≤ ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 2 :=
    integral_nonneg (fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hnorm_lhs :
      ‖((∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 2 : ℝ) : ℂ)‖ =
      ∫ u : ℝ, Real.exp (-(u ^ 2 / 4)) * ‖F u‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  rw [← hnorm_lhs, hcomp]
  calc ‖Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            c i * star (c j) *
              (((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
                Complex.exp (-(((t i - t j) ^ 2 : ℝ) : ℂ)))))‖
      ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            ‖c i * star (c j) *
              (((Real.sqrt (4 * Real.pi) : ℝ) : ℂ) *
                Complex.exp (-(((t i - t j) ^ 2 : ℝ) : ℂ)))‖)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun i =>
          Finset.sum (Finset.univ : Finset (Fin R)) (fun j =>
            (C₀ ^ 2 * Real.sqrt (4 * Real.pi)) * Real.exp (-((1 : ℝ) * (1 * (t i - t j)) ^ 2)))) := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        have hexp_norm : ‖Complex.exp (-(((t i - t j) ^ 2 : ℝ) : ℂ))‖ =
            Real.exp (-((1 : ℝ) * (1 * (t i - t j)) ^ 2)) := by
          rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
          congr 1
          ring
        rw [hexp_norm]
        have hcc : ‖c i‖ * ‖c j‖ ≤ C₀ ^ 2 := by
          rw [sq]; exact mul_le_mul (hc i) (hc j) (norm_nonneg _) hC₀
        calc ‖c i‖ * ‖c j‖ * (Real.sqrt (4 * Real.pi) * Real.exp (-((1 : ℝ) * (1 * (t i - t j)) ^ 2)))
            = (‖c i‖ * ‖c j‖) * Real.sqrt (4 * Real.pi) *
                Real.exp (-((1 : ℝ) * (1 * (t i - t j)) ^ 2)) := by ring
          _ ≤ (C₀ ^ 2 * Real.sqrt (4 * Real.pi)) *
                Real.exp (-((1 : ℝ) * (1 * (t i - t j)) ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _)
    _ ≤ Finset.sum (Finset.univ : Finset (Fin R)) (fun _ =>
          (C₀ ^ 2 * Real.sqrt (4 * Real.pi)) * ((2 / (1 - Real.exp (-1))) * (1 / (1 * 1) + 1))) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact en_gaussian_sum_sep Finset.univ t zero_lt_one zero_lt_one zero_lt_one
          (fun a _ b _ hab => hS a b hab) (t i)
    _ = (Real.sqrt (4 * Real.pi) * (4 / (1 - Real.exp (-1)))) * C₀ ^ 2 * (R : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Every shifted integer energy shell `⌊t_i + t_j - t_k - t_l⌋ = m` has size `≤ 3 * gmEnergy t`. -/
lemma en_energy_shift_card_le {R : ℕ} (t : Fin R → ℝ) (m : ℤ) :
    (((Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
      (fun q => Int.floor (t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2) = m)).card : ℝ) ≤
      3 * gmEnergy t := by
  let P := (Finset.univ : Finset (Fin R × Fin R))
  let A : Finset ℤ := P.image (fun p => Int.floor (t p.1 + t p.2))
  let r : ℤ → ℕ := fun a => (P.filter (fun p => Int.floor (t p.1 + t p.2) = a)).card
  have hr_zero : ∀ a : ℤ, a ∉ A → r a = 0 := by
    intro a ha
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hEq
    exact ha (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hEq⟩)
  -- Step 1: `∑ a ∈ A, (r a)² ≤ gmEnergy t`
  have hsum_r2 : Finset.sum A (fun a => (r a : ℝ) ^ 2) ≤ gmEnergy t := by
    let Eset := (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
      (fun q => |t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2| ≤ 1)
    let Sdiag := A.biUnion (fun a =>
      let Pa := P.filter (fun p => Int.floor (t p.1 + t p.2) = a)
      (Pa ×ˢ Pa).image (fun pq => (pq.1.1, pq.1.2, pq.2.1, pq.2.2)))
    have hsub : Sdiag ⊆ Eset := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨a, _, hq2⟩
      rcases Finset.mem_image.mp hq2 with ⟨⟨p₁, p₂⟩, hp, rfl⟩
      rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
      have h1 : Int.floor (t p₁.1 + t p₁.2) = a := (Finset.mem_filter.mp hp₁).2
      have h2 : Int.floor (t p₂.1 + t p₂.2) = a := (Finset.mem_filter.mp hp₂).2
      have h1a : (a : ℝ) ≤ t p₁.1 + t p₁.2 := by rw [← h1]; exact Int.floor_le _
      have h1b : t p₁.1 + t p₁.2 < (a : ℝ) + 1 := by rw [← h1]; exact Int.lt_floor_add_one _
      have h2a : (a : ℝ) ≤ t p₂.1 + t p₂.2 := by rw [← h2]; exact Int.floor_le _
      have h2b : t p₂.1 + t p₂.2 < (a : ℝ) + 1 := by rw [← h2]; exact Int.lt_floor_add_one _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdisj : Set.PairwiseDisjoint (↑A : Set ℤ) (fun a =>
        let Pa := P.filter (fun p => Int.floor (t p.1 + t p.2) = a)
        (Pa ×ˢ Pa).image (fun pq => (pq.1.1, pq.1.2, pq.2.1, pq.2.2))) := by
      intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      rcases Finset.mem_image.mp hq₁ with ⟨⟨p₁, p₂⟩, hp₁, hEq₁⟩
      rcases Finset.mem_image.mp hq₂ with ⟨⟨p₁', p₂'⟩, hp₂, hEq₂⟩
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have hpair : p₁ = p₁' := by
        have hEq : (p₁.1, p₁.2, p₂.1, p₂.2) = (p₁'.1, p₁'.2, p₂'.1, p₂'.2) := hEq₁.trans hEq₂.symm
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext hEq.1 hEq.2.1
      rw [hpair] at h1
      exact hne (h1.symm.trans h2)
    have hcard_eq : Sdiag.card = Finset.sum A (fun a => r a * r a) := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hinj : Function.Injective
          (fun pq : (Fin R × Fin R) × (Fin R × Fin R) => (pq.1.1, pq.1.2, pq.2.1, pq.2.2)) := by
        intro x y h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product]
    have hle_nat : Finset.sum A (fun a => r a * r a) ≤ Eset.card := by
      rw [← hcard_eq]; exact Finset.card_le_card hsub
    have hle_real : Finset.sum A (fun a => (r a : ℝ) ^ 2) ≤ (Eset.card : ℝ) := by
      have hcast : Finset.sum A (fun a => (r a : ℝ) * (r a : ℝ)) ≤ (Eset.card : ℝ) := by
        exact_mod_cast hle_nat
      simpa [sq] using hcast
    exact hle_real
  -- Step 2: cover the `m`-shell by `a ∈ A` and `b ∈ {a - m - 1, a - m, a - m + 1}`
  let Qm := (Finset.univ : Finset (Fin R × Fin R × Fin R × Fin R)).filter
    (fun q => Int.floor (t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2) = m)
  let cov := A.biUnion (fun a =>
    let Pa := P.filter (fun p => Int.floor (t p.1 + t p.2) = a)
    let Pb := P.filter (fun p =>
      Int.floor (t p.1 + t p.2) = a - m - 1 ∨
      Int.floor (t p.1 + t p.2) = a - m ∨
      Int.floor (t p.1 + t p.2) = a - m + 1)
    (Pa ×ˢ Pb).image (fun pq => (pq.1.1, pq.1.2, pq.2.1, pq.2.2)))
  have hQm_sub : Qm ⊆ cov := by
    intro q hq
    have hm := (Finset.mem_filter.mp hq).2
    set a : ℤ := Int.floor (t q.1 + t q.2.1)
    set b : ℤ := Int.floor (t q.2.2.1 + t q.2.2.2)
    have ha_mem : a ∈ A := Finset.mem_image.mpr ⟨(q.1, q.2.1), Finset.mem_univ _, rfl⟩
    have ha1 : (a : ℝ) ≤ t q.1 + t q.2.1 := Int.floor_le _
    have ha2 : t q.1 + t q.2.1 < (a : ℝ) + 1 := Int.lt_floor_add_one _
    have hb1 : (b : ℝ) ≤ t q.2.2.1 + t q.2.2.2 := Int.floor_le _
    have hb2 : t q.2.2.1 + t q.2.2.2 < (b : ℝ) + 1 := Int.lt_floor_add_one _
    have hm1 : (m : ℝ) ≤ t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2 := by
      rw [← hm]; exact Int.floor_le _
    have hm2 : t q.1 + t q.2.1 - t q.2.2.1 - t q.2.2.2 < (m : ℝ) + 1 := by
      rw [← hm]; exact Int.lt_floor_add_one _
    have hlt1 : ((a - b - 1 : ℤ) : ℝ) < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hlt2 : (m : ℝ) < ((a - b + 1 : ℤ) : ℝ) := by push_cast; linarith
    have hint1 : a - b - 1 < m + 1 := by exact_mod_cast hlt1
    have hint2 : m < a - b + 1 := by exact_mod_cast hlt2
    have hb_cases : b = a - m - 1 ∨ b = a - m ∨ b = a - m + 1 := by omega
    refine Finset.mem_biUnion.mpr ⟨a, ha_mem, Finset.mem_image.mpr ⟨((q.1, q.2.1), (q.2.2.1, q.2.2.2)), ?_, rfl⟩⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_cases⟩⟩
  have hQm_card : (Qm.card : ℝ) ≤
      Finset.sum A (fun a => (r a : ℝ) * ((r (a - m - 1) : ℝ) + (r (a - m) : ℝ) + (r (a - m + 1) : ℝ))) := by
    have hnat : Qm.card ≤ Finset.sum A (fun a => r a * (r (a - m - 1) + r (a - m) + r (a - m + 1))) := by
      calc Qm.card
          ≤ cov.card := Finset.card_le_card hQm_sub
        _ ≤ Finset.sum A (fun a =>
              let Pa := P.filter (fun p => Int.floor (t p.1 + t p.2) = a)
              let Pb := P.filter (fun p =>
                Int.floor (t p.1 + t p.2) = a - m - 1 ∨
                Int.floor (t p.1 + t p.2) = a - m ∨
                Int.floor (t p.1 + t p.2) = a - m + 1)
              ((Pa ×ˢ Pb).image (fun pq => (pq.1.1, pq.1.2, pq.2.1, pq.2.2))).card) :=
            Finset.card_biUnion_le
        _ ≤ Finset.sum A (fun a => r a * (r (a - m - 1) + r (a - m) + r (a - m + 1))) := by
            apply Finset.sum_le_sum
            intro a _
            refine (Finset.card_image_le).trans ?_
            rw [Finset.card_product]
            apply Nat.mul_le_mul_left
            have hsub_b :
                P.filter (fun p => Int.floor (t p.1 + t p.2) = a - m - 1 ∨
                  Int.floor (t p.1 + t p.2) = a - m ∨ Int.floor (t p.1 + t p.2) = a - m + 1) ⊆
                (P.filter (fun p => Int.floor (t p.1 + t p.2) = a - m - 1) ∪
                  P.filter (fun p => Int.floor (t p.1 + t p.2) = a - m)) ∪
                  P.filter (fun p => Int.floor (t p.1 + t p.2) = a - m + 1) := by
              intro p hp
              rcases (Finset.mem_filter.mp hp).2 with h1 | h2 | h3
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
            exact (Finset.card_le_card hsub_b).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  -- Step 3: for any shift `d : ℤ`, `∑ a ∈ A, r a * r (a - d) ≤ ∑ a ∈ A, (r a)²`
  have hshift_amgm : ∀ d : ℤ,
      Finset.sum A (fun a => (r a : ℝ) * (r (a - d) : ℝ)) ≤
      Finset.sum A (fun a => (r a : ℝ) ^ 2) := by
    intro d
    have h1 : Finset.sum A (fun a => (r a : ℝ) * (r (a - d) : ℝ)) ≤
        Finset.sum A (fun a => ((r a : ℝ) ^ 2 + (r (a - d) : ℝ) ^ 2) / 2) := by
      apply Finset.sum_le_sum
      intro a _
      nlinarith [sq_nonneg ((r a : ℝ) - (r (a - d) : ℝ))]
    have h2 : Finset.sum A (fun a => (r (a - d) : ℝ) ^ 2) ≤ Finset.sum A (fun a => (r a : ℝ) ^ 2) := by
      have hinj : Function.Injective (fun a : ℤ => a - d) := fun x y h => by dsimp only at h; omega
      have hreidx : Finset.sum A (fun a => (r (a - d) : ℝ) ^ 2) =
          Finset.sum (A.image (fun a => a - d)) (fun b => (r b : ℝ) ^ 2) := by
        rw [Finset.sum_image (fun x _ y _ h => hinj h)]
      rw [hreidx]
      have hsplit : Finset.sum (A.image (fun a => a - d)) (fun b => (r b : ℝ) ^ 2) =
          Finset.sum ((A.image (fun a => a - d)).filter (fun b => b ∈ A)) (fun b => (r b : ℝ) ^ 2) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro b _ hb_not
        have hbA : b ∉ A := fun h => hb_not (Finset.mem_filter.mpr ⟨by assumption, h⟩)
        simp [hr_zero b hbA]
      rw [hsplit]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun b hb => (Finset.mem_filter.mp hb).2) (fun _ _ _ => sq_nonneg _)
    have h3 : Finset.sum A (fun a => ((r a : ℝ) ^ 2 + (r (a - d) : ℝ) ^ 2) / 2) =
        (Finset.sum A (fun a => (r a : ℝ) ^ 2) + Finset.sum A (fun a => (r (a - d) : ℝ) ^ 2)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    linarith
  have hsum_split :
      Finset.sum A (fun a => (r a : ℝ) * ((r (a - m - 1) : ℝ) + (r (a - m) : ℝ) + (r (a - m + 1) : ℝ))) =
      Finset.sum A (fun a => (r a : ℝ) * (r (a - (m + 1)) : ℝ)) +
      Finset.sum A (fun a => (r a : ℝ) * (r (a - m) : ℝ)) +
      Finset.sum A (fun a => (r a : ℝ) * (r (a - (m - 1)) : ℝ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : a - m - 1 = a - (m + 1) := by ring
    have h2 : a - m + 1 = a - (m - 1) := by ring
    rw [h1, h2]
    ring
  linarith [hshift_amgm (m + 1), hshift_amgm m, hshift_amgm (m - 1), hsum_r2]


end
end GMProof
