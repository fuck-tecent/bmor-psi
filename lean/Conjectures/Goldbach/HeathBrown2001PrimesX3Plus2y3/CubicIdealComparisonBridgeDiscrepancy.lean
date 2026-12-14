import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeTypeI
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeTypeII
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassQuantPIT
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.HarmanSieveCubic
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.SieveBoundsCubic

/-!
# Ideal Comparison Bridge (Part 3): Quantitative PIT Interface & Fundamental Lemma Type I Comparison

Provides the third layer of `CubicIdealComparisonBridge`:
1. `QuantPITBounds`: explicit quantitative ray-class prime ideal counting interface,
   instantiated unconditionally by `quantPITBounds_unconditional` from `CubicRayClassQuantPIT`.
2. Multiplicative density proximity `abs_typeIDensity_sub_idealTypeIDensityMul_le` for squarefree
   moduli coprime to `primorial Y` (`Y >= 24`).
3. Fundamental Lemma sifted Type I bounds for `aIdealWeight N Y` and `bIdealWeight N Y` on
   multiples of squarefree `d` via `SieveBoundsCubic.fundamental_lemma_sieve`.
4. Master Type I sifted comparison `sum_abs_harmanSiftSum_idealDiffWeight_le` comparing
   `harmanSiftSum (3 * N^3 / d) (fun m => aIdealWeight N Y (d * m)) z₀` against
   `harmanSiftSum (3 * N^3 / d) (fun m => bIdealWeight N Y (d * m)) z₀` uniformly over
   any set `Dset` of squarefree `d <= D` coprime to `primorial z₀`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

noncomputable section

/-! ## Section 1: Explicit Quantitative Ray-Class PIT Interface -/

/-- Explicit quantitative ray-class prime ideal counting error bounds consumed by the
    Heath-Brown 2001 final comparison bridge. -/
structure QuantPITBounds : Prop where
  /-- Quantitative Chebyshev prime ideal asymptotic `|cubicTheta X - X| <= C * X / (log X)^10`. -/
  cubicTheta_quant :
    ∃ (C_th X₁ : ℝ), 0 < C_th ∧ 16 ≤ X₁ ∧
      ∀ X : ℝ, X₁ ≤ X → |cubicTheta X - X| ≤ C_th * X / (Real.log X) ^ 10
  /-- Uniform ray-class Grossencharacter prime ideal Chebyshev bound for all moduli `M >= 1`. -/
  rayTheta_quant :
    ∀ {M : ℕ}, 1 ≤ M →
      ∃ (C_M X₁ : ℝ), 0 < C_M ∧ 16 ≤ X₁ ∧
        ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
          X₁ ≤ X → (|j| : ℝ) ≤ (Real.log X) ^ 4 → (|k| : ℝ) ≤ (Real.log X) ^ 4 →
          ‖rayTheta χ j k X - (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (X : ℂ))‖ ≤
            C_M * X / (Real.log X) ^ 10
  /-- Nontrivial ray-class Grossencharacter prime ideal counting bound `rayPi χ j k X`. -/
  rayPi_nontrivial :
    ∀ {M : ℕ}, 1 ≤ M →
      ∃ (C_pi X₂ : ℝ), 0 < C_pi ∧ 16 ≤ X₂ ∧
        ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
          (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
          X₂ ≤ X → (|j| : ℝ) ≤ (Real.log X) ^ 3 → (|k| : ℝ) ≤ (Real.log X) ^ 3 →
          ‖rayPi χ j k X‖ ≤ C_pi * X / (Real.log X) ^ 10
  /-- Short-interval trivial-character prime ideal counting asymptotic `rayPi χ 0 0`. -/
  rayPi_short_trivial :
    ∀ {M : ℕ}, 1 ≤ M →
      ∃ (C_tr X₂ : ℝ), 0 < C_tr ∧ 16 ≤ X₂ ∧
        ∀ (χ : RayChar M) (X Δ : ℝ),
          ¬ χ.isNontrivial → X₂ ≤ X → 0 ≤ Δ → Δ ≤ X →
          ‖rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - ((Δ / Real.log X : ℝ) : ℂ)‖ ≤
            C_tr * (X / (Real.log X) ^ 10 + Δ ^ 2 / (X * (Real.log X) ^ 2))

/-- Unconditional instantiation of `QuantPITBounds` directly from `CubicRayClassQuantPIT`. -/
theorem quantPITBounds_unconditional : QuantPITBounds where
  cubicTheta_quant := cubicTheta_quant_asymptotic
  rayTheta_quant := fun hM => rayTheta_quant_uniform hM
  rayPi_nontrivial := fun hM => rayPi_quant_nontrivial hM
  rayPi_short_trivial := fun hM => rayPi_short_interval_trivial hM

/-- Siegel-Walfisz uniform quantitative ray-class prime ideal counting interface (Plan A):
    provides arbitrary log-power savings `(log X)^(-B)` uniformly over moduli `M <= (log X)^A`
    and Grossencharacter frequencies `|j|, |k| <= (log X)^A`. -/
structure QuantPITBoundsSW : Prop where
  /-- Arbitrary log-power quantitative Chebyshev prime ideal asymptotic. -/
  cubicTheta_quant :
    ∀ B : ℕ, ∃ (C X₁ : ℝ), 0 < C ∧ 16 ≤ X₁ ∧
      ∀ X : ℝ, X₁ ≤ X → |cubicTheta X - X| ≤ C * X / (Real.log X) ^ B
  /-- Siegel-Walfisz uniform ray-class Grossencharacter Chebyshev bound. -/
  rayTheta_quant_sw :
    ∀ A B : ℕ, ∃ (C X₁ : ℝ), 0 < C ∧ 16 ≤ X₁ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
        X₁ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A → (|j| : ℝ) ≤ (Real.log X) ^ A →
        (|k| : ℝ) ≤ (Real.log X) ^ A →
        ‖rayTheta χ j k X - (if χ.isNontrivial ∨ (j, k) ≠ (0, 0) then 0 else (X : ℂ))‖ ≤
          C * X / (Real.log X) ^ B
  /-- Siegel-Walfisz uniform nontrivial ray-class prime ideal counting bound. -/
  rayPi_nontrivial_sw :
    ∀ A B : ℕ, ∃ (C X₂ : ℝ), 0 < C ∧ 16 ≤ X₂ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (X : ℝ),
        (χ.isNontrivial ∨ (j, k) ≠ (0, 0)) →
        X₂ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A → (|j| : ℝ) ≤ (Real.log X) ^ A →
        (|k| : ℝ) ≤ (Real.log X) ^ A →
        ‖rayPi χ j k X‖ ≤ C * X / (Real.log X) ^ B
  /-- Siegel-Walfisz uniform short-interval trivial-character prime ideal asymptotic. -/
  rayPi_short_trivial_sw :
    ∀ A B : ℕ, ∃ (C X₂ : ℝ), 0 < C ∧ 16 ≤ X₂ ∧
      ∀ {M : ℕ}, 1 ≤ M → ∀ (χ : RayChar M) (X Δ : ℝ),
        ¬ χ.isNontrivial → X₂ ≤ X → (M : ℝ) ≤ (Real.log X) ^ A → 0 ≤ Δ → Δ ≤ X →
        ‖rayPi χ 0 0 (X + Δ) - rayPi χ 0 0 X - ((Δ / Real.log X : ℝ) : ℂ)‖ ≤
          C * (X / (Real.log X) ^ B + Δ ^ 2 / (X * (Real.log X) ^ 2))

/-! ## Section 2: Density Bounds & Multiplicative Proximity -/

lemma typeIDensity_le_six_div {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    typeIDensity p ≤ 6 / (p : ℝ) := by
  have h1 := abs_typeIDensity_sub_idealTypeIDensity_le hp hp5
  have h2 := idealTypeIDensity_le_four_div hp hp5
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have h3 : typeIDensity p ≤ idealTypeIDensity p + 6 / (p : ℝ) ^ 2 := by
    have := (abs_sub_le_iff.mp h1).1
    linarith
  have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have h5 : 6 / (p : ℝ) ^ 2 ≤ 2 / (p : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hp_pos]
    nlinarith
  have h6 : 4 / (p : ℝ) + 2 / (p : ℝ) = 6 / (p : ℝ) := by ring
  linarith

/-- Telescoping bound on the difference of two finite products of nonnegative reals. -/
lemma abs_prod_sub_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (f g M : α → ℝ)
    (hf0 : ∀ a ∈ S, 0 ≤ f a) (hg0 : ∀ a ∈ S, 0 ≤ g a)
    (hfM : ∀ a ∈ S, f a ≤ M a) (hgM : ∀ a ∈ S, g a ≤ M a) :
    |(∏ a ∈ S, f a) - (∏ a ∈ S, g a)| ≤
      ∑ a ∈ S, |f a - g a| * ∏ b ∈ S.erase a, M b := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf0_s : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
    have hg0_s : ∀ x ∈ s, 0 ≤ g x := fun x hx => hg0 x (Finset.mem_insert_of_mem hx)
    have hfM_s : ∀ x ∈ s, f x ≤ M x := fun x hx => hfM x (Finset.mem_insert_of_mem hx)
    have hgM_s : ∀ x ∈ s, g x ≤ M x := fun x hx => hgM x (Finset.mem_insert_of_mem hx)
    have hM_nn : ∀ x ∈ insert a s, 0 ≤ M x := fun x hx => le_trans (hf0 x hx) (hfM x hx)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : f a * (∏ x ∈ s, f x) - g a * (∏ x ∈ s, g x) =
        (f a - g a) * (∏ x ∈ s, f x) + g a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)) := by ring
    rw [hsplit]
    have htri := abs_add_le ((f a - g a) * ∏ x ∈ s, f x)
      (g a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x)))
    have h1 : |(f a - g a) * ∏ x ∈ s, f x| ≤ |f a - g a| * ∏ b ∈ (insert a s).erase a, M b := by
      rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg hf0_s), Finset.erase_insert ha]
      have hprod_le : ∏ x ∈ s, f x ≤ ∏ x ∈ s, M x := by
        clear ha ih hsplit htri hf0 hg0 hfM hgM hM_nn
        induction s using Finset.induction_on with
        | empty => simp
        | insert y t hy iht =>
          rw [Finset.prod_insert hy, Finset.prod_insert hy]
          exact mul_le_mul (hfM_s y (Finset.mem_insert_self y t))
            (iht (fun x hx => hf0_s x (Finset.mem_insert_of_mem hx))
              (fun x hx => hg0_s x (Finset.mem_insert_of_mem hx))
              (fun x hx => hfM_s x (Finset.mem_insert_of_mem hx))
              (fun x hx => hgM_s x (Finset.mem_insert_of_mem hx)))
            (Finset.prod_nonneg fun x hx => hf0_s x (Finset.mem_insert_of_mem hx))
            (le_trans (hf0_s y (Finset.mem_insert_self y t)) (hfM_s y (Finset.mem_insert_self y t)))
      exact mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
    have h2 : |g a * ((∏ x ∈ s, f x) - (∏ x ∈ s, g x))| ≤
        ∑ x ∈ s, |f x - g x| * ∏ b ∈ (insert a s).erase x, M b := by
      rw [abs_mul, abs_of_nonneg (hg0 a (Finset.mem_insert_self a s))]
      calc g a * |(∏ x ∈ s, f x) - (∏ x ∈ s, g x)|
          ≤ M a * ∑ x ∈ s, |f x - g x| * ∏ b ∈ s.erase x, M b :=
            mul_le_mul (hgM a (Finset.mem_insert_self a s)) (ih hf0_s hg0_s hfM_s hgM_s)
              (abs_nonneg _) (hM_nn a (Finset.mem_insert_self a s))
        _ = ∑ x ∈ s, M a * (|f x - g x| * ∏ b ∈ s.erase x, M b) := Finset.mul_sum _ _ _
        _ = ∑ x ∈ s, |f x - g x| * ∏ b ∈ (insert a s).erase x, M b := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hax : a ≠ x := fun h => ha (h ▸ hx)
            have her : (insert a s).erase x = insert a (s.erase x) := Finset.erase_insert_of_ne hax
            have hnot : a ∉ s.erase x := fun h => ha (Finset.mem_of_mem_erase h)
            rw [her, Finset.prod_insert hnot]; ring
    linarith

/-- Multiplicative density proximity between `typeIDensity d` and `idealTypeIDensityMul d`
    for squarefree `d` coprime to `primorial Y` (`Y >= 24`). -/
theorem abs_typeIDensity_sub_idealTypeIDensityMul_le {Y d : ℕ} (hY : 24 ≤ Y)
    (hd_sqf : Squarefree d) (hd_cop : Nat.Coprime d (primorial Y)) :
    |typeIDensity d - idealTypeIDensityMul d| ≤
      (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) *
        (∏ p ∈ d.primeFactors, (6 / (p : ℝ))) := by
  have hP : ∀ p ∈ d.primeFactors, p.Prime ∧ Y < p := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpr, ?_⟩
    by_contra hle
    push Not at hle
    have hp_dvd_prim : p ∣ primorial Y := by
      unfold primorial
      exact Finset.dvd_prod_of_mem id
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hle⟩, hpr⟩)
    exact hpr.not_dvd_one
      (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hp_dvd_prim)
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sqf
  have htd_eq : typeIDensity d = ∏ p ∈ d.primeFactors, typeIDensity p := by
    conv_lhs => rw [← hd_prod]
    exact typeIDensity_prod_of_primes (fun p hp => (hP p hp).1)
  have hid_eq : idealTypeIDensityMul d = ∏ p ∈ d.primeFactors, idealTypeIDensity p := rfl
  rw [htd_eq, hid_eq]
  have htel := abs_prod_sub_prod_le d.primeFactors typeIDensity idealTypeIDensity
    (fun p => 6 / (p : ℝ))
    (fun p _ => typeIDensity_nonneg p)
    (fun p hp => idealTypeIDensity_nonneg (hP p hp).1)
    (fun p hp => typeIDensity_le_six_div (hP p hp).1 (by have := (hP p hp).2; omega))
    (fun p hp => le_trans (idealTypeIDensity_le_four_div (hP p hp).1 (by have := (hP p hp).2; omega))
      (div_le_div_of_nonneg_right (by norm_num) (by positivity)))
  refine le_trans htel ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => ?_
  have ⟨hpr, hgt⟩ := hP p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
  have hdiff := abs_typeIDensity_sub_idealTypeIDensity_le hpr (by omega)
  have hprod_split : ∏ q ∈ d.primeFactors, (6 / (q : ℝ)) =
      (6 / (p : ℝ)) * ∏ q ∈ d.primeFactors.erase p, (6 / (q : ℝ)) :=
    (Finset.mul_prod_erase d.primeFactors (fun q => 6 / (q : ℝ)) hp).symm
  rw [hprod_split]
  have hrew : (1 : ℝ) / (p : ℝ) * ((6 / (p : ℝ)) * ∏ q ∈ d.primeFactors.erase p, (6 / (q : ℝ))) =
      (6 / (p : ℝ) ^ 2) * ∏ q ∈ d.primeFactors.erase p, (6 / (q : ℝ)) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hdiff (Finset.prod_nonneg fun _ _ => by positivity)

/-! ## Section 3: Sifted Sum Identification -/

/-- Exact identification of `harmanSiftSum (3 * N^3 / d) (fun m => w (d * m)) z₀` with a
    filtered sum over `n in [1, 3 * N^3]` divisible by `d` and not divisible by any prime
    in `[Y + 1, z₀)` when `w` is supported on integers coprime to `primorial Y` and `d` is
    coprime to all primes `< z₀`. -/
lemma harmanSiftSum_mul_eq_filter_Icc {N Y z₀ d : ℕ} (_hYz : Y < z₀) (hd : 1 ≤ d)
    (_hd_cop : Nat.Coprime d (primorial Y))
    (hd_z0 : ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d)
    (w : ℕ → ℝ) (hw_supp : ∀ n, ¬ Nat.Coprime n (primorial Y) → w n = 0) :
    harmanSiftSum (3 * N ^ 3 / d) (fun m => w (d * m)) z₀ =
      ∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
        (fun n => ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ n), w n := by
  unfold harmanSiftSum
  let S_lhs := harmanSiftSet (3 * N ^ 3 / d) z₀
  let S_rhs := ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
    (fun n => ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ n)
  have hd_pos : 0 < d := by omega
  have hinj : Set.InjOn (fun m => d * m) (S_lhs : Set ℕ) :=
    fun _ _ _ _ h => mul_left_cancel₀ hd_pos.ne' h
  have himg : S_lhs.image (fun m => d * m) ⊆ S_rhs := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    rw [mem_harmanSiftSet_iff] at hm
    simp only [S_rhs, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨⟨Nat.mul_pos hd_pos (by omega), ?_⟩, dvd_mul_right d m⟩, ?_⟩
    · have hle := (Nat.le_div_iff_mul_le hd_pos).mp hm.2.1
      rwa [mul_comm] at hle
    · intro p hp hp_dvd
      have hp_Ico := Finset.mem_Ico.mp hp.1
      rcases hp.2.dvd_mul.mp hp_dvd with hpd | hpm
      · exact hd_z0 p (Finset.mem_filter.mpr hp) hpd
      · exact hm.2.2 p hp.2 hp_Ico.2 hpm
  rw [← Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  refine Finset.sum_subset himg (fun n hn hnot => ?_)
  apply hw_supp
  intro hcop_n
  apply hnot
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  rcases hn.1.2 with ⟨m, rfl⟩
  rw [Finset.mem_image]
  refine ⟨m, ?_, rfl⟩
  rw [mem_harmanSiftSet_iff]
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    simp at hn
  refine ⟨hm_pos, ?_, ?_⟩
  · rw [Nat.le_div_iff_mul_le hd_pos, mul_comm]
    exact hn.1.1.2
  · intro p hp hpz hpm
    by_cases hpY : p ≤ Y
    · have hp_dvd_prim : p ∣ primorial Y := by
        unfold primorial
        exact Finset.dvd_prod_of_mem id
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpY⟩, hp⟩)
      have hp_dvd_dm : p ∣ d * m := dvd_mul_of_dvd_right hpm d
      exact hp.not_dvd_one (hcop_n.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_dm hp_dvd_prim)
    · exact hn.2 p ⟨Finset.mem_Ico.mpr ⟨by omega, hpz⟩, hp⟩ (dvd_mul_of_dvd_right hpm d)

lemma aIdealWeight_eq_zero_of_not_coprime {N Y n : ℕ} (h : ¬ Nat.Coprime n (primorial Y)) :
    aIdealWeight N Y n = 0 := by
  unfold aIdealWeight siftedCubicBox
  have hempty : ((coprimeBox N).filter (fun p => Nat.Coprime (p.1 ^ 3 + 2 * p.2 ^ 3) (primorial Y))).filter
      (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 = n) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    simp only [Finset.mem_filter] at hp
    exact h (hp.2 ▸ hp.1.2)
  rw [hempty, Finset.card_empty, Nat.cast_zero]

lemma bIdealWeight_eq_zero_of_not_coprime {N Y n : ℕ} (h : ¬ Nat.Coprime n (primorial Y)) :
    bIdealWeight N Y n = 0 := by
  unfold bIdealWeight siftedFundDomain
  have hempty : ((fundDomainFinset (3 * (N : ℝ) ^ 3)).filter
      (fun z => Nat.Coprime z.norm.natAbs (primorial Y))).filter
      (fun z => z.norm.natAbs = n) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Finset.mem_filter] at hz
    exact h (hz.2 ▸ hz.1.2)
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]

private lemma dvd_mul_prod_primes_iff {d n : ℕ} {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hdT : ∀ p ∈ T, ¬ p ∣ d) :
    (d ∣ n ∧ ∀ p ∈ T, p ∣ n) ↔ (d * ∏ p ∈ T, p) ∣ n := by
  have hprod_iff : (∀ p ∈ T, p ∣ n) ↔ (∏ p ∈ T, p) ∣ n := (prod_primes_dvd_iff hT n).symm
  have hcop : Nat.Coprime d (∏ p ∈ T, p) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact ((hT p hp).coprime_iff_not_dvd.mpr (hdT p hp)).symm
  rw [hprod_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  · intro h; exact ⟨dvd_trans (dvd_mul_right d _) h, dvd_trans (dvd_mul_left _ d) h⟩

/-! ## Section 4: Fundamental Lemma Sifted Type I Bounds -/

/-- Fundamental Lemma sifted Type I bound for `aIdealWeight N Y` on multiples of `d`. -/
theorem harmanSiftSum_aIdealWeight_fundamental_lemma {N Y z₀ d : ℕ}
    (hYz : Y < z₀) (hd : 1 ≤ d) (hd_cop : Nat.Coprime d (primorial Y))
    (hd_z0 : ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) (r : ℕ) :
    let P := (Finset.Ico (Y + 1) z₀).filter Nat.Prime
    let M0 := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
      (∏ p ∈ primeSet Y, (1 - typeIDensity p))
    let Xa := M0 * typeIDensity d
    |harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ -
      Xa * ∏ p ∈ P, (1 - typeIDensity p)| ≤
      Xa * ((∑ p ∈ P, typeIDensity p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
        Real.exp (∑ p ∈ P, typeIDensity p) +
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ T, p)| := by
  intro P M0 Xa
  rw [harmanSiftSum_mul_eq_filter_Icc hYz hd hd_cop hd_z0 (aIdealWeight N Y)
    (fun _ h => aIdealWeight_eq_zero_of_not_coprime h)]
  have hM0_nn : 0 ≤ M0 := by
    have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
    have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
    positivity
  have hXa_nn : 0 ≤ Xa := mul_nonneg hM0_nn (typeIDensity_nonneg d)
  have hfl := fundamental_lemma_sieve
    ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n))
    (aIdealWeight N Y) (fun n _ => aIdealWeight_nonneg N Y n)
    P (fun p n => p ∣ n) Xa hXa_nn typeIDensity
    (fun p _ => typeIDensity_nonneg p) r
  have hsum_eq :
      (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        |(∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
            (fun n => ∀ p ∈ T, p ∣ n), aIdealWeight N Y n) - Xa * ∏ p ∈ T, typeIDensity p|) =
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ T, p)| := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP hp)).2
    have hT_ndvd : ∀ p ∈ T, ¬ p ∣ d := fun p hp => hd_z0 p (hTP hp)
    have hfilt : ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
        (fun n => ∀ p ∈ T, p ∣ n) =
        (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n) := by
      ext n
      simp only [Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ => dvd_mul_prod_primes_iff hT_pr hT_ndvd
    have hcop_T : Nat.Coprime d (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right fun p hp => ((hT_pr p hp).coprime_iff_not_dvd.mpr (hT_ndvd p hp)).symm
    have hT_pos : 1 ≤ ∏ p ∈ T, p := prod_primes_pos hT_pr
    have hdens : Xa * ∏ p ∈ T, typeIDensity p = M0 * typeIDensity (d * ∏ p ∈ T, p) := by
      dsimp only [Xa]
      rw [mul_assoc, typeIDensity_mul_of_coprime (by omega) (by omega) hcop_T,
        typeIDensity_prod_of_primes hT_pr]
    rw [hfilt, hdens]
  dsimp only at hfl
  rw [hsum_eq] at hfl
  have hset :
      ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
        (fun n => ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ n) =
      ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
        (fun n => ∀ p ∈ P, ¬ p ∣ n) := by
    ext n; simp [P]
  rw [hset]
  exact hfl

/-- Fundamental Lemma sifted Type I bound for `bIdealWeight N Y` on multiples of `d`. -/
theorem harmanSiftSum_bIdealWeight_fundamental_lemma {N Y z₀ d : ℕ}
    (hYz : Y < z₀) (hd : 1 ≤ d) (hd_sqf : Squarefree d)
    (hd_cop : Nat.Coprime d (primorial Y))
    (hd_z0 : ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) (r : ℕ) :
    let P := (Finset.Ico (Y + 1) z₀).filter Nat.Prime
    let M0 := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
      (∏ p ∈ primeSet Y, (1 - typeIDensity p))
    let Xb := M0 * idealTypeIDensityMul d
    |harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ -
      Xb * ∏ p ∈ P, (1 - idealTypeIDensity p)| ≤
      Xb * ((∑ p ∈ P, idealTypeIDensity p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
        Real.exp (∑ p ∈ P, idealTypeIDensity p) +
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ T, p)| := by
  intro P M0 Xb
  rw [harmanSiftSum_mul_eq_filter_Icc hYz hd hd_cop hd_z0 (bIdealWeight N Y)
    (fun _ h => bIdealWeight_eq_zero_of_not_coprime h)]
  have hM0_nn : 0 ≤ M0 := by
    have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
    have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
    positivity
  have hid_nn : 0 ≤ idealTypeIDensityMul d :=
    Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
  have hXb_nn : 0 ≤ Xb := mul_nonneg hM0_nn hid_nn
  have hfl := fundamental_lemma_sieve
    ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n))
    (bIdealWeight N Y) (fun n _ => bIdealWeight_nonneg N Y n)
    P (fun p n => p ∣ n) Xb hXb_nn idealTypeIDensity
    (fun p hp => idealTypeIDensity_nonneg (Finset.mem_filter.mp hp).2) r
  have hsum_eq :
      (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        |(∑ n ∈ ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
            (fun n => ∀ p ∈ T, p ∣ n), bIdealWeight N Y n) - Xb * ∏ p ∈ T, idealTypeIDensity p|) =
      ∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ T, p)| := by
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hTP hp)).2
    have hT_ndvd : ∀ p ∈ T, ¬ p ∣ d := fun p hp => hd_z0 p (hTP hp)
    have hfilt : ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
        (fun n => ∀ p ∈ T, p ∣ n) =
        (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n) := by
      ext n
      simp only [Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ => dvd_mul_prod_primes_iff hT_pr hT_ndvd
    have hT_pos : 1 ≤ ∏ p ∈ T, p := prod_primes_pos hT_pr
    have hdisj : Disjoint d.primeFactors T := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hT_ndvd p hp2 (Nat.dvd_of_mem_primeFactors hp1)
    have hpf_mul : (d * ∏ p ∈ T, p).primeFactors = d.primeFactors ∪ T := by
      rw [Nat.primeFactors_mul hd_sqf.ne_zero (by omega), primeFactors_prod_of_primes hT_pr]
    have hdens : Xb * ∏ p ∈ T, idealTypeIDensity p = M0 * idealTypeIDensityMul (d * ∏ p ∈ T, p) := by
      dsimp only [Xb]
      unfold idealTypeIDensityMul
      rw [hpf_mul, Finset.prod_union hdisj, mul_assoc]
    rw [hfilt, hdens]
  dsimp only at hfl
  rw [hsum_eq] at hfl
  have hset :
      ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
        (fun n => ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ n) =
      ((Finset.Icc 1 (3 * N ^ 3)).filter (fun n => d ∣ n)).filter
        (fun n => ∀ p ∈ P, ¬ p ∣ n) := by
    ext n; simp [P]
  rw [hset]
  exact hfl

/-! ## Section 5: Master Fundamental Lemma Type I Sifted Comparison -/

/-- Pointwise Fundamental Lemma comparison bound for `idealDiffWeight N Y` on multiples
    of a squarefree `d` coprime to all primes `< z₀`. -/
theorem abs_harmanSiftSum_idealDiffWeight_le {N Y z₀ d : ℕ}
    (hY : 24 ≤ Y) (hYz : Y < z₀) (hd : 1 ≤ d) (hd_sqf : Squarefree d)
    (hd_cop : Nat.Coprime d (primorial Y))
    (hd_z0 : ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) (r : ℕ) :
    let P := (Finset.Ico (Y + 1) z₀).filter Nat.Prime
    let M0 := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
      (∏ p ∈ primeSet Y, (1 - typeIDensity p))
    |harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀| ≤
      M0 * (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) *
        (∏ p ∈ d.primeFactors, (6 / (p : ℝ))) * (∏ p ∈ P, (1 - typeIDensity p)) +
      M0 * idealTypeIDensityMul d * (∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ)) +
      M0 * typeIDensity d *
        ((∑ p ∈ P, typeIDensity p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
        Real.exp (∑ p ∈ P, typeIDensity p) +
      M0 * idealTypeIDensityMul d *
        ((∑ p ∈ P, idealTypeIDensity p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
        Real.exp (∑ p ∈ P, idealTypeIDensity p) +
      (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ T, p)|) +
      (∑ T ∈ P.powerset.filter (fun T => T.card ≤ 2 * r + 1),
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ T, p)|) := by
  intro P M0
  have hM0_nn : 0 ≤ M0 := by
    have h1 : 0 ≤ coprimeLatticeDensity 1 := coprimeLatticeDensity_one_pos.le
    have h2 : 0 ≤ ∏ p ∈ primeSet Y, (1 - typeIDensity p) :=
      Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (Finset.mem_filter.mp hp).2).le
    positivity
  have hP_spec : ∀ p ∈ P, p.Prime ∧ Y < p := fun p hp => by
    have ⟨hIco, hpr⟩ := Finset.mem_filter.mp hp
    exact ⟨hpr, by have := (Finset.mem_Ico.mp hIco).1; omega⟩
  have hprod_a_nn : 0 ≤ ∏ p ∈ P, (1 - typeIDensity p) :=
    Finset.prod_nonneg fun p hp => (one_sub_typeIDensity_pos (hP_spec p hp).1).le
  have hid_nn : 0 ≤ idealTypeIDensityMul d :=
    Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
  have hdiff_eq :
      harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀ =
      harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀ -
      harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀ := by
    unfold harmanSiftSum idealDiffWeight
    rw [Finset.sum_sub_distrib]
  rw [hdiff_eq]
  set Sa := harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) z₀
  set Sb := harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) z₀
  set Ma := M0 * typeIDensity d * ∏ p ∈ P, (1 - typeIDensity p)
  set Mb := M0 * idealTypeIDensityMul d * ∏ p ∈ P, (1 - idealTypeIDensity p)
  have hsplit : Sa - Sb = (Sa - Ma) - (Sb - Mb) + (Ma - Mb) := by ring
  have htri1 : |Sa - Sb| ≤ |Sa - Ma| + |Sb - Mb| + |Ma - Mb| := by
    rw [hsplit]
    have h1 := abs_add_le ((Sa - Ma) - (Sb - Mb)) (Ma - Mb)
    have h2 := abs_sub (Sa - Ma) (Sb - Mb)
    linarith
  have hMaMb : |Ma - Mb| ≤
      M0 * (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) *
        (∏ p ∈ d.primeFactors, (6 / (p : ℝ))) * (∏ p ∈ P, (1 - typeIDensity p)) +
      M0 * idealTypeIDensityMul d * (∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ)) := by
    have hms : Ma - Mb =
        M0 * (typeIDensity d - idealTypeIDensityMul d) * (∏ p ∈ P, (1 - typeIDensity p)) +
        M0 * idealTypeIDensityMul d *
          ((∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p))) := by
      dsimp only [Ma, Mb]; ring
    rw [hms]
    have ht := abs_add_le
      (M0 * (typeIDensity d - idealTypeIDensityMul d) * (∏ p ∈ P, (1 - typeIDensity p)))
      (M0 * idealTypeIDensityMul d *
        ((∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p))))
    have h1 : |M0 * (typeIDensity d - idealTypeIDensityMul d) * (∏ p ∈ P, (1 - typeIDensity p))| ≤
        M0 * (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) *
          (∏ p ∈ d.primeFactors, (6 / (p : ℝ))) * (∏ p ∈ P, (1 - typeIDensity p)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hM0_nn, abs_of_nonneg hprod_a_nn]
      have hd_bd := abs_typeIDensity_sub_idealTypeIDensityMul_le hY hd_sqf hd_cop
      calc M0 * |typeIDensity d - idealTypeIDensityMul d| * (∏ p ∈ P, (1 - typeIDensity p))
          ≤ M0 * ((∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) *
              (∏ p ∈ d.primeFactors, (6 / (p : ℝ)))) * (∏ p ∈ P, (1 - typeIDensity p)) := by
            gcongr
        _ = M0 * (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) *
              (∏ p ∈ d.primeFactors, (6 / (p : ℝ))) * (∏ p ∈ P, (1 - typeIDensity p)) := by ring
    have h2 : |M0 * idealTypeIDensityMul d *
          ((∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p)))| ≤
        M0 * idealTypeIDensityMul d * (∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hM0_nn hid_nn)]
      have hp_bd := abs_prod_one_sub_typeIDensity_sub_ideal_le hY P hP_spec
      calc M0 * idealTypeIDensityMul d *
            |(∏ p ∈ P, (1 - typeIDensity p)) - (∏ p ∈ P, (1 - idealTypeIDensity p))|
          ≤ M0 * idealTypeIDensityMul d *
              ((∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ))) := by
            gcongr
        _ = M0 * idealTypeIDensityMul d *
              (∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ)) := by ring
    linarith
  have ha_fl := harmanSiftSum_aIdealWeight_fundamental_lemma (N := N) hYz hd hd_cop hd_z0 r
  have hb_fl := harmanSiftSum_bIdealWeight_fundamental_lemma (N := N) hYz hd hd_sqf hd_cop hd_z0 r
  dsimp only at ha_fl hb_fl
  linarith

/-- For squarefree `d` with all prime factors `>= z₀` and `T ⊆ P` (primes in `[Y+1, z₀)`),
    the product map `(d, T) ↦ d * ∏_{p ∈ T} p` is injective. -/
lemma mul_prod_primes_injOn {Y z₀ : ℕ} (Dset : Finset ℕ) (r : ℕ)
    (hD : ∀ d ∈ Dset, Squarefree d ∧ Nat.Coprime d (primorial Y) ∧
      ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) :
    let P := (Finset.Ico (Y + 1) z₀).filter Nat.Prime
    Set.InjOn (fun x : ℕ × Finset ℕ => x.1 * ∏ p ∈ x.2, p)
      ((Dset ×ˢ P.powerset.filter (fun T => T.card ≤ 2 * r + 1) : Finset (ℕ × Finset ℕ)) : Set _) := by
  intro P x₁ hx₁ x₂ hx₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hx₁ hx₂
  rcases x₁ with ⟨d₁, T₁⟩
  rcases x₂ with ⟨d₂, T₂⟩
  dsimp only at hx₁ hx₂ heq
  have hT₁_pr : ∀ p ∈ T₁, p.Prime := fun p hp => (Finset.mem_filter.mp (hx₁.2.1 hp)).2
  have hT₂_pr : ∀ p ∈ T₂, p.Prime := fun p hp => (Finset.mem_filter.mp (hx₂.2.1 hp)).2
  have hT₁_pos : 1 ≤ ∏ p ∈ T₁, p := prod_primes_pos hT₁_pr
  have hT₂_pos : 1 ≤ ∏ p ∈ T₂, p := prod_primes_pos hT₂_pr
  have hd₁_ne : d₁ ≠ 0 := (hD d₁ hx₁.1).1.ne_zero
  have hd₂_ne : d₂ ≠ 0 := (hD d₂ hx₂.1).1.ne_zero
  have hpf_eq : d₁.primeFactors ∪ T₁ = d₂.primeFactors ∪ T₂ := by
    have h1 := congrArg Nat.primeFactors heq
    rw [Nat.primeFactors_mul hd₁_ne (by omega), Nat.primeFactors_mul hd₂_ne (by omega),
      primeFactors_prod_of_primes hT₁_pr, primeFactors_prod_of_primes hT₂_pr] at h1
    exact h1
  have hd_ge_z0 : ∀ d ∈ Dset, ∀ p ∈ d.primeFactors, z₀ ≤ p := by
    intro d hd p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    by_contra hlt
    push Not at hlt
    by_cases hpY : p ≤ Y
    · have hp_prim : p ∣ primorial Y := by
        unfold primorial
        exact Finset.dvd_prod_of_mem id
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hpY⟩, hpr⟩)
      exact hpr.not_dvd_one ((hD d hd).2.1.gcd_eq_one ▸ Nat.dvd_gcd hpd hp_prim)
    · exact (hD d hd).2.2 p (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, hpr⟩) hpd
  have hT_eq : T₁ = T₂ := by
    ext p
    constructor
    · intro hp
      have hp_lt : p < z₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hx₁.2.1 hp)).1).2
      have hmem : p ∈ d₂.primeFactors ∪ T₂ := hpf_eq ▸ Finset.mem_union_right _ hp
      rcases Finset.mem_union.mp hmem with h | h
      · exfalso; have := hd_ge_z0 d₂ hx₂.1 p h; omega
      · exact h
    · intro hp
      have hp_lt : p < z₀ := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hx₂.2.1 hp)).1).2
      have hmem : p ∈ d₁.primeFactors ∪ T₁ := hpf_eq.symm ▸ Finset.mem_union_right _ hp
      rcases Finset.mem_union.mp hmem with h | h
      · exfalso; have := hd_ge_z0 d₁ hx₁.1 p h; omega
      · exact h
  subst hT_eq
  have hd_eq : d₁ = d₂ := mul_right_cancel₀ (by omega) heq
  subst hd_eq
  rfl

/-- Elementary bound `7^(m.primeFactors.card) ≤ (m.divisors.card : ℝ)^3` for `m ≥ 1`. -/
lemma seven_pow_omega_le_divisors_cube {m : ℕ} (hm : 1 ≤ m) :
    (7 : ℝ) ^ m.primeFactors.card ≤ (m.divisors.card : ℝ) ^ 3 := by
  have h2_le : 2 ^ m.primeFactors.card ≤ m.divisors.card := by
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (m.primeFactors.powerset : Set _) := by
      intro S₁ hS₁ S₂ hS₂ hprod
      have hS₁' : ∀ p ∈ S₁, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₁ hp)
      have hS₂' : ∀ p ∈ S₂, p.Prime := fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS₂ hp)
      have h1 := congrArg Nat.primeFactors hprod
      rwa [primeFactors_prod_of_primes hS₁', primeFactors_prod_of_primes hS₂'] at h1
    have himg : m.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) ⊆ m.divisors := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨S, hS, rfl⟩
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      have hS_sub : S ⊆ m.primeFactors := Finset.mem_powerset.mp hS
      have hS_pr : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
      exact (prod_primes_dvd_iff hS_pr m).mpr fun p hp => Nat.dvd_of_mem_primeFactors (hS_sub hp)
    calc 2 ^ m.primeFactors.card = m.primeFactors.powerset.card := (Finset.card_powerset _).symm
      _ = (m.primeFactors.powerset.image (fun S => ∏ p ∈ S, p)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ m.divisors.card := Finset.card_le_card himg
  have h7_le_8 : (7 : ℝ) ^ m.primeFactors.card ≤ (8 : ℝ) ^ m.primeFactors.card :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h8_eq : (8 : ℝ) ^ m.primeFactors.card = ((2 : ℝ) ^ m.primeFactors.card) ^ 3 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2R : (2 : ℝ) ^ m.primeFactors.card ≤ (m.divisors.card : ℝ) := by exact_mod_cast h2_le
  calc (7 : ℝ) ^ m.primeFactors.card ≤ ((2 : ℝ) ^ m.primeFactors.card) ^ 3 := by linarith
    _ ≤ (m.divisors.card : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2R 3

/-- Sum of `m^(-1/2)` over `m ∈ [1, M]` is bounded by `2 * M^(1/2)`. -/
lemma sum_rpow_neg_half_le (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ (-(1 : ℝ) / 2)) ≤ 2 * (M : ℝ) ^ ((1 : ℝ) / 2) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) + 2 * (k : ℝ) ^ ((1 : ℝ) / 2) ≤
        2 * ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := by
      set a : ℝ := Real.sqrt (k : ℝ)
      set b : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
      have ha_eq : (k : ℝ) ^ ((1 : ℝ) / 2) = a := (Real.sqrt_eq_rpow (k : ℝ)).symm
      have hb_eq : ((k + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = b :=
        (Real.sqrt_eq_rpow ((k + 1 : ℕ) : ℝ)).symm
      have hneg_eq : ((k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = 1 / b := by
        rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg hk1_pos.le,
          hb_eq, one_div]
      rw [ha_eq, hb_eq, hneg_eq]
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hk1_pos
      have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
      have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
      have hdiff_sq : b ^ 2 - a ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_nn]; push_cast; ring
      have hmul : (b - a) * (b + a) = 1 := by linarith
      have hba : 1 / b ≤ 2 * (b - a) := by
        rw [div_le_iff₀ hb_pos]
        have h2b : b + a ≤ 2 * b := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h2b (sub_nonneg.mpr hab)]
      linarith
    linarith

/-- **Power-saving bound on the summed `bIdealWeight` Type I remainder** over any squarefree
    set `Mset ⊆ [1, M]` coprime to `primorial Y`: bounded by `C * N * M^(1/2)`. -/
theorem sum_abs_typeI_bIdealWeight_le (Y : ℕ) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ (N M : ℕ), 1 ≤ N →
      ∀ Mset : Finset ℕ,
        (∀ m ∈ Mset, 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ Nat.Coprime m (primorial Y)) →
        (∑ m ∈ Mset,
          |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n), bIdealWeight N Y n) -
            coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
              (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul m|) ≤
          C_b * (N : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨C_Y, hCY_pos, hCY⟩ := typeI_bIdealWeight_le Y
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := exists_divisor_card_le_rpow (ε := (1 : ℝ) / 18) (by norm_num)
  refine ⟨2 * C_Y * C_div ^ 3, by positivity, fun N M hN Mset hMset => ?_⟩
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsub : Mset ⊆ Finset.Icc 1 M := fun m hm =>
    Finset.mem_Icc.mpr ⟨(hMset m hm).1, (hMset m hm).2.1⟩
  have hterm : ∀ m ∈ Mset,
      |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n), bIdealWeight N Y n) -
        coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul m| ≤
      (C_Y * C_div ^ 3 * (N : ℝ)) * ((m : ℝ) ^ (-(1 : ℝ) / 2)) := by
    intro m hm
    have ⟨hm1, _, hm_sqf, hm_cop⟩ := hMset m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h1 := hCY N m hN hm_sqf hm_cop
    have h7 := seven_pow_omega_le_divisors_cube hm1
    have hd_bd : (m.divisors.card : ℝ) ^ 3 ≤ (C_div * (m : ℝ) ^ ((1 : ℝ) / 18)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hCdiv m hm1) 3
    have hpow_eq : (C_div * (m : ℝ) ^ ((1 : ℝ) / 18)) ^ 3 =
        C_div ^ 3 * (m : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 18)) 3,
        ← Real.rpow_mul hm_pos.le]
      norm_num
    have h7_le : (7 : ℝ) ^ m.primeFactors.card ≤ C_div ^ 3 * (m : ℝ) ^ ((1 : ℝ) / 6) := by
      linarith
    have hinv_eq : ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [one_div, Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le]
      congr 1; ring
    have hcomb : (m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(2 : ℝ) / 3) =
        (m : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; norm_num
    calc |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n), bIdealWeight N Y n) -
            coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
              (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul m|
        ≤ C_Y * (7 : ℝ) ^ m.primeFactors.card * (N : ℝ) *
            ((1 : ℝ) / (m : ℝ)) ^ ((2 : ℝ) / 3) := h1
      _ ≤ C_Y * (C_div ^ 3 * (m : ℝ) ^ ((1 : ℝ) / 6)) * (N : ℝ) *
            (m : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [hinv_eq]
          gcongr
      _ = C_Y * C_div ^ 3 * (N : ℝ) *
            ((m : ℝ) ^ ((1 : ℝ) / 6) * (m : ℝ) ^ (-(2 : ℝ) / 3)) := by ring
      _ = (C_Y * C_div ^ 3 * (N : ℝ)) * ((m : ℝ) ^ (-(1 : ℝ) / 2)) := by rw [hcomb]
  calc ∑ m ∈ Mset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n), bIdealWeight N Y n) -
          coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
            (∏ p ∈ primeSet Y, (1 - typeIDensity p)) * idealTypeIDensityMul m|
      ≤ ∑ m ∈ Mset, (C_Y * C_div ^ 3 * (N : ℝ)) * ((m : ℝ) ^ (-(1 : ℝ) / 2)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 M, (C_Y * C_div ^ 3 * (N : ℝ)) * ((m : ℝ) ^ (-(1 : ℝ) / 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
    _ = (C_Y * C_div ^ 3 * (N : ℝ)) * ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ (-(1 : ℝ) / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ (C_Y * C_div ^ 3 * (N : ℝ)) * (2 * (M : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_half_le M) (by positivity)
    _ = 2 * C_Y * C_div ^ 3 * (N : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := by ring

/-- **Master Fundamental Lemma Type I Sifted Comparison**:
    Uniformly over any set `Dset` of squarefree `d <= D` coprime to all primes `< z₀`
    with `D * z₀^(2*r+1) * primorial Y <= N^(2 - η)`, the summed sifted difference
    `∑_{d ∈ Dset} |S(3*N^3/d, idealDiffWeight N Y (d * ·), z₀)|` is bounded by the
    explicit main-term density discrepancy, the Brun pure-sieve truncation tails,
    and a power-saving remainder `C * N^(2 - θ)`. -/
theorem sum_abs_harmanSiftSum_idealDiffWeight_le {Y : ℕ} (hY : 24 ≤ Y)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (C θ : ℝ), 0 < C ∧ 0 < θ ∧ ∀ (N z₀ D r : ℕ),
      2 ≤ N → Y < z₀ → 1 ≤ D →
      ((D * z₀ ^ (2 * r + 1) * primorial Y : ℕ) : ℝ) ≤ (N : ℝ) ^ (2 - η) →
      ∀ Dset : Finset ℕ,
        (∀ d ∈ Dset, 1 ≤ d ∧ d ≤ D ∧ Squarefree d ∧ Nat.Coprime d (primorial Y) ∧
          ∀ p ∈ (Finset.Ico (Y + 1) z₀).filter Nat.Prime, ¬ p ∣ d) →
        let P := (Finset.Ico (Y + 1) z₀).filter Nat.Prime
        let M0 := coprimeLatticeDensity 1 * (N : ℝ) ^ 2 *
          (∏ p ∈ primeSet Y, (1 - typeIDensity p))
        (∑ d ∈ Dset,
          |harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀|) ≤
          M0 * (∏ p ∈ P, (1 - typeIDensity p)) *
            (∑ d ∈ Dset, (∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) *
              (∏ p ∈ d.primeFactors, (6 / (p : ℝ)))) +
          M0 * (∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ)) *
            (∑ d ∈ Dset, idealTypeIDensityMul d) +
          M0 * ((∑ p ∈ P, typeIDensity p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
            Real.exp (∑ p ∈ P, typeIDensity p) * (∑ d ∈ Dset, typeIDensity d) +
          M0 * ((∑ p ∈ P, idealTypeIDensity p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
            Real.exp (∑ p ∈ P, idealTypeIDensity p) * (∑ d ∈ Dset, idealTypeIDensityMul d) +
          C * (N : ℝ) ^ (2 - θ) := by
  obtain ⟨Ca, θa, hCa_pos, hθa_pos, hCa⟩ := sum_abs_typeI_aIdealWeight_power_saving Y hη0 hη1
  obtain ⟨Cb, hCb_pos, hCb⟩ := sum_abs_typeI_bIdealWeight_le Y
  refine ⟨Ca + Cb, min θa (η / 2), by positivity, lt_min hθa_pos (by positivity),
    fun N z₀ D r hN hYz hD hM_le Dset hDset => ?_⟩
  intro P M0
  set Tset := P.powerset.filter (fun T => T.card ≤ 2 * r + 1)
  set M := D * z₀ ^ (2 * r + 1)
  have hprim_pos : 1 ≤ primorial Y :=
    prod_primes_pos (fun p hp => (Finset.mem_filter.mp hp).2)
  have hz0_pos : 1 ≤ z₀ := by omega
  have hM_pos : 1 ≤ M := Nat.mul_pos hD (Nat.pow_pos hz0_pos)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  -- Sum the pointwise Fundamental Lemma bound over `d ∈ Dset`.
  have hpt : ∀ d ∈ Dset,
      |harmanSiftSum (3 * N ^ 3 / d) (fun m => idealDiffWeight N Y (d * m)) z₀| ≤
      M0 * (∏ p ∈ P, (1 - typeIDensity p)) *
        ((∑ p ∈ d.primeFactors, (1 : ℝ) / (p : ℝ)) * (∏ p ∈ d.primeFactors, (6 / (p : ℝ)))) +
      M0 * (∏ p ∈ P, (1 - idealTypeIDensity p)) * (24 / (Y : ℝ)) * idealTypeIDensityMul d +
      M0 * ((∑ p ∈ P, typeIDensity p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
        Real.exp (∑ p ∈ P, typeIDensity p) * typeIDensity d +
      M0 * ((∑ p ∈ P, idealTypeIDensity p) ^ (2 * r + 1) / (((2 * r + 1).factorial : ℕ) : ℝ)) *
        Real.exp (∑ p ∈ P, idealTypeIDensity p) * idealTypeIDensityMul d +
      (∑ T ∈ Tset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ T, p)|) +
      (∑ T ∈ Tset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ T, p)|) := by
    intro d hd
    have ⟨hd1, _, hd_sqf, hd_cop, hd_z0⟩ := hDset d hd
    have h1 := abs_harmanSiftSum_idealDiffWeight_le (N := N) hY hYz hd1 hd_sqf hd_cop hd_z0 r
    dsimp only at h1
    linarith
  have hsum_pt := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pt
  -- Map `(d, T) ↦ d * ∏ p ∈ T, p` injectively into squarefree `m ∈ [1, M]` coprime to `primorial Y`.
  set φ : ℕ × Finset ℕ → ℕ := fun x => x.1 * ∏ p ∈ x.2, p
  have hinj : Set.InjOn φ ((Dset ×ˢ Tset : Finset _) : Set _) :=
    mul_prod_primes_injOn Dset r (fun d hd => ⟨(hDset d hd).2.2.1, (hDset d hd).2.2.2.1, (hDset d hd).2.2.2.2⟩)
  set Mset := (Dset ×ˢ Tset).image φ
  have hMset_spec : ∀ m ∈ Mset, 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ Nat.Coprime m (primorial Y) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨d, T⟩, hmem, rfl⟩
    simp only [Finset.mem_product, Tset, Finset.mem_filter, Finset.mem_powerset] at hmem
    have ⟨hd1, hdD, hd_sqf, hd_cop, hd_z0⟩ := hDset d hmem.1
    have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hmem.2.1 hp)).2
    have hT_pos : 1 ≤ ∏ p ∈ T, p := prod_primes_pos hT_pr
    have hT_le : ∏ p ∈ T, p ≤ z₀ ^ (2 * r + 1) := by
      calc ∏ p ∈ T, p ≤ ∏ _p ∈ T, z₀ :=
            Finset.prod_le_prod fun p hp => (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem.2.1 hp)).1).2.le
        _ = z₀ ^ T.card := by simp
        _ ≤ z₀ ^ (2 * r + 1) := Nat.pow_le_pow_right hz0_pos hmem.2.2
    have hT_sqf : Squarefree (∏ p ∈ T, p) := squarefree_prod_of_primes hT_pr
    have hcop_dT : Nat.Coprime d (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right fun p hp => ((hT_pr p hp).coprime_iff_not_dvd.mpr (hd_z0 p (hmem.2.1 hp))).symm
    have hT_cop : Nat.Coprime (∏ p ∈ T, p) (primorial Y) := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      have hp_pr := hT_pr p hp
      have hp_gt : Y < p := by have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hmem.2.1 hp)).1).1; omega
      unfold primorial
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr := (Finset.mem_filter.mp hq).2
      have hq_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
      exact (Nat.coprime_primes hp_pr hq_pr).mpr (by omega)
    refine ⟨Nat.mul_pos hd1 hT_pos, Nat.mul_le_mul hdD hT_le,
      (Nat.squarefree_mul hcop_dT).mpr ⟨hd_sqf, hT_sqf⟩, hd_cop.mul_left hT_cop⟩
  -- Bound the `aIdealWeight` double sum via `sum_abs_typeI_aIdealWeight_power_saving`.
  have hRa_eq :
      (∑ d ∈ Dset, ∑ T ∈ Tset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ T, p)|) =
      ∑ m ∈ Mset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
            aIdealWeight N Y n) - M0 * typeIDensity m| := by
    rw [← Finset.sum_product']
    exact (Finset.sum_image (f := fun m =>
      |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
          aIdealWeight N Y n) - M0 * typeIDensity m|)
      (fun x hx y hy h => hinj hx hy h)).symm
  have hMset_sub_a : Mset ⊆ (Finset.Icc 1 M).filter (fun m => Squarefree m ∧ Nat.Coprime m (primorial Y)) := by
    intro m hm
    have ⟨h1, h2, h3, h4⟩ := hMset_spec m hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, h3, h4⟩
  have hRa_le :
      (∑ d ∈ Dset, ∑ T ∈ Tset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            aIdealWeight N Y n) - M0 * typeIDensity (d * ∏ p ∈ T, p)|) ≤
      Ca * (N : ℝ) ^ (2 - min θa (η / 2)) := by
    rw [hRa_eq]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun m => |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
        aIdealWeight N Y n) - M0 * typeIDensity m|) hMset_sub_a (fun _ _ _ => abs_nonneg _)
    have hCa_app := hCa N M hN hM_pos hM_le
    have hpow_le : (N : ℝ) ^ (2 - θa) ≤ (N : ℝ) ^ (2 - min θa (η / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [min_le_left θa (η / 2)])
    calc ∑ m ∈ Mset, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
            aIdealWeight N Y n) - M0 * typeIDensity m|
        ≤ Ca * (N : ℝ) ^ (2 - θa) := le_trans hsub hCa_app
      _ ≤ Ca * (N : ℝ) ^ (2 - min θa (η / 2)) := mul_le_mul_of_nonneg_left hpow_le hCa_pos.le
  -- Bound the `bIdealWeight` double sum via `sum_abs_typeI_bIdealWeight_le`.
  have hRb_eq :
      (∑ d ∈ Dset, ∑ T ∈ Tset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ T, p)|) =
      ∑ m ∈ Mset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
            bIdealWeight N Y n) - M0 * idealTypeIDensityMul m| := by
    rw [← Finset.sum_product']
    exact (Finset.sum_image (f := fun m =>
      |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
          bIdealWeight N Y n) - M0 * idealTypeIDensityMul m|)
      (fun x hx y hy h => hinj hx hy h)).symm
  have hM_le_N : (M : ℝ) ≤ (N : ℝ) ^ (2 - η) := by
    have h1 : M ≤ M * primorial Y := Nat.le_mul_of_pos_right M hprim_pos
    exact le_trans (by exact_mod_cast h1) hM_le
  have hRb_le :
      (∑ d ∈ Dset, ∑ T ∈ Tset,
        |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => (d * ∏ p ∈ T, p) ∣ n),
            bIdealWeight N Y n) - M0 * idealTypeIDensityMul (d * ∏ p ∈ T, p)|) ≤
      Cb * (N : ℝ) ^ (2 - min θa (η / 2)) := by
    rw [hRb_eq]
    have hCb_app := hCb N M (by omega) Mset hMset_spec
    have hM_half : (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (1 - η / 2) := by
      calc (M : ℝ) ^ ((1 : ℝ) / 2)
          ≤ ((N : ℝ) ^ (2 - η)) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le_N (by norm_num)
        _ = (N : ℝ) ^ ((2 - η) * ((1 : ℝ) / 2)) := (Real.rpow_mul (by linarith) _ _).symm
        _ = (N : ℝ) ^ (1 - η / 2) := by congr 1; ring
    have hNM : (N : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ (2 - η / 2) := by
      calc (N : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (N : ℝ) * (N : ℝ) ^ (1 - η / 2) := mul_le_mul_of_nonneg_left hM_half (by linarith)
        _ = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (1 - η / 2) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + (1 - η / 2)) := (Real.rpow_add (by linarith) _ _).symm
        _ = (N : ℝ) ^ (2 - η / 2) := by congr 1; ring
    have hpow_le : (N : ℝ) ^ (2 - η / 2) ≤ (N : ℝ) ^ (2 - min θa (η / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith [min_le_right θa (η / 2)])
    calc ∑ m ∈ Mset, |(∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => m ∣ n),
            bIdealWeight N Y n) - M0 * idealTypeIDensityMul m|
        ≤ Cb * (N : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2) := hCb_app
      _ = Cb * ((N : ℝ) * (M : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ Cb * (N : ℝ) ^ (2 - min θa (η / 2)) :=
          mul_le_mul_of_nonneg_left (le_trans hNM hpow_le) hCb_pos.le
  linarith

end

end HeathBrown2001
