import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part004
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part016
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part020

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace Jsp000881

export PrimeUniformity (primeWeight)

open Filter Asymptotics
open scoped BigOperators Topology

noncomputable def rectanglePrimeMass (θ : PlaneIndex) (T : ℤ) : ℝ :=
  ∑ nm ∈ latticeRectangle T, ∏ i : Fin 6, primeWeight ((sextupleOn θ nm).coord i)

def WeightedPrimeRectangleLowerBound : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ k : ℕ in atTop, ∀ θ : PlaneIndex,
    ParameterBox θ ((k : ℤ) ^ 7) → LocallyAdmissible θ →
      d * (4 : ℝ) ^ k ≤ rectanglePrimeMass θ ((2 : ℤ) ^ k)

theorem log_scale_upper {k : ℕ} (hk : (1 : ℝ) ≤ (k : ℝ)) :
    Real.log (4000 * (k : ℝ) ^ 14 * (2 : ℝ) ^ k) ≤ 5000 * (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (pow_ne_zero _ hk0.ne'), Real.log_pow, Real.log_pow]
  push_cast
  have h₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4000 by norm_num)
  have h₂ := Real.log_le_sub_one_of_pos hk0
  have h₃ : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)).trans (by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left h₃ hk0.le
  linarith only [h₁, h₂, h₄, hk]

private theorem prime_weight_upper {k : ℕ} {n : ℤ}
    (hk : (1 : ℝ) ≤ (k : ℝ)) (hn : 127 < n)
    (hhi : n ≤ 4000 * (k : ℤ) ^ 7 * (k : ℤ) ^ 7 * (2 : ℤ) ^ k) :
    0 ≤ primeWeight n ∧ primeWeight n ≤ 5000 * (k : ℝ) := by
  have hk0 : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  have hn'' : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn'
  have hbound : (n : ℝ) ≤ 4000 * (k : ℝ) ^ 14 * (2 : ℝ) ^ k := by
    have h : (n : ℝ) ≤ 4000 * (k : ℝ) ^ 7 * (k : ℝ) ^ 7 * (2 : ℝ) ^ k :=
      by exact_mod_cast hhi
    convert h using 1 <;> ring
  unfold primeWeight
  split
  · exact ⟨Real.log_nonneg hn', (Real.log_le_log hn'' hbound).trans (log_scale_upper hk)⟩
  · exact ⟨le_rfl, by positivity⟩

private theorem mass_eq_sum_primePoints (θ : PlaneIndex) (T : ℤ) :
    rectanglePrimeMass θ T =
      ∑ nm ∈ primePoints θ T, ∏ i : Fin 6, primeWeight ((sextupleOn θ nm).coord i) := by
  classical
  unfold rectanglePrimeMass primePoints
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro nm hnm hbad
  obtain ⟨i, hi⟩ : ∃ i : Fin 6, ¬ ((sextupleOn θ nm).coord i).toNat.Prime := by
    by_contra h
    push_neg at h
    exact hbad (Finset.mem_filter.mpr ⟨hnm, h⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [primeWeight, hi])

private theorem mass_le_count {k : ℕ} {θ : PlaneIndex}
    (hk : (1 : ℝ) ≤ (k : ℝ)) (hz : 100 ≤ (k : ℤ) ^ 7) (hT : 3 ≤ (2 : ℤ) ^ k)
    (hθ : ParameterBox θ ((k : ℤ) ^ 7)) :
    rectanglePrimeMass θ ((2 : ℤ) ^ k) ≤
      ((primePoints θ ((2 : ℤ) ^ k)).card : ℝ) * (5000 * (k : ℝ)) ^ 6 := by
  classical
  rw [mass_eq_sum_primePoints]
  calc
    _ ≤ ∑ _nm ∈ primePoints θ ((2 : ℤ) ^ k), (5000 * (k : ℝ)) ^ 6 := by
      apply Finset.sum_le_sum
      intro nm hn
      have hnm : nm ∈ latticeRectangle ((2 : ℤ) ^ k) := by
        unfold primePoints at hn
        exact (Finset.mem_filter.mp hn).1
      have hgeom := rectangle_heights hz hT hθ
        ((mem_latticeRectangle (by omega)).mp hnm)
      have hi (i : Fin 6) := prime_weight_upper hk (hgeom.coordinate_large i) (hgeom.coordinate_upper i)
      have hprod :
          (∏ i : Fin 6, primeWeight ((sextupleOn θ nm).coord i)) ≤
            ∏ _ : Fin 6, 5000 * (k : ℝ) := by
        first
        | apply Finset.prod_le_prod₀
        | apply Finset.prod_le_prod
        · exact fun i _ => (hi i).1
        · exact fun i _ => (hi i).2
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem uniformPrimeRectangleLowerBound_of_weighted (h : WeightedPrimeRectangleLowerBound) :
    UniformPrimeRectangleLowerBound := by
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d / (5000 : ℝ) ^ 6, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_large_lattice_scales, h] with k hk hs h
  intro θ hθ ha
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := zero_lt_one.trans_le hk'
  have hb : 0 < (5000 * (k : ℝ)) ^ 6 := by positivity
  have hmain := (h θ hθ ha).trans (mass_le_count hk' hs.1 hs.2 hθ)
  calc
    _ = d * (4 : ℝ) ^ k / (5000 * (k : ℝ)) ^ 6 := by
      field_simp [hk0.ne'] <;> ring
    _ ≤ _ := (div_le_iff₀ hb).mpr hmain

theorem not_linear_asymptotic_of_weighted_prime_rectangle
    (h : WeightedPrimeRectangleLowerBound) :
    ¬ ∃ c : ℝ, 0 < c ∧ S ~[atTop] (fun x : ℝ => c * x) :=
  not_linear_asymptotic_of_uniform_prime_rectangle goodParameterFamily
    (uniformPrimeRectangleLowerBound_of_weighted h)

end Jsp000881

end

section
namespace Jsp000881

export PrimeUniformity (cramerPrimeSet cramerNormalization cramerWeight)

open Filter
open scoped BigOperators

noncomputable def mixedRectangleMass (Q : ℕ) (θ : PlaneIndex) (T : ℤ) (j : ℕ) : ℝ :=
  ∑ nm ∈ latticeRectangle T, ∏ i : Fin 6,
    if i.val < j then primeWeight ((sextupleOn θ nm).coord i)
    else cramerWeight Q ((sextupleOn θ nm).coord i)

theorem mixedRectangleMass_six (Q : ℕ) (θ : PlaneIndex) (T : ℤ) :
    mixedRectangleMass Q θ T 6 = rectanglePrimeMass θ T := by
  simp [mixedRectangleMass, rectanglePrimeMass, Fin.isLt]

theorem mixedProduct_step (a b : Fin 6 → ℝ) (j : Fin 6) :
    (∏ i : Fin 6, if i.val < j.val + 1 then a i else b i) -
      (∏ i : Fin 6, if i.val < j.val then a i else b i) =
        (a j - b j) * ∏ i ∈ Finset.univ.erase j, if i.val < j.val then a i else b i := by
  let w := fun (m : ℕ) (i : Fin 6) => if i.val < m then a i else b i
  change (∏ i, w (j.val + 1) i) - (∏ i, w j.val i) =
    (a j - b j) * ∏ i ∈ Finset.univ.erase j, w j.val i
  have huv : j ∈ (Finset.univ : Finset (Fin 6)) := Finset.mem_univ j
  have hrest : (∏ i ∈ Finset.univ.erase j, w (j.val + 1) i) =
      ∏ i ∈ Finset.univ.erase j, w j.val i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i.val ≠ j.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    by_cases hbefore : i.val < j.val
    · simp only [w, if_pos hbefore, if_pos (hbefore.trans (Nat.lt_succ_self _))]
    · have hnot : ¬ i.val < j.val + 1 := by omega
      simp only [w, if_neg hbefore, if_neg hnot]
  rw [← Finset.mul_prod_erase _ (w (j.val + 1)) huv, ← Finset.mul_prod_erase _ (w j.val) huv, hrest]
  simp only [w, Nat.lt_succ_self, if_true, lt_irrefl, if_false, sub_mul]

theorem mixedRectangleMass_step (Q : ℕ) (θ : PlaneIndex) (T : ℤ) (j : Fin 6) :
    mixedRectangleMass Q θ T (j.val + 1) - mixedRectangleMass Q θ T j.val =
      ∑ nm ∈ latticeRectangle T,
        (primeWeight ((sextupleOn θ nm).coord j) - cramerWeight Q ((sextupleOn θ nm).coord j)) *
          ∏ i ∈ Finset.univ.erase j,
            if i.val < j.val then primeWeight ((sextupleOn θ nm).coord i)
            else cramerWeight Q ((sextupleOn θ nm).coord i) := by
  unfold mixedRectangleMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro nm _
  exact mixedProduct_step (fun i => primeWeight ((sextupleOn θ nm).coord i))
    (fun i => cramerWeight Q ((sextupleOn θ nm).coord i)) j

theorem abs_six_step_sub_le (f : ℕ → ℝ) {e : ℝ} (h : ∀ j < 6, |f (j + 1) - f j| ≤ e) :
    |f 6 - f 0| ≤ 6 * e := by
  rw [← Finset.sum_range_sub f 6]
  calc
    _ ≤ ∑ j ∈ Finset.range 6, |f (j + 1) - f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range 6, e := Finset.sum_le_sum fun j hj => h j (Finset.mem_range.mp hj)
    _ = _ := by simp

theorem abs_mass_sub_cramer_le {Q : ℕ} {θ : PlaneIndex} {T : ℤ} {e : ℝ}
    (h : ∀ j < 6, |mixedRectangleMass Q θ T (j + 1) - mixedRectangleMass Q θ T j| ≤ e) :
    |rectanglePrimeMass θ T - mixedRectangleMass Q θ T 0| ≤ 6 * e := by
  rw [← mixedRectangleMass_six (Q := Q)]
  exact abs_six_step_sub_le _ h

def UniformCramerMassLowerBound (cutoff : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, ∀ θ : PlaneIndex,
    ParameterBox θ ((k : ℤ) ^ 7) → LocallyAdmissible θ →
    c * (4 : ℝ) ^ k ≤ mixedRectangleMass (cutoff k) θ ((2 : ℤ) ^ k) 0

def UniformRectangleReplacementError (cutoff : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ θ : PlaneIndex,
    ParameterBox θ ((k : ℤ) ^ 7) → LocallyAdmissible θ → ∀ j < 6,
    |mixedRectangleMass (cutoff k) θ ((2 : ℤ) ^ k) (j + 1) -
      mixedRectangleMass (cutoff k) θ ((2 : ℤ) ^ k) j| ≤ ε * (4 : ℝ) ^ k

theorem weightedPrimeRectangleLowerBound_of_model {cutoff : ℕ → ℕ}
    (hmain : UniformCramerMassLowerBound cutoff)
    (herror : UniformRectangleReplacementError cutoff) :
    WeightedPrimeRectangleLowerBound := by
  obtain ⟨c, hc, hmain⟩ := hmain
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hmain, herror (c / 12) (by positivity)] with k hmain herror
  intro θ hbox hlocal
  have h₁ := hmain θ hbox hlocal
  have h₂ := abs_mass_sub_cramer_le (herror θ hbox hlocal)
  have h₃ := (abs_le.mp h₂).1
  linarith only [h₁, h₃]

end Jsp000881

end

section
namespace Jsp000881

open Filter

def primeRectangleRadius (k : ℕ) : ℕ := 4000 * k ^ 14 * 2 ^ k

theorem primeRectangleRadius_cast {R : Type*} [Semiring R] (k : ℕ) :
    (primeRectangleRadius k : R) = 4000 * (k : R) ^ 14 * (2 : R) ^ k := by
  simp only [primeRectangleRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem primeRectangleRadius_int_eq (k : ℕ) :
    (primeRectangleRadius k : ℤ) = 4000 * (k : ℤ) ^ 7 * (k : ℤ) ^ 7 * (2 : ℤ) ^ k := by
  rw [primeRectangleRadius_cast]
  ring

theorem primeRectangleRadius_pos {k : ℕ} (hk : 1 ≤ k) : 0 < primeRectangleRadius k := by
  have hk0 : 0 < k := hk
  unfold primeRectangleRadius
  positivity

theorem dyadicHeight_le_primeRectangleRadius {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℤ) ^ k ≤ (primeRectangleRadius k : ℤ) := by
  have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hcoef : (1 : ℤ) ≤ 4000 * (k : ℤ) ^ 14 :=
    one_le_mul_of_one_le_of_one_le (by decide) (one_le_pow₀ hk')
  rw [primeRectangleRadius_cast]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef
    (show (0 : ℤ) ≤ (2 : ℤ) ^ k by positivity)

theorem primeRectangleRadius_tendsto : Tendsto primeRectangleRadius atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have h : (2 : ℕ) ^ k ≤ primeRectangleRadius k := by
    exact_mod_cast dyadicHeight_le_primeRectangleRadius hk
  exact k.lt_two_pow_self.le.trans h

theorem log_primeRectangleRadius_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (primeRectangleRadius k : ℝ) ≤ 5000 * (k : ℝ) := by
  rw [primeRectangleRadius_cast]
  exact log_scale_upper (by exact_mod_cast hk)

theorem dyadic_log_le_log_primeRectangleRadius {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.log 2 ≤ Real.log (primeRectangleRadius k : ℝ) := by
  have h : (2 : ℝ) ^ k ≤ (primeRectangleRadius k : ℝ) := by
    exact_mod_cast dyadicHeight_le_primeRectangleRadius hk
  simpa only [Real.log_pow] using Real.log_le_log (pow_pos (by norm_num) _) h

theorem rectangle_point_radius {k : ℕ} {θ : PlaneIndex} {nm : ℤ × ℤ}
    (hk : 8 ≤ k) (hθ : ParameterBox θ ((k : ℤ) ^ 7))
    (hnm : nm ∈ latticeRectangle ((2 : ℤ) ^ k)) :
    |nm.1| ≤ (primeRectangleRadius k : ℤ) ∧ |nm.2| ≤ (primeRectangleRadius k : ℤ) ∧
      ∀ i : Fin 6, 1 ≤ (integralRow θ i).eval nm.1 nm.2 ∧
        (integralRow θ i).eval nm.1 nm.2 ≤ (primeRectangleRadius k : ℤ) := by
  have hkz : (8 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
  have hz : (100 : ℤ) ≤ (k : ℤ) ^ 7 :=
    (by decide : (100 : ℤ) ≤ (8 : ℤ) ^ 7).trans (pow_le_pow_left₀ (by decide) hkz 7)
  have hT : (8 : ℤ) ≤ (2 : ℤ) ^ k := by
    exact_mod_cast (show (8 : ℕ) ≤ (2 : ℕ) ^ k from hk.trans k.lt_two_pow_self.le)
  have hR := dyadicHeight_le_primeRectangleRadius ((by decide : (1 : ℕ) ≤ 8).trans hk)
  obtain ⟨h₁, h₂⟩ := latticeRectangle_subset_square hT hnm
  have hgeom := rectangle_heights hz (by omega) hθ ((mem_latticeRectangle (by omega)).mp hnm)
  refine ⟨h₁.trans hR, h₂.trans hR, fun i => ?_⟩
  rw [integralRow_eval]
  exact ⟨(by decide : (1 : ℤ) ≤ 127).trans (hgeom.coordinate_large i).le,
    (hgeom.coordinate_upper i).trans_eq (primeRectangleRadius_int_eq k).symm⟩

theorem eventually_rectangle_point_radius :
    ∀ᶠ k : ℕ in atTop, ∀ θ : PlaneIndex, ParameterBox θ ((k : ℤ) ^ 7) →
      ∀ nm ∈ latticeRectangle ((2 : ℤ) ^ k),
        |nm.1| ≤ (primeRectangleRadius k : ℤ) ∧ |nm.2| ≤ (primeRectangleRadius k : ℤ) ∧
          ∀ i : Fin 6, 1 ≤ (integralRow θ i).eval nm.1 nm.2 ∧
            (integralRow θ i).eval nm.1 nm.2 ≤ (primeRectangleRadius k : ℤ) := by
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with k hk
  exact fun _ hθ _ hnm => rectangle_point_radius hk hθ hnm

end Jsp000881

end
