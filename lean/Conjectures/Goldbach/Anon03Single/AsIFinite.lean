import Conjectures.Goldbach.Anon03Single.AsIFunds
import Conjectures.Goldbach.Anon03Single.AsIAmp
import Conjectures.Goldbach.Anon03Single.AsIBig
import Conjectures.Goldbach.Anon03Single.AsIBilEq
import Conjectures.Goldbach.Anon03Single.AsIExpand
import Conjectures.Goldbach.Anon03Single.AsIRepr
import Conjectures.Goldbach.Anon03Single.AsISmall

/-!
Type I with one extracted prime. Ramanujan expansion makes the small
denominators independent of both rough factors. The complementary sum
is estimated by the covariance of the two congruences on a common initial interval.
All four squared errors are compared to the same scale.
-/

open Finset
open scoped Classical
noncomputable section
namespace ASingle.TI

private lemma together {v E : ℝ} {w u a b : ℂ} (hu : u = a + b)
    (h₁ : |v - w.re| ^ 2 ≤ 20 * E) (h₂ : ‖w - u‖ ^ 2 ≤ 4 * E)
    (h₃ : ‖a‖ ^ 2 ≤ E) (h₄ : ‖b‖ ^ 2 ≤ 20 * E) :
    |v| ^ 2 ≤ 1000 * E := by
  have hs : |v| ≤ |v - w.re| + ‖w - u‖ + ‖a‖ + ‖b‖ := by
    have h0 : v = (v - w.re) + (w - u).re + a.re + b.re := by
      rw [hu, Complex.sub_re, Complex.add_re]
      ring
    calc
      |v| = |(v - w.re) + (w - u).re + a.re + b.re| := congrArg abs h0
      _ ≤ |v - w.re| + |(w - u).re| + |a.re| + |b.re| := by
        exact (abs_add_le _ _).trans (add_le_add_left
          ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
      _ ≤ _ := by
        gcongr
        all_goals exact Complex.abs_re_le_norm _
  refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans ?_
  have hsq (x y : ℝ) : (x + y)^2 ≤ 2 * x^2 + 2 * y^2 := by nlinarith [sq_nonneg (x - y)]
  have hE : 0 ≤ E := (sq_nonneg _).trans h₃
  have h12 := hsq |v - w.re| ‖w-u‖
  have h34 := hsq ‖a‖ ‖b‖
  rw [add_assoc (|v - w.re| + ‖w - u‖)]
  refine (hsq _ _).trans ?_
  linarith only [h12, h34, h₁, h₂, h₃, h₄, hE]

private lemma small_scale {x L r D : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hD : |D| ≤ 1 / r ^ 2) :
    (x * L ^ 3 * r ^ 3 * |D| ^ 2) ^ 2 ≤ x ^ 2 * L ^ 257 / r := by
  have hr0 : 0 < r := by linarith
  calc
    _ ≤ (x * L ^ 3 * r ^ 3 * (1 / r ^ 2) ^ 2) ^ 2 := by gcongr
    _ = x ^ 2 * L ^ 6 / (r * r) := by field_simp
    _ ≤ _ := by
      have hrr : r ≤ r * r := le_mul_of_one_le_right hr0.le hr
      gcongr
      norm_num

lemma finite_bound {X h z S W R Q : ℕ} (b : Funds X h z S W R Q)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p.Coprime h ∧ R < p ∧ p ≤ z)
    (F σ G : ℕ → ℂ) (hf : HitOne P F σ G) (hcop : ∀ v, F v ≠ 0 → v.Coprime h) :
    |first z S W h X F| ^ 2 ≤ 1000 * ((X:ℝ)^2 * Lg X ^ 257 / R) := by
  have hpos : 1 ≤ Lg X := by
    exact le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast b.x))
  have hr : (1:ℝ) ≤ R := by exact_mod_cast b.r
  have hsub : P ⊆ Ioc R Q := fun p hp =>
    mem_Ioc.mpr ⟨(hP p hp).2.2.1, (hP p hp).2.2.2.trans b.zq⟩
  have hsub' : P ⊆ Ioc R X := hsub.trans (Ioc_subset_Ioc_right b.qx)
  have hsub'' : P ⊆ Icc 1 X := fun p hp =>
    mem_Icc.mpr ⟨(hP p hp).1.pos, (mem_Ioc.mp (hsub' hp)).2⟩
  have he := repr_eq (z := z) b.x b.hpos b.qq (b.rz.trans b.zq) P
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) σ G
  have ht := divwt_bound P G hf.2.2.2.1
  refine together (w := combos z S W h X F) he ?_ ?_ ?_ ?_
  · refine (first_expand b.x b.hpos (b.r.trans b.rz) b.s b.w F hf.1 hf.2.1 hcop).trans ?_
    calc
      _ ≤ 10 * ((X:ℝ)/R + (X:ℝ)/R) * X * Lg X ^ 257 := by
        gcongr
        · exact b.small
        · exact b.tail
        · norm_num
      _ = _ := by ring
  · refine (repr_error (z := z) (S := S) (W := W) b.x b.hpos b.r P hsub'
      (fun p hp => (hP p hp).1) F σ G hf).trans ?_
    exact le_of_eq (by ring)
  · have hsm := bil_small (W := W) (h := h) b.x b.sx b.rz P
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2.2⟩) hsub'' σ (divwt P G) hf.2.2.1 ht
    exact (pow_le_pow_left₀ (norm_nonneg _) hsm 2).trans
      (small_scale (Nat.cast_nonneg _) hpos hr b.canc)
  · refine (bil_big (h := h) b.x b.r b.qx P hsub σ (divwt P G) hf.2.2.1 ht
      (amp z S W h) (fun _ _ _ _ ha => amp_cop ha)
      (fun p _ r _ => amp_coarse b.x b.sx b.wx p r)
      (fun p _ r hmem => amp_fine b.x (b.qq.trans b.qx) (b.r.trans (mem_Ioc.mp hmem).1.le) p)).trans ?_
    calc
      _ ≤ 10 * Lg X ^ 257 * ((X:ℝ)^2 / R + X * ((X:ℝ) / R)) := by
        have hQ := b.grow
        gcongr
        norm_num
      _ = _ := by ring

end ASingle.TI
