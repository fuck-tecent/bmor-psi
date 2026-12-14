import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.ComparisonSequenceWeighted
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityMertens

/-!
# Sharp Prime Lower Bound for the Weighted Comparison Sequence

We prove two elementary quantitative bounds:
1. `C2Const_mul_sieveProd_le`:
     C2Const * sieveProd z <= (5635 / 10000) / log z   for all sufficiently large z.
   This is proved via a finite Dirichlet polynomial at s = 1 + 1 / log z (cutoff N = z^10),
   comparing its Abel-summation lower bound from `sum_rhoCM_asymptotic` against its finite
   Euler product upper bound and `thetaAP_grh_bound` for q = 4, a = 1, using explicit
   elementary antiderivatives for the two Mertens integrals.
2. `compWeightRaw_sift_lower`:
     (885 / 1000) * sieveProd (sqrt X + 1) * ((4 / 3) * C2Const * X^(3/4)) <=
       sum_{n in siftSet X (sqrt X + 1)} compWeightRaw n
   for all sufficiently large X.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators


section ElementaryAntiderivatives

lemma antitone_on_Ici_of_deriv_nonpos {f f' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ x, a ≤ x → HasDerivAt f (f' x) x)
    (hnonpos : ∀ x, a ≤ x → f' x ≤ 0) :
    ∀ x, a ≤ x → f x ≤ f a := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn f (Set.Icc a x) :=
      fun y hy => (hderiv y hy.1).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo a x, HasDerivAt f (f' y) y :=
      fun y hy => hderiv y hy.1.le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt hcont hdiff
    have hc_le : f' c ≤ 0 := hnonpos c hc.1.le
    have hpos : 0 < x - a := sub_pos.mpr hlt
    have hsub : f x - f a = f' c * (x - a) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    nlinarith

lemma monotone_on_Ici_of_deriv_nonneg {f f' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ x, a ≤ x → HasDerivAt f (f' x) x)
    (hnonneg : ∀ x, a ≤ x → 0 ≤ f' x) :
    ∀ x, a ≤ x → f a ≤ f x := by
  intro x hx
  have h := antitone_on_Ici_of_deriv_nonpos (f := fun t => -f t) (f' := fun t => -f' t)
    (fun y hy => (hderiv y hy).neg) (fun y hy => neg_nonpos.mpr (hnonneg y hy)) x hx
  linarith

/-- Sixth-degree alternating Taylor lower bound for `1 - exp(-u)` on `[0, infty)`. -/
lemma one_sub_exp_neg_ge_poly6 {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 6 - u ^ 4 / 24 + u ^ 5 / 120 - u ^ 6 / 720 ≤ 1 - Real.exp (-u) := by
  have h0 : ∀ x, 0 ≤ x → Real.exp (-x) ≤ 1 := fun x hx =>
    Real.exp_le_one_iff.mpr (by linarith)
  have h1 : ∀ x, 0 ≤ x → 1 - x - Real.exp (-x) ≤ 0 := by
    have hstep := antitone_on_Ici_of_deriv_nonpos (f := fun x => 1 - x - Real.exp (-x))
      (f' := fun x => -1 + Real.exp (-x)) (fun x _ => ?_) (fun x hx => by linarith [h0 x hx])
    · intro x hx
      have := hstep x hx; simp only [sub_zero, neg_zero, Real.exp_zero, sub_self] at this; exact this
    · have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      convert ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).sub he using 1
      · ext t; simp [Pi.sub_apply]
      · ring
  have h2 : ∀ x, 0 ≤ x → 0 ≤ 1 - x + x ^ 2 / 2 - Real.exp (-x) := by
    have hstep := monotone_on_Ici_of_deriv_nonneg
      (f := fun x => 1 - x + x ^ 2 / 2 - Real.exp (-x))
      (f' := fun x => -(1 - x - Real.exp (-x))) (fun x _ => ?_) (fun x hx => by linarith [h1 x hx])
    · intro x hx
      have := hstep x hx; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero,
        neg_zero, Real.exp_zero, sub_self] at this; exact this
    · have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hp : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 : ℕ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp).sub he using 1
      · ext t; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring
  have h3 : ∀ x, 0 ≤ x → 1 - x + x ^ 2 / 2 - x ^ 3 / 6 - Real.exp (-x) ≤ 0 := by
    have hstep := antitone_on_Ici_of_deriv_nonpos
      (f := fun x => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 - Real.exp (-x))
      (f' := fun x => -(1 - x + x ^ 2 / 2 - Real.exp (-x)))
      (fun x _ => ?_) (fun x hx => by linarith [h2 x hx])
    · intro x hx
      have := hstep x hx; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, neg_zero, Real.exp_zero,
        sub_self] at this; exact this
    · have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 : ℕ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) ((3 : ℕ) * x ^ (3 - 1) / 6) x :=
        (hasDerivAt_pow 3 x).div_const 6
      convert ((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hp3).sub he
        using 1
      · ext t; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring
  have h4 : ∀ x, 0 ≤ x → 0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x) := by
    have hstep := monotone_on_Ici_of_deriv_nonneg
      (f := fun x => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x))
      (f' := fun x => -(1 - x + x ^ 2 / 2 - x ^ 3 / 6 - Real.exp (-x)))
      (fun x _ => ?_) (fun x hx => by linarith [h3 x hx])
    · intro x hx
      have := hstep x hx; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div, add_zero,
        neg_zero, Real.exp_zero, sub_self] at this; exact this
    · have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 : ℕ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) ((3 : ℕ) * x ^ (3 - 1) / 6) x :=
        (hasDerivAt_pow 3 x).div_const 6
      have hp4 : HasDerivAt (fun t : ℝ => t ^ 4 / 24) ((4 : ℕ) * x ^ (4 - 1) / 24) x :=
        (hasDerivAt_pow 4 x).div_const 24
      convert (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hp3).add
        hp4).sub he using 1
      · ext t; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring
  have h5 : ∀ x, 0 ≤ x →
      1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 - Real.exp (-x) ≤ 0 := by
    have hstep := antitone_on_Ici_of_deriv_nonpos
      (f := fun x => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 - Real.exp (-x))
      (f' := fun x => -(1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - Real.exp (-x)))
      (fun x _ => ?_) (fun x hx => by linarith [h4 x hx])
    · intro x hx
      have := hstep x hx; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        zero_pow (by norm_num : 5 ≠ 0), zero_div, add_zero, neg_zero, Real.exp_zero,
        sub_self] at this; exact this
    · have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 : ℕ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) ((3 : ℕ) * x ^ (3 - 1) / 6) x :=
        (hasDerivAt_pow 3 x).div_const 6
      have hp4 : HasDerivAt (fun t : ℝ => t ^ 4 / 24) ((4 : ℕ) * x ^ (4 - 1) / 24) x :=
        (hasDerivAt_pow 4 x).div_const 24
      have hp5 : HasDerivAt (fun t : ℝ => t ^ 5 / 120) ((5 : ℕ) * x ^ (5 - 1) / 120) x :=
        (hasDerivAt_pow 5 x).div_const 120
      convert ((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hp3).add
        hp4).sub hp5).sub he using 1
      · ext t; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring
  have h6 : ∀ x, 0 ≤ x →
      0 ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 -
        Real.exp (-x) := by
    have hstep := monotone_on_Ici_of_deriv_nonneg
      (f := fun x => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720 -
        Real.exp (-x))
      (f' := fun x => -(1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 -
        Real.exp (-x)))
      (fun x _ => ?_) (fun x hx => by linarith [h5 x hx])
    · intro x hx
      have := hstep x hx; simp only [sub_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0),
        zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 6 ≠ 0), zero_div, add_zero,
        neg_zero, Real.exp_zero, sub_self] at this; exact this
    · have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
      have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 : ℕ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_pow 2 x).div_const 2
      have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) ((3 : ℕ) * x ^ (3 - 1) / 6) x :=
        (hasDerivAt_pow 3 x).div_const 6
      have hp4 : HasDerivAt (fun t : ℝ => t ^ 4 / 24) ((4 : ℕ) * x ^ (4 - 1) / 24) x :=
        (hasDerivAt_pow 4 x).div_const 24
      have hp5 : HasDerivAt (fun t : ℝ => t ^ 5 / 120) ((5 : ℕ) * x ^ (5 - 1) / 120) x :=
        (hasDerivAt_pow 5 x).div_const 120
      have hp6 : HasDerivAt (fun t : ℝ => t ^ 6 / 720) ((6 : ℕ) * x ^ (6 - 1) / 720) x :=
        (hasDerivAt_pow 6 x).div_const 720
      convert (((((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add hp2).sub hp3).add
        hp4).sub hp5).add hp6).sub he using 1
      · ext t; simp [Pi.sub_apply, Pi.add_apply]
      · norm_num; ring
  linarith [h6 u hu]

/-- Polynomial antiderivative of the sixth-degree lower bound for `(1 - exp(-u)) / u`. -/
noncomputable def phi1 (u : ℝ) : ℝ :=
  u - u ^ 2 / 4 + u ^ 3 / 18 - u ^ 4 / 96 + u ^ 5 / 600 - u ^ 6 / 4320

lemma hasDerivAt_phi1 (u : ℝ) :
    HasDerivAt phi1 (1 - u / 2 + u ^ 2 / 6 - u ^ 3 / 24 + u ^ 4 / 120 - u ^ 5 / 720) u := by
  unfold phi1
  have hp2 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) ((2 : ℕ) * u ^ (2 - 1) / 4) u :=
    (hasDerivAt_pow 2 u).div_const 4
  have hp3 : HasDerivAt (fun t : ℝ => t ^ 3 / 18) ((3 : ℕ) * u ^ (3 - 1) / 18) u :=
    (hasDerivAt_pow 3 u).div_const 18
  have hp4 : HasDerivAt (fun t : ℝ => t ^ 4 / 96) ((4 : ℕ) * u ^ (4 - 1) / 96) u :=
    (hasDerivAt_pow 4 u).div_const 96
  have hp5 : HasDerivAt (fun t : ℝ => t ^ 5 / 600) ((5 : ℕ) * u ^ (5 - 1) / 600) u :=
    (hasDerivAt_pow 5 u).div_const 600
  have hp6 : HasDerivAt (fun t : ℝ => t ^ 6 / 4320) ((6 : ℕ) * u ^ (6 - 1) / 4320) u :=
    (hasDerivAt_pow 6 u).div_const 4320
  convert (((((hasDerivAt_id u).sub hp2).add hp3).sub hp4).add hp5).sub hp6 using 1
  · ext t; simp [Pi.sub_apply, Pi.add_apply]
  · norm_num; ring

lemma phi1_one_ge : (7965 : ℝ) / 10000 ≤ phi1 1 := by
  unfold phi1; norm_num

lemma phi1_le_of_nonneg {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) : phi1 u ≤ u := by
  unfold phi1
  have h1 : 0 ≤ u ^ 2 / 4 - u ^ 3 / 18 := by
    have : 0 ≤ u ^ 2 := by positivity
    have : u ^ 3 ≤ u ^ 2 := by nlinarith
    linarith
  have h2 : 0 ≤ u ^ 4 / 96 - u ^ 5 / 600 := by
    have : 0 ≤ u ^ 4 := by positivity
    have : u ^ 5 ≤ u ^ 4 := by nlinarith
    linarith
  have h3 : 0 ≤ u ^ 6 / 4320 := by positivity
  linarith

/-- Elementary upper-bounding antiderivative for `exp(-u) / u` on `[1, infty)`. -/
noncomputable def psi2 (u : ℝ) : ℝ :=
  -(Real.exp (-u) * (u + 2) / (u ^ 2 + 3 * u + 1))

lemma hasDerivAt_psi2 {u : ℝ} (hu : 1 ≤ u) :
    HasDerivAt psi2
      (Real.exp (-u) * (u ^ 3 + 6 * u ^ 2 + 11 * u + 7) / (u ^ 2 + 3 * u + 1) ^ 2) u := by
  unfold psi2
  have hden : u ^ 2 + 3 * u + 1 ≠ 0 := by nlinarith
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
    (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
  have hlin : HasDerivAt (fun t : ℝ => t + 2) (1 + 0) u :=
    (hasDerivAt_id u).add (hasDerivAt_const u (2 : ℝ))
  have hnum : HasDerivAt (fun t : ℝ => Real.exp (-t) * (t + 2))
      ((Real.exp (-u) * (-1)) * (u + 2) + Real.exp (-u) * (1 + 0)) u :=
    he.mul hlin
  have hq : HasDerivAt (fun t : ℝ => t ^ 2 + 3 * t + 1) ((2 : ℕ) * u ^ (2 - 1) + 3 * 1 + 0) u :=
    ((hasDerivAt_pow 2 u).add ((hasDerivAt_id u).const_mul 3)).add (hasDerivAt_const u (1 : ℝ))
  have hdiv := (hnum.div hq hden).neg
  convert hdiv using 1
  · field_simp [hden]; ring

lemma psi2_deriv_ge {u : ℝ} (hu : 1 ≤ u) :
    Real.exp (-u) / u ≤
      Real.exp (-u) * (u ^ 3 + 6 * u ^ 2 + 11 * u + 7) / (u ^ 2 + 3 * u + 1) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  have hden_pos : 0 < (u ^ 2 + 3 * u + 1) ^ 2 := by positivity
  rw [div_le_div_iff₀ hu_pos hden_pos]
  have hpoly : (u ^ 2 + 3 * u + 1) ^ 2 ≤ (u ^ 3 + 6 * u ^ 2 + 11 * u + 7) * u := by
    have hdiff : (u ^ 3 + 6 * u ^ 2 + 11 * u + 7) * u - (u ^ 2 + 3 * u + 1) ^ 2 = u - 1 := by ring
    linarith
  have hexp_pos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have := mul_le_mul_of_nonneg_left hpoly hexp_pos.le
  linarith

lemma neg_psi2_one_le : -psi2 1 ≤ (2208 : ℝ) / 10000 := by
  unfold psi2
  have hval : -(-(Real.exp (-1) * (1 + 2) / (1 ^ 2 + 3 * 1 + 1))) = 3 / (5 * Real.exp 1) := by
    rw [Real.exp_neg]; field_simp; ring
  rw [hval]
  have he : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

lemma psi2_neg_of_pos {u : ℝ} (hu : 0 < u) : psi2 u < 0 := by
  unfold psi2
  have : 0 < Real.exp (-u) * (u + 2) / (u ^ 2 + 3 * u + 1) := by positivity
  linarith

lemma sum_ge_antideriv_of_antitone {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B)
    {g F F' : ℝ → ℝ}
    (hg_anti : ∀ x y, (A : ℝ) ≤ x → x ≤ y → y ≤ (B : ℝ) → g y ≤ g x)
    (hderiv : ∀ x, (A : ℝ) ≤ x → x ≤ (B : ℝ) → HasDerivAt F (F' x) x)
    (hle : ∀ x, (A : ℝ) ≤ x → x ≤ (B : ℝ) → F' x ≤ g x) :
    F (B : ℝ) - F (A : ℝ) ≤ ∑ n ∈ Finset.Icc A (B - 1), g (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
  clear hAB
  induction k with
  | zero =>
    simp only [Nat.add_zero, sub_self]
    have hempty : Finset.Icc A (A - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
  | succ m ih =>
    have hprev := ih
      (fun x y h1 h2 h3 => hg_anti x y h1 h2 (h3.trans (by exact_mod_cast (by omega : A + m ≤ A + (m + 1)))))
      (fun x h1 h2 => hderiv x h1 (h2.trans (by exact_mod_cast (by omega : A + m ≤ A + (m + 1)))))
      (fun x h1 h2 => hle x h1 (h2.trans (by exact_mod_cast (by omega : A + m ≤ A + (m + 1)))))
    have hIcc : Finset.Icc A (A + (m + 1) - 1) = insert (A + m) (Finset.Icc A (A + m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : A + m ∉ Finset.Icc A (A + m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hlt : ((A + m : ℕ) : ℝ) < ((A + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : A + m < A + (m + 1))
    have hcont : ContinuousOn F (Set.Icc ((A + m : ℕ) : ℝ) ((A + (m + 1) : ℕ) : ℝ)) :=
      fun y hy => (hderiv y ((by exact_mod_cast (by omega : A ≤ A + m) : (A : ℝ) ≤ ((A + m : ℕ) : ℝ)).trans hy.1)
        hy.2).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo ((A + m : ℕ) : ℝ) ((A + (m + 1) : ℕ) : ℝ), HasDerivAt F (F' y) y :=
      fun y hy => hderiv y
        ((by exact_mod_cast (by omega : A ≤ A + m) : (A : ℝ) ≤ ((A + m : ℕ) : ℝ)).trans hy.1.le)
        hy.2.le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hlt hcont hdiff
    have hstep_sub : ((A + (m + 1) : ℕ) : ℝ) - ((A + m : ℕ) : ℝ) = 1 := by push_cast; ring
    have hF_step : F ((A + (m + 1) : ℕ) : ℝ) - F ((A + m : ℕ) : ℝ) = F' c := by
      rw [hstep_sub, div_one] at hslope; exact hslope.symm
    have hc_ge : (A : ℝ) ≤ c :=
      (by exact_mod_cast (by omega : A ≤ A + m) : (A : ℝ) ≤ ((A + m : ℕ) : ℝ)).trans hc.1.le
    have hFc_le : F' c ≤ g ((A + m : ℕ) : ℝ) :=
      (hle c hc_ge hc.2.le).trans
        (hg_anti ((A + m : ℕ) : ℝ) c (by exact_mod_cast (by omega : A ≤ A + m)) hc.1.le hc.2.le)
    linarith

lemma sum_le_antideriv_of_antitone {A B : ℕ} (hAB : A ≤ B)
    {g F F' : ℝ → ℝ}
    (hg_anti : ∀ x y, (A : ℝ) ≤ x → x ≤ y → y ≤ (B : ℝ) → g y ≤ g x)
    (hderiv : ∀ x, (A : ℝ) ≤ x → x ≤ (B : ℝ) → HasDerivAt F (F' x) x)
    (hge : ∀ x, (A : ℝ) ≤ x → x ≤ (B : ℝ) → g x ≤ F' x) :
    ∑ n ∈ Finset.Icc (A + 1) B, g (n : ℝ) ≤ F (B : ℝ) - F (A : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
  clear hAB
  induction k with
  | zero =>
    simp only [Nat.add_zero, sub_self]
    have hempty : Finset.Icc (A + 1) A = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty]
  | succ m ih =>
    have hprev := ih
      (fun x y h1 h2 h3 => hg_anti x y h1 h2 (h3.trans (by exact_mod_cast (by omega : A + m ≤ A + (m + 1)))))
      (fun x h1 h2 => hderiv x h1 (h2.trans (by exact_mod_cast (by omega : A + m ≤ A + (m + 1)))))
      (fun x h1 h2 => hge x h1 (h2.trans (by exact_mod_cast (by omega : A + m ≤ A + (m + 1)))))
    have hIcc : Finset.Icc (A + 1) (A + (m + 1)) = insert (A + (m + 1)) (Finset.Icc (A + 1) (A + m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : A + (m + 1) ∉ Finset.Icc (A + 1) (A + m) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hlt : ((A + m : ℕ) : ℝ) < ((A + (m + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : A + m < A + (m + 1))
    have hcont : ContinuousOn F (Set.Icc ((A + m : ℕ) : ℝ) ((A + (m + 1) : ℕ) : ℝ)) :=
      fun y hy => (hderiv y ((by exact_mod_cast (by omega : A ≤ A + m) : (A : ℝ) ≤ ((A + m : ℕ) : ℝ)).trans hy.1)
        hy.2).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo ((A + m : ℕ) : ℝ) ((A + (m + 1) : ℕ) : ℝ), HasDerivAt F (F' y) y :=
      fun y hy => hderiv y
        ((by exact_mod_cast (by omega : A ≤ A + m) : (A : ℝ) ≤ ((A + m : ℕ) : ℝ)).trans hy.1.le)
        hy.2.le
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F F' hlt hcont hdiff
    have hstep_sub : ((A + (m + 1) : ℕ) : ℝ) - ((A + m : ℕ) : ℝ) = 1 := by push_cast; ring
    have hF_step : F ((A + (m + 1) : ℕ) : ℝ) - F ((A + m : ℕ) : ℝ) = F' c := by
      rw [hstep_sub, div_one] at hslope; exact hslope.symm
    have hc_ge : (A : ℝ) ≤ c :=
      (by exact_mod_cast (by omega : A ≤ A + m) : (A : ℝ) ≤ ((A + m : ℕ) : ℝ)).trans hc.1.le
    have hg_le : g ((A + (m + 1) : ℕ) : ℝ) ≤ F' c :=
      (hg_anti c ((A + (m + 1) : ℕ) : ℝ) hc_ge hc.2.le le_rfl).trans (hge c hc_ge hc.2.le)
    linarith

lemma log_one_sub_sub_log_one_sub_le {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1) :
    Real.log (1 - a) - Real.log (1 - b) ≤ -(a - b) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have h1b_le : 1 - b ≤ 1 := by linarith
  rw [← Real.log_div h1a.ne' h1b.ne']
  have hle := Real.log_le_sub_one_of_pos (div_pos h1a h1b)
  have hsub : (1 - a) / (1 - b) - 1 = -((a - b) / (1 - b)) := by field_simp [h1b.ne']; ring
  have hdiv : a - b ≤ (a - b) / (1 - b) := by
    rw [le_div_iff₀ h1b]
    nlinarith
  linarith

lemma neg_log_one_sub_le_quad {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ u + 2 * u ^ 2 := by
  have h1u : 0 < 1 - u := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at hinv
  have hdiff : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
  have h2 : u / (1 - u) ≤ u + 2 * u ^ 2 := by
    rw [div_le_iff₀ h1u]
    nlinarith
  linarith

end ElementaryAntiderivatives

section FiniteEulerProductAndAbel

/-- Abel summation identity on `[A, B]` for a difference `S(n) - S(n-1)`. -/
lemma abel_sum_Icc {A B : ℕ} (hAB : A ≤ B) (hA : 1 ≤ A) (S : ℕ → ℝ) (w : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc A B, (S n - S (n - 1)) * w n =
      S B * w B - S (A - 1) * w A +
        ∑ n ∈ Finset.Icc A (B - 1), S n * (w n - w (n + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
  clear hAB
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    have h1 : Finset.Icc A A = {A} := Finset.Icc_self A
    have h2 : Finset.Icc A (A - 1) = ∅ := by
      ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty]
    ring
  | succ m ih =>
    have hIcc1 : Finset.Icc A (A + (m + 1)) = insert (A + (m + 1)) (Finset.Icc A (A + m)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : A + (m + 1) ∉ Finset.Icc A (A + m) := by simp only [Finset.mem_Icc]; omega
    have hIcc2 : Finset.Icc A (A + (m + 1) - 1) = insert (A + m) (Finset.Icc A (A + m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : A + m ∉ Finset.Icc A (A + m - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc1, Finset.sum_insert hnot1, ih, hIcc2, Finset.sum_insert hnot2]
    have hsub : A + (m + 1) - 1 = A + m := by omega
    have hsucc : A + m + 1 = A + (m + 1) := by omega
    rw [hsub, hsucc]
    ring

lemma rhoCM_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    rhoCM (∏ i ∈ s, f i) = ∏ i ∈ s, rhoCM (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rhoCM_one]
  | @insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, rhoCM_mul, ih]

/-- Finite Euler product upper bound for `sum_{n=1}^N rhoCM(n) / n^(1+sigma)`. -/
lemma finite_dirichlet_rhoCM_le_euler_prod {N : ℕ} {σ : ℝ} (_hN : 1 ≤ N) (hσ : 0 < σ) :
    ∑ n ∈ Finset.Icc 1 N, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ) ≤
      ∏ p ∈ (Finset.Icc 5 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
        (1 - 2 / (p : ℝ) ^ (1 + σ))⁻¹ := by
  classical
  set P := (Finset.Icc 5 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hgeo : ∀ p ∈ P,
      ∑ k ∈ Finset.range (N + 1), (2 / (p : ℝ) ^ (1 + σ)) ^ k ≤
        (1 - 2 / (p : ℝ) ^ (1 + σ))⁻¹ := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
    have hp_pow : (5 : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
      calc (5 : ℝ) ≤ (p : ℝ) := hp5
        _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    set r : ℝ := 2 / (p : ℝ) ^ (1 + σ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
    have hsum := geom_sum_eq hr1.ne (N + 1)
    rw [hsum]
    have hnum : (1 - r ^ (N + 1)) / (1 - r) = (r ^ (N + 1) - 1) / (r - 1) := by
      have : r - 1 ≠ 0 := by linarith
      have : 1 - r ≠ 0 := by linarith
      field_simp; ring
    rw [← hnum, ← one_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    have : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
    linarith
  have hprod_le :
      ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), (2 / (p : ℝ) ^ (1 + σ)) ^ k ≤
        ∏ p ∈ P, (1 - 2 / (p : ℝ) ^ (1 + σ))⁻¹ := by
    have hgen : ∀ (S' : Finset ℕ), (∀ p ∈ S', p ∈ P) →
        ∏ p ∈ S', ∑ k ∈ Finset.range (N + 1), (2 / (p : ℝ) ^ (1 + σ)) ^ k ≤
          ∏ p ∈ S', (1 - 2 / (p : ℝ) ^ (1 + σ))⁻¹ := by
      intro S'
      induction S' using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hsub
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_mem := hsub a (Finset.mem_insert_self a t)
        have h1 := hgeo a ha_mem
        have h2 := ih (fun p hp => hsub p (Finset.mem_insert_of_mem hp))
        have hnn1 : 0 ≤ ∑ k ∈ Finset.range (N + 1), (2 / (a : ℝ) ^ (1 + σ)) ^ k :=
          Finset.sum_nonneg (fun k _ => by positivity)
        have hnn2 : 0 ≤ ∏ p ∈ t, ∑ k ∈ Finset.range (N + 1), (2 / (p : ℝ) ^ (1 + σ)) ^ k :=
          Finset.prod_nonneg (fun p _ => Finset.sum_nonneg (fun k _ => by positivity))
        have hnn3 : 0 ≤ (1 - 2 / (a : ℝ) ^ (1 + σ))⁻¹ := le_trans hnn1 h1
        exact mul_le_mul h1 h2 hnn2 hnn3
    exact hgen P (fun _ hp => hp)
  refine le_trans ?_ hprod_le
  rw [Finset.prod_sum]
  set S := (Finset.Icc 1 N).filter (fun n => rhoCM n ≠ 0)
  have hS_eq : ∑ n ∈ Finset.Icc 1 N, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ) =
      ∑ n ∈ S, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    simp only [Finset.mem_filter] at hnot
    have h0 : rhoCM n = 0 := by by_contra hne; exact hnot ⟨hn, hne⟩
    simp [h0]
  rw [hS_eq]
  have hfac_prod : ∀ n ∈ S, n = ∏ p ∈ P, p ^ (n.factorization p) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hsub : n.factorization.support ⊆ P := by
      intro p hp
      rw [Nat.support_factorization] at hp
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hpd) hn.1.2
      have hmod : p % 4 = 1 := by
        unfold rhoCM at hn
        rw [ite_eq_right hn0] at hn
        split_ifs at hn with hall
        · exact hall p hp
        · exact absurd rfl hn.2
      have hp5 : 5 ≤ p := by
        have h2 := hpr.two_le
        omega
      simp only [P, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp5, hp_le⟩, hpr, hmod⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod]
    exact Finset.prod_subset hsub (fun p _ hp => by
      simp only [Finsupp.mem_support_iff, not_not] at hp
      rw [hp, pow_zero])
  let φ : ℕ → (∀ p ∈ P, ℕ) := fun n p _ => n.factorization p
  have hmem : ∀ n ∈ S, φ n ∈ P.pi (fun _ => Finset.range (N + 1)) := by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    rw [Finset.mem_range]
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hpow_le : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
    have hlt : n.factorization p < p ^ (n.factorization p) :=
      Nat.lt_pow_self hp.2.1.one_lt
    dsimp only [φ]
    omega
  have hinj : Set.InjOn φ (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [hfac_prod n₁ hn₁, hfac_prod n₂ hn₂]
    apply Finset.prod_congr rfl
    intro p hp
    have := congr_fun (congr_fun heq p) hp
    dsimp only [φ] at this
    rw [this]
  have hval : ∀ n ∈ S, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ) =
      ∏ p ∈ P.attach, (2 / (p.1 : ℝ) ^ (1 + σ)) ^ (φ n p.1 p.2) := by
    intro n hn
    have hnp := hfac_prod n hn
    have hrho_eq : (rhoCM n : ℝ) = ∏ p ∈ P, (2 : ℝ) ^ (n.factorization p) := by
      conv_lhs => rw [hnp]
      rw [rhoCM_prod, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      simp only [P, Finset.mem_filter] at hp
      rw [rhoCM_pow, rhoCM_prime hp.2.1, ite_eq_left hp.2.2]
      push_cast; rfl
    have hn_rpow : (n : ℝ) ^ (1 + σ) = ∏ p ∈ P, ((p : ℝ) ^ (1 + σ)) ^ (n.factorization p) := by
      have hprod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ i ∈ s, 0 ≤ f i) →
          (∏ i ∈ s, f i) ^ (1 + σ) = ∏ i ∈ s, (f i) ^ (1 + σ) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a t ha ih =>
          intro hf
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
            Real.mul_rpow (hf a (Finset.mem_insert_self a t))
              (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
            ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
      conv_lhs => rw [hnp]
      rw [Nat.cast_prod, hprod_rpow P _ (fun p _ => by positivity)]
      apply Finset.prod_congr rfl
      intro p _
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    rw [hrho_eq, hn_rpow, ← Finset.prod_div_distrib, ← Finset.prod_attach]
    apply Finset.prod_congr rfl
    intro p _
    rw [div_pow]
  calc ∑ n ∈ S, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ)
      = ∑ n ∈ S, ∏ p ∈ P.attach, (2 / (p.1 : ℝ) ^ (1 + σ)) ^ (φ n p.1 p.2) :=
        Finset.sum_congr rfl hval
    _ = ∑ f ∈ S.image φ, ∏ p ∈ P.attach, (2 / (p.1 : ℝ) ^ (1 + σ)) ^ (f p.1 p.2) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ f ∈ P.pi (fun _ => Finset.range (N + 1)),
          ∏ p ∈ P.attach, (2 / (p.1 : ℝ) ^ (1 + σ)) ^ (f p.1 p.2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro f hf
          rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩
          exact hmem n hn
        · intro f _ _
          exact Finset.prod_nonneg (fun p _ => by positivity)

/-- Elementary upper bound `sum_{n=1}^N 1 / n^(5/4) <= 5`. -/
lemma sum_inv_five_fourths_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(5 : ℝ) / 4) ≤ 5 := by
  by_cases hN : N = 0
  · subst hN
    have : Finset.Icc 1 0 = ∅ := by ext x; simp
    rw [this, Finset.sum_empty]; norm_num
  have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : 1 ∉ Finset.Icc 2 N := by simp
  rw [h1, Finset.sum_insert hnot]
  have hfirst : ((1 : ℕ) : ℝ) ^ (-(5 : ℝ) / 4) = 1 := by norm_num
  rw [hfirst]
  have htail : ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-(5 : ℝ) / 4) ≤ 4 := by
    have hle := sum_le_antideriv_of_antitone (A := 1) (B := N) (by omega)
      (g := fun t => t ^ (-(5 : ℝ) / 4))
      (F := fun t => -4 * t ^ (-(1 : ℝ) / 4))
      (F' := fun t => t ^ (-(5 : ℝ) / 4))
      (fun x y hx hxy _ => by push_cast at hx; exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num))
      (fun x hx _ => by
        push_cast at hx
        have hxpos : 0 < x := by linarith
        have hd := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 4) (Or.inl hxpos.ne')).const_mul (-4)
        convert hd using 1
        have hexp : -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 := by norm_num
        rw [hexp]; ring)
      (fun _ _ _ => le_rfl)
    have h1_val : -4 * ((1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) = -4 := by norm_num
    have hN_le : -4 * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 0 := by
      have : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by positivity
      linarith
    linarith
  linarith

/-- Lower bound on `sum_{n=1}^N rhoCM(n) / n^(1+sigma)` via Abel summation on `sum_rhoCM_asymptotic`. -/
lemma finite_dirichlet_rhoCM_lower {z : ℕ} (hz : 100 ≤ z) :
    let σ : ℝ := 1 / Real.log (z : ℝ)
    let N : ℕ := z ^ 10
    C2Const * (1 - Real.exp (-10)) * Real.log (z : ℝ) - 100000 ≤
      ∑ n ∈ Finset.Icc 1 N, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ) := by
  intro σ N
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hσ_pos : 0 < σ := by positivity
  have hσ_le1 : σ ≤ 1 := by
    dsimp only [σ]
    rw [div_le_one hlogz_pos]
    rw [Real.le_log_iff_exp_le hz_pos]
    have hz10 : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 10 ≤ z)
    linarith [Real.exp_one_lt_d9]
  have hN_ge1 : 1 ≤ N := one_le_pow₀ (by omega : 1 ≤ z)
  let S : ℕ → ℝ := fun n => ∑ k ∈ Finset.Icc 1 n, (rhoCM k : ℝ)
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 + σ))
  have hS0 : S 0 = 0 := by simp [S]
  have hdiff : ∀ n ∈ Finset.Icc 1 N, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ) = (S n - S (n - 1)) * w n := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    have hSn : S n - S (n - 1) = (rhoCM n : ℝ) := by
      dsimp only [S]; rw [hIcc, Finset.sum_insert hnot]; ring
    rw [hSn]
    dsimp only [w]
    rw [Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  have habel := abel_sum_Icc (A := 1) (B := N) hN_ge1 le_rfl S w
  have habel_id := abel_sum_Icc (A := 1) (B := N) hN_ge1 le_rfl (fun n => (n : ℝ)) w
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ) =
      C2Const * (∑ n ∈ Finset.Icc 1 N, w n) +
        (S N - C2Const * (N : ℝ)) * w N +
        ∑ n ∈ Finset.Icc 1 (N - 1), (S n - C2Const * (n : ℝ)) * (w n - w (n + 1)) := by
    rw [Finset.sum_congr rfl hdiff, habel]
    have h1 : ∑ n ∈ Finset.Icc 1 N, w n =
        (N : ℝ) * w N + ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) * (w n - w (n + 1)) := by
      have hid : ∀ n ∈ Finset.Icc 1 N, (((n : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ)) * w n = w n := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        rw [Nat.cast_sub hn.1, Nat.cast_one]; ring
      rw [← Finset.sum_congr rfl hid, habel_id]
      simp
    rw [h1, hS0, zero_mul, sub_zero, mul_add, Finset.mul_sum]
    have hcomb : (∑ n ∈ Finset.Icc 1 (N - 1), C2Const * ((n : ℝ) * (w n - w (n + 1)))) +
        (∑ n ∈ Finset.Icc 1 (N - 1), (S n - C2Const * (n : ℝ)) * (w n - w (n + 1))) =
        ∑ n ∈ Finset.Icc 1 (N - 1), S n * (w n - w (n + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    linarith
  have hw_step : ∀ n : ℕ, 1 ≤ n →
      0 ≤ w n - w (n + 1) ∧ w n - w (n + 1) ≤ 2 * (n : ℝ) ^ (-(2 : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n < n + 1)
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 + σ))) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
      fun y hy => (Real.hasDerivAt_rpow_const (p := -(1 + σ)) (Or.inl (lt_of_lt_of_le hn_pos hy.1).ne')).continuousAt.continuousWithinAt
    have hdiff_r : ∀ y ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (-(1 + σ))) ((-(1 + σ)) * y ^ (-(1 + σ) - 1)) y :=
      fun y hy => Real.hasDerivAt_rpow_const (p := -(1 + σ)) (Or.inl (lt_trans hn_pos hy.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hdiff_r
    have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    have heq : w n - w (n + 1) = (1 + σ) * c ^ (-(1 + σ) - 1) := by
      dsimp only [w]; rw [hsub1, div_one] at hslope; linarith
    rw [heq]
    have hc_pos : 0 < c := lt_trans hn_pos hc.1
    constructor
    · positivity
    · have hpow1 : c ^ (-(1 + σ) - 1) ≤ (n : ℝ) ^ (-(1 + σ) - 1) :=
        Real.rpow_le_rpow_of_nonpos hn_pos hc.1.le (by linarith)
      have hpow2 : (n : ℝ) ^ (-(1 + σ) - 1) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
      have h1σ : 1 + σ ≤ 2 := by linarith
      exact (mul_le_mul h1σ (hpow1.trans hpow2) (by positivity) (by positivity))
  have herr_bd :
      |(S N - C2Const * (N : ℝ)) * w N +
        ∑ n ∈ Finset.Icc 1 (N - 1), (S n - C2Const * (n : ℝ)) * (w n - w (n + 1))| ≤ 100000 := by
    have h1 : |(S N - C2Const * (N : ℝ)) * w N| ≤ 6000 := by
      rw [abs_mul, show |w N| = w N from abs_of_nonneg (by dsimp only [w]; positivity)]
      have hE := sum_rhoCM_asymptotic hN_ge1
      have hN_ge1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      have hpow : (N : ℝ) ^ ((3 : ℝ) / 4) * w N ≤ 1 := by
        dsimp only [w]
        rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < (N : ℝ))]
        exact Real.rpow_le_one_of_one_le_of_nonpos hN_ge1_r (by linarith)
      calc |S N - C2Const * (N : ℝ)| * w N
          ≤ (6000 * (N : ℝ) ^ ((3 : ℝ) / 4)) * w N := mul_le_mul_of_nonneg_right hE (by dsimp only [w]; positivity)
        _ = 6000 * ((N : ℝ) ^ ((3 : ℝ) / 4) * w N) := by ring
        _ ≤ 6000 * 1 := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = 6000 := mul_one 6000
    have h2 : |∑ n ∈ Finset.Icc 1 (N - 1), (S n - C2Const * (n : ℝ)) * (w n - w (n + 1))| ≤ 60000 := by
      calc |∑ n ∈ Finset.Icc 1 (N - 1), (S n - C2Const * (n : ℝ)) * (w n - w (n + 1))|
          ≤ ∑ n ∈ Finset.Icc 1 (N - 1), |(S n - C2Const * (n : ℝ)) * (w n - w (n + 1))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1), 12000 * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
            apply Finset.sum_le_sum; intro n hn
            simp only [Finset.mem_Icc] at hn
            have hws := hw_step n hn.1
            rw [abs_mul, abs_of_nonneg hws.1]
            have hE := sum_rhoCM_asymptotic hn.1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hpow : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(5 : ℝ) / 4) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            calc |S n - C2Const * (n : ℝ)| * (w n - w (n + 1))
                ≤ (6000 * (n : ℝ) ^ ((3 : ℝ) / 4)) * (2 * (n : ℝ) ^ (-(2 : ℝ))) :=
                  mul_le_mul hE hws.2 hws.1 (by positivity)
              _ = 12000 * ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ (-(2 : ℝ))) := by ring
              _ = 12000 * (n : ℝ) ^ (-(5 : ℝ) / 4) := by rw [hpow]
        _ = 12000 * ∑ n ∈ Finset.Icc 1 (N - 1), (n : ℝ) ^ (-(5 : ℝ) / 4) := by rw [← Finset.mul_sum]
        _ ≤ 12000 * 5 := mul_le_mul_of_nonneg_left (sum_inv_five_fourths_le (N - 1)) (by norm_num)
        _ = 60000 := by norm_num
    have htri := abs_add_le ((S N - C2Const * (N : ℝ)) * w N)
      (∑ n ∈ Finset.Icc 1 (N - 1), (S n - C2Const * (n : ℝ)) * (w n - w (n + 1)))
    linarith
  have hmain : (1 - Real.exp (-10)) * Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, w n := by
    have hle := sum_ge_antideriv_of_antitone (A := 1) (B := N + 1) le_rfl (by omega)
      (g := fun t => t ^ (-(1 + σ)))
      (F := fun t => -(t ^ (-σ)) / σ)
      (F' := fun t => t ^ (-(1 + σ)))
      (fun x y hx hxy _ => by push_cast at hx; exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith))
      (fun x hx _ => by
        push_cast at hx
        have hxpos : 0 < x := by linarith
        have hd := ((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hxpos.ne')).neg).div_const σ
        convert hd using 1
        have hexp : -σ - 1 = -(1 + σ) := by ring
        rw [hexp]; field_simp [hσ_pos.ne'])
      (fun _ _ _ => le_rfl)
    have hIcc_eq : Finset.Icc 1 (N + 1 - 1) = Finset.Icc 1 N := by simp
    rw [hIcc_eq] at hle
    have h1_val : -(((1 : ℕ) : ℝ) ^ (-σ)) / σ = -Real.log (z : ℝ) := by
      simp only [Nat.cast_one, Real.one_rpow, σ, one_div, div_inv_eq_mul, neg_mul, one_mul]
    have hN1_le : ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ Real.exp (-10) := by
      have hN_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ N + 1)
      have hN_pow : (N : ℝ) ^ (-σ) = Real.exp (-10) := by
        dsimp only [N, σ]
        rw [Nat.cast_pow, Real.rpow_def_of_pos (pow_pos hz_pos 10), Real.log_pow]
        congr 1; push_cast; field_simp [hlogz_pos.ne']
      exact (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < N)) hN_le (by linarith)).trans_eq hN_pow
    have hF_diff : (1 - Real.exp (-10)) * Real.log (z : ℝ) ≤
        -(((N + 1 : ℕ) : ℝ) ^ (-σ)) / σ - -(((1 : ℕ) : ℝ) ^ (-σ)) / σ := by
      rw [h1_val]
      have hdiv : -(((N + 1 : ℕ) : ℝ) ^ (-σ)) / σ = -(((N + 1 : ℕ) : ℝ) ^ (-σ)) * Real.log (z : ℝ) := by
        dsimp only [σ]; rw [one_div, div_inv_eq_mul]
      rw [hdiv]
      nlinarith
    exact hF_diff.trans hle
  have hC2_pos : 0 < C2Const := by linarith [C2Const_bounds.1]
  have h1 := mul_le_mul_of_nonneg_left hmain hC2_pos.le
  have h2 := (abs_le.mp herr_bd).1
  linarith

end FiniteEulerProductAndAbel

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Sharp Prime Lower Bound for the Weighted Comparison Sequence

We prove two elementary quantitative bounds:
1. `C2Const_mul_sieveProd_le`:
     C2Const * sieveProd z <= (5635 / 10000) / log z   for all sufficiently large z.
   This is proved via a finite Dirichlet polynomial at s = 1 + 1 / log z (cutoff N = z^10),
   comparing its Abel-summation lower bound from `sum_rhoCM_asymptotic` against its finite
   Euler product upper bound and `thetaAP_grh_bound` for q = 4, a = 1, using explicit
   elementary antiderivatives for the two Mertens integrals.
2. `compWeightRaw_sift_lower`:
     (885 / 1000) * sieveProd (sqrt X + 1) * ((4 / 3) * C2Const * X^(3/4)) <=
       sum_{n in siftSet X (sqrt X + 1)} compWeightRaw n
   for all sufficiently large X.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators


section PrimeSumEvaluation

/-- Helper: `sum_{n=5}^{B} n^(-39/32) <= 10`. -/
private lemma sum_inv_39_32_le (B : ℕ) :
    ∑ n ∈ Finset.Icc 5 B, (n : ℝ) ^ (-(39 : ℝ) / 32) ≤ 10 := by
  by_cases hB : B < 5
  · have : Finset.Icc 5 B = ∅ := by ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]; norm_num
  have hle := sum_le_antideriv_of_antitone (A := 4) (B := B) (by omega)
    (g := fun t => t ^ (-(39 : ℝ) / 32))
    (F := fun t => -(32 / 7 : ℝ) * t ^ (-(7 : ℝ) / 32))
    (F' := fun t => t ^ (-(39 : ℝ) / 32))
    (fun x y hx hxy _ => by push_cast at hx; exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num))
    (fun x hx _ => by
      push_cast at hx
      have hxpos : 0 < x := by linarith
      have hd := (Real.hasDerivAt_rpow_const (p := -(7 : ℝ) / 32) (Or.inl hxpos.ne')).const_mul (-(32 / 7 : ℝ))
      convert hd using 1
      have hexp : -(7 : ℝ) / 32 - 1 = -(39 : ℝ) / 32 := by norm_num
      rw [hexp]; ring)
    (fun _ _ _ => le_rfl)
  have hB_le : -(32 / 7 : ℝ) * (B : ℝ) ^ (-(7 : ℝ) / 32) ≤ 0 := by
    have : 0 ≤ (B : ℝ) ^ (-(7 : ℝ) / 32) := by positivity
    linarith
  have h4_le : (32 / 7 : ℝ) * ((4 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) ≤ 10 := by
    have hpow : ((4 : ℕ) : ℝ) ^ (-(7 : ℝ) / 32) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    linarith
  linarith

/-- Rewriting a prime sum `p in [A, B], p = 1 mod 4` as an Abel-summation difference of `2 * thetaAP 4 1`. -/
private lemma sum_primes_mod4_eq_theta_diff {A B : ℕ} (hA : 2 ≤ A) (_hAB : A ≤ B) (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.Icc A B).filter (fun p => Nat.Prime p ∧ p % 4 = 1), (2 : ℝ) * Real.log (p : ℝ) * f p =
      ∑ n ∈ Finset.Icc A B,
        (2 * thetaAP 4 1 (n : ℝ) - 2 * thetaAP 4 1 ((n - 1 : ℕ) : ℝ)) * f n := by
  have hstep : ∀ n ∈ Finset.Icc A B,
      thetaAP 4 1 (n : ℝ) - thetaAP 4 1 ((n - 1 : ℕ) : ℝ) =
        if Nat.Prime n ∧ n % 4 = 1 then Real.log (n : ℝ) else 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    unfold thetaAP
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.filter_insert]
    split_ifs with hcond
    · have hnot' : n ∉ (Finset.Icc 1 (n - 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 1 % 4) := by
        simp [hnot]
      rw [Finset.sum_insert hnot']; ring
    · simp
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hs := hstep n hn
  have h2 : 2 * thetaAP 4 1 (n : ℝ) - 2 * thetaAP 4 1 ((n - 1 : ℕ) : ℝ) =
      2 * (thetaAP 4 1 (n : ℝ) - thetaAP 4 1 ((n - 1 : ℕ) : ℝ)) := by ring
  rw [h2, hs]
  split_ifs <;> ring

/-- Lower bound for `sum_{5 <= p < z, p = 1 mod 4} (2 / p) * (1 - p^(-sigma))`. -/
private lemma mertens_lower_prime_sum_ge :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, 100 ≤ z →
      let σ : ℝ := 1 / Real.log (z : ℝ)
      (7965 : ℝ) / 10000 - C / Real.log (z : ℝ) ≤
        ∑ p ∈ (Finset.Icc 5 (z - 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
          (2 / (p : ℝ)) * (1 - (p : ℝ) ^ (-σ)) := by
  obtain ⟨C_th, hCth_pos, hth⟩ := thetaAP_grh_bound
  set K : ℝ := 2 * C_th * (Real.log 4 + 1)
  have hK_pos : 0 < K := by
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    positivity
  refine ⟨100 * K + 20, by positivity, fun z hz => ?_⟩
  intro σ
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hσ_pos : 0 < σ := by positivity
  let g : ℝ → ℝ := fun t => (1 - t ^ (-σ)) / (t * Real.log t)
  have hg_rewrite : ∀ p ∈ (Finset.Icc 5 (z - 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
      (2 / (p : ℝ)) * (1 - (p : ℝ) ^ (-σ)) = 2 * Real.log (p : ℝ) * g (p : ℝ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    dsimp only [g]
    field_simp [hp_pos.ne', hlogp_pos.ne']
  rw [Finset.sum_congr rfl hg_rewrite,
    sum_primes_mod4_eq_theta_diff (by omega) (by omega) (fun n => g (n : ℝ))]
  -- Monotonicity and derivative bound for g(t) on [5, z]
  have hg_pos_le : ∀ t : ℝ, 5 ≤ t → 0 ≤ g t ∧ g t ≤ σ / t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    dsimp only [g]
    have ht_neg : t ^ (-σ) = Real.exp (-(σ * Real.log t)) := by
      rw [Real.rpow_def_of_pos ht_pos]; congr 1; ring
    rw [ht_neg]
    have h1 : Real.exp (-(σ * Real.log t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 1 - Real.exp (-(σ * Real.log t)) ≤ σ * Real.log t := by
      have := Real.add_one_le_exp (-(σ * Real.log t))
      linarith
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_div_iff₀ (mul_pos ht_pos hlogt_pos) ht_pos]
      nlinarith
  have hg_anti_step : ∀ x y : ℝ, 5 ≤ x → x ≤ y → g y ≤ g x := by
    intro x y hx hxy
    have hx_pos : 0 < x := by linarith
    have hy_pos : 0 < y := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    -- Show u ↦ (1 - exp(-u)) / u is antitone on (0, infty)
    have hquot : ∀ a b : ℝ, 0 < a → a ≤ b → (1 - Real.exp (-b)) / b ≤ (1 - Real.exp (-a)) / a := by
      intro a b ha hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      have hderiv : ∀ u, a ≤ u → HasDerivAt (fun t => (1 - Real.exp (-t)) / t)
          ((Real.exp (-u) * (u + 1) - 1) / u ^ 2) u := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu
        have he : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
          (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
        have hd := ((hasDerivAt_const u (1 : ℝ)).sub he).div (hasDerivAt_id u) hu_pos.ne'
        convert hd using 1
        · ext t; simp [Pi.div_apply, Pi.sub_apply]
        · simp only [id, Pi.sub_apply]; field_simp [hu_pos.ne']; ring
      have hnp : ∀ u, a ≤ u → (Real.exp (-u) * (u + 1) - 1) / u ^ 2 ≤ 0 := by
        intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le ha hu
        apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
        have hle : u + 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-u)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        linarith
      exact antitone_on_Ici_of_deriv_nonpos hderiv hnp b hab
    have hu_le : σ * Real.log x ≤ σ * Real.log y :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos hxy) hσ_pos.le
    have hq := hquot (σ * Real.log x) (σ * Real.log y) (mul_pos hσ_pos hlogx_pos) hu_le
    have hgx : g x = σ * ((1 - Real.exp (-(σ * Real.log x))) / (σ * Real.log x)) / x := by
      dsimp only [g]
      rw [Real.rpow_def_of_pos hx_pos]
      have : Real.log x * -σ = -(σ * Real.log x) := by ring
      rw [this]; field_simp [hx_pos.ne', hlogx_pos.ne', hσ_pos.ne']
    have hgy : g y = σ * ((1 - Real.exp (-(σ * Real.log y))) / (σ * Real.log y)) / y := by
      dsimp only [g]
      rw [Real.rpow_def_of_pos hy_pos]
      have : Real.log y * -σ = -(σ * Real.log y) := by ring
      rw [this]; field_simp [hy_pos.ne', hlogy_pos.ne', hσ_pos.ne']
    rw [hgx, hgy]
    have hnn : 0 ≤ (1 - Real.exp (-(σ * Real.log y))) / (σ * Real.log y) := by
      have : Real.exp (-(σ * Real.log y)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact div_nonneg (by linarith) (by positivity)
    calc σ * ((1 - Real.exp (-(σ * Real.log y))) / (σ * Real.log y)) / y
        ≤ σ * ((1 - Real.exp (-(σ * Real.log y))) / (σ * Real.log y)) / x :=
          div_le_div_of_nonneg_left (mul_nonneg hσ_pos.le hnn) hx_pos hxy
      _ ≤ σ * ((1 - Real.exp (-(σ * Real.log x))) / (σ * Real.log x)) / x :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hσ_pos.le) hx_pos.le
  have hg_diff_le : ∀ n : ℕ, 5 ≤ n → g (n : ℝ) - g ((n + 1 : ℕ) : ℝ) ≤ 3 * σ / ((n : ℝ) ^ 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    -- 0 <= g(n) - g(n+1) = (1 - n^(-σ))/(n log n) - (1 - (n+1)^(-σ))/((n+1) log(n+1))
    -- Since (1 - t^(-σ))/log t is decreasing? Actually t^(-σ) decreases so 1 - t^(-σ) increases!
    -- Therefore (1 - n^(-σ)) <= (1 - (n+1)^(-σ)), so
    -- g(n) - g(n+1) <= (1 - n^(-σ)) * (1/(n log n) - 1/((n+1) log(n+1)))
    have hnum_le : 1 - (n : ℝ) ^ (-σ) ≤ 1 - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
      have : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)) (by linarith)
      linarith
    have hnum_le2 : 1 - (n : ℝ) ^ (-σ) ≤ σ * Real.log (n : ℝ) := by
      have h1 : (n : ℝ) ^ (-σ) = Real.exp (-(σ * Real.log (n : ℝ))) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      rw [h1]; linarith [Real.add_one_le_exp (-(σ * Real.log (n : ℝ)))]
    have hnum_nn : 0 ≤ 1 - (n : ℝ) ^ (-σ) := by
      have : (n : ℝ) ^ (-σ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      linarith
    have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        push_cast; field_simp [hn_pos.ne']; ring
      linarith
    have hden_diff : 1 / ((n : ℝ) * Real.log (n : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
        3 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
      have hprod_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlogn_pos
      have hprod1_pos : 0 < ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := mul_pos hn1_pos hlogn1_pos
      rw [div_sub_div _ _ hprod_pos.ne' hprod1_pos.ne', one_mul, mul_one,
        div_le_div_iff₀ (mul_pos hprod_pos hprod1_pos) (by positivity)]
      have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
        rw [Real.le_log_iff_exp_le hn_pos]
        have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Real.exp_one_lt_d9]
      have hnum_sub : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) ≤
          Real.log (n : ℝ) + 2 := by
        have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        have hmul : ((n : ℝ) + 1) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
            ((n : ℝ) + 1) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_step (by linarith)
        have hle2 : ((n : ℝ) + 1) * (1 / (n : ℝ)) ≤ 2 := by
          rw [mul_one_div, div_le_iff₀ hn_pos]
          have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hdiff_eq : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ) =
            Real.log (n : ℝ) + ((n : ℝ) + 1) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
          rw [hcast]; ring
        linarith
      have hlog_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
      have hstep1 : (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - (n : ℝ) * Real.log (n : ℝ)) *
          ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤ (Real.log (n : ℝ) + 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hnum_sub (by positivity)
      have hstep2 : (Real.log (n : ℝ) + 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
          3 * ((n : ℝ) * Real.log (n : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
        have h3 : Real.log (n : ℝ) + 2 ≤ 3 * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log (n : ℝ) := by
          have hrat : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
            rw [one_le_div hn_pos]; exact_mod_cast (by omega : n ≤ n + 1)
          nlinarith
        have h4 : (Real.log (n : ℝ) + 2) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) ≤
            (3 * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
        have h5 : (3 * (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log (n : ℝ)) * ((n : ℝ) ^ 2 * Real.log (n : ℝ)) =
            3 * ((n : ℝ) * Real.log (n : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
          field_simp [hn_pos.ne']
        have h6 : 3 * ((n : ℝ) * Real.log (n : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤
            3 * ((n : ℝ) * Real.log (n : ℝ) * (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hlog_ge hn1_pos.le
        linarith
      linarith
    calc g (n : ℝ) - g ((n + 1 : ℕ) : ℝ)
        ≤ (1 - (n : ℝ) ^ (-σ)) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
            1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) := by
          dsimp only [g]
          have h1 : (1 - (n : ℝ) ^ (-σ)) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤
              (1 - ((n + 1 : ℕ) : ℝ) ^ (-σ)) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
          have heq : (1 - (n : ℝ) ^ (-σ)) * (1 / ((n : ℝ) * Real.log (n : ℝ)) -
              1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ))) =
              (1 - (n : ℝ) ^ (-σ)) / ((n : ℝ) * Real.log (n : ℝ)) -
              (1 - (n : ℝ) ^ (-σ)) / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by ring
          linarith
      _ ≤ (σ * Real.log (n : ℝ)) * (3 / ((n : ℝ) ^ 2 * Real.log (n : ℝ))) := by
          have hdiff_nn : 0 ≤ 1 / ((n : ℝ) * Real.log (n : ℝ)) -
              1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := by
            have hle : (n : ℝ) * Real.log (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
              mul_le_mul (by exact_mod_cast (by omega : n ≤ n + 1))
                (Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)))
                hlogn_pos.le hn1_pos.le
            have := one_div_le_one_div_of_le (mul_pos hn_pos hlogn_pos) hle
            linarith
          exact mul_le_mul hnum_le2 hden_diff hdiff_nn (by positivity)
      _ = 3 * σ / ((n : ℝ) ^ 2) := by field_simp [hlogn_pos.ne', hn_pos.ne']
  -- Apply Abel summation against E(n) = 2 * thetaAP 4 1 n - n
  let E : ℕ → ℝ := fun n => 2 * thetaAP 4 1 (n : ℝ) - (n : ℝ)
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ K * (n : ℝ) ^ ((25 : ℝ) / 32) := by
    intro n hn
    have h := hth 4 1 (by omega) (by decide) (n : ℝ) (by exact_mod_cast hn)
    have htot : (Nat.totient 4 : ℝ) = 2 := by rw [show Nat.totient 4 = 2 by decide]; norm_num
    rw [htot] at h
    have hE_eq : E n = 2 * (thetaAP 4 1 (n : ℝ) - (n : ℝ) / 2) := by dsimp only [E]; ring
    rw [hE_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [K]; linarith
  have hsplit :
      ∑ n ∈ Finset.Icc 5 (z - 1),
        (2 * thetaAP 4 1 (n : ℝ) - 2 * thetaAP 4 1 ((n - 1 : ℕ) : ℝ)) * g (n : ℝ) =
      (∑ n ∈ Finset.Icc 5 (z - 1), g (n : ℝ)) +
        ∑ n ∈ Finset.Icc 5 (z - 1), (E n - E (n - 1)) * g (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    simp only [Finset.mem_Icc] at hn
    dsimp only [E]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  rw [hsplit]
  -- Bound error sum via Abel summation
  have herr : |∑ n ∈ Finset.Icc 5 (z - 1), (E n - E (n - 1)) * g (n : ℝ)| ≤ 100 * K * σ := by
    rw [abel_sum_Icc (A := 5) (B := z - 1) (by omega) (by omega) E (fun n => g (n : ℝ))]
    have h1 : |E (z - 1) * g ((z - 1 : ℕ) : ℝ)| ≤ K * σ := by
      rw [abs_mul, abs_of_nonneg (hg_pos_le _ (by exact_mod_cast (by omega : 5 ≤ z - 1))).1]
      have hEz := hE_bd (z - 1) (by omega)
      have hgz := (hg_pos_le ((z - 1 : ℕ) : ℝ) (by exact_mod_cast (by omega : 5 ≤ z - 1))).2
      have hpow : ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) / ((z - 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < z - 1))]
        calc ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) ≤ ((z - 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z - 1)) (by norm_num)
          _ = ((z - 1 : ℕ) : ℝ) := Real.rpow_one _
      calc |E (z - 1)| * g ((z - 1 : ℕ) : ℝ)
          ≤ (K * ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32)) * (σ / ((z - 1 : ℕ) : ℝ)) :=
            mul_le_mul hEz hgz (hg_pos_le _ (by exact_mod_cast (by omega : 5 ≤ z - 1))).1 (by positivity)
        _ = K * σ * (((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) / ((z - 1 : ℕ) : ℝ)) := by ring
        _ ≤ K * σ * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = K * σ := mul_one _
    have h2 : |E (5 - 1) * g ((5 : ℕ) : ℝ)| ≤ K * σ := by
      rw [abs_mul, abs_of_nonneg (hg_pos_le _ (by norm_num)).1]
      have hE4 := hE_bd 4 (by omega)
      have hg5 := (hg_pos_le 5 (by norm_num)).2
      have hpow : ((4 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) / 5 ≤ 1 := by
        have h4 : ((4 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) ≤ 4 := by
          calc ((4 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) ≤ ((4 : ℕ) : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := by norm_num
        linarith
      calc |E 4| * g 5
          ≤ (K * ((4 : ℕ) : ℝ) ^ ((25 : ℝ) / 32)) * (σ / 5) :=
            mul_le_mul hE4 hg5 (hg_pos_le 5 (by norm_num)).1 (by positivity)
        _ = K * σ * (((4 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) / 5) := by ring
        _ ≤ K * σ * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = K * σ := mul_one _
    have h3 : |∑ n ∈ Finset.Icc 5 (z - 1 - 1), E n * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ))| ≤ 30 * K * σ := by
      calc |∑ n ∈ Finset.Icc 5 (z - 1 - 1), E n * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ))|
          ≤ ∑ n ∈ Finset.Icc 5 (z - 1 - 1), |E n * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc 5 (z - 1 - 1), 3 * K * σ * (n : ℝ) ^ (-(39 : ℝ) / 32) := by
            apply Finset.sum_le_sum; intro n hn
            simp only [Finset.mem_Icc] at hn
            have hdiff_nn : 0 ≤ g (n : ℝ) - g ((n + 1 : ℕ) : ℝ) := by
              have := hg_anti_step (n : ℝ) ((n + 1 : ℕ) : ℝ) (by exact_mod_cast hn.1)
                (by exact_mod_cast (by omega : n ≤ n + 1))
              linarith
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            have hEn := hE_bd n (by omega)
            have hdg := hg_diff_le n hn.1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hpow : (n : ℝ) ^ ((25 : ℝ) / 32) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(39 : ℝ) / 32) := by
              rw [div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
                ← Real.rpow_add hn_pos]; norm_num
            calc |E n| * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ))
                ≤ (K * (n : ℝ) ^ ((25 : ℝ) / 32)) * (3 * σ / (n : ℝ) ^ 2) :=
                  mul_le_mul hEn hdg hdiff_nn (by positivity)
              _ = 3 * K * σ * ((n : ℝ) ^ ((25 : ℝ) / 32) / (n : ℝ) ^ 2) := by ring
              _ = 3 * K * σ * (n : ℝ) ^ (-(39 : ℝ) / 32) := by rw [hpow]
        _ = 3 * K * σ * ∑ n ∈ Finset.Icc 5 (z - 1 - 1), (n : ℝ) ^ (-(39 : ℝ) / 32) := by
            rw [← Finset.mul_sum]
        _ ≤ 3 * K * σ * 10 := mul_le_mul_of_nonneg_left (sum_inv_39_32_le _) (by positivity)
        _ = 30 * K * σ := by ring
    have htri1 := abs_add_le (E (z - 1) * g ((z - 1 : ℕ) : ℝ) - E (5 - 1) * g 5)
      (∑ n ∈ Finset.Icc 5 (z - 1 - 1), E n * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ)))
    have htri2 := abs_sub (E (z - 1) * g ((z - 1 : ℕ) : ℝ)) (E (5 - 1) * g 5)
    have hKσ : 0 ≤ K * σ := by positivity
    simp only [Nat.cast_ofNat] at h2 ⊢
    linarith
  -- Main term via elementary antiderivative phi1 (σ * log t)
  have hmain : (7965 : ℝ) / 10000 - 20 * σ ≤ ∑ n ∈ Finset.Icc 5 (z - 1), g (n : ℝ) := by
    let F : ℝ → ℝ := fun t => phi1 (σ * Real.log t)
    let F' : ℝ → ℝ := fun t =>
      (1 - (σ * Real.log t) / 2 + (σ * Real.log t) ^ 2 / 6 - (σ * Real.log t) ^ 3 / 24 +
        (σ * Real.log t) ^ 4 / 120 - (σ * Real.log t) ^ 5 / 720) * (σ / t)
    have hle := sum_ge_antideriv_of_antitone (A := 5) (B := z) (by omega) (by omega)
      (g := g) (F := F) (F' := F')
      (fun x y hx hxy _ => by push_cast at hx; exact hg_anti_step x y hx hxy)
      (fun x hx _ => by
        push_cast at hx
        have hxpos : 0 < x := by linarith
        have hu : HasDerivAt (fun t => σ * Real.log t) (σ * x⁻¹) x :=
          (Real.hasDerivAt_log hxpos.ne').const_mul σ
        have hc := (hasDerivAt_phi1 (σ * Real.log x)).comp x hu
        convert hc using 1
        · rfl
        · dsimp only [F']; ring)
      (fun x hx _ => by
        push_cast at hx
        have hxpos : 0 < x := by linarith
        have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
        set u : ℝ := σ * Real.log x
        have hu_pos : 0 < u := mul_pos hσ_pos hlogx_pos
        have hpoly := one_sub_exp_neg_ge_poly6 hu_pos.le
        have hdiv : 1 - u / 2 + u ^ 2 / 6 - u ^ 3 / 24 + u ^ 4 / 120 - u ^ 5 / 720 ≤
            (1 - Real.exp (-u)) / u := by
          rw [le_div_iff₀ hu_pos]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hdiv (div_nonneg hσ_pos.le hxpos.le)
        have hrhs : (1 - Real.exp (-u)) / u * (σ / x) = g x := by
          dsimp only [g, u]
          rw [Real.rpow_def_of_pos hxpos]
          have : Real.log x * -σ = -(σ * Real.log x) := by ring
          rw [this]; field_simp [hxpos.ne', hlogx_pos.ne', hσ_pos.ne']
        exact hmul.trans_eq hrhs)
    have hFz : F (z : ℝ) = phi1 1 := by
      dsimp only [F, σ]; rw [one_div_mul_cancel hlogz_pos.ne']
    have hF5 : F (5 : ℝ) ≤ 20 * σ := by
      dsimp only [F]
      have hlog5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
      have hlog5_le : Real.log (5 : ℝ) ≤ 20 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
      have hu1 : σ * Real.log (5 : ℝ) ≤ 1 := by
        dsimp only [σ]; rw [one_div_mul_eq_div, div_le_one hlogz_pos]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 5 ≤ z))
      have h1 := phi1_le_of_nonneg (mul_nonneg hσ_pos.le hlog5_pos.le) hu1
      nlinarith
    have hphi1 := phi1_one_ge
    simp only [Nat.cast_ofNat] at hle
    linarith
  have herr_lo := (abs_le.mp herr).1
  have hcomb : (100 * K + 20) / Real.log (z : ℝ) = 100 * K * σ + 20 * σ := by
    dsimp only [σ]; ring
  linarith

/-- Upper bound for `sum_{z <= p <= z^10, p = 1 mod 4} 2 / p^(1+sigma)`. -/
private lemma mertens_upper_prime_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, 100 ≤ z →
      let σ : ℝ := 1 / Real.log (z : ℝ)
      let N : ℕ := z ^ 10
      ∑ p ∈ (Finset.Icc z N).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
          2 / (p : ℝ) ^ (1 + σ) ≤
        (2208 : ℝ) / 10000 + C / Real.log (z : ℝ) := by
  obtain ⟨C_th, hCth_pos, hth⟩ := thetaAP_grh_bound
  set K : ℝ := 2 * C_th * (Real.log 4 + 1)
  have hK_pos : 0 < K := by
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    positivity
  refine ⟨100 * K + 10, by positivity, fun z hz => ?_⟩
  intro σ N
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hσ_pos : 0 < σ := by positivity
  have hz_le_N : z ≤ N := by
    dsimp only [N]; exact Nat.le_self_pow (by norm_num : 10 ≠ 0) z
  let g : ℝ → ℝ := fun t => 1 / (t ^ (1 + σ) * Real.log t)
  have hg_rewrite : ∀ p ∈ (Finset.Icc z N).filter (fun p => Nat.Prime p ∧ p % 4 = 1),
      2 / (p : ℝ) ^ (1 + σ) = 2 * Real.log (p : ℝ) * g (p : ℝ) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    dsimp only [g]
    field_simp [hp_pos.ne', hlogp_pos.ne']
  rw [Finset.sum_congr rfl hg_rewrite,
    sum_primes_mod4_eq_theta_diff (by omega) hz_le_N (fun n => g (n : ℝ))]
  have hg_anti : ∀ x y : ℝ, (z : ℝ) ≤ x → x ≤ y → g y ≤ g x := by
    intro x y hx hxy
    have hx_pos : 0 < x := lt_of_lt_of_le hz_pos hx
    have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [show (100 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz])
    dsimp only [g]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (Real.rpow_le_rpow hx_pos.le hxy (by linarith))
      (Real.log_le_log hx_pos hxy) hlogx_pos.le (by positivity)
  have hg_pos_le : ∀ t : ℝ, (z : ℝ) ≤ t → 0 ≤ g t ∧ g t ≤ 1 / (t * Real.log (z : ℝ)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hz_pos ht
    have hlogt_ge : Real.log (z : ℝ) ≤ Real.log t := Real.log_le_log hz_pos ht
    have ht_pow : t ≤ t ^ (1 + σ) := by
      calc t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
        _ ≤ t ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le (by linarith [show (100 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz]) (by linarith)
    have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le hlogz_pos hlogt_ge
    dsimp only [g]
    constructor
    · positivity
    · exact one_div_le_one_div_of_le (mul_pos ht_pos hlogz_pos)
        (mul_le_mul ht_pow hlogt_ge hlogz_pos.le (by positivity))
  have hg_diff_le : ∀ n : ℕ, z ≤ n → g (n : ℝ) - g ((n + 1 : ℕ) : ℝ) ≤
      4 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n < n + 1)
    have hstep1 : g (n : ℝ) - g ((n + 1 : ℕ) : ℝ) ≤
        (1 / Real.log (n : ℝ)) * ((n : ℝ) ^ (-(1 + σ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ))) +
        ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      dsimp only [g]
      have h1 : 1 / ((n : ℝ) ^ (1 + σ) * Real.log (n : ℝ)) =
          (1 / Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 + σ)) := by
        rw [Real.rpow_neg hn_pos.le]; field_simp
      have h2 : 1 / (((n + 1 : ℕ) : ℝ) ^ (1 + σ) * Real.log ((n + 1 : ℕ) : ℝ)) =
          (1 / Real.log ((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) := by
        rw [Real.rpow_neg (by positivity)]; field_simp
      rw [h1, h2]; ring_nf; exact le_rfl
    have hpow_diff : (n : ℝ) ^ (-(1 + σ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ 2 / ((n : ℝ) ^ 2) := by
      have hσ_le1 : σ ≤ 1 := by
        dsimp only [σ]; rw [div_le_one hlogz_pos, Real.le_log_iff_exp_le hz_pos]
        have : (10 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 10 ≤ z)
        linarith [Real.exp_one_lt_d9]
      have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 + σ))) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
        fun y hy => (Real.hasDerivAt_rpow_const (p := -(1 + σ)) (Or.inl (lt_of_lt_of_le hn_pos hy.1).ne')).continuousAt.continuousWithinAt
      have hdiff_r : ∀ y ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
          HasDerivAt (fun t : ℝ => t ^ (-(1 + σ))) ((-(1 + σ)) * y ^ (-(1 + σ) - 1)) y :=
        fun y hy => Real.hasDerivAt_rpow_const (p := -(1 + σ)) (Or.inl (lt_trans hn_pos hy.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hdiff_r
      have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      have heq : (n : ℝ) ^ (-(1 + σ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) = (1 + σ) * c ^ (-(1 + σ) - 1) := by
        rw [hsub1, div_one] at hslope; linarith
      rw [heq]
      have hpow1 : c ^ (-(1 + σ) - 1) ≤ (n : ℝ) ^ (-(2 : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos hn_pos hc.1.le (by linarith)).trans
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
      have hpow2 : (n : ℝ) ^ (-(2 : ℝ)) = 1 / (n : ℝ) ^ 2 := by
        rw [Real.rpow_neg hn_pos.le, one_div]; norm_cast
      rw [hpow2] at hpow1
      have hc_pos : 0 < c := lt_trans hn_pos hc.1
      have hmul : (1 + σ) * c ^ (-(1 + σ) - 1) ≤ 2 * (1 / (n : ℝ) ^ 2) :=
        mul_le_mul (by linarith) hpow1 (by positivity) (by norm_num)
      have hring : 2 * (1 / (n : ℝ) ^ 2) = 2 / (n : ℝ) ^ 2 := by ring
      linarith
    have hlog_diff : 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) ≤
        1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
      have hlogn1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
      rw [div_sub_div _ _ hlogn_pos.ne' hlogn1_pos.ne', one_mul, mul_one,
        div_le_div_iff₀ (mul_pos hlogn_pos hlogn1_pos) (by positivity)]
      have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
          push_cast; field_simp [hn_pos.ne']; ring
        linarith
      have hle : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
      calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)
          ≤ (1 / (n : ℝ)) * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = Real.log (n : ℝ) * Real.log (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hle hlogn_pos.le
        _ = 1 * (Real.log (n : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) := (one_mul _).symm
    have hlogn_ge : Real.log (z : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hz_pos (by exact_mod_cast hn)
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le hn_pos]
      have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 ≤ n)
      linarith [Real.exp_one_lt_d9]
    have ht1 : (1 / Real.log (n : ℝ)) * ((n : ℝ) ^ (-(1 + σ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ))) ≤
        2 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) := by
      calc (1 / Real.log (n : ℝ)) * ((n : ℝ) ^ (-(1 + σ)) - ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)))
          ≤ (1 / Real.log (z : ℝ)) * (2 / (n : ℝ) ^ 2) :=
            mul_le_mul (one_div_le_one_div_of_le hlogz_pos hlogn_ge) hpow_diff
              (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)) (by linarith)))
              (by positivity)
        _ = 2 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) := by ring
    have ht2 : ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        1 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) := by
      have hpow_le : ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ 1 / (n : ℝ) := by
        have h1 : ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)) (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
        rwa [Real.rpow_neg_one, ← one_div] at h1
      have hlog_sq : Real.log (z : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
      calc ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))
          ≤ (1 / (n : ℝ)) * (1 / ((n : ℝ) * (Real.log (n : ℝ)) ^ 2)) :=
            mul_le_mul hpow_le hlog_diff
              (sub_nonneg.mpr (one_div_le_one_div_of_le hlogn_pos
                (Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)))))
              (by positivity)
        _ = 1 / ((n : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by ring
        _ ≤ 1 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlog_sq (by positivity))
    have hnn : 0 ≤ 1 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) := by positivity
    have hadd : 2 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) + 1 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) +
        1 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) = 4 / ((n : ℝ) ^ 2 * Real.log (z : ℝ)) := by ring
    linarith
  let E : ℕ → ℝ := fun n => 2 * thetaAP 4 1 (n : ℝ) - (n : ℝ)
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ K * (n : ℝ) ^ ((25 : ℝ) / 32) := by
    intro n hn
    have h := hth 4 1 (by omega) (by decide) (n : ℝ) (by exact_mod_cast hn)
    have htot : (Nat.totient 4 : ℝ) = 2 := by rw [show Nat.totient 4 = 2 by decide]; norm_num
    rw [htot] at h
    have hE_eq : E n = 2 * (thetaAP 4 1 (n : ℝ) - (n : ℝ) / 2) := by dsimp only [E]; ring
    rw [hE_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [K]; linarith
  have hsplit :
      ∑ n ∈ Finset.Icc z N,
        (2 * thetaAP 4 1 (n : ℝ) - 2 * thetaAP 4 1 ((n - 1 : ℕ) : ℝ)) * g (n : ℝ) =
      (∑ n ∈ Finset.Icc z N, g (n : ℝ)) +
        ∑ n ∈ Finset.Icc z N, (E n - E (n - 1)) * g (n : ℝ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    simp only [Finset.mem_Icc] at hn
    dsimp only [E]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  rw [hsplit]
  have herr : |∑ n ∈ Finset.Icc z N, (E n - E (n - 1)) * g (n : ℝ)| ≤ 100 * K / Real.log (z : ℝ) := by
    rw [abel_sum_Icc (A := z) (B := N) hz_le_N (by omega) E (fun n => g (n : ℝ))]
    have h1 : |E N * g (N : ℝ)| ≤ K / Real.log (z : ℝ) := by
      rw [abs_mul, abs_of_nonneg (hg_pos_le _ (by exact_mod_cast hz_le_N)).1]
      have hEN := hE_bd N (by omega)
      have hgN := (hg_pos_le (N : ℝ) (by exact_mod_cast hz_le_N)).2
      have hpow : (N : ℝ) ^ ((25 : ℝ) / 32) / (N : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < N))]
        calc (N : ℝ) ^ ((25 : ℝ) / 32) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      calc |E N| * g (N : ℝ)
          ≤ (K * (N : ℝ) ^ ((25 : ℝ) / 32)) * (1 / ((N : ℝ) * Real.log (z : ℝ))) :=
            mul_le_mul hEN hgN (hg_pos_le _ (by exact_mod_cast hz_le_N)).1 (by positivity)
        _ = (K / Real.log (z : ℝ)) * ((N : ℝ) ^ ((25 : ℝ) / 32) / (N : ℝ)) := by ring
        _ ≤ (K / Real.log (z : ℝ)) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = K / Real.log (z : ℝ) := mul_one _
    have h2 : |E (z - 1) * g (z : ℝ)| ≤ K / Real.log (z : ℝ) := by
      rw [abs_mul, abs_of_nonneg (hg_pos_le _ le_rfl).1]
      have hEz := hE_bd (z - 1) (by omega)
      have hgz := (hg_pos_le (z : ℝ) le_rfl).2
      have hpow : ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) / (z : ℝ) ≤ 1 := by
        rw [div_le_one hz_pos]
        calc ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) ≤ ((z - 1 : ℕ) : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ z - 1)) (by norm_num)
          _ = ((z - 1 : ℕ) : ℝ) := Real.rpow_one _
          _ ≤ (z : ℝ) := by exact_mod_cast (by omega : z - 1 ≤ z)
      calc |E (z - 1)| * g (z : ℝ)
          ≤ (K * ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32)) * (1 / ((z : ℝ) * Real.log (z : ℝ))) :=
            mul_le_mul hEz hgz (hg_pos_le _ le_rfl).1 (by positivity)
        _ = (K / Real.log (z : ℝ)) * (((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) / (z : ℝ)) := by ring
        _ ≤ (K / Real.log (z : ℝ)) * 1 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = K / Real.log (z : ℝ) := mul_one _
    have h3 : |∑ n ∈ Finset.Icc z (N - 1), E n * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ))| ≤
        40 * K / Real.log (z : ℝ) := by
      calc |∑ n ∈ Finset.Icc z (N - 1), E n * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ))|
          ≤ ∑ n ∈ Finset.Icc z (N - 1), |E n * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc z (N - 1), (4 * K / Real.log (z : ℝ)) * (n : ℝ) ^ (-(39 : ℝ) / 32) := by
            apply Finset.sum_le_sum; intro n hn
            simp only [Finset.mem_Icc] at hn
            have hdiff_nn : 0 ≤ g (n : ℝ) - g ((n + 1 : ℕ) : ℝ) := by
              have := hg_anti (n : ℝ) ((n + 1 : ℕ) : ℝ) (by exact_mod_cast hn.1)
                (by exact_mod_cast (by omega : n ≤ n + 1))
              linarith
            rw [abs_mul, abs_of_nonneg hdiff_nn]
            have hEn := hE_bd n (by omega)
            have hdg := hg_diff_le n hn.1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hpow : (n : ℝ) ^ ((25 : ℝ) / 32) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(39 : ℝ) / 32) := by
              rw [div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
                ← Real.rpow_add hn_pos]; norm_num
            calc |E n| * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ))
                ≤ (K * (n : ℝ) ^ ((25 : ℝ) / 32)) * (4 / ((n : ℝ) ^ 2 * Real.log (z : ℝ))) :=
                  mul_le_mul hEn hdg hdiff_nn (by positivity)
              _ = (4 * K / Real.log (z : ℝ)) * ((n : ℝ) ^ ((25 : ℝ) / 32) / (n : ℝ) ^ 2) := by ring
              _ = (4 * K / Real.log (z : ℝ)) * (n : ℝ) ^ (-(39 : ℝ) / 32) := by rw [hpow]
        _ = (4 * K / Real.log (z : ℝ)) * ∑ n ∈ Finset.Icc z (N - 1), (n : ℝ) ^ (-(39 : ℝ) / 32) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 * K / Real.log (z : ℝ)) * ∑ n ∈ Finset.Icc 5 (N - 1), (n : ℝ) ^ (-(39 : ℝ) / 32) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
            · intro _ _ _; positivity
        _ ≤ (4 * K / Real.log (z : ℝ)) * 10 :=
            mul_le_mul_of_nonneg_left (sum_inv_39_32_le _) (by positivity)
        _ = 40 * K / Real.log (z : ℝ) := by ring
    have htri1 := abs_add_le (E N * g (N : ℝ) - E (z - 1) * g (z : ℝ))
      (∑ n ∈ Finset.Icc z (N - 1), E n * (g (n : ℝ) - g ((n + 1 : ℕ) : ℝ)))
    have htri2 := abs_sub (E N * g (N : ℝ)) (E (z - 1) * g (z : ℝ))
    have hK_nn : 0 ≤ K / Real.log (z : ℝ) := by positivity
    have h40 : 40 * K / Real.log (z : ℝ) = 40 * (K / Real.log (z : ℝ)) := by ring
    have h100 : 100 * K / Real.log (z : ℝ) = 100 * (K / Real.log (z : ℝ)) := by ring
    linarith
  -- Main term: split off n = z and bound sum_{z+1}^N g(n) via psi2 (σ * log t)
  have hmain : ∑ n ∈ Finset.Icc z N, g (n : ℝ) ≤ (2208 : ℝ) / 10000 + 10 / Real.log (z : ℝ) := by
    have hIcc : Finset.Icc z N = insert z (Finset.Icc (z + 1) N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : z ∉ Finset.Icc (z + 1) N := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hgz : g (z : ℝ) ≤ 10 / Real.log (z : ℝ) := by
      have h1 := (hg_pos_le (z : ℝ) le_rfl).2
      have h2 : 1 / ((z : ℝ) * Real.log (z : ℝ)) ≤ 10 / Real.log (z : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hz_pos hlogz_pos) hlogz_pos]
        have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
        nlinarith
      linarith
    have htail : ∑ n ∈ Finset.Icc (z + 1) N, g (n : ℝ) ≤ (2208 : ℝ) / 10000 := by
      let F : ℝ → ℝ := fun t => psi2 (σ * Real.log t)
      let F' : ℝ → ℝ := fun t =>
        (Real.exp (-(σ * Real.log t)) * ((σ * Real.log t) ^ 3 + 6 * (σ * Real.log t) ^ 2 +
          11 * (σ * Real.log t) + 7) / ((σ * Real.log t) ^ 2 + 3 * (σ * Real.log t) + 1) ^ 2) *
          (σ / t)
      have hle := sum_le_antideriv_of_antitone (A := z) (B := N) hz_le_N
        (g := g) (F := F) (F' := F')
        (fun x y hx hxy _ => hg_anti x y hx hxy)
        (fun x hx _ => by
          have hxpos : 0 < x := lt_of_lt_of_le hz_pos hx
          have hu_ge1 : 1 ≤ σ * Real.log x := by
            dsimp only [σ]; rw [one_div_mul_eq_div, one_le_div hlogz_pos]
            exact Real.log_le_log hz_pos hx
          have hu : HasDerivAt (fun t => σ * Real.log t) (σ * x⁻¹) x :=
            (Real.hasDerivAt_log hxpos.ne').const_mul σ
          have hc := (hasDerivAt_psi2 hu_ge1).comp x hu
          convert hc using 1
          · rfl
          · dsimp only [F']; ring)
        (fun x hx _ => by
          have hxpos : 0 < x := lt_of_lt_of_le hz_pos hx
          have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le hlogz_pos (Real.log_le_log hz_pos hx)
          set u : ℝ := σ * Real.log x
          have hu_ge1 : 1 ≤ u := by
            dsimp only [u, σ]; rw [one_div_mul_eq_div, one_le_div hlogz_pos]
            exact Real.log_le_log hz_pos hx
          have hmul := mul_le_mul_of_nonneg_right (psi2_deriv_ge hu_ge1) (div_nonneg hσ_pos.le hxpos.le)
          have hlhs : Real.exp (-u) / u * (σ / x) = g x := by
            dsimp only [g, u]
            rw [Real.rpow_add hxpos, Real.rpow_one, Real.rpow_def_of_pos hxpos]
            have h1 : Real.exp (-(σ * Real.log x)) = (Real.exp (Real.log x * σ))⁻¹ := by
              rw [← Real.exp_neg]; congr 1; ring
            rw [h1]; field_simp [hxpos.ne', hlogx_pos.ne', hσ_pos.ne', (Real.exp_pos _).ne']
          exact hlhs.symm.trans_le hmul)
      have hFz : F (z : ℝ) = psi2 1 := by
        dsimp only [F, σ]; rw [one_div_mul_cancel hlogz_pos.ne']
      have hFN : F (N : ℝ) < 0 := by
        dsimp only [F]
        apply psi2_neg_of_pos
        exact mul_pos hσ_pos (lt_of_lt_of_le hlogz_pos (Real.log_le_log hz_pos (by exact_mod_cast hz_le_N)))
      linarith [neg_psi2_one_le]
    linarith
  have herr_hi := (abs_le.mp herr).2
  have hcomb : (100 * K + 10) / Real.log (z : ℝ) = 100 * K / Real.log (z : ℝ) + 10 / Real.log (z : ℝ) := by ring
  linarith

end PrimeSumEvaluation

section MainBounds

/-- Sharp Mertens-type upper bound on `C2Const * sieveProd z` for all sufficiently large `z`. -/
theorem C2Const_mul_sieveProd_le :
    ∃ Z₀ : ℕ, 100 ≤ Z₀ ∧ ∀ z : ℕ, Z₀ ≤ z →
      C2Const * sieveProd z ≤ ((5635 : ℝ) / 10000) / Real.log (z : ℝ) := by
  obtain ⟨C₁, hC1_pos, hlo⟩ := mertens_lower_prime_sum_ge
  obtain ⟨C₂, hC2_pos, hhi⟩ := mertens_upper_prime_sum_le
  set C_tot : ℝ := C₁ + C₂ + 16
  have hCtot_pos : 0 < C_tot := by positivity
  -- Need:
  --   (1) C_tot / log z <= 1 / 1000   (so exp(-0.5757 + C_tot / log z) <= exp(-0.5747) < 0.5629)
  --   (2) 100000 <= (1 / 10000) * C2Const * log z   (so F_N >= 0.9998 * C2Const * log z)
  set M : ℝ := max (1000 * C_tot) (1000000000 / C2Const)
  set Z₀ : ℕ := max 100 (Nat.ceil (Real.exp M) + 1)
  refine ⟨Z₀, le_max_left _ _, fun z hz => ?_⟩
  have hz100 : 100 ≤ z := le_trans (le_max_left _ _) hz
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlogz_geM : M ≤ Real.log (z : ℝ) := by
    rw [Real.le_log_iff_exp_le hz_pos]
    have h1 : Nat.ceil (Real.exp M) ≤ z := by
      have := le_trans (le_max_right 100 (Nat.ceil (Real.exp M) + 1)) hz; omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hCtot_le : C_tot / Real.log (z : ℝ) ≤ (1 : ℝ) / 1000 := by
    rw [div_le_iff₀ hlogz_pos]
    have h1 : 1000 * C_tot ≤ Real.log (z : ℝ) := (le_max_left _ _).trans hlogz_geM
    linarith
  have hC2_pos : 0 < C2Const := by linarith [C2Const_bounds.1]
  have h100k_le : (100000 : ℝ) ≤ ((1 : ℝ) / 10000) * C2Const * Real.log (z : ℝ) := by
    have h1 : 1000000000 / C2Const ≤ Real.log (z : ℝ) := (le_max_right _ _).trans hlogz_geM
    rw [div_le_iff₀ hC2_pos] at h1
    linarith
  set σ : ℝ := 1 / Real.log (z : ℝ)
  set N : ℕ := z ^ 10
  have hσ_pos : 0 < σ := by positivity
  have hN_ge1 : 1 ≤ N := one_le_pow₀ (by omega : 1 ≤ z)
  have hz_le_N : z ≤ N := Nat.le_self_pow (by norm_num : 10 ≠ 0) z
  set FN : ℝ := ∑ n ∈ Finset.Icc 1 N, (rhoCM n : ℝ) / (n : ℝ) ^ (1 + σ)
  have hFN_lo : ((9998 : ℝ) / 10000) * C2Const * Real.log (z : ℝ) ≤ FN := by
    have h1 := finite_dirichlet_rhoCM_lower hz100
    have hexp10 : Real.exp (-10) ≤ (1 : ℝ) / 10000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 10) (by norm_num)]
      have h10 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h10]
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) he 10
      have hnum : (10000 : ℝ) ≤ (2.7 : ℝ) ^ 10 := by norm_num
      linarith
    have h2 : ((9999 : ℝ) / 10000) * C2Const * Real.log (z : ℝ) ≤
        C2Const * (1 - Real.exp (-10)) * Real.log (z : ℝ) := by
      have : (9999 : ℝ) / 10000 ≤ 1 - Real.exp (-10) := by linarith
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hC2_pos.le) hlogz_pos.le
      linarith
    linarith
  have hFN_pos : 0 < FN := by
    have : 0 < ((9998 : ℝ) / 10000) * C2Const * Real.log (z : ℝ) := by positivity
    linarith
  -- Upper bound log(FN * sieveProd z) via Euler product
  have hlog_prod : Real.log (FN * sieveProd z) ≤ -(5747 : ℝ) / 10000 := by
    set P := (Finset.Icc 5 N).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    set P1 := (Finset.Icc 5 (z - 1)).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    set P2 := (Finset.Icc z N).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
    have hP_union : P = P1 ∪ P2 := by
      ext p; simp only [P, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hlt : p < z
        · exact Or.inl ⟨⟨h1, by omega⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hP_disj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [P1, P2, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2; omega
    have hsieve_eq : sieveProd z = ∏ p ∈ P1, (1 - 2 / (p : ℝ)) := by
      unfold sieveProd
      have hsub : P1 ⊆ oddPrimesLt z := by
        intro p hp; simp only [P1, oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨by omega, hp.1.2⟩, hp.2.1⟩
      symm
      rw [← Finset.prod_subset hsub]
      · apply Finset.prod_congr rfl; intro p hp
        simp only [P1, Finset.mem_filter] at hp
        rw [rho_prime_eq_two hp.2.1 hp.2.2]; norm_num
      · intro p hp hnot
        simp only [oddPrimesLt, Finset.mem_filter, Finset.mem_Icc] at hp
        simp only [P1, Finset.mem_filter, Finset.mem_Icc] at hnot
        have hmod : p % 4 ≠ 1 := by
          intro hm; apply hnot
          have hp2 : 2 ≤ p := hp.2.two_le
          have hp5 : 5 ≤ p := by omega
          exact ⟨⟨hp5, hp.1.2⟩, hp.2, hm⟩
        have hmod3 : p % 4 = 3 := by
          have := hp.2.eq_two_or_odd; omega
        have hrho0 : rho p = 0 := rho_prime_eq_zero hp.2 hmod3
        simp [hrho0]
    have hEP := finite_dirichlet_rhoCM_le_euler_prod hN_ge1 hσ_pos
    have hprod_pos : ∀ p ∈ P, 0 < 1 - 2 / (p : ℝ) ^ (1 + σ) := by
      intro p hp; simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
      have hp_pow : (5 : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
        calc (5 : ℝ) ≤ (p : ℝ) := hp5
          _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hdiv : 2 / (p : ℝ) ^ (1 + σ) ≤ 2 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hprod1_pos : ∀ p ∈ P1, 0 < 1 - 2 / (p : ℝ) := by
      intro p hp; simp only [P1, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
      have hdiv : 2 / (p : ℝ) ≤ 2 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hlog_le : Real.log (FN * sieveProd z) ≤
        (∑ p ∈ P1, (Real.log (1 - 2 / (p : ℝ)) - Real.log (1 - 2 / (p : ℝ) ^ (1 + σ)))) +
        (∑ p ∈ P2, -Real.log (1 - 2 / (p : ℝ) ^ (1 + σ))) := by
      have hmul : FN * sieveProd z ≤
          (∏ p ∈ P, (1 - 2 / (p : ℝ) ^ (1 + σ))⁻¹) * (∏ p ∈ P1, (1 - 2 / (p : ℝ))) := by
        rw [← hsieve_eq]
        exact mul_le_mul_of_nonneg_right hEP (sieveProd_pos z).le
      calc Real.log (FN * sieveProd z)
          ≤ Real.log ((∏ p ∈ P, (1 - 2 / (p : ℝ) ^ (1 + σ))⁻¹) * (∏ p ∈ P1, (1 - 2 / (p : ℝ)))) :=
            Real.log_le_log (mul_pos hFN_pos (sieveProd_pos z)) hmul
        _ = Real.log (∏ p ∈ P, (1 - 2 / (p : ℝ) ^ (1 + σ))⁻¹) +
              Real.log (∏ p ∈ P1, (1 - 2 / (p : ℝ))) :=
            Real.log_mul (Finset.prod_pos (fun p hp => inv_pos.mpr (hprod_pos p hp))).ne'
              (Finset.prod_pos hprod1_pos).ne'
        _ = (∑ p ∈ P, -Real.log (1 - 2 / (p : ℝ) ^ (1 + σ))) +
              (∑ p ∈ P1, Real.log (1 - 2 / (p : ℝ))) := by
            rw [Real.log_prod (fun p hp => (inv_pos.mpr (hprod_pos p hp)).ne'),
              Real.log_prod (fun p hp => (hprod1_pos p hp).ne')]
            congr 1; apply Finset.sum_congr rfl; intro p _; rw [Real.log_inv]
        _ = (∑ p ∈ P1, (Real.log (1 - 2 / (p : ℝ)) - Real.log (1 - 2 / (p : ℝ) ^ (1 + σ)))) +
              (∑ p ∈ P2, -Real.log (1 - 2 / (p : ℝ) ^ (1 + σ))) := by
            rw [hP_union, Finset.sum_union hP_disj, Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring
    have hP1_le : ∑ p ∈ P1, (Real.log (1 - 2 / (p : ℝ)) - Real.log (1 - 2 / (p : ℝ) ^ (1 + σ))) ≤
        -(∑ p ∈ P1, (2 / (p : ℝ)) * (1 - (p : ℝ) ^ (-σ))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum; intro p hp
      simp only [P1, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hp_pow : (p : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
        calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hba : 2 / (p : ℝ) ^ (1 + σ) ≤ 2 / (p : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hp_pos hp_pow
      have ha1 : 2 / (p : ℝ) < 1 := by rw [div_lt_one hp_pos]; linarith
      have hstep := log_one_sub_sub_log_one_sub_le (by positivity) hba ha1
      have heq : 2 / (p : ℝ) - 2 / (p : ℝ) ^ (1 + σ) = (2 / (p : ℝ)) * (1 - (p : ℝ) ^ (-σ)) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one, Real.rpow_neg hp_pos.le]
        field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos σ).ne']
      linarith
    have hP2_le : ∑ p ∈ P2, -Real.log (1 - 2 / (p : ℝ) ^ (1 + σ)) ≤
        (∑ p ∈ P2, 2 / (p : ℝ) ^ (1 + σ)) + 16 / Real.log (z : ℝ) := by
      have hpt : ∀ p ∈ P2, -Real.log (1 - 2 / (p : ℝ) ^ (1 + σ)) ≤
          2 / (p : ℝ) ^ (1 + σ) + 8 / ((p : ℝ) ^ 2) := by
        intro p hp
        simp only [P2, Finset.mem_filter, Finset.mem_Icc] at hp
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 5 ≤ p)
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hp_pow : (p : ℝ) ≤ (p : ℝ) ^ (1 + σ) := by
          calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ (1 + σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have hu1 : 2 / (p : ℝ) ^ (1 + σ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have hq := neg_log_one_sub_le_quad (by positivity) hu1
        have hsq : 2 * (2 / (p : ℝ) ^ (1 + σ)) ^ 2 ≤ 8 / (p : ℝ) ^ 2 := by
          have h1 : 2 / (p : ℝ) ^ (1 + σ) ≤ 2 / (p : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hp_pos hp_pow
          have h2 : (2 / (p : ℝ) ^ (1 + σ)) ^ 2 ≤ (2 / (p : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
          calc 2 * (2 / (p : ℝ) ^ (1 + σ)) ^ 2 ≤ 2 * (2 / (p : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_left h2 (by norm_num)
            _ = 8 / (p : ℝ) ^ 2 := by ring
        linarith
      have hsum_sq : ∑ p ∈ P2, (8 : ℝ) / ((p : ℝ) ^ 2) ≤ 16 / Real.log (z : ℝ) := by
        have hsub : P2 ⊆ Finset.Icc z N := Finset.filter_subset _ _
        have h1 : ∑ p ∈ P2, (8 : ℝ) / ((p : ℝ) ^ 2) ≤ ∑ n ∈ Finset.Icc z N, (8 : ℝ) / ((n : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        have h2 : ∑ n ∈ Finset.Icc z N, (8 : ℝ) / ((n : ℝ) ^ 2) ≤ 16 / (z : ℝ) := by
          have hle := sum_le_antideriv_of_antitone (A := z - 1) (B := N) (by omega)
            (g := fun t => 8 / t ^ 2)
            (F := fun t => -8 / t)
            (F' := fun t => 8 / t ^ 2)
            (fun x y hx hxy _ => by
              have hxpos : 0 < x := by
                have : (99 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 99 ≤ z - 1)
                linarith
              exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hxpos)
                (pow_le_pow_left₀ hxpos.le hxy 2))
            (fun x hx _ => by
              have hxpos : 0 < x := by
                have : (99 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 99 ≤ z - 1)
                linarith
              have hd := (hasDerivAt_inv hxpos.ne').const_mul (-8 : ℝ)
              convert hd using 1
              · ext t; ring
              · field_simp [hxpos.ne'])
            (fun _ _ _ => le_rfl)
          have hIcc_eq : Finset.Icc (z - 1 + 1) N = Finset.Icc z N := by
            congr 1; omega
          rw [hIcc_eq] at hle
          have hN_le : -8 / (N : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
          have hz1_le : 8 / ((z - 1 : ℕ) : ℝ) ≤ 16 / (z : ℝ) := by
            rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < z - 1)) hz_pos]
            rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]
            have : (100 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz100
            linarith
          have hring : -8 / (N : ℝ) - -8 / ((z - 1 : ℕ) : ℝ) =
              8 / ((z - 1 : ℕ) : ℝ) + (-8 / (N : ℝ)) := by ring
          linarith
        have h3 : 16 / (z : ℝ) ≤ 16 / Real.log (z : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hlogz_pos
            (by linarith [Real.log_le_sub_one_of_pos hz_pos])
        exact (h1.trans h2).trans h3
      calc ∑ p ∈ P2, -Real.log (1 - 2 / (p : ℝ) ^ (1 + σ))
          ≤ ∑ p ∈ P2, (2 / (p : ℝ) ^ (1 + σ) + 8 / (p : ℝ) ^ 2) := Finset.sum_le_sum hpt
        _ = (∑ p ∈ P2, 2 / (p : ℝ) ^ (1 + σ)) + ∑ p ∈ P2, 8 / (p : ℝ) ^ 2 := Finset.sum_add_distrib
        _ ≤ (∑ p ∈ P2, 2 / (p : ℝ) ^ (1 + σ)) + 16 / Real.log (z : ℝ) := by linarith
    have hs1 := hlo z hz100
    have hs2 := hhi z hz100
    have hcomb : C₁ / Real.log (z : ℝ) + C₂ / Real.log (z : ℝ) + 16 / Real.log (z : ℝ) =
        C_tot / Real.log (z : ℝ) := by dsimp only [C_tot]; ring
    linarith
  -- Exponentiate: FN * sieveProd z <= exp(-5747 / 10000) <= 5630 / 10000
  have hexp_bd : Real.exp (-(5747 : ℝ) / 10000) ≤ (5630 : ℝ) / 10000 := by
    have h1 := one_sub_exp_neg_ge_poly6 (u := (5747 : ℝ) / 10000) (by norm_num)
    have h2 : (4370 : ℝ) / 10000 ≤
        (5747 : ℝ) / 10000 - ((5747 : ℝ) / 10000) ^ 2 / 2 + ((5747 : ℝ) / 10000) ^ 3 / 6 -
        ((5747 : ℝ) / 10000) ^ 4 / 24 + ((5747 : ℝ) / 10000) ^ 5 / 120 -
        ((5747 : ℝ) / 10000) ^ 6 / 720 := by norm_num
    have hneg : -(5747 : ℝ) / 10000 = -((5747 : ℝ) / 10000) := by ring
    rw [hneg]; linarith
  have hprod_le : FN * sieveProd z ≤ (5630 : ℝ) / 10000 := by
    have h1 := Real.exp_le_exp.mpr hlog_prod
    rw [Real.exp_log (mul_pos hFN_pos (sieveProd_pos z))] at h1
    exact h1.trans hexp_bd
  have hmul_le : ((9998 : ℝ) / 10000) * C2Const * Real.log (z : ℝ) * sieveProd z ≤ (5630 : ℝ) / 10000 :=
    (mul_le_mul_of_nonneg_right hFN_lo (sieveProd_pos z).le).trans hprod_le
  rw [le_div_iff₀ hlogz_pos]
  nlinarith

/-- Sharp prime lower bound for `compWeightRaw` over `siftSet X (sqrt X + 1)`:
    `(885 / 1000) * sieveProd (sqrt X + 1) * ((4/3) * C2Const * X^(3/4)) <= sum_{n in siftSet} compWeightRaw n`. -/
theorem compWeightRaw_sift_lower :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ((885 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) *
        ((4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4)) ≤
        ∑ n ∈ siftSet X (Nat.sqrt X + 1), compWeightRaw n := by
  obtain ⟨Z₀, hZ0_ge, hC2_sieve⟩ := C2Const_mul_sieveProd_le
  obtain ⟨C_th, hCth_pos, hth⟩ := thetaAP_grh_bound
  set K : ℝ := 2 * C_th * (Real.log 4 + 1)
  have hK_pos : 0 < K := by
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    positivity
  -- Choose X₀ large enough that:
  --   (1) sqrt X + 1 >= Z₀
  --   (2) (10 * K + 100) * X^(-7/32) <= 1 / 1000
  set B : ℝ := 1000 * (10 * K + 100)
  have hB_pos : 0 < B := by positivity
  set X₀ : ℕ := max 100000 (max (Z₀ ^ 2) (Nat.ceil (B ^ (5 : ℕ)) + 1))
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX100k : 100000 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set z : ℕ := Nat.sqrt X + 1
  have hz_ge : Z₀ ≤ z := by
    have hZ2 : Z₀ ^ 2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have hsq : Z₀ ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]; rw [sq] at hZ2; exact hZ2
    omega
  have hlogz_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) := by
    have hz_sq : (X : ℝ) < ((z : ℕ) : ℝ) ^ 2 := by
      have hsq : X < z * z := by
        calc X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
          _ = z * z := rfl
      have : (X : ℝ) < (z : ℝ) * (z : ℝ) := by exact_mod_cast hsq
      linarith [sq (z : ℝ)]
    have hlog := Real.log_le_log hX_pos hz_sq.le
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hC2_bd : C2Const * sieveProd z ≤ ((1127 : ℝ) / 1000) / Real.log (X : ℝ) := by
    have h1 := hC2_sieve z hz_ge
    have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
    have h2 : ((5635 : ℝ) / 10000) / Real.log (z : ℝ) ≤
        ((5635 : ℝ) / 10000) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogz_ge
    have h3 : ((5635 : ℝ) / 10000) / ((1 / 2 : ℝ) * Real.log (X : ℝ)) =
        ((1127 : ℝ) / 1000) / Real.log (X : ℝ) := by ring
    exact h1.trans (h2.trans_eq h3)
  -- Restrict siftSet X z to primes p in [z, X] with p = 1 mod 4
  set P := (Finset.Icc z X).filter (fun p => Nat.Prime p ∧ p % 4 = 1)
  have hP_sub : P ⊆ siftSet X z := by
    intro p hp
    simp only [P, siftSet, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨by omega, hp.1.2⟩, ?_⟩
    intro q hq_pr hq_lt hq_dvd
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_pr hp.2.1).mp hq_dvd
    omega
  have hsum_ge_P : ∑ p ∈ P, compWeightRaw p ≤ ∑ n ∈ siftSet X z, compWeightRaw n :=
    Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun n _ _ => compWeightRaw_nonneg n)
  -- Compare compWeightRaw p = 2 * p^(-1/4) >= (1 / log X) * (2 * log p) * p^(-1/4)
  have hP_ge : (1 / Real.log (X : ℝ)) *
      (∑ p ∈ P, (2 : ℝ) * Real.log (p : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 4)) ≤
      ∑ p ∈ P, compWeightRaw p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log hp_pos (by exact_mod_cast hp.1.2)
    have hcw : compWeightRaw p = 2 * (p : ℝ) ^ (-(1 : ℝ) / 4) := by
      unfold compWeightRaw
      simp [hp.2.2, rhoCM_prime hp.2.1]
    rw [hcw]
    have hdiv : Real.log (p : ℝ) / Real.log (X : ℝ) ≤ 1 :=
      (div_le_one hlogX_pos).mpr hlogp_le
    calc 1 / Real.log (X : ℝ) * (2 * Real.log (p : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 4))
        = (Real.log (p : ℝ) / Real.log (X : ℝ)) * (2 * (p : ℝ) ^ (-(1 : ℝ) / 4)) := by ring
      _ ≤ 1 * (2 * (p : ℝ) ^ (-(1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = 2 * (p : ℝ) ^ (-(1 : ℝ) / 4) := one_mul _
  -- Evaluate sum_{p in P} (2 * log p) * p^(-1/4) by Abel summation on thetaAP 4 1
  have hz_le_X : z ≤ X := by
    have h2 : 10 ≤ Nat.sqrt X := by rw [Nat.le_sqrt]; omega
    have h3 : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
    dsimp only [z]; nlinarith
  have htheta_eq : ∑ p ∈ P, (2 : ℝ) * Real.log (p : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 4) =
      ∑ n ∈ Finset.Icc z X,
        (2 * thetaAP 4 1 (n : ℝ) - 2 * thetaAP 4 1 ((n - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / 4) :=
    sum_primes_mod4_eq_theta_diff (by omega) hz_le_X (fun n => (n : ℝ) ^ (-(1 : ℝ) / 4))
  let E : ℕ → ℝ := fun n => 2 * thetaAP 4 1 (n : ℝ) - (n : ℝ)
  have hE_bd : ∀ n : ℕ, 1 ≤ n → |E n| ≤ K * (n : ℝ) ^ ((25 : ℝ) / 32) := by
    intro n hn
    have h := hth 4 1 (by omega) (by decide) (n : ℝ) (by exact_mod_cast hn)
    have htot : (Nat.totient 4 : ℝ) = 2 := by rw [show Nat.totient 4 = 2 by decide]; norm_num
    rw [htot] at h
    have hE_eq : E n = 2 * (thetaAP 4 1 (n : ℝ) - (n : ℝ) / 2) := by dsimp only [E]; ring
    rw [hE_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [K]; linarith
  have hsplit :
      ∑ n ∈ Finset.Icc z X,
        (2 * thetaAP 4 1 (n : ℝ) - 2 * thetaAP 4 1 ((n - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 : ℝ) / 4) =
      (∑ n ∈ Finset.Icc z X, (n : ℝ) ^ (-(1 : ℝ) / 4)) +
        ∑ n ∈ Finset.Icc z X, (E n - E (n - 1)) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n hn
    simp only [Finset.mem_Icc] at hn
    dsimp only [E]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hmain_sum : (4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) - 4 * (X : ℝ) ^ ((3 : ℝ) / 8) ≤
      ∑ n ∈ Finset.Icc z X, (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hle := sum_ge_antideriv_of_antitone (A := z) (B := X + 1) (by omega) (by omega)
      (g := fun t => t ^ (-(1 : ℝ) / 4))
      (F := fun t => (4 / 3 : ℝ) * t ^ ((3 : ℝ) / 4))
      (F' := fun t => t ^ (-(1 : ℝ) / 4))
      (fun x y hx hxy _ => Real.rpow_le_rpow_of_nonpos
        (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z)) hx) hxy (by norm_num))
      (fun x hx _ => by
        have hxpos : 0 < x := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z)) hx
        have hd := (Real.hasDerivAt_rpow_const (p := (3 : ℝ) / 4) (Or.inl hxpos.ne')).const_mul (4 / 3 : ℝ)
        convert hd using 1
        have hexp : (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 := by norm_num
        rw [hexp]; ring)
      (fun _ _ _ => le_rfl)
    have hIcc_eq : Finset.Icc z (X + 1 - 1) = Finset.Icc z X := by simp
    rw [hIcc_eq] at hle
    have hX1 : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ ((X + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow hX_pos.le (by exact_mod_cast (by omega : X ≤ X + 1)) (by norm_num)
    have hz_le_2sqrt : (z : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (Nat.sqrt X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
        have h1 : (Nat.sqrt X : ℝ) ^ 2 ≤ (X : ℝ) := by
          have := Nat.sqrt_le X
          have : (Nat.sqrt X : ℝ) * (Nat.sqrt X : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
          linarith [sq (Nat.sqrt X : ℝ)]
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
        norm_num at h2; exact h2
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hX_ge1 (by norm_num)
      have hz_c : (z : ℝ) = (Nat.sqrt X : ℝ) + 1 := by dsimp only [z]; push_cast; ring
      linarith
    have hz_pow : (z : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 8) := by
      calc (z : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 * (X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg z) hz_le_2sqrt (by norm_num)
        _ = (2 : ℝ) ^ ((3 : ℝ) / 4) * ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ ((3 : ℝ) / 4) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 8) := by
            rw [← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ 2 * (X : ℝ) ^ ((3 : ℝ) / 8) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
    have hX38_nn : 0 ≤ (X : ℝ) ^ ((3 : ℝ) / 8) := by positivity
    linarith
  have herr_sum :
      |∑ n ∈ Finset.Icc z X, (E n - E (n - 1)) * (n : ℝ) ^ (-(1 : ℝ) / 4)| ≤
        6 * K * (X : ℝ) ^ ((17 : ℝ) / 32) := by
    rw [abel_sum_Icc (A := z) (B := X) hz_le_X (by omega) E (fun n => (n : ℝ) ^ (-(1 : ℝ) / 4))]
    have h1 : |E X * (X : ℝ) ^ (-(1 : ℝ) / 4)| ≤ K * (X : ℝ) ^ ((17 : ℝ) / 32) := by
      rw [abs_mul, show |((X : ℝ) ^ (-(1 : ℝ) / 4))| = (X : ℝ) ^ (-(1 : ℝ) / 4) from abs_of_nonneg (by positivity)]
      have hEX := hE_bd X (by omega)
      have hpow : (X : ℝ) ^ ((25 : ℝ) / 32) * (X : ℝ) ^ (-(1 : ℝ) / 4) = (X : ℝ) ^ ((17 : ℝ) / 32) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      calc |E X| * (X : ℝ) ^ (-(1 : ℝ) / 4)
          ≤ (K * (X : ℝ) ^ ((25 : ℝ) / 32)) * (X : ℝ) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hEX (by positivity)
        _ = K * (X : ℝ) ^ ((17 : ℝ) / 32) := by rw [mul_assoc, hpow]
    have h2 : |E (z - 1) * (z : ℝ) ^ (-(1 : ℝ) / 4)| ≤ K * (X : ℝ) ^ ((17 : ℝ) / 32) := by
      rw [abs_mul, show |((z : ℝ) ^ (-(1 : ℝ) / 4))| = (z : ℝ) ^ (-(1 : ℝ) / 4) from abs_of_nonneg (by positivity)]
      have hEz := hE_bd (z - 1) (by omega)
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
      have hle : ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) * (z : ℝ) ^ (-(1 : ℝ) / 4) ≤
          (X : ℝ) ^ ((17 : ℝ) / 32) := by
        calc ((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) * (z : ℝ) ^ (-(1 : ℝ) / 4)
            ≤ (z : ℝ) ^ ((25 : ℝ) / 32) * (z : ℝ) ^ (-(1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : z - 1 ≤ z)) (by norm_num))
                (by positivity)
          _ = (z : ℝ) ^ ((17 : ℝ) / 32) := by rw [← Real.rpow_add hz_pos]; norm_num
          _ ≤ (X : ℝ) ^ ((17 : ℝ) / 32) :=
              Real.rpow_le_rpow hz_pos.le (by exact_mod_cast hz_le_X) (by norm_num)
      calc |E (z - 1)| * (z : ℝ) ^ (-(1 : ℝ) / 4)
          ≤ K * (((z - 1 : ℕ) : ℝ) ^ ((25 : ℝ) / 32) * (z : ℝ) ^ (-(1 : ℝ) / 4)) := by
            have := mul_le_mul_of_nonneg_right hEz (by positivity : 0 ≤ (z : ℝ) ^ (-(1 : ℝ) / 4))
            linarith
        _ ≤ K * (X : ℝ) ^ ((17 : ℝ) / 32) := mul_le_mul_of_nonneg_left hle hK_pos.le
    have h3 : |∑ n ∈ Finset.Icc z (X - 1), E n * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))| ≤
        2 * K * (X : ℝ) ^ ((17 : ℝ) / 32) := by
      have hstep : ∀ n ∈ Finset.Icc z (X - 1),
          0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ∧
          (n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) ≤
            (1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4) := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n < n + 1)
        have hcont : ContinuousOn (fun t : ℝ => t ^ (-(1 : ℝ) / 4)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
          fun y hy => (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 4) (Or.inl (lt_of_lt_of_le hn_pos hy.1).ne')).continuousAt.continuousWithinAt
        have hdiff_r : ∀ y ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun t : ℝ => t ^ (-(1 : ℝ) / 4)) ((-(1 : ℝ) / 4) * y ^ (-(1 : ℝ) / 4 - 1)) y :=
          fun y hy => Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 4) (Or.inl (lt_trans hn_pos hy.1).ne')
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hdiff_r
        have hsub1 : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        have heq : (n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4) =
            (1 / 4 : ℝ) * c ^ (-(5 : ℝ) / 4) := by
          rw [hsub1, div_one] at hslope
          have hexp : -(1 : ℝ) / 4 - 1 = -(5 : ℝ) / 4 := by norm_num
          rw [hexp] at hslope; linarith
        rw [heq]
        have hc_pos : 0 < c := lt_trans hn_pos hc.1
        exact ⟨by positivity,
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hn_pos hc.1.le (by norm_num)) (by norm_num)⟩
      calc |∑ n ∈ Finset.Icc z (X - 1), E n * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))|
          ≤ ∑ n ∈ Finset.Icc z (X - 1), |E n * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Icc z (X - 1), ((1 / 4 : ℝ) * K) * (n : ℝ) ^ (-(15 : ℝ) / 32) := by
            apply Finset.sum_le_sum; intro n hn
            have hs := hstep n hn
            simp only [Finset.mem_Icc] at hn
            rw [abs_mul, abs_of_nonneg hs.1]
            have hEn := hE_bd n (by omega)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hpow : (n : ℝ) ^ ((25 : ℝ) / 32) * (n : ℝ) ^ (-(5 : ℝ) / 4) = (n : ℝ) ^ (-(15 : ℝ) / 32) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            calc |E n| * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4))
                ≤ (K * (n : ℝ) ^ ((25 : ℝ) / 32)) * ((1 / 4 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 4)) :=
                  mul_le_mul hEn hs.2 hs.1 (by positivity)
              _ = ((1 / 4 : ℝ) * K) * ((n : ℝ) ^ ((25 : ℝ) / 32) * (n : ℝ) ^ (-(5 : ℝ) / 4)) := by ring
              _ = ((1 / 4 : ℝ) * K) * (n : ℝ) ^ (-(15 : ℝ) / 32) := by rw [hpow]
        _ = ((1 / 4 : ℝ) * K) * ∑ n ∈ Finset.Icc z (X - 1), (n : ℝ) ^ (-(15 : ℝ) / 32) := by
            rw [← Finset.mul_sum]
        _ ≤ ((1 / 4 : ℝ) * K) * (8 * (X : ℝ) ^ ((17 : ℝ) / 32)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hle := sum_le_antideriv_of_antitone (A := z - 1) (B := X - 1) (by omega)
              (g := fun t => t ^ (-(15 : ℝ) / 32))
              (F := fun t => (32 / 17 : ℝ) * t ^ ((17 : ℝ) / 32))
              (F' := fun t => t ^ (-(15 : ℝ) / 32))
              (fun x y hx hxy _ => Real.rpow_le_rpow_of_nonpos
                (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z - 1)) hx) hxy (by norm_num))
              (fun x hx _ => by
                have hxpos : 0 < x := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < z - 1)) hx
                have hd := (Real.hasDerivAt_rpow_const (p := (17 : ℝ) / 32) (Or.inl hxpos.ne')).const_mul (32 / 17 : ℝ)
                convert hd using 1
                have hexp : (17 : ℝ) / 32 - 1 = -(15 : ℝ) / 32 := by norm_num
                rw [hexp]; ring_nf)
              (fun _ _ _ => le_rfl)
            have hIcc_eq : Finset.Icc (z - 1 + 1) (X - 1) = Finset.Icc z (X - 1) := rfl
            rw [hIcc_eq] at hle
            have hX1 : ((X - 1 : ℕ) : ℝ) ^ ((17 : ℝ) / 32) ≤ (X : ℝ) ^ ((17 : ℝ) / 32) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : X - 1 ≤ X)) (by norm_num)
            have hz1_nn : 0 ≤ (32 / 17 : ℝ) * ((z - 1 : ℕ) : ℝ) ^ ((17 : ℝ) / 32) := by positivity
            have hX17_nn : 0 ≤ (X : ℝ) ^ ((17 : ℝ) / 32) := by positivity
            linarith
        _ = 2 * K * (X : ℝ) ^ ((17 : ℝ) / 32) := by ring
    have htri1 := abs_add_le (E X * (X : ℝ) ^ (-(1 : ℝ) / 4) - E (z - 1) * (z : ℝ) ^ (-(1 : ℝ) / 4))
      (∑ n ∈ Finset.Icc z (X - 1), E n * ((n : ℝ) ^ (-(1 : ℝ) / 4) - ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 4)))
    have htri2 := abs_sub (E X * (X : ℝ) ^ (-(1 : ℝ) / 4)) (E (z - 1) * (z : ℝ) ^ (-(1 : ℝ) / 4))
    have hK_nn : 0 ≤ K * (X : ℝ) ^ ((17 : ℝ) / 32) := by positivity
    linarith
  -- Combine: error <= (1 / 1000) * (4/3) * X^(3/4)
  have hB_le : B ≤ (X : ℝ) ^ ((7 : ℝ) / 32) := by
    have hX_geB5 : B ^ (5 : ℕ) ≤ (X : ℝ) := by
      have h1 : Nat.ceil (B ^ (5 : ℕ)) ≤ X := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have h1 : B = (B ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_natCast B 5, ← Real.rpow_mul hB_pos.le]; norm_num
    calc B = (B ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := h1
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hX_geB5 (by norm_num)
      _ ≤ (X : ℝ) ^ ((7 : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
  have herr_small : 4 * (X : ℝ) ^ ((3 : ℝ) / 8) + 6 * K * (X : ℝ) ^ ((17 : ℝ) / 32) ≤
      ((1 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4)) := by
    have h38 : (X : ℝ) ^ ((3 : ℝ) / 8) ≤ (X : ℝ) ^ ((17 : ℝ) / 32) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hpow_comb : (X : ℝ) ^ ((17 : ℝ) / 32) * (X : ℝ) ^ ((7 : ℝ) / 32) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hmul : B * (X : ℝ) ^ ((17 : ℝ) / 32) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
      calc B * (X : ℝ) ^ ((17 : ℝ) / 32)
          ≤ (X : ℝ) ^ ((7 : ℝ) / 32) * (X : ℝ) ^ ((17 : ℝ) / 32) :=
            mul_le_mul_of_nonneg_right hB_le (by positivity)
        _ = (X : ℝ) ^ ((3 : ℝ) / 4) := by rw [mul_comm, hpow_comb]
    dsimp only [B] at hmul
    have h17_nn : 0 ≤ (X : ℝ) ^ ((17 : ℝ) / 32) := by positivity
    nlinarith
  have htheta_lo : ((999 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4)) ≤
      ∑ p ∈ P, (2 : ℝ) * Real.log (p : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 4) := by
    rw [htheta_eq, hsplit]
    have herr_lo := (abs_le.mp herr_sum).1
    linarith
  have hfinal_lhs : ((885 : ℝ) / 1000) * sieveProd z * ((4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4)) ≤
      (1 / Real.log (X : ℝ)) * (((999 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4))) := by
    have hmul := mul_le_mul_of_nonneg_right hC2_bd (by positivity : 0 ≤ ((885 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4)))
    have hnum : ((885 : ℝ) / 1000) * ((1127 : ℝ) / 1000) ≤ (999 : ℝ) / 1000 := by norm_num
    have hpos_f : 0 ≤ (4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ) := by positivity
    have hstep := mul_le_mul_of_nonneg_right hnum hpos_f
    have hrearr1 : C2Const * sieveProd z * (((885 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4))) =
        ((885 : ℝ) / 1000) * sieveProd z * ((4 / 3 : ℝ) * C2Const * (X : ℝ) ^ ((3 : ℝ) / 4)) := by ring
    have hrearr2 : ((1127 : ℝ) / 1000) / Real.log (X : ℝ) * (((885 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4))) =
        ((885 : ℝ) / 1000) * ((1127 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ)) := by ring
    have hrearr3 : ((999 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4) / Real.log (X : ℝ)) =
        1 / Real.log (X : ℝ) * (((999 : ℝ) / 1000) * ((4 / 3 : ℝ) * (X : ℝ) ^ ((3 : ℝ) / 4))) := by ring
    linarith
  exact hfinal_lhs.trans ((mul_le_mul_of_nonneg_left htheta_lo (by positivity)).trans (hP_ge.trans hsum_ge_P))

end MainBounds

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
