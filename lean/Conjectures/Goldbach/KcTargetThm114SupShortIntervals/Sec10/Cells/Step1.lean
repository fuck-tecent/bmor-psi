import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Proposition 10.17, Step 1 (subsets).  Block (e), owner KTe.

The sum `S^h_{Y,T}(q)` is linear in `h`.  A function `h` with `|h| ≤ 1` that vanishes on the
multipliers of the scale outside a set `U≤` is a combination, with coefficients `1, -1, i, -i`,
of four functions with values in `[0,1]`, and each of these lies in the convex hull of the
indicators of the subsets of `U≤`.  By Minkowski's inequality the bound for the square for all
indicators `1_U`, `U ⊆ U≤`, gives the bound for `h` with the factor `16`. -/

namespace KcSec10.Cells

open Finset

/-- The `ℓ²` norm over a finite set of cofactors. -/
noncomputable def l2 (Q : Finset ℤ) (u : ℤ → ℂ) : ℝ := Real.sqrt (∑ q ∈ Q, ‖u q‖ ^ 2)

lemma l2_nonneg (Q : Finset ℤ) (u : ℤ → ℂ) : 0 ≤ l2 Q u := Real.sqrt_nonneg _

lemma l2_sq (Q : Finset ℤ) (u : ℤ → ℂ) : l2 Q u ^ 2 = ∑ q ∈ Q, ‖u q‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma l2_add_le (Q : Finset ℤ) (u v : ℤ → ℂ) :
    l2 Q (fun q => u q + v q) ≤ l2 Q u + l2 Q v := by
  unfold l2
  have hA := Real.sqrt_nonneg (∑ q ∈ Q, ‖u q‖ ^ 2)
  have hB := Real.sqrt_nonneg (∑ q ∈ Q, ‖v q‖ ^ 2)
  rw [Real.sqrt_le_left (by positivity)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Q (fun q => ‖u q‖) (fun q => ‖v q‖)
  have hA2 := Real.sq_sqrt (Finset.sum_nonneg fun q (_ : q ∈ Q) => sq_nonneg ‖u q‖)
  have hB2 := Real.sq_sqrt (Finset.sum_nonneg fun q (_ : q ∈ Q) => sq_nonneg ‖v q‖)
  calc ∑ q ∈ Q, ‖u q + v q‖ ^ 2 ≤ ∑ q ∈ Q, (‖u q‖ ^ 2 + 2 * (‖u q‖ * ‖v q‖) + ‖v q‖ ^ 2) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have h1 := norm_add_le (u q) (v q)
        have h2 := norm_nonneg (u q + v q)
        nlinarith
    _ = ∑ q ∈ Q, ‖u q‖ ^ 2 + 2 * ∑ q ∈ Q, ‖u q‖ * ‖v q‖ + ∑ q ∈ Q, ‖v q‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by nlinarith

lemma l2_smul (Q : Finset ℤ) (c : ℂ) (u : ℤ → ℂ) :
    l2 Q (fun q => c * u q) = ‖c‖ * l2 Q u := by
  unfold l2
  have : ∑ q ∈ Q, ‖c * u q‖ ^ 2 = ‖c‖ ^ 2 * ∑ q ∈ Q, ‖u q‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_mul, mul_pow]
  rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg c)]

/-- The linear form `h ↦ (∑_{a ∈ S} h a G a q)_q`. -/
noncomputable def lin (S : Finset ℕ) (G : ℕ → ℤ → ℂ) (h : ℕ → ℂ) : ℤ → ℂ :=
  fun q => ∑ a ∈ S, h a * G a q

/-- Convexity: a function with values in `[0,1]` that vanishes outside `S'` is no worse than
the worst indicator of a subset of `S'`. -/
lemma real_reduce (S S' : Finset ℕ) (G : ℕ → ℤ → ℂ) (Q : Finset ℤ) (K : ℝ)
    (hU : ∀ U ⊆ S', l2 Q (lin S G (fun a => if a ∈ U then 1 else 0)) ≤ K) :
    ∀ W : Finset ℕ, ∀ g : ℕ → ℝ, (∀ a, 0 ≤ g a ∧ g a ≤ 1) →
      (∀ a, a ∉ W → g a = 0 ∨ g a = 1) → (∀ a, a ∉ S' → g a = 0) →
      l2 Q (lin S G (fun a => ((g a : ℝ) : ℂ))) ≤ K := by
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro g _ h01 hsup
    set U := S'.filter (fun a => g a = 1)
    have hUS : U ⊆ S' := Finset.filter_subset _ _
    have heq : lin S G (fun a => ((g a : ℝ) : ℂ)) = lin S G (fun a => if a ∈ U then 1 else 0) := by
      funext q
      simp only [lin]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rcases h01 a (Finset.notMem_empty a) with h0 | h1
      · have : a ∉ U := by simp [U, h0]
        simp [h0, this]
      · by_cases haS : a ∈ S'
        · have : a ∈ U := by simp [U, h1, haS]
          simp [h1, this]
        · have := hsup a haS
          rw [this] at h1; norm_num at h1
    rw [heq]; exact hU U hUS
  | insert b W hb ih =>
    intro g hg h01 hsup
    by_cases hbS : b ∈ S'
    · set t := g b
      set g0 : ℕ → ℝ := Function.update g b 0
      set g1 : ℕ → ℝ := Function.update g b 1
      have hg0 : ∀ a, 0 ≤ g0 a ∧ g0 a ≤ 1 := by
        intro a; by_cases hab : a = b
        · subst hab; simp [g0]
        · simp only [g0, Function.update_of_ne hab]; exact hg a
      have hg1 : ∀ a, 0 ≤ g1 a ∧ g1 a ≤ 1 := by
        intro a; by_cases hab : a = b
        · subst hab; simp [g1]
        · simp only [g1, Function.update_of_ne hab]; exact hg a
      have h01' : ∀ (g' : ℕ → ℝ) (c : ℝ), (c = 0 ∨ c = 1) →
          ∀ a, a ∉ W → Function.update g b c a = 0 ∨ Function.update g b c a = 1 := by
        intro g' c hc a ha
        by_cases hab : a = b
        · subst hab; simpa using hc
        · rw [Function.update_of_ne hab]
          exact h01 a (by simp [hab, ha])
      have hsup0 : ∀ a, a ∉ S' → g0 a = 0 := by
        intro a ha
        have hab : a ≠ b := fun h => ha (h ▸ hbS)
        simp only [g0, Function.update_of_ne hab]; exact hsup a ha
      have hsup1 : ∀ a, a ∉ S' → g1 a = 0 := by
        intro a ha
        have hab : a ≠ b := fun h => ha (h ▸ hbS)
        simp only [g1, Function.update_of_ne hab]; exact hsup a ha
      have i0 := ih g0 hg0 (h01' g 0 (Or.inl rfl)) hsup0
      have i1 := ih g1 hg1 (h01' g 1 (Or.inr rfl)) hsup1
      have hpt : ∀ a, ((g a : ℝ) : ℂ) = ((1 - t : ℝ) : ℂ) * ((g0 a : ℝ) : ℂ) +
          ((t : ℝ) : ℂ) * ((g1 a : ℝ) : ℂ) := by
        intro a
        by_cases hab : a = b
        · subst hab; simp [g0, g1, t]
        · simp only [g0, g1, Function.update_of_ne hab]; push_cast; ring
      have hlin : lin S G (fun a => ((g a : ℝ) : ℂ)) = fun q =>
          ((1 - t : ℝ) : ℂ) * lin S G (fun a => ((g0 a : ℝ) : ℂ)) q +
            ((t : ℝ) : ℂ) * lin S G (fun a => ((g1 a : ℝ) : ℂ)) q := by
        funext q
        simp only [lin, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hpt a]; ring
      have ht0 : 0 ≤ t := (hg b).1
      have ht1 : t ≤ 1 := (hg b).2
      rw [hlin]
      refine (l2_add_le _ _ _).trans ?_
      rw [l2_smul, l2_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg ht0]
      nlinarith
    · have hgb : g b = 0 := hsup b hbS
      refine ih g hg (fun a ha => ?_) hsup
      by_cases hab : a = b
      · subst hab; left; exact hgb
      · exact h01 a (by simp [hab, ha])

lemma max_sub_max_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hx, max_eq_right (by linarith)]; ring

/-- Step 1 for a general linear form: the bound for the indicators of the subsets of `S'`
gives the bound for every `h` with `|h| ≤ 1` vanishing outside `S'`, with the factor `4`. -/
lemma complex_reduce (S S' : Finset ℕ) (G : ℕ → ℤ → ℂ) (Q : Finset ℤ) (K : ℝ)
    (hU : ∀ U ⊆ S', l2 Q (lin S G (fun a => if a ∈ U then 1 else 0)) ≤ K)
    (h : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1) (hsup : ∀ a, a ∉ S' → h a = 0) :
    l2 Q (lin S G h) ≤ 4 * K := by
  have R := real_reduce S S' G Q K hU S'
  set g1 : ℕ → ℝ := fun a => max (h a).re 0
  set g2 : ℕ → ℝ := fun a => max (-(h a).re) 0
  set g3 : ℕ → ℝ := fun a => max (h a).im 0
  set g4 : ℕ → ℝ := fun a => max (-(h a).im) 0
  have hre : ∀ a, |(h a).re| ≤ 1 := fun a => (Complex.abs_re_le_norm _).trans (hh a)
  have him : ∀ a, |(h a).im| ≤ 1 := fun a => (Complex.abs_im_le_norm _).trans (hh a)
  have bnd : ∀ x : ℝ, |x| ≤ 1 → (0 ≤ max x 0 ∧ max x 0 ≤ 1) ∧
      (0 ≤ max (-x) 0 ∧ max (-x) 0 ≤ 1) := by
    intro x hx
    have := abs_le.mp hx
    refine ⟨⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩,
      ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩⟩
  have hz : ∀ a, a ∉ S' → g1 a = 0 ∧ g2 a = 0 ∧ g3 a = 0 ∧ g4 a = 0 := by
    intro a ha
    have := hsup a ha
    simp [g1, g2, g3, g4, this]
  have e1 := R g1 (fun a => (bnd _ (hre a)).1.1 |> fun h0 => ⟨h0, (bnd _ (hre a)).1.2⟩)
    (fun a ha => Or.inl (hz a ha).1) (fun a ha => (hz a ha).1)
  have e2 := R g2 (fun a => ⟨(bnd _ (hre a)).2.1, (bnd _ (hre a)).2.2⟩)
    (fun a ha => Or.inl (hz a ha).2.1) (fun a ha => (hz a ha).2.1)
  have e3 := R g3 (fun a => ⟨(bnd _ (him a)).1.1, (bnd _ (him a)).1.2⟩)
    (fun a ha => Or.inl (hz a ha).2.2.1) (fun a ha => (hz a ha).2.2.1)
  have e4 := R g4 (fun a => ⟨(bnd _ (him a)).2.1, (bnd _ (him a)).2.2⟩)
    (fun a ha => Or.inl (hz a ha).2.2.2) (fun a ha => (hz a ha).2.2.2)
  have hpt : ∀ a, h a = ((g1 a : ℝ) : ℂ) + (-1) * ((g2 a : ℝ) : ℂ) +
      Complex.I * ((g3 a : ℝ) : ℂ) + (-Complex.I) * ((g4 a : ℝ) : ℂ) := by
    intro a
    have r1 := max_sub_max_neg (h a).re
    have r2 := max_sub_max_neg (h a).im
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.one_re, Complex.one_im]
      simp only [g1, g2]; linarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_im, Complex.one_re, Complex.one_im]
      simp only [g3, g4]; linarith
  set f1 : ℕ → ℂ := fun a => ((g1 a : ℝ) : ℂ)
  set f2 : ℕ → ℂ := fun a => ((g2 a : ℝ) : ℂ)
  set f3 : ℕ → ℂ := fun a => ((g3 a : ℝ) : ℂ)
  set f4 : ℕ → ℂ := fun a => ((g4 a : ℝ) : ℂ)
  have hlin : lin S G h = fun q => lin S G f1 q + (-1) * lin S G f2 q +
      Complex.I * lin S G f3 q + (-Complex.I) * lin S G f4 q := by
    funext q
    simp only [lin, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpt a]
    simp only [f1, f2, f3, f4]; ring
  rw [hlin]
  have s1 := l2_add_le Q (fun q => lin S G f1 q + (-1) * lin S G f2 q + Complex.I * lin S G f3 q)
    (fun q => (-Complex.I) * lin S G f4 q)
  have s2 := l2_add_le Q (fun q => lin S G f1 q + (-1) * lin S G f2 q)
    (fun q => Complex.I * lin S G f3 q)
  have s3 := l2_add_le Q (lin S G f1) (fun q => (-1) * lin S G f2 q)
  beta_reduce at s1 s2 s3
  rw [l2_smul] at s1 s2 s3
  simp only [norm_neg, norm_one, Complex.norm_I, one_mul] at s1 s2 s3
  linarith

/-- `S^h_{Y,T}(q)` as the linear form `∑_a h a G a q`. -/
noncomputable def SYTker (N : ℕ) (ϕ : ℝ → ℝ) (I₁ I₂ : Finset ℕ)
    (α β : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (a : ℕ) (q : ℤ) : ℂ :=
  ∑ m ∈ I₁, ∑ n ∈ I₂.filter (fun n : ℕ => (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
        (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
      ((ϕ ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n

lemma SYT_eq_lin (N k : ℕ) (lam : ℕ → ℝ) (ϕ : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (q : ℤ) :
    KcThm114.SYT N k lam ϕ I₁ I₂ α β h T Y q =
      lin (KcThm26.AY N k lam Y) (SYTker N ϕ I₁ I₂ α β T Y) h q := by
  unfold KcThm114.SYT lin SYTker
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- **Proposition 10.17, Step 1.**  If the square is bounded by `K` for `h = 1_U` for every
subset `U` of `U≤`, then it is bounded by `16 K` for every `h` with `|h| ≤ 1` that vanishes at
the multipliers of the scale outside `U≤`.  (Any set of cofactors `Q`, any cells.) -/
theorem step1 (N k : ℕ) (lam : ℕ → ℝ) (ϕ : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (T : ℕ → ℝ × ℝ) (Y : ℕ) (Ule : Finset ℕ) (Q : Finset ℤ) (K : ℝ)
    (hU : ∀ U ⊆ Ule, ∑ q ∈ Q,
      ‖KcThm114.SYT N k lam ϕ I₁ I₂ α β (fun a => if a ∈ U then 1 else 0) T Y q‖ ^ 2 ≤ K)
    (h : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1)
    (hsup : ∀ a ∈ KcThm26.AY N k lam Y, a ∉ Ule → h a = 0) :
    ∑ q ∈ Q, ‖KcThm114.SYT N k lam ϕ I₁ I₂ α β h T Y q‖ ^ 2 ≤ 16 * K := by
  set S := KcThm26.AY N k lam Y
  set G := SYTker N ϕ I₁ I₂ α β T Y
  have hK : 0 ≤ K := by
    have := hU ∅ (Finset.empty_subset _)
    exact le_trans (Finset.sum_nonneg fun _ _ => by positivity) this
  have hU' : ∀ U ⊆ Ule, l2 Q (lin S G (fun a => if a ∈ U then 1 else 0)) ≤ Real.sqrt K := by
    intro U hUs
    unfold l2
    apply Real.sqrt_le_sqrt
    have := hU U hUs
    simp only [SYT_eq_lin] at this
    exact this
  set h' : ℕ → ℂ := fun a => if a ∈ S then h a else 0
  have hh' : ∀ a, ‖h' a‖ ≤ 1 := by
    intro a; simp only [h']; split_ifs
    · exact hh a
    · simp
  have hsup' : ∀ a, a ∉ Ule → h' a = 0 := by
    intro a ha; simp only [h']; split_ifs with haS
    · exact hsup a haS ha
    · rfl
  have hlin : lin S G h = lin S G h' := by
    funext q; simp only [lin]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [h', ha]
  have main := complex_reduce S Ule G Q (Real.sqrt K) hU' h' hh' hsup'
  have hsq : ∑ q ∈ Q, ‖KcThm114.SYT N k lam ϕ I₁ I₂ α β h T Y q‖ ^ 2 = l2 Q (lin S G h') ^ 2 := by
    rw [l2_sq, ← hlin]
    simp only [SYT_eq_lin]
    rfl
  rw [hsq]
  have h0 := l2_nonneg Q (lin S G h')
  have hs := Real.sq_sqrt hK
  nlinarith

/-- Step 1 in the form of the hypothesis of Proposition 10.17 (`U≤` = multipliers of the scale
with `ν_Y(a) ≤ υ₁`). -/
theorem step1_nuY (N k : ℕ) (lam : ℕ → ℝ) (ϕ : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (T : ℕ → ℝ × ℝ) (Y : ℕ) (υ₁ : ℝ) (Q : Finset ℤ) (K : ℝ)
    (hU : ∀ U ⊆ (KcThm26.AY N k lam Y).filter (fun a => KcThm114.nuY N k lam T Y a ≤ υ₁),
      ∑ q ∈ Q,
        ‖KcThm114.SYT N k lam ϕ I₁ I₂ α β (fun a => if a ∈ U then 1 else 0) T Y q‖ ^ 2 ≤ K)
    (h : ℕ → ℂ) (hh : ∀ a, ‖h a‖ ≤ 1)
    (hsup : ∀ a ∈ KcThm26.AY N k lam Y, υ₁ < KcThm114.nuY N k lam T Y a → h a = 0) :
    ∑ q ∈ Q, ‖KcThm114.SYT N k lam ϕ I₁ I₂ α β h T Y q‖ ^ 2 ≤ 16 * K := by
  refine step1 N k lam ϕ I₁ I₂ α β T Y _ Q K hU h hh fun a ha hnot => hsup a ha ?_
  by_contra hle
  exact hnot (Finset.mem_filter.mpr ⟨ha, not_lt.mp hle⟩)

end KcSec10.Cells
