import Mathlib

open Filter Topology Complex
open scoped ComplexOrder
namespace ShimBoundary

-- Limits are only required on the open ray.
inductive Good (X : ℝ) : (ℝ → ℂ) → Prop
  | const {a : ℂ} (ha : 0 ≤ a) : Good X (fun _ => a)
  | atom {p : ℝ} (hp : 1 < p) : Good X (fun x => ↑(p ^ (-x)))
  | add {f g} (hf : Good X f) (hg : Good X g) : Good X (fun x => f x + g x)
  | mul {f g} (hf : Good X f) (hg : Good X g) : Good X (fun x => f x * g x)
  | lim {ι : Type} {l : Filter ι} [l.NeBot] {u : ι → ℝ → ℂ} {f : ℝ → ℂ}
      {P : ι → Prop} (he : ∀ᶠ i in l, P i) (hu : ∀ i, P i → Good X (u i))
      (ht : ∀ x, X < x → Tendsto (fun i => u i x) l (𝓝 (f x))) : Good X f

variable {X : ℝ} {f g : ℝ → ℂ}

lemma Good.nonneg (hf : Good X f) (x : ℝ) (hx : X < x) : 0 ≤ f x := by
  induction hf with
  | const h => exact h
  | atom h => simp only [zero_le_real]; positivity
  | add _ _ ih ik => exact add_nonneg ih ik
  | mul _ _ ih ik => exact mul_nonneg ih ik
  | lim he hu ht ih => exact ge_of_tendsto (ht x hx) (by filter_upwards [he] with i hi using (ih i hi))

lemma Good.shiftDiff (hf : Good X f) {d : ℝ} (hd : 0 < d) :
    Good X (fun x => f (x + d)) ∧ Good X (fun x => f x - f (x + d)) := by
  induction hf with
  | const h => exact ⟨.const h, .const (sub_nonneg.mpr le_rfl)⟩
  | @atom p hp =>
    have hp0 : 0 < p := by linarith
    have h : 0 ≤ (↑(p ^ (-d)) : ℂ) := by rw [zero_le_real]; positivity
    have h' : 0 ≤ 1 - (↑(p ^ (-d)) : ℂ) := by
      rw [← ofReal_one, ← ofReal_sub, zero_le_real]
      exact sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hp.le (by linarith))
    simp only [neg_add, Real.rpow_add hp0, ofReal_mul]
    refine ⟨(Good.atom hp).mul (.const h), ?_⟩
    simp only [← mul_one_sub]
    exact (Good.atom hp).mul (.const h')
  | add _ _ ih ik =>
    refine ⟨ih.1.add ik.1, ?_⟩
    simp only [add_sub_add_comm]
    exact ih.2.add ik.2
  | @mul f g hf hg ih ik =>
    refine ⟨ih.1.mul ik.1, ?_⟩
    convert (ih.2.mul hg).add (ih.1.mul ik.2) using 1
    funext x
    ring
  | @lim ι l inst u f P he hu ht ih =>
    refine ⟨.lim (l := l) (u := fun i x => u i (x+d)) he ?_ (fun x hx => ht _ (by linarith)),
      .lim (l := l) (u := fun i x => u i x - u i (x+d)) he ?_
        (fun x hx => (ht x hx).sub (ht _ (by linarith)))⟩
    · exact fun i hi => (ih i hi).1
    · exact fun i hi => (ih i hi).2

lemma Good.pow (hf : Good X f) (n : ℕ) : Good X (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma Good.sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℂ} (h : ∀ i, Good X (u i)) :
    Good X (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const le_rfl
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma Good.prod {ι : Type} (s : Finset ι) {u : ι → ℝ → ℂ} (h : ∀ i, Good X (u i)) :
    Good X (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const zero_le_one
  | insert i s hi ih => simp only [Finset.prod_insert hi]; exact (h i).mul ih

lemma Good.series {u : ℕ → ℝ → ℂ} (h : ∀ i, Good X (u i))
    (ht : ∀ x, X < x → HasSum (fun i => u i x) (f x)) : Good X f :=
  .lim (l := atTop) (u := fun s x => ∑ i ∈ s, u i x)
    (.of_forall fun _ => True.intro) (fun s _ => Good.sum s h) ht

lemma Good.alt {F : ℂ → ℂ} (h : Good X (fun x => F x)) (hf : Differentiable ℂ F)
    (n : ℕ) : Good X (fun x => (-1)^n * iteratedDeriv n F x) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine .lim (l := 𝓝[>] (0 : ℝ))
      (u := fun d x => (↑d : ℂ)⁻¹ * ((-1)^n * iteratedDeriv n F x -
        (-1)^n * iteratedDeriv n F (↑(x+d)))) (P := fun d => 0 < d) self_mem_nhdsWithin ?_ ?_
    · intro d hd
      exact (Good.const (inv_nonneg.mpr (by rw [zero_le_real]; exact le_of_lt hd))).mul
        (ih.shiftDiff hd).2
    intro x hx
    have ha : DifferentiableAt ℂ (iteratedDeriv n F) (x : ℂ) :=
      (hf.contDiff.differentiable_iteratedDeriv' n _) 
    have ht := (ha.hasDerivAt.comp_ofReal.const_mul ((-1 : ℂ)^n)).tendsto_slope_zero_right.neg
    rw [iteratedDeriv_succ, pow_succ, mul_neg_one, neg_mul] 
    apply ht.congr'
    filter_upwards with d
    simp only [real_smul, ofReal_inv, ← mul_neg, neg_sub]

end ShimBoundary
