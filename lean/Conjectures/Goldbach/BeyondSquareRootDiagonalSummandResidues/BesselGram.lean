import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.BesselMeans

/- A real weighted Gram estimate for a finite collection of finitely supported
functions. The coefficient of the diagonal is paid only once in the row sum. -/
namespace GBDiag.Bessel
open Finset Function
open scoped BigOperators
noncomputable section

theorem sum_nn {s : Finset ℤ} (F : ℤ → ℝ) {V : ℤ → ℝ} (hV : ∀ x, 0 < V x) :
    0 ≤ ∑ x ∈ s, F x ^ 2 / V x :=
  Finset.sum_nonneg fun x _ => div_nonneg (sq_nonneg _) (hV x).le

theorem cs (s : Finset ℤ) {F V D : ℤ → ℝ}
    (hf : ∀ x, x ∉ s → F x = 0) (hV : ∀ x, 0 < V x) (hD : HasFiniteSupport D) :
    pair F D ^ 2 ≤ (∑ x ∈ s, F x ^ 2 / V x) * weighted V D D := by
  have hg : HasFiniteSupport (fun x => V x * (D x * D x)) :=
    (hD.mul_left D).mul_right V
  let t := s ∪ (show (support (fun x => V x * (D x * D x))).Finite from hg).toFinset
  have hst : s ⊆ t := subset_union_left
  rw [pair, finsum_of_sub s (fun x hx => by rw [hf x hx, zero_mul])]
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (f := fun x => F x ^ 2 / V x) (g := fun x => V x * (D x * D x))
    (fun x _ => div_nonneg (sq_nonneg _) (hV x).le)
    (fun x _ => mul_nonneg (hV x).le (mul_self_nonneg _)) ?_).trans ?_
  · intro x _
    have hp := hV x
    exact le_of_eq (by field_simp)
  · apply mul_le_mul_of_nonneg_left _ (sum_nn F hV)
    unfold weighted
    rw [finsum_of_sub t ?_]
    · exact sum_le_sum_of_subset_of_nonneg hst
        (fun x _ _ => mul_nonneg (hV x).le (mul_self_nonneg _))
    · intro x hx
      by_contra he
      apply hx
      apply mem_union_right
      simpa only [Set.Finite.mem_toFinset, Function.mem_support] using he

theorem cs_bound (s : Finset ℤ) {F V D : ℤ → ℝ} {K : ℝ}
    (hf : ∀ x, x ∉ s → F x = 0) (hV : ∀ x, 0 < V x) (hD : HasFiniteSupport D)
    (hK : 0 ≤ K) (h : weighted V D D ≤ K * pair F D) :
    pair F D ≤ K * (∑ x ∈ s, F x ^ 2 / V x) := by
  have hs := sum_nn (s := s) F hV
  rcases le_or_gt (pair F D) 0 with h0 | h0
  · exact h0.trans (mul_nonneg hK hs)
  · apply le_of_mul_le_mul_right _ h0
    rw [← sq]
    exact (cs s hf hV hD).trans
      ((mul_le_mul_of_nonneg_left h hs).trans (by rw [mul_left_comm, ← mul_assoc]))

variable {ι : Type*}

def bundle (I : Finset ι) (D : ι → ℤ → ℝ) (x : ℤ) : ℝ := ∑ i ∈ I, D i x

theorem finite_bundle (I : Finset ι) {D : ι → ℤ → ℝ} (hD : ∀ i, HasFiniteSupport (D i)) :
    HasFiniteSupport (bundle I D) := HasFiniteSupport.sum hD I

theorem pair_bundle (I : Finset ι) (F : ℤ → ℝ) {D : ι → ℤ → ℝ}
    (hD : ∀ i, HasFiniteSupport (D i)) :
    pair F (bundle I D) = ∑ i ∈ I, pair F (D i) := by
  simp only [pair, bundle, Finset.mul_sum]
  exact finsum_sum_comm I _ fun i _ => (hD i).mul_right F

theorem weighted_bundle (I : Finset ι) (V : ℤ → ℝ) {D : ι → ℤ → ℝ}
    (hD : ∀ i, HasFiniteSupport (D i)) :
    weighted V (bundle I D) (bundle I D) = ∑ i ∈ I, ∑ j ∈ I, weighted V (D i) (D j) := by
  have h (f : ℤ → ℝ) : weighted V f (bundle I D) = ∑ j ∈ I, weighted V f (D j) := by
    simp only [weighted, bundle, Finset.mul_sum]
    exact finsum_sum_comm I _ fun i _ => ((hD i).mul_right f).mul_right V
  refine Eq.trans ?_ (sum_congr rfl fun i _ => h (D i))
  have hleft (f : ℤ → ℝ) : weighted V (bundle I D) f = ∑ i ∈ I, weighted V (D i) f := by
    simp only [weighted, bundle, Finset.sum_mul, Finset.mul_sum]
    exact finsum_sum_comm I _ fun i _ => ((hD i).mul_left f).mul_right V
  exact hleft _

theorem gram_sum [DecidableEq ι] (I : Finset ι) (g : ι → ℝ) (A B : ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ((if i = j then A * g i else 0) + B * (g i + g j))) =
      (A + 2 * (I.card:ℝ) * B) * ∑ i ∈ I, g i := by
  simp only [sum_add_distrib, sum_ite_eq, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl (g := fun i => A * g i) (fun i hi => by simp [hi])]
  rw [← mul_sum]
  ring

theorem gram_bound [DecidableEq ι] (s : Finset ℤ) (I : Finset ι)
    {F V : ℤ → ℝ} (D : ι → ℤ → ℝ) (g : ι → ℝ) (A B : ℝ)
    (hf : ∀ x, x ∉ s → F x = 0) (hV : ∀ x, 0 < V x)
    (hD : ∀ i, HasFiniteSupport (D i))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ i ∈ I, pair F (D i) = g i)
    (hG : ∀ i ∈ I, ∀ j ∈ I, weighted V (D i) (D j) ≤
      (if i = j then A * g i else 0) + B * (g i + g j)) :
    (∑ i ∈ I, g i) ≤
      (A + 2 * (I.card:ℝ) * B) * (∑ x ∈ s, F x ^ 2 / V x) := by
  have heq := (pair_bundle I F hD).trans (sum_congr rfl hp)
  rw [← heq]
  apply cs_bound s hf hV (finite_bundle I hD) (by positivity)
  rw [heq, weighted_bundle I V hD, ← gram_sum]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => hG i hi j hj

end
end GBDiag.Bessel
