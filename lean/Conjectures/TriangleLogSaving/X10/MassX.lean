import Conjectures.TriangleLogSaving.X10.BaseX

noncomputable section
namespace X10.Intp
open Finset Polynomial
open scoped Classical

def mass (u : ℝ) (p : ℝ[X]) : ℝ := ∑ i ∈ p.support, |p.coeff i| * u^i

lemma mass_nonneg {u : ℝ} (hu : 0 ≤ u) (p : ℝ[X]) : 0 ≤ mass u p := by
  exact sum_nonneg (fun i _ => by positivity)

lemma mass_eq (u : ℝ) (p : ℝ[X]) (s : Finset ℕ) (h : p.support ⊆ s) :
    mass u p = ∑ i ∈ s, |p.coeff i| * u^i := by
  exact sum_subset h (fun i _ hi => by
    rw [mem_support_iff,not_not] at hi
    simp [hi])

lemma mass_scale (u x : ℝ) (p : ℝ[X]) : mass u (C x * p) = |x| * mass u p := by
  rw [mass_eq u _ p.support (by
    intro i hi
    simp only [mem_support_iff,coeff_C_mul,mul_ne_zero_iff] at hi ⊢
    exact hi.2), mass, mul_sum]
  exact sum_congr rfl (fun i _ => by rw [coeff_C_mul,abs_mul,mul_assoc])

lemma mass_shift (u : ℝ) (p : ℝ[X]) (j : ℕ) :
    mass u (p * X^j) = mass u p * u^j := by
  rw [mass_eq u _ (p.support.image (·+j)) (by
    intro i hi
    rw [mem_support_iff, coeff_mul_X_pow'] at hi
    split at hi
    · rename_i h
      exact mem_image.mpr ⟨_,mem_support_iff.mpr hi,Nat.sub_add_cancel h⟩
    · contradiction),sum_image (by exact fun _ _ _ _ h => Nat.add_right_cancel h),
    mass,sum_mul]
  exact sum_congr rfl (fun i _ => by rw [coeff_mul_X_pow, pow_add, mul_assoc])

@[simp] lemma mass_zero (u : ℝ) : mass u 0 = 0 := by simp [mass]
@[simp] lemma mass_one (u : ℝ) : mass u 1 = 1 := by
  rw [mass_eq u _ {0} (by
    intro i hi
    by_contra he
    simp only [mem_singleton] at he
    rw [mem_support_iff, coeff_one, ite_eq_right he] at hi
    contradiction),sum_singleton,coeff_one]
  simp
@[simp] lemma mass_C (u x : ℝ) : mass u (C x) = |x| := by
  simpa using mass_scale u x 1
@[simp] lemma mass_Xpow (u : ℝ) (j : ℕ) : mass u (X^j) = u^j := by
  simpa using mass_shift u 1 j
@[simp] lemma mass_X (u : ℝ) : mass u X = u := by simpa using mass_Xpow u 1

lemma mass_add {u : ℝ} (hu : 0 ≤ u) (p q : ℝ[X]) :
    mass u (p+q) ≤ mass u p + mass u q := by
  rw [mass_eq u _ (p.support ∪ q.support) support_add,
      mass_eq u p _ (subset_union_left (s₂ := q.support)),
      mass_eq u q _ (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum (fun i _ => by rw [coeff_add,← add_mul]; gcongr; exact abs_add_le _ _)

lemma mass_sub {u : ℝ} (hu : 0 ≤ u) (p q : ℝ[X]) :
    mass u (p-q) ≤ mass u p + mass u q := by
  rw [sub_eq_add_neg]
  exact (mass_add hu _ _).trans_eq (by simp [mass])

lemma mass_sum {ι : Type} {u : ℝ} (hu : 0 ≤ u) (s : Finset ι) (f : ι → ℝ[X]) :
    mass u (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass u (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (mass_add hu _ _).trans (add_le_add le_rfl ih)

lemma mass_mul {u : ℝ} (hu : 0 ≤ u) (p q : ℝ[X]) :
    mass u (p*q) ≤ mass u p * mass u q := by
  conv_lhs => rw [q.as_sum_support_C_mul_X_pow, mul_sum]
  refine (mass_sum hu _ _).trans_eq ?_
  conv_rhs => arg 2; unfold mass
  rw [mul_sum]
  exact sum_congr rfl (fun i _ => by
    rw [← mul_assoc,mul_comm p,mass_shift,mass_scale]; ring)

lemma mass_prod {ι : Type} {u : ℝ} (hu : 0 ≤ u) (s : Finset ι) (f : ι → ℝ[X]) :
    mass u (∏ i ∈ s, f i) ≤ ∏ i ∈ s, mass u (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (mass_mul hu _ _).trans (mul_le_mul_of_nonneg_left ih (mass_nonneg hu _))

lemma mass_val {u z : ℝ} (p : ℝ[X]) (hz : |z| ≤ u) : |p.eval z| ≤ mass u p := by
  rw [eval_eq_sum, Polynomial.sum, mass]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum (fun i _ => by rw [abs_mul,abs_pow]; gcongr)

lemma mass_tail {u z a : ℝ} (p : ℝ[X]) (t : ℕ) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : |z| ≤ u*a) :
    |p.eval z - ∑ i ∈ p.support.filter (· < t), p.coeff i * z^i|
      ≤ a^t * mass u p := by
  rw [eval_eq_sum,Polynomial.sum,← sum_filter_add_sum_filter_not _ (· < t), add_sub_cancel_left,mass,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun i : ℕ => ¬ i < t) p.support)
    (fun i _ _ => by positivity))
  refine sum_le_sum (fun i hi => ?_)
  have hit := le_of_not_gt (mem_filter.mp hi).2
  rw [abs_mul,abs_pow]
  calc
    _ ≤ |p.coeff i| * (u*a)^i := by gcongr
    _ = a^i * (|p.coeff i| * u^i) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha ha' hit) (by positivity)

end X10.Intp
end
