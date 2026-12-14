import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.SiftMomentDefs

/-!
For each prime, split the local factor into its value off the event
and its jump on the event.  Iterating on the remaining primes gives
an error at most the original discrepancy times the product of the
local absolute coefficient sums.  In this application those sums are
at most three, hence at most the corresponding prime.
-/
noncomputable section
namespace PreGcd
open Finset
open scoped Classical

namespace Moment

variable {α : Type} (A : Finset α) (b : ℕ → α → Prop)
    (g u v : ℕ → ℝ)

private def test (S T : Finset ℕ) : ℝ :=
  ∑ x ∈ A with ∀ p ∈ S, b p x, ∏ p ∈ T, if b p x then u p else v p

private theorem test_insert (S T : Finset ℕ) (p : ℕ) (hp : p ∉ T) :
    test A b u v S (insert p T) = (u p - v p) * test A b u v (insert p S) T +
      v p * test A b u v S T := by
  simp only [test, sum_filter, prod_insert hp, mul_sum, ← sum_add_distrib,
    forall_mem_insert]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∀ q ∈ S, b q x
  · by_cases hx : b p x <;> simp [iff_true_intro h, hx]
    ring
  · simp [h]

private def predicted (V : ℝ) (S T : Finset ℕ) : ℝ :=
  V * (∏ p ∈ S, g p) * ∏ p ∈ T, ((u p - v p) * g p + v p)

private theorem predicted_insert (V : ℝ) (S T : Finset ℕ) (p : ℕ) (hp : p ∉ T) (hs : p ∉ S) :
    predicted g u v V S (insert p T) = (u p - v p) * predicted g u v V (insert p S) T +
      v p * predicted g u v V S T := by
  simp only [predicted, prod_insert hp, prod_insert hs]
  ring

private theorem induction_error {V ε : ℝ} (hε : 0 ≤ ε) {U : Finset ℕ}
    (hcnt : ∀ D ⊆ U,
      |(((A.filter fun x => ∀ p ∈ D, b p x).card:ℝ) - V * ∏ p ∈ D, g p)| ≤ ε)
    (hcoeff : ∀ p ∈ U, |u p - v p| + |v p| ≤ (p:ℝ))
    (T S : Finset ℕ) (ht : T ⊆ U) (hs : S ⊆ U) (hdis : Disjoint T S) :
    |test A b u v S T - predicted g u v V S T| ≤ (∏ p ∈ T, (p:ℝ)) * ε := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    simpa [test, predicted] using hcnt S hs
  | @insert p T hp ih =>
    have hpu := ht (mem_insert_self p T)
    have hps := disjoint_left.mp hdis (mem_insert_self p T)
    have ht' : T ⊆ U := fun q hq => ht (mem_insert_of_mem hq)
    have hdis' : Disjoint T S := disjoint_left.mpr fun q hq =>
      disjoint_left.mp hdis (mem_insert_of_mem hq)
    have hdis'' : Disjoint T (insert p S) :=
      disjoint_left.mpr fun q hq hqs => (mem_insert.mp hqs).elim
        (fun heq => hp (heq ▸ hq)) (disjoint_left.mp hdis' hq)
    have h₁ := ih (insert p S) ht' (insert_subset hpu hs) hdis''
    have h₂ := ih S ht' hs hdis'
    rw [test_insert A b u v S T p hp, predicted_insert g u v V S T p hp hps,
      prod_insert hp, add_sub_add_comm, ← mul_sub, ← mul_sub]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))) ?_
    rw [← add_mul, mul_assoc (p:ℝ)]
    exact mul_le_mul_of_nonneg_right (hcoeff p hpu) (by positivity)

private def factor (D E : Finset ℕ) (p : ℕ) (t : ℝ) : ℝ :=
  (if p ∈ D then t else 1) * (if p ∈ E then t else 1)

private theorem abs_factor (D E : Finset ℕ) (p : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |factor D E p t| ≤ 1 := by
  rw [factor, abs_mul]
  refine le_trans (mul_le_mul ?_ ?_ (abs_nonneg _) zero_le_one) (show (1:ℝ)*1 ≤ 1 by norm_num)
  · split
    · exact ht
    · simp
  · split
    · exact ht
    · simp

private theorem coeff (D E : Finset ℕ) (p : ℕ) (hp : 100 < p)
    {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1 / 2) :
    |factor D E p (-1) - factor D E p (t / (1-t))| + |factor D E p (t / (1-t))| ≤
      (p:ℝ) := by
  have ht' : |t / (1-t)| ≤ 1 := by
    have hu : 0 < 1 - t := by linarith
    rw [abs_of_nonneg (div_nonneg ht hu.le), div_le_iff₀ hu]
    linarith
  have h₁ := abs_factor D E p (t := -1) (by norm_num)
  have h₂ := abs_factor D E p ht'
  have hp' : (100:ℝ) < p := by exact_mod_cast hp
  exact le_trans (add_le_add (abs_sub _ _) le_rfl) (by linarith)

private theorem local_mean (D E : Finset ℕ) (p : ℕ) (hp : p ∈ D ∪ E)
    {t : ℝ} (ht : t ≤ 1 / 2) :
    (factor D E p (-1) - factor D E p (t / (1-t))) * t + factor D E p (t / (1-t)) =
      if p ∈ D ∩ E then t / (1-t) else 0 := by
  have hu : 0 < 1 - t := by linarith
  by_cases hD : p ∈ D <;> by_cases hE : p ∈ E <;>
    simp [factor, hD, hE] at hp ⊢ <;> field_simp <;> ring

private theorem averaged (D E : Finset ℕ) (V : ℝ) (h : ∀ p ∈ D ∪ E, g p ≤ 1 / 2) :
    predicted g (fun p => factor D E p (-1)) (fun p => factor D E p (g p / (1-g p)))
      V ∅ (D ∪ E) = if D = E then V * ∏ p ∈ D, g p / (1-g p) else 0 := by
  rw [predicted, prod_empty, mul_one]
  have ha := prod_congr (s₁ := D ∪ E) rfl (fun p hp => local_mean D E p hp (h p hp))
  rw [ha]
  by_cases heq : D = E
  · subst E
    simp only [union_idempotent, inter_self, eq_self, ite_true]
    exact congrArg (V * ·) (prod_congr rfl (fun p hp => by simp [hp]))
  · have hne : ∃ p ∈ D ∪ E, p ∉ D ∩ E := by
      by_contra! hsub
      exact heq (Subset.antisymm
        (fun p hp => (mem_inter.mp (hsub p (mem_union_left E hp))).2)
        (fun p hp => (mem_inter.mp (hsub p (mem_union_right D hp))).1))
    obtain ⟨p, hp, hpe⟩ := hne
    simp only [heq, ite_false]
    rw [prod_eq_zero hp (by simp [hpe]), mul_zero]

private theorem actual (D E : Finset ℕ) :
    test A b (fun p => factor D E p (-1)) (fun p => factor D E p (g p / (1-g p)))
      ∅ (D ∪ E) =
      ∑ x ∈ A, (∏ p ∈ D, siftFactor b g p x) * (∏ p ∈ E, siftFactor b g p x) := by
  simp only [test, notMem_empty, IsEmpty.forall_iff, implies_true, filter_true]
  refine sum_congr rfl fun x _ => ?_
  trans ∏ p ∈ D ∪ E, factor D E p (siftFactor b g p x)
  · exact prod_congr rfl fun p _ => by unfold siftFactor; split <;> rfl
  · simp only [factor, prod_mul_distrib]
    rw [prod_ite_mem _ D (fun p => siftFactor b g p x), prod_ite_mem _ E (fun p =>
      siftFactor b g p x), inter_eq_right.mpr subset_union_left,
        inter_eq_right.mpr subset_union_right]

private theorem budget {R : ℕ} {V z : ℝ} (hR : 2 ≤ R) (hV : 0 ≤ V)
    (hz : z ≤ (R:ℝ)^2) : z * (100 * V / (R:ℝ)^20) ≤ 100 * V / (R:ℝ)^10 := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hR₀ : 0 < (R:ℝ) := zero_lt_one.trans_le hR'
  calc
    _ ≤ (R:ℝ)^10 * (100 * V / (R:ℝ)^20) := by
      refine mul_le_mul_of_nonneg_right (hz.trans ?_) (by positivity)
      exact pow_le_pow_right₀ hR' (by decide)
    _ = _ := by field_simp

end Moment

open Moment

theorem sift_moment {α : Type} (A : Finset α) (b : ℕ → α → Prop) (P : Finset ℕ)
    (g : ℕ → ℝ) (R : ℕ) (V : ℝ)
    (hp : ∀ p ∈ P, p.Prime ∧ 100 < p ∧ 0 ≤ g p ∧ g p ≤ 4 / (p:ℝ))
    (hR : 2 ≤ R) (hV : 0 ≤ V)
    (hcnt : ∀ D ⊆ P, (∏ p ∈ D, p) ≤ R^2 →
      |(((A.filter fun x => ∀ p ∈ D, b p x).card:ℝ) - V * ∏ p ∈ D, g p)| ≤ 100 * V / (R:ℝ)^20)
    (D E : Finset ℕ) (hd : D ⊆ P) (he : E ⊆ P)
    (hdr : (∏ p ∈ D,p) ≤ R) (her : (∏ p ∈ E,p) ≤ R) :
    (∑ x ∈ A, (∏ p ∈ D, siftFactor b g p x) * (∏ p ∈ E, siftFactor b g p x)) ≤
      (if D = E then V * ∏ p ∈ D, g p / (1-g p) else 0) + 100 * V / (R:ℝ)^10
    := by
  have hU := union_subset hd he
  have hsmall (p : ℕ) (hu : p ∈ D ∪ E) : g p ≤ 1 / 2 := by
    obtain ⟨_, hp', _, hg⟩ := hp p (hU hu)
    have hq : (100:ℝ) < p := by exact_mod_cast hp'
    exact le_trans hg ((div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr (by linarith))
  have hsize : (∏ p ∈ D ∪ E, p) ≤ R^2 := by
    have hi : 1 ≤ ∏ p ∈ D ∩ E, p := prod_pos fun p hq =>
      (hp p (hd (mem_inter.mp hq).1)).1.pos
    refine le_trans (le_mul_of_one_le_right (Nat.zero_le _) hi) ?_
    rw [prod_union_inter, sq]
    exact Nat.mul_le_mul hdr her
  have hc (U : Finset ℕ) (hu : U ⊆ D ∪ E) :
      |(((A.filter fun x => ∀ p ∈ U, b p x).card:ℝ) - V * ∏ p ∈ U, g p)| ≤
        100 * V / (R:ℝ)^20 :=
    hcnt U (hu.trans hU) ((prod_le_prod_of_subset_of_one_le hu (fun p hq _ =>
      (hp p (hU hq)).1.one_le)).trans hsize)
  have hh := induction_error A b g (fun p => factor D E p (-1))
    (fun p => factor D E p (g p / (1-g p))) (by positivity) hc
    (fun p hq => coeff D E p (hp p (hU hq)).2.1 (hp p (hU hq)).2.2.1 (hsmall p hq))
    (D ∪ E) ∅ (Subset.refl _) (empty_subset _) (disjoint_empty_right _)
  rw [actual, averaged g D E V hsmall] at hh
  rw [add_comm, ← sub_le_iff_le_add]
  have hsize' : (∏ p ∈ D ∪ E, (p:ℝ)) ≤ (R:ℝ)^2 := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      (Nat.cast_le.mpr hsize : ((∏ p ∈ D ∪ E, p : ℕ):ℝ) ≤ ((R^2:ℕ):ℝ))
  exact le_trans (le_abs_self _) (hh.trans (budget hR hV hsize'))

end PreGcd
