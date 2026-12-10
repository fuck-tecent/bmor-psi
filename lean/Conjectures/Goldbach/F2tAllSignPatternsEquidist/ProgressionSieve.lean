import Mathlib

open Polynomial
open scoped BigOperators

namespace F2tSift

abbrev A := Polynomial (ZMod 2)

private theorem rem_eq_iff_dvd (m x y : A) (hm : m.Monic) :
    x %ₘ m = y %ₘ m ↔ m ∣ x - y := by
  rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hm]

noncomputable def sift {ι : Type*} (xs : Finset ι) (z : ι → A) (w : ι → ℝ)
    (bad : A → Finset A) (s : Finset A) (condition : ι → Prop) : ℝ := by
  classical
  exact ∑ x ∈ xs, if condition x ∧ (∀ P ∈ s, z x %ₘ (P^2) ∉ bad P) then w x else 0

private theorem split {ι : Type*} (xs : Finset ι) (z : ι → A) (w : ι → ℝ)
    (bad : A → Finset A) (s : Finset A) (P : A) (cond : ι → Prop) :
    sift xs z w bad (insert P s) cond = sift xs z w bad s cond -
      ∑ b ∈ bad P, sift xs z w bad s (fun x => cond x ∧ z x %ₘ (P^2) = b) := by
  classical
  unfold sift
  rw [Finset.sum_comm (s := bad P) (t := xs), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : cond x
  · by_cases hs : ∀ p ∈ s, z x %ₘ (p^2) ∉ bad p
    · have hb : (∀ p ∈ s, z x %ₘ (p^2) ∉ bad p) = True := propext (iff_true_intro hs)
      by_cases hp : z x %ₘ (P^2) ∈ bad P <;>
        simp only [Finset.forall_mem_insert, hb, and_true, h, true_and, ite_true] <;>
        simp [hp]
    · have hb : (∀ p ∈ s, z x %ₘ (p^2) ∉ bad p) = False := propext (iff_false_intro hs)
      simp only [Finset.forall_mem_insert, hb, and_false, ite_false, Finset.sum_const_zero, sub_zero]
  · simp [h]

noncomputable def penalty (Q : A) : ℝ := ((Q.natDegree : ℝ) + 1) * (1/2:ℝ)^Q.natDegree

noncomputable def factor (P : A) : ℝ := (((2*P.natDegree : ℕ) : ℝ) + 1) * (1/2:ℝ)^(2*P.natDegree)

private theorem sqdegree (Q P : A) (hQ : Q.Monic) (hP : P.Monic) :
    (Q * P^2).natDegree = Q.natDegree + 2*P.natDegree := by
  rw [Polynomial.natDegree_mul hQ.ne_zero (pow_ne_zero 2 hP.ne_zero), Polynomial.natDegree_pow]

theorem penalty_mul_sq_le (Q P : A) (hQ : Q.Monic) (hP : P.Monic) :
    penalty (Q * P^2) ≤ penalty Q * factor P := by
  unfold penalty factor
  rw [sqdegree Q P hQ hP, pow_add]
  push_cast
  have h : (Q.natDegree:ℝ) + 2*P.natDegree + 1 ≤
      (Q.natDegree+1:ℝ)*(2*P.natDegree+1) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Q.natDegree)
      (Nat.cast_nonneg (α := ℝ) P.natDegree)]
  calc
    _ ≤ ((Q.natDegree+1:ℝ)*(2*P.natDegree+1)) *
        ((1/2:ℝ)^Q.natDegree * (1/2:ℝ)^(2*P.natDegree)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

private theorem intersect_class (Q P a b y : A) (hP : P.Monic) (hc : IsCoprime Q P)
    (hy : Q ∣ y-a) (hr : y %ₘ P^2 = b) (x : A) :
    (Q ∣ x-a ∧ x %ₘ P^2 = b) ↔ Q * P^2 ∣ x-y := by
  have first : Q ∣ x-a ↔ Q ∣ x-y := by
    constructor
    · intro h
      convert dvd_sub h hy using 1
      ring
    · intro h
      convert dvd_add h hy using 1
      ring
  rw [first, ← hr, rem_eq_iff_dvd (P^2) x y (hP.pow 2)]
  exact ⟨fun h => hc.pow_right.mul_dvd h.1 h.2, fun h =>
    ⟨dvd_trans (dvd_mul_right Q (P^2)) h, dvd_trans (dvd_mul_left (P^2) Q) h⟩⟩

set_option maxHeartbeats 800000 in
theorem sift_bound {ι : Type*} (xs : Finset ι) (z : ι → A) (w : ι → ℝ)
    (bad : A → Finset A) (D : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (base : ∀ (Q a : A), Q.Monic → Q.natDegree ≤ D →
      |sift xs z w bad ∅ (fun x => Q ∣ z x-a)| ≤ C * penalty Q)
    (s : Finset A) (mono : ∀ P ∈ s, P.Monic)
    (cop : ∀ P ∈ s, ∀ R ∈ s, P ≠ R → IsCoprime P R)
    (Q a : A) (hQ : Q.Monic) (hQs : ∀ P ∈ s, IsCoprime Q P)
    (hLim : Q.natDegree + ∑ P ∈ s, 2*P.natDegree ≤ D) :
    |sift xs z w bad s (fun x => Q ∣ z x-a)| ≤ C * penalty Q *
      ∏ P ∈ s, (1 + ((bad P).card : ℝ) * factor P) := by
  classical
  induction s using Finset.induction_on generalizing Q a with
  | empty => simpa using base Q a hQ (by simpa using hLim)
  | @insert P t hPt ih =>
    have mono' : ∀ p ∈ t, p.Monic := fun p hp => mono p (Finset.mem_insert_of_mem hp)
    have cop' : ∀ p ∈ t, ∀ r ∈ t, p ≠ r → IsCoprime p r :=
      fun p hp r hr => cop p (Finset.mem_insert_of_mem hp) r (Finset.mem_insert_of_mem hr)
    have Qcop' : ∀ p ∈ t, IsCoprime Q p := fun p hp => hQs p (Finset.mem_insert_of_mem hp)
    have hP : P.Monic := mono P (Finset.mem_insert_self ..)
    have QP : IsCoprime Q P := hQs P (Finset.mem_insert_self ..)
    have QpMono := hQ.mul (hP.pow 2)
    have QpCop : ∀ p ∈ t, IsCoprime (Q*P^2) p := by
      intro p hp
      apply (Qcop' p hp).mul_left
      exact (cop P (Finset.mem_insert_self ..) p (Finset.mem_insert_of_mem hp)
        (fun h => hPt (h ▸ hp))).pow_left
    rw [Finset.sum_insert hPt] at hLim
    have QtLim : Q.natDegree + ∑ p ∈ t, 2*p.natDegree ≤ D := by omega
    have QpLim : (Q*P^2).natDegree + ∑ p ∈ t, 2*p.natDegree ≤ D := by
      rw [sqdegree Q P hQ hP]; omega
    let M : ℝ := ∏ p ∈ t, (1 + ((bad p).card:ℝ) * factor p)
    have Mnn : 0 ≤ M := by unfold M factor; positivity
    have pn (q : A) : 0 ≤ penalty q := by unfold penalty; positivity
    have child (b : A) :
        |sift xs z w bad t (fun x => Q ∣ z x-a ∧ z x %ₘ P^2 = b)| ≤
        C * penalty (Q*P^2) * M := by
      by_cases witness : ∃ y : ι, Q ∣ z y-a ∧ z y %ₘ P^2 = b
      · obtain ⟨y,hy,hr⟩ := witness
        have e : (fun x : ι => Q ∣ z x-a ∧ z x %ₘ P^2 = b) =
            (fun x : ι => Q*P^2 ∣ z x-z y) := funext fun x =>
          propext (intersect_class Q P a b (z y) hP QP hy hr (z x))
        rw [e]; exact ih mono' cop' (Q*P^2) (z y) QpMono QpCop QpLim
      · have hzero : sift xs z w bad t (fun x => Q ∣ z x-a ∧ z x %ₘ P^2 = b) = 0 := by
          unfold sift
          refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => witness ⟨x,h.1⟩
        rw [hzero, abs_zero]
        exact mul_nonneg (mul_nonneg hC (pn _)) Mnn
    rw [split, Finset.prod_insert hPt]
    change |sift xs z w bad t _ - ∑ b ∈ bad P, sift xs z w bad t _| ≤
      C * penalty Q * ((1 + ((bad P).card:ℝ) * factor P) * M)
    have hsum := (Finset.abs_sum_le_sum_abs
      (fun b => sift xs z w bad t (fun x => Q ∣ z x-a ∧ z x %ₘ P^2 = b)) (bad P)).trans
      (Finset.sum_le_sum (fun b _ => child b))
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hmain := ih mono' cop' Q a hQ Qcop' QtLim
    calc
      _ ≤ |sift xs z w bad t (fun x => Q ∣ z x-a)| +
        |∑ b ∈ bad P, sift xs z w bad t (fun x => Q ∣ z x-a ∧ z x %ₘ P^2 = b)| := by
          rw [sub_eq_add_neg]; exact (abs_add_le ..).trans_eq (by rw [abs_neg])
      _ ≤ C * penalty Q * M + ((bad P).card:ℝ)*(C*penalty (Q*P^2)*M) := add_le_add hmain hsum
      _ ≤ C * penalty Q * M + ((bad P).card:ℝ)*(C*(penalty Q*factor P)*M) := by
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (penalty_mul_sq_le Q P hQ hP) hC) Mnn)
          (Nat.cast_nonneg _))
      _ = _ := by ring

end F2tSift
