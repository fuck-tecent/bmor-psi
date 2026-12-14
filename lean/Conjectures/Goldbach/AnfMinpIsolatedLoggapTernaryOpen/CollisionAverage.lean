import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.CollisionProduct

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators

private lemma coprime_primeProduct {p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hS : ∀ q ∈ S, q.Prime) (hpS : p ∉ S) : p.Coprime (∏ q ∈ S, q) := by
  refine Nat.Coprime.prod_right ?_
  intro q hq
  exact (Nat.coprime_primes hp (hS q hq)).mpr (fun h => hpS (h.symm ▸ hq))

private lemma primeProduct_dvd_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (m : ℕ) :
    (∏ p ∈ S, p) ∣ m ↔ ∀ p ∈ S, p ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have htail : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp := hS p (mem_insert_self p S)
    rw [prod_insert hpS, forall_mem_insert]
    refine ⟨fun h => ⟨(dvd_mul_right p _).trans h, (ih htail).mp ((dvd_mul_left _ p).trans h)⟩, ?_⟩
    rintro ⟨hpm, hSm⟩
    exact (coprime_primeProduct hp htail hpS).mul_dvd_of_dvd_of_dvd hpm ((ih htail).mpr hSm)

private lemma primeProduct_dvd_int_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (m : ℤ) :
    ((↑(∏ p ∈ S, p) : ℤ) ∣ m) ↔ ∀ p ∈ S, (p : ℤ) ∣ m := by
  simp only [Int.natCast_dvd, primeProduct_dvd_iff hS]

private lemma totient_primeProduct_cast {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((Nat.totient (∏ p ∈ S, p) : ℕ) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have htail : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hp := hS p (mem_insert_self p S)
    rw [prod_insert hpS, Nat.totient_mul (coprime_primeProduct hp htail hpS),
      Nat.cast_mul, Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one,
      ih htail, prod_insert hpS]

private lemma sum_nonempty_subset_products (P : Finset ℕ) (w : ℕ → ℝ) :
    (∑ S ∈ P.powerset.erase ∅, ∏ p ∈ S, w p) = (∏ p ∈ P, (1 + w p)) - 1 := by
  have h := Finset.sum_erase_add P.powerset (fun S : Finset ℕ => ∏ p ∈ S, w p)
    (Finset.mem_powerset.mpr (Finset.empty_subset P))
  rw [Finset.prod_empty, ← Finset.prod_one_add] at h
  linarith

private lemma collisionError_eq_divisor_indicator {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (A : ℝ) (m : ℤ) :
    collisionError P A m =
      ∑ S ∈ P.powerset.erase ∅,
        if ((↑(∏ p ∈ S, p) : ℤ) ∣ m) then A ^ S.card / (∏ p ∈ S, (p : ℝ)) else 0 := by
  classical
  rw [collisionError_eq_sum_prime_subsets, ← Finset.sum_filter]
  congr 1
  ext S
  simp only [mem_filter, mem_erase, mem_powerset]
  constructor
  · rintro ⟨hne, hS⟩
    have hmem : ∀ p ∈ S, p ∈ P ∧ (p : ℤ) ∣ m := fun p hp => mem_filter.mp (hS hp)
    exact ⟨⟨hne, fun p hp => (hmem p hp).1⟩,
      (primeProduct_dvd_int_iff (fun p hp => hP p (hmem p hp).1) m).mpr
        (fun p hp => (hmem p hp).2)⟩
  · rintro ⟨⟨hne, hS⟩, hdiv⟩
    refine ⟨hne, fun p hp => mem_filter.mpr ⟨hS hp, ?_⟩⟩
    exact (primeProduct_dvd_int_iff (fun p hp => hP p (hS hp)) m).mp hdiv p hp



theorem sum_collisionError_le_products {ι : Type*} (T : Finset ι)
    (m : ι → ℤ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {A X R : ℝ} (hA : 0 ≤ A)
    (hcount : ∀ S ∈ P.powerset.erase ∅,
      ((T.filter (fun q => ((↑(∏ p ∈ S, p) : ℤ) ∣ m q))).card : ℝ) ≤
        X / (Nat.totient (∏ p ∈ S, p) : ℝ) + R) :
    (∑ q ∈ T, collisionError P A (m q)) ≤
      X * ((∏ p ∈ P, (1 + A / ((p : ℝ) * ((p : ℝ) - 1)))) - 1) +
      R * ((∏ p ∈ P, (1 + A / (p : ℝ))) - 1) := by
  classical
  let w (S : Finset ℕ) : ℝ := A ^ S.card / (∏ p ∈ S, (p : ℝ))
  let D := P.powerset.erase ∅
  have hw (S : Finset ℕ) : 0 ≤ w S :=
    div_nonneg (pow_nonneg hA _) (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p)
  have hsum (S : Finset ℕ) :
      (∑ q ∈ T, if ((↑(∏ p ∈ S, p) : ℤ) ∣ m q) then w S else 0) =
        ((T.filter (fun q => ((↑(∏ p ∈ S, p) : ℤ) ∣ m q))).card : ℝ) * w S := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hprincipal (S : Finset ℕ) (hS : S ∈ D) :
      (X / (Nat.totient (∏ p ∈ S, p) : ℝ)) * w S =
        X * ∏ p ∈ S, A / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have hsub := mem_powerset.mp (mem_erase.mp hS).2
    rw [totient_primeProduct_cast (fun p hp => hP p (hsub hp)), Finset.prod_div_distrib,
      Finset.prod_const, Finset.prod_mul_distrib]
    simp only [w, div_eq_mul_inv, mul_inv_rev]
    ring
  have hremainder (S : Finset ℕ) : R * w S = R * ∏ p ∈ S, A / (p : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const]
  calc
    _ = ∑ S ∈ D, ((T.filter (fun q => ((↑(∏ p ∈ S, p) : ℤ) ∣ m q))).card : ℝ) * w S := by
      simp_rw [collisionError_eq_divisor_indicator hP A]
      change (∑ q ∈ T, ∑ S ∈ D, if ((↑(∏ p ∈ S, p) : ℤ) ∣ m q) then w S else 0) = _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun S _ => hsum S)
    _ ≤ ∑ S ∈ D, (X / (Nat.totient (∏ p ∈ S, p) : ℝ) + R) * w S := by
      exact Finset.sum_le_sum (fun S hS => mul_le_mul_of_nonneg_right (hcount S hS) (hw S))
    _ = ∑ S ∈ D, (X * (∏ p ∈ S, A / ((p : ℝ) * ((p : ℝ) - 1))) +
          R * (∏ p ∈ S, A / (p : ℝ))) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [add_mul, hprincipal S hS, hremainder]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact congrArg₂ (fun a b : ℝ => X * a + R * b)
        (sum_nonempty_subset_products P _) (sum_nonempty_subset_products P _)

lemma sum_inverse_mul_pred_le {P : Finset ℕ} {B : ℕ}
    (hB : 0 < B) (hP : ∀ p ∈ P, B < p) :
    (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 / (B : ℝ) := by
  classical
  let f (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))
  let N := P.sup id
  have hsub : P ⊆ Ioc B (max B N) := by
    intro p hp
    exact mem_Ioc.mpr ⟨hP p hp, (le_sup (f := id) hp).trans (le_max_right _ _)⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := f) (by
    intro p hp _
    have hp' := (mem_Ioc.mp hp).1
    have ht : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr ht)))
  have htel (k : ℕ) (hk : B ≤ k) :
      (∑ p ∈ Ioc B k, f p) = 1 / (B : ℝ) - 1 / (k : ℝ) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : B ≤ k
      · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (hB.trans_le h)
        rw [Finset.sum_Ioc_succ_top h, ih h]
        simp only [f, Nat.cast_succ]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hloc : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 - 1)) =
            1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
          rw [add_sub_cancel_right]
          field_simp [hkpos.ne', hk1.ne']
          ring
        rw [hloc]
        ring
      · have heq : k + 1 = B := by omega
        simp [heq]
  exact hle.trans ((htel _ (le_max_left _ _)).trans_le
    (sub_le_self _ (by positivity)))


theorem sum_collisionError_le {ι : Type*} (T : Finset ι) (m : ι → ℤ) (P : Finset ℕ)
    {B : ℕ} (hB : 0 < B) (hP : ∀ p ∈ P, p.Prime) (hPcut : ∀ p ∈ P, B < p)
    {A X R : ℝ} (hA : 0 ≤ A) (hsmall : A ≤ (B : ℝ) / 2) (hX : 0 ≤ X) (hR : 0 ≤ R)
    (hcount : ∀ S ∈ P.powerset.erase ∅,
      ((T.filter (fun q => ((↑(∏ p ∈ S, p) : ℤ) ∣ m q))).card : ℝ) ≤
        X / (Nat.totient (∏ p ∈ S, p) : ℝ) + R) :
    (∑ q ∈ T, collisionError P A (m q)) ≤
      2 * X * A / (B : ℝ) + R * (Real.exp (A * ∑ p ∈ P, 1 / (p : ℝ)) - 1) := by
  have hBpos : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hsum := sum_inverse_mul_pred_le hB hPcut
  have hprincipal :
      (∏ p ∈ P, (1 + A / ((p : ℝ) * ((p : ℝ) - 1)))) ≤ 1 + 2 * (A / (B : ℝ)) := by
    have hprod : (∏ p ∈ P, (1 + A / ((p : ℝ) * ((p : ℝ) - 1)))) ≤
        Real.exp (∑ p ∈ P, A / ((p : ℝ) * ((p : ℝ) - 1))) := by
      apply Real.prod_one_add_le_exp_sum
      intro p
      by_cases hp : p = 0
      · simp [hp]
      · have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hp)
        exact div_nonneg hA (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hp1))
    refine hprod.trans (le_trans (b := Real.exp (A / (B : ℝ))) ?_ ?_)
    · apply Real.exp_le_exp.mpr
      simp_rw [div_eq_mul_inv]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hsum) hA
    · have hn : 0 ≤ A / (B : ℝ) := div_nonneg hA hBpos.le
      have hu : A / (B : ℝ) ≤ 1 / 2 := (div_le_iff₀ hBpos).mpr (by linarith)
      refine (Real.exp_bound_div_one_sub_of_interval hn (by linarith)).trans ?_
      apply (div_le_iff₀ (show 0 < 1 - A / (B : ℝ) by linarith)).2
      nlinarith [mul_nonneg hn (show 0 ≤ 1 - 2 * (A / (B : ℝ)) by linarith)]
  have herror : (∏ p ∈ P, (1 + A / (p : ℝ))) ≤
      Real.exp (A * ∑ p ∈ P, 1 / (p : ℝ)) := by
    simp_rw [div_eq_mul_inv, one_mul, Finset.mul_sum]
    exact Real.prod_one_add_le_exp_sum _ (fun p => mul_nonneg hA (inv_nonneg.mpr (Nat.cast_nonneg p)))
  refine (sum_collisionError_le_products T m P hP hA hcount).trans ?_
  calc
    _ ≤ X * ((1 + 2 * (A / (B : ℝ))) - 1) +
        R * (Real.exp (A * ∑ p ∈ P, 1 / (p : ℝ)) - 1) := by gcongr
    _ = _ := by ring

end Goldbach.IsolatedLoggap
