import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

namespace Conjectures.Goldbach

lemma add_eq_zero_iff_eq {a b : Polynomial (ZMod 2)} (h : a + b = 0) : a = b := by
  ext n
  have hn := congrArg (fun p => p.coeff n) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hn
  have hz : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
  exact (hz _ _).mp hn


noncomputable def boxOf {n : ℕ} (c : Fin n → ZMod 2) : Polynomial (ZMod 2) :=
  ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

lemma coeff_boxOf {n : ℕ} (c : Fin n → ZMod 2) (k : ℕ) (hk : k < n) :
    (boxOf c).coeff k = c ⟨k, hk⟩ := by
  unfold boxOf
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  refine (Finset.sum_eq_single ⟨k, hk⟩ ?_ ?_).trans ?_
  · intro i _ hi
    have hne : k ≠ (i : ℕ) := fun h => hi (Fin.ext h.symm)
    rw [if_neg hne]
  · intro habs
    exact absurd (Finset.mem_univ _) habs
  · rw [if_pos rfl]

lemma boxOf_injective {n : ℕ} : Function.Injective (boxOf (n := n)) := by
  intro c c' h
  ext i
  have h1 := congrArg (fun q => q.coeff (i : ℕ)) h
  rw [coeff_boxOf c (i : ℕ) i.isLt, coeff_boxOf c' (i : ℕ) i.isLt] at h1
  exact h1

lemma natDegree_boxOf_le {n : ℕ} (c : Fin n → ZMod 2) :
    (boxOf c).natDegree ≤ n - 1 := by
  unfold boxOf
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  have hi : (i : ℕ) ≤ n - 1 := by have := i.isLt; omega
  exact (Polynomial.natDegree_C_mul_X_pow_le (c i) (i : ℕ)).trans hi

lemma add_eq_sub (P Q : Polynomial (ZMod 2)) : P + Q = P - Q := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub]
  have hz : ∀ x y : ZMod 2, x + y = x - y := by decide
  exact hz _ _

lemma sq_add_mul (A B β : Polynomial (ZMod 2)) : (A + β * B) ^ 2 = A ^ 2 + β ^ 2 * B ^ 2 := by
  rw [CharTwo.add_sq, mul_pow]

lemma mul_sq_add (β B : Polynomial (ZMod 2)) :
    (β ^ 2 + Polynomial.X) * B ^ 2 = β ^ 2 * B ^ 2 + Polynomial.X * B ^ 2 := add_mul _ _ _

lemma dup_sq_zero (β B : Polynomial (ZMod 2)) : β ^ 2 * B ^ 2 + β ^ 2 * B ^ 2 = 0 :=
  CharTwo.add_self_eq_zero _

lemma quad_identity (A B β : Polynomial (ZMod 2)) :
    A ^ 2 + Polynomial.X * B ^ 2 = (A + β * B) ^ 2 + (β ^ 2 + Polynomial.X) * B ^ 2 := by
  rw [sq_add_mul, mul_sq_add]
  calc A ^ 2 + Polynomial.X * B ^ 2
      = A ^ 2 + (β ^ 2 * B ^ 2 + β ^ 2 * B ^ 2) + Polynomial.X * B ^ 2 := by
          rw [dup_sq_zero, add_zero]
    _ = A ^ 2 + β ^ 2 * B ^ 2 + (β ^ 2 * B ^ 2 + Polynomial.X * B ^ 2) := by abel

lemma quad_split {p β A B : Polynomial (ZMod 2)}
    (h1 : p ∣ (A + β * B)) (h2 : p ∣ (β ^ 2 - Polynomial.X)) :
    p ∣ (A ^ 2 + Polynomial.X * B ^ 2) := by
  have h2' : p ∣ (β ^ 2 + Polynomial.X) := by
    have hsub : β ^ 2 + Polynomial.X = β ^ 2 - Polynomial.X := add_eq_sub _ _
    rw [hsub]; exact h2
  have hsq' : p ∣ (A + β * B) ^ 2 := by
    have he : (A + β * B) ^ 2 = (A + β * B) * (A + β * B) := sq (A + β * B)
    rw [he]
    exact dvd_mul_of_dvd_left h1 (A + β * B)
  have hmul : p ∣ (β ^ 2 + Polynomial.X) * B ^ 2 := dvd_mul_of_dvd_left h2' (B ^ 2)
  rw [quad_identity]
  exact dvd_add hsq' hmul

theorem F2tKernelSubgroupInjectivity :
    ∀ (tu : ℕ) (p β : Polynomial (ZMod 2)),
      1 ≤ tu → p.Monic → 1 ≤ p.natDegree → p ∣ (β ^ 2 - Polynomial.X) →
      (∃ f : (Fin tu → ZMod 2) → Polynomial (ZMod 2) × Polynomial (ZMod 2),
        Function.Injective f ∧
        ∀ c, (f c).1.natDegree < p.natDegree ∧ (f c).2.natDegree < tu ∧
          p ∣ ((f c).1 + β * (f c).2) ∧
          p ∣ ((f c).1 ^ 2 + Polynomial.X * (f c).2 ^ 2)) ∧
      (∀ (q a b : Polynomial (ZMod 2)), q.Monic → IsCoprime p q →
        p ∣ (a ^ 2 + Polynomial.X * b ^ 2) → q ∣ (a ^ 2 + Polynomial.X * b ^ 2) →
        (a ^ 2 + Polynomial.X * b ^ 2).natDegree < p.natDegree + q.natDegree →
        a = 0 ∧ b = 0) := by
  intro tu p β htu hpM hpd hβ
  have hp0 : p ≠ 0 := hpM.ne_zero
  have hpd0 : p.natDegree ≠ 0 := by omega
  refine ⟨⟨fun c => (-((β * boxOf c) % p), boxOf c), ?_, ?_⟩, ?_⟩
  · intro c c' h
    exact boxOf_injective (congrArg Prod.snd h)
  · intro c
    have hdeg1 : (-((β * boxOf c) % p)).natDegree < p.natDegree := by
      rw [Polynomial.natDegree_neg]
      exact Polynomial.natDegree_mod_lt (β * boxOf c) hpd0
    have hdeg2 : (boxOf c).natDegree < tu := by
      have := natDegree_boxOf_le c; omega
    have hlin : p ∣ (-((β * boxOf c) % p) + β * boxOf c) := by
      have hq : β * boxOf c = p * ((β * boxOf c) / p) + (β * boxOf c) % p :=
        (EuclideanDomain.div_add_mod (β * boxOf c) p).symm
      have heq : -((β * boxOf c) % p) + β * boxOf c = p * ((β * boxOf c) / p) := by
        calc -((β * boxOf c) % p) + β * boxOf c
            = -((β * boxOf c) % p) + (p * ((β * boxOf c) / p) + (β * boxOf c) % p) :=
                congrArg (fun w => -((β * boxOf c) % p) + w) hq
          _ = p * ((β * boxOf c) / p) := by ring
      rw [heq]
      exact dvd_mul_right p _
    exact ⟨hdeg1, hdeg2, hlin, quad_split hlin hβ⟩
  · intro q a b hqM hcop hpa hqb hdeg
    have hq0 : q ≠ 0 := hqM.ne_zero
    have hdvd : p * q ∣ (a ^ 2 + Polynomial.X * b ^ 2) := IsCoprime.mul_dvd hcop hpa hqb
    have hdeg' : (a ^ 2 + Polynomial.X * b ^ 2).natDegree < (p * q).natDegree := by
      rw [Polynomial.natDegree_mul hp0 hq0]; exact hdeg
    have hzero : a ^ 2 + Polynomial.X * b ^ 2 = 0 :=
      Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg'
    have hsq : a ^ 2 = Polynomial.X * b ^ 2 := add_eq_zero_iff_eq hzero
    by_cases hb : b = 0
    · subst hb
      have ha2 : a ^ 2 = 0 := by rw [hsq]; simp
      have ha0 : a = 0 := eq_zero_of_mul_self_eq_zero (by rwa [sq] at ha2)
      exact ⟨ha0, rfl⟩
    · by_cases ha : a = 0
      · subst ha
        have hb2 : b ^ 2 = 0 := by
          have h0 : Polynomial.X * b ^ 2 = 0 := by rw [← hsq, sq, mul_zero]
          exact (mul_eq_zero.mp h0).resolve_left Polynomial.X_ne_zero
        exact ⟨rfl, eq_zero_of_mul_self_eq_zero (by rwa [sq] at hb2)⟩
      · exfalso
        have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
        have hda : (a ^ 2).natDegree = 2 * a.natDegree := by
          rw [sq, Polynomial.natDegree_mul ha ha]; omega
        have hdb : (Polynomial.X * b ^ 2).natDegree = 1 + 2 * b.natDegree := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hb2, Polynomial.natDegree_X]
          have hbb : (b ^ 2).natDegree = b.natDegree + b.natDegree := by
            rw [sq, Polynomial.natDegree_mul hb hb]
          rw [hbb]; omega
        have heq := congrArg Polynomial.natDegree hsq
        rw [hda, hdb] at heq
        omega

end Conjectures.Goldbach
