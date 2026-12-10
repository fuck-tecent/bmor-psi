import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Polynomial Finset

namespace LiouvilleTail

variable {K : Type*} [Field K]

noncomputable def P (n : ℕ) (c : Fin n → K) : K[X] :=
  X ^ n + ∑ j : Fin n, C (c j) * X ^ (j : ℕ)

noncomputable def boxEquiv (K : Type*) [Field K] (n : ℕ) :
    (Fin n → K) ≃ {p : K[X] // p.Monic ∧ p.natDegree = n} :=
  ((monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv).symm

theorem boxEquiv_val (n : ℕ) (c : Fin n → K) : (boxEquiv K n c).val = P n c := by
  simp only [P, C_mul_X_pow_eq_monomial]
  rfl

theorem P_monic (n : ℕ) (c : Fin n → K) : (P n c).Monic :=
  (boxEquiv_val n c) ▸ (boxEquiv K n c).property.1

theorem P_degree (n : ℕ) (c : Fin n → K) : (P n c).natDegree = n :=
  (boxEquiv_val n c) ▸ (boxEquiv K n c).property.2

theorem P_injective (n : ℕ) : Function.Injective (P (K := K) n) := by
  intro a b hab
  apply (boxEquiv K n).injective
  exact Subtype.ext (by simpa only [boxEquiv_val] using hab)

variable [Fintype K]

noncomputable def multiples (n : ℕ) (D : K[X]) : Finset (Fin n → K) := by
  classical
  exact univ.filter (fun c => D ^ 2 ∣ P n c)

theorem mem_multiples {n : ℕ} {D : K[X]} {c : Fin n → K} :
    c ∈ multiples n D ↔ D ^ 2 ∣ P n c := by
  classical
  simp [multiples]

omit [Fintype K] in
theorem degree_le_of_dvd {n : ℕ} {c : Fin n → K} {D : K[X]}
    (hdiv : D ^ 2 ∣ P n c) : 2 * D.natDegree ≤ n := by
  have hd := Polynomial.natDegree_le_of_dvd hdiv (P_monic n c).ne_zero
  simpa only [natDegree_pow, P_degree, mul_comm] using hd

theorem card_dvd (n : ℕ) {D : K[X]} (hD : D.Monic) :
    (multiples n D).card ≤ Fintype.card K ^ (n - 2 * D.natDegree) := by
  classical
  let k := n - 2 * D.natDegree
  have hquot (x : ↥(multiples n D)) :
      ∃ t : {A : K[X] // A.Monic ∧ A.natDegree = k}, P n x.val = D ^ 2 * t.val := by
    obtain ⟨A, hA⟩ := mem_multiples.mp x.property
    have hAm : A.Monic := (hD.pow 2).of_mul_monic_left (hA ▸ P_monic n x.val)
    have hdeg := P_degree n x.val
    rw [hA, natDegree_mul (hD.pow 2).ne_zero hAm.ne_zero, natDegree_pow] at hdeg
    exact ⟨⟨A, hAm, by dsimp [k]; omega⟩, hA⟩
  let quot (x : ↥(multiples n D)) : Fin k → K := (boxEquiv K k).symm (hquot x).choose
  have hinj : Function.Injective quot := by
    intro x y hxy
    have he := (boxEquiv K k).symm.injective hxy
    apply Subtype.ext
    apply P_injective n
    rw [(hquot x).choose_spec, (hquot y).choose_spec, he]
  simpa [k] using Fintype.card_le_of_injective quot hinj

theorem card_level (n k : ℕ) :
    (∑ a : Fin k → K, (multiples n (P k a)).card) ≤
      Fintype.card K ^ k * Fintype.card K ^ (n - 2 * k) := by
  classical
  calc
    _ ≤ ∑ _a : Fin k → K, Fintype.card K ^ (n - 2 * k) := by
      apply sum_le_sum
      intro a _
      simpa only [P_degree] using card_dvd n (P_monic k a)
    _ = _ := by simp

theorem multiplicity_tail (n B : ℕ) :
    (∑ k ∈ Ico (B+1) (n/2+1), ∑ a : Fin k → K, ((multiples n (P k a)).card : ℝ)) /
        (Fintype.card K : ℝ)^n ≤
      (Fintype.card K : ℝ)⁻¹ ^ B / ((Fintype.card K : ℝ)-1) := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 1 < q := by dsimp [q]; exact_mod_cast Fintype.one_lt_card (α := K)
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  change _ / q^n ≤ q⁻¹ ^ B / (q-1)
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ k ∈ Ico (B+1) (n/2+1), q⁻¹ ^ k := by
      apply sum_le_sum
      intro k hk
      have hk' : k < n / 2 + 1 := (mem_Ico.mp hk).2
      have hnk : k + (n - 2*k) + k = n := by omega
      have hlevel : ∑ a : Fin k → K, ((multiples n (P k a)).card : ℝ) ≤ q^k*q^(n-2*k) := by
        dsimp [q]
        exact_mod_cast card_level (K := K) n k
      apply (div_le_div_of_nonneg_right hlevel (pow_nonneg hq0.le n)).trans_eq
      have hp : q^n = (q^k*q^(n-2*k))*q^k := by rw [← pow_add, ← pow_add, hnk]
      rw [div_eq_iff (pow_ne_zero _ hq0.ne'), hp, inv_pow]
      field_simp
    _ ≤ q⁻¹ ^ (B+1)/(1-q⁻¹) := geom_sum_Ico_le_of_lt_one (inv_nonneg.mpr hq0.le)
      (inv_lt_one_of_one_lt₀ hq)
    _ = _ := by
      rw [pow_succ]
      have h1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
      have h2 : 1 - q⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)).ne'
      field_simp

noncomputable def badSet (K : Type*) [Field K] [Fintype K] (n B : ℕ) :
    Finset (Fin n → K) := by
  classical
  exact (Ico (B+1) (n/2+1)).biUnion fun k => univ.biUnion fun a : Fin k → K =>
    multiples n (P k a)

theorem mem_badSet {n B : ℕ} {c : Fin n → K} :
    c ∈ badSet K n B ↔ ∃ D : K[X], D.Monic ∧ B < D.natDegree ∧ D^2 ∣ P n c := by
  classical
  simp only [badSet, mem_biUnion, mem_Ico, mem_univ, true_and, mem_multiples]
  constructor
  · rintro ⟨k, hk, a, ha⟩
    exact ⟨P k a, P_monic k a, by rw [P_degree]; omega, ha⟩
  · rintro ⟨D, hD, hB, hdiv⟩
    let d : {p : K[X] // p.Monic ∧ p.natDegree = D.natDegree} := ⟨D, hD, rfl⟩
    let a := (boxEquiv K D.natDegree).symm d
    have hP : P _ a = D := by
      rw [← boxEquiv_val]
      exact congrArg Subtype.val ((boxEquiv K D.natDegree).apply_symm_apply d)
    have hh := degree_le_of_dvd hdiv
    refine ⟨D.natDegree, ⟨Nat.succ_le_of_lt hB, ?_⟩, a, ?_⟩
    · exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by simpa [Nat.mul_comm] using hh))
    · rwa [hP]

theorem bad_tail (n B : ℕ) : ((badSet K n B).card : ℝ) / (Fintype.card K : ℝ)^n ≤
    (Fintype.card K : ℝ)⁻¹ ^ B / ((Fintype.card K : ℝ)-1) := by
  classical
  have hc : (badSet K n B).card ≤
      ∑ k ∈ Ico (B+1) (n/2+1), ∑ a : Fin k → K, (multiples n (P k a)).card :=
    card_biUnion_le.trans (sum_le_sum fun k _ => card_biUnion_le)
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hc)
    (by positivity)).trans (multiplicity_tail (K := K) n B)

/-- The same bound applies to any injectively parameterized subfamily of the monic
degree-`n` stratum, including translated coefficient boxes. -/
theorem bad_family {ι : Type*} (s : Finset ι) (F : ι → K[X]) (n B : ℕ)
    (hinj : Set.InjOn F s) (hfamily : ∀ x ∈ s, (F x).Monic ∧ (F x).natDegree = n)
    (hbad : ∀ x ∈ s, ∃ D : K[X], D.Monic ∧ B < D.natDegree ∧ D^2 ∣ F x) :
    (s.card : ℝ) / (Fintype.card K : ℝ)^n ≤
      (Fintype.card K : ℝ)⁻¹ ^ B / ((Fintype.card K : ℝ)-1) := by
  classical
  let code (x : ↥s) : Fin n → K := (boxEquiv K n).symm ⟨F x.val, hfamily _ x.property⟩
  have he (x : ↥s) : P n (code x) = F x.val := by
    rw [← boxEquiv_val]
    exact congrArg Subtype.val ((boxEquiv K n).apply_symm_apply _)
  have hmem (x : ↥s) : code x ∈ badSet K n B := mem_badSet.mpr (he x ▸ hbad _ x.property)
  let enc (x : ↥s) : ↥(badSet K n B) := ⟨code x, hmem x⟩
  have hi : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    apply hinj x.property y.property
    rw [← he x, ← he y]
    exact congrArg (P n) (congrArg Subtype.val hxy)
  have hc : s.card ≤ (badSet K n B).card := by
    simpa using Fintype.card_le_of_injective enc hi
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hc)
    (by positivity)).trans (bad_tail (K := K) n B)

omit [Fintype K] in
theorem P_add_monic_degree (n : ℕ) (c : Fin n → K) (h : K[X]) (hh : h.natDegree < n) :
    (P n c + h).Monic ∧ (P n c + h).natDegree = n := by
  have hlt : h.natDegree < (P n c).natDegree := by rwa [P_degree]
  exact ⟨(P_monic n c).add_of_left (degree_lt_degree hlt),
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans (P_degree n c)⟩

theorem bad_shift {n B : ℕ} (s : Finset (Fin n → K)) (h : K[X]) (hh : h.natDegree < n)
    (hbad : ∀ c ∈ s, ∃ D : K[X], D.Monic ∧ B < D.natDegree ∧ D^2 ∣ P n c + h) :
    (s.card : ℝ) / (Fintype.card K : ℝ)^n ≤
      (Fintype.card K : ℝ)⁻¹ ^ B / ((Fintype.card K : ℝ)-1) :=
  bad_family s (fun c => P n c + h) n B
    (fun _ _ _ _ he => P_injective n (add_right_cancel he))
    (fun c _ => P_add_monic_degree n c h hh) hbad

end LiouvilleTail
