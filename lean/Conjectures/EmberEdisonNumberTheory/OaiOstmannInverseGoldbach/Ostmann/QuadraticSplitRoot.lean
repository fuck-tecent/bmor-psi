import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSmallKernelEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootPopulations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.FieldSimp
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RealQuadraticPhase

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelResidueCount.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem unit_square_residue_card_le (q : ℕ) [NeZero q] (a : (ZMod q)ˣ) :
    ((Finset.univ : Finset (ZMod q)).filter
      (fun x => IsUnit x ∧ x ^ 2 = (a : ZMod q))).card ≤
        2 ^ (q.primeFactors.card + 1) := by
  let F := {x : ZMod q // IsUnit x ∧ x ^ 2 = (a : ZMod q)}
  let f : F → {x : (ZMod q)ˣ // x ^ 2 = a} := fun x =>
    ⟨x.property.1.unit, by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, IsUnit.unit_spec] using x.property.2⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have hv := congrArg (fun z : {x : (ZMod q)ˣ // x ^ 2 = a} => (z.val : ZMod q)) h
    simpa only [f, IsUnit.unit_spec] using hv
  have hc := Fintype.card_le_of_injective f hinj
  have hb := unit_square_fiber_card_le q a
  rw [Nat.card_eq_fintype_card] at hb
  exact (show _ ≤ Fintype.card F from by simp [F, Fintype.card_subtype]).trans (hc.trans hb)

theorem kernel_root_residues_card_le (S : Finset ℤ) (root : ℤ → ℕ)
    (m : ℕ) [NeZero m] (h u : ℤ) (hred : h.natAbs.Coprime m)
    (hroot : ∀ x ∈ S, u * (root x : ℤ) ^ 2 = (m : ℤ) * x - h) :
    ((kernelRootPopulation S root).image (fun t : ℕ => (t : ZMod m))).card ≤
      2 ^ (m.primeFactors.card + 1) := by
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha⟩ := kernel_square_residues S root m h u hred hS hroot
    apply (Finset.card_le_card (t := (Finset.univ : Finset (ZMod m)).filter
      (fun r => IsUnit r ∧ r ^ 2 = (a : ZMod m))) ?_).trans (unit_square_residue_card_le m a)
    intro r hr
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (ZMod.isUnit_iff_coprime _ _).mpr (ha x hx).1, (ha x hx).2⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, kernelRootPopulation]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def centerIncidence {I P : Type*} [Fintype I] [DecidableEq P]
    (S : I → Finset P) (p : P) : ℝ := ∑ i : I, if p ∈ S i then 1 else 0

theorem sum_centerIncidence {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]
    (S : I → Finset P) :
    (∑ p : P, centerIncidence S p) = ∑ i : I, ((S i).card : ℝ) := by
  unfold centerIncidence
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem sum_centerIncidence_sq {I P : Type*} [Fintype I] [Fintype P] [DecidableEq P]
    (S : I → Finset P) :
    (∑ p : P, centerIncidence S p ^ 2) =
      ∑ i : I, ∑ j : I, ((S i ∩ S j).card : ℝ) := by
  have hind (i j : I) :
      (∑ p : P, (if p ∈ S i then (1 : ℝ) else 0) * (if p ∈ S j then 1 else 0)) =
        (S i ∩ S j).card := by
    calc
      _ = ∑ p : P, if p ∈ S i ∩ S j then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hi : p ∈ S i <;> by_cases hj : p ∈ S j <;> simp [hi, hj]
      _ = _ := by
        simp
        congr 1
        ext p
        simp
  simp only [centerIncidence, pow_two, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => hind i j)

theorem commonCenter_incidence_bound {I P : Type*} [Fintype I] [Fintype P]
    [DecidableEq P] (S : I → Finset P) (K : ℝ) (hK : 0 ≤ K)
    (hinter : ∀ i j, i ≠ j → ((S i ∩ S j).card : ℝ) ≤ K) :
    (∑ i : I, ((S i).card : ℝ)) ^ 2 ≤
      (Fintype.card P : ℝ) *
        ((∑ i : I, ((S i).card : ℝ)) + K * (Fintype.card I : ℝ) ^ 2) := by
  classical
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset P))
    (f := centerIncidence S)
  rw [sum_centerIncidence, sum_centerIncidence_sq] at hcs
  simp only [Finset.card_univ] at hcs
  apply hcs.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i : I, ∑ j : I, ((if i = j then ((S i).card : ℝ) else 0) + K) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simpa using hK
      · simpa only [hij, ite_false, zero_add] using hinter i j hij
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

theorem commonCenter_total_le_twice {R J b A K : ℝ}
    (hJ : 0 ≤ J) (hb : 0 ≤ b) (hA : 0 < A)
    (hinc : R ^ 2 ≤ J * (R + K * b ^ 2))
    (hlarge : b * A ≤ R) (hsmall : 2 * K * J ≤ A ^ 2) : R ≤ 2 * J := by
  have hsq : (b * A) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (mul_nonneg hb hA.le) hlarge 2
  have hprod := mul_le_mul_of_nonneg_right hsmall (sq_nonneg b)
  have hquad : R ^ 2 ≤ 2 * J * R := by nlinarith
  nlinarith

theorem commonCenter_family_total_le_twice {I P : Type*} [Fintype I] [Fintype P]
    [DecidableEq P] (S : I → Finset P) (A K : ℝ) (hA : 0 < A) (hK : 0 ≤ K)
    (hlarge : ∀ i, A ≤ ((S i).card : ℝ))
    (hinter : ∀ i j, i ≠ j → ((S i ∩ S j).card : ℝ) ≤ K)
    (hsmall : 2 * K * (Fintype.card P : ℝ) ≤ A ^ 2) :
    (∑ i : I, ((S i).card : ℝ)) ≤ 2 * (Fintype.card P : ℝ) := by
  apply commonCenter_total_le_twice
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hA
    (commonCenter_incidence_bound S K hK hinter) _ hsmall
  calc
    (Fintype.card I : ℝ) * A = ∑ _i : I, A := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => hlarge i

theorem exists_commonCenter_of_moment {I P : Type*} [Fintype I] [Fintype P]
    [DecidableEq P] [Nonempty I] (S : I → Finset P) (A K L : ℝ) (k : ℕ)
    (hA : 0 < A) (hK : 0 ≤ K)
    (hlarge : ∀ i, A ≤ ((S i).card : ℝ))
    (hinter : ∀ i j, i ≠ j → ((S i ∩ S j).card : ℝ) ≤ K)
    (hsmall : 2 * K * (Fintype.card P : ℝ) ≤ A ^ 2)
    (hmoment : L ≤ ∑ i : I, ((S i).card : ℝ) ^ (k + 1)) :
    ∃ i : I, L ≤ 2 * (Fintype.card P : ℝ) * ((S i).card : ℝ) ^ k := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ((S i).card : ℝ)) Finset.univ_nonempty
  refine ⟨i, hmoment.trans ?_⟩
  calc
    _ ≤ ∑ j : I, ((S i).card : ℝ) ^ k * (S j).card := by
      apply Finset.sum_le_sum
      intro j _
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hi j (Finset.mem_univ _)) k) (Nat.cast_nonneg _)
    _ = ((S i).card : ℝ) ^ k * (∑ j : I, ((S j).card : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ ((S i).card : ℝ) ^ k * (2 * (Fintype.card P : ℝ)) :=
      mul_le_mul_of_nonneg_left (commonCenter_family_total_le_twice S A K hA hK
        hlarge hinter hsmall) (pow_nonneg (Nat.cast_nonneg _) _)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterCongruences.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def matchingPrimes (P : Finset ℕ) (a : ℤ) (t : ℕ → ℤ) (n : ℤ) : Finset ℕ :=
  P.filter fun p => (p : ℤ) ∣ n - a * t p

theorem matchingPrimes_inter_dvd (P : Finset ℕ) (a : ℤ) (t : ℕ → ℤ) (n m : ℤ)
    {p : ℕ} (hp : p ∈ matchingPrimes P a t n ∩ matchingPrimes P a t m) :
    p ∣ (n - m).natAbs := by
  obtain ⟨hn, hm⟩ := Finset.mem_inter.mp hp
  have hd := dvd_sub (Finset.mem_filter.mp hn).2 (Finset.mem_filter.mp hm).2
  have heq : (n - a * t p) - (m - a * t p) = n - m := by ring
  rw [heq] at hd
  exact Int.natCast_dvd.mp hd

theorem matchingPrimes_inter_card_le (P : Finset ℕ) (a : ℤ) (t : ℕ → ℤ)
    (n m : ℤ) (hnm : n ≠ m) (k : ℕ) (B : ℝ) (hB : 0 < B)
    (hprime : ∀ p ∈ P, p.Prime) (hlog : ∀ p ∈ P, B ≤ Real.log (p : ℝ))
    (hdiff : Real.log ((n - m).natAbs : ℝ) < (k + 1 : ℕ) * B) :
    (matchingPrimes P a t n ∩ matchingPrimes P a t m).card ≤ k := by
  let S := matchingPrimes P a t n ∩ matchingPrimes P a t m
  have hsub : S ⊆ P := fun p hp => (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1
  have hpos : 0 < (n - m).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hnm)
  have hbudget := sum_log_prime_divisors_le S hpos
    (fun p hp => hprime p (hsub hp)) (fun p hp => matchingPrimes_inter_dvd P a t n m hp)
  have hlow : (S.card : ℝ) * B ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    calc
      _ = ∑ _p ∈ S, B := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp => hlog p (hsub hp)
  have hcard : (S.card : ℝ) < (k + 1 : ℕ) := by nlinarith
  have : S.card < k + 1 := by exact_mod_cast hcard
  exact Nat.lt_succ_iff.mp this

theorem matchingPrimes_modEq (P : Finset ℕ) (a : ℤ) (t : ℕ → ℤ) (n : ℤ)
    {p : ℕ} (hp : p ∈ matchingPrimes P a t n) : n ≡ a * t p [ZMOD (p : ℤ)] := by
  apply Int.modEq_iff_dvd.mpr
  simpa only [neg_sub] using dvd_neg.mpr (Finset.mem_filter.mp hp).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterReduction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem exists_reduced_commonCenter (n : ℤ) (a : ℕ) (ha : 0 < a) :
    ∃ h : ℤ, ∃ m : ℕ, 0 < m ∧ m ≤ a ∧ h.natAbs.Coprime m ∧
      |h| ≤ |n| ∧ n * (m : ℤ) = (a : ℤ) * h := by
  let q : ℚ := Rat.divInt n a
  have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨c, hn, hac⟩ := Rat.num_den_mk ha0 (show q = Rat.divInt n a from rfl)
  refine ⟨q.num, q.den, q.pos, ?_, q.reduced, ?_, ?_⟩
  · exact Nat.le_of_dvd ha (Int.natCast_dvd_natCast.mp (Rat.den_dvd n a))
  · have hm : (0 : ℤ) < q.den := by exact_mod_cast q.pos
    have hc : 0 < c := by nlinarith
    have hc1 : (1 : ℤ) ≤ c := hc
    rw [hn, abs_mul, abs_of_pos hc]
    nlinarith [abs_nonneg q.num]
  · rw [hn, hac]
    ring

theorem reduced_commonCenter_mod_prime (n h : ℤ) (a m p : ℕ)
    [Fact p.Prime] (ha : 0 < a) (hap : a < p) (hm : 0 < m) (hma : m ≤ a)
    (heq : n * (m : ℤ) = (a : ℤ) * h) (t : ℤ)
    (hcong : (p : ℤ) ∣ n - (a : ℤ) * t) :
    (t : ZMod p) = (h : ZMod p) / (m : ZMod p) := by
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha hap
  have hm0 : (m : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hm (hma.trans_lt hap)
  have hn : (n : ZMod p) = (a : ZMod p) * (t : ZMod p) := by
    have hz : ((n - (a : ℤ) * t : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hcong
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_eq_zero] using hz
  have hcross : (n : ZMod p) * (m : ZMod p) = (a : ZMod p) * (h : ZMod p) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun x : ℤ => (x : ZMod p)) heq
  rw [hn, mul_assoc] at hcross
  exact (eq_div_iff hm0).mpr (mul_left_cancel₀ ha0 hcross)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterMoments.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem descFactorial_gap_le (r k d : ℕ) (hd : d ≤ k) :
    r.descFactorial k ≤ r ^ d * r.descFactorial (k - d) := by
  rw [← Nat.descFactorial_mul_descFactorial (Nat.sub_le k d), Nat.sub_sub_self hd]
  apply Nat.mul_le_mul_right
  exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le r _) d)

theorem smallCenter_factorial_moment_le {I : Type*} [Fintype I]
    (r : I → ℕ) (k d : ℕ) (hd : d ≤ k) (A : ℝ) (hA : 0 ≤ A) :
    (∑ i : I, if (r i : ℝ) < A then ((r i).descFactorial k : ℝ) else 0) ≤
      A ^ d * ∑ i : I, ((r i).descFactorial (k - d) : ℝ) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · have h : ((r i).descFactorial k : ℝ) ≤
        (r i : ℝ) ^ d * ((r i).descFactorial (k - d) : ℝ) := by
      exact_mod_cast descFactorial_gap_le (r i) k d hd
    exact h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hi.le d) (Nat.cast_nonneg _))
  · exact mul_nonneg (pow_nonneg hA _) (Nat.cast_nonneg _)

theorem highCenter_factorial_moment_ge {I : Type*} [Fintype I]
    (r : I → ℕ) (k d : ℕ) (hd : d ≤ k) (A B L : ℝ) (hA : 0 ≤ A)
    (hlo : (∑ i : I, ((r i).descFactorial (k - d) : ℝ)) ≤ B)
    (hhi : L ≤ ∑ i : I, ((r i).descFactorial k : ℝ)) :
    L - A ^ d * B ≤
      ∑ i : I, if A ≤ (r i : ℝ) then ((r i).descFactorial k : ℝ) else 0 := by
  classical
  have hsmall := (smallCenter_factorial_moment_le r k d hd A hA).trans
    (mul_le_mul_of_nonneg_left hlo (pow_nonneg hA _))
  have hsplit :
      (∑ i : I, ((r i).descFactorial k : ℝ)) =
      (∑ i : I, if (r i : ℝ) < A then ((r i).descFactorial k : ℝ) else 0) +
      (∑ i : I, if A ≤ (r i : ℝ) then ((r i).descFactorial k : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : (r i : ℝ) < A
    · simp only [hi, not_le.mpr hi, ite_true, ite_false, add_zero]
    · simp only [hi, le_of_not_gt hi, ite_true, ite_false, zero_add]
  linarith

theorem exists_commonCenter_from_factorial_moments {I P : Type*}
    [Fintype I] [Fintype P] [DecidableEq P]
    (S : I → Finset P) (k d : ℕ) (hd : d ≤ k + 1) (A K B L : ℝ)
    (hA : 0 < A) (hK : 0 ≤ K)
    (hinter : ∀ i j, i ≠ j → ((S i ∩ S j).card : ℝ) ≤ K)
    (hsmall : 2 * K * (Fintype.card P : ℝ) ≤ A ^ 2)
    (hlo : (∑ i : I, ((S i).card.descFactorial (k + 1 - d) : ℝ)) ≤ B)
    (hhi : L ≤ ∑ i : I, ((S i).card.descFactorial (k + 1) : ℝ))
    (hpositive : 0 < L - A ^ d * B) :
    ∃ i : I, A ≤ ((S i).card : ℝ) ∧
      L - A ^ d * B ≤ 2 * (Fintype.card P : ℝ) * ((S i).card : ℝ) ^ k := by
  classical
  let H := {i : I // A ≤ ((S i).card : ℝ)}
  have hsum : (∑ i : H, ((S i.1).card.descFactorial (k + 1) : ℝ)) =
      ∑ i : I, if A ≤ ((S i).card : ℝ) then ((S i).card.descFactorial (k + 1) : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (p := fun i : I => A ≤ ((S i).card : ℝ))
      (Finset.univ.filter fun i : I => A ≤ ((S i).card : ℝ))
      (by intro i; simp) (fun i => ((S i).card.descFactorial (k + 1) : ℝ))).symm
  have hh : L - A ^ d * B ≤ ∑ i : H, ((S i.1).card.descFactorial (k + 1) : ℝ) := by
    rw [hsum]
    exact highCenter_factorial_moment_ge (fun i => (S i).card) (k + 1) d hd A B L hA.le hlo hhi
  have hH : Nonempty H := by
    by_contra h
    have : IsEmpty H := ⟨fun i => h ⟨i⟩⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hh
    linarith
  let : Nonempty H := hH
  have hpows : L - A ^ d * B ≤ ∑ i : H, ((S i.1).card : ℝ) ^ (k + 1) := by
    apply hh.trans
    apply Finset.sum_le_sum
    intro i _
    exact_mod_cast Nat.descFactorial_le_pow (S i.1).card (k + 1)
  obtain ⟨i, hi⟩ := exists_commonCenter_of_moment (fun i : H => S i.1) A K
    (L - A ^ d * B) k hA hK (fun i => i.2)
    (fun i j hij => hinter i.1 j.1 (fun h => hij (Subtype.ext h))) hsmall hpows
  exact ⟨i.1, i.2, hi⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterAssembly.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def matchingPrimeSubtype (P : Finset ℕ) (a : ℤ) (t : ℕ → ℤ) (n : ℤ) : Finset P :=
  Finset.univ.filter fun p => (p.1 : ℤ) ∣ n - a * t p.1

theorem image_matchingPrimeSubtype (P : Finset ℕ) (a : ℤ) (t : ℕ → ℤ) (n : ℤ) :
    (matchingPrimeSubtype P a t n).image Subtype.val = matchingPrimes P a t n := by
  ext p
  constructor
  · intro hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨q.2, (Finset.mem_filter.mp hq).2⟩
  · intro hp
    obtain ⟨hP, hd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨⟨p, hP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, rfl⟩

theorem card_matchingPrimeSubtype (P : Finset ℕ) (a : ℤ) (t : ℕ → ℤ) (n : ℤ) :
    (matchingPrimeSubtype P a t n).card = (matchingPrimes P a t n).card := by
  rw [← image_matchingPrimeSubtype]
  exact (Finset.card_image_of_injective _ Subtype.val_injective).symm

theorem card_inter_matchingPrimeSubtype (P : Finset ℕ) (a : ℤ) (t : ℕ → ℤ) (n m : ℤ) :
    (matchingPrimeSubtype P a t n ∩ matchingPrimeSubtype P a t m).card =
      (matchingPrimes P a t n ∩ matchingPrimes P a t m).card := by
  rw [← Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.image_inter _ _ Subtype.val_injective,
    image_matchingPrimeSubtype, image_matchingPrimeSubtype]


theorem exists_commonCenter_of_lift_moments (P : Finset ℕ) (N : Finset ℤ)
    (a : ℕ) (ha : 0 < a) (t : ℕ → ℤ) (k d K : ℕ) (hd : d ≤ k + 1)
    (A B L V : ℝ) (hA : 0 < A) (hV : 0 < V)
    (hprime : ∀ p ∈ P, p.Prime) (hap : ∀ p ∈ P, a < p)
    (hlog : ∀ p ∈ P, V ≤ Real.log (p : ℝ))
    (hspan : ∀ n ∈ N, ∀ m ∈ N, n ≠ m →
      Real.log ((n - m).natAbs : ℝ) < (K + 1 : ℕ) * V)
    (hsmall : 2 * K * (P.card : ℝ) ≤ A ^ 2)
    (hlo : (∑ n : N, ((matchingPrimes P a t n.1).card.descFactorial (k + 1 - d) : ℝ)) ≤ B)
    (hhi : L ≤ ∑ n : N, ((matchingPrimes P a t n.1).card.descFactorial (k + 1) : ℝ))
    (hpositive : 0 < L - A ^ d * B) :
    ∃ n ∈ N, ∃ h : ℤ, ∃ m : ℕ,
      0 < m ∧ m ≤ a ∧ h.natAbs.Coprime m ∧ |h| ≤ |n| ∧
      A ≤ ((matchingPrimes P a t n).card : ℝ) ∧
      L - A ^ d * B ≤ 2 * P.card * ((matchingPrimes P a t n).card : ℝ) ^ k ∧
      ∀ (p : ℕ) (hp : p ∈ matchingPrimes P a t n),
        let _ : Fact p.Prime := ⟨hprime p (Finset.mem_filter.mp hp).1⟩
        (t p : ZMod p) = (h : ZMod p) / (m : ZMod p) := by
  classical
  have hinter (n m : N) (hne : n ≠ m) :
      ((matchingPrimeSubtype P a t n.1 ∩ matchingPrimeSubtype P a t m.1).card : ℝ) ≤ K := by
    rw [card_inter_matchingPrimeSubtype]
    exact_mod_cast matchingPrimes_inter_card_le P a t n.1 m.1
      (fun h => hne (Subtype.ext h)) K V hV hprime hlog (hspan n n.2 m m.2 (fun h => hne (Subtype.ext h)))
  have hlo' : (∑ n : N, ((matchingPrimeSubtype P a t n.1).card.descFactorial (k + 1 - d) : ℝ)) ≤ B := by
    simpa only [card_matchingPrimeSubtype] using hlo
  have hhi' : L ≤ ∑ n : N, ((matchingPrimeSubtype P a t n.1).card.descFactorial (k + 1) : ℝ) := by
    simpa only [card_matchingPrimeSubtype] using hhi
  obtain ⟨n, hnsize, hnlarge⟩ := exists_commonCenter_from_factorial_moments
    (fun n : N => matchingPrimeSubtype P a t n.1) k d hd A K B L hA (Nat.cast_nonneg _)
    hinter (by simpa only [Fintype.card_coe] using hsmall) hlo' hhi' hpositive
  rw [card_matchingPrimeSubtype] at hnsize hnlarge
  obtain ⟨h, m, hm, hma, hred, hbound, heq⟩ := exists_reduced_commonCenter n.1 a ha
  refine ⟨n.1, n.2, h, m, hm, hma, hred, hbound, hnsize, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using hnlarge
  · intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    let : Fact p.Prime := ⟨hprime p hpP⟩
    exact reduced_commonCenter_mod_prime n.1 h a m p ha (hap p hpP) hm hma heq (t p)
      (Finset.mem_filter.mp hp).2

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSplitRoot.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem exists_quadratic_split_root (u v : ℤ) {p : ℕ} (hp : p.Prime)
    (hpu : ¬p ∣ u.natAbs) (hsplit : jacobiSym (u * v) p = 1) :
    ∃ c : ZMod p, (u : ZMod p) * c ^ 2 = (v : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hu : (u : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hz
    exact hpu (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hsplit
  refine ⟨r / (u : ZMod p), ?_⟩
  have hr' : r ^ 2 = (u : ZMod p) * (v : ZMod p) := by
    simpa only [Int.cast_mul, pow_two] using hr.symm
  field_simp
  rw [hr']

end Ostmann

end OAI

end
