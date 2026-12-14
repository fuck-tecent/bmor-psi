import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Arithmetic
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21HeckeL1a
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21HeckeL1b

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui

open scoped BigOperators Classical Topology

noncomputable section

private def chi7Int (x : ZMod 7) : ℤ :=
  match x.val with
  | 1 => 1
  | 2 => 1
  | 4 => 1
  | 3 => -1
  | 5 => -1
  | 6 => -1
  | _ => 0
def chi7 : DirichletCharacter ℂ 7 where
  toFun x := (chi7Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi7Int 1 = 1)
  map_mul' a b := by
    have hint : ∀ x y : ZMod 7, chi7Int (x * y) = chi7Int x * chi7Int y := by decide
    have h := congrArg (Int.cast (R := ℂ)) (hint a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    have hint : ∀ x : ZMod 7, chi7Int x ≠ 0 → x * (x ^ 5) = 1 := by decide
    by_contra h
    have h' : chi7Int a ≠ 0 := by
      intro h0
      apply h
      show ((chi7Int a : ℤ) : ℂ) = 0
      rw [h0, Int.cast_zero]
    exact ha ⟨⟨a, a ^ 5, hint a h', by rw [mul_comm]; exact hint a h'⟩, rfl⟩

private lemma chi7_coe (x : ZMod 7) : chi7 x = ((chi7Int x : ℤ) : ℂ) := rfl

private lemma chi7_neg_3 : chi7 (3 : ZMod 7) = -1 := by
  rw [chi7_coe]; exact_mod_cast (by decide : chi7Int 3 = -1)

lemma chi7_ne_one : chi7 ≠ 1 := by
  intro h
  have h2 := congrArg (fun f : DirichletCharacter ℂ 7 => f (3 : ZMod 7)) h
  have hR : (1 : DirichletCharacter ℂ 7) (3 : ZMod 7) = 1 :=
    MulChar.one_apply ⟨⟨3, 5, by decide, by decide⟩, rfl⟩
  simp only [chi7_neg_3, hR] at h2
  norm_num at h2

lemma chi7_sq : chi7 ^ 2 = 1 := by
  ext u
  have hsq : ∀ x y : ZMod 7, x * y = 1 → chi7Int x * chi7Int x = 1 := by decide
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit, chi7_coe]
  exact_mod_cast hsq (u : ZMod 7) ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) (by simp)

lemma chi7_apply_nat (n : ℕ) :
    chi7 (n : ZMod 7) =
      if Nat.mod n 7 = 1 ∨ Nat.mod n 7 = 2 ∨ Nat.mod n 7 = 4 then 1
      else if Nat.mod n 7 = 3 ∨ Nat.mod n 7 = 5 ∨ Nat.mod n 7 = 6 then -1 else 0 := by
  have key : ∀ m : ℕ, m < 7 → chi7Int ((m : ℕ) : ZMod 7) =
      (if m = 1 ∨ m = 2 ∨ m = 4 then 1 else if m = 3 ∨ m = 5 ∨ m = 6 then -1 else 0 : ℤ) := by decide
  have hcast : (n : ZMod 7) = ((Nat.mod n 7 : ℕ) : ZMod 7) := (ZMod.natCast_mod n 7).symm
  have hlt : Nat.mod n 7 < 7 := Nat.mod_lt n (by norm_num)
  rw [hcast, chi7_coe, key _ hlt]
  split_ifs <;> simp

private def chi3Int (x : ZMod 3) : ℤ :=
  match x.val with
  | 1 => 1
  | 2 => -1
  | _ => 0

def chi3 : DirichletCharacter ℂ 3 where
  toFun x := (chi3Int x : ℂ)
  map_one' := by exact_mod_cast (by decide : chi3Int 1 = 1)
  map_mul' a b := by
    have hint : ∀ x y : ZMod 3, chi3Int (x * y) = chi3Int x * chi3Int y := by decide
    have h := congrArg (Int.cast (R := ℂ)) (hint a b)
    simpa only [Int.cast_mul] using h
  map_nonunit' a ha := by
    have hint : ∀ x : ZMod 3, chi3Int x ≠ 0 → x * x = 1 := by decide
    by_contra h
    have h' : chi3Int a ≠ 0 := by
      intro h0
      apply h
      show ((chi3Int a : ℤ) : ℂ) = 0
      rw [h0, Int.cast_zero]
    exact ha ⟨⟨a, a, hint a h', hint a h'⟩, rfl⟩

private lemma chi3_coe (x : ZMod 3) : chi3 x = ((chi3Int x : ℤ) : ℂ) := rfl

lemma chi3_apply_nat (n : ℕ) :
    chi3 (n : ZMod 3) =
      if Nat.mod n 3 = 1 then 1 else if Nat.mod n 3 = 2 then -1 else 0 := by
  have key : ∀ m : ℕ, m < 3 → chi3Int ((m : ℕ) : ZMod 3) =
      (if m = 1 then 1 else if m = 2 then -1 else 0 : ℤ) := by decide
  have hcast : (n : ZMod 3) = ((Nat.mod n 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
  have hlt : Nat.mod n 3 < 3 := Nat.mod_lt n (by norm_num)
  rw [hcast, chi3_coe, key _ hlt]
  split_ifs <;> simp

lemma chi7_im (x : ZMod 7) : (chi7 x).im = 0 := by
  rw [chi7_coe]; exact Complex.intCast_im _

lemma chi3_im (x : ZMod 3) : (chi3 x).im = 0 := by
  rw [chi3_coe]; exact Complex.intCast_im _

private lemma chi3_of_mod_one {n : ℕ} (h : Nat.mod n 3 = 1) : chi3 (n : ZMod 3) = 1 := by
  rw [chi3_apply_nat, ite_eq_left h]

private lemma chi3_of_mod_two {n : ℕ} (h : Nat.mod n 3 = 2) : chi3 (n : ZMod 3) = -1 := by
  rw [chi3_apply_nat, ite_eq_right (by rw [h]; decide), ite_eq_left h]

private lemma chi3_of_mod_zero {n : ℕ} (h : Nat.mod n 3 = 0) : chi3 (n : ZMod 3) = 0 := by
  rw [chi3_apply_nat, ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide)]

private lemma chi3_two : chi3 (2 : ZMod 3) = -1 := by
  rw [chi3_coe]; exact_mod_cast (by decide : chi3Int 2 = -1)

lemma chi3_ne_one : chi3 ≠ 1 := by
  intro h
  have h2 := congrArg (fun f : DirichletCharacter ℂ 3 => f (2 : ZMod 3)) h
  have hR : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 :=
    MulChar.one_apply ⟨⟨2, 2, by decide, by decide⟩, rfl⟩
  simp only [chi3_two, hR] at h2
  norm_num at h2

lemma chi3_sq : chi3 ^ 2 = 1 := by
  ext u
  have hsq : ∀ x y : ZMod 3, x * y = 1 → chi3Int x * chi3Int x = 1 := by decide
  rw [pow_two, MulChar.mul_apply, MulChar.one_apply u.isUnit, chi3_coe]
  exact_mod_cast hsq (u : ZMod 3) ((u⁻¹ : (ZMod 3)ˣ) : ZMod 3) (Units.mul_inv u)

lemma chi7_natCast_pow (q i : ℕ) :
    chi7 ((q ^ i : ℕ) : ZMod 7) = chi7 ((q : ℕ) : ZMod 7) ^ i := by
  rw [Nat.cast_pow, map_pow]

lemma chi3_natCast_pow (q i : ℕ) :
    chi3 ((q ^ i : ℕ) : ZMod 3) = chi3 ((q : ℕ) : ZMod 3) ^ i := by
  rw [Nat.cast_pow, map_pow]

private lemma chi_table (r : ℕ) (hr : r < 21) :
    (if r = 1 ∨ r = 4 ∨ r = 5 ∨ r = 16 ∨ r = 17 ∨ r = 20 then (1 : ℤ) else if r = 2 ∨ r = 8 ∨ r = 10 ∨ r = 11 ∨ r = 13 ∨ r = 19 then -1 else 0) =
      (if Nat.mod r 7 = 1 ∨ Nat.mod r 7 = 2 ∨ Nat.mod r 7 = 4 then (1 : ℤ)
       else if Nat.mod r 7 = 3 ∨ Nat.mod r 7 = 5 ∨ Nat.mod r 7 = 6 then -1 else 0) *
        (if Nat.mod r 3 = 1 then (1 : ℤ) else if Nat.mod r 3 = 2 then -1 else 0) := by
  revert r; decide

lemma chi21_eq_chi7_mul_chi3 (n : ℕ) :
    chi21 (n : ZMod 21) = chi7 (n : ZMod 7) * chi3 (n : ZMod 3) := by
  rw [chi21_apply_nat, chi7_apply_nat, chi3_apply_nat]
  have h7 : Nat.mod n 7 = Nat.mod (Nat.mod n 21) 7 := by
    change n % 7 = n % 21 % 7; omega
  have h3 : Nat.mod n 3 = Nat.mod (Nat.mod n 21) 3 := by
    change n % 3 = n % 21 % 3; omega
  have hlt : Nat.mod n 21 < 21 := Nat.mod_lt n (by norm_num)
  rw [h7, h3]
  have h := congrArg (Int.cast (R := ℂ)) (chi_table (Nat.mod n 21) hlt)
  push_cast at h
  exact h

lemma chi3_sq_of_not_dvd {n : ℕ} (h : ¬ 3 ∣ n) : chi3 (n : ZMod 3) ^ 2 = 1 := by
  have hcases : Nat.mod n 3 = 1 ∨ Nat.mod n 3 = 2 := by
    change n % 3 = 1 ∨ n % 3 = 2; omega
  rcases hcases with h1 | h1
  · rw [chi3_of_mod_one h1]; norm_num
  · rw [chi3_of_mod_two h1]; norm_num

lemma sgnN_pi7 : sgnN pi7 = 1 := by
  rw [sgnN_eq_one_iff, norm_pi7]; decide

lemma sgnN_pi3 : sgnN pi3 = -1 := by
  rw [sgnN_eq_neg_one_iff, norm_pi3]; decide

lemma sgnN_natCast {n : ℕ} (hn : 0 < n) : sgnN (n : Q21) = 1 := by
  rw [sgnN_eq_one_iff]
  have h : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  simpa [QuadraticAlgebra.norm_def] using mul_pos h h

private lemma ne_zero_of_qnorm_ne_zero {z : Q21} (h : qnorm z ≠ 0) : z ≠ 0 := fun h0 =>
  h ((qnorm_eq_zero_iff z).mpr h0)

lemma sgnN_eq_one_of_qnorm_mod_three {z : Q21} (h : Nat.mod (qnorm z) 3 = 1) : sgnN z = 1 := by
  have h' : qnorm z % 3 = 1 := h
  have hz : z ≠ 0 := ne_zero_of_qnorm_ne_zero (by omega)
  rcases sgnN_eq_one_or_neg_one hz with hs | hs
  · exact hs
  · exfalso
    have hm := sgnN_mul_qnorm z
    rw [hs] at hm
    have h3 : z.norm % 3 = 0 ∨ z.norm % 3 = 1 := norm_emod_three z
    omega

lemma sgnN_eq_neg_one_of_qnorm_mod_three {z : Q21} (h : Nat.mod (qnorm z) 3 = 2) :
    sgnN z = -1 := by
  have h' : qnorm z % 3 = 2 := h
  have hz : z ≠ 0 := ne_zero_of_qnorm_ne_zero (by omega)
  rcases sgnN_eq_one_or_neg_one hz with hs | hs
  · exfalso
    have hm := sgnN_mul_qnorm z
    rw [hs] at hm
    have h3 : z.norm % 3 = 0 ∨ z.norm % 3 = 1 := norm_emod_three z
    omega
  · exact hs

lemma sgnN_eq_chi3 {z : Q21} (hz : z ≠ 0) (h3 : ¬ 3 ∣ qnorm z) :
    ((sgnN z : ℤ) : ℂ) = chi3 ((qnorm z : ℕ) : ZMod 3) := by
  have _ := hz
  have hcases : Nat.mod (qnorm z) 3 = 1 ∨ Nat.mod (qnorm z) 3 = 2 := by
    change qnorm z % 3 = 1 ∨ qnorm z % 3 = 2; omega
  rcases hcases with h1 | h1
  · rw [chi3_of_mod_one h1, sgnN_eq_one_of_qnorm_mod_three h1]; norm_num
  · rw [chi3_of_mod_two h1, sgnN_eq_neg_one_of_qnorm_mod_three h1]; norm_num

def qSignCount (n : ℕ) : ℂ := ∑ z ∈ qRepNormSet n, ((sgnN z : ℤ) : ℂ)

lemma qSignCount_zero : qSignCount 0 = 0 := by
  rw [qSignCount, qRepNormSet_zero, Finset.sum_empty]

lemma qSignCount_one : qSignCount 1 = 1 := by
  rw [qSignCount, qRepNormSet_one, Finset.sum_singleton, sgnN_one, Int.cast_one]

lemma norm_qSignCount_le (n : ℕ) : ‖qSignCount n‖ ≤ (qRepCount n : ℝ) := by
  unfold qSignCount qRepCount
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun z _ => sgnN_ccast_norm_le_one z)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma qSignCount_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    qSignCount (a * b) = qSignCount a * qSignCount b :=
  sum_qRepNormSet_mul_of_coprime hcop (fun z => ((sgnN z : ℤ) : ℂ))
    (fun x y _ _ => by rw [sgnN_toRep, sgnN_ccast_mul])

private lemma qSignCount_of_singleton {n : ℕ} {p : Q21} {k : ℕ}
    (hset : qRepNormSet n = {toRep (p ^ k)}) :
    qSignCount n = ((sgnN p : ℤ) : ℂ) ^ k := by
  rw [qSignCount, hset, Finset.sum_singleton, sgnN_toRep, sgnN_pow, Int.cast_pow]

lemma qSignCount_seven_pow (k : ℕ) : qSignCount (7 ^ k) = 1 := by
  rw [qSignCount_of_singleton (qRepNormSet_seven_pow k), sgnN_pi7]; norm_num

lemma qSignCount_three_pow (k : ℕ) : qSignCount (3 ^ k) = (-1) ^ k := by
  rw [qSignCount_of_singleton (qRepNormSet_three_pow k), sgnN_pi3]; norm_num

lemma qSignCount_inert_pow_even {q : ℕ} (hq : Nat.Prime q)
    (hmod : Inert21 q) (m : ℕ) :
    qSignCount (q ^ (2 * m)) = 1 := by
  rw [qSignCount_of_singleton (qRepNormSet_inert_pow_even hq hmod m), sgnN_natCast hq.pos]
  norm_num

lemma qSignCount_inert_pow_odd {q : ℕ} (hq : Nat.Prime q)
    (hmod : Inert21 q) (m : ℕ) :
    qSignCount (q ^ (2 * m + 1)) = 0 := by
  rw [qSignCount, qRepNormSet_inert_pow_odd hq hmod m, Finset.sum_empty]

lemma qSignCount_of_not_dvd {n : ℕ} (h3 : ¬ 3 ∣ n) :
    qSignCount n = chi3 (n : ZMod 3) * (qRepCount n : ℂ) := by
  have hterm : ∀ z ∈ qRepNormSet n, ((sgnN z : ℤ) : ℂ) = chi3 (n : ZMod 3) := by
    intro z hz
    obtain ⟨hzr, hzn⟩ := mem_qRepNormSet.mp hz
    have h := sgnN_eq_chi3 hzr.ne_zero (by rw [hzn]; exact h3)
    rw [hzn] at h
    exact h
  rw [qSignCount, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

private lemma not_three_dvd_pow {q : ℕ} (h : ¬ 3 ∣ q) (k : ℕ) : ¬ 3 ∣ q ^ k := fun hd =>
  h (Nat.prime_three.dvd_of_dvd_pow hd)

def kappaCoeff : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun n : ℕ => chi7 (n : ZMod 7)) *
    toArithmeticFunction (fun n : ℕ => chi3 (n : ZMod 3))

lemma kappaCoeff_isMultiplicative : ArithmeticFunction.IsMultiplicative kappaCoeff :=
  (DirichletCharacter.isMultiplicative_toArithmeticFunction chi7).mul
    (DirichletCharacter.isMultiplicative_toArithmeticFunction chi3)

lemma kappaCoeff_apply (n : ℕ) :
    kappaCoeff n = ∑ d ∈ n.divisors, chi7 (d : ZMod 7) * chi3 ((n / d : ℕ) : ZMod 3) := by
  rw [kappaCoeff, ArithmeticFunction.mul_apply]
  have hanti := Nat.sum_divisorsAntidiagonal (n := n) (f := fun a b =>
    (toArithmeticFunction (fun n : ℕ => chi7 (n : ZMod 7))) a *
      (toArithmeticFunction (fun n : ℕ => chi3 (n : ZMod 3))) b)
  rw [hanti]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := fun h => hn0 (by rw [h] at hdn; exact Nat.eq_zero_of_zero_dvd hdn)
  have hnd0 : n / d ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hd0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn⟩
  have h4 : (toArithmeticFunction (fun n : ℕ => chi7 (n : ZMod 7))) d = chi7 (d : ZMod 7) := by
    change (if d = 0 then 0 else chi7 (d : ZMod 7)) = _
    rw [ite_eq_right hd0]
  have h3 : (toArithmeticFunction (fun n : ℕ => chi3 (n : ZMod 3))) (n / d) =
      chi3 ((n / d : ℕ) : ZMod 3) := by
    change (if n / d = 0 then 0 else chi3 ((n / d : ℕ) : ZMod 3)) = _
    rw [ite_eq_right hnd0]
  rw [h4, h3]

lemma kappaCoeff_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    kappaCoeff (q ^ k) = ∑ i ∈ Finset.range (k + 1),
      chi7 ((q ^ i : ℕ) : ZMod 7) * chi3 ((q ^ (k - i) : ℕ) : ZMod 3) := by
  rw [kappaCoeff_apply, Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hq.pos]

private lemma kappa_term_identity (a c : ℂ) (hc : c ^ 2 = 1) {i k : ℕ} (hik : i ≤ k) :
    c ^ k * (a * c) ^ i = a ^ i * c ^ (k - i) := by
  have hk : c ^ k = c ^ (k - i) * c ^ i := by rw [← pow_add, Nat.sub_add_cancel hik]
  have h2 : c ^ i * c ^ i = 1 := by rw [← mul_pow, ← sq, hc, one_pow]
  rw [hk, mul_pow]
  calc c ^ (k - i) * c ^ i * (a ^ i * c ^ i) = a ^ i * c ^ (k - i) * (c ^ i * c ^ i) := by ring
    _ = a ^ i * c ^ (k - i) := by rw [h2, mul_one]

lemma qSignCount_prime_pow {q : ℕ} (hq : Nat.Prime q) (k : ℕ) :
    qSignCount (q ^ k) = kappaCoeff (q ^ k) := by
  rw [kappaCoeff_prime_pow hq k]
  simp only [chi7_natCast_pow, chi3_natCast_pow]
  by_cases hq3 : q = 3
  · subst hq3
    rw [qSignCount_three_pow, chi3_of_mod_zero (by decide), show chi7 ((3 : ℕ) : ZMod 7) = -1 by simpa using chi7_neg_3]
    rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, pow_zero, mul_one]
    · intro i hi hik
      have hlt : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik
      rw [zero_pow (by omega), mul_zero]
    · intro hk
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  · have h3 : ¬ 3 ∣ q := fun h =>
      hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h).symm
    rw [qSignCount_of_not_dvd (not_three_dvd_pow h3 k), qRepCount_prime_pow hq k,
      chi21_zetaMul_prime_pow hq k, chi3_natCast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [chi21_natCast_pow, chi21_eq_chi7_mul_chi3]
    exact kappa_term_identity _ _ (chi3_sq_of_not_dvd h3)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem qSignCount_eq_kappaCoeff (n : ℕ) : qSignCount n = kappaCoeff n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; rw [qSignCount_zero, ArithmeticFunction.map_zero]
    by_cases hn1 : n = 1
    · subst hn1; rw [qSignCount_one, kappaCoeff_isMultiplicative.map_one]
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    let k := n.factorization p
    have hpk : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk
    have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn0).pow_left k
    have hk_pos : 0 < k := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
    have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt hk_pos.ne'
    have hm_lt : m < n := Nat.div_lt_self (by omega) hpk_gt1
    rw [← hmul, qSignCount_mul_of_coprime hcop,
      kappaCoeff_isMultiplicative.map_mul_of_coprime hcop,
      qSignCount_prime_pow hp k, ih m hm_lt]

theorem qSignCount_eq_sum_divisors (n : ℕ) :
    qSignCount n = ∑ d ∈ n.divisors, chi7 (d : ZMod 7) * chi3 ((n / d : ℕ) : ZMod 3) := by
  rw [qSignCount_eq_kappaCoeff, kappaCoeff_apply]

def kappaL (s : ℂ) : ℂ := chi7.LFunction s * chi3.LFunction s

lemma kappaL_apply (s : ℂ) : kappaL s = chi7.LFunction s * chi3.LFunction s := rfl

lemma LSeriesSummable_kappaCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable kappaCoeff s :=
  ArithmeticFunction.LSeriesSummable_mul (OAI.LargePrimeGaps.LSeries_character_summable chi7 hs)
    (OAI.LargePrimeGaps.LSeries_character_summable chi3 hs)

lemma LSeries_kappaCoeff {s : ℂ} (hs : 1 < s.re) : LSeries kappaCoeff s = kappaL s := by
  rw [kappaCoeff, ArithmeticFunction.LSeries_mul'
    (OAI.LargePrimeGaps.LSeries_character_summable chi7 hs)
    (OAI.LargePrimeGaps.LSeries_character_summable chi3 hs),
    OAI.LargePrimeGaps.LSeries_character_eq chi7 hs,
    OAI.LargePrimeGaps.LSeries_character_eq chi3 hs]
  rfl

lemma LSeriesSummable_of_eq_qSignCount {f : ℕ → ℂ} (hf : ∀ n : ℕ, f n = qSignCount n) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable f s :=
  (LSeriesSummable_congr s
    (fun {n} _ => (hf n).trans (qSignCount_eq_kappaCoeff n))).mpr (LSeriesSummable_kappaCoeff hs)

lemma LSeries_eq_of_eq_qSignCount {f : ℕ → ℂ} (hf : ∀ n : ℕ, f n = qSignCount n) {s : ℂ}
    (hs : 1 < s.re) : LSeries f s = chi7.LFunction s * chi3.LFunction s := by
  rw [LSeries_congr (fun {n} _ => (hf n).trans (qSignCount_eq_kappaCoeff n)) s]
  exact LSeries_kappaCoeff hs

lemma LSeriesSummable_qSignCount {s : ℂ} (hs : 1 < s.re) : LSeriesSummable qSignCount s :=
  LSeriesSummable_of_eq_qSignCount (fun _ => rfl) hs

lemma LSeries_qSignCount {s : ℂ} (hs : 1 < s.re) :
    LSeries qSignCount s = chi7.LFunction s * chi3.LFunction s :=
  LSeries_eq_of_eq_qSignCount (fun _ => rfl) hs

lemma chi7_LFunction_one_ne_zero : chi7.LFunction 1 ≠ 0 :=
  DirichletCharacter.LFunction_apply_one_ne_zero chi7_ne_one

lemma chi3_LFunction_one_ne_zero : chi3.LFunction 1 ≠ 0 :=
  DirichletCharacter.LFunction_apply_one_ne_zero chi3_ne_one

lemma chi7_mul_chi3_LFunction_one_ne_zero : chi7.LFunction 1 * chi3.LFunction 1 ≠ 0 :=
  mul_ne_zero chi7_LFunction_one_ne_zero chi3_LFunction_one_ne_zero

lemma kappaL_one_ne_zero : kappaL 1 ≠ 0 := chi7_mul_chi3_LFunction_one_ne_zero

lemma chi7_mul_chi3_LFunction_differentiable :
    Differentiable ℂ (fun s : ℂ => chi7.LFunction s * chi3.LFunction s) :=
  (DirichletCharacter.differentiable_LFunction chi7_ne_one).mul
    (DirichletCharacter.differentiable_LFunction chi3_ne_one)

lemma kappaL_differentiable : Differentiable ℂ kappaL := chi7_mul_chi3_LFunction_differentiable

lemma kappaL_analyticAt (s : ℂ) : AnalyticAt ℂ kappaL s :=
  kappaL_differentiable.analyticAt s

private lemma mul_im_zero_of {a b : ℂ} (ha : a.im = 0) (hb : b.im = 0) : (a * b).im = 0 := by
  rw [Complex.mul_im, ha, hb, mul_zero, zero_mul, add_zero]

private lemma mul_re_pos_of {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (ha' : a.im = 0)
    (hb' : b.im = 0) : 0 < (a * b).re := by
  rw [Complex.mul_re, ha', hb', mul_zero, sub_zero]
  exact mul_pos ha hb

private lemma quadratic_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 ≤ x) : 0 < (χ.LFunction (x : ℂ)).re := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, Complex.ofReal_one]
    exact OAI.LargePrimeGaps.quadratic_LFunction_re_pos_one hχ hχ2
  · exact OAI.LargePrimeGaps.quadratic_LFunction_re_pos_of_one_lt hχ2 h

lemma kappaL_im {x : ℝ} (hx : 0 < x) : (kappaL (x : ℂ)).im = 0 :=
  mul_im_zero_of (OAI.LargePrimeGaps.quadratic_LFunction_im chi7_ne_one chi7_sq hx)
    (OAI.LargePrimeGaps.quadratic_LFunction_im chi3_ne_one chi3_sq hx)

set_option maxHeartbeats 800000 in
lemma kappaL_re_pos {x : ℝ} (hx : 1 ≤ x) : 0 < (kappaL (x : ℂ)).re :=
  mul_re_pos_of (quadratic_re_pos chi7_ne_one chi7_sq hx) (quadratic_re_pos chi3_ne_one chi3_sq hx)
    (OAI.LargePrimeGaps.quadratic_LFunction_im chi7_ne_one chi7_sq (lt_of_lt_of_le one_pos hx))
    (OAI.LargePrimeGaps.quadratic_LFunction_im chi3_ne_one chi3_sq (lt_of_lt_of_le one_pos hx))

lemma kappaL_one_pos : 0 < (kappaL 1).re ∧ (kappaL 1).im = 0 := by
  have h1 := kappaL_re_pos (x := 1) le_rfl
  have h2 := kappaL_im (x := 1) one_pos
  rw [Complex.ofReal_one] at h1 h2
  exact ⟨h1, h2⟩

end

end Q21Mitsui
