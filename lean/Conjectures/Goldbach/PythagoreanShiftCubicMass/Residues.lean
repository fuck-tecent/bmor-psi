import Conjectures.Goldbach.PythagoreanShiftCubicMass.Defs

noncomputable section

open Polynomial
open scoped BigOperators

namespace ShiftCube

private def residuePolynomial (N p : ℕ) : Polynomial (ZMod p) :=
  X * (C (N : ZMod p) - C (18 : ZMod p) * X ^ 2) *
    (C (N : ZMod p) - C (32 : ZMod p) * X ^ 2) *
    (C (N : ZMod p) - C (50 : ZMod p) * X ^ 2)

private theorem quadratic_degree {F : Type*} [Field F] (n a : F) (ha : a ≠ 0) :
    (C n - C a * X ^ 2).natDegree = 2 := by
  have hmul : (C a * X ^ 2).natDegree = 2 := natDegree_C_mul_X_pow _ _ ha
  have hlt : (C n).natDegree < (C a * X ^ 2).natDegree := by rw [natDegree_C, hmul]; decide
  rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hmul]

private theorem residuePolynomial_degree (N p : ℕ) (hp : p.Prime) (hp5 : 5 < p)
    [Fact p.Prime] : (residuePolynomial N p).natDegree = 7 := by
  have hsmall (n : ℕ) (hn0 : 0 < n) (hn5 : n ≤ 5) : ¬p ∣ n :=
    fun hd => (not_le_of_gt (hn5.trans_lt hp5)) (Nat.le_of_dvd hn0 hd)
  have hd18 : ¬p ∣ 18 := by
    intro hd
    rw [show (18 : ℕ) = 2 * 3 ^ 2 by decide, hp.dvd_mul] at hd
    exact hd.elim (hsmall 2 (by decide) (by decide))
      (fun h => hsmall 3 (by decide) (by decide) (hp.dvd_of_dvd_pow h))
  have hd32 : ¬p ∣ 32 := by
    intro hd
    rw [show (32 : ℕ) = 2 ^ 5 by decide] at hd
    exact hsmall 2 (by decide) (by decide) (hp.dvd_of_dvd_pow hd)
  have hd50 : ¬p ∣ 50 := by
    intro hd
    rw [show (50 : ℕ) = 2 * 5 ^ 2 by decide, hp.dvd_mul] at hd
    exact hd.elim (hsmall 2 (by decide) (by decide))
      (fun h => hsmall 5 (by decide) (by decide) (hp.dvd_of_dvd_pow h))
  have h18 : (18 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 18 p).not.mpr hd18
  have h32 : (32 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 32 p).not.mpr hd32
  have h50 : (50 : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 50 p).not.mpr hd50
  let A := C (N : ZMod p) - C (18 : ZMod p) * X ^ 2
  let B := C (N : ZMod p) - C (32 : ZMod p) * X ^ 2
  let D := C (N : ZMod p) - C (50 : ZMod p) * X ^ 2
  have hA : A.natDegree = 2 := quadratic_degree _ _ h18
  have hB : B.natDegree = 2 := quadratic_degree _ _ h32
  have hD : D.natDegree = 2 := quadratic_degree _ _ h50
  have nonzero_of_degree_two (f : Polynomial (ZMod p)) (hf : f.natDegree = 2) : f ≠ 0 := by
    intro h
    simp [h] at hf
  have hAn := nonzero_of_degree_two A hA
  have hBn := nonzero_of_degree_two B hB
  have hDn := nonzero_of_degree_two D hD
  have hXAn := mul_ne_zero (X_ne_zero : (X : Polynomial (ZMod p)) ≠ 0) hAn
  change (X * A * B * D).natDegree = 7
  rw [natDegree_mul (mul_ne_zero hXAn hBn) hDn,
    natDegree_mul hXAn hBn, natDegree_mul X_ne_zero hAn, natDegree_X, hA, hB, hD]

private def residueRoots (N p : ℕ) (hp : p.Prime) : Finset (ZMod p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  exact (residuePolynomial N p).roots.toFinset

private theorem residueRoots_card_le (N p : ℕ) (hp : p.Prime) (hp5 : 5 < p) :
    (residueRoots N p hp).card ≤ 7 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  unfold residueRoots
  exact (Multiset.toFinset_card_le _).trans
    ((card_roots' (residuePolynomial N p)).trans_eq (residuePolynomial_degree N p hp hp5))

private theorem mem_residueRoots {N K k p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hk : k ≤ K) (hNK : 50 * K ^ 2 ≤ N) (hdvd : p ∣ badValue N k) :
    (k : ZMod p) ∈ residueRoots N p hp := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hn : residuePolynomial N p ≠ 0 := by
    intro hz
    have h := residuePolynomial_degree N p hp hp5
    simp [hz] at h
  have hk2 : k ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hk 2
  have h50 : 50 * k ^ 2 ≤ N := (Nat.mul_le_mul_left 50 hk2).trans hNK
  have h32 : 32 * k ^ 2 ≤ N := (Nat.mul_le_mul_right _ (by decide : 32 ≤ 50)).trans h50
  have h18 : 18 * k ^ 2 ≤ N := (Nat.mul_le_mul_right _ (by decide : 18 ≤ 50)).trans h50
  simp only [residueRoots, Multiset.mem_toFinset, mem_roots hn, IsRoot]
  have hcast := (ZMod.natCast_eq_zero_iff (badValue N k) p).mpr hdvd
  simpa only [badValue, residuePolynomial, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_sub h18, Nat.cast_sub h32, Nat.cast_sub h50,
    eval_mul, eval_sub, eval_C, eval_pow, eval_X] using hcast

private theorem modEq_prime_product {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {a b : ℕ}
    (h : ∀ p ∈ S, a ≡ b [MOD p]) : a ≡ b [MOD ∏ p ∈ S, p] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p T hp ih =>
    have hmem : p ∈ insert p T := Finset.mem_insert_self p T
    have hT (q : ℕ) (hq : q ∈ T) : q ∈ insert p T := Finset.mem_insert_of_mem hq
    have hcoprime : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes (hS p hmem) (hS q (hT q hq))).mpr
        (fun heq => hp (heq.symm ▸ hq))
    rw [Finset.prod_insert hp]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcoprime).mp
      ⟨h p hmem, ih (fun q hq => hS q (hT q hq)) (fun q hq => h q (hT q hq))⟩

/-- The interval count is bounded by the number of quotient and residue tables. -/
theorem badValue_card_le (N K : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 5 < p)
    (hNK : 50 * K ^ 2 ≤ N) :
    ((Finset.Icc 1 K).filter (fun k => ∀ p ∈ S, p ∣ badValue N k)).card ≤
      (K / (∏ p ∈ S, p) + 1) * 7 ^ S.card := by
  classical
  let P := ∏ p ∈ S, p
  let roots (p : S) := residueRoots N p.1 (hS _ p.2).1
  let encode (k : ℕ) : ℕ × ((p : S) → ZMod p.1) :=
    (k / P, fun p => (k : ZMod p.1))
  let source := (Finset.Icc 1 K).filter (fun k => ∀ p ∈ S, p ∣ badValue N k)
  let target := (Finset.range (K / P + 1)) ×ˢ Fintype.piFinset roots
  have hmaps : Set.MapsTo encode (source : Set ℕ) target := by
    intro k hk
    have hk' := Finset.mem_filter.mp (show k ∈ source from hk)
    have hle := (Finset.mem_Icc.mp hk'.1).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)), ?_⟩
    exact Fintype.mem_piFinset.mpr fun p =>
      mem_residueRoots (hS _ p.2).1 (hS _ p.2).2 hle hNK (hk'.2 _ p.2)
  have hinj : (source : Set ℕ).InjOn encode := by
    intro a _ b _ hab
    have hdiv : a / P = b / P := congrArg Prod.fst hab
    have hmods : ∀ p ∈ S, a ≡ b [MOD p] := by
      intro p hp
      exact (ZMod.natCast_eq_natCast_iff a b p).mp
        (congrFun (congrArg Prod.snd hab) (⟨p, hp⟩ : S))
    have hmod : a % P = b % P := modEq_prime_product (fun p hp => (hS p hp).1) hmods
    calc
      a = a % P + P * (a / P) := (Nat.mod_add_div _ _).symm
      _ = b % P + P * (b / P) := by rw [hmod, hdiv]
      _ = b := Nat.mod_add_div _ _
  have hroot : (Fintype.piFinset roots).card ≤ 7 ^ S.card := by
    rw [Fintype.card_piFinset]
    calc
      ∏ p : S, (roots p).card ≤ ∏ _ : S, (7 : ℕ) :=
        Finset.prod_le_prod fun p _ => residueRoots_card_le N p.1 (hS _ p.2).1 (hS _ p.2).2
      _ = 7 ^ S.card := by simp
  calc
    source.card ≤ target.card := Finset.card_le_card_of_injOn encode hmaps hinj
    _ = (K / P + 1) * (Fintype.piFinset roots).card := by simp only [target, Finset.card_product, Finset.card_range]
    _ ≤ (K / P + 1) * 7 ^ S.card := Nat.mul_le_mul_left _ hroot

end ShiftCube
