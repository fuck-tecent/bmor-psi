import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.Setup
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.B5.MainB5
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.B5.Ez
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.EulerId
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Reduce
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Vaughan

/-!
# Section 10 Type I auxiliaries: Lemmas 10.2(i), 10.2(iii), `B° ≈ E_z`, and CRT counting

Proves:
- Exact formula and bounds for `nuab N a b p` via `ZMod p`.
- CRT residue-class bijection and count `card_ResSet_eq`.
- `Bp_close_EzM`: `|Bp z (x^(1/10)) n - EzM z |N|| ≤ C L^(-A)` from `B5.b5_proof` at `a = 1`.
- `lemma_10_2_i`: Lemma 10.2(i) from `perA_proof`.
- `lemma_10_2_iii`: Lemma 10.2(iii) by an elementary divisor bound.
-/

namespace KcShiftSec10

open scoped BigOperators
open Finset Filter KcShiftP71 KcShiftP71.TypeI

lemma abs_moebius_int_le_one (n : ℕ) : |(ArithmeticFunction.moebius n : ℤ)| ≤ 1 := by
  by_cases hs : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hs, abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp

lemma Ser_pos (N : ℤ) : 0 < Ser N := by
  unfold Ser
  have htprod : 0 < ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
    let head : ℕ → ℝ := fun n => if n = 3 then (3 / 4 : ℝ) else 1
    have hsplit : ∀ n : ℕ,
        (if Nat.Prime n ∧ 2 < n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1) =
        head n * B5.bT 3 n := by
      intro n
      dsimp only [head]
      unfold B5.bT KcSatheTarget.TIM.tC
      by_cases h3 : n = 3
      · subst h3
        have hpr3 : Nat.Prime 3 := by decide
        simp [hpr3]; norm_num
      · by_cases hle : n ≤ 3
        · have hnot : ¬ (Nat.Prime n ∧ 2 < n) := by
            intro h; omega
          simp [h3, hle, hnot]
        · simp [h3, hle]
    have hhead_m : Multipliable head :=
      multipliable_of_ne_finset_one (s := {3}) fun n hn => by
        dsimp only [head]; simp [show n ≠ 3 by simpa using hn]
    have hhead_val : ∏' n : ℕ, head n = 3 / 4 := by
      rw [tprod_eq_prod (s := {3}) fun n hn => by dsimp only [head]; simp [show n ≠ 3 by simpa using hn]]
      simp [head]
    have htail_ge : (1 / 2 : ℝ) ≤ ∏' n : ℕ, B5.bT 3 n := by
      have h1 := (B5.tprod_bT 3 le_rfl).1
      norm_num at h1; exact h1
    rw [tprod_congr hsplit, hhead_m.tprod_mul (B5.bT_multipliable 3), hhead_val]
    linarith
  have hfin : 0 < ∏ p ∈ N.natAbs.primeFactors,
      if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    refine Finset.prod_pos fun p _ => ?_
    split_ifs with h
    · have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
      have h1 : 0 < (p : ℝ) - 1 := by linarith
      have h2 : 0 < (p : ℝ) - 2 := by linarith
      positivity
    · norm_num
  positivity

/-- Local root count `ν_p(a, b)` for reduced residues `u mod p` with `p ∣ (au + N)(bu + N)`. -/
noncomputable def nuab (N : ℤ) (a b p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun u =>
    Nat.Coprime u p ∧
    (((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)) % (p : ℤ) = 0)).card

/-- Multiplicative extension `ν_{a,b}(e) = ∏_{p ∣ e} ν_p(a, b)`. -/
noncomputable def nuabMul (N : ℤ) (a b e : ℕ) : ℕ :=
  ∏ p ∈ e.primeFactors, nuab N a b p

/-- Truncated singular factor `V_{a,b}(z) = ∏_{p ≤ z prime} (1 - ν_p(a,b)/(p - 1))`. -/
noncomputable def Vab (z : ℝ) (N : ℤ) (a b : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime,
    (1 - (nuab N a b p : ℝ) / ((p : ℝ) - 1))

/-- Product of primes `p ≤ z` with `ν_p(a, b) ≥ 1`. -/
noncomputable def Piab (z : ℝ) (N : ℤ) (a b : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ 1 ≤ nuab N a b p), p

lemma squarefree_Piab (z : ℝ) (N : ℤ) (a b : ℕ) : Squarefree (Piab z N a b) := by
  unfold Piab
  have aux : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → Squarefree (∏ p ∈ s, p) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hpp : Nat.Prime p := hs p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hpp (hs q (Finset.mem_insert_of_mem hq))).mpr
            (fun h => hp (h ▸ hq))
      exact Nat.squarefree_mul_iff.mpr ⟨hcop, hpp.prime.squarefree,
        ih fun q hq => hs q (Finset.mem_insert_of_mem hq)⟩
  exact aux _ fun p hp => (Finset.mem_filter.mp hp).2.1

lemma Piab_pos (z : ℝ) (N : ℤ) (a b : ℕ) : 0 < Piab z N a b := by
  unfold Piab
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos

private lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : Nat.Prime p) (s : Finset ℕ) :
    p ∣ ∏ q ∈ s, q ↔ ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih]
    constructor
    · rintro (h | ⟨q, hq, hd⟩)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · exact ⟨q, Finset.mem_insert_of_mem hq, hd⟩
    · rintro ⟨q, hq, hd⟩
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact Or.inl hd
      · exact Or.inr ⟨q, hq', hd⟩

lemma prime_dvd_Piab_iff (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a b p : ℕ) (hp : Nat.Prime p) :
    p ∣ Piab z N a b ↔ (p : ℝ) ≤ z ∧ 1 ≤ nuab N a b p := by
  unfold Piab
  rw [prime_dvd_finset_prod_iff hp]
  constructor
  · rintro ⟨q, hq, hd⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    have heq : p = q := ((Nat.prime_dvd_prime_iff_eq hp hq.2.1).mp hd)
    subst heq
    exact ⟨le_trans (by exact_mod_cast hq.1.2) (Nat.floor_le hz), hq.2.2⟩
  · rintro ⟨hle, hnu⟩
    refine ⟨p, ?_, dvd_rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp.one_lt.le, Nat.le_floor hle⟩, hp, hnu⟩

open Classical in
lemma nuab_eq_card_zmod (N : ℤ) (a b p : ℕ) [NeZero p] (hp : Nat.Prime p) :
    nuab N a b p =
      (Finset.univ.filter (fun u : ZMod p =>
        IsUnit u ∧ (((a : ZMod p) * u + (N : ZMod p)) * ((b : ZMod p) * u + (N : ZMod p)) = 0))).card := by
  have : Fact p.Prime := ⟨hp⟩
  unfold nuab
  refine Finset.card_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_range] at hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime u p).mpr hu.2.1, ?_⟩
    have hd : (p : ℤ) ∣ ((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N) :=
      Int.dvd_of_emod_eq_zero hu.2.2
    have hz : ((((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    simpa using hz
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
    have h1 := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hu₁.1, ZMod.val_natCast_of_lt hu₂.1] at h1
  · intro u hu
    rw [Finset.mem_filter] at hu
    refine ⟨u.val, ?_, ZMod.natCast_zmod_val u⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt u, (ZMod.isUnit_iff_coprime u.val p).mp (by simpa using hu.2.1), ?_⟩
    have hz : ((((a : ℤ) * (u.val : ℤ) + N) * ((b : ℤ) * (u.val : ℤ) + N) : ℤ) : ZMod p) = 0 := by
      simpa using hu.2.2
    exact Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)

open Classical in
lemma nuab_zero_of_dvd_N {N : ℤ} {a b p : ℕ} (hcop : Nat.Coprime (a * b) N.natAbs)
    (hp : Nat.Prime p) (hd : p ∣ N.natAbs) : nuab N a b p = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [nuab_eq_card_zmod N a b p hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ ⟨hu, hz⟩
  have hN0 : (N : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd N p).mpr (Int.ofNat_dvd_left.mpr hd)
  have hpa : ¬ p ∣ a := fun h => by
    have : p ∣ Nat.gcd (a * b) N.natAbs := Nat.dvd_gcd (dvd_mul_of_dvd_left h b) hd
    rw [hcop.gcd_eq_one] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hpb : ¬ p ∣ b := fun h => by
    have : p ∣ Nat.gcd (a * b) N.natAbs := Nat.dvd_gcd (dvd_mul_of_dvd_right h a) hd
    rw [hcop.gcd_eq_one] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h; exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h)
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h; exact hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hu0 : u ≠ 0 := hu.ne_zero
  rw [hN0, add_zero, add_zero] at hz
  rcases mul_eq_zero.mp hz with h1 | h2
  · rcases mul_eq_zero.mp h1 with ha | hu'; exact ha0 ha; exact hu0 hu'
  · rcases mul_eq_zero.mp h2 with hb | hu'; exact hb0 hb; exact hu0 hu'

open Classical in
lemma nuab_formula {N : ℤ} {a b p : ℕ} (hp : Nat.Prime p) (hN : ¬ p ∣ N.natAbs) :
    nuab N a b p =
      (if p ∣ a then 0 else 1) + (if p ∣ b then 0 else 1) -
      (if ¬ p ∣ a ∧ ¬ p ∣ b ∧ (p : ℤ) ∣ (a : ℤ) - (b : ℤ) then 1 else 0) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  rw [nuab_eq_card_zmod N a b p hp]
  have hN0 : (N : ZMod p) ≠ 0 := fun h =>
    hN (Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd N p).mp h))
  let Sa : Finset (ZMod p) := if (a : ZMod p) = 0 then ∅ else {-(N : ZMod p) * (a : ZMod p)⁻¹}
  let Sb : Finset (ZMod p) := if (b : ZMod p) = 0 then ∅ else {-(N : ZMod p) * (b : ZMod p)⁻¹}
  have hfilt : Finset.univ.filter (fun u : ZMod p =>
      IsUnit u ∧ (((a : ZMod p) * u + (N : ZMod p)) * ((b : ZMod p) * u + (N : ZMod p)) = 0)) =
      Sa ∪ Sb := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, isUnit_iff_ne_zero]
    constructor
    · rintro ⟨hu, hz⟩
      rcases mul_eq_zero.mp hz with h1 | h2
      · left
        have ha : (a : ZMod p) ≠ 0 := fun h => by rw [h, zero_mul, zero_add] at h1; exact hN0 h1
        dsimp only [Sa]; rw [if_neg ha, Finset.mem_singleton]
        have : (a : ZMod p) * u = -(N : ZMod p) := eq_neg_of_add_eq_zero_left h1
        calc u = (a : ZMod p) * u * (a : ZMod p)⁻¹ := by rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          _ = -(N : ZMod p) * (a : ZMod p)⁻¹ := by rw [this]
      · right
        have hb : (b : ZMod p) ≠ 0 := fun h => by rw [h, zero_mul, zero_add] at h2; exact hN0 h2
        dsimp only [Sb]; rw [if_neg hb, Finset.mem_singleton]
        have : (b : ZMod p) * u = -(N : ZMod p) := eq_neg_of_add_eq_zero_left h2
        calc u = (b : ZMod p) * u * (b : ZMod p)⁻¹ := by rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]
          _ = -(N : ZMod p) * (b : ZMod p)⁻¹ := by rw [this]
    · rintro (hu | hu)
      · dsimp only [Sa] at hu
        by_cases ha : (a : ZMod p) = 0
        · rw [if_pos ha] at hu; simp at hu
        · rw [if_neg ha, Finset.mem_singleton] at hu; subst hu
          refine ⟨mul_ne_zero (neg_ne_zero.mpr hN0) (inv_ne_zero ha), ?_⟩
          have : (a : ZMod p) * (-(N : ZMod p) * (a : ZMod p)⁻¹) + (N : ZMod p) = 0 := by
            rw [mul_comm (-(N : ZMod p)), ← mul_assoc, mul_inv_cancel₀ ha, one_mul, neg_add_cancel]
          rw [this, zero_mul]
      · dsimp only [Sb] at hu
        by_cases hb : (b : ZMod p) = 0
        · rw [if_pos hb] at hu; simp at hu
        · rw [if_neg hb, Finset.mem_singleton] at hu; subst hu
          refine ⟨mul_ne_zero (neg_ne_zero.mpr hN0) (inv_ne_zero hb), ?_⟩
          have : (b : ZMod p) * (-(N : ZMod p) * (b : ZMod p)⁻¹) + (N : ZMod p) = 0 := by
            rw [mul_comm (-(N : ZMod p)), ← mul_assoc, mul_inv_cancel₀ hb, one_mul, neg_add_cancel]
          rw [this, mul_zero]
  rw [hfilt]
  by_cases ha : p ∣ a <;> by_cases hb : p ∣ b
  · have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr ha
    have hb0 : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hb
    simp [Sa, Sb, ha0, hb0, ha, hb]
  · have ha0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr ha
    have hb0 : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff b p).mp h)
    simp [Sa, Sb, ha0, hb0, ha, hb]
  · have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
    have hb0 : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hb
    simp [Sa, Sb, ha0, hb0, ha, hb]
  · have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.natCast_eq_zero_iff a p).mp h)
    have hb0 : (b : ZMod p) ≠ 0 := fun h => hb ((ZMod.natCast_eq_zero_iff b p).mp h)
    have hSa : Sa = {-(N : ZMod p) * (a : ZMod p)⁻¹} := if_neg ha0
    have hSb : Sb = {-(N : ZMod p) * (b : ZMod p)⁻¹} := if_neg hb0
    rw [hSa, hSb]
    by_cases hab : (p : ℤ) ∣ (a : ℤ) - (b : ℤ)
    · have habZ : (a : ZMod p) = (b : ZMod p) := by
        have h0 : (((a : ℤ) - (b : ℤ) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hab
        simpa [sub_eq_zero] using h0
      rw [habZ, Finset.union_idempotent, Finset.card_singleton]
      simp [ha, hb, hab]
    · have habZ : (a : ZMod p) ≠ (b : ZMod p) := fun h => by
        apply hab
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simpa [sub_eq_zero] using h
      have hne : -(N : ZMod p) * (a : ZMod p)⁻¹ ≠ -(N : ZMod p) * (b : ZMod p)⁻¹ := by
        intro h
        have hinv : (a : ZMod p)⁻¹ = (b : ZMod p)⁻¹ := mul_left_cancel₀ (neg_ne_zero.mpr hN0) h
        exact habZ (inv_injective hinv)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.mpr hne),
        Finset.card_singleton, Finset.card_singleton]
      simp [ha, hb, hab]

lemma nuab_le_two {N : ℤ} {a b p : ℕ} (hcop : Nat.Coprime (a * b) N.natAbs)
    (hp : Nat.Prime p) : nuab N a b p ≤ 2 := by
  by_cases hN : p ∣ N.natAbs
  · rw [nuab_zero_of_dvd_N hcop hp hN]; omega
  · rw [nuab_formula hp hN]; split_ifs <;> omega

lemma nuab_le_pred {N : ℤ} {a b p : ℕ} (hcop : Nat.Coprime (a * b) N.natAbs)
    (hNe : Even N) (hp : Nat.Prime p) : nuab N a b p ≤ p - 1 := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2N : 2 ∣ N.natAbs := by
      obtain ⟨m, hm⟩ := hNe
      have : N = 2 * m := by linarith
      rw [this, Int.natAbs_mul]; exact dvd_mul_right 2 _
    rw [nuab_zero_of_dvd_N hcop Nat.prime_two h2N]; omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have := nuab_le_two hcop hp; omega

lemma nuabMul_le_two_pow {N : ℤ} {a b e : ℕ} (hcop : Nat.Coprime (a * b) N.natAbs) :
    nuabMul N a b e ≤ 2 ^ e.primeFactors.card := by
  unfold nuabMul
  calc ∏ p ∈ e.primeFactors, nuab N a b p
      ≤ ∏ _p ∈ e.primeFactors, 2 := Finset.prod_le_prod fun p hp =>
        nuab_le_two hcop (Nat.prime_of_mem_primeFactors hp)
    _ = 2 ^ e.primeFactors.card := by rw [Finset.prod_const]

/-- CRT residue set modulo `t * t' * e`. -/
noncomputable def ResSet (N : ℤ) (a b t t' e : ℕ) : Finset ℕ :=
  (Finset.range (t * t' * e)).filter (fun u =>
    Nat.Coprime u (t * t' * e) ∧
    ((t : ℤ) ∣ (a : ℤ) * (u : ℤ) + N) ∧
    ((t' : ℤ) ∣ (b : ℤ) * (u : ℤ) + N) ∧
    ((e : ℤ) ∣ ((a : ℤ) * (u : ℤ) + N) * ((b : ℤ) * (u : ℤ) + N)))

open Classical in
private noncomputable def solSingle (N : ℤ) (a m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun u : ZMod m => IsUnit u ∧ (a : ZMod m) * u + (N : ZMod m) = 0)

open Classical in
private noncomputable def solPair (N : ℤ) (a b m : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun u : ZMod m =>
    IsUnit u ∧ (((a : ZMod m) * u + (N : ZMod m)) * ((b : ZMod m) * u + (N : ZMod m)) = 0))

open Classical in
private lemma card_solSingle_eq_one {N : ℤ} {a m : ℕ} [NeZero m]
    (hca : Nat.Coprime a m) (hcN : Nat.Coprime N.natAbs m) :
    (solSingle N a m).card = 1 := by
  let ua : (ZMod m)ˣ := ZMod.unitOfCoprime a hca
  have hNunit : IsUnit (N : ZMod m) := by
    have h1 : IsUnit ((N.natAbs : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime N.natAbs m).mpr hcN
    rcases Int.natAbs_eq N with h | h
    · have : (N : ZMod m) = ((N.natAbs : ℕ) : ZMod m) := by
        rw [← Int.cast_natCast, ← h]
      rwa [this]
    · have : (N : ZMod m) = -((N.natAbs : ℕ) : ZMod m) := by
        rw [← Int.cast_natCast, ← Int.cast_neg, ← h]
      rw [this]; exact h1.neg
  let u0 : ZMod m := -(N : ZMod m) * (ua⁻¹ : (ZMod m)ˣ)
  have hu0_unit : IsUnit u0 := (hNunit.neg).mul (Units.isUnit ua⁻¹)
  have hset : solSingle N a m = {u0} := by
    ext u
    simp only [solSingle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h0⟩
      have h1 : (ua : ZMod m) * u = -(N : ZMod m) := by
        have : (ua : ZMod m) = (a : ZMod m) := ZMod.coe_unitOfCoprime a hca
        rw [this]; exact eq_neg_of_add_eq_zero_left h0
      calc u = (ua⁻¹ : (ZMod m)ˣ) * ((ua : ZMod m) * u) := by
            rw [← mul_assoc]; simp
        _ = (ua⁻¹ : (ZMod m)ˣ) * (-(N : ZMod m)) := by rw [h1]
        _ = u0 := by dsimp only [u0]; ring
    · rintro rfl
      refine ⟨hu0_unit, ?_⟩
      have hcoe : (a : ZMod m) = (ua : ZMod m) := (ZMod.coe_unitOfCoprime a hca).symm
      rw [hcoe]; dsimp only [u0]
      calc (ua : ZMod m) * (-(N : ZMod m) * (ua⁻¹ : (ZMod m)ˣ)) + (N : ZMod m)
          = -(N : ZMod m) * ((ua : ZMod m) * (ua⁻¹ : (ZMod m)ˣ)) + (N : ZMod m) := by ring
        _ = -(N : ZMod m) * 1 + (N : ZMod m) := by rw [Units.mul_inv]
        _ = 0 := by ring
  rw [hset, Finset.card_singleton]

open Classical in
private lemma card_solPair_mul {N : ℤ} {a b m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : Nat.Coprime m₁ m₂) :
    haveI : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂)⟩
    (solPair N a b (m₁ * m₂)).card = (solPair N a b m₁).card * (solPair N a b m₂).card := by
  have : NeZero (m₁ * m₂) := ⟨mul_ne_zero (NeZero.ne m₁) (NeZero.ne m₂)⟩
  let e := ZMod.chineseRemainder hcop
  rw [← Finset.card_product]
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu
    rw [solPair, Finset.mem_filter] at hu
    rw [Finset.mem_product, solPair, solPair, Finset.mem_filter, Finset.mem_filter]
    have hunit : IsUnit (e u) := hu.2.1.map e.toMonoidHom
    rw [Prod.isUnit_iff] at hunit
    have hzero : e (((a : ZMod (m₁ * m₂)) * u + (N : ZMod (m₁ * m₂))) *
        ((b : ZMod (m₁ * m₂)) * u + (N : ZMod (m₁ * m₂)))) = 0 := by rw [hu.2.2, map_zero]
    simp only [map_mul, map_add, map_natCast, map_intCast] at hzero
    have hzero1 : ((a : ZMod m₁) * (e u).1 + (N : ZMod m₁)) *
        ((b : ZMod m₁) * (e u).1 + (N : ZMod m₁)) = 0 := by
      have := congrArg Prod.fst hzero; simpa using this
    have hzero2 : ((a : ZMod m₂) * (e u).2 + (N : ZMod m₂)) *
        ((b : ZMod m₂) * (e u).2 + (N : ZMod m₂)) = 0 := by
      have := congrArg Prod.snd hzero; simpa using this
    exact ⟨⟨Finset.mem_univ _, hunit.1, hzero1⟩, ⟨Finset.mem_univ _, hunit.2, hzero2⟩⟩
  · intro u₁ _ u₂ _ h; exact e.injective h
  · intro p hp
    rw [Finset.mem_product, solPair, solPair, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    rw [solPair, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hunit : IsUnit p := Prod.isUnit_iff.mpr ⟨hp.1.2.1, hp.2.2.1⟩
      exact hunit.map e.symm.toMonoidHom
    · apply e.injective
      rw [map_zero]
      simp only [map_mul, map_add, map_natCast, map_intCast, e.apply_symm_apply]
      exact Prod.ext hp.1.2.2 hp.2.2.2

open Classical in
private lemma card_solPair_eq_nuabMul {N : ℤ} {a b e : ℕ} [NeZero e] (he : 1 ≤ e) (hsq : Squarefree e) :
    (solPair N a b e).card = nuabMul N a b e := by
  have aux : ∀ n : ℕ, ∀ e : ℕ, [NeZero e] → e.primeFactors.card = n → 1 ≤ e → Squarefree e →
      (solPair N a b e).card = nuabMul N a b e := by
    intro n
    induction n with
    | zero =>
      intro e _ hc he1 hsqe
      have he_eq : e = 1 := by
        have h1 := (Nat.prod_primeFactors_of_squarefree hsqe).symm
        rw [Finset.card_eq_zero.mp hc, Finset.prod_empty] at h1
        exact h1
      subst he_eq
      unfold nuabMul solPair
      rw [Nat.primeFactors_one, Finset.prod_empty]
      have hfilt : Finset.univ.filter (fun u : ZMod 1 =>
          IsUnit u ∧ ((a : ZMod 1) * u + (N : ZMod 1)) * ((b : ZMod 1) * u + (N : ZMod 1)) = 0) =
          Finset.univ :=
        Finset.filter_true_of_mem fun u _ => ⟨isUnit_of_subsingleton u, Subsingleton.elim _ _⟩
      rw [hfilt, Finset.card_univ, ZMod.card]
    | succ m ih =>
      intro e _ hc he1 hsqe
      have hne : e.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hne
      have hpr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ e := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨e', rfl⟩ := hpd
      have he'1 : 1 ≤ e' := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at he1
      have hcop : Nat.Coprime p e' := (Nat.squarefree_mul_iff.mp hsqe).1
      have hsq' : Squarefree e' := (Nat.squarefree_mul_iff.mp hsqe).2.2
      have : NeZero p := ⟨hpr.ne_zero⟩
      have : NeZero e' := ⟨by omega⟩
      have hpf : (p * e').primeFactors = insert p e'.primeFactors := by
        rw [Nat.primeFactors_mul hpr.ne_zero (by omega), hpr.primeFactors, Finset.singleton_union]
      have hp_not : p ∉ e'.primeFactors := fun h => by
        have h1 : p ∣ Nat.gcd p e' := Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h)
        rw [hcop.gcd_eq_one] at h1; exact hpr.one_lt.ne' (Nat.dvd_one.mp h1)
      have hc' : e'.primeFactors.card = m := by
        rw [hpf, Finset.card_insert_of_notMem hp_not] at hc; omega
      have hmul_eq : (solPair N a b (p * e')).card = (solPair N a b p).card * (solPair N a b e').card :=
        card_solPair_mul hcop
      have hp_eq : (solPair N a b p).card = nuab N a b p := by
        rw [nuab_eq_card_zmod N a b p hpr]; rfl
      rw [hmul_eq, hp_eq, ih e' hc' he'1 hsq']
      unfold nuabMul
      rw [hpf, Finset.prod_insert hp_not]
  exact aux e.primeFactors.card e rfl he hsq

open Classical in
lemma card_ResSet_eq {N : ℤ} {a b t t' e : ℕ}
    (ht : 1 ≤ t) (ht' : 1 ≤ t') (he : 1 ≤ e) (hsqe : Squarefree e)
    (htt' : Nat.Coprime t t') (hte : Nat.Coprime t e) (ht'e : Nat.Coprime t' e)
    (hct_a : Nat.Coprime a t) (hct_N : Nat.Coprime N.natAbs t)
    (hct'_b : Nat.Coprime b t') (hct'_N : Nat.Coprime N.natAbs t') :
    (ResSet N a b t t' e).card = nuabMul N a b e := by
  have : NeZero t := ⟨by omega⟩
  have : NeZero t' := ⟨by omega⟩
  have : NeZero e := ⟨by omega⟩
  have : NeZero (t * t') := ⟨by positivity⟩
  have : NeZero (t * t' * e) := ⟨by positivity⟩
  have hcop12 : Nat.Coprime (t * t') e := hte.mul_left ht'e
  let φ1 := ZMod.chineseRemainder hcop12
  let φ2 := ZMod.chineseRemainder htt'
  let Φ : ZMod (t * t' * e) ≃ (ZMod t × ZMod t') × ZMod e :=
    φ1.toEquiv.trans (Equiv.prodCongr φ2.toEquiv (Equiv.refl (ZMod e)))
  have hcard : ((solSingle N a t ×ˢ solSingle N b t') ×ˢ solPair N a b e).card = nuabMul N a b e := by
    rw [Finset.card_product, Finset.card_product,
      card_solSingle_eq_one hct_a hct_N, card_solSingle_eq_one hct'_b hct'_N,
      card_solPair_eq_nuabMul he hsqe, one_mul, one_mul]
  rw [← hcard]
  refine Finset.card_bij (fun u _ => Φ (u : ZMod (t * t' * e))) ?_ ?_ ?_
  · intro u hu
    rw [ResSet, Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨hcop_u, hdt, hdt', hde⟩ := hu.2
    have hunit : IsUnit (u : ZMod (t * t' * e)) := (ZMod.isUnit_iff_coprime u _).mpr hcop_u
    have h1 : IsUnit (φ1 (u : ZMod (t * t' * e))) := hunit.map φ1.toMonoidHom
    rw [Prod.isUnit_iff] at h1
    have h2 : IsUnit (φ2 (φ1 (u : ZMod (t * t' * e))).1) := h1.1.map φ2.toMonoidHom
    rw [Prod.isUnit_iff] at h2
    have hφ1u : φ1 (u : ZMod (t * t' * e)) = ((u : ZMod (t * t')), (u : ZMod e)) := by
      rw [map_natCast]; rfl
    have hφ2u : φ2 (u : ZMod (t * t')) = ((u : ZMod t), (u : ZMod t')) := by
      rw [map_natCast]; rfl
    have hΦu : Φ (u : ZMod (t * t' * e)) = (((u : ZMod t), (u : ZMod t')), (u : ZMod e)) := by
      change (φ2 (φ1 (u : ZMod (t * t' * e))).1, (φ1 (u : ZMod (t * t' * e))).2) = _
      rw [hφ1u, hφ2u]
    rw [hφ1u, hφ2u] at h2
    rw [hφ1u] at h1
    rw [hΦu]
    simp only [Finset.mem_product, solSingle, solPair, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨⟨⟨h2.1, ?_⟩, ⟨h2.2, ?_⟩⟩, ⟨h1.2, ?_⟩⟩
    · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ t).mpr hdt
    · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ t').mpr hdt'
    · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).mpr hde
  · intro u₁ hu₁ u₂ hu₂ heq
    rw [ResSet, Finset.mem_filter, Finset.mem_range] at hu₁ hu₂
    have hZ : (u₁ : ZMod (t * t' * e)) = (u₂ : ZMod (t * t' * e)) := Φ.injective heq
    have hval := congrArg ZMod.val hZ
    rwa [ZMod.val_natCast_of_lt hu₁.1, ZMod.val_natCast_of_lt hu₂.1] at hval
  · intro ⟨⟨ut, ut'⟩, ue⟩ hp
    simp only [Finset.mem_product, solSingle, solPair, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let x : ZMod (t * t' * e) := Φ.symm ((ut, ut'), ue)
    refine ⟨x.val, ?_, by rw [ZMod.natCast_zmod_val]; exact Φ.apply_symm_apply _⟩
    have hΦx : Φ x = ((ut, ut'), ue) := Φ.apply_symm_apply _
    have hφ1x : φ1 x = (φ2.symm (ut, ut'), ue) := by
      have h := congrArg (fun p => (φ2.symm p.1, p.2)) hΦx
      simpa [Φ] using h
    have hx_unit : IsUnit x := by
      have hu12 : IsUnit (φ2.symm (ut, ut')) :=
        (Prod.isUnit_iff.mpr ⟨hp.1.1.1, hp.1.2.1⟩).map φ2.symm.toMonoidHom
      have hu_all : IsUnit (φ2.symm (ut, ut'), ue) := Prod.isUnit_iff.mpr ⟨hu12, hp.2.1⟩
      rw [← hφ1x] at hu_all
      simpa using hu_all.map φ1.symm.toMonoidHom
    have hφ1x_val : φ1 x = ((x.val : ZMod (t * t')), (x.val : ZMod e)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast]; rfl
    have hφ2x_val : φ2 (x.val : ZMod (t * t')) = ((x.val : ZMod t), (x.val : ZMod t')) := by
      rw [map_natCast]; rfl
    have hcast_t : (x.val : ZMod t) = ut := by
      have h1 : (φ2 (φ1 x).1).1 = ut := by rw [hφ1x]; simp
      have h2 : (φ2 (φ1 x).1).1 = (x.val : ZMod t) := by rw [hφ1x_val, hφ2x_val]
      exact h2.symm.trans h1
    have hcast_t' : (x.val : ZMod t') = ut' := by
      have h1 : (φ2 (φ1 x).1).2 = ut' := by rw [hφ1x]; simp
      have h2 : (φ2 (φ1 x).1).2 = (x.val : ZMod t') := by rw [hφ1x_val, hφ2x_val]
      exact h2.symm.trans h1
    have hcast_e : (x.val : ZMod e) = ue := by
      have h1 : (φ1 x).2 = ue := by rw [hφ1x]
      have h2 : (φ1 x).2 = (x.val : ZMod e) := by rw [hφ1x_val]
      exact h2.symm.trans h1
    rw [ResSet, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt x, (ZMod.isUnit_iff_coprime x.val _).mp (by simpa using hx_unit), ?_, ?_, ?_⟩
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hcast_t]; exact hp.1.1.2
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hcast_t']; exact hp.1.2.2
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hcast_e]; exact hp.2.2

lemma mem_ResSet_iff {N : ℤ} {a b t t' e q : ℕ} (ht : 1 ≤ t) (ht' : 1 ≤ t') (he : 1 ≤ e)
    (hcop_q : Nat.Coprime q (t * t' * e)) :
    q % (t * t' * e) ∈ ResSet N a b t t' e ↔
      ((t : ℤ) ∣ (a : ℤ) * (q : ℤ) + N) ∧
      ((t' : ℤ) ∣ (b : ℤ) * (q : ℤ) + N) ∧
      ((e : ℤ) ∣ ((a : ℤ) * (q : ℤ) + N) * ((b : ℤ) * (q : ℤ) + N)) := by
  set m := t * t' * e
  have hm0 : 0 < m := by positivity
  have hmod_lt : q % m < m := Nat.mod_lt q hm0
  have hcop_mod : Nat.Coprime (q % m) m := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop_q.gcd_eq_one
  have hq_eq : (q : ℤ) = (m : ℤ) * ((q / m : ℕ) : ℤ) + ((q % m : ℕ) : ℤ) := by
    have h1 := Nat.div_add_mod q m
    have := congrArg (Int.ofNat) h1
    simpa [Int.ofNat_eq_natCast] using this.symm
  have hdvd_shift : ∀ d : ℕ, d ∣ m → ∀ c : ℕ,
      ((d : ℤ) ∣ (c : ℤ) * ((q % m : ℕ) : ℤ) + N) ↔ ((d : ℤ) ∣ (c : ℤ) * (q : ℤ) + N) := by
    intro d hd c
    have hdZ : (d : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr hd
    have hdiff : (c : ℤ) * (q : ℤ) + N - ((c : ℤ) * ((q % m : ℕ) : ℤ) + N) =
        (m : ℤ) * ((c : ℤ) * ((q / m : ℕ) : ℤ)) := by rw [hq_eq]; ring
    have hd_diff : (d : ℤ) ∣ (c : ℤ) * (q : ℤ) + N - ((c : ℤ) * ((q % m : ℕ) : ℤ) + N) := by
      rw [hdiff]; exact dvd_mul_of_dvd_left hdZ _
    constructor
    · intro h; have := dvd_add h hd_diff; rwa [add_sub_cancel] at this
    · intro h; have := dvd_sub h hd_diff; rwa [sub_sub_cancel] at this
  have hprod_shift :
      ((e : ℤ) ∣ ((a : ℤ) * ((q % m : ℕ) : ℤ) + N) * ((b : ℤ) * ((q % m : ℕ) : ℤ) + N)) ↔
      ((e : ℤ) ∣ ((a : ℤ) * (q : ℤ) + N) * ((b : ℤ) * (q : ℤ) + N)) := by
    have heZ : (e : ℤ) ∣ (m : ℤ) := Int.ofNat_dvd.mpr (dvd_mul_left e (t * t'))
    have hdiff :
        ((a : ℤ) * (q : ℤ) + N) * ((b : ℤ) * (q : ℤ) + N) -
        ((a : ℤ) * ((q % m : ℕ) : ℤ) + N) * ((b : ℤ) * ((q % m : ℕ) : ℤ) + N) =
        (m : ℤ) * ((q / m : ℕ) : ℤ) *
          ((a : ℤ) * ((b : ℤ) * (q : ℤ) + N) + (b : ℤ) * ((a : ℤ) * ((q % m : ℕ) : ℤ) + N)) := by
      rw [hq_eq]; ring
    have he_diff : (e : ℤ) ∣
        ((a : ℤ) * (q : ℤ) + N) * ((b : ℤ) * (q : ℤ) + N) -
        ((a : ℤ) * ((q % m : ℕ) : ℤ) + N) * ((b : ℤ) * ((q % m : ℕ) : ℤ) + N) := by
      rw [hdiff]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left heZ _) _
    constructor
    · intro h; have := dvd_add h he_diff; rwa [add_sub_cancel] at this
    · intro h; have := dvd_sub h he_diff; rwa [sub_sub_cancel] at this
  unfold ResSet
  simp only [Finset.mem_filter, Finset.mem_range]
  have hdt : t ∣ m := dvd_mul_of_dvd_left (dvd_mul_right t t') e
  have hdt' : t' ∣ m := dvd_mul_of_dvd_left (dvd_mul_left t' t) e
  rw [hdvd_shift t hdt a, hdvd_shift t' hdt' b, hprod_shift]
  exact ⟨fun h => h.2.2, fun h => ⟨hmod_lt, hcop_mod, h⟩⟩

/-- `EzM z |N|` is nonnegative and at most `C * L^3`, and `Bp z (x^(1/10)) n` is uniformly
close to `EzM z |N|` (via `B5.b5_proof` at `a = 1`). -/
lemma Bp_close_EzM (ζ' : ℝ) (hζ0 : 0 < ζ') (hζ1 : ζ' < 1) (A : ℝ) (hA : 0 < A)
    (N : ℤ) (hN : N ≠ 0) (hNe : Even N) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let z := Real.exp (Real.log x ^ ζ')
      0 ≤ EzM z N.natAbs ∧ EzM z N.natAbs ≤ C * Real.log x ^ 3 ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
        |Bp z (x ^ (1 / 10 : ℝ)) n - EzM z N.natAbs| ≤ C * Real.log x ^ (-A) := by
  obtain ⟨Cb5, hCb5, xb5, hxb5, hb5⟩ := B5.b5_proof ζ' hζ0 hζ1 (A + 4) (by linarith) N hN hNe
  obtain ⟨C1, hC1, hPiP⟩ := B5.PiP_Pz_bound
  have hSer_pos : 0 < Ser N := Ser_pos N
  have ev_x : ∀ᶠ x : ℝ in atTop,
      max xb5 1000 ≤ x ∧
      (N.natAbs : ℝ) + 4 ≤ Real.exp (Real.log x ^ ζ') ∧
      Real.log (Real.exp (Real.log x ^ ζ')) ≤ Real.log x := by
    have e1 : ∀ᶠ x : ℝ in atTop, max xb5 1000 ≤ x := eventually_ge_atTop _
    have e2 : ∀ᶠ x : ℝ in atTop, (N.natAbs : ℝ) + 4 ≤ Real.exp (Real.log x ^ ζ') :=
      (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hζ0).comp Real.tendsto_log_atTop)).eventually
        (eventually_ge_atTop _)
    filter_upwards [e1, e2] with x hx1 hx2
    have hL1 : 1 ≤ Real.log x := by
      have : Real.exp 1 ≤ 1000 := by have := Real.exp_one_lt_d9; linarith
      exact (Real.le_log_iff_exp_le (by linarith [le_max_right xb5 (1000 : ℝ)])).mpr
        (le_trans this (le_max_right xb5 (1000 : ℝ) |>.trans hx1))
    refine ⟨hx1, hx2, ?_⟩
    rw [Real.log_exp]
    calc Real.log x ^ ζ' ≤ Real.log x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hζ1.le
      _ = Real.log x := Real.rpow_one _
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp ev_x
  set Ctot : ℝ := max (2 * C1) (Cb5 * (2 * C1) / Ser N + 1)
  refine ⟨Ctot, by positivity, max 3 x1, le_max_left _ _, fun x hx => ?_⟩
  have ⟨hx_big, hz_big, hlogz_le⟩ := hx1 x (le_trans (le_max_right _ _) hx)
  set L := Real.log x
  set z := Real.exp (L ^ ζ')
  have hx1000 : (1000 : ℝ) ≤ x := le_trans (le_max_right _ _) hx_big
  have hxb5_le : xb5 ≤ x := le_trans (le_max_left _ _) hx_big
  have hL1 : 1 ≤ L := by
    have : Real.exp 1 ≤ 1000 := by have := Real.exp_one_lt_d9; linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hL0 : 0 < L := by linarith
  have hz4 : 4 ≤ z := by linarith [show (0 : ℝ) ≤ (N.natAbs : ℝ) from Nat.cast_nonneg _]
  have hVaEz : VaZ z N 1 * EzM z N.natAbs = Ser N := by
    have h1 := VaZ_mul_EzM z (by linarith) N hN hNe 1 one_ne_zero (Nat.coprime_one_left _) (by
      intro p hp
      rw [one_mul] at hp
      have hle : (p : ℝ) ≤ (N.natAbs : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Nat.dvd_of_mem_primeFactors hp)
      linarith)
    have hSa1 : Sa N 1 = Ser N := by unfold Sa; simp
    rw [hSa1] at h1; exact h1
  have hclose := B5.EzM_close z hz4 N.natAbs (Int.natAbs_ne_zero.mpr hN) (by
    intro p hp
    have hle : (p : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Nat.dvd_of_mem_primeFactors hp)
    linarith)
  have hPi_nn : 0 ≤ KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) 1 :=
    B5.PiP_P0_one_nonneg z
  have hEz_nn : 0 ≤ EzM z N.natAbs := by
    rw [abs_le] at hclose
    have h2z : 2 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) 1 * (2 / z) ≤
        KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) 1 := by
      calc _ ≤ _ * 1 := mul_le_mul_of_nonneg_left h2z hPi_nn
        _ = _ := mul_one _
    linarith
  have hEz_le : EzM z N.natAbs ≤ 2 * C1 * L ^ 3 := by
    set σ : ℝ := 1 / (4 * L)
    have hσ0 : 0 < σ := by positivity
    have hσz : σ * Real.log z ≤ 1 / 4 := by
      dsimp only [σ]
      calc 1 / (4 * L) * Real.log z ≤ 1 / (4 * L) * L := mul_le_mul_of_nonneg_left hlogz_le (by positivity)
        _ = 1 / 4 := by field_simp [hL0.ne']
    have hσ1 : σ < 1 := by dsimp only [σ]; rw [div_lt_one (by linarith)]; linarith
    have hPi := hPiP z σ hz4 hσ0 hσz
    have hPi1 : KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) 1 ≤
        KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) (1 - σ) :=
      KcSatheTarget.TIM.PiP_one_le _ σ hσ0 hσ1
    have hlogz0 : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
    have hPi_le : KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) 1 ≤ C1 * L ^ 3 := by
      calc _ ≤ C1 * Real.log z ^ 3 := le_trans hPi1 hPi
        _ ≤ C1 * L ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogz0 hlogz_le 3) hC1.le
    rw [abs_le] at hclose
    have h2z : 2 / z ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) 1 * (2 / z) ≤ C1 * L ^ 3 := by
      calc _ ≤ KcSatheTarget.TIM.PiP (KcSatheTarget.TIM.P0 z 1 1) 1 * 1 :=
            mul_le_mul_of_nonneg_left h2z hPi_nn
        _ = _ := mul_one _
        _ ≤ C1 * L ^ 3 := hPi_le
    linarith
  have hEz_pos : 0 < EzM z N.natAbs := by
    by_contra hle; push_neg at hle
    have heq : EzM z N.natAbs = 0 := le_antisymm hle hEz_nn
    rw [heq, mul_zero] at hVaEz; linarith
  have hVa_pos : 0 < VaZ z N 1 := by
    have : VaZ z N 1 = Ser N / EzM z N.natAbs := eq_div_of_mul_eq hEz_pos.ne' hVaEz
    rw [this]; positivity
  refine ⟨hEz_nn, le_trans hEz_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    fun n hn1 hnx => ?_⟩
  have h1 := hb5 x hxb5_le 1 le_rfl (Nat.coprime_one_left _) (by simp) n hn1 hnx
  have hSa1 : Sa N 1 = Ser N := by unfold Sa; simp
  rw [hSa1, ← hVaEz, ← mul_sub, abs_mul, abs_of_pos hVa_pos] at h1
  have hdiv : |Bp z (x ^ (1 / 10 : ℝ)) n - EzM z N.natAbs| ≤
      Cb5 * L ^ (-(A + 4)) / VaZ z N 1 := (le_div_iff₀' hVa_pos).mpr h1
  have hVa_inv : 1 / VaZ z N 1 ≤ 2 * C1 * L ^ 3 / Ser N := by
    have hveq : VaZ z N 1 = Ser N / EzM z N.natAbs := eq_div_of_mul_eq hEz_pos.ne' hVaEz
    rw [hveq, one_div_div]
    exact div_le_div_of_nonneg_right hEz_le hSer_pos.le
  have hL3 : L ^ (-(A + 4)) * L ^ 3 ≤ L ^ (-A) := by
    rw [show L ^ 3 = L ^ (3 : ℝ) by norm_cast, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  calc |Bp z (x ^ (1 / 10 : ℝ)) n - EzM z N.natAbs|
      ≤ Cb5 * L ^ (-(A + 4)) * (1 / VaZ z N 1) := by rw [← div_eq_mul_one_div]; exact hdiv
    _ ≤ Cb5 * L ^ (-(A + 4)) * (2 * C1 * L ^ 3 / Ser N) :=
        mul_le_mul_of_nonneg_left hVa_inv (by positivity)
    _ = (Cb5 * (2 * C1) / Ser N) * (L ^ (-(A + 4)) * L ^ 3) := by ring
    _ ≤ (Cb5 * (2 * C1) / Ser N) * L ^ (-A) := mul_le_mul_of_nonneg_left hL3 (by positivity)
    _ ≤ Ctot * L ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
        have : Cb5 * (2 * C1) / Ser N + 1 ≤ Ctot := le_max_right _ _
        linarith

set_option maxHeartbeats 2000000 in
-- Lemma 10.2(i): |∑_{q ∈ Qset Q} Phi(aq + N) - |Qset Q| * S_a(N)| ≤ C |Qset Q| L^(-A).
theorem lemma_10_2_i {k : ℕ} (hk : 7 ≤ k) {D γ B : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hγk : γ < ((k : ℝ) - 6) / 4 - D) (hB : B1Dyadic k D γ ≤ B)
    {N : ℤ} (hN : N ≠ 0) (hNe : Even N) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℝ, 100 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      let x := xQ k B Q
      let L := Real.log x
      let z := Real.exp (L ^ zetaPar k D γ)
      let U := x ^ (1 / 10 : ℝ)
      ∀ a ∈ dset k B Q,
        |∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)| ≤
          C * ((Qset Q).card : ℝ) * L ^ (-A) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hB36 : 36 ≤ B := le_trans (B1Dyadic_ge_36 k D γ) hB
  have hB2 : 2 ≤ B := by linarith
  have hP := paramHypS_dyadic hk hD hγ hγk
  set θ₂ := theta2Par k D γ
  set ζ := zetaPar k D γ
  set B0 := KcShiftSharp.B071S θ₂ ζ (iotaPar k D γ) (rhoPar k D γ) (CPar k D γ) (EPar k D γ) k
  have hB02 : 2 ≤ B0 := by
    dsimp only [B0]; unfold KcShiftSharp.B071S
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
    have hA0 : 0 < KcShiftSharp.A0parS (CPar k D γ) (EPar k D γ) ζ ζ (iotaPar k D γ) (rhoPar k D γ) k :=
      (KcShiftSharp.paramHypS_facts hP).2.2.2.2.1
    have hι0 : 0 < iotaPar k D γ := hP.2.2.2.2.2.1
    have hE0 : 0 < EPar k D γ := hP.2.2.2.2.2.2.2.2.2.2.2.1
    have hC0 : 0 < CPar k D γ := hP.2.2.2.2.2.2.2.2.2.2.1
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hkι : 0 ≤ (k : ℝ) * iotaPar k D γ := mul_nonneg hk0 hι0.le
    linarith
  obtain ⟨Cp, hCp, xp, hxp, hperA⟩ :=
    KcShiftP71.TypeI.perA_proof θ₂ ζ k hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hk1 B0 hB02
      (A + 1) (by linarith) N hN hNe
  have ev_setup := eventually_largeQProps hk hD hγ hγk hB hN
  have ev_x : ∀ᶠ Q : ℝ in atTop,
      max xp 1000 ≤ xQ k B Q ∧ (N.natAbs : ℝ) + 10 ≤ Q ∧
      4 * (xQ k B Q) ^ (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) * a0 k B Q * Q := by
    have ho := (isLittleO_log_rpow_rpow_atTop ((((7 : ℝ) ^ k - 1) * B / 6) * (3 / 4 : ℝ))
      (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (show (0 : ℝ) < 1 / (8 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ)) by positivity)
    filter_upwards [ev_setup, eventually_ge_atTop (max (max xp 1000) ((N.natAbs : ℝ) + 10)), ho]
      with Q hL hQ hho
    have hLQ0 : 0 ≤ Real.log Q := by linarith [hL.logQ_ge]
    have hQ0 : 0 < Q := by linarith [hL.Q_ge]
    have ha0_1 : 1 ≤ a0 k B Q := by
      unfold a0
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hpow : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
        Real.one_le_rpow (by linarith [hL.logQ_ge]) (by
          have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
      nlinarith only [h2k, hpow]
    have hx_geQ : Q ≤ xQ k B Q := by
      unfold xQ
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h2ka0 : 1 ≤ 3 * (2 : ℝ) ^ k * a0 k B Q := by nlinarith only [h2k, ha0_1]
      nlinarith only [h2ka0, hL.Q_ge]
    refine ⟨le_trans (le_max_left _ _) (le_trans hQ hx_geQ), le_trans (le_max_right _ _) hQ, ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLQ0 _),
      abs_of_nonneg (Real.rpow_nonneg hQ0.le _)] at hho
    have hx_eq : xQ k B Q = (3 * (4 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) * Q := by
      unfold xQ a0
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
    rw [hx_eq, Real.mul_rpow (by positivity) hQ0.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hLQ0 _), ← Real.rpow_mul hLQ0]
    have hfac : 0 < 4 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ) := by positivity
    have hQsplit : Q ^ (1 / 4 : ℝ) * Q ^ (3 / 4 : ℝ) = Q := by
      rw [← Real.rpow_add hQ0]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hho hfac.le
    have h1 : 4 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ) *
        (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6 * (3 / 4 : ℝ)) ≤ (1 / 2 : ℝ) * Q ^ (1 / 4 : ℝ) := by
      calc _ = (4 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ)) *
              (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6 * (3 / 4 : ℝ)) := by ring
        _ ≤ (4 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ)) *
              (1 / (8 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ)) * Q ^ (1 / 4 : ℝ)) := hmul
        _ = (1 / 2 : ℝ) * Q ^ (1 / 4 : ℝ) := by field_simp [hfac.ne']; ring
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hQ0.le (3 / 4 : ℝ))
    have h3 : 4 * ((3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ) *
        (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6 * (3 / 4 : ℝ))) * Q ^ (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) * Q := by
      calc _ = (4 * (3 * (4 : ℝ) ^ k) ^ (3 / 4 : ℝ) *
            (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6 * (3 / 4 : ℝ))) * Q ^ (3 / 4 : ℝ) := by ring
        _ ≤ ((1 / 2 : ℝ) * Q ^ (1 / 4 : ℝ)) * Q ^ (3 / 4 : ℝ) := h2
        _ = (1 / 2 : ℝ) * (Q ^ (1 / 4 : ℝ) * Q ^ (3 / 4 : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * Q := by rw [hQsplit]
    have h4 : (1 / 2 : ℝ) * Q ≤ (1 / 2 : ℝ) * a0 k B Q * Q := by nlinarith only [ha0_1, hQ0]
    linarith
  obtain ⟨Q1, hQ1⟩ := eventually_atTop.mp (ev_setup.and ev_x)
  refine ⟨12 * (2 : ℝ) ^ k * Cp, by positivity, max 100 Q1, le_max_left _ _, fun Q hQ a ha => ?_⟩
  have ⟨hL, hx_big, hQN, hx34⟩ := hQ1 Q (le_trans (le_max_right _ _) hQ)
  have hx_xp : xp ≤ xQ k B Q := le_trans (le_max_left _ _) hx_big
  have hx1000 : (1000 : ℝ) ≤ xQ k B Q := le_trans (le_max_right _ _) hx_big
  set x := xQ k B Q
  set L := Real.log x
  set z := Real.exp (L ^ ζ)
  set U := x ^ (1 / 10 : ℝ)
  set lam := lamQ k B Q
  have ha_bds := dq_bounds hk1 (by linarith [hL.Q_ge]) ((mem_dset_iff hk1 (by linarith [hL.Q_ge])).mp ha)
  have ha1 : 1 ≤ a := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) ha).2.2.1
  let W : ℝ → ℝ := fun _ => 1
  let u : ℕ → ℝ := fun a' => if a' = a then (a : ℝ) * ((⌊Q⌋₊ + 1 : ℕ) : ℝ) + (N : ℝ) else 4 * x ^ (3 / 4 : ℝ)
  let v : ℕ → ℝ := fun a' => if a' = a then (a : ℝ) * (2 * Q) + (N : ℝ) else x
  have ha0_1 : 1 ≤ a0 k B Q := by
    unfold a0
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hpow : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
      Real.one_le_rpow (by linarith [hL.logQ_ge]) (by
        have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
    nlinarith only [h2k, hpow]
  have hWJ : WJ71 x k lam W u v := by
    refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ _ => le_rfl, fun a' _ => ?_⟩
    dsimp only [u, v]
    split_ifs with ha'
    · have hfl1_gt : Q < ((⌊Q⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact Nat.lt_floor_add_one Q
      have hfl1_le : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * Q := by
        have := Nat.floor_le (by linarith [hL.Q_ge] : 0 ≤ Q)
        push_cast; linarith [hL.Q_ge]
      have hN_ge : -(N.natAbs : ℝ) ≤ (N : ℝ) := by
        have := neg_abs_le (N : ℝ); simpa [Int.cast_abs] using this
      have hN_le : (N : ℝ) ≤ (N.natAbs : ℝ) := by
        have := le_abs_self (N : ℝ); simpa [Int.cast_abs] using this
      have hlo : 4 * x ^ (3 / 4 : ℝ) ≤ (a : ℝ) * ((⌊Q⌋₊ + 1 : ℕ) : ℝ) + (N : ℝ) := by
        have haq : a0 k B Q * Q < (a : ℝ) * ((⌊Q⌋₊ + 1 : ℕ) : ℝ) :=
          mul_lt_mul'' ha_bds.1 hfl1_gt (by linarith) (by linarith [hL.Q_ge])
        have hN_sm : (N.natAbs : ℝ) ≤ (1 / 2 : ℝ) * a0 k B Q * Q := by
          have h1 : (N.natAbs : ℝ) ≤ (1 / 2 : ℝ) * Q := by linarith [hL.N_le]
          nlinarith only [h1, ha0_1, hL.Q_ge]
        linarith
      have hhi : (a : ℝ) * (2 * Q) + (N : ℝ) ≤ x := by
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        dsimp only [x]; unfold xQ
        have hmul : (a : ℝ) * (2 * Q) ≤ 2 * (2 : ℝ) ^ k * a0 k B Q * Q := by
          have := mul_le_mul_of_nonneg_right ha_bds.2 (by linarith [hL.Q_ge] : 0 ≤ 2 * Q)
          linarith
        have h2ka0 : 1 ≤ (2 : ℝ) ^ k * a0 k B Q := by nlinarith only [h2k, ha0_1]
        have hN_le_Q : (N.natAbs : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q * Q := by
          have h1 : (N.natAbs : ℝ) ≤ Q := by linarith [hL.N_le, hL.Q_ge]
          nlinarith only [h1, h2ka0, hL.Q_ge]
        linarith
      refine ⟨hlo, by have ha0R : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a; nlinarith only [ha0R, hfl1_le], hhi⟩
    · have hx0 : 0 < x := by linarith
      have hx4 : 4 * x ^ (3 / 4 : ℝ) ≤ x := by
        have h1 : (4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
          have h2 : (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num,
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
          calc (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := h2
            _ ≤ x ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        have hmul : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by rw [← Real.rpow_add hx0]; norm_num
        nlinarith only [h1, hmul, Real.rpow_nonneg hx0.le (3 / 4 : ℝ)]
      exact ⟨le_rfl, hx4, le_rfl⟩
  have hmain := hperA x hx_xp lam hL.fam71 W u v hWJ a (hL.dset_sub_A71 ha)
  -- Identify ∑_{q ∈ rng x N} Gw ... with ∑_{q ∈ Qset Q}
  have hsum_eq :
      ∑ q ∈ rng x N, Gw N W u v a q *
          (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a) =
      ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a) := by
    have hsub : Qset Q ⊆ rng x N := by
      intro q hq
      have hq2 := ((mem_Qset_iff (by linarith [hL.Q_ge])).mp hq).2.2
      unfold rng; rw [Finset.mem_range]
      have hx2Q : 2 * Q ≤ x + (N.natAbs : ℝ) := by
        dsimp only [x]; unfold xQ
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have hN0 : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
        nlinarith [hL.Q_ge]
      have hle : q ≤ Nat.floor (x + (N.natAbs : ℝ)) := Nat.le_floor (le_trans hq2 hx2Q)
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have ⟨hpr, hq1, hq2⟩ := (mem_Qset_iff (by linarith [hL.Q_ge])).mp hq
      have hfl : ⌊Q⌋₊ + 1 ≤ q := (Nat.floor_lt (by linarith [hL.Q_ge])).mpr hq1
      have hGw : Gw N W u v a q = 1 := by
        unfold Gw; dsimp only [W, u, v]; simp only [↓reduceIte]; rw [if_pos]
        refine ⟨hpr, ?_, ?_⟩
        · have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hfl
          nlinarith only [ha0, this]
        · have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          nlinarith only [ha0, hq2]
      rw [hGw, one_mul]
    · intro q _ hnq
      have hGw : Gw N W u v a q = 0 := by
        unfold Gw; dsimp only [W, u, v]; simp only [↓reduceIte]; rw [if_neg]
        intro ⟨hpr, hlo, hhi⟩
        apply hnq
        rw [mem_Qset_iff (by linarith [hL.Q_ge])]
        have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
        have hfl : ((⌊Q⌋₊ + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by nlinarith only [ha0, hlo]
        push_cast at hfl
        have hq1 : Q < (q : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one Q) hfl
        have hq2 : (q : ℝ) ≤ 2 * Q := by nlinarith only [ha0, hhi]
        exact ⟨hpr, hq1, hq2⟩
      rw [hGw, zero_mul]
  rw [← hsum_eq]
  have hxa : x / (a : ℝ) ≤ 3 * (2 : ℝ) ^ k * Q := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < a by omega))]
    dsimp only [x]; unfold xQ
    have hQ0 : 0 < Q := by linarith [hL.Q_ge]
    have hpos : 0 < 3 * (2 : ℝ) ^ k * Q := by positivity
    nlinarith only [ha_bds.1, hpos]
  have hQ_card : Q ≤ 2 * ((Qset Q).card : ℝ) * L := by
    have h1 := hL.Qset_lo
    rw [div_le_iff₀ (by linarith [hL.logQ_ge])] at h1
    have h2 : ((Qset Q).card : ℝ) * Real.log Q ≤ ((Qset Q).card : ℝ) * L :=
      mul_le_mul_of_nonneg_left hL.L_ge (Nat.cast_nonneg _)
    linarith
  have hL0 : 0 < L := by linarith [hL.L_ge, hL.logQ_ge]
  have hLexp : L * L ^ (-(A + 1)) = L ^ (-A) := by
    rw [mul_comm, ← Real.rpow_add_one hL0.ne']; congr 1; ring
  calc |∑ q ∈ rng x N, Gw N W u v a q *
          (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)|
      ≤ Cp * x * L ^ (-(A + 1)) / (a : ℝ) := hmain
    _ = Cp * (x / (a : ℝ)) * L ^ (-(A + 1)) := by ring
    _ ≤ Cp * (3 * (2 : ℝ) ^ k * Q) * L ^ (-(A + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
        exact mul_le_mul_of_nonneg_left hxa hCp.le
    _ ≤ Cp * (3 * (2 : ℝ) ^ k * (2 * ((Qset Q).card : ℝ) * L)) * L ^ (-(A + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL0.le _)
        apply mul_le_mul_of_nonneg_left _ hCp.le
        exact mul_le_mul_of_nonneg_left hQ_card (by positivity)
    _ = 6 * (2 : ℝ) ^ k * Cp * ((Qset Q).card : ℝ) * (L * L ^ (-(A + 1))) := by ring
    _ = 6 * (2 : ℝ) ^ k * Cp * ((Qset Q).card : ℝ) * L ^ (-A) := by rw [hLexp]
    _ ≤ 12 * (2 : ℝ) ^ k * Cp * ((Qset Q).card : ℝ) * L ^ (-A) := by
        have hnn : 0 ≤ (2 : ℝ) ^ k * Cp * ((Qset Q).card : ℝ) * L ^ (-A) := by positivity
        linarith

/-- Elementary harmonic bound `∑_{d ∈ Icc 1 M} 1 / d ≤ Real.log M + 1`. -/
lemma sum_inv_Icc_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hle := Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
      rw [Real.log_div hm0.ne' hm1.ne'] at hle
      have : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Elementary double `lcm` reciprocal sum: `∑_{t,t' ≤ M} 1 / lcm(t, t') ≤ (log M + 1)^3`. -/
lemma sum_inv_lcm_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ t ∈ Finset.Icc 1 M, ∑ t' ∈ Finset.Icc 1 M, (1 : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ) ≤
      (Real.log (M : ℝ) + 1) ^ 3 := by
  have h1 : ∑ t ∈ Finset.Icc 1 M, ∑ t' ∈ Finset.Icc 1 M, (1 : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ) ≤
      ∑ g ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
        (1 : ℝ) / (((g * u * v : ℕ) : ℝ)) := by
    let f : ℕ × ℕ → (ℕ × ℕ) × ℕ := fun p => ((Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2), p.2 / Nat.gcd p.1 p.2)
    have hprod_eq : ∑ t ∈ Finset.Icc 1 M, ∑ t' ∈ Finset.Icc 1 M, (1 : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ) =
        ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) := by
      rw [Finset.sum_product]
    have hrhs_eq : ∑ g ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
          (1 : ℝ) / (((g * u * v : ℕ) : ℝ)) =
        ∑ q ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M) ×ˢ Finset.Icc 1 M,
          (1 : ℝ) / (((q.1.1 * q.1.2 * q.2 : ℕ) : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_product]
    rw [hprod_eq, hrhs_eq]
    have hinj : Set.InjOn f ((Finset.Icc 1 M ×ˢ Finset.Icc 1 M : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p₁ _ p₂ _ heq
      have hg : Nat.gcd p₁.1 p₁.2 = Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.1.1) heq
      have hu : p₁.1 / Nat.gcd p₁.1 p₁.2 = p₂.1 / Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.1.2) heq
      have hv : p₁.2 / Nat.gcd p₁.1 p₁.2 = p₂.2 / Nat.gcd p₂.1 p₂.2 := congrArg (fun x => x.2) heq
      have h1 : p₁.1 = Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)).symm
      have h2 : p₂.1 = Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)).symm
      have h3 : p₁.2 = Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)).symm
      have h4 : p₂.2 = Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)).symm
      exact Prod.ext (by rw [h1, h2, hu, hg]) (by rw [h3, h4, hv, hg])
    have himg : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).image f ⊆
        (Finset.Icc 1 M ×ˢ Finset.Icc 1 M) ×ˢ Finset.Icc 1 M := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
      have hg_le : Nat.gcd p.1 p.2 ≤ p.1 := Nat.gcd_le_left p.2 (by omega)
      have hu_pos : 1 ≤ p.1 / Nat.gcd p.1 p.2 := Nat.div_pos hg_le hg_pos
      have hv_pos : 1 ≤ p.2 / Nat.gcd p.1 p.2 := Nat.div_pos (Nat.gcd_le_right p.1 (by omega)) hg_pos
      exact ⟨⟨⟨hg_pos, le_trans hg_le hp.1.2⟩, ⟨hu_pos, le_trans (Nat.div_le_self _ _) hp.1.2⟩⟩,
        ⟨hv_pos, le_trans (Nat.div_le_self _ _) hp.2.2⟩⟩
    have hval : ∀ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
        (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ) =
        (1 : ℝ) / ((((f p).1.1 * (f p).1.2 * (f p).2 : ℕ) : ℝ)) := by
      intro p hp
      dsimp only [f]
      have hmul : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) =
          Nat.lcm p.1 p.2 := by
        have hg_pos : 0 < Nat.gcd p.1 p.2 :=
          Nat.gcd_pos_of_pos_left p.2 (by rw [Finset.mem_product, Finset.mem_Icc] at hp; omega)
        have h1 : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) = p.1 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
        have h2 : Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := Nat.gcd_mul_lcm p.1 p.2
        have h3 : Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) = p.2 :=
          Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
        rw [h1]
        have h4 : Nat.gcd p.1 p.2 * (p.1 * (p.2 / Nat.gcd p.1 p.2)) = p.1 * p.2 := by
          calc Nat.gcd p.1 p.2 * (p.1 * (p.2 / Nat.gcd p.1 p.2))
              = p.1 * (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by ring
            _ = p.1 * p.2 := by rw [h3]
        exact Nat.eq_of_mul_eq_mul_left hg_pos (h4.trans h2.symm)
      rw [hmul]
    calc ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((Nat.lcm p.1 p.2 : ℕ) : ℝ)
        = ∑ p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M,
            (1 : ℝ) / ((((f p).1.1 * (f p).1.2 * (f p).2 : ℕ) : ℝ)) := Finset.sum_congr rfl hval
      _ = ∑ q ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).image f,
            (1 : ℝ) / (((q.1.1 * q.1.2 * q.2 : ℕ) : ℝ)) :=
          (Finset.sum_image (f := fun q : (ℕ × ℕ) × ℕ => (1 : ℝ) / (((q.1.1 * q.1.2 * q.2 : ℕ) : ℝ)))
            (fun x hx y hy h => hinj hx hy h)).symm
      _ ≤ ∑ q ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M) ×ˢ Finset.Icc 1 M,
            (1 : ℝ) / (((q.1.1 * q.1.2 * q.2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
  have hfact : ∑ g ∈ Finset.Icc 1 M, ∑ u ∈ Finset.Icc 1 M, ∑ v ∈ Finset.Icc 1 M,
        (1 : ℝ) / (((g * u * v : ℕ) : ℝ)) =
      (∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ)) ^ 3 := by
    have hrew : ∀ g u v : ℕ, (1 : ℝ) / (((g * u * v : ℕ) : ℝ)) =
        ((1 : ℝ) / (g : ℝ)) * (((1 : ℝ) / (u : ℝ)) * ((1 : ℝ) / (v : ℝ))) := by
      intro g u v; push_cast; ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hfact] at h1
  have hS := sum_inv_Icc_le M hM
  have hS0 : 0 ≤ ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  exact le_trans h1 (pow_le_pow_left₀ hS0 hS 3)

-- Count of integers q ∈ Ioc A B satisfying (m : ℤ) ∣ a * q + N when (a, m) = 1.
open Classical in
lemma card_Ioc_dvd_linear_le {A B m a : ℕ} {N : ℤ} (hm : 1 ≤ m) (hcop : Nat.Coprime a m) :
    (((Finset.Ioc A B).filter (fun q : ℕ => (m : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)).card : ℝ) ≤
      ((B - A : ℕ) : ℝ) / (m : ℝ) + 1 := by
  have : NeZero m := ⟨by omega⟩
  let ua := ZMod.unitOfCoprime a hcop
  let u0 : ℕ := (-(N : ZMod m) * (ua⁻¹ : (ZMod m)ˣ)).val
  have hfilt_sub : (Finset.Ioc A B).filter (fun q : ℕ => (m : ℤ) ∣ (a : ℤ) * (q : ℤ) + N) ⊆
      (Finset.Ioc A B).filter (fun q : ℕ => q % m = u0) := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨hq.1, ?_⟩
    have hz : ((a : ZMod m) * (q : ZMod m) + (N : ZMod m)) = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hq.2; simpa using this
    have hqZ : (q : ZMod m) = -(N : ZMod m) * (ua⁻¹ : (ZMod m)ˣ) := by
      have h1 : (ua : ZMod m) * (q : ZMod m) = -(N : ZMod m) := by
        rw [ZMod.coe_unitOfCoprime a hcop]; exact eq_neg_of_add_eq_zero_left hz
      calc (q : ZMod m) = (ua⁻¹ : (ZMod m)ˣ) * ((ua : ZMod m) * (q : ZMod m)) := by
            rw [← mul_assoc]; simp
        _ = (ua⁻¹ : (ZMod m)ˣ) * (-(N : ZMod m)) := by rw [h1]
        _ = -(N : ZMod m) * (ua⁻¹ : (ZMod m)ˣ) := by ring
    have hval := congrArg ZMod.val hqZ
    rw [ZMod.val_natCast] at hval
    exact hval
  -- Map q ∈ Ioc A B with q % m = u0 injectively into Finset.range ((B - A) / m + 1) via (q - (A + 1)) / m
  have hinj : Set.InjOn (fun q => (q - (A + 1)) / m)
      (((Finset.Ioc A B).filter (fun q => q % m = u0) : Finset ℕ) : Set ℕ) := by
    intro q₁ h1 q₂ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    have hdiff : ((q₁ : ℤ) - (q₂ : ℤ)) % (m : ℤ) = 0 := by
      have hmod : (q₁ : ℤ) % (m : ℤ) = (q₂ : ℤ) % (m : ℤ) := by exact_mod_cast (h1.2.trans h2.2.symm)
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod
    have hlt : Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) < m := by
      dsimp only at heq
      set k := (q₂ - (A + 1)) / m
      have hsub1 : k * m ≤ q₁ - (A + 1) ∧ q₁ - (A + 1) < k * m + m := by
        rw [← heq]
        have hlt1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp (Nat.lt_succ_self ((q₁ - (A + 1)) / m))
        rw [Nat.add_one_mul] at hlt1
        exact ⟨Nat.div_mul_le_self _ _, hlt1⟩
      have hsub2 : k * m ≤ q₂ - (A + 1) ∧ q₂ - (A + 1) < k * m + m := by
        have hlt2 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp (Nat.lt_succ_self k)
        rw [Nat.add_one_mul] at hlt2
        exact ⟨Nat.div_mul_le_self _ _, hlt2⟩
      omega
    have hdvd : (m : ℤ) ∣ (q₁ : ℤ) - (q₂ : ℤ) := Int.dvd_of_emod_eq_zero hdiff
    have hdvdN : m ∣ Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) := Int.ofNat_dvd_left.mp hdvd
    have hz : Int.natAbs ((q₁ : ℤ) - (q₂ : ℤ)) = 0 := Nat.eq_zero_of_dvd_of_lt hdvdN hlt
    omega
  have himg : ((Finset.Ioc A B).filter (fun q => q % m = u0)).image (fun q => (q - (A + 1)) / m) ⊆
      Finset.range ((B - A) / m + 1) := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    rw [Finset.mem_range]
    have : (q - (A + 1)) / m ≤ (B - A) / m := Nat.div_le_div_right (by omega)
    omega
  have hcard : ((Finset.Ioc A B).filter (fun q : ℕ => (m : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)).card ≤
      (B - A) / m + 1 := by
    calc _ ≤ ((Finset.Ioc A B).filter (fun q : ℕ => q % m = u0)).card := Finset.card_le_card hfilt_sub
      _ = (((Finset.Ioc A B).filter (fun q : ℕ => q % m = u0)).image (fun q => (q - (A + 1)) / m)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((B - A) / m + 1)).card := Finset.card_le_card himg
      _ = (B - A) / m + 1 := Finset.card_range _
  have hdivR : (((B - A) / m : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega))]
    exact_mod_cast Nat.div_mul_le_self (B - A) m
  have hcardR : (((Finset.Ioc A B).filter (fun q : ℕ => (m : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)).card : ℝ) ≤
      (((B - A) / m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- Pointwise upper bound `|Phi z U U n| ≤ 2 * log x * #{t ≤ U^2 : Rz z t = 1 ∧ t ∣ n}`. -/
lemma abs_Phi_le_card_rough_divisors (z U x : ℝ) (hU : 1 ≤ U) (hx : 3 ≤ x) (hU2x : U ^ 2 ≤ x)
    (n : ℕ) (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) :
    |Phi z U U n| ≤ 2 * Real.log x *
      (((Finset.Icc 1 ⌊U ^ 2⌋₊).filter (fun t => Rz z t = 1 ∧ t ∣ n)).card : ℝ) := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set S := (Finset.Icc 1 ⌊U ^ 2⌋₊).filter (fun t => Rz z t = 1 ∧ t ∣ n)
  unfold Phi
  have h1 : |∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
      (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0)| ≤
      Real.log x * (S.card : ℝ) := by
    have hsub : (Finset.Icc 1 ⌊U⌋₊).filter (fun d => Rz z d = 1 ∧ d ∣ n) ⊆ S := by
      intro d hd
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      exact ⟨⟨hd.1.1, le_trans hd.1.2 (Nat.floor_mono (by nlinarith))⟩, hd.2⟩
    have hrew : ∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
        (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0) =
        ∑ d ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun d => Rz z d = 1 ∧ d ∣ n),
          nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d ∣ n
      · by_cases hr : Rz z d = 1
        · rw [if_pos hd, if_pos ⟨hr, hd⟩]
        · have hr0 : Rz z d = 0 := by unfold Rz at hr ⊢; split_ifs at hr ⊢ <;> tauto
          rw [if_pos hd, if_neg (fun h => hr h.1)]; unfold nuz; rw [hr0, mul_zero, zero_mul]
      · rw [if_neg hd, if_neg (fun h => hd h.2)]
    rw [hrew]
    calc |∑ d ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun d => Rz z d = 1 ∧ d ∣ n),
            nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ))|
        ≤ ∑ d ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun d => Rz z d = 1 ∧ d ∣ n),
            |nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (Finset.Icc 1 ⌊U⌋₊).filter (fun d => Rz z d = 1 ∧ d ∣ n), Real.log x := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [abs_mul, abs_mul]
          have hnu : |nuz z d| ≤ 1 := by
            unfold nuz Rz; split_ifs
            · rw [mul_one]; exact_mod_cast abs_moebius_int_le_one d
            · norm_num
          have hrz : |Rz z (n / d)| ≤ 1 := by unfold Rz; split_ifs <;> norm_num
          have hd_dvd : d ∣ n := (Finset.mem_filter.mp hd).2.2
          have hd_pos : 0 < d := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1; omega
          have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
          have hq_le : ((n / d : ℕ) : ℝ) ≤ x :=
            le_trans (by exact_mod_cast Nat.div_le_self n d) hnx
          have hlog_le : |Real.log ((n / d : ℕ) : ℝ)| ≤ Real.log x := by
            rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hq_pos))]
            exact Real.log_le_log (by exact_mod_cast (show 0 < n / d by omega)) hq_le
          calc |nuz z d| * (|Rz z (n / d)| * |Real.log ((n / d : ℕ) : ℝ)|)
              ≤ 1 * (1 * Real.log x) := by gcongr
            _ = Real.log x := by ring
      _ = (((Finset.Icc 1 ⌊U⌋₊).filter (fun d => Rz z d = 1 ∧ d ∣ n)).card : ℝ) * Real.log x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * Real.log x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hL0
      _ = Real.log x * (S.card : ℝ) := by ring
  have h2 : |∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
      (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0)| ≤ Real.log x * (S.card : ℝ) := by
    have hprod_le : ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
        |(if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
          Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0)| ≤
        ∑ t ∈ S, ∑ ℓ ∈ t.divisors, ArithmeticFunction.vonMangoldt ℓ := by
      have hterm : ∀ d ∈ Finset.Icc 1 ⌊U⌋₊, ∀ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
          |(if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
            Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0)| ≤
          if d * ℓ ∈ S then ArithmeticFunction.vonMangoldt ℓ else 0 := by
        intro d hd ℓ hℓ
        rw [Finset.mem_Icc] at hd hℓ
        by_cases hdvd : d * ℓ ∣ n
        · by_cases hr : Rz z (d * ℓ) = 1
          · have hmem : d * ℓ ∈ S := by
              simp only [S, Finset.mem_filter, Finset.mem_Icc]
              have hle : d * ℓ ≤ ⌊U ^ 2⌋₊ := by
                have hdR : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hd.2) (Nat.floor_le (by linarith))
                have hℓR : (ℓ : ℝ) ≤ U := le_trans (by exact_mod_cast hℓ.2) (Nat.floor_le (by linarith))
                exact Nat.le_floor (by push_cast; nlinarith)
              exact ⟨⟨by nlinarith, hle⟩, hr, hdvd⟩
            rw [if_pos hdvd, if_pos hmem, abs_mul, abs_mul, abs_mul, hr, abs_one, mul_one]
            have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              exact_mod_cast abs_moebius_int_le_one d
            have hrz : |Rz z (n / (d * ℓ))| ≤ 1 := by unfold Rz; split_ifs <;> norm_num
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt ℓ * |Rz z (n / (d * ℓ))|
                ≤ 1 * ArithmeticFunction.vonMangoldt ℓ * 1 := by
                  gcongr
              _ = ArithmeticFunction.vonMangoldt ℓ := by ring
          · have hr0 : Rz z (d * ℓ) = 0 := by unfold Rz at hr ⊢; split_ifs at hr ⊢ <;> tauto
            rw [if_pos hdvd, hr0, mul_zero, zero_mul, abs_zero]
            split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl
        · have hnot : d * ℓ ∉ S := fun h => hdvd (Finset.mem_filter.mp h).2.2
          rw [if_neg hdvd, if_neg hnot, abs_zero]
      calc ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
              |(if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
                Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0)|
          ≤ ∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
              (if d * ℓ ∈ S then ArithmeticFunction.vonMangoldt ℓ else 0) :=
            Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun ℓ hℓ => hterm d hd ℓ hℓ
        _ = ∑ p ∈ (Finset.Icc 1 ⌊U⌋₊ ×ˢ Finset.Icc 1 ⌊U⌋₊).filter (fun p => p.1 * p.2 ∈ S),
              ArithmeticFunction.vonMangoldt p.2 := by
            rw [Finset.sum_filter, Finset.sum_product]
        _ ≤ ∑ t ∈ S, ∑ ℓ ∈ t.divisors, ArithmeticFunction.vonMangoldt ℓ := by
            rw [Finset.sum_sigma']
            let φ : ℕ × ℕ → Σ t : ℕ, ℕ := fun p => ⟨p.1 * p.2, p.2⟩
            have hinj : Set.InjOn φ
                (((Finset.Icc 1 ⌊U⌋₊ ×ˢ Finset.Icc 1 ⌊U⌋₊).filter (fun p => p.1 * p.2 ∈ S) :
                  Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
              intro p₁ h1 p₂ h2 heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
              have h2eq : p₁.2 = p₂.2 := by
                have := congrArg Sigma.snd heq; simpa [φ] using this
              have h1eq : p₁.1 * p₁.2 = p₂.1 * p₂.2 := by
                have := congrArg Sigma.fst heq; simpa [φ] using this
              rw [h2eq] at h1eq
              exact Prod.ext (Nat.eq_of_mul_eq_mul_right (by omega) h1eq) h2eq
            have himg : ((Finset.Icc 1 ⌊U⌋₊ ×ˢ Finset.Icc 1 ⌊U⌋₊).filter (fun p => p.1 * p.2 ∈ S)).image φ ⊆
                S.sigma Nat.divisors := by
              intro q hq
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
              simp only [φ, Finset.mem_sigma, Nat.mem_divisors]
              exact ⟨hp.2, dvd_mul_left p.2 p.1, by nlinarith⟩
            calc ∑ p ∈ (Finset.Icc 1 ⌊U⌋₊ ×ˢ Finset.Icc 1 ⌊U⌋₊).filter (fun p => p.1 * p.2 ∈ S),
                    ArithmeticFunction.vonMangoldt p.2
                = ∑ q ∈ ((Finset.Icc 1 ⌊U⌋₊ ×ˢ Finset.Icc 1 ⌊U⌋₊).filter (fun p => p.1 * p.2 ∈ S)).image φ,
                    ArithmeticFunction.vonMangoldt q.2 :=
                  (Finset.sum_image (f := fun q : Σ _ : ℕ, ℕ => ArithmeticFunction.vonMangoldt q.2)
                    (fun p₁ hp₁ p₂ hp₂ h => hinj hp₁ hp₂ h)).symm
              _ ≤ ∑ q ∈ S.sigma Nat.divisors, ArithmeticFunction.vonMangoldt q.2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hlog_sum : ∑ t ∈ S, ∑ ℓ ∈ t.divisors, ArithmeticFunction.vonMangoldt ℓ ≤
        Real.log x * (S.card : ℝ) := by
      calc ∑ t ∈ S, ∑ ℓ ∈ t.divisors, ArithmeticFunction.vonMangoldt ℓ
          = ∑ t ∈ S, Real.log (t : ℝ) := Finset.sum_congr rfl fun t _ =>
              ArithmeticFunction.vonMangoldt_sum
        _ ≤ ∑ _t ∈ S, Real.log x := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
            have ht2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
            have htR : (t : ℝ) ≤ x := le_trans (le_trans (by exact_mod_cast ht2) (Nat.floor_le (by positivity))) hU2x
            exact Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) htR
        _ = (S.card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = Real.log x * (S.card : ℝ) := by ring
    exact le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)) (le_trans hprod_le hlog_sum)
  have htri := abs_sub
    (∑ d ∈ Finset.Icc 1 ⌊U⌋₊,
      (if d ∣ n then nuz z d * (Rz z (n / d) * Real.log ((n / d : ℕ) : ℝ)) else 0))
    (∑ d ∈ Finset.Icc 1 ⌊U⌋₊, ∑ ℓ ∈ Finset.Icc 1 ⌊U⌋₊,
      (if d * ℓ ∣ n then (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ *
        Rz z (d * ℓ) * Rz z (n / (d * ℓ)) else 0))
  linarith

/-- Lemma 10.2(iii): `∑_{q ∈ Qset Q} (Phi z U U (aq + N))^2 ≤ C * |Qset Q| * L^6`. -/
theorem lemma_10_2_iii {k : ℕ} (hk : 7 ≤ k) {D γ B : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hγk : γ < ((k : ℝ) - 6) / 4 - D) (hB : B1Dyadic k D γ ≤ B)
    {N : ℤ} (hN : N ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℝ, 100 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      let x := xQ k B Q
      let L := Real.log x
      let z := Real.exp (L ^ zetaPar k D γ)
      let U := x ^ (1 / 10 : ℝ)
      ∀ a ∈ dset k B Q,
        ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2 ≤
          C * ((Qset Q).card : ℝ) * L ^ 6 := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hB36 : 36 ≤ B := le_trans (B1Dyadic_ge_36 k D γ) hB
  have hB2 : 2 ≤ B := by linarith
  have ev_setup := eventually_largeQProps hk hD hγ hγk hB hN
  have ev_U4 : ∀ᶠ Q : ℝ in atTop, (xQ k B Q) ^ (2 / 5 : ℝ) ≤ Q := by
    have ho := (isLittleO_log_rpow_rpow_atTop ((((7 : ℝ) ^ k - 1) * B / 6) * (2 / 5 : ℝ))
      (by norm_num : (0 : ℝ) < 3 / 5)).bound
      (show (0 : ℝ) < 1 / (3 * (4 : ℝ) ^ k) ^ (2 / 5 : ℝ) by positivity)
    filter_upwards [ev_setup, ho] with Q hL hho
    have hQ0 : 0 < Q := by linarith [hL.Q_ge]
    have hLQ0 : 0 ≤ Real.log Q := by linarith [hL.logQ_ge]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLQ0 _),
      abs_of_nonneg (Real.rpow_nonneg hQ0.le _)] at hho
    have hx_eq : xQ k B Q = (3 * (4 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) * Q := by
      unfold xQ a0
      rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
    rw [hx_eq, Real.mul_rpow (by positivity) hQ0.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hLQ0 _), ← Real.rpow_mul hLQ0]
    have hfac : 0 < (3 * (4 : ℝ) ^ k) ^ (2 / 5 : ℝ) := by positivity
    have hQsplit : Q ^ (3 / 5 : ℝ) * Q ^ (2 / 5 : ℝ) = Q := by rw [← Real.rpow_add hQ0]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hho hfac.le
    calc ((3 * (4 : ℝ) ^ k) ^ (2 / 5 : ℝ) *
            (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6 * (2 / 5 : ℝ))) * Q ^ (2 / 5 : ℝ)
        ≤ ((3 * (4 : ℝ) ^ k) ^ (2 / 5 : ℝ) *
            (1 / (3 * (4 : ℝ) ^ k) ^ (2 / 5 : ℝ) * Q ^ (3 / 5 : ℝ))) * Q ^ (2 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hQ0.le _)
      _ = Q ^ (3 / 5 : ℝ) * Q ^ (2 / 5 : ℝ) := by field_simp [hfac.ne']
      _ = Q := hQsplit
  obtain ⟨Q1, hQ1⟩ := eventually_atTop.mp (ev_setup.and ev_U4)
  refine ⟨1000, by norm_num, max 100 Q1, le_max_left _ _, fun Q hQ a ha => ?_⟩
  have ⟨hL, hU4Q⟩ := hQ1 Q (le_trans (le_max_right _ _) hQ)
  set x := xQ k B Q
  set L := Real.log x
  set z := Real.exp (L ^ zetaPar k D γ)
  set U := x ^ (1 / 10 : ℝ)
  set M : ℕ := ⌊U ^ 2⌋₊
  have hx0 : 0 < x := by linarith [hL.x_ge]
  have hL1 : 1 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
  have hU1 : 1 ≤ U := Real.one_le_rpow (by linarith [hL.x_ge]) (by norm_num)
  have hU2_eq : U ^ 2 = x ^ (1 / 5 : ℝ) := by
    dsimp only [U]; rw [← Real.rpow_natCast (x ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hx0.le]; norm_num
  have hU2x : U ^ 2 ≤ x := by
    rw [hU2_eq]
    calc x ^ (1 / 5 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hL.x_ge]) (by norm_num)
      _ = x := Real.rpow_one x
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by nlinarith)).ne'
  set Tset := (Finset.Icc 1 M).filter (fun t => Rz z t = 1)
  have hstep1 : ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2 ≤
      4 * L ^ 2 * ∑ t ∈ Tset, ∑ t' ∈ Tset,
        (((Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ =>
          ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)).card : ℝ) := by
    have hpt : ∀ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2 ≤
        4 * L ^ 2 * ∑ t ∈ Tset, ∑ t' ∈ Tset,
          (if ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N then (1 : ℝ) else 0) := by
      intro q hq
      have hlo := hL.aqN_lo a ha q hq
      have hhi := hL.aqN_hi a ha q hq
      have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [Real.rpow_pos_of_pos hx0 (3 / 4 : ℝ)]
        exact_mod_cast this
      set n := Int.toNat ((a : ℤ) * (q : ℤ) + N)
      have hnZ : (n : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ.le
      have hnR : (n : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hnZ; simpa using this
      have habs := abs_Phi_le_card_rough_divisors z U x hU1 (by linarith [hL.x_ge]) hU2x n
        (by omega) (by rw [hnR]; exact hhi)
      have hsq : (Phi z U U n) ^ 2 ≤
          4 * L ^ 2 * (((Finset.Icc 1 M).filter (fun t => Rz z t = 1 ∧ t ∣ n)).card : ℝ) ^ 2 := by
        rw [← sq_abs]
        have h1 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith [show (2 * L * (((Finset.Icc 1 M).filter (fun t => Rz z t = 1 ∧ t ∣ n)).card : ℝ)) ^ 2 =
          4 * L ^ 2 * (((Finset.Icc 1 M).filter (fun t => Rz z t = 1 ∧ t ∣ n)).card : ℝ) ^ 2 by ring]
      have hcard_sq : (((Finset.Icc 1 M).filter (fun t => Rz z t = 1 ∧ t ∣ n)).card : ℝ) ^ 2 =
          ∑ t ∈ Tset, ∑ t' ∈ Tset,
            (if ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N then (1 : ℝ) else 0) := by
        have h1 : (((Finset.Icc 1 M).filter (fun t => Rz z t = 1 ∧ t ∣ n)).card : ℝ) =
            ∑ t ∈ Tset, (if t ∣ n then (1 : ℝ) else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext t; simp only [Tset, Finset.mem_filter]; tauto
        rw [h1, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ => ?_
        have hiff : ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N ↔ t ∣ n ∧ t' ∣ n := by
          rw [← hnZ, Int.ofNat_dvd, Nat.lcm_dvd_iff]
        simp only [hiff]
        split_ifs <;> simp_all
      rwa [← hcard_sq]
    calc ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2
        ≤ ∑ q ∈ Qset Q, 4 * L ^ 2 * ∑ t ∈ Tset, ∑ t' ∈ Tset,
            (if ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = 4 * L ^ 2 * ∑ q ∈ Qset Q, ∑ t ∈ Tset, ∑ t' ∈ Tset,
            (if ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N then (1 : ℝ) else 0) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * L ^ 2 * ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊, ∑ t ∈ Tset, ∑ t' ∈ Tset,
            (if ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N then (1 : ℝ) else 0) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      _ = 4 * L ^ 2 * ∑ t ∈ Tset, ∑ t' ∈ Tset,
            (((Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ =>
              ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)).card : ℝ) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Bound each inner card by 3 * Q / lcm(t, t')
  have hcop_T : ∀ t ∈ Tset, Nat.Coprime a t := by
    intro t ht
    have hrz := (Finset.mem_filter.mp ht).2
    have hrough : t = 1 ∨ z < (t.minFac : ℝ) := by
      unfold Rz at hrz; split_ifs at hrz with h; exact h; norm_num at hrz
    rcases hrough with rfl | hlt
    · exact Nat.coprime_one_right a
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpt : p ∣ t := hpd.trans (Nat.gcd_dvd_right _ _)
      have hmf : t.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpt
      have ha1 : 1 ≤ a := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) ha).2.2.1
      have hp_mem : p ∈ (a * N.natAbs).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_left hpa _,
          mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hN)⟩
      have hp_le := hL.pf_le_z a ha p hp_mem
      have hmfR : (t.minFac : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmf
      linarith
  have hinner : ∑ t ∈ Tset, ∑ t' ∈ Tset,
        (((Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ =>
          ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)).card : ℝ) ≤
      3 * Q * (Real.log (M : ℝ) + 1) ^ 3 := by
    have hterm : ∀ t ∈ Tset, ∀ t' ∈ Tset,
        (((Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ =>
          ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)).card : ℝ) ≤
        3 * Q * ((1 : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ)) := by
      intro t ht t' ht'
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      have ht'1 : 1 ≤ t' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht').1).1
      have hlcm1 : 1 ≤ Nat.lcm t t' := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have hcop : Nat.Coprime a (Nat.lcm t t') := by
        have h1 := (hcop_T t ht).mul_right (hcop_T t' ht')
        exact h1.coprime_dvd_right (Nat.lcm_dvd_mul t t')
      have hbd := card_Ioc_dvd_linear_le (A := ⌊Q⌋₊) (B := ⌊2 * Q⌋₊) (N := N) hlcm1 hcop
      have hlen : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ 2 * Q := by
        have : ⌊2 * Q⌋₊ - ⌊Q⌋₊ ≤ ⌊2 * Q⌋₊ := Nat.sub_le _ _
        exact le_trans (by exact_mod_cast this) (Nat.floor_le (by linarith [hL.Q_ge]))
      have hlcm_le_Q : ((Nat.lcm t t' : ℕ) : ℝ) ≤ Q := by
        have hle1 : Nat.lcm t t' ≤ t * t' := Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul t t')
        have htM : (t : ℝ) ≤ U ^ 2 :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2) (Nat.floor_le (by positivity))
        have ht'M : (t' : ℝ) ≤ U ^ 2 :=
          le_trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp ht').1).2) (Nat.floor_le (by positivity))
        have hU4 : U ^ 2 * U ^ 2 = x ^ (2 / 5 : ℝ) := by
          rw [hU2_eq, ← Real.rpow_add hx0]; congr 1; norm_num
        calc ((Nat.lcm t t' : ℕ) : ℝ) ≤ (t : ℝ) * (t' : ℝ) := by exact_mod_cast hle1
          _ ≤ U ^ 2 * U ^ 2 := mul_le_mul htM ht'M (Nat.cast_nonneg _) (by positivity)
          _ = x ^ (2 / 5 : ℝ) := hU4
          _ ≤ Q := hU4Q
      have h1_le : (1 : ℝ) ≤ Q / ((Nat.lcm t t' : ℕ) : ℝ) := by
        rw [one_le_div (by exact_mod_cast (show 0 < Nat.lcm t t' by omega))]; exact hlcm_le_Q
      have hdiv : ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ) ≤
          2 * Q / ((Nat.lcm t t' : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hlen (Nat.cast_nonneg _)
      calc _ ≤ ((⌊2 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ) + 1 := hbd
        _ ≤ 2 * Q / ((Nat.lcm t t' : ℕ) : ℝ) + Q / ((Nat.lcm t t' : ℕ) : ℝ) := by linarith
        _ = 3 * Q * ((1 : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ)) := by ring
    calc ∑ t ∈ Tset, ∑ t' ∈ Tset,
            (((Finset.Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ =>
              ((Nat.lcm t t' : ℕ) : ℤ) ∣ (a : ℤ) * (q : ℤ) + N)).card : ℝ)
        ≤ ∑ t ∈ Tset, ∑ t' ∈ Tset, 3 * Q * ((1 : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun t' ht' => hterm t ht t' ht'
      _ = 3 * Q * ∑ t ∈ Tset, ∑ t' ∈ Tset, (1 : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
      _ ≤ 3 * Q * ∑ t ∈ Finset.Icc 1 M, ∑ t' ∈ Finset.Icc 1 M, (1 : ℝ) / ((Nat.lcm t t' : ℕ) : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [hL.Q_ge])
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity) |>.trans ?_
          exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 3 * Q * (Real.log (M : ℝ) + 1) ^ 3 :=
          mul_le_mul_of_nonneg_left (sum_inv_lcm_le M hM1) (by linarith [hL.Q_ge])
  have hlogM : Real.log (M : ℝ) + 1 ≤ 2 * L := by
    have hMR : (M : ℝ) ≤ x := le_trans (Nat.floor_le (by positivity)) hU2x
    have h1 : Real.log (M : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hMR
    linarith
  have hQ_card : Q ≤ 2 * ((Qset Q).card : ℝ) * L := by
    have h1 := hL.Qset_lo
    rw [div_le_iff₀ (by linarith [hL.logQ_ge])] at h1
    have h2 : ((Qset Q).card : ℝ) * Real.log Q ≤ ((Qset Q).card : ℝ) * L :=
      mul_le_mul_of_nonneg_left hL.L_ge (Nat.cast_nonneg _)
    linarith
  have hM0 : 0 ≤ Real.log (M : ℝ) + 1 := by
    have : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1); linarith
  calc ∑ q ∈ Qset Q, (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N))) ^ 2
      ≤ 4 * L ^ 2 * (3 * Q * (Real.log (M : ℝ) + 1) ^ 3) :=
        le_trans hstep1 (mul_le_mul_of_nonneg_left hinner (by positivity))
    _ ≤ 4 * L ^ 2 * (3 * (2 * ((Qset Q).card : ℝ) * L) * (2 * L) ^ 3) := by
        gcongr
    _ = 192 * ((Qset Q).card : ℝ) * L ^ 6 := by ring
    _ ≤ 1000 * ((Qset Q).card : ℝ) * L ^ 6 := by
        have hnn : 0 ≤ ((Qset Q).card : ℝ) * L ^ 6 := by positivity
        linarith

end KcShiftSec10
