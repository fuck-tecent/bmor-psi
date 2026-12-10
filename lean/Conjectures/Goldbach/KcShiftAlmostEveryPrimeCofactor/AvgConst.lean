import Mathlib
import Conjectures.Goldbach.KcShiftAlmostEveryPrimeCofactor.TypeIAux
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Esymm

/-!
# Section 10 average of singular constants (Lemma 10.3)

Proves `Ser_pos`, `Sa_close_Ser`, and `lemma_10_3`:
1. `|Sa N a - Ser N| ≤ (4 * k / w_0) * Ser N` for every `a ∈ dset k B Q`.
2. `|(1 / |dset|^2) * ∑_{a, b ∈ dset, a ≠ b} EzM^2 * Vab z N a b - (Ser N)^2| ≤ C * L^(-1/3)`,
   using an exact finite-product factorization of `Vab / (VaZ 1)^2` over `p ≤ z`,
   Rankin's trick for large divisors `d > L`, and `weighted_primeAP_Ioc_grh` on `Pbox B Q 0`
   via `dset_eq_image_mul` for small divisors `d ≤ L`.
-/

namespace KcShiftSec10

open scoped BigOperators
open Finset Filter KcShiftP71 KcShiftP71.TypeI

-- `Ser_pos` is proved in `TypeIAux.lean`.

private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have := Real.add_one_le_exp (-t); linarith
  have hpos : 0 < 1 - t := by linarith
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
      _ = 1 := by simp
  have hquad : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have h2 : (1 - t) * Real.exp t ≤ (1 - t) * (1 + 2 * t) := le_trans hmul hquad
  exact le_of_mul_le_mul_left h2 hpos

lemma Sa_close_Ser {k : ℕ} (hk : 1 ≤ k) {B Q : ℝ} (hB : 2 ≤ B) (hQ : 10 ≤ Q)
    (N : ℤ) {a : ℕ} (ha : a ∈ dset k B Q) (hw0 : 4 * (k : ℝ) + 4 ≤ wi B Q 0) :
    0 ≤ Sa N a - Ser N ∧ Sa N a - Ser N ≤ (8 * (k : ℝ) / wi B Q 0) * Ser N := by
  have hpr := dset_prime_props hk hB hQ ha
  have hw0_pos : 0 < wi B Q 0 := by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hprod_ge : 1 ≤ ∏ p ∈ a.primeFactors,
      if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    calc (1 : ℝ) = ∏ _p ∈ a.primeFactors, (1 : ℝ) := (Finset.prod_const_one).symm
      _ ≤ ∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
          refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p _ => ?_
          split_ifs with h
          · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
            rw [one_le_div (by linarith)]; linarith
          · exact le_rfl
  have hprod_le : ∏ p ∈ a.primeFactors,
      (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤ 1 + 8 * (k : ℝ) / wi B Q 0 := by
    have hfac : ∀ p ∈ a.primeFactors,
        (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤ Real.exp (2 / wi B Q 0) := by
      intro p hp
      have hp_gt : wi B Q 0 < (p : ℝ) := (hpr.2.2.2 p hp).1
      split_ifs with h
      · have hp2 : wi B Q 0 / 2 ≤ (p : ℝ) - 2 := by
          have : (4 : ℝ) ≤ wi B Q 0 := by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
          linarith
        have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
          have hne : (p : ℝ) - 2 ≠ 0 := by linarith
          field_simp [hne]; ring
        have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / wi B Q 0 := by
          rw [div_le_div_iff₀ (by linarith) hw0_pos]; linarith
        rw [h1]
        calc 1 + 1 / ((p : ℝ) - 2) ≤ 1 + 2 / wi B Q 0 := by linarith
          _ ≤ Real.exp (2 / wi B Q 0) := by linarith [Real.add_one_le_exp (2 / wi B Q 0)]
      · exact Real.one_le_exp (by positivity)
    have h1 : ∏ p ∈ a.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) ≤
        Real.exp (2 * (k : ℝ) / wi B Q 0) := by
      calc _ ≤ ∏ _p ∈ a.primeFactors, Real.exp (2 / wi B Q 0) :=
            Finset.prod_le_prod₀ (fun p _ => by
              split_ifs with h
              · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h
                have : 0 < (p : ℝ) - 1 := by linarith
                have : 0 < (p : ℝ) - 2 := by linarith
                positivity
              · norm_num) hfac
        _ = (Real.exp (2 / wi B Q 0)) ^ a.primeFactors.card := Finset.prod_const _
        _ = Real.exp ((a.primeFactors.card : ℝ) * (2 / wi B Q 0)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (2 * (k : ℝ) / wi B Q 0) := by rw [hpr.2.1]; congr 1; ring
    have ht_le : 2 * (k : ℝ) / wi B Q 0 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hw0_pos (by norm_num)]; linarith
    have h2 := exp_le_one_add_two_mul (by positivity) ht_le
    have hk0 : 0 ≤ (k : ℝ) / wi B Q 0 := by positivity
    linarith [show 2 * (2 * (k : ℝ) / wi B Q 0) = 4 * ((k : ℝ) / wi B Q 0) by ring,
      show 8 * (k : ℝ) / wi B Q 0 = 8 * ((k : ℝ) / wi B Q 0) by ring]
  unfold Sa
  have hS0 := Ser_pos N
  constructor <;> nlinarith

/-- Primes `5 ≤ p ≤ z` not dividing `N`. -/
noncomputable def Pz (z : ℝ) (N : ℤ) : Finset ℕ :=
  (Finset.Icc 1 ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ 5 ≤ p ∧ ¬ p ∣ N.natAbs)

/-- Product of all primes in `Pz z N`. -/
noncomputable def Gz (z : ℝ) (N : ℤ) : ℕ := ∏ p ∈ Pz z N, p

/-- Finite normalizing constant `c_z = ∏_{p ∈ Pz} (1 - 1/(p - 2)^2)`. -/
noncomputable def cz (z : ℝ) (N : ℤ) : ℝ :=
  ∏ p ∈ Pz z N, (1 - 1 / ((p : ℝ) - 2) ^ 2)

/-- The `p = 3` modulus: `1` if `3 ∣ N`, `3` otherwise. -/
def tN (N : ℤ) : ℕ := if 3 ∣ N.natAbs then 1 else 3

/-- Multiplicative weight `u(d) = ∏_{p ∣ d} 1 / (p - 3)`. -/
noncomputable def uFun (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 3)

/-- Finite singular-series factor `F_z(n)` for `n = |a - b|`. -/
noncomputable def Fz (z : ℝ) (N : ℤ) (n : ℕ) : ℝ :=
  (if tN N ∣ n then ((tN N).totient : ℝ) else 0) * cz z N *
    ∏ p ∈ (Pz z N).filter (fun p => p ∣ n), (1 + 1 / ((p : ℝ) - 3))

lemma squarefree_Gz (z : ℝ) (N : ℤ) : Squarefree (Gz z N) := by
  unfold Gz
  have aux : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → Squarefree (∏ p ∈ s, p) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hpp := hs p (Finset.mem_insert_self p s)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hpp (hs q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
      exact Nat.squarefree_mul_iff.mpr ⟨hcop, hpp.prime.squarefree,
        ih fun q hq => hs q (Finset.mem_insert_of_mem hq)⟩
  exact aux _ fun p hp => (Finset.mem_filter.mp hp).2.1

lemma primeFactors_Gz (z : ℝ) (N : ℤ) : (Gz z N).primeFactors = Pz z N := by
  unfold Gz
  have aux : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) → (∏ p ∈ s, p).primeFactors = s := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hpp := hs p (Finset.mem_insert_self p s)
      have hne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
        (hs q (Finset.mem_insert_of_mem hq)).ne_zero
      rw [Nat.primeFactors_mul hpp.ne_zero hne, hpp.primeFactors,
        ih fun q hq => hs q (Finset.mem_insert_of_mem hq), Finset.singleton_union]
  exact aux _ fun p hp => (Finset.mem_filter.mp hp).2.1

lemma uFun_prod_of_subset {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    uFun (∏ p ∈ s, p) = ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 3) := by
  have hpf : (∏ p ∈ s, p).primeFactors = s := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
      rw [Finset.prod_insert hp]
      have hpp := hs p (Finset.mem_insert_self p s)
      have hne : ∏ q ∈ s, q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq =>
        (hs q (Finset.mem_insert_of_mem hq)).ne_zero
      rw [Nat.primeFactors_mul hpp.ne_zero hne, hpp.primeFactors,
        ih fun q hq => hs q (Finset.mem_insert_of_mem hq), Finset.singleton_union]
  unfold uFun; rw [hpf]

lemma totient_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, p.totient := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hpp := hs p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hpp (hs q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
    rw [Nat.totient_mul hcop, ih fun q hq => hs q (Finset.mem_insert_of_mem hq)]

lemma cz_pos (z : ℝ) (N : ℤ) : 0 < cz z N := by
  unfold cz
  refine Finset.prod_pos fun p hp => ?_
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
  have hden : (9 : ℝ) ≤ ((p : ℝ) - 2) ^ 2 := by nlinarith
  have h1 : 1 / ((p : ℝ) - 2) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) hden
  linarith

lemma cz_le_one (z : ℝ) (N : ℤ) : cz z N ≤ 1 := by
  unfold cz
  calc ∏ p ∈ Pz z N, (1 - 1 / ((p : ℝ) - 2) ^ 2)
      ≤ ∏ _p ∈ Pz z N, (1 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
          have h1 : 1 / ((p : ℝ) - 2) ^ 2 ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
          linarith
        · have : 0 ≤ 1 / ((p : ℝ) - 2) ^ 2 := by positivity
          linarith
    _ = 1 := by simp

lemma Fz_nonneg (z : ℝ) (N : ℤ) (n : ℕ) : 0 ≤ Fz z N n := by
  unfold Fz
  have h1 : 0 ≤ (if tN N ∣ n then ((tN N).totient : ℝ) else 0) := by split_ifs <;> positivity
  have h2 : 0 ≤ cz z N := (cz_pos z N).le
  have h3 : 0 ≤ ∏ p ∈ (Pz z N).filter (fun p => p ∣ n), (1 + 1 / ((p : ℝ) - 3)) :=
    Finset.prod_nonneg fun p hp => by
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
      have : 0 < (p : ℝ) - 3 := by linarith
      positivity
  positivity

/-- Exact finite identity `c_z * ∑_{d ∣ G_z} u(d) / φ(d) = 1`. -/
lemma cz_mul_sum_uFun_div_totient_eq_one (z : ℝ) (N : ℤ) :
    cz z N * ∑ d ∈ (Gz z N).divisors, uFun d / (d.totient : ℝ) = 1 := by
  rw [KcShiftP71.TypeI.sum_divisors_eq_sum_powerset (squarefree_Gz z N), primeFactors_Gz]
  have hsum : ∑ s ∈ (Pz z N).powerset, uFun (∏ p ∈ s, p) / (((∏ p ∈ s, p).totient : ℕ) : ℝ) =
      ∏ p ∈ Pz z N, (1 + ((1 : ℝ) / ((p : ℝ) - 3)) / ((p : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_powerset.mp hs
    have hspr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hs' hp)).2.1
    rw [uFun_prod_of_subset hspr, totient_prod_of_primes hspr, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := hspr p hp
    rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
  rw [hsum]; unfold cz
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp => ?_
  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have h3 : (p : ℝ) - 3 ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

/-- Expansion `Fz z N n = (if tN ∣ n then φ(tN) else 0) * c_z * ∑_{d ∣ G_z, d ∣ n} u(d)`. -/
lemma Fz_eq_sum_divisors (z : ℝ) (N : ℤ) (n : ℕ) :
    Fz z N n = (if tN N ∣ n then ((tN N).totient : ℝ) else 0) * cz z N *
      ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n), uFun d := by
  unfold Fz; congr 1
  rw [Finset.prod_one_add]
  have hGz_sq := squarefree_Gz z N
  have hGz_pf := primeFactors_Gz z N
  have hGz_pos : 0 < Gz z N := by
    unfold Gz; exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hpow : ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n), uFun d =
      ∑ s ∈ (Pz z N).powerset.filter (fun s => (∏ p ∈ s, p) ∣ n), uFun (∏ p ∈ s, p) := by
    rw [Finset.sum_filter, Finset.sum_filter,
      KcShiftP71.TypeI.sum_divisors_eq_sum_powerset hGz_sq, hGz_pf]
  rw [hpow]
  have hset : ((Pz z N).filter (fun p => p ∣ n)).powerset =
      (Pz z N).powerset.filter (fun s => (∏ p ∈ s, p) ∣ n) := by
    ext s
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro hs
      refine ⟨fun p hp => (Finset.mem_filter.mp (hs hp)).1, ?_⟩
      have hspr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (hs hp)).1).2.1
      have hdiv_all : ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) → (∀ p ∈ t, p ∣ n) → (∏ p ∈ t, p) ∣ n := by
        intro t
        induction t using Finset.induction_on with
        | empty => intros; simp
        | @insert p t hp ih =>
          intro htp htd
          rw [Finset.prod_insert hp]
          have hcop_pt : Nat.Coprime p (∏ q ∈ t, q) :=
            Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes (htp p (Finset.mem_insert_self p t))
                (htp q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
          exact hcop_pt.mul_dvd_of_dvd_of_dvd (htd p (Finset.mem_insert_self p t))
            (ih (fun q hq => htp q (Finset.mem_insert_of_mem hq))
              (fun q hq => htd q (Finset.mem_insert_of_mem hq)))
      exact hdiv_all s hspr fun p hp => (Finset.mem_filter.mp (hs hp)).2
    · rintro ⟨hs, hd⟩ p hp
      exact Finset.mem_filter.mpr ⟨hs hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩
  rw [hset]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := (Finset.mem_filter.mp hs).1
  have hspr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hs' hp)).2.1
  exact (uFun_prod_of_subset hspr).symm

/-- Exact comparison between `Vab / (VaZ 1)^2` and `Fz` for `a, b ∈ dset k B Q`. -/
lemma Vab_div_VaZ_sq_close_Fz {k : ℕ} (hk : 1 ≤ k) {B Q z : ℝ} (hB : 2 ≤ B) (hQ : 10 ≤ Q)
    (hz : 4 ≤ z) {N : ℤ} (hNe : Even N)
    {a b : ℕ} (ha : a ∈ dset k B Q) (hb : b ∈ dset k B Q)
    (hcop_a : Nat.Coprime a N.natAbs) (hcop_b : Nat.Coprime b N.natAbs)
    (hpf_a : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) (hpf_b : ∀ p ∈ b.primeFactors, (p : ℝ) ≤ z)
    (hw0 : 16 * (k : ℝ) + 12 ≤ wi B Q 0) :
    let n := ((a : ℤ) - (b : ℤ)).natAbs
    0 < VaZ z N 1 ∧
    0 ≤ Vab z N a b / (VaZ z N 1) ^ 2 - Fz z N n ∧
    Vab z N a b / (VaZ z N 1) ^ 2 - Fz z N n ≤ (16 * (k : ℝ) / wi B Q 0) * Fz z N n := by
  intro n
  have h2N : 2 ∣ N.natAbs := by
    obtain ⟨m, hm⟩ := hNe
    have : N = 2 * m := by linarith
    rw [this, Int.natAbs_mul]; exact dvd_mul_right 2 _
  have hpra := dset_prime_props hk hB hQ ha
  have hprb := dset_prime_props hk hB hQ hb
  have hw0_12 : 12 ≤ wi B Q 0 := by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  have hw0_pos : 0 < wi B Q 0 := by linarith
  have hcop_ab : Nat.Coprime (a * b) N.natAbs := hcop_a.mul_left hcop_b
  have hVaZ_pos : 0 < VaZ z N 1 := by
    unfold VaZ
    refine Finset.prod_pos fun p hp => ?_
    have hpm := (Finset.mem_filter.mp hp).2
    have hp2 : p ≠ 2 := fun h2 => by subst h2; exact hpm.2 (by simpa using h2N)
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpm.1.two_le; exact_mod_cast (show 3 ≤ p by omega)
    have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have h3_not_a : ¬ 3 ∣ a := fun h => by
    have hmem : 3 ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, by omega⟩
    have hgt := (hpra.2.2.2 3 hmem).1; norm_num at hgt; linarith
  have h3_not_b : ¬ 3 ∣ b := fun h => by
    have hmem : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h, by omega⟩
    have hgt := (hprb.2.2.2 3 hmem).1; norm_num at hgt; linarith
  -- Rewrite VaZ z N 1 as a product over all primes p ≤ z with factor 1 if p ∣ N
  set Pr := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  have hVaZ_eq : VaZ z N 1 = ∏ p ∈ Pr, if p ∣ N.natAbs then (1 : ℝ) else 1 - 1 / ((p : ℝ) - 1) := by
    unfold VaZ
    have hsub : (Finset.Icc 1 ⌊z⌋₊).filter (fun p => Nat.Prime p ∧ ¬ p ∣ 1 * N.natAbs) ⊆ Pr := by
      intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnd : ¬ p ∣ N.natAbs := by simpa using (Finset.mem_filter.mp hp).2.2
      rw [if_neg hnd]
    · intro p hp hnot
      have hd : p ∣ N.natAbs := by
        by_contra hnd; apply hnot
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2, by simpa using hnd⟩
      rw [if_pos hd]
  -- Define the per-prime factor ratio r(p)
  let r : ℕ → ℝ := fun p =>
    if p ∣ a ∧ p ∣ b then ((p : ℝ) - 1) / ((p : ℝ) - 2)
    else if p ∣ a ∨ p ∣ b then ((p : ℝ) - 2) / ((p : ℝ) - 3)
    else 1
  have hratio_eq : Vab z N a b / (VaZ z N 1) ^ 2 = Fz z N n * ∏ p ∈ a.primeFactors ∪ b.primeFactors, r p := by
    -- Express both sides as products over Pr
    have hFz_prod : Fz z N n =
        ∏ p ∈ Pr,
          if p ∣ N.natAbs then (1 : ℝ)
          else if p = 3 then (if 3 ∣ n then 2 else 0)
          else (1 - 1 / ((p : ℝ) - 2) ^ 2) * (if p ∣ n then 1 + 1 / ((p : ℝ) - 3) else 1) := by
      have hPz_sub : Pz z N ⊆ Pr := fun p hp =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
      have h3_in : 3 ∈ Pr := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by norm_num, Nat.le_floor (by norm_num; linarith)⟩, Nat.prime_three⟩
      have hFz1 : (∏ p ∈ (Pz z N).filter (fun p => p ∣ n), (1 + 1 / ((p : ℝ) - 3))) =
          ∏ p ∈ Pz z N, if p ∣ n then 1 + 1 / ((p : ℝ) - 3) else 1 := by
        rw [Finset.prod_filter]
      have hFz_Pz : cz z N * ∏ p ∈ (Pz z N).filter (fun p => p ∣ n), (1 + 1 / ((p : ℝ) - 3)) =
          ∏ p ∈ Pz z N, (1 - 1 / ((p : ℝ) - 2) ^ 2) * (if p ∣ n then 1 + 1 / ((p : ℝ) - 3) else 1) := by
        rw [hFz1]; unfold cz; rw [← Finset.prod_mul_distrib]
      have hFz_Pr : (∏ p ∈ Pr,
            if p ∣ N.natAbs then (1 : ℝ)
            else if p = 3 then (if 3 ∣ n then 2 else 0)
            else (1 - 1 / ((p : ℝ) - 2) ^ 2) * (if p ∣ n then 1 + 1 / ((p : ℝ) - 3) else 1)) =
          (if 3 ∣ N.natAbs then (1 : ℝ) else if 3 ∣ n then 2 else 0) *
          ∏ p ∈ Pz z N, (1 - 1 / ((p : ℝ) - 2) ^ 2) * (if p ∣ n then 1 + 1 / ((p : ℝ) - 3) else 1) := by
        rw [← Finset.mul_prod_erase Pr _ h3_in]
        congr 1
        have hsub' : Pz z N ⊆ Pr.erase 3 := by
          intro p hp
          have hpm := (Finset.mem_filter.mp hp).2
          exact Finset.mem_erase.mpr ⟨by omega, hPz_sub hp⟩
        rw [← Finset.prod_subset hsub']
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hpm := (Finset.mem_filter.mp hp).2
          rw [if_neg hpm.2.2, if_neg (by omega)]
        · intro p hp hnot
          have hp_er := Finset.mem_erase.mp hp
          have hpr := (Finset.mem_filter.mp hp_er.2).2
          have hp_nd : p ∣ N.natAbs := by
            by_contra hnd
            have hp2 : p ≠ 2 := fun h2 => by subst h2; exact hnd h2N
            have hp5 : 5 ≤ p := by
              have := hpr.two_le
              by_contra hlt
              have hp4 : p = 4 := by omega
              subst hp4; exact absurd hpr (by decide)
            exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp_er.2).1, hpr, hp5, hnd⟩)
          rw [if_pos hp_nd]
      unfold Fz; rw [hFz_Pr, ← hFz_Pz, ← mul_assoc]
      congr 2
      unfold tN
      split_ifs with h3N h3n
      · simp
      · simp at h3n
      · norm_num [Nat.totient_prime Nat.prime_three]
      · rfl
    have hab_sub : a.primeFactors ∪ b.primeFactors ⊆ Pr := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpa | hpb
      · have hpr := Nat.prime_of_mem_primeFactors hpa
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_floor (hpf_a p hpa)⟩, hpr⟩
      · have hpr := Nat.prime_of_mem_primeFactors hpb
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_floor (hpf_b p hpb)⟩, hpr⟩
    have hr_Pr : ∏ p ∈ a.primeFactors ∪ b.primeFactors, r p = ∏ p ∈ Pr, r p := by
      refine Finset.prod_subset hab_sub fun p hp hnot => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hna : ¬ p ∣ a := fun h => hnot (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hpr, h, by omega⟩))
      have hnb : ¬ p ∣ b := fun h => hnot (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, h, by omega⟩))
      dsimp only [r]; simp [hna, hnb]
    rw [hFz_prod, hr_Pr, ← Finset.prod_mul_distrib]
    unfold Vab; rw [hVaZ_eq, ← Finset.prod_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := (Finset.mem_filter.mp hp).2
    by_cases hpN : p ∣ N.natAbs
    · rw [if_pos hpN, if_pos hpN, nuab_zero_of_dvd_N hcop_ab hpr hpN]
      have hna : ¬ p ∣ a := fun h => by
        have : p ∣ Nat.gcd a N.natAbs := Nat.dvd_gcd h hpN
        rw [hcop_a.gcd_eq_one] at this; exact hpr.one_lt.ne' (Nat.dvd_one.mp this)
      have hnb : ¬ p ∣ b := fun h => by
        have : p ∣ Nat.gcd b N.natAbs := Nat.dvd_gcd h hpN
        rw [hcop_b.gcd_eq_one] at this; exact hpr.one_lt.ne' (Nat.dvd_one.mp this)
      dsimp only [r]; simp [hna, hnb]
    · rw [if_neg hpN, if_neg hpN]
      have hp2 : p ≠ 2 := fun h2 => by subst h2; exact hpN h2N
      have hnu := nuab_formula (N := N) (a := a) (b := b) hpr hpN
      have hpn_iff : p ∣ n ↔ (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := Int.ofNat_dvd_left.symm
      by_cases hp3 : p = 3
      · subst hp3
        rw [if_pos rfl]
        dsimp only [r]; simp only [h3_not_a, h3_not_b, and_self, or_self, if_false, mul_one]
        rw [hnu]; simp only [h3_not_a, h3_not_b, not_false_eq_true, true_and, if_false]
        by_cases h3n : 3 ∣ n
        · rw [if_pos h3n, if_pos (hpn_iff.mp h3n)]; norm_num
        · rw [if_neg h3n, if_neg (fun h => h3n (hpn_iff.mpr h))]; norm_num
      · rw [if_neg hp3]
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by
          have := hpr.two_le
          have hp4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hpr (by decide)
          exact_mod_cast (show 5 ≤ p by omega)
        have hd1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hd2 : (p : ℝ) - 2 ≠ 0 := by linarith
        have hd3 : (p : ℝ) - 3 ≠ 0 := by linarith
        have hd1_sq : ((p : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd1
        have hd2_sq : ((p : ℝ) - 2) ^ 2 ≠ 0 := pow_ne_zero 2 hd2
        have h1m_sq : (1 - (1 : ℝ) / ((p : ℝ) - 1)) ^ 2 = ((p : ℝ) - 2) ^ 2 / ((p : ℝ) - 1) ^ 2 := by
          have : 1 - (1 : ℝ) / ((p : ℝ) - 1) = ((p : ℝ) - 2) / ((p : ℝ) - 1) := by field_simp [hd1]; ring
          rw [this, div_pow]
        dsimp only [r]
        by_cases hpa : p ∣ a <;> by_cases hpb : p ∣ b
        · have hpn : p ∣ n := hpn_iff.mpr (dvd_sub (Int.ofNat_dvd.mpr hpa) (Int.ofNat_dvd.mpr hpb))
          rw [if_pos hpn, if_pos ⟨hpa, hpb⟩, hnu]
          simp only [hpa, hpb, if_true, not_true_eq_false, false_and, if_false]
          rw [h1m_sq]; norm_num; field_simp [hd1, hd2, hd3, hd1_sq, hd2_sq]; ring
        · have hpn : ¬ p ∣ n := fun h => by
            have h1 := hpn_iff.mp h
            have h2 := dvd_sub (Int.ofNat_dvd.mpr hpa) h1
            rw [sub_sub_cancel] at h2
            exact hpb (Int.ofNat_dvd.mp h2)
          rw [if_neg hpn, if_neg (fun h => hpb h.2), if_pos (Or.inl hpa), hnu]
          simp only [hpa, hpb, if_true, if_false, not_true_eq_false, false_and]
          rw [h1m_sq]; norm_num; field_simp [hd1, hd2, hd3, hd1_sq, hd2_sq]; ring
        · have hpn : ¬ p ∣ n := fun h => by
            have h1 := hpn_iff.mp h
            have h2 := dvd_add h1 (Int.ofNat_dvd.mpr hpb)
            rw [sub_add_cancel] at h2
            exact hpa (Int.ofNat_dvd.mp h2)
          rw [if_neg hpn, if_neg (fun h => hpa h.1), if_pos (Or.inr hpb), hnu]
          simp only [hpa, hpb, if_true, if_false, not_true_eq_false, false_and, and_false]
          rw [h1m_sq]; norm_num; field_simp [hd1, hd2, hd3, hd1_sq, hd2_sq]; ring
        · by_cases hpn : p ∣ n
          · have hpnZ : (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := hpn_iff.mp hpn
            rw [hnu]
            simp only [hpa, hpb, hpn, hpnZ, if_false, if_true, false_and, or_self,
              not_false_eq_true, true_and, mul_one]
            rw [h1m_sq]; norm_num; field_simp [hd1, hd2, hd3, hd1_sq, hd2_sq]; ring
          · have hpnZ : ¬ (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := fun h => hpn (hpn_iff.mpr h)
            rw [hnu]
            simp only [hpa, hpb, hpn, hpnZ, if_false, if_true, false_and, or_self,
              not_false_eq_true, true_and, mul_one]
            rw [h1m_sq]; norm_num; field_simp [hd1, hd2, hd3, hd1_sq, hd2_sq]; ring
  -- Bound the product over a.primeFactors ∪ b.primeFactors
  have hcard_le : (a.primeFactors ∪ b.primeFactors).card ≤ 2 * k := by
    calc (a.primeFactors ∪ b.primeFactors).card
        ≤ a.primeFactors.card + b.primeFactors.card := Finset.card_union_le _ _
      _ = 2 * k := by rw [hpra.2.1, hprb.2.1]; ring
  have hr_ge1 : ∀ p ∈ a.primeFactors ∪ b.primeFactors, 1 ≤ r p := by
    intro p hp
    have hp_gt : wi B Q 0 < (p : ℝ) := by
      rcases Finset.mem_union.mp hp with h | h
      · exact (hpra.2.2.2 p h).1
      · exact (hprb.2.2.2 p h).1
    dsimp only [r]
    split_ifs
    · rw [one_le_div (by linarith)]; linarith
    · rw [one_le_div (by linarith)]; linarith
    · exact le_rfl
  have hr_le : ∀ p ∈ a.primeFactors ∪ b.primeFactors, r p ≤ Real.exp (2 / wi B Q 0) := by
    intro p hp
    have hp_gt : wi B Q 0 < (p : ℝ) := by
      rcases Finset.mem_union.mp hp with h | h
      · exact (hpra.2.2.2 p h).1
      · exact (hprb.2.2.2 p h).1
    have hp3 : wi B Q 0 / 2 ≤ (p : ℝ) - 3 := by linarith
    dsimp only [r]
    split_ifs
    · have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
        have hne : (p : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hne]; ring
      have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / wi B Q 0 := by
        rw [div_le_div_iff₀ (by linarith) hw0_pos]; linarith
      rw [h1]; linarith [Real.add_one_le_exp (2 / wi B Q 0)]
    · have h1 : ((p : ℝ) - 2) / ((p : ℝ) - 3) = 1 + 1 / ((p : ℝ) - 3) := by
        have hne : (p : ℝ) - 3 ≠ 0 := by linarith
        field_simp [hne]; ring
      have h2 : 1 / ((p : ℝ) - 3) ≤ 2 / wi B Q 0 := by
        rw [div_le_div_iff₀ (by linarith) hw0_pos]; linarith
      rw [h1]; linarith [Real.add_one_le_exp (2 / wi B Q 0)]
    · exact Real.one_le_exp (by positivity)
  have hprod_ge1 : 1 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, r p := by
    calc (1 : ℝ) = ∏ _p ∈ a.primeFactors ∪ b.primeFactors, (1 : ℝ) := (Finset.prod_const_one).symm
      _ ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, r p :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hr_ge1
  have hprod_le : ∏ p ∈ a.primeFactors ∪ b.primeFactors, r p ≤ 1 + 16 * (k : ℝ) / wi B Q 0 := by
    have h1 : ∏ p ∈ a.primeFactors ∪ b.primeFactors, r p ≤ Real.exp (4 * (k : ℝ) / wi B Q 0) := by
      calc _ ≤ ∏ _p ∈ a.primeFactors ∪ b.primeFactors, Real.exp (2 / wi B Q 0) :=
            Finset.prod_le_prod₀ (fun p hp => by linarith [hr_ge1 p hp]) hr_le
        _ = (Real.exp (2 / wi B Q 0)) ^ (a.primeFactors ∪ b.primeFactors).card := Finset.prod_const _
        _ = Real.exp (((a.primeFactors ∪ b.primeFactors).card : ℝ) * (2 / wi B Q 0)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (((2 * k : ℕ) : ℝ) * (2 / wi B Q 0)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity))
        _ = Real.exp (4 * (k : ℝ) / wi B Q 0) := by push_cast; congr 1; ring
    have ht_le : 4 * (k : ℝ) / wi B Q 0 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hw0_pos (by norm_num)]; linarith
    have h2 := exp_le_one_add_two_mul (by positivity) ht_le
    have hk0 : 0 ≤ (k : ℝ) / wi B Q 0 := by positivity
    linarith [show 2 * (4 * (k : ℝ) / wi B Q 0) = 8 * ((k : ℝ) / wi B Q 0) by ring,
      show 16 * (k : ℝ) / wi B Q 0 = 16 * ((k : ℝ) / wi B Q 0) by ring]
  have hFz0 := Fz_nonneg z N n
  rw [hratio_eq]
  refine ⟨hVaZ_pos, ?_, ?_⟩ <;> nlinarith only [hprod_ge1, hprod_le, hFz0]

private lemma sum_inv_sqrt_le (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt (K : ℝ) := by
  induction K with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsq1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1
      have hsq0 : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
      have hsq_le : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by push_cast; linarith)
      have hdiff_sq : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
        have h1 := Real.mul_self_sqrt hm1.le
        have h2 := Real.mul_self_sqrt hm0
        push_cast at h1 ⊢
        nlinarith only [h1, h2]
      rw [div_le_iff₀ hsq1]
      nlinarith only [hdiff_sq, hsq_le, hsq1, hsq0]
    linarith

private lemma sum_inv_mul_sqrt_le (K : ℕ) :
    ∑ m ∈ Finset.Icc 2 K, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤ 2 := by
  have hstep : ∀ m ∈ Finset.Icc 2 K,
      (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        2 * ((1 : ℝ) / Real.sqrt ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmp0 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hs1 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
    have hs0 : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hmp0
    have hs_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hcast]; linarith)
    have hdiff_sq : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
      have h1 := Real.mul_self_sqrt hm0.le
      have h2 := Real.mul_self_sqrt hmp0.le
      conv_rhs at h2 => rw [hcast]
      nlinarith only [h1, h2]
    have hmul_pos : 0 < (m : ℝ) * Real.sqrt (m : ℝ) := by positivity
    have hrew : 2 * ((1 : ℝ) / Real.sqrt ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (m : ℝ)) =
        2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) /
          (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) := by
      field_simp [hs0.ne', hs1.ne']
    rw [hrew, div_le_div_iff₀ hmul_pos (by positivity)]
    have hsq_m : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm0.le
    have hprod_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
        2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
      have hsub_le : Real.sqrt ((m - 1 : ℕ) : ℝ) * (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤
          2 * (m : ℝ) := by nlinarith only [hs_le, hs0, hs1, hsq_m]
      nlinarith only [hsub_le, hs1]
    have hnum_eq : 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) * ((m : ℝ) * Real.sqrt (m : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
      calc _ = 2 * ((Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) * ((m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ = 2 * 1 * ((m : ℝ) * Real.sqrt (m : ℝ)) := by rw [hdiff_sq]
        _ = 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by ring
    have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by linarith
    nlinarith only [hprod_le, hnum_eq, hsum_pos]
  by_cases hK : 2 ≤ K
  · have htel : ∑ m ∈ Finset.Icc 2 K,
        ((1 : ℝ) / Real.sqrt ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (m : ℝ)) =
        1 - (1 : ℝ) / Real.sqrt (K : ℝ) := by
      have aux : ∀ b, 2 ≤ b →
          ∑ m ∈ Finset.Icc 2 b, ((1 : ℝ) / Real.sqrt ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (m : ℝ)) =
            1 - (1 : ℝ) / Real.sqrt (b : ℝ) := by
        intro b hb
        induction b, hb using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ih]
          simp only [Nat.add_sub_cancel]; ring
      exact aux K hK
    calc ∑ m ∈ Finset.Icc 2 K, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 2 K, 2 * ((1 : ℝ) / Real.sqrt ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 2 * (1 - (1 : ℝ) / Real.sqrt (K : ℝ)) := by rw [← Finset.mul_sum, htel]
      _ ≤ 2 := by
        have hsq0 : 0 ≤ (1 : ℝ) / Real.sqrt (K : ℝ) := by positivity
        linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num

/-- Rankin tail for `d ∣ Gz, L < d` in the main term: `≤ exp(16) * L^(-1/2)`. -/
lemma tail_main_le (z L : ℝ) (hz : 2 ≤ z) (hL : 1 ≤ L) (N : ℤ) :
    cz z N * ∑ d ∈ (Gz z N).divisors.filter (fun d : ℕ => L < (d : ℝ)),
      uFun d / (d.totient : ℝ) ≤ Real.exp 16 * L ^ (-1 / 2 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hcz_le : cz z N ≤ 1 := cz_le_one z N
  have hcz_nn : 0 ≤ cz z N := (cz_pos z N).le
  have hrank : ∑ d ∈ (Gz z N).divisors.filter (fun d : ℕ => L < (d : ℝ)), uFun d / (d.totient : ℝ) ≤
      L ^ (-1 / 2 : ℝ) * ∑ d ∈ (Gz z N).divisors, Real.sqrt (d : ℝ) * (uFun d / (d.totient : ℝ)) := by
    rw [Finset.mul_sum]
    have hsub : (Gz z N).divisors.filter (fun d : ℕ => L < (d : ℝ)) ⊆ (Gz z N).divisors :=
      Finset.filter_subset _ _
    have hterm : ∀ d ∈ (Gz z N).divisors.filter (fun d : ℕ => L < (d : ℝ)),
        uFun d / (d.totient : ℝ) ≤ L ^ (-1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * (uFun d / (d.totient : ℝ))) := by
      intro d hd
      have hgt : L < (d : ℝ) := (Finset.mem_filter.mp hd).2
      have hu_nn : 0 ≤ uFun d / (d.totient : ℝ) := by
        have h1 : 0 ≤ uFun d := Finset.prod_nonneg fun p hp => by
          have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
          have hpm : p ∈ Pz z N := by
            rw [← primeFactors_Gz z N]
            exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
              unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
          have : 0 < (p : ℝ) - 3 := by linarith
          positivity
        positivity
      have h1_le : 1 ≤ L ^ (-1 / 2 : ℝ) * Real.sqrt (d : ℝ) := by
        rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hL0.le,
          inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hL0 _)]
        exact Real.rpow_le_rpow hL0.le hgt.le (by norm_num)
      calc uFun d / (d.totient : ℝ) = 1 * (uFun d / (d.totient : ℝ)) := (one_mul _).symm
        _ ≤ (L ^ (-1 / 2 : ℝ) * Real.sqrt (d : ℝ)) * (uFun d / (d.totient : ℝ)) :=
            mul_le_mul_of_nonneg_right h1_le hu_nn
        _ = L ^ (-1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * (uFun d / (d.totient : ℝ))) := by ring
    calc _ ≤ ∑ d ∈ (Gz z N).divisors.filter (fun d : ℕ => L < (d : ℝ)),
              L ^ (-1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * (uFun d / (d.totient : ℝ))) :=
            Finset.sum_le_sum hterm
      _ ≤ ∑ d ∈ (Gz z N).divisors,
              L ^ (-1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * (uFun d / (d.totient : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => by
              have h1 : 0 ≤ uFun d := Finset.prod_nonneg fun p hp => by
                have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd)
                have hpm : p ∈ Pz z N := by
                  rw [← primeFactors_Gz z N]
                  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
                    unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
                have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
                have : 0 < (p : ℝ) - 3 := by linarith
                positivity
              positivity
  have hsum_eq : ∑ d ∈ (Gz z N).divisors, Real.sqrt (d : ℝ) * (uFun d / (d.totient : ℝ)) =
      ∏ p ∈ Pz z N, (1 + Real.sqrt (p : ℝ) * (((1 : ℝ) / ((p : ℝ) - 3)) / ((p : ℝ) - 1))) := by
    rw [KcShiftP71.TypeI.sum_divisors_eq_sum_powerset (squarefree_Gz z N), primeFactors_Gz,
      Finset.prod_one_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_powerset.mp hs
    have hspr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hs' hp)).2.1
    rw [uFun_prod_of_subset hspr, totient_prod_of_primes hspr, Nat.cast_prod, Nat.cast_prod,
      Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _), ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpr := hspr p hp
    rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_lt.le, Nat.cast_one]
  have hprod_le : ∏ p ∈ Pz z N, (1 + Real.sqrt (p : ℝ) * (((1 : ℝ) / ((p : ℝ) - 3)) / ((p : ℝ) - 1))) ≤
      Real.exp 16 := by
    have hfac : ∀ p ∈ Pz z N,
        1 + Real.sqrt (p : ℝ) * (((1 : ℝ) / ((p : ℝ) - 3)) / ((p : ℝ) - 1)) ≤
          Real.exp (8 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) := by
      intro p hp
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
      have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (by linarith)
      have hsq0 : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hterm : Real.sqrt (p : ℝ) * (((1 : ℝ) / ((p : ℝ) - 3)) / ((p : ℝ) - 1)) ≤
          8 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) := by
        have hrew1 : Real.sqrt (p : ℝ) * (((1 : ℝ) / ((p : ℝ) - 3)) / ((p : ℝ) - 1)) =
            Real.sqrt (p : ℝ) / (((p : ℝ) - 3) * ((p : ℝ) - 1)) := by
          have h1 : (p : ℝ) - 3 ≠ 0 := by linarith
          have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [h1, h2]
        have hrew2 : 8 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))) =
            8 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by ring
        rw [hrew1, hrew2, div_le_div_iff₀ (by nlinarith) (by positivity)]
        have hden : (p : ℝ) ^ 2 ≤ 8 * (((p : ℝ) - 3) * ((p : ℝ) - 1)) := by nlinarith
        calc Real.sqrt (p : ℝ) * ((p : ℝ) * Real.sqrt (p : ℝ))
            = (p : ℝ) * (Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ)) := by ring
          _ = (p : ℝ) ^ 2 := by rw [hsq]; ring
          _ ≤ 8 * (((p : ℝ) - 3) * ((p : ℝ) - 1)) := hden
      linarith [Real.add_one_le_exp (8 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ))))]
    have hsub : Pz z N ⊆ Finset.Icc 2 ⌊z⌋₊ := by
      intro p hp
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have h5 := (Finset.mem_filter.mp hp).2.2.1
      exact Finset.mem_Icc.mpr ⟨by omega, h1.2⟩
    calc _ ≤ ∏ p ∈ Pz z N, Real.exp (8 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1
            have : 0 < (p : ℝ) - 3 := by linarith
            have : 0 < (p : ℝ) - 1 := by linarith
            positivity) hfac
      _ = Real.exp (∑ p ∈ Pz z N, 8 * ((1 : ℝ) / ((p : ℝ) * Real.sqrt (p : ℝ)))) := (Real.exp_sum ..).symm
      _ ≤ Real.exp (∑ m ∈ Finset.Icc 2 ⌊z⌋₊, 8 * ((1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)))) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      _ = Real.exp (8 * ∑ m ∈ Finset.Icc 2 ⌊z⌋₊, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp 16 := Real.exp_le_exp.mpr (by linarith [sum_inv_mul_sqrt_le ⌊z⌋₊])
  have hsum_nn : 0 ≤ ∑ d ∈ (Gz z N).divisors.filter (fun d : ℕ => L < (d : ℝ)), uFun d / (d.totient : ℝ) := by
    refine Finset.sum_nonneg fun d hd => ?_
    have h1 : 0 ≤ uFun d := Finset.prod_nonneg fun p hp => by
      have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
      have hpm : p ∈ Pz z N := by
        rw [← primeFactors_Gz z N]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
          unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
      have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
      have : 0 < (p : ℝ) - 3 := by linarith
      positivity
    positivity
  calc cz z N * ∑ d ∈ (Gz z N).divisors.filter (fun d : ℕ => L < (d : ℝ)), uFun d / (d.totient : ℝ)
      ≤ 1 * (L ^ (-1 / 2 : ℝ) * Real.exp 16) :=
        mul_le_mul hcz_le (le_trans hrank (by rw [hsum_eq]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)))
          hsum_nn zero_le_one
    _ = Real.exp 16 * L ^ (-1 / 2 : ℝ) := by ring

/-- Rankin tail for `d ∣ Gz, d ∣ n, L < d` (`1 ≤ n`). -/
lemma tail_div_le (z L : ℝ) (hL : 1 ≤ L) (N : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n ∧ L < (d : ℝ)), uFun d ≤
      Real.exp (12 * Real.sqrt (Real.log (n : ℝ)) + 12) * L ^ (-1 / 2 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hGz_sq := squarefree_Gz z N
  have hGz_pf := primeFactors_Gz z N
  have hrank : ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n ∧ L < (d : ℝ)), uFun d ≤
      L ^ (-1 / 2 : ℝ) * ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n), Real.sqrt (d : ℝ) * uFun d := by
    rw [Finset.mul_sum]
    have hsub : (Gz z N).divisors.filter (fun d => d ∣ n ∧ L < (d : ℝ)) ⊆
        (Gz z N).divisors.filter (fun d => d ∣ n) := fun d hd => by
      have hm := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hm.1, hm.2.1⟩
    have hu_nn : ∀ d ∈ (Gz z N).divisors, 0 ≤ uFun d := fun d hd =>
      Finset.prod_nonneg fun p hp => by
        have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd)
        have hpm : p ∈ Pz z N := by
          rw [← primeFactors_Gz z N]
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
            unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
        have : 0 < (p : ℝ) - 3 := by linarith
        positivity
    calc _ ≤ ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n ∧ L < (d : ℝ)),
              L ^ (-1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * uFun d) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hgt : L < (d : ℝ) := (Finset.mem_filter.mp hd).2.2
            have h1_le : 1 ≤ L ^ (-1 / 2 : ℝ) * Real.sqrt (d : ℝ) := by
              rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hL0.le,
                inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hL0 _)]
              exact Real.rpow_le_rpow hL0.le hgt.le (by norm_num)
            have h0 := hu_nn d (Finset.mem_filter.mp hd).1
            calc uFun d = 1 * uFun d := (one_mul _).symm
              _ ≤ (L ^ (-1 / 2 : ℝ) * Real.sqrt (d : ℝ)) * uFun d := mul_le_mul_of_nonneg_right h1_le h0
              _ = L ^ (-1 / 2 : ℝ) * (Real.sqrt (d : ℝ) * uFun d) := by ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun d hd _ => by
            have := hu_nn d (Finset.mem_filter.mp hd).1; positivity
  -- Identify the divisor sum as a product over (Pz z N).filter (· ∣ n) ⊆ n.primeFactors.filter (5 ≤ ·)
  have hprod_eq : ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n), Real.sqrt (d : ℝ) * uFun d =
      ∏ p ∈ (Pz z N).filter (fun p => p ∣ n), (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 3)) := by
    rw [Finset.prod_one_add, Finset.sum_filter, KcShiftP71.TypeI.sum_divisors_eq_sum_powerset hGz_sq,
      hGz_pf, ← Finset.sum_filter]
    have hset : ((Pz z N).filter (fun p => p ∣ n)).powerset =
        (Pz z N).powerset.filter (fun s => (∏ p ∈ s, p) ∣ n) := by
      ext s; simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hs
        refine ⟨fun p hp => (Finset.mem_filter.mp (hs hp)).1, ?_⟩
        have hspr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp (hs hp)).1).2.1
        have hdiv_all : ∀ t : Finset ℕ, (∀ p ∈ t, Nat.Prime p) → (∀ p ∈ t, p ∣ n) → (∏ p ∈ t, p) ∣ n := by
          intro t
          induction t using Finset.induction_on with
          | empty => intros; simp
          | @insert p t hp ih =>
            intro htp htd
            rw [Finset.prod_insert hp]
            have hcop_pt : Nat.Coprime p (∏ q ∈ t, q) :=
              Nat.Coprime.prod_right fun q hq =>
                (Nat.coprime_primes (htp p (Finset.mem_insert_self p t))
                  (htp q (Finset.mem_insert_of_mem hq))).mpr (fun h => hp (h ▸ hq))
            exact hcop_pt.mul_dvd_of_dvd_of_dvd (htd p (Finset.mem_insert_self p t))
              (ih (fun q hq => htp q (Finset.mem_insert_of_mem hq))
                (fun q hq => htd q (Finset.mem_insert_of_mem hq)))
        exact hdiv_all s hspr fun p hp => (Finset.mem_filter.mp (hs hp)).2
      · rintro ⟨hs, hd⟩ p hp
        exact Finset.mem_filter.mpr ⟨hs hp, (Finset.dvd_prod_of_mem _ hp).trans hd⟩
    rw [hset]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    have hspr : ∀ p ∈ s, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hs' hp)).2.1
    rw [uFun_prod_of_subset hspr, Nat.cast_prod, Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by ring
  set S := n.primeFactors.filter (fun p => 5 ≤ p)
  have hsub_S : (Pz z N).filter (fun p => p ∣ n) ⊆ S := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have h2 := (Finset.mem_filter.mp h1.1).2
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h2.1, h1.2, by omega⟩, h2.2.1⟩
  have hprod_le : ∏ p ∈ (Pz z N).filter (fun p => p ∣ n), (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 3)) ≤
      Real.exp (12 * Real.sqrt (Real.log (n : ℝ)) + 12) := by
    have hS_le : ∏ p ∈ (Pz z N).filter (fun p => p ∣ n), (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 3)) ≤
        ∏ p ∈ S, Real.exp (3 / Real.sqrt (p : ℝ)) := by
      calc _ ≤ ∏ p ∈ S, (1 + Real.sqrt (p : ℝ) / ((p : ℝ) - 3)) :=
            Finset.prod_le_prod_of_subset_of_one_le₀ hsub_S
              (fun p hp => by
                have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (hsub_S hp)).2
                have : 0 < (p : ℝ) - 3 := by linarith
                positivity)
              (fun p hp _ => by
                have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
                have : 0 < (p : ℝ) - 3 := by linarith
                linarith [show 0 ≤ Real.sqrt (p : ℝ) / ((p : ℝ) - 3) by positivity])
        _ ≤ ∏ p ∈ S, Real.exp (3 / Real.sqrt (p : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun p hp => by
              have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
              have : 0 < (p : ℝ) - 3 := by linarith
              positivity) fun p hp => ?_
            have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
            have hsq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt (by linarith)
            have hsq0 : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by linarith)
            have hle : Real.sqrt (p : ℝ) / ((p : ℝ) - 3) ≤ 3 / Real.sqrt (p : ℝ) := by
              rw [div_le_div_iff₀ (by linarith) hsq0, hsq]; linarith
            linarith [Real.add_one_le_exp (3 / Real.sqrt (p : ℝ))]
    rw [← Real.exp_sum] at hS_le
    refine le_trans hS_le (Real.exp_le_exp.mpr ?_)
    set T : ℝ := max 1 (Real.log (n : ℝ))
    have hT1 : 1 ≤ T := le_max_left _ _
    have hT0 : 0 < T := by linarith
    have hsqT_le : Real.sqrt T ≤ Real.sqrt (Real.log (n : ℝ)) + 1 := by
      have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
      have hle : T ≤ Real.log (n : ℝ) + 1 := max_le (by linarith) (by linarith)
      have hsq : Real.sqrt (Real.log (n : ℝ) + 1) ≤ Real.sqrt (Real.log (n : ℝ)) + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        have := Real.mul_self_sqrt hlog0
        nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))]
      exact le_trans (Real.sqrt_le_sqrt hle) hsq
    set S1 := S.filter (fun p : ℕ => (p : ℝ) ≤ T)
    set S2 := S.filter (fun p : ℕ => T < (p : ℝ))
    have hsplit : ∑ p ∈ S, 3 / Real.sqrt (p : ℝ) =
        (∑ p ∈ S1, 3 / Real.sqrt (p : ℝ)) + (∑ p ∈ S2, 3 / Real.sqrt (p : ℝ)) := by
      have hnot : S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ T) = S2 := by
        ext p; simp only [S2, Finset.mem_filter, not_le]
      rw [← hnot, Finset.sum_filter_add_sum_filter_not]
    have hS1 : ∑ p ∈ S1, 3 / Real.sqrt (p : ℝ) ≤ 6 * Real.sqrt T := by
      have hsub1 : S1 ⊆ Finset.Icc 1 ⌊T⌋₊ := by
        intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h5 := (Finset.mem_filter.mp h1.1).2
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor h1.2⟩
      calc ∑ p ∈ S1, 3 / Real.sqrt (p : ℝ)
          = 3 * ∑ p ∈ S1, (1 : ℝ) / Real.sqrt (p : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ 3 * ∑ m ∈ Finset.Icc 1 ⌊T⌋₊, (1 : ℝ) / Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity) (by norm_num)
        _ ≤ 3 * (2 * Real.sqrt (⌊T⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le ⌊T⌋₊) (by norm_num)
        _ ≤ 3 * (2 * Real.sqrt T) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hT0.le)) (by norm_num)) (by norm_num)
        _ = 6 * Real.sqrt T := by ring
    have hS2 : ∑ p ∈ S2, 3 / Real.sqrt (p : ℝ) ≤ 6 * Real.sqrt T := by
      have hcard : (S2.card : ℝ) ≤ 2 * T := by
        have h2pow : 2 ^ S2.card ≤ n := by
          have hsub_pf : S2 ⊆ n.primeFactors := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
          calc 2 ^ S2.card = ∏ _p ∈ S2, 2 := (Finset.prod_const _).symm
            _ ≤ ∏ p ∈ S2, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (hsub_pf hp)).two_le
            _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod_of_subset_of_one_le hsub_pf
                fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le
            _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
        have h2R : (2 : ℝ) ^ S2.card ≤ (n : ℝ) := by exact_mod_cast h2pow
        have hlog := Real.log_le_log (by positivity) h2R
        rw [Real.log_pow] at hlog
        have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
            have he1 : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
            nlinarith only [hsq, he1, Real.exp_pos (1 / 2 : ℝ)]
          exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
        have hlog_le_T : Real.log (n : ℝ) ≤ T := le_max_right _ _
        nlinarith only [hlog, hl2, hlog_le_T, show (0 : ℝ) ≤ (S2.card : ℝ) from Nat.cast_nonneg _]
      calc ∑ p ∈ S2, 3 / Real.sqrt (p : ℝ)
          ≤ ∑ _p ∈ S2, (3 / Real.sqrt T) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hgt : T < (p : ℝ) := (Finset.mem_filter.mp hp).2
            exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hT0) (Real.sqrt_le_sqrt hgt.le)
        _ = (S2.card : ℝ) * (3 / Real.sqrt T) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * T) * (3 / Real.sqrt T) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 6 * Real.sqrt T := by
            have hsq0 : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT0).ne'
            have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT0.le
            field_simp [hsq0]; linarith
    rw [hsplit]; linarith
  calc ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n ∧ L < (d : ℝ)), uFun d
      ≤ L ^ (-1 / 2 : ℝ) * Real.exp (12 * Real.sqrt (Real.log (n : ℝ)) + 12) :=
        le_trans hrank (by rw [hprod_eq]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity))
    _ = Real.exp (12 * Real.sqrt (Real.log (n : ℝ)) + 12) * L ^ (-1 / 2 : ℝ) := by ring

set_option maxHeartbeats 1600000 in
-- Lemma 10.3: average of S_a(N) over D_Q and average of E_z^2 V_{a,b}(z) over a ≠ b ∈ D_Q.
theorem lemma_10_3 {k : ℕ} (hk : 7 ≤ k) {D γ B : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (hγk : γ < ((k : ℝ) - 6) / 4 - D) (hB : B1Dyadic k D γ ≤ B)
    {N : ℤ} (hN : N ≠ 0) (hNe : Even N) :
    ∃ C : ℝ, 0 < C ∧ ∃ Q₀ : ℝ, 100 ≤ Q₀ ∧ ∀ Q : ℝ, Q₀ ≤ Q →
      let x := xQ k B Q
      let L := Real.log x
      let z := Real.exp (L ^ zetaPar k D γ)
      |(1 / ((dset k B Q).card : ℝ)) * (∑ a ∈ dset k B Q, Sa N a) - Ser N| ≤ C * L ^ (-1 / 3 : ℝ) ∧
      |(1 / ((dset k B Q).card : ℝ) ^ 2) *
          (∑ a ∈ dset k B Q, ∑ b ∈ dset k B Q,
            if a ≠ b then (EzM z N.natAbs) ^ 2 * Vab z N a b else 0) - (Ser N) ^ 2| ≤
        C * L ^ (-1 / 3 : ℝ) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hB36 : 36 ≤ B := le_trans (B1Dyadic_ge_36 k D γ) hB
  have hB2 : 2 ≤ B := by linarith
  have hP := paramHypS_dyadic hk hD hγ hγk
  set ζ := zetaPar k D γ
  have hζ0 : 0 < ζ := lt_trans hP.1 hP.2.2.1
  have hS_pos : 0 < Ser N := Ser_pos N
  obtain ⟨Cgrh, hCgrh, hAP⟩ := weighted_primeAP_Ioc_grh
  obtain ⟨Ydy, _, hdy⟩ := pi_dyadic_bounds
  have ev_setup := eventually_largeQProps hk hD hγ hγk hB hN
  set Mc : ℝ := (7 : ℝ) ^ k * B + 4 * (k : ℝ) + 4
  have hMc_pos : 0 < Mc := by positivity
  -- Auxiliary eventual bounds for Q
  have ev_aux : ∀ᶠ Q : ℝ in atTop,
      max (16 * (k : ℝ) + 12) (max Ydy 1000) ≤ wi B Q 0 ∧
      Real.log (wi B Q 0) ≤ 2 * B * Real.log (Real.log (xQ k B Q)) ∧
      12 * Real.sqrt (2 * Mc * Real.log (Real.log (xQ k B Q))) + 12 ≤
        (1 / 6 : ℝ) * Real.log (Real.log (xQ k B Q)) ∧
      (Cgrh * Real.sqrt (2 * wi B Q 0) * (Real.log (12 * Real.log (xQ k B Q) * wi B Q 0)) ^ 2 /
          Real.log (⌊wi B Q 0⌋₊ : ℝ) + 1) / ((1 / 2 : ℝ) * wi B Q 0 / Real.log (wi B Q 0)) ≤
        (Real.log (xQ k B Q)) ^ (-2 : ℝ) ∧
      (2 : ℝ) ^ k * a0 k B Q ≤ (Real.log (xQ k B Q)) ^ (2 * Mc) ∧
      (N.natAbs : ℝ) + 4 ≤ Real.exp ((Real.log (xQ k B Q)) ^ ζ) := by
    have ht_L : Tendsto (fun Q : ℝ => Real.log (xQ k B Q)) atTop atTop :=
      tendsto_atTop_mono' atTop (ev_setup.mono fun Q hL => hL.L_ge) Real.tendsto_log_atTop
    have ht_w0 : Tendsto (fun Q : ℝ => wi B Q 0) atTop atTop :=
      tendsto_atTop_mono' atTop (ev_setup.mono fun Q hL => hL.wi0_gt.le)
        (ht_L.const_mul_atTop (by norm_num : (0 : ℝ) < 6))
    have e1 : ∀ᶠ Q : ℝ in atTop, max (16 * (k : ℝ) + 12) (max Ydy 1000) ≤ wi B Q 0 :=
      ht_w0.eventually (eventually_ge_atTop _)
    have e2 : ∀ᶠ Q : ℝ in atTop,
        12 * Real.sqrt (2 * Mc * Real.log (Real.log (xQ k B Q))) + 12 ≤
          (1 / 6 : ℝ) * Real.log (Real.log (xQ k B Q)) := by
      have ho := (isLittleO_log_rpow_rpow_atTop 0 (by norm_num : (0 : ℝ) < 1 / 2)).bound
        (show (0 : ℝ) < 1 / (144 * Real.sqrt (2 * Mc) + 1) by positivity)
      filter_upwards [(Real.tendsto_log_atTop.comp ht_L).eventually ho,
        (Real.tendsto_log_atTop.comp ht_L).eventually (eventually_ge_atTop (200 : ℝ))] with Q hho h200
      dsimp only [Function.comp_apply] at hho h200
      set u := Real.log (Real.log (xQ k B Q))
      have hu0 : 0 < u := by linarith
      simp only [Real.norm_eq_abs, Real.rpow_zero, abs_one,
        abs_of_nonneg (Real.rpow_nonneg hu0.le (1 / 2 : ℝ))] at hho
      have hho' : Real.sqrt u ≤ 1 / (144 * Real.sqrt (2 * Mc) + 1) * u := by
        have hmul := mul_le_mul_of_nonneg_left hho (Real.rpow_nonneg hu0.le (1 / 2 : ℝ))
        have hsplit : u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) = u := by
          rw [← Real.rpow_add hu0]; norm_num
        rw [Real.sqrt_eq_rpow]
        calc u ^ (1 / 2 : ℝ) = u ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
          _ ≤ u ^ (1 / 2 : ℝ) * (1 / (144 * Real.sqrt (2 * Mc) + 1) * u ^ (1 / 2 : ℝ)) := hmul
          _ = 1 / (144 * Real.sqrt (2 * Mc) + 1) * (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by ring
          _ = 1 / (144 * Real.sqrt (2 * Mc) + 1) * u := by rw [hsplit]
      have hsq : Real.sqrt (2 * Mc * u) = Real.sqrt (2 * Mc) * Real.sqrt u := Real.sqrt_mul (by positivity) u
      rw [hsq]
      have hpos : 0 < 12 * Real.sqrt (2 * Mc) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hho' hpos.le
      have hle : 12 * Real.sqrt (2 * Mc) * (1 / (144 * Real.sqrt (2 * Mc) + 1) * u) ≤ (1 / 12 : ℝ) * u := by
        have h1 : 12 * Real.sqrt (2 * Mc) / (144 * Real.sqrt (2 * Mc) + 1) ≤ 1 / 12 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc _ = (12 * Real.sqrt (2 * Mc) / (144 * Real.sqrt (2 * Mc) + 1)) * u := by ring
          _ ≤ (1 / 12 : ℝ) * u := mul_le_mul_of_nonneg_right h1 hu0.le
      linarith
    have e3 : ∀ᶠ Q : ℝ in atTop,
        (Cgrh * Real.sqrt (2 * wi B Q 0) * (Real.log (12 * Real.log (xQ k B Q) * wi B Q 0)) ^ 2 /
            Real.log (⌊wi B Q 0⌋₊ : ℝ) + 1) / ((1 / 2 : ℝ) * wi B Q 0 / Real.log (wi B Q 0)) ≤
          (Real.log (xQ k B Q)) ^ (-2 : ℝ) := by
      -- Since wi B Q 0 = 2 * (log Q)^B ≥ 2 * (L/2)^36, numerator / denom ≪ L^(-16) ≤ L^(-2)
      have ho := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show (0 : ℝ) < 1 / (1000 * (Cgrh + 1) * (2 * B + 4) ^ 4) by positivity)
      filter_upwards [ev_setup, e1, ht_L.eventually ho, ht_L.eventually (eventually_ge_atTop (100 : ℝ)),
        (Real.tendsto_log_atTop.comp ht_L).eventually (eventually_ge_atTop (1 : ℝ))]
        with Q hL he1 hho hL100 hlogL1
      dsimp only [Function.comp_apply] at hlogL1
      set L := Real.log (xQ k B Q)
      set w0 := wi B Q 0
      have hL0 : 0 < L := by linarith
      have hw0_1000 : 1000 ≤ w0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) he1
      have hw0_pos : 0 < w0 := by linarith
      have hw0_ge_L36 : L ^ (18 : ℝ) ≤ w0 := by
        have hLQ_ge : L / 2 ≤ Real.log Q := by linarith [hL.L_le]
        have hLQ_pow : (Real.log Q) ^ (36 : ℝ) ≤ (Real.log Q) ^ B :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [hL.logQ_ge]) hB36
        have h1 : (L / 2) ^ (36 : ℝ) ≤ (Real.log Q) ^ (36 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hLQ_ge (by norm_num)
        have h2 : L ^ (18 : ℝ) ≤ (L / 2) ^ (36 : ℝ) := by
          have hL4 : 4 ≤ L := by linarith
          have hL2 : L ≤ (L / 2) ^ 2 := by nlinarith only [hL100]
          calc L ^ (18 : ℝ) ≤ ((L / 2) ^ 2) ^ (18 : ℝ) := Real.rpow_le_rpow hL0.le hL2 (by norm_num)
            _ = (L / 2) ^ (36 : ℝ) := by rw [show (L / 2) ^ 2 = (L / 2) ^ (2 : ℝ) by norm_cast,
                ← Real.rpow_mul (by positivity)]; norm_num
        dsimp only [w0]; unfold wi; simp only [pow_zero, one_mul]
        have hLQ_pos : 0 < Real.log Q := by linarith [hL.logQ_ge]
        nlinarith only [h1, h2, hLQ_pow, show 0 < (Real.log Q) ^ B by positivity]
      have hlogw0_pos : 4 ≤ Real.log w0 := by
        have : Real.exp 4 ≤ 1000 := by
          have h1 : Real.exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
          have h2le : Real.exp 2 ≤ 8 := by rw [h2]; nlinarith only [h1, Real.exp_pos 1]
          rw [h4]; nlinarith only [h2le, Real.exp_pos 2]
        exact (Real.le_log_iff_exp_le hw0_pos).mpr (by linarith)
      have hlogw0_le : Real.log w0 ≤ 2 * B * Real.log L := by
        dsimp only [w0]; unfold wi; simp only [pow_zero, one_mul]
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by linarith [hL.logQ_ge]) _).ne',
          Real.log_rpow (by linarith [hL.logQ_ge])]
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        have hll : Real.log (Real.log Q) ≤ Real.log L :=
          Real.log_le_log (by linarith [hL.logQ_ge]) hL.L_ge
        nlinarith only [hl2, hll, hL.loglogQ_ge, hB36]
      have hlogfl : Real.log w0 / 2 ≤ Real.log (⌊w0⌋₊ : ℝ) := by
        have hw2 : w0 / 2 ≤ (⌊w0⌋₊ : ℝ) := by have := Nat.lt_floor_add_one w0; linarith
        have h1 : Real.log (w0 / 2) ≤ Real.log (⌊w0⌋₊ : ℝ) := Real.log_le_log (by linarith) hw2
        rw [Real.log_div hw0_pos.ne' (by norm_num)] at h1
        have hl2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
        linarith
      have hlog12 : Real.log (12 * L * w0) ≤ (2 * B + 4) * Real.log L := by
        rw [Real.log_mul (by positivity) hw0_pos.ne', Real.log_mul (by norm_num) hL0.ne']
        have h12 : Real.log 12 ≤ 3 * Real.log L := by
          have h1 : (12 : ℝ) ≤ L := by linarith
          have h2 := Real.log_le_log (by norm_num) h1
          have h3 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
          linarith
        linarith
      have hsq2 : Real.sqrt (2 * w0) ≤ 2 * Real.sqrt w0 := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith only [this, Real.sqrt_nonneg w0]
      have hnum_le : Cgrh * Real.sqrt (2 * w0) * (Real.log (12 * L * w0)) ^ 2 / Real.log (⌊w0⌋₊ : ℝ) + 1 ≤
          (4 * Cgrh + 1) * Real.sqrt w0 * ((2 * B + 4) * Real.log L) ^ 2 := by
        have hlog12_nn : 0 ≤ Real.log (12 * L * w0) := Real.log_nonneg (by nlinarith)
        have hlog12_sq : (Real.log (12 * L * w0)) ^ 2 ≤ ((2 * B + 4) * Real.log L) ^ 2 :=
          pow_le_pow_left₀ hlog12_nn hlog12 2
        have hfl1 : 1 ≤ Real.log (⌊w0⌋₊ : ℝ) := by linarith
        have ht1 : Cgrh * Real.sqrt (2 * w0) * (Real.log (12 * L * w0)) ^ 2 / Real.log (⌊w0⌋₊ : ℝ) ≤
            2 * Cgrh * Real.sqrt w0 * ((2 * B + 4) * Real.log L) ^ 2 := by
          calc _ ≤ Cgrh * Real.sqrt (2 * w0) * (Real.log (12 * L * w0)) ^ 2 / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one hfl1
            _ = Cgrh * Real.sqrt (2 * w0) * (Real.log (12 * L * w0)) ^ 2 := div_one _
            _ ≤ Cgrh * (2 * Real.sqrt w0) * ((2 * B + 4) * Real.log L) ^ 2 := by gcongr
            _ = 2 * Cgrh * Real.sqrt w0 * ((2 * B + 4) * Real.log L) ^ 2 := by ring
        have h1_le : (1 : ℝ) ≤ Real.sqrt w0 * ((2 * B + 4) * Real.log L) ^ 2 := by
          have hs1 : 1 ≤ Real.sqrt w0 := by rw [Real.le_sqrt (by norm_num) hw0_pos.le]; linarith
          have hl1 : 1 ≤ (2 * B + 4) * Real.log L := by
            nlinarith only [hlogL1, hB36]
          have hsq_l : 1 ≤ ((2 * B + 4) * Real.log L) ^ 2 := one_le_pow₀ hl1
          nlinarith only [hs1, hsq_l]
        have hnn : 0 ≤ Cgrh * Real.sqrt w0 * ((2 * B + 4) * Real.log L) ^ 2 := by positivity
        linarith
      have hdiv_simp : ((4 * Cgrh + 1) * Real.sqrt w0 * ((2 * B + 4) * Real.log L) ^ 2) /
            ((1 / 2 : ℝ) * w0 / Real.log w0) =
          2 * (4 * Cgrh + 1) * ((2 * B + 4) * Real.log L) ^ 2 * Real.log w0 / Real.sqrt w0 := by
        have hsq : Real.sqrt w0 ^ 2 = w0 := Real.sq_sqrt hw0_pos.le
        have hsne : Real.sqrt w0 ≠ 0 := (Real.sqrt_pos.mpr hw0_pos).ne'
        have hlne : Real.log w0 ≠ 0 := by linarith
        field_simp [hsne, hlne]; rw [hsq]
      have hsq_w0_ge : L ^ (9 : ℝ) ≤ Real.sqrt w0 := by
        rw [Real.sqrt_eq_rpow]
        calc L ^ (9 : ℝ) = (L ^ (18 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hL0.le]; norm_num
          _ ≤ w0 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hw0_ge_L36 (by norm_num)
      simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith : 1 ≤ L)) _),
        abs_of_nonneg (Real.rpow_nonneg hL0.le _)] at hho
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast] at hho
      have hL14_le : L ^ (1 / 4 : ℝ) ≤ L ^ (7 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hlog3_le4 : (Real.log L) ^ 3 ≤ (Real.log L) ^ 4 := by
        have h0 : 0 ≤ (Real.log L) ^ 3 := by positivity
        nlinarith only [h0, hlogL1]
      have htop_le : 2 * (4 * Cgrh + 1) * ((2 * B + 4) * Real.log L) ^ 2 * Real.log w0 ≤ L ^ (7 : ℝ) := by
        have hlw : Real.log w0 ≤ (2 * B + 4) * Real.log L := by nlinarith only [hlogw0_le, hlogL1]
        have hpos : 0 < 1000 * (Cgrh + 1) * (2 * B + 4) ^ 4 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hho hpos.le
        have hsimp : 1000 * (Cgrh + 1) * (2 * B + 4) ^ 4 *
            (1 / (1000 * (Cgrh + 1) * (2 * B + 4) ^ 4) * L ^ (1 / 4 : ℝ)) = L ^ (1 / 4 : ℝ) := by
          field_simp [hpos.ne']
        have h2B : (1 : ℝ) ≤ 2 * B + 4 := by linarith
        have hpow34 : (2 * B + 4) ^ 3 ≤ (2 * B + 4) ^ 4 := by
          have h30 : 0 ≤ (2 * B + 4) ^ 3 := by positivity
          nlinarith only [h30, h2B]
        calc 2 * (4 * Cgrh + 1) * ((2 * B + 4) * Real.log L) ^ 2 * Real.log w0
            ≤ 2 * (4 * Cgrh + 1) * ((2 * B + 4) * Real.log L) ^ 2 * ((2 * B + 4) * Real.log L) := by gcongr
          _ = 2 * (4 * Cgrh + 1) * (2 * B + 4) ^ 3 * (Real.log L) ^ 3 := by ring
          _ ≤ 1000 * (Cgrh + 1) * (2 * B + 4) ^ 4 * (Real.log L) ^ 4 := by
              have hC_le : 2 * (4 * Cgrh + 1) ≤ 1000 * (Cgrh + 1) := by linarith
              gcongr
          _ ≤ L ^ (1 / 4 : ℝ) := by linarith
          _ ≤ L ^ (7 : ℝ) := hL14_le
      calc (Cgrh * Real.sqrt (2 * w0) * (Real.log (12 * L * w0)) ^ 2 / Real.log (⌊w0⌋₊ : ℝ) + 1) /
              ((1 / 2 : ℝ) * w0 / Real.log w0)
          ≤ ((4 * Cgrh + 1) * Real.sqrt w0 * ((2 * B + 4) * Real.log L) ^ 2) /
              ((1 / 2 : ℝ) * w0 / Real.log w0) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = 2 * (4 * Cgrh + 1) * ((2 * B + 4) * Real.log L) ^ 2 * Real.log w0 / Real.sqrt w0 := hdiv_simp
        _ ≤ L ^ (7 : ℝ) / L ^ (9 : ℝ) :=
            div_le_div₀ (by positivity) htop_le (Real.rpow_pos_of_pos hL0 _) hsq_w0_ge
        _ = L ^ (-2 : ℝ) := by rw [← Real.rpow_sub hL0]; norm_num
    filter_upwards [ev_setup, e1, e2, e3] with Q hL h1 h2 h3
    set L := Real.log (xQ k B Q)
    have hL0 : 0 < L := by linarith [hL.L_ge, hL.logQ_ge]
    have hLQ0 : 0 < Real.log Q := by linarith [hL.logQ_ge]
    have hlogw0_le : Real.log (wi B Q 0) ≤ 2 * B * Real.log L := by
      unfold wi; simp only [pow_zero, one_mul]
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hLQ0 _).ne', Real.log_rpow hLQ0]
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have hll : Real.log (Real.log Q) ≤ Real.log L := Real.log_le_log hLQ0 hL.L_ge
      nlinarith only [hl2, hll, hL.loglogQ_ge, hB36]
    have h2ka0 : (2 : ℝ) ^ k * a0 k B Q ≤ L ^ (2 * Mc) := by
      unfold a0
      have h4k : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)) =
          (4 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) := by
        rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
      rw [h4k]
      have h4L : (4 : ℝ) ^ k ≤ L ^ Mc := by
        have h1 : (k : ℝ) ≤ Mc := by
          dsimp only [Mc]; have : 0 ≤ (7 : ℝ) ^ k * B := by positivity
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
        calc (4 : ℝ) ^ k ≤ L ^ (k : ℝ) := by
              rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by norm_num) (by linarith [hL.L_ge, hL.logQ_ge]) k
          _ ≤ L ^ Mc := Real.rpow_le_rpow_of_exponent_le (by linarith [hL.L_ge, hL.logQ_ge]) h1
      have hpow : (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) ≤ L ^ Mc := by
        have h1 : ((7 : ℝ) ^ k - 1) * B / 6 ≤ Mc := by
          dsimp only [Mc]; have : 0 ≤ (7 : ℝ) ^ k * B := by positivity
          have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
        calc (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)
            ≤ L ^ (((7 : ℝ) ^ k - 1) * B / 6) := Real.rpow_le_rpow hLQ0.le hL.L_ge (by
              have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
          _ ≤ L ^ Mc := Real.rpow_le_rpow_of_exponent_le (by linarith [hL.L_ge, hL.logQ_ge]) h1
      calc (4 : ℝ) ^ k * (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6)
          ≤ L ^ Mc * L ^ Mc := mul_le_mul h4L hpow (by positivity) (by positivity)
        _ = L ^ (2 * Mc) := by rw [← Real.rpow_add hL0]; congr 1; ring
    have hNz : (N.natAbs : ℝ) + 4 ≤ Real.exp (L ^ ζ) := by
      have ha0_ge1 : 1 ≤ a0 k B Q := by
        unfold a0
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (Real.log Q) ^ (((7 : ℝ) ^ k - 1) * B / 6) :=
          Real.one_le_rpow (by linarith [hL.logQ_ge]) (by
            have : (1 : ℝ) ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num); positivity)
        nlinarith only [h1, h2]
      have h2k : (128 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have hN1 : (1 : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hN
      have h128a : (128 : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q := by nlinarith only [h2k, ha0_ge1]
      have hN_le_ab : (N.natAbs : ℝ) + 4 ≤ (2 : ℝ) ^ k * a0 k B Q * (N.natAbs : ℝ) := by
        nlinarith only [h128a, hN1]
      have hz_gt : (2 : ℝ) ^ k * a0 k B Q * (N.natAbs : ℝ) < Real.exp ((Real.log (xQ k B Q)) ^ ζ) :=
        hL.abN_lt_z
      linarith
    exact ⟨h1, hlogw0_le, h2, h3, h2ka0, hNz⟩
  obtain ⟨Q1, hQ1⟩ := eventually_atTop.mp (ev_setup.and ev_aux)
  set Ctot : ℝ := max (2 * (k : ℝ) * Ser N + 1)
    ((Ser N) ^ 2 * ((Real.exp 16 + 4) + 3 * (k : ℝ) * (Real.exp 16 + 5)) + 1)
  refine ⟨Ctot, by positivity, max 100 Q1, le_max_left _ _, fun Q hQ => ?_⟩
  have ⟨hL, ⟨hw0_big, hlogw0_le, hrank_exp, hgrh_bd, h2ka0, hNz⟩⟩ :=
    hQ1 Q (le_trans (le_max_right _ _) hQ)
  intro x L z
  have hQ0 : 0 < Q := by linarith [hL.Q_ge]
  have hL4 : 4 ≤ L := by linarith [hL.L_ge, hL.logQ_ge]
  have hL0 : 0 < L := by linarith
  have hw0_16k : 16 * (k : ℝ) + 12 ≤ wi B Q 0 := le_trans (le_max_left _ _) hw0_big
  have hw0_Ydy : Ydy ≤ wi B Q 0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw0_big
  have hw0_1000 : 1000 ≤ wi B Q 0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw0_big
  have hw0_pos : 0 < wi B Q 0 := by linarith
  have hd_pos : 0 < ((dset k B Q).card : ℝ) := by
    have h1 := hL.dset_lo
    have ha0_pos : 0 < a0 k B Q := by
      unfold a0
      have : 0 < Real.log Q := by linarith [hL.logQ_ge]
      positivity
    have hll_pos : 0 < Real.log L := by linarith [hL.logL_lo, hL.loglogQ_ge]
    have hpos : 0 < (1 / (4 * (7 : ℝ) ^ k * B) ^ k) * a0 k B Q / (Real.log L) ^ k := by positivity
    linarith
  have hL_13 : (1 : ℝ) / L ≤ L ^ (-1 / 3 : ℝ) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  constructor
  · -- Part 1: average of Sa N a
    have hSa_each : ∀ a ∈ dset k B Q, |Sa N a - Ser N| ≤ (2 * (k : ℝ) * Ser N) * L ^ (-1 / 3 : ℝ) := by
      intro a ha
      have ⟨hge, hle⟩ := Sa_close_Ser hk1 hB2 (by linarith [hL.Q_ge]) N ha (by linarith)
      rw [abs_of_nonneg hge]
      have hw : 8 * (k : ℝ) / wi B Q 0 ≤ 2 * (k : ℝ) * (1 / L) := by
        have hwL : 6 * L < wi B Q 0 := hL.wi0_gt
        rw [mul_one_div, div_le_div_iff₀ hw0_pos hL0]
        nlinarith only [hwL, hL0, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      calc Sa N a - Ser N ≤ (8 * (k : ℝ) / wi B Q 0) * Ser N := hle
        _ ≤ (2 * (k : ℝ) * (1 / L)) * Ser N := mul_le_mul_of_nonneg_right hw hS_pos.le
        _ = (2 * (k : ℝ) * Ser N) * (1 / L) := by ring
        _ ≤ (2 * (k : ℝ) * Ser N) * L ^ (-1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hL_13 (by positivity)
    have hrew : (1 / ((dset k B Q).card : ℝ)) * (∑ a ∈ dset k B Q, Sa N a) - Ser N =
        (1 / ((dset k B Q).card : ℝ)) * ∑ a ∈ dset k B Q, (Sa N a - Ser N) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp [hd_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((dset k B Q).card : ℝ))]
    calc _ ≤ (1 / ((dset k B Q).card : ℝ)) * ∑ a ∈ dset k B Q, |Sa N a - Ser N| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / ((dset k B Q).card : ℝ)) *
            ∑ _a ∈ dset k B Q, ((2 * (k : ℝ) * Ser N) * L ^ (-1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hSa_each) (by positivity)
      _ = (2 * (k : ℝ) * Ser N) * L ^ (-1 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hd_pos.ne']
      _ ≤ Ctot * L ^ (-1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) (by positivity)
  · -- Part 2: average of EzM^2 * Vab over a ≠ b ∈ dset k B Q
    have hz4 : 4 ≤ z := by linarith [show (0 : ℝ) ≤ (N.natAbs : ℝ) from Nat.cast_nonneg _]
    have hVaEz : VaZ z N 1 * EzM z N.natAbs = Ser N := by
      have h1 := VaZ_mul_EzM z (by linarith) N hN hNe 1 one_ne_zero (Nat.coprime_one_left _) (by
        intro p hp; rw [one_mul] at hp
        have hle : (p : ℝ) ≤ (N.natAbs : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Nat.dvd_of_mem_primeFactors hp)
        linarith)
      have hSa1 : Sa N 1 = Ser N := by unfold Sa; simp
      rwa [hSa1] at h1
    -- Split average of Fz z N |a - b| into small d ≤ L and large d > L
    set D := dset k B Q
    set Dlow := (Gz z N).divisors.filter (fun d : ℕ => (d : ℝ) ≤ L)
    set Dhigh := (Gz z N).divisors.filter (fun d : ℕ => L < (d : ℝ))
    have hFz_split : ∀ n : ℕ,
        Fz z N n =
          (if tN N ∣ n then ((tN N).totient : ℝ) else 0) * cz z N * (∑ d ∈ Dlow, if d ∣ n then uFun d else 0) +
          (if tN N ∣ n then ((tN N).totient : ℝ) else 0) * cz z N *
            (∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n ∧ L < (d : ℝ)), uFun d) := by
      intro n
      rw [Fz_eq_sum_divisors]
      have hpart : ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n), uFun d =
          (∑ d ∈ Dlow, if d ∣ n then uFun d else 0) +
          (∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n ∧ L < (d : ℝ)), uFun d) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : d ∣ n <;> by_cases hle : (d : ℝ) ≤ L
        · have hng : ¬ L < (d : ℝ) := not_lt.mpr hle
          simp [hd, hle, hng]
        · have hgt : L < (d : ℝ) := lt_of_not_ge hle
          simp [hd, hle, hgt]
        · simp [hd, hle]
        · simp [hd, hle]
      rw [hpart]; ring
    -- Bound the large-d part pointwise for all a ≠ b ∈ D
    have hhigh_pt : ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
        (if tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs then ((tN N).totient : ℝ) else 0) * cz z N *
          (∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ ((a : ℤ) - (b : ℤ)).natAbs ∧ L < (d : ℝ)), uFun d) ≤
        2 * L ^ (-1 / 3 : ℝ) := by
      intro a ha b hb hab
      set n := ((a : ℤ) - (b : ℤ)).natAbs
      have hn1 : 1 ≤ n := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hab))
      have ha_hi := (dq_bounds hk1 (by linarith [hL.Q_ge]) ((mem_dset_iff hk1 (by linarith [hL.Q_ge])).mp ha)).2
      have hb_hi := (dq_bounds hk1 (by linarith [hL.Q_ge]) ((mem_dset_iff hk1 (by linarith [hL.Q_ge])).mp hb)).2
      have hn_le : (n : ℝ) ≤ L ^ (2 * Mc) := by
        have h1 : (n : ℝ) ≤ (2 : ℝ) ^ k * a0 k B Q := by
          have hcast : (n : ℝ) = |(a : ℝ) - (b : ℝ)| := by
            dsimp only [n]
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub,
              Int.cast_natCast, Int.cast_natCast]
          rw [hcast, abs_le]
          have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
          constructor <;> linarith
        exact le_trans h1 h2ka0
      have hlogn_le : Real.log (n : ℝ) ≤ 2 * Mc * Real.log L := by
        have h1 := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_le
        rwa [Real.log_rpow hL0] at h1
      have hexp_le : Real.exp (12 * Real.sqrt (Real.log (n : ℝ)) + 12) ≤ L ^ (1 / 6 : ℝ) := by
        rw [Real.rpow_def_of_pos hL0, mul_comm]
        apply Real.exp_le_exp.mpr
        have hsq := Real.sqrt_le_sqrt hlogn_le
        linarith
      have ht_le : (if tN N ∣ n then ((tN N).totient : ℝ) else 0) ≤ 2 := by
        unfold tN; split_ifs <;> norm_num [Nat.totient_prime Nat.prime_three]
      have hcz_le := cz_le_one z N
      have htd := tail_div_le z L (by linarith) N hn1
      have hL_comb : L ^ (1 / 6 : ℝ) * L ^ (-1 / 2 : ℝ) = L ^ (-1 / 3 : ℝ) := by
        rw [← Real.rpow_add hL0]; norm_num
      have htd_nn : 0 ≤ ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ n ∧ L < (d : ℝ)), uFun d :=
        Finset.sum_nonneg fun d hd => Finset.prod_nonneg fun p hp => by
          have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
          have hpm : p ∈ Pz z N := by
            rw [← primeFactors_Gz z N]
            exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
              unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
          have : 0 < (p : ℝ) - 3 := by linarith
          positivity
      calc _ ≤ 2 * 1 * (L ^ (1 / 6 : ℝ) * L ^ (-1 / 2 : ℝ)) := by
            have h1 : (if tN N ∣ n then ((tN N).totient : ℝ) else 0) * cz z N ≤ 2 * 1 :=
              mul_le_mul ht_le hcz_le (cz_pos z N).le (by norm_num)
            have h2 := le_trans htd (mul_le_mul_of_nonneg_right hexp_le (by positivity))
            exact mul_le_mul h1 h2 htd_nn (by norm_num)
        _ = 2 * L ^ (-1 / 3 : ℝ) := by rw [hL_comb]; ring
    -- Evaluate the small-d average via dset_eq_image_mul and weighted_primeAP_Ioc_grh
    set avg_low : ℝ := (1 / (D.card : ℝ) ^ 2) *
      ∑ a ∈ D, ∑ b ∈ D,
        if a ≠ b then
          (if tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs then ((tN N).totient : ℝ) else 0) *
            cz z N * (∑ d ∈ Dlow, if d ∣ ((a : ℤ) - (b : ℤ)).natAbs then uFun d else 0)
        else 0
    have hlow_close : |avg_low - cz z N * ∑ d ∈ Dlow, uFun d / (d.totient : ℝ)| ≤ 2 * L ^ (-1 / 3 : ℝ) := by
      obtain ⟨hD_img, hD_inj⟩ := dset_eq_image_mul hk1 (B := B) (Q := Q) hB2 (by linarith [hL.Q_ge])
      set P0 := Pbox B Q 0
      set Dt := dtail k B Q
      have hD_card : (D.card : ℝ) = (P0.card : ℝ) * (Dt.card : ℝ) := by
        have h1 : D.card = P0.card * Dt.card := by
          dsimp only [D, P0, Dt]
          rw [hD_img, Finset.card_image_of_injOn hD_inj, Finset.card_product]
        exact_mod_cast h1
      have hP0_lo : (1 / 2 : ℝ) * wi B Q 0 / Real.log (wi B Q 0) ≤ (P0.card : ℝ) := (hdy (wi B Q 0) hw0_Ydy).1
      have hP0_pos : 0 < (P0.card : ℝ) := by
        have h1 : 0 < Real.log (wi B Q 0) := Real.log_pos (by linarith)
        have h2 : 0 < (1 / 2 : ℝ) * wi B Q 0 / Real.log (wi B Q 0) := by positivity
        linarith
      -- Rewrite avg_low as sum over d ∈ Dlow, then sum over b ∈ D, a' ∈ Dt, p₁ ∈ P0
      have hswap : avg_low = cz z N * ∑ d ∈ Dlow, uFun d *
          ((tN N).totient : ℝ) *
          ((1 / (D.card : ℝ) ^ 2) *
            ∑ b ∈ D, ∑ a' ∈ Dt,
              ∑ p₁ ∈ P0, if p₁ * a' ≠ b ∧ tN N * d ∣ ((p₁ * a' : ℕ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) := by
        have hsum_a : ∀ b ∈ D, ∀ d ∈ Dlow,
            ∑ a ∈ D, (if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) =
            ∑ a' ∈ Dt, ∑ p₁ ∈ P0,
              if p₁ * a' ≠ b ∧ tN N * d ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0 := by
          intro b _ d _
          dsimp only [D]
          rw [hD_img,
            Finset.sum_image (f := fun a : ℕ => if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0)
              (fun x hx y hy h => hD_inj hx hy h),
            Finset.sum_product_right]
        have hd_cop : ∀ d ∈ Dlow, Nat.Coprime (tN N) d := by
          intro d hd
          have hd_div := (Finset.mem_filter.mp hd).1
          unfold tN; split_ifs
          · exact Nat.coprime_one_left d
          · rw [Nat.prime_three.coprime_iff_not_dvd]
            intro h3d
            have h3G : 3 ∣ Gz z N := h3d.trans (Nat.dvd_of_mem_divisors hd_div)
            have h3_mem : 3 ∈ Pz z N := by
              rw [← primeFactors_Gz z N]
              exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3G, by
                unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
            have h5 := (Finset.mem_filter.mp h3_mem).2.2.1; omega
        have hstep : ∑ a ∈ D, ∑ b ∈ D,
            (if a ≠ b then
              (if tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs then ((tN N).totient : ℝ) else 0) *
                cz z N * (∑ d ∈ Dlow, if d ∣ ((a : ℤ) - (b : ℤ)).natAbs then uFun d else 0)
            else 0) =
            cz z N * ∑ d ∈ Dlow, uFun d * ((tN N).totient : ℝ) *
              ∑ b ∈ D, ∑ a ∈ D,
                if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0 := by
          have h1 : ∀ a ∈ D, ∀ b ∈ D,
              (if a ≠ b then
                (if tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs then ((tN N).totient : ℝ) else 0) *
                  cz z N * (∑ d ∈ Dlow, if d ∣ ((a : ℤ) - (b : ℤ)).natAbs then uFun d else 0)
              else 0) =
              ∑ d ∈ Dlow, cz z N * (uFun d * ((tN N).totient : ℝ)) *
                (if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) := by
            intro a _ b _
            rw [Finset.mul_sum]
            by_cases hab : a ≠ b
            · rw [if_pos hab]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hcop := hd_cop d hd
              have hm_iff : tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs ↔
                  tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs ∧ d ∣ ((a : ℤ) - (b : ℤ)).natAbs :=
                ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
                  fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
              by_cases ht : tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs <;> by_cases hdn : d ∣ ((a : ℤ) - (b : ℤ)).natAbs
              · rw [if_pos ht, if_pos hdn, if_pos ⟨hab, hm_iff.mpr ⟨ht, hdn⟩⟩]; ring
              · rw [if_pos ht, if_neg hdn, if_neg (fun h => hdn (hm_iff.mp h.2).2)]; ring
              · rw [if_neg ht, if_pos hdn, if_neg (fun h => ht (hm_iff.mp h.2).1)]; ring
              · rw [if_neg ht, if_neg hdn, if_neg (fun h => ht (hm_iff.mp h.2).1)]; ring
            · rw [if_neg hab]
              symm; refine Finset.sum_eq_zero fun d _ => ?_
              rw [if_neg (fun h => hab h.1), mul_zero]
          have h2 : ∑ a ∈ D, ∑ b ∈ D,
              ∑ d ∈ Dlow, cz z N * (uFun d * ((tN N).totient : ℝ)) *
                (if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) =
              cz z N * ∑ d ∈ Dlow, uFun d * ((tN N).totient : ℝ) *
                ∑ b ∈ D, ∑ a ∈ D,
                  if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            have hswap1 : ∀ b ∈ D, ∑ a ∈ D, ∑ d ∈ Dlow,
                cz z N * (uFun d * ((tN N).totient : ℝ)) *
                  (if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) =
                ∑ d ∈ Dlow, ∑ a ∈ D,
                  cz z N * (uFun d * ((tN N).totient : ℝ)) *
                    (if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) :=
              fun _ _ => Finset.sum_comm
            rw [Finset.sum_congr rfl hswap1, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [show cz z N * (uFun d * ((tN N).totient : ℝ) *
                  ∑ b ∈ D, ∑ a ∈ D,
                    if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) =
                (cz z N * (uFun d * ((tN N).totient : ℝ))) *
                  ∑ b ∈ D, ∑ a ∈ D,
                    if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0 by ring,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
          rw [← h2]
          exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h1 a ha b hb
        dsimp only [avg_low]
        rw [hstep, ← mul_assoc, mul_comm (1 / (D.card : ℝ) ^ 2), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun d hd => ?_
        have h3 : ∑ b ∈ D, ∑ a ∈ D, (if a ≠ b ∧ tN N * d ∣ ((a : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) =
            ∑ b ∈ D, ∑ a' ∈ Dt, ∑ p₁ ∈ P0,
              if p₁ * a' ≠ b ∧ tN N * d ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun b hb => hsum_a b hb d hd
        rw [h3]; ring
      -- For each d ∈ Dlow, b ∈ D, a' ∈ Dt, apply weighted_primeAP_Ioc_grh to P0
      have hinner_grh : ∀ d ∈ Dlow, ∀ b ∈ D, ∀ a' ∈ Dt,
          |(∑ p₁ ∈ P0, if p₁ * a' ≠ b ∧ tN N * d ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
            (P0.card : ℝ) / (((tN N * d).totient : ℕ) : ℝ)| ≤
          (P0.card : ℝ) * L ^ (-2 : ℝ) := by
        intro d hd b hb a' ha'
        have hd_div := (Finset.mem_filter.mp hd).1
        have hd_le : (d : ℝ) ≤ L := (Finset.mem_filter.mp hd).2
        have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd_div
        have ht1 : 1 ≤ tN N := by unfold tN; split_ifs <;> norm_num
        have ht3 : (tN N : ℝ) ≤ 3 := by unfold tN; split_ifs <;> norm_num
        set m := tN N * d
        have hm0 : 0 < m := by positivity
        have hm_le : (m : ℝ) ≤ 3 * L := by push_cast [m]; nlinarith only [ht3, hd_le, hL0]
        have hm_lt_w0 : (m : ℝ) < wi B Q 0 := by linarith [hL.wi0_gt]
        have hcop_b : Nat.Coprime b m := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hpb : p ∣ b := hpd.trans (Nat.gcd_dvd_left _ _)
          have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right _ _)
          have hb1 := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) hb).2.2.1
          have hgt := ((dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) hb).2.2.2 p
            (Nat.mem_primeFactors.mpr ⟨hp, hpb, by omega⟩)).1
          have hle : (p : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm0 hpm
          linarith
        have hcop_a' : Nat.Coprime a' m := by
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha'
          rw [Fintype.mem_piFinset] at hg
          refine Nat.Coprime.prod_left fun j _ => ?_
          have hgj := (mem_Pbox_iff (by linarith [hL.Q_ge])).mp (hg j)
          have hwi_mono : wi B Q 0 ≤ wi B Q ((j : ℕ) + 1) := by
            unfold wi
            have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ ((j : ℕ) + 1) := one_le_pow₀ (by norm_num)
            have h2 : (Real.log Q) ^ B ≤ (Real.log Q) ^ ((7 : ℝ) ^ ((j : ℕ) + 1) * B) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [hL.logQ_ge]) (by nlinarith only [h1, hB2])
            simp only [pow_zero, one_mul]; linarith
          have hmlt : m < g j := by exact_mod_cast lt_of_lt_of_le (lt_of_lt_of_le hm_lt_w0 hwi_mono) hgj.2.1.le
          exact (hgj.1.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hm0 hmlt)
        haveI : NeZero m := ⟨hm0.ne'⟩
        let ua' := ZMod.unitOfCoprime a' hcop_a'
        let u0 : ℕ := ((b : ZMod m) * (ua'⁻¹ : (ZMod m)ˣ)).val
        have hcop_u0 : Nat.Coprime u0 m := by
          rw [← ZMod.isUnit_iff_coprime]
          have h1 : (u0 : ZMod m) = (b : ZMod m) * (ua'⁻¹ : (ZMod m)ˣ) := ZMod.natCast_zmod_val _
          rw [h1]
          exact ((ZMod.isUnit_iff_coprime b m).mpr hcop_b).mul (Units.isUnit ua'⁻¹)
        have hdvd_iff : ∀ p₁ : ℕ, m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs ↔ p₁ % m = u0 % m := by
          intro p₁
          rw [← Int.ofNat_dvd_left, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [sub_eq_zero]
          have hcoe : (a' : ZMod m) = (ua' : ZMod m) := (ZMod.coe_unitOfCoprime a' hcop_a').symm
          have hu_eq : (u0 : ZMod m) = (b : ZMod m) * (ua'⁻¹ : (ZMod m)ˣ) := ZMod.natCast_zmod_val _
          constructor
          · intro h
            have hpZ : (p₁ : ZMod m) = (u0 : ZMod m) := by
              rw [hu_eq, ← h, hcoe, mul_assoc, Units.mul_inv, mul_one]
            have hv := congrArg ZMod.val hpZ
            rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
          · intro h
            have hpZ : (p₁ : ZMod m) = (u0 : ZMod m) := by
              rw [← ZMod.natCast_mod p₁ m, ← ZMod.natCast_mod u0 m, h]
            rw [hpZ, hu_eq, hcoe, mul_assoc, Units.inv_mul, mul_one]
        -- Remove p₁ * a' = b (at most 1 prime p₁)
        have hdiag : |(∑ p₁ ∈ P0, if p₁ * a' ≠ b ∧ m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
            (∑ p₁ ∈ P0, if m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0)| ≤ 1 := by
          have ha'0 : 0 < a' := by
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha'
            rw [Fintype.mem_piFinset] at hg
            exact Finset.prod_pos fun j _ => ((mem_Pbox_iff (by linarith [hL.Q_ge])).mp (hg j)).1.pos
          rw [← Finset.sum_sub_distrib]
          have hrew : ∀ p₁ ∈ P0,
              (if p₁ * a' ≠ b ∧ m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
              (if m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) =
              if p₁ * a' = b then (-1 : ℝ) else 0 := by
            intro p₁ _
            by_cases heq : p₁ * a' = b
            · have h0 : (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs = 0 := by rw [heq, sub_self]; rfl
              rw [if_neg (fun h => h.1 heq), h0, if_pos (dvd_zero m), if_pos heq]; ring
            · rw [if_neg heq]
              by_cases hd' : m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs
              · rw [if_pos ⟨heq, hd'⟩, if_pos hd', sub_self]
              · rw [if_neg (fun h => hd' h.2), if_neg hd', sub_self]
          rw [Finset.sum_congr rfl hrew]
          by_cases hex : ∃ p₁ ∈ P0, p₁ * a' = b
          · obtain ⟨p0, hp0, hp0_eq⟩ := hex
            have huniq : ∀ p₁ ∈ P0, (if p₁ * a' = b then (-1 : ℝ) else 0) = if p₁ = p0 then (-1 : ℝ) else 0 := by
              intro p₁ _
              by_cases h : p₁ = p0
              · subst h; rw [if_pos hp0_eq, if_pos rfl]
              · have hne : p₁ * a' ≠ b := fun h' => h (Nat.eq_of_mul_eq_mul_right ha'0 (h'.trans hp0_eq.symm))
                rw [if_neg hne, if_neg h]
            rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' P0 p0, if_pos hp0]; norm_num
          · have hzero : ∀ p₁ ∈ P0, (if p₁ * a' = b then (-1 : ℝ) else 0) = 0 := by
              intro p₁ hp₁; rw [if_neg (fun h => hex ⟨p₁, hp₁, h⟩)]
            rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; norm_num
        -- Apply weighted_primeAP_Ioc_grh to w = 1 on P0 = (Ioc ⌊w0⌋₊ ⌊2*w0⌋₊).filter Prime
        have hM1_4 : 4 ≤ ⌊wi B Q 0⌋₊ := Nat.le_floor (by push_cast; linarith [hw0_1000])
        have hM12 : ⌊wi B Q 0⌋₊ ≤ ⌊2 * wi B Q 0⌋₊ := Nat.floor_mono (by linarith)
        have hap := hAP m u0 ⌊wi B Q 0⌋₊ ⌊2 * wi B Q 0⌋₊ hm0 hcop_u0 hM1_4 hM12
          (fun _ => (1 : ℝ)) 1 0 zero_le_one le_rfl (fun _ _ => by norm_num) (by simp)
        have hsum_eq1 : (∑ p₁ ∈ P0, if m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) =
            ∑ p ∈ (Finset.Ioc ⌊wi B Q 0⌋₊ ⌊2 * wi B Q 0⌋₊).filter (fun p => Nat.Prime p ∧ p % m = u0 % m), (1 : ℝ) := by
          dsimp only [P0]; unfold Pbox
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hpr : Nat.Prime p
          · by_cases hmod : p % m = u0 % m
            · rw [if_pos hpr, if_pos ((hdvd_iff p).mpr hmod), if_pos ⟨hpr, hmod⟩]
            · rw [if_pos hpr, if_neg (fun h => hmod ((hdvd_iff p).mp h)), if_neg (fun h => hmod h.2)]
          · rw [if_neg hpr, if_neg (fun h => hpr h.1)]
        have hsum_eq2 : (1 / (m.totient : ℝ)) *
            ∑ p ∈ (Finset.Ioc ⌊wi B Q 0⌋₊ ⌊2 * wi B Q 0⌋₊).filter Nat.Prime, (1 : ℝ) =
            (P0.card : ℝ) / (m.totient : ℝ) := by
          dsimp only [P0]; unfold Pbox
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
        rw [← hsum_eq1, hsum_eq2, add_zero, mul_one] at hap
        have hsq_le : Real.sqrt (⌊2 * wi B Q 0⌋₊ : ℝ) ≤ Real.sqrt (2 * wi B Q 0) :=
          Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
        have hlog_le : Real.log (2 * (m : ℝ) * (⌊2 * wi B Q 0⌋₊ : ℝ)) ≤ Real.log (12 * L * wi B Q 0) := by
          apply Real.log_le_log (by
            have : (4 : ℝ) ≤ (⌊2 * wi B Q 0⌋₊ : ℝ) := by exact_mod_cast le_trans hM1_4 hM12
            positivity)
          have hfl2 : (⌊2 * wi B Q 0⌋₊ : ℝ) ≤ 2 * wi B Q 0 := Nat.floor_le (by linarith)
          nlinarith only [hm_le, hfl2, hw0_pos, hL0, show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm0]
        have hlog_nn : 0 ≤ Real.log (2 * (m : ℝ) * (⌊2 * wi B Q 0⌋₊ : ℝ)) := by
          apply Real.log_nonneg
          have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
          have h2 : (4 : ℝ) ≤ (⌊2 * wi B Q 0⌋₊ : ℝ) := by exact_mod_cast le_trans hM1_4 hM12
          nlinarith only [h1, h2]
        have hgrh1 : Cgrh * Real.sqrt (⌊2 * wi B Q 0⌋₊ : ℝ) *
              (Real.log (2 * (m : ℝ) * (⌊2 * wi B Q 0⌋₊ : ℝ))) ^ 2 / Real.log (⌊wi B Q 0⌋₊ : ℝ) ≤
            Cgrh * Real.sqrt (2 * wi B Q 0) * (Real.log (12 * L * wi B Q 0)) ^ 2 / Real.log (⌊wi B Q 0⌋₊ : ℝ) := by
          have hsq_log := pow_le_pow_left₀ hlog_nn hlog_le 2
          have hden : 0 < Real.log (⌊wi B Q 0⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < ⌊wi B Q 0⌋₊ by omega))
          gcongr
        have htot_grh : Cgrh * Real.sqrt (2 * wi B Q 0) * (Real.log (12 * L * wi B Q 0)) ^ 2 /
              Real.log (⌊wi B Q 0⌋₊ : ℝ) + 1 ≤ (P0.card : ℝ) * L ^ (-2 : ℝ) := by
          rw [div_le_iff₀ (by have : 0 < Real.log (wi B Q 0) := Real.log_pos (by linarith); positivity)] at hgrh_bd
          calc _ ≤ L ^ (-2 : ℝ) * ((1 / 2 : ℝ) * wi B Q 0 / Real.log (wi B Q 0)) := hgrh_bd
            _ ≤ L ^ (-2 : ℝ) * (P0.card : ℝ) := mul_le_mul_of_nonneg_left hP0_lo (by positivity)
            _ = (P0.card : ℝ) * L ^ (-2 : ℝ) := by ring
        calc _ = |((∑ p₁ ∈ P0, if p₁ * a' ≠ b ∧ m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
                (∑ p₁ ∈ P0, if m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0)) +
              ((∑ p₁ ∈ P0, if m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
                (P0.card : ℝ) / (m.totient : ℝ))| := by congr 1; dsimp only [m]; ring
          _ ≤ |(∑ p₁ ∈ P0, if p₁ * a' ≠ b ∧ m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
                (∑ p₁ ∈ P0, if m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0)| +
              |(∑ p₁ ∈ P0, if m ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
                (P0.card : ℝ) / (m.totient : ℝ)| := abs_add_le _ _
          _ ≤ 1 + Cgrh * Real.sqrt (2 * wi B Q 0) * (Real.log (12 * L * wi B Q 0)) ^ 2 /
                Real.log (⌊wi B Q 0⌋₊ : ℝ) := by linarith
          _ ≤ (P0.card : ℝ) * L ^ (-2 : ℝ) := by linarith
      -- Combine over d ∈ Dlow
      rw [hswap, ← mul_sub, abs_mul, abs_of_pos (cz_pos z N), ← Finset.sum_sub_distrib]
      have hd_err : ∀ d ∈ Dlow,
          |uFun d * ((tN N).totient : ℝ) *
            ((1 / (D.card : ℝ) ^ 2) *
              ∑ b ∈ D, ∑ a' ∈ Dt,
                ∑ p₁ ∈ P0, if p₁ * a' ≠ b ∧ tN N * d ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
            uFun d / (d.totient : ℝ)| ≤ 2 * L ^ (-2 : ℝ) := by
        intro d hd
        have hd_div := (Finset.mem_filter.mp hd).1
        have hcop_td : Nat.Coprime (tN N) d := by
          unfold tN; split_ifs
          · exact Nat.coprime_one_left d
          · rw [Nat.prime_three.coprime_iff_not_dvd]
            intro h3d
            have h3G : 3 ∣ Gz z N := h3d.trans (Nat.dvd_of_mem_divisors hd_div)
            have h3_mem : 3 ∈ Pz z N := by
              rw [← primeFactors_Gz z N]
              exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3G, by
                unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
            have h5 := (Finset.mem_filter.mp h3_mem).2.2.1; omega
        have htot_mul : (((tN N * d).totient : ℕ) : ℝ) = ((tN N).totient : ℝ) * (d.totient : ℝ) := by
          rw [Nat.totient_mul hcop_td]; push_cast; rfl
        have ht_pos : (0 : ℝ) < ((tN N).totient : ℝ) := by
          unfold tN; split_ifs <;> norm_num [Nat.totient_prime Nat.prime_three]
        have ht_le2 : ((tN N).totient : ℝ) ≤ 2 := by
          unfold tN; split_ifs <;> norm_num [Nat.totient_prime Nat.prime_three]
        have hu_nn : 0 ≤ uFun d := Finset.prod_nonneg fun p hp => by
          have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd_div)
          have hpm : p ∈ Pz z N := by
            rw [← primeFactors_Gz z N]
            exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
              unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
          have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
          have : 0 < (p : ℝ) - 3 := by linarith
          positivity
        have hu_le1 : uFun d ≤ 1 := by
          unfold uFun
          calc ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) - 3) ≤ ∏ _p ∈ d.primeFactors, (1 : ℝ) :=
                Finset.prod_le_prod₀ (fun p hp => by
                  have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd_div)
                  have hpm : p ∈ Pz z N := by
                    rw [← primeFactors_Gz z N]
                    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
                      unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
                  have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
                  have : 0 < (p : ℝ) - 3 := by linarith
                  positivity) fun p hp => by
                    have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hd_div)
                    have hpm : p ∈ Pz z N := by
                      rw [← primeFactors_Gz z N]
                      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
                        unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
                    have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
                    rw [div_le_one (by linarith)]; linarith
            _ = 1 := by simp
        have hmain_rew : uFun d / (d.totient : ℝ) =
            uFun d * ((tN N).totient : ℝ) *
              ((1 / (D.card : ℝ) ^ 2) * ∑ _b ∈ D, ∑ _a' ∈ Dt, ((P0.card : ℝ) / (((tN N * d).totient : ℕ) : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [htot_mul, hD_card]
          have hDt_pos : (0 : ℝ) < (Dt.card : ℝ) := by
            have : (0 : ℝ) < (P0.card : ℝ) * (Dt.card : ℝ) := hD_card ▸ hd_pos
            nlinarith only [this, hP0_pos]
          field_simp [hP0_pos.ne', hDt_pos.ne', ht_pos.ne']
        rw [hmain_rew, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg hu_nn, abs_of_nonneg ht_pos.le,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (D.card : ℝ) ^ 2)]
        have hsum_bd : |∑ b ∈ D, ((∑ a' ∈ Dt,
              ∑ p₁ ∈ P0, if p₁ * a' ≠ b ∧ tN N * d ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
              (∑ _a' ∈ Dt, (P0.card : ℝ) / (((tN N * d).totient : ℕ) : ℝ)))| ≤
            (D.card : ℝ) * (Dt.card : ℝ) * ((P0.card : ℝ) * L ^ (-2 : ℝ)) := by
          calc _ ≤ ∑ b ∈ D, |(∑ a' ∈ Dt,
                ∑ p₁ ∈ P0, if p₁ * a' ≠ b ∧ tN N * d ∣ (((p₁ * a' : ℕ) : ℤ) - (b : ℤ)).natAbs then (1 : ℝ) else 0) -
                (∑ _a' ∈ Dt, (P0.card : ℝ) / (((tN N * d).totient : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b ∈ D, ∑ a' ∈ Dt, ((P0.card : ℝ) * L ^ (-2 : ℝ)) := by
                refine Finset.sum_le_sum fun b hb => ?_
                rw [← Finset.sum_sub_distrib]
                exact le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum fun a' ha' => hinner_grh d hd b hb a' ha')
            _ = (D.card : ℝ) * (Dt.card : ℝ) * ((P0.card : ℝ) * L ^ (-2 : ℝ)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
        have hmul_le : uFun d * ((tN N).totient : ℝ) ≤ 2 := by nlinarith only [hu_nn, hu_le1, ht_pos, ht_le2]
        calc _ ≤ 2 * ((1 / (D.card : ℝ) ^ 2) * ((D.card : ℝ) * (Dt.card : ℝ) * ((P0.card : ℝ) * L ^ (-2 : ℝ)))) :=
              mul_le_mul hmul_le (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
                (by positivity) (by norm_num)
          _ = 2 * L ^ (-2 : ℝ) := by
              rw [hD_card]
              have hDt_pos : (0 : ℝ) < (Dt.card : ℝ) := by
                have : (0 : ℝ) < (P0.card : ℝ) * (Dt.card : ℝ) := hD_card ▸ hd_pos
                nlinarith only [this, hP0_pos]
              field_simp [hP0_pos.ne', hDt_pos.ne']
      have hDlow_card : (Dlow.card : ℝ) ≤ L := by
        have hsub : Dlow ⊆ Finset.Icc 1 ⌊L⌋₊ := fun d hd => by
          have hd_div := (Finset.mem_filter.mp hd).1
          have hd_le := (Finset.mem_filter.mp hd).2
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd_div, Nat.le_floor hd_le⟩
        have hc : Dlow.card ≤ ⌊L⌋₊ := by
          have h1 := Finset.card_le_card hsub
          rw [Nat.card_Icc] at h1; simpa only [Nat.add_sub_cancel] using h1
        exact le_trans (by exact_mod_cast hc) (Nat.floor_le hL0.le)
      have hL12 : L * L ^ (-2 : ℝ) ≤ L ^ (-1 / 3 : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one hL0.ne']
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      calc cz z N * |∑ d ∈ Dlow, _|
          ≤ 1 * ∑ d ∈ Dlow, (2 * L ^ (-2 : ℝ)) :=
            mul_le_mul (cz_le_one z N) (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hd_err))
              (abs_nonneg _) zero_le_one
        _ = 2 * (Dlow.card : ℝ) * L ^ (-2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * L * L ^ (-2 : ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDlow_card (by norm_num)) (by positivity)
        _ = 2 * (L * L ^ (-2 : ℝ)) := by ring
        _ ≤ 2 * L ^ (-1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hL12 (by norm_num)
    -- Combine avg(Fz) ≈ 1
    set avg_Fz : ℝ := (1 / (D.card : ℝ) ^ 2) *
      ∑ a ∈ D, ∑ b ∈ D, if a ≠ b then Fz z N ((a : ℤ) - (b : ℤ)).natAbs else 0
    have havg_Fz_close : |avg_Fz - 1| ≤ (Real.exp 16 + 4) * L ^ (-1 / 3 : ℝ) := by
      have hmain_diff : |cz z N * (∑ d ∈ Dlow, uFun d / (d.totient : ℝ)) - 1| ≤
          Real.exp 16 * L ^ (-1 / 3 : ℝ) := by
        have htot := cz_mul_sum_uFun_div_totient_eq_one z N
        have hsplit : (∑ d ∈ (Gz z N).divisors, uFun d / (d.totient : ℝ)) -
            (∑ d ∈ Dlow, uFun d / (d.totient : ℝ)) =
            ∑ d ∈ Dhigh, uFun d / (d.totient : ℝ) := by
          have h1 := (Finset.sum_filter_add_sum_filter_not (Gz z N).divisors
            (fun d : ℕ => (d : ℝ) ≤ L) (fun d => uFun d / (d.totient : ℝ))).symm
          have hfilt : (Gz z N).divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ L) = Dhigh := by
            ext d; simp only [Dhigh, Finset.mem_filter, not_le]
          rw [hfilt] at h1; linarith
        have heq : cz z N * (∑ d ∈ Dlow, uFun d / (d.totient : ℝ)) - 1 =
            -(cz z N * ∑ d ∈ Dhigh, uFun d / (d.totient : ℝ)) := by
          rw [← htot, ← mul_sub, ← hsplit]; ring
        rw [heq, abs_neg]
        have hnn : 0 ≤ cz z N * ∑ d ∈ Dhigh, uFun d / (d.totient : ℝ) := by
          refine mul_nonneg (cz_pos z N).le (Finset.sum_nonneg fun d hd => ?_)
          have h1 : 0 ≤ uFun d := Finset.prod_nonneg fun p hp => by
            have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
            have hpm : p ∈ Pz z N := by
              rw [← primeFactors_Gz z N]
              exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
                unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
            have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
            have : 0 < (p : ℝ) - 3 := by linarith
            positivity
          positivity
        rw [abs_of_nonneg hnn]
        have h1 := tail_main_le z L (by linarith) (by linarith) N
        have hL_12_13 : L ^ (-1 / 2 : ℝ) ≤ L ^ (-1 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact le_trans h1 (mul_le_mul_of_nonneg_left hL_12_13 (Real.exp_pos 16).le)
      have hhigh_avg : |avg_Fz - avg_low| ≤ 2 * L ^ (-1 / 3 : ℝ) := by
        have hdiff_eq : avg_Fz - avg_low = (1 / (D.card : ℝ) ^ 2) *
            ∑ a ∈ D, ∑ b ∈ D,
              if a ≠ b then
                (if tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs then ((tN N).totient : ℝ) else 0) * cz z N *
                  (∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ ((a : ℤ) - (b : ℤ)).natAbs ∧ L < (d : ℝ)), uFun d)
              else 0 := by
          dsimp only [avg_Fz, avg_low]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hab : a ≠ b
          · rw [if_pos hab, if_pos hab, if_pos hab, hFz_split]; ring
          · simp [hab]
        rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (D.card : ℝ) ^ 2)]
        have hsum_le : |∑ a ∈ D, ∑ b ∈ D,
              if a ≠ b then
                (if tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs then ((tN N).totient : ℝ) else 0) * cz z N *
                  (∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ ((a : ℤ) - (b : ℤ)).natAbs ∧ L < (d : ℝ)), uFun d)
              else 0| ≤ (D.card : ℝ) ^ 2 * (2 * L ^ (-1 / 3 : ℝ)) := by
          calc _ ≤ ∑ a ∈ D, ∑ b ∈ D,
                |if a ≠ b then
                  (if tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs then ((tN N).totient : ℝ) else 0) * cz z N *
                    (∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ ((a : ℤ) - (b : ℤ)).natAbs ∧ L < (d : ℝ)), uFun d)
                else 0| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
            _ ≤ ∑ _a ∈ D, ∑ _b ∈ D, (2 * L ^ (-1 / 3 : ℝ)) := by
                refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
                by_cases hab : a ≠ b
                · rw [if_pos hab, abs_of_nonneg (by
                    have h1 : 0 ≤ (if tN N ∣ ((a : ℤ) - (b : ℤ)).natAbs then ((tN N).totient : ℝ) else 0) := by
                      split_ifs <;> positivity
                    have h2 : 0 ≤ cz z N := (cz_pos z N).le
                    have h3 : 0 ≤ ∑ d ∈ (Gz z N).divisors.filter (fun d => d ∣ ((a : ℤ) - (b : ℤ)).natAbs ∧ L < (d : ℝ)), uFun d :=
                      Finset.sum_nonneg fun d hd => Finset.prod_nonneg fun p hp => by
                        have hpd : p ∣ Gz z N := (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)
                        have hpm : p ∈ Pz z N := by
                          rw [← primeFactors_Gz z N]
                          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, by
                            unfold Gz; exact (Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.1.pos).ne'⟩
                        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpm).2.2.1
                        have : 0 < (p : ℝ) - 3 := by linarith
                        positivity
                    positivity)]
                  exact hhigh_pt a ha b hb hab
                · rw [if_neg hab, abs_zero]; positivity
            _ = (D.card : ℝ) ^ 2 * (2 * L ^ (-1 / 3 : ℝ)) := by
                simp only [Finset.sum_const, nsmul_eq_mul]; ring
        calc _ ≤ (1 / (D.card : ℝ) ^ 2) * ((D.card : ℝ) ^ 2 * (2 * L ^ (-1 / 3 : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 2 * L ^ (-1 / 3 : ℝ) := by field_simp [hd_pos.ne']
      calc |avg_Fz - 1|
          = |(avg_Fz - avg_low) + (avg_low - cz z N * ∑ d ∈ Dlow, uFun d / (d.totient : ℝ)) +
              (cz z N * ∑ d ∈ Dlow, uFun d / (d.totient : ℝ) - 1)| := by ring_nf
        _ ≤ |avg_Fz - avg_low| + |avg_low - cz z N * ∑ d ∈ Dlow, uFun d / (d.totient : ℝ)| +
              |cz z N * ∑ d ∈ Dlow, uFun d / (d.totient : ℝ) - 1| := by
            calc _ ≤ |(avg_Fz - avg_low) + (avg_low - cz z N * ∑ d ∈ Dlow, uFun d / (d.totient : ℝ))| +
                    |cz z N * ∑ d ∈ Dlow, uFun d / (d.totient : ℝ) - 1| := abs_add_le _ _
              _ ≤ _ := by linarith [abs_add_le (avg_Fz - avg_low) (avg_low - cz z N * ∑ d ∈ Dlow, uFun d / (d.totient : ℝ))]
        _ ≤ 2 * L ^ (-1 / 3 : ℝ) + 2 * L ^ (-1 / 3 : ℝ) + Real.exp 16 * L ^ (-1 / 3 : ℝ) := by linarith
        _ = (Real.exp 16 + 4) * L ^ (-1 / 3 : ℝ) := by ring
    -- Finally pass from avg_Fz to avg(EzM^2 * Vab) = (Ser N)^2 * avg(Vab / (VaZ 1)^2)
    have hVaZ_pos : 0 < VaZ z N 1 := by
      unfold VaZ
      refine Finset.prod_pos fun p hp => ?_
      have hpm := (Finset.mem_filter.mp hp).2
      have h2N : 2 ∣ N.natAbs := by
        obtain ⟨m, hm⟩ := hNe; have : N = 2 * m := by linarith
        rw [this, Int.natAbs_mul]; exact dvd_mul_right 2 _
      have hp2 : p ≠ 2 := fun h2 => by subst h2; exact hpm.2 (by simpa using h2N)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by have := hpm.1.two_le; exact_mod_cast (show 3 ≤ p by omega)
      have : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hEz_eq : EzM z N.natAbs = Ser N / VaZ z N 1 :=
      eq_div_of_mul_eq hVaZ_pos.ne' (by rw [mul_comm]; exact hVaEz)
    set avg_rat : ℝ := (1 / (D.card : ℝ) ^ 2) *
      ∑ a ∈ D, ∑ b ∈ D, if a ≠ b then Vab z N a b / (VaZ z N 1) ^ 2 else 0
    have hLHS_eq : (1 / (D.card : ℝ) ^ 2) *
        (∑ a ∈ D, ∑ b ∈ D, if a ≠ b then (EzM z N.natAbs) ^ 2 * Vab z N a b else 0) - (Ser N) ^ 2 =
        (Ser N) ^ 2 * (avg_rat - 1) := by
      dsimp only [avg_rat]
      have hrew : ∑ a ∈ D, ∑ b ∈ D, (if a ≠ b then (EzM z N.natAbs) ^ 2 * Vab z N a b else 0) =
          (Ser N) ^ 2 * ∑ a ∈ D, ∑ b ∈ D, (if a ≠ b then Vab z N a b / (VaZ z N 1) ^ 2 else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · rw [hEz_eq]; ring
        · rw [mul_zero]
      rw [hrew]; ring
    have hrat_diff : 0 ≤ avg_rat - avg_Fz ∧ avg_rat - avg_Fz ≤ (16 * (k : ℝ) / wi B Q 0) * avg_Fz := by
      have h1 : avg_rat - avg_Fz = (1 / (D.card : ℝ) ^ 2) *
          ∑ a ∈ D, ∑ b ∈ D, if a ≠ b then Vab z N a b / (VaZ z N 1) ^ 2 - Fz z N ((a : ℤ) - (b : ℤ)).natAbs else 0 := by
        dsimp only [avg_rat, avg_Fz]
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
      have hterm : ∀ a ∈ D, ∀ b ∈ D,
          0 ≤ (if a ≠ b then Vab z N a b / (VaZ z N 1) ^ 2 - Fz z N ((a : ℤ) - (b : ℤ)).natAbs else 0) ∧
          (if a ≠ b then Vab z N a b / (VaZ z N 1) ^ 2 - Fz z N ((a : ℤ) - (b : ℤ)).natAbs else 0) ≤
            (16 * (k : ℝ) / wi B Q 0) * (if a ≠ b then Fz z N ((a : ℤ) - (b : ℤ)).natAbs else 0) := by
        intro a ha b hb
        by_cases hab : a ≠ b
        · rw [if_pos hab, if_pos hab]
          have ha1 : 1 ≤ a := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) ha).2.2.1
          have hb1 : 1 ≤ b := (dset_prime_props hk1 hB2 (by linarith [hL.Q_ge]) hb).2.2.1
          have hpf_a : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z := fun p hp =>
            hL.pf_le_z a ha p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right a N.natAbs),
              mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hN)⟩)
          have hpf_b : ∀ p ∈ b.primeFactors, (p : ℝ) ≤ z := fun p hp =>
            hL.pf_le_z b hb p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              (Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_right b N.natAbs),
              mul_ne_zero (by omega) (Int.natAbs_ne_zero.mpr hN)⟩)
          have hcl := Vab_div_VaZ_sq_close_Fz hk1 hB2 (by linarith [hL.Q_ge]) hz4 hNe ha hb
            (hL.cop_N a ha) (hL.cop_N b hb) hpf_a hpf_b hw0_16k
          exact ⟨hcl.2.1, hcl.2.2⟩
        · rw [if_neg hab, if_neg hab, mul_zero]; exact ⟨le_rfl, le_rfl⟩
      rw [h1]
      constructor
      · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => (hterm a ha b hb).1)
      · calc (1 / (D.card : ℝ) ^ 2) * ∑ a ∈ D, ∑ b ∈ D, _
            ≤ (1 / (D.card : ℝ) ^ 2) * ∑ a ∈ D, ∑ b ∈ D,
                (16 * (k : ℝ) / wi B Q 0) * (if a ≠ b then Fz z N ((a : ℤ) - (b : ℤ)).natAbs else 0) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => (hterm a ha b hb).2) (by positivity)
          _ = (16 * (k : ℝ) / wi B Q 0) * avg_Fz := by
              dsimp only [avg_Fz]; simp_rw [← Finset.mul_sum]; ring
    -- Bound (16*k/wi0) * avg_Fz ≤ 3 * k * (exp 16 + 5) * L^(-1/3)
    have havg_Fz_le : avg_Fz ≤ Real.exp 16 + 5 := by
      have h1 : avg_Fz - 1 ≤ (Real.exp 16 + 4) * L ^ (-1 / 3 : ℝ) := (abs_le.mp havg_Fz_close).2
      have hL1 : L ^ (-1 / 3 : ℝ) ≤ 1 := by
        calc L ^ (-1 / 3 : ℝ) ≤ L ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = 1 := Real.rpow_zero L
      have he0 : 0 ≤ Real.exp 16 + 4 := by positivity
      have hmul : (Real.exp 16 + 4) * L ^ (-1 / 3 : ℝ) ≤ Real.exp 16 + 4 := by
        calc _ ≤ (Real.exp 16 + 4) * 1 := mul_le_mul_of_nonneg_left hL1 he0
          _ = Real.exp 16 + 4 := mul_one _
      linarith
    have hrat_err : |avg_rat - avg_Fz| ≤ 3 * (k : ℝ) * (Real.exp 16 + 5) * L ^ (-1 / 3 : ℝ) := by
      rw [abs_of_nonneg hrat_diff.1]
      have hw : 16 * (k : ℝ) / wi B Q 0 ≤ 3 * (k : ℝ) * (1 / L) := by
        have hwL : 6 * L < wi B Q 0 := hL.wi0_gt
        rw [mul_one_div, div_le_div_iff₀ hw0_pos hL0]
        nlinarith only [hwL, hL0, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
      calc avg_rat - avg_Fz ≤ (16 * (k : ℝ) / wi B Q 0) * avg_Fz := hrat_diff.2
        _ ≤ (3 * (k : ℝ) * (1 / L)) * (Real.exp 16 + 5) :=
            mul_le_mul hw havg_Fz_le
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
                split_ifs
                · exact Fz_nonneg z N _
                · exact le_rfl))
              (by positivity)
        _ = 3 * (k : ℝ) * (Real.exp 16 + 5) * (1 / L) := by ring
        _ ≤ 3 * (k : ℝ) * (Real.exp 16 + 5) * L ^ (-1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hL_13 (by positivity)
    rw [hLHS_eq, abs_mul, abs_of_nonneg (sq_nonneg (Ser N))]
    have hrat_one : |avg_rat - 1| ≤ ((Real.exp 16 + 4) + 3 * (k : ℝ) * (Real.exp 16 + 5)) * L ^ (-1 / 3 : ℝ) := by
      calc |avg_rat - 1| = |(avg_rat - avg_Fz) + (avg_Fz - 1)| := by ring_nf
        _ ≤ |avg_rat - avg_Fz| + |avg_Fz - 1| := abs_add_le _ _
        _ ≤ 3 * (k : ℝ) * (Real.exp 16 + 5) * L ^ (-1 / 3 : ℝ) + (Real.exp 16 + 4) * L ^ (-1 / 3 : ℝ) := by linarith
        _ = ((Real.exp 16 + 4) + 3 * (k : ℝ) * (Real.exp 16 + 5)) * L ^ (-1 / 3 : ℝ) := by ring
    calc (Ser N) ^ 2 * |avg_rat - 1|
        ≤ (Ser N) ^ 2 * (((Real.exp 16 + 4) + 3 * (k : ℝ) * (Real.exp 16 + 5)) * L ^ (-1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrat_one (sq_nonneg _)
      _ = ((Ser N) ^ 2 * ((Real.exp 16 + 4) + 3 * (k : ℝ) * (Real.exp 16 + 5))) * L ^ (-1 / 3 : ℝ) := by ring
      _ ≤ Ctot * L ^ (-1 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by positivity)

end KcShiftSec10
