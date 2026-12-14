import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWSieveBridge
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Common
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.EdgeReduction
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorRect
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped Classical

namespace WeakChen17693

/-! ### 1. Band Prime-Pair Set & Small-Remainder Weighted Discrepancy Bound -/

noncomputable def bandRMin (N : ℕ) (u : ℝ) : ℕ :=
  Nat.ceil ((N : ℝ) ^ u)

noncomputable def bandRMax (N : ℕ) (v : ℝ) : ℕ :=
  Nat.floor ((N : ℝ) ^ v)

/-- Ordered prime pairs `(r, q)` in `[bandRMin N u, bandRMax N v] × [2, N]`
with `r < q`, `N / K_cut < r * q`, and `r * q < N`. -/
noncomputable def bandPairs (N K_cut : ℕ) (u v : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc (bandRMin N u) (bandRMax N v)) ×ˢ (Finset.Icc 2 N)).filter
    (fun p => p.1.Prime ∧ p.2.Prime ∧ p.1 < p.2 ∧ N / K_cut < p.1 * p.2 ∧ p.1 * p.2 < N)

lemma discN_union_disjoint {S₁ S₂ : Finset (ℕ × ℕ)} (hdisj : Disjoint S₁ S₂) (N d : ℕ) :
    discN (S₁ ∪ S₂) N d = discN S₁ N d + discN S₂ N d := by
  unfold discN
  have h1 : Disjoint (S₁.filter (fun v => (v.1 * v.2) % d = N % d))
      (S₂.filter (fun v => (v.1 * v.2) % d = N % d)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h2 : Disjoint (S₁.filter (fun v => Nat.Coprime (v.1 * v.2) d))
      (S₂.filter (fun v => Nat.Coprime (v.1 * v.2) d)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.filter_union, Finset.filter_union,
    Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2]
  push_cast
  ring

lemma discN_biUnion_disjoint {ι : Type*} (s : Finset ι) (f : ι → Finset (ℕ × ℕ))
    (hdisj : (s : Set ι).PairwiseDisjoint f) (N d : ℕ) :
    discN (s.biUnion f) N d = ∑ i ∈ s, discN (f i) N d := by
  induction s using Finset.induction with
  | empty => simp [discN]
  | insert a t ha ih =>
    have hpair : (t : Set ι).PairwiseDisjoint f :=
      hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a t))
    have hda : Disjoint (f a) (t.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    rw [Finset.biUnion_insert, discN_union_disjoint hda, ih hpair, Finset.sum_insert ha]

/-- Pointwise bound on `|w d|` from `RealBilinearExpansion S_mod w A B J cost`. -/
lemma abs_weight_le_of_realBilinearExpansion
    {S_mod : Finset ℕ} {w : ℕ → ℝ} {A B J : ℕ} {cost : ℝ}
    (hS : ∀ d ∈ S_mod, 1 ≤ d)
    (hexp : Dyadic2k.RI.RealBilinearExpansion S_mod w A B J cost) :
    ∀ d ∈ S_mod, |w d| ≤ cost * ((d.divisors.card : ℝ) ^ (2 * J + 1)) := by
  obtain ⟨M_box, c, α, β, hc_sum, hab_bd, _, hw_eq⟩ := hexp
  intro d hd
  have hd0 : d ≠ 0 := by have := hS d hd; omega
  rw [hw_eq d hd]
  have hper_i : ∀ i : Fin M_box,
      |c i * ∑ d₁ ∈ d.divisors, α i d₁ * β i (d / d₁)| ≤
        |c i| * ((d.divisors.card : ℝ) ^ (2 * J + 1)) := by
    intro i
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hper_d1 : ∀ d₁ ∈ d.divisors,
        |α i d₁ * β i (d / d₁)| ≤ ((d.divisors.card : ℝ) ^ (2 * J)) := by
      intro d₁ hd₁
      have hdvd1 : d₁ ∣ d := Nat.dvd_of_mem_divisors hd₁
      have hdvd2 : d / d₁ ∣ d := Nat.div_dvd_of_dvd hdvd1
      have hτ1 : (d₁.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) := by
        exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd hdvd1 hd0
      have hτ2 : ((d / d₁).divisors.card : ℝ) ≤ (d.divisors.card : ℝ) := by
        exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd hdvd2 hd0
      rw [abs_mul]
      calc |α i d₁| * |β i (d / d₁)|
          ≤ ((d₁.divisors.card : ℝ) ^ J) * (((d / d₁).divisors.card : ℝ) ^ J) :=
            mul_le_mul (hab_bd i d₁).1 (hab_bd i (d / d₁)).2 (abs_nonneg _) (by positivity)
        _ ≤ ((d.divisors.card : ℝ) ^ J) * ((d.divisors.card : ℝ) ^ J) :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ1 J)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hτ2 J) (by positivity) (by positivity)
        _ = (d.divisors.card : ℝ) ^ (2 * J) := by rw [← pow_add]; congr 1; ring
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hper_d1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, pow_succ']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hper_i i).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc_sum (by positivity)

/-- Cauchy-Schwarz + divisor-moment bound for `∑ d ∈ S_mod, |w d| * |discN E N d|`
on ANY ordered prime-pair subset `E` (`v.1 < v.2`, `v.1 * v.2 < N`). -/
theorem weighted_discN_small_pairset_le
    {N m : ℕ} {S_mod : Finset ℕ} {w : ℕ → ℝ} {cost : ℝ} {E : Finset (ℕ × ℕ)}
    (hN : 1 ≤ N) (hcost : 0 ≤ cost)
    (hS_sub : S_mod ⊆ Finset.Icc 1 N)
    (hw_bd : ∀ d ∈ S_mod, |w d| ≤ cost * ((d.divisors.card : ℝ) ^ m))
    (hE : ∀ v ∈ E, v.1.Prime ∧ v.2.Prime ∧ v.1 < v.2 ∧ v.1 * v.2 < N) :
    ∑ d ∈ S_mod, |w d| * |discN E N d| ≤
      cost * (Real.sqrt ((E.card : ℝ) * (N : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * m + 2)) +
        2 * (E.card : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ m + 1)) := by
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1log_ge1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
  have htri : ∀ d ∈ S_mod,
      |discN E N d| ≤
        ((E.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) +
          (E.card : ℝ) / (d.totient : ℝ) := by
    intro d _
    unfold discN
    have h1 := abs_sub ((E.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ)
      (((E.filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ) / (d.totient : ℝ))
    have h2 : |((E.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ)| =
        ((E.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    have h3 : |((E.filter (fun v => Nat.Coprime (v.1 * v.2) d)).card : ℝ) / (d.totient : ℝ)| ≤
        (E.card : ℝ) / (d.totient : ℝ) := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)
    linarith
  -- Part 1: congruence hits via k(v) = N - v.1 * v.2 in Icc 1 N
  have hpart1 :
      ∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) *
        ((E.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) ≤
      Real.sqrt ((E.card : ℝ) * (N : ℝ)) *
        (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * m + 2)) := by
    have hswap :
        ∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) *
          ((E.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) =
        ∑ v ∈ E, ∑ d ∈ S_mod.filter (fun d => (v.1 * v.2) % d = N % d),
          ((d.divisors.card : ℝ) ^ m) := by
      trans (∑ d ∈ S_mod, ∑ v ∈ E,
        if (v.1 * v.2) % d = N % d then ((d.divisors.card : ℝ) ^ m) else 0)
      · apply Finset.sum_congr rfl; intro d _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_filter]
    rw [hswap]
    have hper_v : ∀ v ∈ E,
        (∑ d ∈ S_mod.filter (fun d => (v.1 * v.2) % d = N % d),
          ((d.divisors.card : ℝ) ^ m)) ≤
        (((N - v.1 * v.2).divisors.card : ℝ) ^ (m + 1)) := by
      intro v hv
      obtain ⟨_, _, _, hltN⟩ := hE v hv
      have hk_ne : N - v.1 * v.2 ≠ 0 := by omega
      have hsub_div : S_mod.filter (fun d => (v.1 * v.2) % d = N % d) ⊆
          (N - v.1 * v.2).divisors := by
        intro d hd
        have hmod : (v.1 * v.2) % d = N % d := (Finset.mem_filter.mp hd).2
        have hdvd : d ∣ (N - v.1 * v.2) := (Nat.modEq_iff_dvd' hltN.le).mp hmod
        exact Nat.mem_divisors.mpr ⟨hdvd, hk_ne⟩
      have hle_each : ∀ d ∈ S_mod.filter (fun d => (v.1 * v.2) % d = N % d),
          ((d.divisors.card : ℝ) ^ m) ≤ (((N - v.1 * v.2).divisors.card : ℝ) ^ m) := by
        intro d hd
        have hdvd := (Nat.mem_divisors.mp (hsub_div hd)).1
        have h1 : (d.divisors.card : ℝ) ≤ ((N - v.1 * v.2).divisors.card : ℝ) := by
          exact_mod_cast ExceptionalModuli.divisors_card_le_of_dvd hdvd hk_ne
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 m
      refine (Finset.sum_le_sum hle_each).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc (((S_mod.filter (fun d => (v.1 * v.2) % d = N % d)).card : ℝ) *
              (((N - v.1 * v.2).divisors.card : ℝ) ^ m))
          ≤ (((N - v.1 * v.2).divisors.card : ℝ) *
              (((N - v.1 * v.2).divisors.card : ℝ) ^ m)) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_le_card hsub_div) (by positivity)
        _ = (((N - v.1 * v.2).divisors.card : ℝ) ^ (m + 1)) := by rw [pow_succ']
    have hinj : Set.InjOn (fun v : ℕ × ℕ => N - v.1 * v.2) (E : Set (ℕ × ℕ)) := by
      intro v₁ hv₁ v₂ hv₂ heq
      dsimp only at heq
      obtain ⟨hp1, hq1, hlt1, hN1⟩ := hE v₁ hv₁
      obtain ⟨hp2, hq2, hlt2, hN2⟩ := hE v₂ hv₂
      have hmul_eq : v₁.1 * v₁.2 = v₂.1 * v₂.2 := by omega
      obtain ⟨h1, h2⟩ := semiprime_ordered_unique hp1 hq1 hlt1 hp2 hq2 hlt2 hmul_eq
      exact Prod.ext h1 h2
    have hmaps : ∀ v ∈ E, N - v.1 * v.2 ∈ Finset.Icc 1 N := by
      intro v hv
      have hltN := (hE v hv).2.2.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_sq :
        (∑ v ∈ E, (((N - v.1 * v.2).divisors.card : ℝ) ^ (m + 1)) ^ 2) ≤
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * m + 2)) := by
      have hexp2 : ∀ v ∈ E,
          (((N - v.1 * v.2).divisors.card : ℝ) ^ (m + 1)) ^ 2 =
          (((N - v.1 * v.2).divisors.card : ℝ) ^ (2 * m + 2)) := by
        intro v _; rw [← pow_mul]; congr 1; ring
      rw [Finset.sum_congr rfl hexp2]
      have himg : (∑ v ∈ E, (((N - v.1 * v.2).divisors.card : ℝ) ^ (2 * m + 2))) ≤
          ∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ) ^ (2 * m + 2)) := by
        rw [← Finset.sum_image (f := fun k : ℕ => ((k.divisors.card : ℝ) ^ (2 * m + 2))) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
      refine himg.trans ?_
      have hdiv_N : ∀ k ∈ Finset.Icc 1 N,
          ((k.divisors.card : ℝ) ^ (2 * m + 2)) ≤
          (N : ℝ) * (((k.divisors.card : ℝ) ^ (2 * m + 2)) / (k : ℝ)) := by
        intro k hk
        have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
        rw [mul_div_assoc', le_div_iff₀ hk1, mul_comm]
        exact mul_le_mul_of_nonneg_right hkN (by positivity)
      calc ∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ) ^ (2 * m + 2))
          ≤ ∑ k ∈ Finset.Icc 1 N,
              (N : ℝ) * (((k.divisors.card : ℝ) ^ (2 * m + 2)) / (k : ℝ)) :=
            Finset.sum_le_sum hdiv_N
        _ = (N : ℝ) * ∑ k ∈ Finset.Icc 1 N,
              ((k.divisors.card : ℝ) ^ (2 * m + 2)) / (k : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * m + 2)) :=
            mul_le_mul_of_nonneg_left
              (ExceptionalModuli.sum_divisors_pow_div_le (2 * m + 2) N hN) (Nat.cast_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ))
      (fun v => ((N - v.1 * v.2).divisors.card : ℝ) ^ (m + 1))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_bound :
        (∑ v ∈ E, ((N - v.1 * v.2).divisors.card : ℝ) ^ (m + 1)) ^ 2 ≤
        (Real.sqrt ((E.card : ℝ) * (N : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * m + 2))) ^ 2 := by
      refine hcs.trans ((mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)).trans ?_)
      rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← pow_mul]
      exact pow_le_pow_right₀ h1log_ge1 (by omega)
    have hsum_le1 :
        ∑ v ∈ E, ∑ d ∈ S_mod.filter (fun d => (v.1 * v.2) % d = N % d),
          ((d.divisors.card : ℝ) ^ m) ≤
        ∑ v ∈ E, ((N - v.1 * v.2).divisors.card : ℝ) ^ (m + 1) :=
      Finset.sum_le_sum hper_v
    refine hsum_le1.trans ?_
    have hrhs_nn : 0 ≤ Real.sqrt ((E.card : ℝ) * (N : ℝ)) *
        (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * m + 2)) := by positivity
    have hlhs_nn : 0 ≤ ∑ v ∈ E, ((N - v.1 * v.2).divisors.card : ℝ) ^ (m + 1) :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  -- Part 2: totient denominator sum
  have hpart2 :
      ∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) * ((E.card : ℝ) / (d.totient : ℝ)) ≤
      2 * (E.card : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ m + 1) := by
    have h1 : ∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) * ((E.card : ℝ) / (d.totient : ℝ)) =
        (E.card : ℝ) * ∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) / (d.totient : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _; ring
    rw [h1]
    have h2 : (∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) / (d.totient : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℝ) ^ m) / (d.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
    calc (E.card : ℝ) * ∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) / (d.totient : ℝ)
        ≤ (E.card : ℝ) * (2 * (1 + Real.log (N : ℝ)) ^ (2 ^ m + 1)) :=
          mul_le_mul_of_nonneg_left
            (h2.trans (ExceptionalModuli.sum_divisors_pow_div_totient_le m N hN))
            (Nat.cast_nonneg _)
      _ = 2 * (E.card : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ m + 1) := by ring
  -- Combine Parts 1 and 2:
  calc ∑ d ∈ S_mod, |w d| * |discN E N d|
      ≤ ∑ d ∈ S_mod, (cost * ((d.divisors.card : ℝ) ^ m)) *
          (((E.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ) +
            (E.card : ℝ) / (d.totient : ℝ)) := by
        apply Finset.sum_le_sum; intro d hd
        exact mul_le_mul (hw_bd d hd) (htri d hd) (abs_nonneg _) (by positivity)
    _ = cost * ((∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) *
          ((E.filter (fun v => (v.1 * v.2) % d = N % d)).card : ℝ)) +
        ∑ d ∈ S_mod, ((d.divisors.card : ℝ) ^ m) * ((E.card : ℝ) / (d.totient : ℝ))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ cost * (Real.sqrt ((E.card : ℝ) * (N : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ (2 ^ (2 * m + 2)) +
        2 * (E.card : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ m + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hcost

/-! ### 2. 1D Subdyadic Partition & 2D Rectangle Dissection of `bandPairs` -/

def subdivGrid (a b m i : ℕ) : ℕ :=
  a + ((b - a) * i) / m

private lemma subdivGrid_zero (a b m : ℕ) : subdivGrid a b m 0 = a := by
  simp [subdivGrid]

private lemma subdivGrid_self {a b m : ℕ} (hm : 1 ≤ m) (hab : a ≤ b) :
    subdivGrid a b m m = b := by
  unfold subdivGrid
  rw [Nat.mul_div_cancel _ (by omega)]
  omega

private lemma subdivGrid_mono (a b m : ℕ) : Monotone (subdivGrid a b m) := by
  intro i j hij
  unfold subdivGrid
  exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.mul_le_mul_left _ hij)) a

private lemma subdivGrid_step_ge {a b m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    (b - a) / m ≤ subdivGrid a b m (i + 1) - subdivGrid a b m i := by
  unfold subdivGrid
  set w := b - a
  have hmul : w * (i + 1) = w * i + w := by ring
  have h1 := Nat.div_add_mod (w * i) m
  have h2 := Nat.div_add_mod w m
  have h3 : m * (w * i / m + w / m) ≤ w * (i + 1) := by rw [hmul, mul_add]; omega
  have h4 : w * i / m + w / m ≤ w * (i + 1) / m :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact h3)
  omega

private lemma subdivGrid_step_le {a b m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    subdivGrid a b m (i + 1) - subdivGrid a b m i ≤ (b - a) / m + 1 := by
  unfold subdivGrid
  set w := b - a
  have hmul : w * (i + 1) = w * i + w := by ring
  have h1 := Nat.div_add_mod (w * i) m
  have h2 := Nat.div_add_mod w m
  have hm1 := Nat.mod_lt (w * i) (by omega : 0 < m)
  have hm2 := Nat.mod_lt w (by omega : 0 < m)
  have h3 : w * (i + 1) < (w * i / m + w / m + 2) * m := by
    have hexp : (w * i / m + w / m + 2) * m = m * (w * i / m) + m * (w / m) + m + m := by ring
    rw [hmul, hexp]; omega
  have h4 : w * (i + 1) / m ≤ w / m + 1 + w * i / m := by
    have hlt : w * (i + 1) / m < w * i / m + w / m + 2 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr h3
    exact (Nat.le_of_lt_succ hlt).trans_eq (by ring)
  rw [Nat.add_sub_add_left]
  exact Nat.sub_le_of_le_add h4

private lemma Ioc_eq_biUnion_subdivGrid {a b m : ℕ} (hm : 1 ≤ m) (hab : a ≤ b) :
    Finset.Ioc a b =
      (Finset.range m).biUnion
        (fun i => Finset.Ioc (subdivGrid a b m i) (subdivGrid a b m (i + 1))) := by
  ext x
  simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hex : ∃ i < m, x ≤ subdivGrid a b m (i + 1) :=
      ⟨m - 1, by omega, by rwa [show m - 1 + 1 = m by omega, subdivGrid_self hm hab]⟩
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
    cases hfind : Nat.find hex with
    | zero => simpa [subdivGrid_zero] using hlo
    | succ k =>
      have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
      push Not at hmin
      exact hmin (by have := (Nat.find_spec hex).1; omega)
  · rintro ⟨i, hi, h1, h2⟩
    have hge : a ≤ subdivGrid a b m i :=
      (subdivGrid_zero a b m).symm.trans_le (subdivGrid_mono a b m (Nat.zero_le i))
    have hle : subdivGrid a b m (i + 1) ≤ b :=
      (subdivGrid_mono a b m (by omega)).trans_eq (subdivGrid_self hm hab)
    exact ⟨lt_of_le_of_lt hge h1, le_trans h2 hle⟩

private lemma pairwiseDisjoint_subdivGrid (a b m : ℕ) :
    ((Finset.range m : Set ℕ)).PairwiseDisjoint
      (fun i => Finset.Ioc (subdivGrid a b m i) (subdivGrid a b m (i + 1))) := by
  intro i _ j _ hne
  change Disjoint (Finset.Ioc (subdivGrid a b m i) (subdivGrid a b m (i + 1)))
    (Finset.Ioc (subdivGrid a b m j) (subdivGrid a b m (j + 1)))
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 := Finset.mem_Ioc.mp hx1
  have h2 := Finset.mem_Ioc.mp hx2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := subdivGrid_mono a b m (show i + 1 ≤ j by omega); omega
  · have := subdivGrid_mono a b m (show j + 1 ≤ i by omega); omega

/-- General 1D subdyadic partition of `Finset.Ioc a b` whenever `8 ≤ K`, `8 * K ≤ a`,
and `a + a / K ≤ b` (no `4 * a ≤ b` restriction required). -/
lemma subdyadic_Ioc_partition (a b K : ℕ)
    (hK : 8 ≤ K) (ha : 8 * K ≤ a) (hab : a + a / K ≤ b) :
    ∃ Ints : Finset (ℕ × ℕ),
      Ints.card ≤ 10 * K * (Nat.log 2 b + 1) ∧
      Finset.Ioc a b = Ints.biUnion (fun p => Finset.Ioc p.1 p.2) ∧
      ((Ints : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => Finset.Ioc p.1 p.2)) ∧
      (∀ p ∈ Ints, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
        p.1 / (12 * K) ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 2 * p.1 / K ∧ 2 * (p.2 - p.1) ≤ p.1) := by
  have hab_le : a ≤ b := (Nat.le_add_right a (a / K)).trans hab
  -- Helper: single coarse block [lo, hi] with 8*K <= lo, lo / K <= hi - lo <= 3 * lo
  have hsingle_block : ∀ (lo hi : ℕ), 8 * K ≤ lo → lo / K ≤ hi - lo → hi - lo ≤ 3 * lo → lo ≤ hi →
      ∃ Sub : Finset (ℕ × ℕ),
        Sub.card ≤ 10 * K ∧
        Finset.Ioc lo hi = Sub.biUnion (fun p => Finset.Ioc p.1 p.2) ∧
        ((Sub : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => Finset.Ioc p.1 p.2)) ∧
        (∀ p ∈ Sub, lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ hi ∧
          p.1 / (12 * K) ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ 2 * p.1 / K ∧ 2 * (p.2 - p.1) ≤ p.1) := by
    intro lo hi hlo8 hge_loK hle_3lo hlo_hi
    set s := lo / (2 * K)
    have hs4 : 4 ≤ s := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hmul_s : 2 * K * s ≤ lo := Nat.mul_div_le lo (2 * K)
    have hdm := Nat.div_add_mod lo (2 * K)
    have hmod := Nat.mod_lt lo (by omega : 0 < 2 * K)
    have hlo3 : lo ≤ 3 * K * s := by
      have hs_def : lo / (2 * K) = s := rfl
      rw [hs_def] at hdm
      nlinarith
    have hs_le_diff : s ≤ hi - lo := by
      have hs_le_loK : s ≤ lo / K := by
        dsimp only [s]
        rw [Nat.le_div_iff_mul_le (by omega : 0 < K)]
        have : (lo / (2 * K)) * K ≤ (lo / (2 * K)) * (2 * K) :=
          Nat.mul_le_mul_left _ (by omega)
        exact this.trans (Nat.div_mul_le_self lo (2 * K))
      exact hs_le_loK.trans hge_loK
    set m := (hi - lo) / s
    have hm1 : 1 ≤ m := Nat.div_pos hs_le_diff (by omega)
    have hm9 : m ≤ 9 * K := by
      dsimp only [m]
      have hlt : (hi - lo) / s < 9 * K + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < s)]
        have h1 : hi - lo ≤ 9 * K * s := (hle_3lo.trans (Nat.mul_le_mul_left 3 hlo3)).trans_eq (by ring)
        nlinarith
      omega
    have hstep_lo : s ≤ (hi - lo) / m := by
      refine (Nat.le_div_iff_mul_le hm1).mpr ?_
      exact Nat.mul_div_le (hi - lo) s
    have hstep_hi : (hi - lo) / m ≤ 2 * s := by
      have hlt : (hi - lo) / m < 2 * s + 1 := by
        rw [Nat.div_lt_iff_lt_mul hm1]
        have hdm2 := Nat.div_add_mod (hi - lo) s
        have hmod2 := Nat.mod_lt (hi - lo) (by omega : 0 < s)
        have hd_eq : (hi - lo) / s = m := rfl
        rw [hd_eq] at hdm2
        nlinarith
      omega
    let g (i : ℕ) : ℕ × ℕ :=
      (subdivGrid lo hi m i, subdivGrid lo hi m (i + 1))
    let Sub := (Finset.range m).image g
    have hg_inj : Set.InjOn g (Finset.range m : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : (g i₁).1 = (g i₂).1 := congrArg Prod.fst heq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hstep := subdivGrid_step_ge (a := lo) (b := hi) hm1 i₁
        have hmono := subdivGrid_mono lo hi m (show i₁ + 1 ≤ i₂ by omega)
        dsimp only [g] at h1; omega
      · rfl
      · have hstep := subdivGrid_step_ge (a := lo) (b := hi) hm1 i₂
        have hmono := subdivGrid_mono lo hi m (show i₂ + 1 ≤ i₁ by omega)
        dsimp only [g] at h1; omega
    refine ⟨Sub, ?_, ?_, ?_, ?_⟩
    · calc Sub.card ≤ (Finset.range m).card := Finset.card_image_le
        _ = m := Finset.card_range m
        _ ≤ 10 * K := by omega
    · rw [Ioc_eq_biUnion_subdivGrid hm1 hlo_hi]
      ext x; simp [Sub, g]
    · intro p₁ hp₁ p₂ hp₂ hne
      rcases Finset.mem_image.mp hp₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨i₂, hi₂, rfl⟩
      exact pairwiseDisjoint_subdivGrid lo hi m hi₁ hi₂ (fun h => hne (by subst h; rfl))
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi_mem, rfl⟩
      have hi_lt : i < m := Finset.mem_range.mp hi_mem
      dsimp only [g]
      have hp1_lo : lo ≤ subdivGrid lo hi m i :=
        (subdivGrid_zero lo hi m).symm.trans_le (subdivGrid_mono lo hi m (Nat.zero_le i))
      have hp2_hi : subdivGrid lo hi m (i + 1) ≤ hi :=
        (subdivGrid_mono lo hi m (by omega)).trans_eq (subdivGrid_self hm1 hlo_hi)
      have hp1_le_p2 : subdivGrid lo hi m i ≤ subdivGrid lo hi m (i + 1) :=
        subdivGrid_mono lo hi m (by omega)
      have hdiff_lo : s ≤ subdivGrid lo hi m (i + 1) - subdivGrid lo hi m i :=
        hstep_lo.trans (subdivGrid_step_ge hm1 i)
      have hdiff_hi : subdivGrid lo hi m (i + 1) - subdivGrid lo hi m i ≤ 2 * s + 1 :=
        (subdivGrid_step_le hm1 i).trans (Nat.add_le_add_right hstep_hi 1)
      have hp1_le_4lo : subdivGrid lo hi m i ≤ 4 * lo := by omega
      have hdiv12 : subdivGrid lo hi m i / (12 * K) ≤ s := by
        have hlt : subdivGrid lo hi m i / (12 * K) < s + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 12 * K)]
          nlinarith
        omega
      have hdiv2 : 2 * s + 1 ≤ 2 * subdivGrid lo hi m i / K := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        nlinarith
      have hhalf : 2 * (subdivGrid lo hi m (i + 1) - subdivGrid lo hi m i) ≤
          subdivGrid lo hi m i := by
        have : 2 * (2 * s + 1) ≤ 2 * K * s := by nlinarith
        omega
      exact ⟨hp1_lo, by omega, hp2_hi, hdiv12.trans hdiff_lo, hdiff_hi.trans hdiv2, hhalf⟩
  by_cases h4 : 4 * a ≤ b
  · -- Multi-block dyadic split
    set J := Nat.log 2 (b / a)
    have hq_ge4 : 4 ≤ b / a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hJ_ge2 : 2 ≤ J :=
      (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (show 2 ^ 2 ≤ b / a by omega)
    have hJ_le : J ≤ Nat.log 2 b := Nat.log_mono_right (Nat.div_le_self b a)
    let lo (j : ℕ) : ℕ := 2 ^ j * a
    let hi (j : ℕ) : ℕ := if j + 1 = J then b else 2 ^ (j + 1) * a
    have hpowJ_le : 2 ^ J * a ≤ b :=
      (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 2 (by omega))
    have hb_lt : b < 2 ^ (J + 1) * a :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_pow_succ_log_self (by norm_num) (b / a))
    have hblk : ∀ j < J, 8 * K ≤ lo j ∧ lo j / K ≤ hi j - lo j ∧
        hi j - lo j ≤ 3 * lo j ∧ lo j ≤ hi j ∧ a ≤ lo j ∧ hi j ≤ b := by
      intro j hj
      have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hlo_a : a ≤ lo j := Nat.le_mul_of_pos_left a h2j
      have hlo8 : 8 * K ≤ lo j := ha.trans hlo_a
      have hloK : lo j / K ≤ lo j := Nat.div_le_self _ _
      dsimp only [hi]
      split_ifs with hlast
      · have h2J : 2 ^ J = 2 * 2 ^ j := by rw [← hlast, pow_succ, mul_comm]
        have h4J : 2 ^ (J + 1) = 4 * 2 ^ j := by rw [pow_succ, h2J]; ring
        have hlo2 : 2 * lo j ≤ b := by dsimp only [lo]; rw [← mul_assoc, ← h2J]; exact hpowJ_le
        have hlo4 : b < 4 * lo j := by dsimp only [lo]; rw [← mul_assoc, ← h4J]; exact hb_lt
        exact ⟨hlo8, hloK.trans (by omega), by omega, by omega, hlo_a, le_rfl⟩
      · have hsucc : 2 ^ (j + 1) * a = 2 * lo j := by dsimp only [lo]; rw [pow_succ]; ring
        have hle_b : 2 ^ (j + 1) * a ≤ b :=
          (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hpowJ_le
        rw [hsucc] at hle_b ⊢
        exact ⟨hlo8, hloK.trans (by omega), by omega, by omega, hlo_a, hle_b⟩
    choose Sub hSub_card hSub_cov hSub_pd hSub_props using fun (j : Fin J) =>
      hsingle_block (lo j.1) (hi j.1) (hblk j.1 j.2).1 (hblk j.1 j.2).2.1
        (hblk j.1 j.2).2.2.1 (hblk j.1 j.2).2.2.2.1
    let Ints := Finset.univ.biUnion Sub
    have hmacro_pd : (Set.univ : Set (Fin J)).PairwiseDisjoint
        (fun j : Fin J => Finset.Ioc (lo j.1) (hi j.1)) := by
      intro j₁ _ j₂ _ hne
      change Disjoint (Finset.Ioc (lo j₁.1) (hi j₁.1)) (Finset.Ioc (lo j₂.1) (hi j₂.1))
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have h1 := Finset.mem_Ioc.mp hx1; have h2 := Finset.mem_Ioc.mp hx2
      have hval_ne : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hne1 : j₁.1 + 1 ≠ J := by omega
        have hhi1 : hi j₁.1 = 2 ^ (j₁.1 + 1) * a := ite_eq_right hne1
        have hle : 2 ^ (j₁.1 + 1) * a ≤ lo j₂.1 :=
          Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [hhi1] at h1; omega
      · have hne2 : j₂.1 + 1 ≠ J := by omega
        have hhi2 : hi j₂.1 = 2 ^ (j₂.1 + 1) * a := ite_eq_right hne2
        have hle : 2 ^ (j₂.1 + 1) * a ≤ lo j₁.1 :=
          Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [hhi2] at h2; omega
    refine ⟨Ints, ?_, ?_, ?_, ?_⟩
    · calc Ints.card ≤ ∑ j : Fin J, (Sub j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin J, (10 * K) := Finset.sum_le_sum fun j _ => hSub_card j
        _ = J * (10 * K) := by simp
        _ ≤ (Nat.log 2 b + 1) * (10 * K) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * K * (Nat.log 2 b + 1) := by ring
    · ext x
      simp only [Ints, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have h1 := Finset.mem_Ioc.mp hx
        have hex : ∃ j < J, x ≤ hi j := ⟨J - 1, by omega, by
          dsimp only [hi]; rw [ite_eq_left (by omega)]; exact h1.2⟩
        let j0 : Fin J := ⟨Nat.find hex, (Nat.find_spec hex).1⟩
        have hx_blk : x ∈ Finset.Ioc (lo j0.1) (hi j0.1) := by
          refine Finset.mem_Ioc.mpr ⟨?_, (Nat.find_spec hex).2⟩
          cases hfind : Nat.find hex with
          | zero => dsimp [j0, lo]; rw [hfind]; simpa using h1.1
          | succ k =>
            have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
            push Not at hmin
            have hnot : hi k < x := hmin (by have := (Nat.find_spec hex).1; omega)
            have hne : k + 1 ≠ J := by have := (Nat.find_spec hex).1; omega
            dsimp only [hi] at hnot; rw [ite_eq_right hne] at hnot
            dsimp [j0, lo]; rw [hfind]; exact hnot
        rw [hSub_cov j0, Finset.mem_biUnion] at hx_blk
        rcases hx_blk with ⟨p, hp, hxp⟩
        exact ⟨p, ⟨j0, hp⟩, hxp⟩
      · rintro ⟨p, ⟨j, hp⟩, hxp⟩
        have hpr := hSub_props j p hp
        have hb_j := hblk j.1 j.2
        have hxI := Finset.mem_Ioc.mp hxp
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ hne
      change Disjoint (Finset.Ioc p₁.1 p₁.2) (Finset.Ioc p₂.1 p₂.2)
      simp only [Finset.mem_coe, Ints, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, hp₁⟩
      rcases hp₂ with ⟨j₂, hp₂⟩
      by_cases hj : j₁ = j₂
      · subst hj
        exact hSub_pd j₁ hp₁ hp₂ hne
      · have hsub1 : Finset.Ioc p₁.1 p₁.2 ⊆ Finset.Ioc (lo j₁.1) (hi j₁.1) := by
          rw [hSub_cov j₁]; exact Finset.subset_biUnion_of_mem (fun p : ℕ × ℕ => Finset.Ioc p.1 p.2) hp₁
        have hsub2 : Finset.Ioc p₂.1 p₂.2 ⊆ Finset.Ioc (lo j₂.1) (hi j₂.1) := by
          rw [hSub_cov j₂]; exact Finset.subset_biUnion_of_mem (fun p : ℕ × ℕ => Finset.Ioc p.1 p.2) hp₂
        exact (hmacro_pd (Set.mem_univ j₁) (Set.mem_univ j₂) hj).mono hsub1 hsub2
    · intro p hp
      simp only [Ints, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨j, hp⟩
      obtain ⟨h1, h2, h3, h4', h5, h6⟩ := hSub_props j p hp
      have hb_j := hblk j.1 j.2
      exact ⟨hb_j.2.2.2.2.1.trans h1, h2, h3.trans hb_j.2.2.2.2.2, h4', h5, h6⟩
  · -- Single block b < 4 * a
    obtain ⟨Sub, hcard, hcov, hpd, hprops⟩ :=
      hsingle_block a b ha (by have := hab; omega) (by omega) hab_le
    refine ⟨Sub, ?_, hcov, hpd, hprops⟩
    calc Sub.card ≤ 10 * K := hcard
      _ = 10 * K * 1 := (mul_one _).symm
      _ ≤ 10 * K * (Nat.log 2 b + 1) := Nat.mul_le_mul_left _ (by omega)

/-- Elementary natural-number inequality `(a / k) * b ≤ (a * b) / k`. -/
private lemma div_mul_le_mul_div (a b k : ℕ) (hk : 1 ≤ k) :
    (a / k) * b ≤ (a * b) / k := by
  refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
  calc (a / k) * b * k = ((a / k) * k) * b := by ring
    _ ≤ a * b := Nat.mul_le_mul_right b (Nat.div_mul_le_self a k)

private lemma mul_div_le_mul_div_add (c N K : ℕ) (hK : 1 ≤ K) :
    (c * N) / K ≤ c * (N / K) + c := by
  have hlt : (c * N) / K < c * (N / K) + c + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < K)]
    have hdm := Nat.div_add_mod N K
    have hmod := Nat.mod_lt N (by omega : 0 < K)
    nlinarith
  omega

set_option maxHeartbeats 1200000 in
/-- 2D subdyadic rectangle dissection of `bandPairs N K_cut u v` into disjoint prime rectangles
`Rects` plus a small boundary pair set `E_rem` with `E_rem.card ≤ 30 * N * (Nat.log 2 N + 1) / K`. -/
theorem bandPairs_rect_dissection
    (N K_cut K : ℕ) (u v : ℝ)
    (hN : 64 ≤ N) (hK : 8 ≤ K) (_hKcut_pos : 1 ≤ K_cut) (_hKcut_le : K_cut ≤ K)
    (hRmin_ge : 8 * K + 1 ≤ bandRMin N u)
    (hR_gap : bandRMin N u + bandRMin N u / K ≤ bandRMax N v)
    (hRmax_sq : (bandRMax N v) ^ 2 ≤ N) :
    ∃ (Rects : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (E_rem : Finset (ℕ × ℕ)),
      Rects.card ≤ 100 * K ^ 2 * (Nat.log 2 N + 1) ^ 2 ∧
      E_rem ⊆ bandPairs N K_cut u v ∧
      E_rem.card ≤ 30 * N * (Nat.log 2 N + 1) / K ∧
      (∀ rect ∈ Rects,
        bandRMin N u - 1 ≤ rect.1.1 ∧ rect.1.1 < rect.1.2 ∧ rect.1.2 ≤ bandRMax N v ∧
        rect.1.1 / (12 * K) ≤ rect.1.2 - rect.1.1 ∧
        rect.1.2 - rect.1.1 ≤ 2 * rect.1.1 / K ∧
        2 * (rect.1.2 - rect.1.1) ≤ rect.1.1 ∧
        max rect.1.2 ((N / K_cut) / rect.1.1 + 1) ≤ rect.2.1 ∧
        rect.2.1 < rect.2.2 ∧ rect.2.2 ≤ (N - 1) / rect.1.2 ∧
        rect.2.1 / (12 * K) ≤ rect.2.2 - rect.2.1 ∧
        rect.2.2 - rect.2.1 ≤ 2 * rect.2.1 / K ∧
        2 * (rect.2.2 - rect.2.1) ≤ rect.2.1) ∧
      (∀ d : ℕ,
        discN (bandPairs N K_cut u v) N d =
          (∑ rect ∈ Rects,
            discN (SwitchSqrt.primeRect
              (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)) N d) +
          discN E_rem N d) := by
  set a₀ := bandRMin N u - 1
  set R_max := bandRMax N v
  have ha0_8K : 8 * K ≤ a₀ := by dsimp only [a₀]; omega
  have ha0_gap : a₀ + a₀ / K ≤ R_max := by
    have h1 : a₀ / K ≤ bandRMin N u / K := Nat.div_le_div_right (Nat.sub_le _ _)
    omega
  have ha0_le_Rmax : a₀ ≤ R_max := (Nat.le_add_right a₀ (a₀ / K)).trans ha0_gap
  have hRmax_le_N : R_max ≤ N := by
    have h1 : R_max ≤ R_max ^ 2 := by rw [sq]; exact Nat.le_mul_self R_max
    exact h1.trans hRmax_sq
  obtain ⟨Rints, hRcard, hRcov, hRpd, hRprops⟩ :=
    subdyadic_Ioc_partition a₀ R_max K hK ha0_8K ha0_gap
  let qLo (p : ℕ × ℕ) : ℕ := max p.2 ((N / K_cut) / p.1 + 1)
  let qHi (p : ℕ × ℕ) : ℕ := (N - 1) / p.2
  let active (p : ℕ × ℕ) : Prop := qLo p + qLo p / K ≤ qHi p
  have hqLo_8K : ∀ p ∈ Rints, 8 * K ≤ qLo p := by
    intro p hp
    have := (hRprops p hp).1
    have := (hRprops p hp).2.1
    dsimp only [qLo]; omega
  let Qints (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
    if h : p ∈ Rints ∧ active p then
      (subdyadic_Ioc_partition (qLo p) (qHi p) K hK (hqLo_8K p h.1) h.2).choose
    else ∅
  have hQ_spec : ∀ p ∈ Rints, active p →
      (Qints p).card ≤ 10 * K * (Nat.log 2 (qHi p) + 1) ∧
      Finset.Ioc (qLo p) (qHi p) = (Qints p).biUnion (fun q => Finset.Ioc q.1 q.2) ∧
      (((Qints p) : Set (ℕ × ℕ)).PairwiseDisjoint (fun q => Finset.Ioc q.1 q.2)) ∧
      (∀ q ∈ Qints p, qLo p ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ qHi p ∧
        q.1 / (12 * K) ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ 2 * q.1 / K ∧ 2 * (q.2 - q.1) ≤ q.1) := by
    intro p hp hact
    have hh : p ∈ Rints ∧ active p := ⟨hp, hact⟩
    dsimp only [Qints]
    rw [dite_eq_left hh]
    exact (subdyadic_Ioc_partition (qLo p) (qHi p) K hK (hqLo_8K p hp) hact).choose_spec
  let Rects : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    Rints.biUnion (fun p => (Qints p).image (fun q => (p, q)))
  let Prect (rect : (ℕ × ℕ) × (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
    SwitchSqrt.primeRect (Finset.Ioc rect.1.1 rect.1.2) (Finset.Ioc rect.2.1 rect.2.2)
  have hRect_props : ∀ rect ∈ Rects,
      a₀ ≤ rect.1.1 ∧ rect.1.1 < rect.1.2 ∧ rect.1.2 ≤ R_max ∧
      rect.1.1 / (12 * K) ≤ rect.1.2 - rect.1.1 ∧
      rect.1.2 - rect.1.1 ≤ 2 * rect.1.1 / K ∧
      2 * (rect.1.2 - rect.1.1) ≤ rect.1.1 ∧
      max rect.1.2 ((N / K_cut) / rect.1.1 + 1) ≤ rect.2.1 ∧
      rect.2.1 < rect.2.2 ∧ rect.2.2 ≤ (N - 1) / rect.1.2 ∧
      rect.2.1 / (12 * K) ≤ rect.2.2 - rect.2.1 ∧
      rect.2.2 - rect.2.1 ≤ 2 * rect.2.1 / K ∧
      2 * (rect.2.2 - rect.2.1) ≤ rect.2.1 := by
    intro rect hrect
    obtain ⟨p, hp, hq_img⟩ := Finset.mem_biUnion.mp hrect
    obtain ⟨q, hq_mem, rfl⟩ := Finset.mem_image.mp hq_img
    have hact : active p := by
      by_contra hna
      have : Qints p = ∅ := dite_eq_right (fun h => hna h.2)
      rw [this] at hq_mem; simp at hq_mem
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hRprops p hp
    obtain ⟨_, _, _, hqP⟩ := hQ_spec p hp hact
    obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6⟩ := hqP q hq_mem
    exact ⟨h1, h2, h3, h4, h5, h6, hq1, hq2, hq3, hq4, hq5, hq6⟩
  have hPrect_sub : ∀ rect ∈ Rects, Prect rect ⊆ bandPairs N K_cut u v := by
    intro rect hrect pt hpt
    obtain ⟨h1, h2, h3, _, _, _, hq1, hq2, hq3, _, _, _⟩ := hRect_props rect hrect
    unfold Prect SwitchSqrt.primeRect at hpt
    have hv1 := Finset.mem_filter.mp (Finset.mem_product.mp hpt).1
    have hv2 := Finset.mem_filter.mp (Finset.mem_product.mp hpt).2
    have hI1 := Finset.mem_Ioc.mp hv1.1
    have hI2 := Finset.mem_Ioc.mp hv2.1
    have hr_min : bandRMin N u ≤ pt.1 := by dsimp only [a₀] at h1; omega
    have hr_max : pt.1 ≤ bandRMax N v := hI1.2.trans h3
    have hr_lt_q : pt.1 < pt.2 :=
      lt_of_le_of_lt hI1.2 (lt_of_le_of_lt ((le_max_left _ _).trans hq1) hI2.1)
    have hprod_lt : pt.1 * pt.2 < N := by
      have hle : pt.1 * pt.2 ≤ rect.1.2 * ((N - 1) / rect.1.2) :=
        Nat.mul_le_mul hI1.2 (hI2.2.trans hq3)
      have hdiv : rect.1.2 * ((N - 1) / rect.1.2) ≤ N - 1 := Nat.mul_div_le (N - 1) rect.1.2
      omega
    have hprod_gt : N / K_cut < pt.1 * pt.2 := by
      have hp1_pos : 0 < rect.1.1 := by omega
      have hlt1 : N / K_cut < rect.1.1 * ((N / K_cut) / rect.1.1 + 1) :=
        Nat.lt_mul_div_succ (N / K_cut) hp1_pos
      have hq_ge : (N / K_cut) / rect.1.1 + 1 ≤ pt.2 := by
        have := (le_max_right rect.1.2 ((N / K_cut) / rect.1.1 + 1)).trans hq1
        omega
      calc N / K_cut < rect.1.1 * ((N / K_cut) / rect.1.1 + 1) := hlt1
        _ ≤ pt.1 * pt.2 := Nat.mul_le_mul hI1.1.le hq_ge
    have hv2_le_N : pt.2 ≤ N := by
      have : pt.2 ≤ pt.1 * pt.2 := Nat.le_mul_of_pos_left pt.2 hv1.2.pos
      omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr_min, hr_max⟩,
        Finset.mem_Icc.mpr ⟨hv2.2.two_le, hv2_le_N⟩⟩,
       hv1.2, hv2.2, hr_lt_q, hprod_gt, hprod_lt⟩
  have hPrect_pd : ((Rects : Set ((ℕ × ℕ) × (ℕ × ℕ)))).PairwiseDisjoint Prect := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (Prect r₁) (Prect r₂)
    obtain ⟨p₁, hp₁, hq1_img⟩ := Finset.mem_biUnion.mp hr₁
    obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hq1_img
    obtain ⟨p₂, hp₂, hq2_img⟩ := Finset.mem_biUnion.mp hr₂
    obtain ⟨q₂, hq₂, rfl⟩ := Finset.mem_image.mp hq2_img
    rw [Finset.disjoint_left]; intro v hv1 hv2
    unfold Prect SwitchSqrt.primeRect at hv1 hv2
    have h1x := (Finset.mem_filter.mp (Finset.mem_product.mp hv1).1).1
    have h2x := (Finset.mem_filter.mp (Finset.mem_product.mp hv2).1).1
    have h1y := (Finset.mem_filter.mp (Finset.mem_product.mp hv1).2).1
    have h2y := (Finset.mem_filter.mp (Finset.mem_product.mp hv2).2).1
    by_cases hp : p₁ = p₂
    · subst hp
      have hact : active p₁ := by
        by_contra hna
        have : Qints p₁ = ∅ := dite_eq_right (fun h => hna h.2)
        rw [this] at hq₁; simp at hq₁
      have hq_ne : q₁ ≠ q₂ := fun h => hne (by subst h; rfl)
      exact Finset.disjoint_left.mp ((hQ_spec p₁ hp₁ hact).2.2.1 hq₁ hq₂ hq_ne) h1y h2y
    · exact Finset.disjoint_left.mp (hRpd hp₁ hp₂ hp) h1x h2x
  let R_union := Rects.biUnion Prect
  have hRunion_sub : R_union ⊆ bandPairs N K_cut u v := Finset.biUnion_subset.mpr hPrect_sub
  let E_rem := bandPairs N K_cut u v \ R_union
  have hErem_sub : E_rem ⊆ bandPairs N K_cut u v := Finset.sdiff_subset
  -- Bound Rects.card:
  have hRects_card : Rects.card ≤ 100 * K ^ 2 * (Nat.log 2 N + 1) ^ 2 := by
    have hR_le : Rints.card ≤ 10 * K * (Nat.log 2 N + 1) :=
      hRcard.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hRmax_le_N) 1))
    have hQ_le : ∀ p ∈ Rints, (Qints p).card ≤ 10 * K * (Nat.log 2 N + 1) := by
      intro p hp
      by_cases hact : active p
      · have hqHi_N : qHi p ≤ N := (Nat.div_le_self _ _).trans (by omega)
        exact (hQ_spec p hp hact).1.trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hqHi_N) 1))
      · have : Qints p = ∅ := dite_eq_right (fun h => hact h.2)
        rw [this, Finset.card_empty]; exact Nat.zero_le _
    calc Rects.card ≤ ∑ p ∈ Rints, ((Qints p).image (fun q => (p, q))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ Rints, (Qints p).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _p ∈ Rints, (10 * K * (Nat.log 2 N + 1)) := Finset.sum_le_sum hQ_le
      _ = Rints.card * (10 * K * (Nat.log 2 N + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (10 * K * (Nat.log 2 N + 1)) * (10 * K * (Nat.log 2 N + 1)) :=
          Nat.mul_le_mul_right _ hR_le
      _ = 100 * K ^ 2 * (Nat.log 2 N + 1) ^ 2 := by ring
  -- Bound E_rem.card via 4 covering pieces:
  let E_hi := (bandPairs N K_cut u v).filter (fun x => N - 2 * N / K ≤ x.1 * x.2)
  let E_lo := (bandPairs N K_cut u v).filter (fun x => x.1 * x.2 ≤ N / K_cut + 4 * N / K)
  let E_diag := Rints.biUnion (fun p => Finset.Ioc p.1 p.2 ×ˢ Finset.Ioc p.1 p.2)
  let Rints_inact := Rints.filter (fun p => ¬ active p)
  let E_inact := Rints_inact.biUnion (fun p => Finset.Ioc p.1 p.2 ×ˢ Finset.Ioc (qLo p) (qHi p))
  have hErem_cov : E_rem ⊆ E_hi ∪ E_lo ∪ E_diag ∪ E_inact := by
    intro x hx
    have hx_band := (Finset.mem_sdiff.mp hx).1
    have hx_notR := (Finset.mem_sdiff.mp hx).2
    have hxf := Finset.mem_filter.mp hx_band
    have hxI1 := Finset.mem_Icc.mp (Finset.mem_product.mp hxf.1).1
    obtain ⟨hr_pr, hq_pr, hr_lt_q, hprod_gt, hprod_lt⟩ := hxf.2
    have hr_Ioc : x.1 ∈ Finset.Ioc a₀ R_max :=
      Finset.mem_Ioc.mpr ⟨by dsimp only [a₀]; omega, hxI1.2⟩
    rw [hRcov, Finset.mem_biUnion] at hr_Ioc
    obtain ⟨p, hp, hr_p⟩ := hr_Ioc
    obtain ⟨hp_lo, hp_lt, hp_hi, _, hp_len, _⟩ := hRprops p hp
    have hp1_pos : 1 ≤ p.1 := by omega
    have hp2_pos : 1 ≤ p.2 := by omega
    have hr_b := Finset.mem_Ioc.mp hr_p
    by_cases hq_gt : qHi p < x.2
    · -- Case 1: qHi p < x.2 => x in E_hi
      have hgt_N1 : N - 1 < p.2 * x.2 :=
        lt_of_lt_of_le (Nat.lt_mul_div_succ (N - 1) hp2_pos)
          (Nat.mul_le_mul_left p.2 (by dsimp only [qHi] at hq_gt; omega))
      have hq_le_div : x.2 ≤ N / p.1 :=
        (Nat.le_div_iff_mul_le hp1_pos).mpr
          (by rw [mul_comm]; exact (Nat.mul_le_mul_right x.2 hr_b.1.le).trans hprod_lt.le)
      have hdiff_le : (p.2 - p.1) * x.2 ≤ 2 * N / K := by
        calc (p.2 - p.1) * x.2 ≤ (2 * p.1 / K) * (N / p.1) := Nat.mul_le_mul hp_len hq_le_div
          _ ≤ ((2 * p.1) * (N / p.1)) / K := div_mul_le_mul_div (2 * p.1) (N / p.1) K (by omega)
          _ ≤ (2 * N) / K := Nat.div_le_div_right (by
              calc 2 * p.1 * (N / p.1) = 2 * (p.1 * (N / p.1)) := by ring
                _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.mul_div_le N p.1))
      have hsplit : p.2 * x.2 = p.1 * x.2 + (p.2 - p.1) * x.2 := by
        rw [← add_mul, Nat.add_sub_cancel' hp_lt.le]
      have hp1_le : p.1 * x.2 ≤ x.1 * x.2 := Nat.mul_le_mul_right x.2 hr_b.1.le
      have hx_hi : x ∈ E_hi := Finset.mem_filter.mpr ⟨hx_band, by omega⟩
      simp only [Finset.mem_union]; tauto
    · push Not at hq_gt
      by_cases hq_le : x.2 ≤ qLo p
      · rcases le_max_iff.mp hq_le with hq_p2 | hq_div
        · -- Case 3: x.2 <= p.2 => x in E_diag
          have hx_d : x ∈ E_diag := Finset.mem_biUnion.mpr
            ⟨p, hp, Finset.mem_product.mpr ⟨hr_p, Finset.mem_Ioc.mpr ⟨by omega, hq_p2⟩⟩⟩
          simp only [Finset.mem_union]; tauto
        · -- Case 2: x.2 <= (N / K_cut) / p.1 + 1 => x in E_lo
          have h1 : p.1 * ((N / K_cut) / p.1 + 1) ≤ N / K_cut + p.1 := by
            rw [mul_add, mul_one]
            exact Nat.add_le_add_right (Nat.mul_div_le (N / K_cut) p.1) p.1
          have h2 : (p.2 - p.1) * ((N / K_cut) / p.1) ≤ 2 * N / K := by
            calc (p.2 - p.1) * ((N / K_cut) / p.1)
                ≤ (2 * p.1 / K) * ((N / K_cut) / p.1) := Nat.mul_le_mul_right _ hp_len
              _ ≤ ((2 * p.1) * ((N / K_cut) / p.1)) / K :=
                  div_mul_le_mul_div (2 * p.1) ((N / K_cut) / p.1) K (by omega)
              _ ≤ (2 * (N / K_cut)) / K := Nat.div_le_div_right (by
                  calc 2 * p.1 * ((N / K_cut) / p.1) = 2 * (p.1 * ((N / K_cut) / p.1)) := by ring
                    _ ≤ 2 * (N / K_cut) := Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _))
              _ ≤ 2 * N / K := Nat.div_le_div_right (Nat.mul_le_mul_left 2 (Nat.div_le_self _ _))
          have hp2_Rmax : p.2 ≤ R_max := hp_hi
          have hK_Rmax : K ≤ R_max := (by omega : K ≤ a₀).trans ha0_le_Rmax
          have hRmax_NK : R_max ≤ N / K :=
            (Nat.le_div_iff_mul_le (by omega)).mpr
              ((Nat.mul_le_mul_left R_max hK_Rmax).trans (by rw [← sq]; exact hRmax_sq))
          have hprod_bound : x.1 * x.2 ≤ N / K_cut + 4 * N / K := by
            have hmul1 : x.1 * x.2 ≤ p.2 * ((N / K_cut) / p.1 + 1) :=
              Nat.mul_le_mul hr_b.2 hq_div
            have hsplit : p.2 * ((N / K_cut) / p.1 + 1) =
                p.1 * ((N / K_cut) / p.1 + 1) + (p.2 - p.1) * ((N / K_cut) / p.1) + (p.2 - p.1) := by
              have : p.1 + (p.2 - p.1) = p.2 := Nat.add_sub_cancel' hp_lt.le
              calc p.2 * ((N / K_cut) / p.1 + 1)
                  = (p.1 + (p.2 - p.1)) * ((N / K_cut) / p.1 + 1) := by rw [this]
                _ = p.1 * ((N / K_cut) / p.1 + 1) +
                      (p.2 - p.1) * ((N / K_cut) / p.1) + (p.2 - p.1) := by ring
            have hNK4 : N / K + N / K + (2 * N / K) ≤ 4 * N / K := by
              refine (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr ?_
              have h1 := Nat.div_mul_le_self N K
              have h2 := Nat.div_mul_le_self (2 * N) K
              nlinarith
            have hp1_NK : p.1 ≤ N / K := (hp_lt.le.trans hp_hi).trans hRmax_NK
            have hdiff_NK : p.2 - p.1 ≤ N / K := (Nat.sub_le _ _).trans (hp_hi.trans hRmax_NK)
            omega
          have hx_lo : x ∈ E_lo := Finset.mem_filter.mpr ⟨hx_band, hprod_bound⟩
          simp only [Finset.mem_union]; tauto
      · -- Case 4: qLo p < x.2 <= qHi p => p cannot be active!
        push Not at hq_le
        have hq_Ioc : x.2 ∈ Finset.Ioc (qLo p) (qHi p) := Finset.mem_Ioc.mpr ⟨hq_le, hq_gt⟩
        have hna : ¬ active p := by
          intro hact
          rw [(hQ_spec p hp hact).2.1, Finset.mem_biUnion] at hq_Ioc
          rcases hq_Ioc with ⟨q, hq_mem, hxq⟩
          apply hx_notR
          refine Finset.mem_biUnion.mpr
            ⟨(p, q), Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨q, hq_mem, rfl⟩⟩, ?_⟩
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hr_p, hr_pr⟩, Finset.mem_filter.mpr ⟨hxq, hq_pr⟩⟩
        have hx_in : x ∈ E_inact := Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨hp, hna⟩, Finset.mem_product.mpr ⟨hr_p, hq_Ioc⟩⟩
        simp only [Finset.mem_union]; tauto
  -- Cardinality bounds on E_hi, E_lo, E_diag, E_inact:
  have hmul_inj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (bandPairs N K_cut u v : Set (ℕ × ℕ)) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    have f1 := (Finset.mem_filter.mp hx₁).2
    have f2 := (Finset.mem_filter.mp hx₂).2
    obtain ⟨h1, h2⟩ := semiprime_ordered_unique f1.1 f1.2.1 f1.2.2.1 f2.1 f2.2.1 f2.2.2.1 heq
    exact Prod.ext h1 h2
  have hK_le_Rmax : K ≤ R_max := (by omega : K ≤ a₀).trans ha0_le_Rmax
  have hNK_pos : 1 ≤ N / K :=
    Nat.div_pos ((le_mul_of_one_le_left (Nat.zero_le K) (by omega)).trans
      ((Nat.mul_le_mul hK_le_Rmax hK_le_Rmax).trans (by rw [← sq]; exact hRmax_sq))) (by omega)
  have hEhi_card : E_hi.card ≤ 2 * (N / K) + 3 := by
    have himg : E_hi.image (fun x => x.1 * x.2) ⊆ Finset.Icc (N - 2 * N / K) N := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have hf := Finset.mem_filter.mp hx
      have hlt := (Finset.mem_filter.mp hf.1).2.2.2.2.2
      exact Finset.mem_Icc.mpr ⟨hf.2, hlt.le⟩
    have hinj' : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (E_hi : Set (ℕ × ℕ)) :=
      hmul_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    calc E_hi.card = (E_hi.image (fun x => x.1 * x.2)).card := (Finset.card_image_of_injOn hinj').symm
      _ ≤ (Finset.Icc (N - 2 * N / K) N).card := Finset.card_le_card himg
      _ ≤ 2 * (N / K) + 3 := by
          rw [Nat.card_Icc]
          have h1 := mul_div_le_mul_div_add 2 N K (by omega)
          omega
  have hElo_card : E_lo.card ≤ 4 * (N / K) + 4 := by
    have himg : E_lo.image (fun x => x.1 * x.2) ⊆
        Finset.Icc (N / K_cut + 1) (N / K_cut + 4 * N / K) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
      have hf := Finset.mem_filter.mp hx
      have hgt := (Finset.mem_filter.mp hf.1).2.2.2.2.1
      exact Finset.mem_Icc.mpr ⟨by omega, hf.2⟩
    have hinj' : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (E_lo : Set (ℕ × ℕ)) :=
      hmul_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    calc E_lo.card = (E_lo.image (fun x => x.1 * x.2)).card := (Finset.card_image_of_injOn hinj').symm
      _ ≤ (Finset.Icc (N / K_cut + 1) (N / K_cut + 4 * N / K)).card := Finset.card_le_card himg
      _ ≤ 4 * (N / K) + 4 := by
          rw [Nat.card_Icc]
          have h1 := mul_div_le_mul_div_add 4 N K (by omega)
          omega
  have hEdiag_card : E_diag.card ≤ 2 * (N / K) + 2 := by
    have hsum_len : (∑ p ∈ Rints, (p.2 - p.1)) ≤ R_max := by
      have h1 : (∑ p ∈ Rints, (Finset.Ioc p.1 p.2).card) = (Finset.Ioc a₀ R_max).card := by
        rw [hRcov, Finset.card_biUnion (fun p₁ hp₁ p₂ hp₂ hne => hRpd hp₁ hp₂ hne)]
      simp only [Nat.card_Ioc] at h1
      omega
    calc E_diag.card ≤ ∑ p ∈ Rints, (Finset.Ioc p.1 p.2 ×ˢ Finset.Ioc p.1 p.2).card :=
          Finset.card_biUnion_le
      _ = ∑ p ∈ Rints, (p.2 - p.1) * (p.2 - p.1) := by
          apply Finset.sum_congr rfl; intro p _
          rw [Finset.card_product, Nat.card_Ioc]
      _ ≤ ∑ p ∈ Rints, (2 * R_max / K) * (p.2 - p.1) := by
          apply Finset.sum_le_sum; intro p hp
          have hp_lt := (hRprops p hp).2.1
          have hp_hi := (hRprops p hp).2.2.1
          have hp_len := (hRprops p hp).2.2.2.2.1
          have hle : p.2 - p.1 ≤ 2 * R_max / K :=
            hp_len.trans (Nat.div_le_div_right (Nat.mul_le_mul_left 2 (hp_lt.le.trans hp_hi)))
          exact Nat.mul_le_mul_right _ hle
      _ = (2 * R_max / K) * ∑ p ∈ Rints, (p.2 - p.1) := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * R_max / K) * R_max := Nat.mul_le_mul_left _ hsum_len
      _ ≤ ((2 * R_max) * R_max) / K := div_mul_le_mul_div (2 * R_max) R_max K (by omega)
      _ ≤ (2 * N) / K := Nat.div_le_div_right (by
          calc (2 * R_max) * R_max = 2 * R_max ^ 2 := by ring
            _ ≤ 2 * N := Nat.mul_le_mul_left 2 hRmax_sq)
      _ ≤ 2 * (N / K) + 2 := mul_div_le_mul_div_add 2 N K (by omega)
  have hEinact_card : E_inact.card ≤ (20 * N * (Nat.log 2 N + 1)) / K := by
    have hper_inact : ∀ p ∈ Rints_inact,
        (Finset.Ioc p.1 p.2 ×ˢ Finset.Ioc (qLo p) (qHi p)).card ≤ (2 * N) / (K ^ 2) := by
      intro p hp
      have hp_R := (Finset.mem_filter.mp hp).1
      have hna : ¬ active p := (Finset.mem_filter.mp hp).2
      rw [Finset.card_product, Nat.card_Ioc, Nat.card_Ioc]
      by_cases hq_lt : qLo p < qHi p
      · have hp1_pos : 1 ≤ p.1 := by have := (hRprops p hp_R).1; omega
        have hp_len := (hRprops p hp_R).2.2.2.2.1
        have hp_lt := (hRprops p hp_R).2.1
        have hqHi_le : qHi p ≤ N / p.1 := by
          dsimp only [qHi]
          exact (Nat.div_le_div_left hp_lt.le hp1_pos).trans (Nat.div_le_div_right (by omega))
        have hqLo_le : qLo p ≤ N / p.1 := hq_lt.le.trans hqHi_le
        have hq_diff : qHi p - qLo p ≤ (N / p.1) / K := by
          have h1 : qHi p - qLo p ≤ qLo p / K := by dsimp only [active] at hna; omega
          exact h1.trans (Nat.div_le_div_right hqLo_le)
        refine (Nat.le_div_iff_mul_le (by positivity : 0 < K ^ 2)).mpr ?_
        calc ((p.2 - p.1) * (qHi p - qLo p)) * K ^ 2
            ≤ ((2 * p.1 / K) * ((N / p.1) / K)) * K ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hp_len hq_diff)
          _ = ((2 * p.1 / K) * K) * (((N / p.1) / K) * K) := by ring
          _ ≤ (2 * p.1) * (N / p.1) :=
              Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
          _ = 2 * (p.1 * (N / p.1)) := by ring
          _ ≤ 2 * N := Nat.mul_le_mul_left 2 (Nat.mul_div_le N p.1)
      · have h0 : qHi p - qLo p = 0 := by omega
        rw [h0, mul_zero]; exact Nat.zero_le _
    have hR_le : Rints_inact.card ≤ 10 * K * (Nat.log 2 N + 1) :=
      (Finset.card_filter_le _ _).trans
        (hRcard.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hRmax_le_N) 1)))
    refine (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr ?_
    have h1 : E_inact.card ≤ (10 * K * (Nat.log 2 N + 1)) * ((2 * N) / (K ^ 2)) := by
      calc E_inact.card ≤ ∑ p ∈ Rints_inact,
            (Finset.Ioc p.1 p.2 ×ˢ Finset.Ioc (qLo p) (qHi p)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ Rints_inact, ((2 * N) / (K ^ 2)) := Finset.sum_le_sum hper_inact
        _ = Rints_inact.card * ((2 * N) / (K ^ 2)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (10 * K * (Nat.log 2 N + 1)) * ((2 * N) / (K ^ 2)) := Nat.mul_le_mul_right _ hR_le
    calc E_inact.card * K
        ≤ ((10 * K * (Nat.log 2 N + 1)) * ((2 * N) / (K ^ 2))) * K := Nat.mul_le_mul_right K h1
      _ = (10 * (Nat.log 2 N + 1)) * (((2 * N) / (K ^ 2)) * (K ^ 2)) := by ring
      _ ≤ (10 * (Nat.log 2 N + 1)) * (2 * N) :=
          Nat.mul_le_mul_left _ (Nat.div_mul_le_self (2 * N) (K ^ 2))
      _ = 20 * N * (Nat.log 2 N + 1) := by ring
  have hErem_card : E_rem.card ≤ 30 * N * (Nat.log 2 N + 1) / K := by
    have hNK_ge8 : 8 ≤ N / K := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have h8K : 8 * K ≤ R_max := ha0_8K.trans ha0_le_Rmax
      have h8 : 8 ≤ R_max := by omega
      calc 8 * K ≤ R_max * R_max := Nat.mul_le_mul h8 (by omega)
        _ = R_max ^ 2 := (sq R_max).symm
        _ ≤ N := hRmax_sq
    have hcov_card : E_rem.card ≤ E_hi.card + E_lo.card + E_diag.card + E_inact.card := by
      calc E_rem.card ≤ (E_hi ∪ E_lo ∪ E_diag ∪ E_inact).card := Finset.card_le_card hErem_cov
        _ ≤ (E_hi ∪ E_lo ∪ E_diag).card + E_inact.card := Finset.card_union_le _ _
        _ ≤ (E_hi ∪ E_lo).card + E_diag.card + E_inact.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ E_hi.card + E_lo.card + E_diag.card + E_inact.card :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have h3_le : E_hi.card + E_lo.card + E_diag.card ≤ 10 * (N / K) := by omega
    refine (Nat.le_div_iff_mul_le (by omega : 0 < K)).mpr ?_
    have hL1 : 1 ≤ Nat.log 2 N + 1 := by omega
    have ha : (N / K) * K ≤ N := Nat.div_mul_le_self N K
    have hb : (E_inact.card) * K ≤ 20 * N * (Nat.log 2 N + 1) :=
      (Nat.le_div_iff_mul_le (by omega : 0 < K)).mp hEinact_card
    calc E_rem.card * K ≤ (10 * (N / K) + E_inact.card) * K :=
          Nat.mul_le_mul_right K (hcov_card.trans (Nat.add_le_add_right h3_le _))
      _ = 10 * ((N / K) * K) + E_inact.card * K := by ring
      _ ≤ 10 * N + 20 * N * (Nat.log 2 N + 1) := Nat.add_le_add (Nat.mul_le_mul_left 10 ha) hb
      _ ≤ 10 * N * (Nat.log 2 N + 1) + 20 * N * (Nat.log 2 N + 1) :=
          Nat.add_le_add_right (le_mul_of_one_le_right (Nat.zero_le _) hL1) _
      _ = 30 * N * (Nat.log 2 N + 1) := by ring
  refine ⟨Rects, E_rem, hRects_card, hErem_sub, hErem_card, hRect_props, ?_⟩
  intro d
  have hpart : bandPairs N K_cut u v = R_union ∪ E_rem :=
    (Finset.union_sdiff_of_subset hRunion_sub).symm
  have hdisj : Disjoint R_union E_rem := Finset.disjoint_sdiff
  rw [hpart, discN_union_disjoint hdisj, discN_biUnion_disjoint Rects Prect hPrect_pd N d]

end WeakChen17693
