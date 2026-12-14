import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeILatticeCount

/-!
# Module 4B: Coprime Mobius Inversion and Type I Equidistribution for a^3 + 2*b^3

Establishes the Type I equidistribution asymptotic for coprime pairs (a, b) in [1, N]^2
satisfying d | a^3 + 2*b^3:

1. Disjoint congruence-lattice partition of coprimeCubicDivSet N d over r in cubicCongRoots d.
2. Exact Mobius inversion on each coprime lattice box coprimeLatticeBoxSet N d r.
3. Absolute convergence and explicit lower bound coprimeLatticeDensity 1 >= 1/4 > 0.
4. Exact prime-factorization formula on squarefree moduli:
     coprimeLatticeDensity d = coprimeLatticeDensity 1 * prod_{p | d} (1 / (p + 1)).
5. Explicit Type I asymptotic per modulus d:
     |#(coprimeCubicDivSet N d) - coprimeLatticeDensity 1 * typeIDensity d * N^2|
       <= 3 * rhoCubic d * N * (log N + 2).
6. Divisor-3 bound sum_{d <= D, squarefree} rhoCubic d <= D * (log D + 1)^2 and
   averaged Type I level-of-distribution error bound.
-/

namespace HeathBrown2001

open Finset ArithmeticFunction

/-! ## Section 1: Coprime Box Partition into Congruence Lattices -/

/-- Coprime integer pairs (a, b) in [1, N]^2. -/
def coprimeBox (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => Nat.Coprime p.1 p.2)

/-- Coprime pairs (a, b) in [1, N]^2 satisfying d | a^3 + 2*b^3. -/
def coprimeCubicDivSet (N d : ℕ) : Finset (ℕ × ℕ) :=
  (coprimeBox N).filter (fun p => d ∣ p.1 ^ 3 + 2 * p.2 ^ 3)

/-- Coprime pairs (a, b) in [1, N]^2 lying in the congruence lattice L(d, r). -/
def coprimeLatticeBoxSet (N d : ℕ) (r : ℤ) : Finset (ℕ × ℕ) :=
  (latticeBoxSet N d r).filter (fun p => Nat.Coprime p.1 p.2)

/-- Exact disjoint partition of coprimeCubicDivSet N d over congruence roots r in cubicCongRoots d. -/
theorem coprimeCubicDivSet_card_eq_sum (N d : ℕ) [NeZero d] :
    (coprimeCubicDivSet N d).card =
      ∑ r ∈ cubicCongRoots d, (coprimeLatticeBoxSet N d (r.val : ℤ)).card := by
  have hd0 : d ≠ 0 := NeZero.ne d
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [coprimeCubicDivSet, coprimeBox, coprimeLatticeBoxSet, latticeBoxSet,
      Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hbox, hcop⟩, hdvd⟩
      obtain ⟨r, ⟨hr_mem, hr_eq⟩, _⟩ := exists_unique_root_of_coprime_dvd hcop hdvd
      refine ⟨r, hr_mem, ⟨hbox, ?_⟩, hcop⟩
      have hzero : (((p.1 : ℤ) - (r.val : ℤ) * (p.2 : ℤ) : ℤ) : ZMod d) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val, hr_eq, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hzero
    · rintro ⟨r, hr_mem, ⟨hbox, hlatt⟩, hcop⟩
      refine ⟨⟨hbox, hcop⟩, ?_⟩
      have hr_zero : r ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr_mem).2
      have hr_dvd : (d : ℤ) ∣ (r.val : ℤ) ^ 3 + 2 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
        push_cast
        rw [ZMod.natCast_zmod_val]
        exact hr_zero
      have hZ : (d : ℤ) ∣ (p.1 : ℤ) ^ 3 + 2 * (p.2 : ℤ) ^ 3 :=
        dvd_cubic_of_cong hr_dvd hlatt
      exact_mod_cast hZ
  · intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [coprimeLatticeBoxSet, latticeBoxSet, Finset.mem_filter] at hp₁ hp₂
    have hr₁_eq : (p.1 : ZMod d) = r₁ * (p.2 : ZMod d) := by
      have h0 : (((p.1 : ℤ) - (r₁.val : ℤ) * (p.2 : ℤ) : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hp₁.1.2
      push_cast at h0
      rw [ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
    have hr₂_eq : (p.1 : ZMod d) = r₂ * (p.2 : ZMod d) := by
      have h0 : (((p.1 : ℤ) - (r₂.val : ℤ) * (p.2 : ℤ) : ℤ) : ZMod d) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hp₂.1.2
      push_cast at h0
      rw [ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
    have hr₁_zero : r₁ ^ 3 + 2 = 0 := (Finset.mem_filter.mp hr₁).2
    have hr₁_dvd : (d : ℤ) ∣ (r₁.val : ℤ) ^ 3 + 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp
      push_cast; rw [ZMod.natCast_zmod_val]; exact hr₁_zero
    have hdvd : d ∣ p.1 ^ 3 + 2 * p.2 ^ 3 := by
      exact_mod_cast dvd_cubic_of_cong hr₁_dvd hp₁.1.2
    obtain ⟨r₀, _, huniq⟩ := exists_unique_root_of_coprime_dvd hp₁.2 hdvd
    exact hne ((huniq r₁ ⟨hr₁, hr₁_eq⟩).trans (huniq r₂ ⟨hr₂, hr₂_eq⟩).symm)

/-! ## Section 2: Mobius Inversion on Coprime Lattice Boxes -/

/-- For k >= 1 and d >= 1, scaling (a', b') |-> (k*a', k*b') bijects
    latticeBoxSet (N / k) (d / gcd(k, d)) r onto {p in latticeBoxSet N d r : k | p.1 and k | p.2}. -/
lemma card_latticeBoxSet_filter_dvd (N d k : ℕ) (_hd : 0 < d) (hk : 0 < k) (r : ℤ) :
    ((latticeBoxSet N d r).filter (fun p => k ∣ p.1 ∧ k ∣ p.2)).card =
      (latticeBoxSet (N / k) (d / Nat.gcd k d) r).card := by
  let g := Nat.gcd k d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d hk
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right k d
  have hcop : Nat.Coprime (k / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hdvd_equiv : ∀ x : ℤ, (d : ℤ) ∣ (k : ℤ) * x ↔ ((d / g : ℕ) : ℤ) ∣ x := by
    intro x
    have hk_eq : (k : ℤ) = (g : ℤ) * ((k / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_k).symm
    have hd_eq : (d : ℤ) = (g : ℤ) * ((d / g : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg_dvd_d).symm
    have hgZ : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    rw [hk_eq, hd_eq, mul_assoc, mul_dvd_mul_iff_left hgZ]
    have hcopZ : IsCoprime ((k / g : ℕ) : ℤ) ((d / g : ℕ) : ℤ) := by
      exact_mod_cast hcop.isCoprime
    exact ⟨fun h => hcopZ.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  refine Finset.card_bij (fun p _ => (p.1 / k, p.2 / k)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, latticeBoxSet, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩, hlatt⟩, hka, hkb⟩ := hp
    have ha_pos : 1 ≤ p.1 / k := Nat.div_pos (Nat.le_of_dvd (by omega) hka) hk
    have hb_pos : 1 ≤ p.2 / k := Nat.div_pos (Nat.le_of_dvd (by omega) hkb) hk
    refine ⟨⟨⟨ha_pos, Nat.div_le_div_right haN⟩, ⟨hb_pos, Nat.div_le_div_right hbN⟩⟩, ?_⟩
    have ha_eq : (p.1 : ℤ) = (k : ℤ) * ((p.1 / k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hka).symm
    have hb_eq : (p.2 : ℤ) = (k : ℤ) * ((p.2 / k : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hkb).symm
    have hfac : (p.1 : ℤ) - r * (p.2 : ℤ) =
        (k : ℤ) * (((p.1 / k : ℕ) : ℤ) - r * ((p.2 / k : ℕ) : ℤ)) := by
      rw [ha_eq, hb_eq]; ring
    rw [hfac] at hlatt
    exact (hdvd_equiv _).mp hlatt
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    exact Prod.ext
      (by rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, h1])
      (by rw [← Nat.mul_div_cancel' hp₁.2.2, ← Nat.mul_div_cancel' hp₂.2.2, h2])
  · intro q hq
    simp only [latticeBoxSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨hq1a, hqNa⟩, ⟨hq1b, hqNb⟩⟩, hqlatt⟩ := hq
    refine ⟨(k * q.1, k * q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, latticeBoxSet, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by nlinarith, ?_⟩, ⟨by nlinarith, ?_⟩⟩, ?_⟩, ⟨dvd_mul_right k q.1, dvd_mul_right k q.2⟩⟩
      · calc k * q.1 ≤ k * (N / k) := Nat.mul_le_mul_left k hqNa
          _ ≤ N := Nat.mul_div_le N k
      · calc k * q.2 ≤ k * (N / k) := Nat.mul_le_mul_left k hqNb
          _ ≤ N := Nat.mul_div_le N k
      · have hfac : ((k * q.1 : ℕ) : ℤ) - r * ((k * q.2 : ℕ) : ℤ) =
            (k : ℤ) * ((q.1 : ℤ) - r * (q.2 : ℤ)) := by push_cast; ring
        rw [hfac]
        exact (hdvd_equiv _).mpr hqlatt
    · exact Prod.ext (Nat.mul_div_cancel_left q.1 hk) (Nat.mul_div_cancel_left q.2 hk)

/-- Exact Mobius inversion formula for coprimeLatticeBoxSet N d r. -/
theorem coprimeLatticeBoxSet_card_eq_moebius_sum (N d : ℕ) (hd : 0 < d) (r : ℤ) :
    ((coprimeLatticeBoxSet N d r).card : ℝ) =
      ∑ k ∈ Finset.Icc 1 N,
        ((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ) := by
  have hstep1 : ((coprimeLatticeBoxSet N d r).card : ℝ) =
      ∑ p ∈ latticeBoxSet N d r,
        ∑ k ∈ (Nat.gcd p.1 p.2).divisors, ((moebius k : ℤ) : ℝ) := by
    unfold coprimeLatticeBoxSet
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hmob : (∑ k ∈ (Nat.gcd p.1 p.2).divisors, (moebius k : ℤ)) =
        if Nat.gcd p.1 p.2 = 1 then 1 else 0 := by
      have hmz := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd p.1 p.2)
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hmz
      rw [← hmz]
      rw [Nat.sum_divisorsAntidiagonal (f := fun x y => moebius x * ((zeta : ArithmeticFunction ℤ) y))]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hdiv_ne : Nat.gcd p.1 p.2 / k ≠ 0 := by
        have hkd := Nat.dvd_of_mem_divisors hk
        have hg_ne := (Nat.mem_divisors.mp hk).2
        exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hg_ne) hkd)
          (Nat.pos_of_dvd_of_pos hkd (Nat.pos_of_ne_zero hg_ne))).ne'
      simp [ArithmeticFunction.zeta_apply, hdiv_ne]
    have hmobR : (∑ k ∈ (Nat.gcd p.1 p.2).divisors, ((moebius k : ℤ) : ℝ)) =
        if Nat.gcd p.1 p.2 = 1 then (1 : ℝ) else 0 := by
      have := congrArg (Int.cast (R := ℝ)) hmob
      push_cast at this
      simpa using this
    rw [hmobR]
    unfold Nat.Coprime
    split_ifs <;> simp
  rw [hstep1]
  -- Swap sum over p in latticeBoxSet N d r and k in Icc 1 N.
  have hswap : (∑ p ∈ latticeBoxSet N d r,
        ∑ k ∈ (Nat.gcd p.1 p.2).divisors, ((moebius k : ℤ) : ℝ)) =
      ∑ p ∈ latticeBoxSet N d r,
        ∑ k ∈ Finset.Icc 1 N, if k ∣ p.1 ∧ k ∣ p.2 then ((moebius k : ℤ) : ℝ) else 0 := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp_box := (Finset.mem_filter.mp hp).1
    have hp1_mem := Finset.mem_Icc.mp (Finset.mem_product.mp hp_box).1
    have hg_pos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hk_dvd, _⟩
      have hka : k ∣ p.1 := dvd_trans hk_dvd (Nat.gcd_dvd_left p.1 p.2)
      have hkb : k ∣ p.2 := dvd_trans hk_dvd (Nat.gcd_dvd_right p.1 p.2)
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hka (by omega)
      have hkN : k ≤ N := le_trans (Nat.le_of_dvd (by omega) hka) hp1_mem.2
      exact ⟨⟨hk1, hkN⟩, hka, hkb⟩
    · rintro ⟨_, hka, hkb⟩
      exact ⟨Nat.dvd_gcd hka hkb, hg_pos.ne'⟩
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  exact_mod_cast card_latticeBoxSet_filter_dvd N d k hd hk_pos r

/-! ## Section 3: Coprime Lattice Density Series and Prime Factorization -/

/-- The local coprime lattice density series:
    c_cop(d) = sum_{k >= 1} mu(k) * gcd(k, d) / (k^2 * d). -/
noncomputable def coprimeLatticeDensity (d : ℕ) : ℝ :=
  ∑' k : ℕ, if k = 0 then 0 else ((moebius k : ℤ) : ℝ) * (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))

lemma abs_moebius_le_one (k : ℕ) : |((moebius k : ℤ) : ℝ)| ≤ 1 := by
  have h1 : |((moebius k : ℤ) : ℝ)| = ((|moebius k| : ℤ) : ℝ) := by simp
  rw [h1]
  have hz : |moebius k| ≤ 1 := by
    by_cases hsq : Squarefree k
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      rcases neg_one_pow_eq_or (R := ℤ) (cardFactors k) with h | h <;> rw [h] <;> norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
  exact_mod_cast hz

lemma summable_coprimeLatticeDensity (d : ℕ) :
    Summable (fun k : ℕ =>
      if k = 0 then (0 : ℝ) else ((moebius k : ℤ) : ℝ) * (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  refine Summable.of_norm_bounded hbase (fun k => ?_)
  rw [Real.norm_eq_abs]
  split_ifs with hk0
  · simp
  · by_cases hd0 : d = 0
    · subst hd0; simp
    · have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hgcd_le : (Nat.gcd k d : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.gcd_le_right k (Nat.pos_of_ne_zero hd0)
      have hgcd_abs : |(Nat.gcd k d : ℝ)| = (Nat.gcd k d : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, abs_mul, hgcd_abs,
          abs_of_pos (show (0 : ℝ) < (k : ℝ) ^ 2 * (d : ℝ) by positivity)]
      have hnum : |((moebius k : ℤ) : ℝ)| * (Nat.gcd k d : ℝ) ≤ 1 * (d : ℝ) :=
        mul_le_mul (abs_moebius_le_one k) hgcd_le (Nat.cast_nonneg _) (by norm_num)
      calc |((moebius k : ℤ) : ℝ)| * (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))
          ≤ (1 * (d : ℝ)) / ((k : ℝ) ^ 2 * (d : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 / (k : ℝ) ^ 2 := by field_simp [hd_pos.ne', hk_pos.ne']

/-- Telescoping upper bound on the tail sum_{k > N} 1 / k^2 <= 1 / N (for N >= 1) and <= 2 / (N + 1). -/
lemma tsum_inv_sq_tail_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, if N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤ 2 / (N : ℝ) := by
  have hbase : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hs_tail : Summable (fun k : ℕ => if N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs <;> [exact le_rfl; exact by positivity]) hbase
  -- Bound each finite sum over range M by 2 / N using 1/k^2 <= 1/((k-1)*k) = 1/(k-1) - 1/k for k >= 2.
  have hpart : ∀ M : ℕ, (∑ k ∈ Finset.range M,
      if N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) ≤ 2 / (N : ℝ) := by
    intro M
    have htele : ∀ K : ℕ, (∑ k ∈ Finset.Ico (N + 1) (N + 1 + K),
        (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) = 1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ m ihm =>
        rw [show N + 1 + (m + 1) = (N + 1 + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ihm]
        push_cast
        have h1 : (N : ℝ) + 1 + (m : ℝ) - 1 = (N : ℝ) + (m : ℝ) := by ring
        have h2 : (N : ℝ) + 1 + (m : ℝ) = (N : ℝ) + ((m : ℝ) + 1) := by ring
        rw [h1, h2]
        ring
    by_cases hMN : M ≤ N + 1
    · have hzero : (∑ k ∈ Finset.range M, if N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero (fun k hk => by
          have := Finset.mem_range.mp hk
          rw [ite_eq_right_iff.mpr (fun h => by omega)])
      rw [hzero]; positivity
    · have hsub : (∑ k ∈ Finset.range M, if N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) =
          ∑ k ∈ Finset.Ico (N + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [hsub]
      let K := M - (N + 1)
      have hM_eq : M = N + 1 + K := by omega
      rw [hM_eq]
      have hterm : ∀ k ∈ Finset.Ico (N + 1) (N + 1 + K),
          (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
        intro k hk
        have hk2 : 2 ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
        have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
        have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
          field_simp [hkm1.ne', hkpos.ne']; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      calc (∑ k ∈ Finset.Ico (N + 1) (N + 1 + K), (1 : ℝ) / (k : ℝ) ^ 2)
          ≤ ∑ k ∈ Finset.Ico (N + 1) (N + 1 + K), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ) := htele K
        _ ≤ 1 / (N : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) by positivity]
        _ ≤ 2 / (N : ℝ) := by
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
            exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
  exact Real.tsum_le_of_sum_range_le (fun k => by split_ifs <;> positivity) hpart

/-- Strict positivity of the coprime density constant c_cop(1) = 1 / zeta(2) >= 1 / 4 > 0. -/
theorem coprimeLatticeDensity_one_pos : 0 < coprimeLatticeDensity 1 := by
  have hsum := summable_coprimeLatticeDensity 1
  -- Split off k = 0, 1, 2 and bound the remaining tail k >= 3 by 1 / 2 via telescoping!
  let f : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((moebius k : ℤ) : ℝ) * (Nat.gcd k 1 : ℝ) / ((k : ℝ) ^ 2 * ((1 : ℕ) : ℝ))
  change Summable f at hsum
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by simp [f]
  have hf2 : f 2 = -1 / 4 := by
    simp only [f, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.gcd_one_right,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    norm_num
  have hsplit := hsum.sum_add_tsum_nat_add 3
  have hsum3 : (∑ k ∈ Finset.range 3, f k) = 3 / 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hf0, hf1, hf2]
    norm_num
  have htail_abs : |∑' k : ℕ, f (k + 3)| ≤ 1 / 2 := by
    have hsum_shift : Summable (fun k : ℕ => f (k + 3)) := hsum.comp_injective (add_left_injective 3)
    have htele_sum : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) := by
      have hbase : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2) ^ 2) := by
        have h2 := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
        have hsh := h2.comp_injective (add_left_injective 2)
        exact hsh.congr (fun k => by dsimp [Function.comp]; push_cast; rfl)
      refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hbase.mul_left 2)
      · have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        have : 1 / ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 2) := one_div_le_one_div_of_le h1 (by linarith)
        linarith
      · have h1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have h2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        have hdiff : 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) = 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) := by
          field_simp [h1.ne', h2.ne']; ring
        rw [hdiff]
        have hsq : ((k : ℝ) + 2) ^ 2 ≤ ((k : ℝ) + 2) * ((k : ℝ) + 3) := by nlinarith
        have hle1 : 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) ≤ 1 / ((k : ℝ) + 2) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hsq
        linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 2) ^ 2 by positivity]
    have hbound_term : ∀ k : ℕ, |f (k + 3)| ≤ 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) := by
      intro k
      dsimp only [f]
      rw [ite_eq_right_iff.mpr (fun h => by omega), Nat.gcd_one_right, Nat.cast_one, mul_one, mul_one]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < ((k + 3 : ℕ) : ℝ) ^ 2 by positivity)]
      have h1 : |((moebius (k + 3) : ℤ) : ℝ)| / ((k + 3 : ℕ) : ℝ) ^ 2 ≤ 1 / ((k : ℝ) + 3) ^ 2 := by
        push_cast
        exact div_le_div_of_nonneg_right (abs_moebius_le_one (k + 3)) (by positivity)
      have h2 : (1 : ℝ) / ((k : ℝ) + 3) ^ 2 ≤ 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h3 : 1 / (((k : ℝ) + 2) * ((k : ℝ) + 3)) = 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) := by
        have ha : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hb : (0 : ℝ) < (k : ℝ) + 3 := by positivity
        field_simp [ha.ne', hb.ne']; ring
      linarith
    have htele_val : (∑' k : ℕ, ((1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3))) ≤ 1 / 2 := by
      refine Real.tsum_le_of_sum_range_le (fun k => ?_) (fun M => ?_)
      · have : 1 / ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      · have hsum_tele : (∑ k ∈ Finset.range M, ((1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3))) =
            1 / 2 - 1 / ((M : ℝ) + 2) := by
          induction M with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm]; push_cast; ring
        rw [hsum_tele]
        linarith [show (0 : ℝ) ≤ 1 / ((M : ℝ) + 2) by positivity]
    have habs_le : |∑' k : ℕ, f (k + 3)| ≤ ∑' k : ℕ, |f (k + 3)| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_shift.norm
    have htsum_le : (∑' k : ℕ, |f (k + 3)|) ≤ ∑' k : ℕ, ((1 : ℝ) / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) :=
      Summable.tsum_le_tsum hbound_term hsum_shift.abs htele_sum
    linarith
  have hval : coprimeLatticeDensity 1 = 3 / 4 + ∑' k : ℕ, f (k + 3) := by
    change ∑' k : ℕ, f k = _
    rw [← hsplit, hsum3]
  have hge : -(1 / 2 : ℝ) ≤ ∑' k : ℕ, f (k + 3) := (abs_le.mp htail_abs).1
  linarith

/-- Prime-step identity for coprimeLatticeDensity: if p is prime and p does not divide m > 0,
    then c_cop(p * m) = c_cop(m) / (p + 1). -/
theorem coprimeLatticeDensity_mul_prime {p m : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ m) (hm : 0 < m) :
    coprimeLatticeDensity (p * m) = coprimeLatticeDensity m / ((p : ℝ) + 1) := by
  let f : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((moebius k : ℤ) : ℝ) * (Nat.gcd k m : ℝ) / ((k : ℝ) ^ 2 * (m : ℝ))
  let g : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((moebius k : ℤ) : ℝ) * (Nat.gcd k (p * m) : ℝ) / ((k : ℝ) ^ 2 * ((p * m : ℕ) : ℝ))
  have hf_sum : Summable f := summable_coprimeLatticeDensity m
  have hg_sum : Summable g := summable_coprimeLatticeDensity (p * m)
  let f_ndvd : ℕ → ℝ := fun k => if p ∣ k then 0 else f k
  let f_dvd : ℕ → ℝ := fun k => if p ∣ k then f k else 0
  let g_ndvd : ℕ → ℝ := fun k => if p ∣ k then 0 else g k
  let g_dvd : ℕ → ℝ := fun k => if p ∣ k then g k else 0
  have hf_ndvd_sum : Summable f_ndvd :=
    Summable.of_norm_bounded hf_sum.norm (fun k => by
      dsimp [f_ndvd]; split_ifs <;> simp)
  have hf_dvd_sum : Summable f_dvd :=
    Summable.of_norm_bounded hf_sum.norm (fun k => by
      dsimp [f_dvd]; split_ifs <;> simp)
  have hg_ndvd_sum : Summable g_ndvd :=
    Summable.of_norm_bounded hg_sum.norm (fun k => by
      dsimp [g_ndvd]; split_ifs <;> simp)
  have hg_dvd_sum : Summable g_dvd :=
    Summable.of_norm_bounded hg_sum.norm (fun k => by
      dsimp [g_dvd]; split_ifs <;> simp)
  -- Split f = f_ndvd + f_dvd and g = g_ndvd + g_dvd.
  have hf_split : (∑' k : ℕ, f k) = (∑' k : ℕ, f_ndvd k) + (∑' k : ℕ, f_dvd k) := by
    rw [← hf_ndvd_sum.tsum_add hf_dvd_sum]
    refine tsum_congr (fun k => ?_)
    dsimp [f_ndvd, f_dvd]; split_ifs <;> ring
  have hg_split : (∑' k : ℕ, g k) = (∑' k : ℕ, g_ndvd k) + (∑' k : ℕ, g_dvd k) := by
    rw [← hg_ndvd_sum.tsum_add hg_dvd_sum]
    refine tsum_congr (fun k => ?_)
    dsimp [g_ndvd, g_dvd]; split_ifs <;> ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  -- Relation 1: g_ndvd k = (1 / p) * f_ndvd k for all k.
  have hg_ndvd_eq : ∀ k : ℕ, g_ndvd k = (1 / (p : ℝ)) * f_ndvd k := by
    intro k
    dsimp [g_ndvd, f_ndvd, g, f]
    split_ifs with hpk hk0
    · ring
    · ring
    · have hcop_pk : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr hpk).symm
      have hgcd : Nat.gcd k (p * m) = Nat.gcd k m := by
        rw [Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel m hcop_pk.symm, Nat.gcd_comm]
      rw [hgcd]
      push_cast
      ring
  -- Relation 2: sum f_dvd = (-1 / p^2) * sum f_ndvd via reindexing k = p * j.
  have hf_dvd_eq : (∑' k : ℕ, f_dvd k) = (-1 / (p : ℝ) ^ 2) * (∑' j : ℕ, f_ndvd j) := by
    rw [← tsum_mul_left]
    have hbij : (∑' k : ℕ, f_dvd k) = ∑' j : ℕ, f_dvd (p * j) := by
      refine (Function.Injective.tsum_eq (f := f_dvd) (g := fun j => p * j)
        (mul_right_injective₀ hp.ne_zero) ?_).symm
      intro k hk
      by_contra hnot
      have hnd : ¬ p ∣ k := by rintro ⟨j, rfl⟩; exact hnot ⟨j, rfl⟩
      exact hk (by simp [f_dvd, hnd])
    rw [hbij]
    refine tsum_congr (fun j => ?_)
    dsimp [f_dvd, f_ndvd, f]
    rw [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right p j) h)]
    by_cases hpj : p ∣ j
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpj h), mul_zero]
      by_cases hj0 : j = 0
      · simp [hj0]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (mul_ne_zero hp.ne_zero hj0))]
        have hnot_sqf : ¬ Squarefree (p * j) := by
          intro hsq
          have hpp : p * p ∣ p * j := mul_dvd_mul_left p hpj
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sqf]
        simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpj)]
      have hj0 : j ≠ 0 := fun h => hpj (h ▸ dvd_zero p)
      rw [ite_eq_right_iff.mpr (fun h => absurd h (mul_ne_zero hp.ne_zero hj0)),
          ite_eq_right_iff.mpr (fun h => absurd h hj0)]
      have hcop_pj : Nat.Coprime p j := hp.coprime_iff_not_dvd.mpr hpj
      have hmob_mul : moebius (p * j) = -moebius j := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pj,
            ArithmeticFunction.moebius_apply_prime hp]
        ring
      have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
      have hgcd : Nat.gcd (p * j) m = Nat.gcd j m :=
        Nat.Coprime.gcd_mul_left_cancel j hcop_pm
      rw [hmob_mul, hgcd]
      push_cast
      field_simp [hp_pos.ne']
  -- Relation 3: sum g_dvd = (-1 / p^2) * sum f_ndvd via reindexing k = p * j.
  have hg_dvd_eq : (∑' k : ℕ, g_dvd k) = (-1 / (p : ℝ) ^ 2) * (∑' j : ℕ, f_ndvd j) := by
    rw [← tsum_mul_left]
    have hbij : (∑' k : ℕ, g_dvd k) = ∑' j : ℕ, g_dvd (p * j) := by
      refine (Function.Injective.tsum_eq (f := g_dvd) (g := fun j => p * j)
        (mul_right_injective₀ hp.ne_zero) ?_).symm
      intro k hk
      by_contra hnot
      have hnd : ¬ p ∣ k := by rintro ⟨j, rfl⟩; exact hnot ⟨j, rfl⟩
      exact hk (by simp [g_dvd, hnd])
    rw [hbij]
    refine tsum_congr (fun j => ?_)
    dsimp [g_dvd, f_ndvd, g, f]
    rw [ite_eq_left_iff.mpr (fun h => absurd (dvd_mul_right p j) h)]
    by_cases hpj : p ∣ j
    · rw [ite_eq_left_iff.mpr (fun h => absurd hpj h), mul_zero]
      by_cases hj0 : j = 0
      · simp [hj0]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h (mul_ne_zero hp.ne_zero hj0))]
        have hnot_sqf : ¬ Squarefree (p * j) := by
          intro hsq
          have hpp : p * p ∣ p * j := mul_dvd_mul_left p hpj
          exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sqf]
        simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hpj)]
      have hj0 : j ≠ 0 := fun h => hpj (h ▸ dvd_zero p)
      rw [ite_eq_right_iff.mpr (fun h => absurd h (mul_ne_zero hp.ne_zero hj0)),
          ite_eq_right_iff.mpr (fun h => absurd h hj0)]
      have hcop_pj : Nat.Coprime p j := hp.coprime_iff_not_dvd.mpr hpj
      have hmob_mul : moebius (p * j) = -moebius j := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pj,
            ArithmeticFunction.moebius_apply_prime hp]
        ring
      have hgcd : Nat.gcd (p * j) (p * m) = p * Nat.gcd j m := Nat.gcd_mul_left p j m
      rw [hmob_mul, hgcd]
      push_cast
      field_simp [hp_pos.ne']
  -- Combine Relations 1, 2, 3!
  let S := ∑' k : ℕ, f_ndvd k
  have hcm : coprimeLatticeDensity m = (1 - 1 / (p : ℝ) ^ 2) * S := by
    change ∑' k : ℕ, f k = _
    rw [hf_split, hf_dvd_eq]
    dsimp [S]; ring
  have hcpm : coprimeLatticeDensity (p * m) = (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) * S := by
    change ∑' k : ℕ, g k = _
    rw [hg_split, hg_dvd_eq]
    have h1 : (∑' k : ℕ, g_ndvd k) = (1 / (p : ℝ)) * S := by
      rw [← tsum_mul_left]
      exact tsum_congr hg_ndvd_eq
    rw [h1]
    dsimp [S]; ring
  rw [hcm, hcpm]
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hp_pos.ne', hp1_ne]
  ring

/-- Product formula for coprimeLatticeDensity on squarefree integers. -/
theorem coprimeLatticeDensity_eq_of_squarefree {d : ℕ} (hd : Squarefree d) :
    coprimeLatticeDensity d =
      coprimeLatticeDensity 1 * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) + 1)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases hd1 : d = 1
    · subst hd1; simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨m, rfl⟩ := hpd
      have hm0 : m ≠ 0 := fun h => hd0 (by simp [h])
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hpndvd : ¬ p ∣ m := by
        intro hpm
        exact hp.ne_one (Nat.isUnit_iff.mp (hd p (mul_dvd_mul_left p hpm)))
      have hm_sqf : Squarefree m := hd.of_mul_right
      have hm_lt : m < p * m := by
        have hp2 := hp.two_le; nlinarith
      rw [coprimeLatticeDensity_mul_prime hp hpndvd hm_pos, ih m hm_lt hm_sqf hm0]
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
        ext q; simp
      have hp_not_mem : p ∉ m.primeFactors := by
        simp [Nat.mem_primeFactors, hpndvd]
      rw [hpf, Finset.prod_insert hp_not_mem]
      ring

/-! ## Section 4: Type I Density and Explicit Per-Modulus Equidistribution -/

/-- The multiplicative Type I local density g(d) = rho(d) * prod_{p | d} 1 / (p + 1). -/
noncomputable def typeIDensity (d : ℕ) : ℝ :=
  (rhoCubic d : ℝ) * ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) + 1))

lemma typeIDensity_nonneg (d : ℕ) : 0 ≤ typeIDensity d := by
  unfold typeIDensity
  exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg (fun _ _ => by positivity))

lemma typeIDensity_prime {p : ℕ} (hp : p.Prime) :
    typeIDensity p = (rhoCubic p : ℝ) / ((p : ℝ) + 1) := by
  unfold typeIDensity
  rw [hp.primeFactors, Finset.prod_singleton]
  ring

lemma typeIDensity_prime_lt_one {p : ℕ} (hp : p.Prime) : typeIDensity p < 1 := by
  rw [typeIDensity_prime hp, div_lt_one (by positivity)]
  by_cases hp5 : 5 ≤ p
  · have hle : (rhoCubic p : ℝ) ≤ 3 := by exact_mod_cast rhoCubic_le_three_of_prime hp
    have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    linarith
  · have hp2 := hp.two_le
    have hcases : p = 2 ∨ p = 3 := by
      have : p = 2 ∨ p = 3 ∨ p = 4 := by omega
      rcases this with rfl | rfl | rfl
      · left; rfl
      · right; rfl
      · exact absurd hp (by decide)
    rcases hcases with rfl | rfl
    · rw [rhoCubic_two]; norm_num
    · rw [rhoCubic_three]; norm_num

lemma typeIDensity_mul_of_coprime {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    typeIDensity (m * n) = typeIDensity m * typeIDensity n := by
  unfold typeIDensity
  rw [rhoCubic_mul_of_coprime hcop, Nat.cast_mul, Nat.primeFactors_mul hm hn]
  have hdisj : Disjoint m.primeFactors n.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpm hpn
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hdm := Nat.dvd_of_mem_primeFactors hpm
    have hdn := Nat.dvd_of_mem_primeFactors hpn
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdm hdn)
  rw [Finset.prod_union hdisj]
  ring

/-- Harmonic sum bound: sum_{k = 1}^N 1 / k <= log N + 1 for N >= 1. -/
lemma sum_inv_Icc_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have hstep := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        have hlog_neg : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) =
            -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog_neg] at hstep
        have hident : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1_pos.ne']; ring
        linarith
      linarith

/-- Explicit single-root coprime lattice box asymptotic:
    |#(coprimeLatticeBoxSet N d r) - c_cop(d) * N^2| <= 3 * N * (log N + 2) for N >= 1, d >= 1. -/
theorem abs_coprimeLatticeBoxSet_card_sub_le (N d : ℕ) (hN : 1 ≤ N) (hd : 0 < d) (r : ℤ) :
    |((coprimeLatticeBoxSet N d r).card : ℝ) - coprimeLatticeDensity d * (N : ℝ) ^ 2| ≤
      3 * (N : ℝ) * (Real.log (N : ℝ) + 2) := by
  rw [coprimeLatticeBoxSet_card_eq_moebius_sum N d hd r]
  let f : ℕ → ℝ := fun k =>
    if k = 0 then 0 else ((moebius k : ℤ) : ℝ) * (Nat.gcd k d : ℝ) / ((k : ℝ) ^ 2 * (d : ℝ))
  have hf_sum : Summable f := summable_coprimeLatticeDensity d
  have hsplit := hf_sum.sum_add_tsum_nat_add (N + 1)
  have hsum_Icc : (∑ k ∈ Finset.range (N + 1), f k) = ∑ k ∈ Finset.Icc 1 N, f k := by
    rw [Finset.range_eq_Ico]
    have h0 : Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp [f]
  have hdens : coprimeLatticeDensity d * (N : ℝ) ^ 2 =
      (∑ k ∈ Finset.Icc 1 N, f k * (N : ℝ) ^ 2) + (∑' k : ℕ, f (k + (N + 1))) * (N : ℝ) ^ 2 := by
    change (∑' k : ℕ, f k) * (N : ℝ) ^ 2 = _
    rw [← hsplit, hsum_Icc, add_mul, Finset.sum_mul]
  rw [hdens]
  -- Bound main-sum difference over k in [1, N] by 3 * N * (log N + 1).
  have hmain_err : |(∑ k ∈ Finset.Icc 1 N,
        ((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ)) -
      (∑ k ∈ Finset.Icc 1 N, f k * (N : ℝ) ^ 2)| ≤ 3 * (N : ℝ) * (Real.log (N : ℝ) + 1) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc 1 N,
            (((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ) -
              f k * (N : ℝ) ^ 2)|
        ≤ ∑ k ∈ Finset.Icc 1 N,
            |((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ) -
              f k * (N : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (3 * (N : ℝ)) * (1 / (k : ℝ)) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk0 : k ≠ 0 := by omega
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          have hg_pos : 0 < Nat.gcd k d := Nat.gcd_pos_of_pos_left d (by omega)
          have hg_dvd_d : Nat.gcd k d ∣ d := Nat.gcd_dvd_right k d
          have hdg_pos : 0 < d / Nat.gcd k d := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
          have hdg_R : ((d / Nat.gcd k d : ℕ) : ℝ) = (d : ℝ) / (Nat.gcd k d : ℝ) := by
            have hmul : (d / Nat.gcd k d) * Nat.gcd k d = d := Nat.div_mul_cancel hg_dvd_d
            have hmulR : ((d / Nat.gcd k d : ℕ) : ℝ) * (Nat.gcd k d : ℝ) = (d : ℝ) := by
              exact_mod_cast hmul
            have hgR_ne : (Nat.gcd k d : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
            rw [eq_div_iff hgR_ne]
            exact hmulR
          have hfk_eq : f k * (N : ℝ) ^ 2 =
              ((moebius k : ℤ) : ℝ) * (((N : ℝ) / (k : ℝ)) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ)) := by
            dsimp [f]
            rw [ite_eq_right_iff.mpr (fun h => absurd h hk0), hdg_R]
            have hgR_ne : (Nat.gcd k d : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
            field_simp [hk_pos.ne', hd_pos.ne', hgR_ne]
          rw [hfk_eq, ← mul_sub, abs_mul]
          have hbox := abs_latticeBoxSet_card_sub_le (N / k) (d / Nat.gcd k d) hdg_pos r
          have hq_le : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
            rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self N k
          have hq_ge : (N : ℝ) / (k : ℝ) - 1 ≤ ((N / k : ℕ) : ℝ) := by
            have hlt : N < (N / k + 1) * k := by
              have := Nat.div_add_mod N k; have := Nat.mod_lt N (by omega : 0 < k); nlinarith
            have hltR : (N : ℝ) < ((N / k : ℕ) + 1) * (k : ℝ) := by exact_mod_cast hlt
            rw [sub_le_iff_le_add]
            exact (div_le_iff₀ hk_pos).mpr hltR.le
          have hsq_err : |((N / k : ℕ) : ℝ) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ) -
              ((N : ℝ) / (k : ℝ)) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ)| ≤ 2 * (N : ℝ) / (k : ℝ) := by
            rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < ((d / Nat.gcd k d : ℕ) : ℝ) by exact_mod_cast hdg_pos)]
            have hdg_ge1 : (1 : ℝ) ≤ ((d / Nat.gcd k d : ℕ) : ℝ) := by exact_mod_cast hdg_pos
            have hdiff_sq : |((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / (k : ℝ)) ^ 2| ≤
                2 * (N : ℝ) / (k : ℝ) := by
              have hfac : ((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / (k : ℝ)) ^ 2 =
                  (((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ)) *
                    (((N / k : ℕ) : ℝ) + (N : ℝ) / (k : ℝ)) := by ring
              rw [hfac, abs_mul]
              have h1 : |((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ)| ≤ 1 := by
                rw [abs_le]; constructor <;> linarith
              have h2 : |((N / k : ℕ) : ℝ) + (N : ℝ) / (k : ℝ)| ≤ 2 * (N : ℝ) / (k : ℝ) := by
                rw [abs_of_nonneg (by positivity)]
                linarith [show (N : ℝ) / (k : ℝ) + (N : ℝ) / (k : ℝ) = 2 * (N : ℝ) / (k : ℝ) by ring]
              calc |((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ)| * |((N / k : ℕ) : ℝ) + (N : ℝ) / (k : ℝ)|
                  ≤ 1 * (2 * (N : ℝ) / (k : ℝ)) :=
                    mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
                _ = 2 * (N : ℝ) / (k : ℝ) := one_mul _
            calc |((N / k : ℕ) : ℝ) ^ 2 - ((N : ℝ) / (k : ℝ)) ^ 2| / ((d / Nat.gcd k d : ℕ) : ℝ)
                ≤ (2 * (N : ℝ) / (k : ℝ)) / 1 :=
                  div_le_div₀ (by positivity) hdiff_sq (by norm_num) hdg_ge1
              _ = 2 * (N : ℝ) / (k : ℝ) := div_one _
          have htri : |((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ) -
              ((N : ℝ) / (k : ℝ)) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ)| ≤
              3 * (N : ℝ) / (k : ℝ) := by
            have hsub_tri := abs_sub_le
              ((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ)
              (((N / k : ℕ) : ℝ) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ))
              (((N : ℝ) / (k : ℝ)) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ))
            linarith [show (N : ℝ) / (k : ℝ) + 2 * (N : ℝ) / (k : ℝ) = 3 * (N : ℝ) / (k : ℝ) by ring]
          calc |((moebius k : ℤ) : ℝ)| * |((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ) -
                  ((N : ℝ) / (k : ℝ)) ^ 2 / ((d / Nat.gcd k d : ℕ) : ℝ)|
              ≤ 1 * (3 * (N : ℝ) / (k : ℝ)) :=
                mul_le_mul (abs_moebius_le_one k) htri (abs_nonneg _) (by norm_num)
            _ = (3 * (N : ℝ)) * (1 / (k : ℝ)) := by ring
      _ = (3 * (N : ℝ)) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (3 * (N : ℝ)) * (Real.log (N : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one N hN) (by positivity)
  -- Bound tail error |(sum_{k > N} f k) * N^2| <= 2 * N.
  have htail_err : |(∑' k : ℕ, f (k + (N + 1))) * (N : ℝ) ^ 2| ≤ 2 * (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ))]
    have hshift : Summable (fun k : ℕ => f (k + (N + 1))) :=
      hf_sum.comp_injective (add_left_injective (N + 1))
    have habs_tsum : |∑' k : ℕ, f (k + (N + 1))| ≤ ∑' k : ℕ, |f (k + (N + 1))| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hshift.norm
    have htail_eq : (∑' k : ℕ, if N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0) =
        ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
      refine (Function.Injective.tsum_eq (f := fun k => if N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0)
        (g := fun k => k + (N + 1)) (add_left_injective (N + 1)) ?_).symm.trans
        (tsum_congr (fun k => by rw [ite_eq_left_iff.mpr (fun h => by omega)]))
      intro k hk
      by_contra hnot
      have hle : k ≤ N := by
        by_contra hgt; push Not at hgt
        exact hnot ⟨k - (N + 1), by dsimp only; omega⟩
      exact hk (by dsimp only; rw [ite_eq_right_iff.mpr (fun h => by omega)])
    have hterm_le : ∀ k : ℕ, |f (k + (N + 1))| ≤ (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
      intro k
      dsimp [f]
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      have hk_pos : (0 : ℝ) < ((k + (N + 1) : ℕ) : ℝ) := by positivity
      have hgcd_le : (Nat.gcd (k + (N + 1)) d : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.gcd_le_right _ hd
      have hgcd_abs : |(Nat.gcd (k + (N + 1)) d : ℝ)| = (Nat.gcd (k + (N + 1)) d : ℝ) :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [abs_div, abs_mul, hgcd_abs,
          abs_of_pos (show (0 : ℝ) < ((k + (N + 1) : ℕ) : ℝ) ^ 2 * (d : ℝ) by positivity)]
      have hnum : |((moebius (k + (N + 1)) : ℤ) : ℝ)| * (Nat.gcd (k + (N + 1)) d : ℝ) ≤ 1 * (d : ℝ) :=
        mul_le_mul (abs_moebius_le_one _) hgcd_le (Nat.cast_nonneg _) (by norm_num)
      calc |((moebius (k + (N + 1)) : ℤ) : ℝ)| * (Nat.gcd (k + (N + 1)) d : ℝ) /
              (((k + (N + 1) : ℕ) : ℝ) ^ 2 * (d : ℝ))
          ≤ (1 * (d : ℝ)) / (((k + (N + 1) : ℕ) : ℝ) ^ 2 * (d : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = 1 / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by field_simp [hd_pos.ne', hk_pos.ne']
    have hsum_inv_sh : Summable (fun k : ℕ => (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective (N + 1))
    have htail_le : |∑' k : ℕ, f (k + (N + 1))| ≤ 2 / (N : ℝ) := by
      calc |∑' k : ℕ, f (k + (N + 1))|
          ≤ ∑' k : ℕ, |f (k + (N + 1))| := habs_tsum
        _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 :=
            Summable.tsum_le_tsum hterm_le hshift.abs hsum_inv_sh
        _ = ∑' k : ℕ, if N < k then (1 : ℝ) / (k : ℝ) ^ 2 else 0 := htail_eq.symm
        _ ≤ 2 / (N : ℝ) := tsum_inv_sq_tail_le N hN
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    calc |∑' k : ℕ, f (k + (N + 1))| * (N : ℝ) ^ 2
        ≤ (2 / (N : ℝ)) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right htail_le (sq_nonneg _)
      _ = 2 * (N : ℝ) := by field_simp [hN_ne]
  -- Combine main error and tail error via triangle inequality.
  have hsub_eq :
      (∑ k ∈ Finset.Icc 1 N,
          ((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ)) -
        ((∑ k ∈ Finset.Icc 1 N, f k * (N : ℝ) ^ 2) + (∑' k : ℕ, f (k + (N + 1))) * (N : ℝ) ^ 2) =
      ((∑ k ∈ Finset.Icc 1 N,
          ((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ)) -
        (∑ k ∈ Finset.Icc 1 N, f k * (N : ℝ) ^ 2)) -
        (∑' k : ℕ, f (k + (N + 1))) * (N : ℝ) ^ 2 := by ring
  rw [hsub_eq]
  have htri := abs_sub
    ((∑ k ∈ Finset.Icc 1 N,
        ((moebius k : ℤ) : ℝ) * ((latticeBoxSet (N / k) (d / Nat.gcd k d) r).card : ℝ)) -
      (∑ k ∈ Finset.Icc 1 N, f k * (N : ℝ) ^ 2))
    ((∑' k : ℕ, f (k + (N + 1))) * (N : ℝ) ^ 2)
  linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]

/-- Main Per-Modulus Type I Equidistribution Theorem for squarefree d:
    |#(coprimeCubicDivSet N d) - c_cop(1) * typeIDensity d * N^2| <= 3 * rhoCubic d * N * (log N + 2). -/
theorem abs_coprimeCubicDivSet_card_sub_le {N d : ℕ} (hN : 1 ≤ N) (hd : Squarefree d) :
    |((coprimeCubicDivSet N d).card : ℝ) -
        coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2| ≤
      3 * (rhoCubic d : ℝ) * (N : ℝ) * (Real.log (N : ℝ) + 2) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have : NeZero d := ⟨hd0⟩
  rw [coprimeCubicDivSet_card_eq_sum N d, Nat.cast_sum]
  have hmain : coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2 =
      ∑ _r ∈ cubicCongRoots d, coprimeLatticeDensity d * (N : ℝ) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← rhoCubic_eq_card, coprimeLatticeDensity_eq_of_squarefree hd]
    unfold typeIDensity
    ring
  rw [hmain, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ cubicCongRoots d,
          (((coprimeLatticeBoxSet N d (r.val : ℤ)).card : ℝ) -
            coprimeLatticeDensity d * (N : ℝ) ^ 2)|
      ≤ ∑ r ∈ cubicCongRoots d,
          |((coprimeLatticeBoxSet N d (r.val : ℤ)).card : ℝ) -
            coprimeLatticeDensity d * (N : ℝ) ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ cubicCongRoots d, (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) :=
        Finset.sum_le_sum (fun r _ => abs_coprimeLatticeBoxSet_card_sub_le N d hN hd_pos (r.val : ℤ))
    _ = ((cubicCongRoots d).card : ℝ) * (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = 3 * (rhoCubic d : ℝ) * (N : ℝ) * (Real.log (N : ℝ) + 2) := by
        rw [← rhoCubic_eq_card]; ring

/-! ## Section 5: Divisor-3 Bound on rhoCubic and Averaged Type I Error -/

/-- The 3-fold divisor function tau_3(n) = sum_{a | n} tau(n / a). -/
def tau3 (n : ℕ) : ℕ :=
  ∑ a ∈ n.divisors, (n / a).divisors.card

lemma tau3_one : tau3 1 = 1 := by decide

lemma tau3_prime {p : ℕ} (hp : p.Prime) : tau3 p = 3 := by
  unfold tau3
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos]
  rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
  simp

lemma tau3_mul_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    tau3 (m * n) = tau3 m * tau3 n := by
  by_cases hm : m = 0
  · subst hm; simp [tau3]
  by_cases hn : n = 0
  · subst hn; simp [tau3]
  unfold tau3
  have hprod : (∑ a ∈ m.divisors, (m / a).divisors.card) *
      (∑ b ∈ n.divisors, (n / b).divisors.card) =
      ∑ p ∈ m.divisors ×ˢ n.divisors, (m / p.1).divisors.card * (n / p.2).divisors.card := by
    rw [Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
  rw [hprod]
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_product] at hp
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors hp.1)
      (Nat.dvd_of_mem_divisors hp.2), mul_ne_zero hm hn⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_product] at hp₁ hp₂
    have hd1 : p₁.1 ∣ m := Nat.dvd_of_mem_divisors hp₁.1
    have hd2 : p₂.1 ∣ m := Nat.dvd_of_mem_divisors hp₂.1
    have he1 : p₁.2 ∣ n := Nat.dvd_of_mem_divisors hp₁.2
    have he2 : p₂.2 ∣ n := Nat.dvd_of_mem_divisors hp₂.2
    have hcop1 : Nat.Coprime p₁.1 p₂.2 := (hcop.coprime_dvd_left hd1).coprime_dvd_right he2
    have hcop2 : Nat.Coprime p₂.1 p₁.2 := (hcop.coprime_dvd_left hd2).coprime_dvd_right he1
    have h12 : p₁.1 ∣ p₂.1 := hcop1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p₁.1 p₁.2)
    have h21 : p₂.1 ∣ p₁.1 := hcop2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p₂.1 p₂.2)
    have hf : p₁.1 = p₂.1 := Nat.dvd_antisymm h12 h21
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero hm)
    have hs : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (hf ▸ heq)
    exact Prod.ext hf hs
  · intro d hd
    have hdm : d ∣ m * n := Nat.dvd_of_mem_divisors hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdm
    exact ⟨(a, b), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha, hm⟩, Nat.mem_divisors.mpr ⟨hb, hn⟩⟩, rfl⟩
  · intro p hp
    rw [Finset.mem_product] at hp
    have ham : p.1 ∣ m := Nat.dvd_of_mem_divisors hp.1
    have hbn : p.2 ∣ n := Nat.dvd_of_mem_divisors hp.2
    have hdiv_eq : (m * n) / (p.1 * p.2) = (m / p.1) * (n / p.2) := Nat.mul_div_mul_comm ham hbn
    have hcop_div : Nat.Coprime (m / p.1) (n / p.2) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd ham)).coprime_dvd_right (Nat.div_dvd_of_dvd hbn)
    rw [hdiv_eq, hcop_div.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]

/-- On squarefree d, tau3 d = 3^(omega(d)), hence rhoCubic d <= tau3 d. -/
lemma rhoCubic_le_tau3_of_squarefree {d : ℕ} (hd : Squarefree d) :
    rhoCubic d ≤ tau3 d := by
  have htau : tau3 d = 3 ^ d.primeFactors.card := by
    have hd0 : d ≠ 0 := hd.ne_zero
    induction d using Nat.strongRecOn with
    | ind d ih =>
      by_cases hd1 : d = 1
      · subst hd1; simp [tau3_one]
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
        obtain ⟨m, rfl⟩ := hpd
        have hm0 : m ≠ 0 := fun h => hd0 (by simp [h])
        have hpndvd : ¬ p ∣ m := by
          intro hpm
          exact hp.ne_one (Nat.isUnit_iff.mp (hd p (mul_dvd_mul_left p hpm)))
        have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpndvd
        have hm_sqf : Squarefree m := hd.of_mul_right
        have hm_lt : m < p * m := by have := hp.two_le; nlinarith [Nat.pos_of_ne_zero hm0]
        rw [tau3_mul_of_coprime hcop, tau3_prime hp, ih m hm_lt hm_sqf hm0]
        have hpf : (p * m).primeFactors = insert p m.primeFactors := by
          rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors]
          ext q; simp
        have hp_not_mem : p ∉ m.primeFactors := by simp [Nat.mem_primeFactors, hpndvd]
        rw [hpf, Finset.card_insert_of_notMem hp_not_mem, pow_succ']
  rw [htau]
  exact rhoCubic_le_three_pow_of_squarefree hd

/-- Elementary upper bound on sum_{d=1}^D tau3(d) <= D * (log D + 1)^2 for D >= 1. -/
lemma sum_tau3_Icc_le (D : ℕ) (hD : 1 ≤ D) :
    (∑ d ∈ Finset.Icc 1 D, (tau3 d : ℝ)) ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 := by
  -- Step 1: sum_{d=1}^D tau3(d) = sum_{a=1}^D sum_{b=1}^{D/a} (D / (a * b)).
  have hident : (∑ d ∈ Finset.Icc 1 D, tau3 d) =
      ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D, D / (a * b) := by
    have h1 : ∀ d ∈ Finset.Icc 1 D,
        tau3 d = ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D, if a * b ∣ d then 1 else 0 := by
      intro d hd
      have hd1 := (Finset.mem_Icc.mp hd).1
      have hdD := (Finset.mem_Icc.mp hd).2
      unfold tau3
      have houter : (∑ a ∈ d.divisors, (d / a).divisors.card) =
          ∑ a ∈ Finset.Icc 1 D, if a ∣ d then (d / a).divisors.card else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext a
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨had, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos had (by omega), le_trans (Nat.le_of_dvd (by omega) had) hdD⟩, had⟩
        · rintro ⟨_, had⟩
          exact ⟨had, by omega⟩
      rw [houter]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      have ha1 := (Finset.mem_Icc.mp ha).1
      split_ifs with had
      · rw [Finset.card_eq_sum_ones]
        have hinner : (∑ _b ∈ (d / a).divisors, (1 : ℕ)) =
            ∑ b ∈ Finset.Icc 1 D, if a * b ∣ d then 1 else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext b
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          have hda_pos : 0 < d / a := Nat.div_pos (Nat.le_of_dvd (by omega) had) (by omega)
          constructor
          · rintro ⟨hbda, _⟩
            have hab : a * b ∣ d := by
              obtain ⟨c, hc⟩ := hbda
              refine ⟨c, ?_⟩
              have hmul : a * (d / a) = d := Nat.mul_div_cancel' had
              rw [← hmul, hc]; ring
            have hb_pos : 1 ≤ b := Nat.pos_of_dvd_of_pos hbda hda_pos
            have hb_le : b ≤ D := le_trans (Nat.le_of_dvd hda_pos hbda) (le_trans (Nat.div_le_self d a) hdD)
            exact ⟨⟨hb_pos, hb_le⟩, hab⟩
          · rintro ⟨_, hab⟩
            refine ⟨?_, hda_pos.ne'⟩
            obtain ⟨c, hc⟩ := hab
            refine ⟨c, ?_⟩
            have hmul : a * (d / a) = a * (b * c) := by rw [Nat.mul_div_cancel' had, hc]; ring
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) hmul
        exact hinner
      · symm
        refine Finset.sum_eq_zero (fun b _ => ?_)
        rw [ite_eq_right_iff.mpr (fun hab => absurd (dvd_trans (dvd_mul_right a b) hab) had)]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hab_pos : 0 < a * b := Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [show D / (a * b) = (Finset.Icc 1 (D / (a * b))).card by simp]
    refine Finset.card_bij (fun d _ => d / (a * b)) ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd.2) hab_pos,
        Nat.div_le_div_right hd.1.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_filter] at hd₁ hd₂
      rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
    · intro q hq
      have hq1 := (Finset.mem_Icc.mp hq).1
      have hqD := (Finset.mem_Icc.mp hq).2
      refine ⟨a * b * q, ?_, Nat.mul_div_cancel_left q hab_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right (a * b) q⟩
      calc a * b * q ≤ a * b * (D / (a * b)) := Nat.mul_le_mul_left _ hqD
        _ ≤ D := Nat.mul_div_le D (a * b)
  have hcast : (∑ d ∈ Finset.Icc 1 D, (tau3 d : ℝ)) =
      ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D, ((D / (a * b) : ℕ) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) hident
    push_cast at this
    exact this
  rw [hcast]
  calc ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D, ((D / (a * b) : ℕ) : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D, (D : ℝ) * ((1 / (a : ℝ)) * (1 / (b : ℝ))) := by
        refine Finset.sum_le_sum (fun a ha => Finset.sum_le_sum (fun b hb => ?_))
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ha).1
        have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hb).1
        have hab_pos : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1
        have hle : ((D / (a * b) : ℕ) : ℝ) ≤ (D : ℝ) / ((a * b : ℕ) : ℝ) := by
          rw [le_div_iff₀ hab_pos]
          exact_mod_cast Nat.div_mul_le_self D (a * b)
        push_cast at hle
        linarith [show (D : ℝ) / ((a : ℝ) * (b : ℝ)) = (D : ℝ) * ((1 / (a : ℝ)) * (1 / (b : ℝ))) by
          field_simp [ha_pos.ne', hb_pos.ne']]
    _ = (D : ℝ) * (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) *
          (∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ)) := by
        calc ∑ a ∈ Finset.Icc 1 D, ∑ b ∈ Finset.Icc 1 D, (D : ℝ) * ((1 / (a : ℝ)) * (1 / (b : ℝ)))
            = ∑ a ∈ Finset.Icc 1 D, ((D : ℝ) * (1 / (a : ℝ))) * ∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ) := by
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => by ring)
          _ = (∑ a ∈ Finset.Icc 1 D, (D : ℝ) * (1 / (a : ℝ))) * ∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ) := by
              rw [Finset.sum_mul]
          _ = (D : ℝ) * (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) *
                (∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ)) := by
              rw [← Finset.mul_sum]
    _ ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 := by
        have hH := sum_inv_Icc_le_log_add_one D hD
        have hH_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ) :=
          Finset.sum_nonneg (fun _ _ => by positivity)
        have hsq : (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) *
            (∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ)) ≤ (Real.log (D : ℝ) + 1) ^ 2 := by
          rw [sq]
          exact mul_le_mul hH hH hH_nn (le_trans hH_nn hH)
        have := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg D)
        linarith [show (D : ℝ) * (∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) *
            (∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ)) =
            (D : ℝ) * ((∑ a ∈ Finset.Icc 1 D, (1 : ℝ) / (a : ℝ)) *
              (∑ b ∈ Finset.Icc 1 D, (1 : ℝ) / (b : ℝ))) by ring]

/-- Averaged Type I Level-of-Distribution Theorem over squarefree moduli d <= D:
    sum_{1 <= d <= D, squarefree} |#(coprimeCubicDivSet N d) - c_cop(1) * g(d) * N^2|
      <= 3 * N * D * (log N + 2) * (log D + 1)^2. -/
theorem sum_abs_typeI_error_le (N D : ℕ) (hN : 1 ≤ N) (hD : 1 ≤ D) :
    (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d),
        |((coprimeCubicDivSet N d).card : ℝ) -
          coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2|) ≤
      3 * (N : ℝ) * (D : ℝ) * (Real.log (N : ℝ) + 2) * (Real.log (D : ℝ) + 1) ^ 2 := by
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hstep1 :
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d),
          |((coprimeCubicDivSet N d).card : ℝ) -
            coprimeLatticeDensity 1 * typeIDensity d * (N : ℝ) ^ 2|) ≤
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d),
          (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) * (tau3 d : ℝ) := by
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hsqf : Squarefree d := (Finset.mem_filter.mp hd).2
    have hper := abs_coprimeCubicDivSet_card_sub_le hN hsqf
    have hrho : (rhoCubic d : ℝ) ≤ (tau3 d : ℝ) := by
      exact_mod_cast rhoCubic_le_tau3_of_squarefree hsqf
    have hmul : (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) * (rhoCubic d : ℝ) ≤
        (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) * (tau3 d : ℝ) :=
      mul_le_mul_of_nonneg_left hrho (by positivity)
    linarith
  have hstep2 :
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d),
          (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) * (tau3 d : ℝ)) ≤
        (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) * ∑ d ∈ Finset.Icc 1 D, (tau3 d : ℝ) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)
  have hstep3 :
      (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) * ∑ d ∈ Finset.Icc 1 D, (tau3 d : ℝ) ≤
        (3 * (N : ℝ) * (Real.log (N : ℝ) + 2)) * ((D : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left (sum_tau3_Icc_le D hD) (by positivity)
  linarith

end HeathBrown2001
