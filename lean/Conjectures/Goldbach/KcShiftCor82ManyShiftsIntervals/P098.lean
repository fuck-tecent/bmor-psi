import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P057
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P037
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P087
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P088

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.B5.Ez.
Source SHA256 5651b92a27fbed53d78426b22bd18755137101cccf8ca5fe48bc9692de5edb8f; Git blob 7d9d930ca229cb7abb00aaee41ac9545e5462932.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Auxiliary bounds for the shifted main-term block `B5Stmt` (KOTM)

* `EzM_close`: `E_z` (`EzM`) differs from the finite Euler product `∏_(p ≤ z) (1 - 1/p)⁻¹`
  by a factor `1 + O(1/z)`, once all prime factors of `M` are at most `z`.
* `PiP_Pz_bound`: `∏_(p ≤ z) (1 - p^(σ - 1))⁻¹ ≪ (log z)^3` for `σ log z ≤ 1/4`.
-/

namespace KcShiftP71.TypeI.B5

open Finset Filter
open scoped BigOperators Classical Topology
open KcSatheTarget KcSatheTarget.TIM

noncomputable section

lemma tC_pos (n : ℕ) : 0 < tC n := by
  unfold tC
  split_ifs with h
  · have h3 : (3:ℝ) ≤ n := by exact_mod_cast h.2
    have h4 : (4:ℝ) ≤ ((n:ℝ) - 1) ^ 2 := by nlinarith
    have h5 : 1 / ((n:ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · norm_num

/-- the tail factor of `C₂` -/
def bT (Z n : ℕ) : ℝ := if n ≤ Z then 1 else tC n

/-- the head factor `(1 - 1/p)⁻¹` -/
def aH (Z n : ℕ) : ℝ := if n.Prime ∧ n ≤ Z then (1 - 1 / (n:ℝ))⁻¹ else 1

lemma bT_multipliable (Z : ℕ) : Multipliable (bT Z) := by
  have hf : Summable (fun n : ℕ => tC n - 1) := by
    refine Summable.of_norm_bounded ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4)
      (fun n => ?_)
    unfold tC
    split_ifs with h
    · have h3 : (3:ℝ) ≤ n := by exact_mod_cast h.2
      rw [show 1 - 1 / ((n:ℝ) - 1) ^ 2 - 1 = -(1 / ((n:ℝ) - 1) ^ 2) by ring, norm_neg,
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [show (4:ℝ) * ((n:ℝ) ^ 2)⁻¹ = 1 / ((n:ℝ) ^ 2 / 4) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    · simp only [sub_self, norm_zero]; positivity
  have hg : Summable (fun n : ℕ => bT Z n - 1) := by
    refine Summable.of_norm_bounded hf.norm (fun n => ?_)
    unfold bT; split_ifs <;> simp
  have := Real.multipliable_one_add_of_summable hg
  simpa using this

lemma bT_trunc (Z : ℕ) (hZ : 3 ≤ Z) (n : ℕ) (hn : Z + 1 ≤ n) :
    1 - 1 / ((Z:ℝ) - 1) ≤ ∏ k ∈ range n, bT Z k ∧ ∏ k ∈ range n, bT Z k ≤ 1 := by
  set C := ∏ k ∈ range (Z + 1), tC k
  have hC : 0 < C := prod_pos fun k _ => tC_pos k
  have hsplit : ∏ k ∈ range n, tC k = C * ∏ k ∈ range n, bT Z k := by
    have h1 : ∏ k ∈ range n, tC k =
        ∏ k ∈ range n, ((if k ≤ Z then tC k else 1) * bT Z k) :=
      prod_congr rfl fun k _ => by unfold bT; split_ifs <;> simp
    rw [h1, prod_mul_distrib]
    congr 1
    rw [← prod_subset (range_subset_range.mpr hn)]
    · exact prod_congr rfl fun k hk => by rw [mem_range] at hk; simp [show k ≤ Z by omega]
    · intro k _ hk; rw [mem_range] at hk; simp [show ¬ k ≤ Z by omega]
  obtain ⟨h1, h2⟩ := trunc_tC Z hZ n hn
  rw [hsplit] at h1 h2
  have hZ3 : (3:ℝ) ≤ Z := by exact_mod_cast hZ
  have hn2 : 0 ≤ 1 / ((n:ℝ) - 2) := by
    have : (Z:ℝ) + 1 ≤ n := by exact_mod_cast hn
    have : (0:ℝ) < (n:ℝ) - 2 := by linarith
    positivity
  constructor
  · by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hC
    nlinarith
  · by_contra hc
    push Not at hc
    have := mul_lt_mul_of_pos_left hc hC
    linarith

lemma tprod_bT (Z : ℕ) (hZ : 3 ≤ Z) :
    1 - 1 / ((Z:ℝ) - 1) ≤ ∏' n, bT Z n ∧ ∏' n, bT Z n ≤ 1 := by
  have ht := (bT_multipliable Z).hasProd.tendsto_prod_nat
  have hev : ∀ᶠ n in atTop, Z + 1 ≤ n := eventually_ge_atTop _
  exact ⟨ge_of_tendsto ht (hev.mono fun n hn => (bT_trunc Z hZ n hn).1),
    le_of_tendsto ht (hev.mono fun n hn => (bT_trunc Z hZ n hn).2)⟩

lemma PiP_P0_one (z : ℝ) :
    PiP (P0 z 1 1) 1 = ∏ n ∈ range (Nat.floor z + 1), aH (Nat.floor z) n := by
  unfold PiP P0 aH
  simp only [mul_one, Nat.primeFactors_one, union_empty, filter_filter, and_self]
  rw [← prod_filter]
  apply prod_congr
  · ext n; simp only [mem_filter, mem_range]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · intro n _; rw [Real.rpow_neg_one, one_div]

lemma PiP_P0_one_nonneg (z : ℝ) : 0 ≤ PiP (P0 z 1 1) 1 := PiP_nonneg _ 1 one_pos

/-- `E_z = (∏_(p ≤ z) (1 - 1/p)⁻¹) (1 + O(1/z))`. -/
lemma EzM_close (z : ℝ) (hz : 4 ≤ z) (M : ℕ) (hM0 : M ≠ 0)
    (hM : ∀ p ∈ M.primeFactors, (p:ℝ) ≤ z) :
    |EzM z M - PiP (P0 z 1 1) 1| ≤ PiP (P0 z 1 1) 1 * (2 / z) := by
  set Z := Nat.floor z with hZdef
  have hZ3 : 3 ≤ Z := Nat.le_floor (by norm_num; linarith)
  have hzZ : ∀ n : ℕ, (n:ℝ) ≤ z ↔ n ≤ Z := fun n => (Nat.le_floor_iff (by linarith)).symm
  have hg : ∀ n : ℕ, (if n.Prime then (if (n : ℝ) ≤ z ∨ n ∣ M then (1 - 1 / (n : ℝ))⁻¹
      else 1 - 1 / ((n : ℝ) - 1) ^ 2) else 1) = aH Z n * bT Z n := by
    intro n
    unfold aH bT
    by_cases hp : n.Prime
    · by_cases hnZ : n ≤ Z
      · have : (n:ℝ) ≤ z := (hzZ n).2 hnZ
        simp [hp, hnZ, this]
      · have hnz : ¬ (n:ℝ) ≤ z := fun h => hnZ ((hzZ n).1 h)
        have hnd : ¬ n ∣ M := fun h => hnz (hM n (Nat.mem_primeFactors.mpr ⟨hp, h, hM0⟩))
        have h2 : 2 < n := by omega
        simp [hp, hnZ, hnz, hnd, tC, h2]
    · by_cases hnZ : n ≤ Z <;> simp [hp, hnZ, tC]
  have hE : EzM z M = (∏' n, aH Z n) * ∏' n, bT Z n := by
    unfold EzM
    rw [tprod_congr hg]
    have ha : ∀ n ∉ range (Z + 1), aH Z n = 1 := by
      intro n hn; rw [mem_range] at hn; unfold aH; simp [show ¬ n ≤ Z by omega]
    exact (multipliable_of_ne_finset_one ha).tprod_mul (bT_multipliable Z)
  have ha : ∏' n, aH Z n = ∏ n ∈ range (Z + 1), aH Z n := by
    apply tprod_eq_prod
    intro n hn; rw [mem_range] at hn; unfold aH; simp [show ¬ n ≤ Z by omega]
  rw [hE, ha, ← PiP_P0_one z]
  obtain ⟨hb1, hb2⟩ := tprod_bT Z hZ3
  have hP := PiP_P0_one_nonneg z
  have hZinv : 1 / ((Z:ℝ) - 1) ≤ 2 / z := by
    have hfl : z - 1 < (Z:ℝ) := Nat.sub_one_lt_floor z
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [show PiP (P0 z 1 1) 1 * ∏' n, bT Z n - PiP (P0 z 1 1) 1 =
    PiP (P0 z 1 1) 1 * (∏' n, bT Z n - 1) by ring, abs_mul, abs_of_nonneg hP]
  apply mul_le_mul_of_nonneg_left _ hP
  rw [abs_le]; constructor <;> linarith


/-- `∏_(p ≤ z) (1 - p^(σ-1))⁻¹ ≪ (log z)^3` when `σ log z ≤ 1/4`. -/
lemma PiP_Pz_bound : ∃ C1 : ℝ, 0 < C1 ∧ ∀ z σ : ℝ, 4 ≤ z → 0 < σ → σ * Real.log z ≤ 1 / 4 →
    PiP (P0 z 1 1) (1 - σ) ≤ C1 * Real.log z ^ 3 := by
  obtain ⟨Cm, hCm⟩ := Mertens.sum_prime_div_eq_log_log
  set C := max Cm 0
  refine ⟨4 * Real.exp (3 * C), by positivity, fun z σ hz hσ hσz => ?_⟩
  have hlz : 1 < Real.log z := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hσ4 : σ ≤ 1 / 4 := by nlinarith
  have hmN0 : (1:ℕ) * 1 ≠ 0 := by norm_num
  have hmem : ∀ p ∈ P0 z 1 1, p.Prime ∧ (p:ℝ) ≤ z := by
    intro p hp
    obtain ⟨hpP, h⟩ := (mem_P0_iff (by linarith) hmN0).mp hp
    refine ⟨hpP, h.resolve_right fun hd => ?_⟩
    simp only [mul_one, Nat.dvd_one] at hd
    exact hpP.one_lt.ne' hd
  have hP0_prime : (P0 z 1 1).filter Nat.Prime = P0 z 1 1 := by
    ext p; rw [mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, (hmem p h).1⟩⟩
  have hfac_nn : ∀ p ∈ P0 z 1 1, 0 ≤ (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ := by
    intro p hp
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (hmem p hp).1.two_le
    have hlt1 : (p : ℝ) ^ (-(1 - σ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    exact inv_nonneg.mpr (by linarith)
  unfold PiP
  rw [hP0_prime]
  set S1 := P0 z 1 1
  rw [← prod_filter_mul_prod_filter_not S1 (fun p => p = 2)]
  have h2le : ∏ p ∈ S1.filter (fun p => p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 4 := by
    have hfac2 : (1 - ((2 : ℕ) : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 4 := by
      have h2pow : (2 : ℝ) ^ (-(1 - σ)) ≤ 3 / 4 := by
        have h1 : (2 : ℝ) ^ (-(1 - σ)) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
          have h4 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) = ((2 : ℝ) ^ (3 / 4 : ℝ))⁻¹ :=
            Real.rpow_neg (by norm_num) _
          rw [h4, inv_le_comm₀ (by positivity) (by norm_num)]
          have h6 : ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (2 : ℝ) ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have h7 : (4 / 3 : ℝ) ^ 4 ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 := by rw [h6]; norm_num
          have h8 := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h7
          linarith
        exact le_trans h1 h2
      rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    by_cases h2in : 2 ∈ S1
    · have heq : S1.filter (fun p => p = 2) = {2} := by
        ext p; simp only [mem_filter, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h2in, h⟩⟩
      rw [heq, prod_singleton]; exact hfac2
    · have hemp : S1.filter (fun p => p = 2) = ∅ := by
        rw [filter_eq_empty_iff]; intro p hp h; exact h2in (h ▸ hp)
      rw [hemp, prod_empty]; norm_num
  have hfac_odd : ∀ p ∈ S1.filter (fun p => ¬ p = 2),
      (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ Real.exp (3 * ((1 : ℝ) / p)) := by
    intro p hp
    rw [mem_filter] at hp
    obtain ⟨hpP, hpz⟩ := hmem p hp.1
    have h3 : (3 : ℝ) ≤ p := by
      have : 3 ≤ p := lt_of_le_of_ne hpP.two_le (Ne.symm hp.2)
      exact_mod_cast this
    have hp0 : (0 : ℝ) < p := by linarith
    have hpσ : (p : ℝ) ^ σ ≤ 3 / 2 := by
      have hlogp : Real.log (p : ℝ) ≤ Real.log z := Real.log_le_log hp0 hpz
      have h1 : σ * Real.log (p : ℝ) ≤ 1 / 4 := by nlinarith
      have h2 : (p : ℝ) ^ σ = Real.exp (σ * Real.log (p : ℝ)) := by
        rw [Real.rpow_def_of_pos hp0, mul_comm]
      rw [h2]
      have hexp14 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
        have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he3 : Real.exp 1 ≤ (3 / 2 : ℝ) ^ 4 := by
          have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) (by linarith)
      exact le_trans (Real.exp_le_exp.mpr h1) hexp14
    have hpow_le : (p : ℝ) ^ (-(1 - σ)) ≤ (3 / 2) / (p : ℝ) := by
      rw [show -(1 - σ) = σ + (-1 : ℝ) by ring, Real.rpow_add hp0, Real.rpow_neg_one,
        ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hpσ hp0.le
    have hinv_le : (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤ 1 + 3 * ((1 : ℝ) / p) := by
      have hden : (1 : ℝ) / 2 ≤ 1 - (p : ℝ) ^ (-(1 - σ)) := by
        have : (3 / 2 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
        linarith
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have hsub : 1 - (3 / 2) / (p : ℝ) ≤ 1 - (p : ℝ) ^ (-(1 - σ)) := by linarith
      calc (1 : ℝ) ≤ (1 + 3 * ((1 : ℝ) / p)) * (1 - (3 / 2) / (p : ℝ)) := by
            field_simp; nlinarith
        _ ≤ (1 + 3 * ((1 : ℝ) / p)) * (1 - (p : ℝ) ^ (-(1 - σ))) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
    exact le_trans hinv_le (by linarith [Real.add_one_le_exp (3 * ((1 : ℝ) / p))])
  have hprod_exp : ∏ p ∈ S1.filter (fun p => ¬ p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤
      Real.exp (3 * ∑ p ∈ S1.filter (fun p => ¬ p = 2), (1 : ℝ) / p) := by
    rw [mul_sum, Real.exp_sum]
    exact prod_le_prod_real _ _ _ (fun p hp => hfac_nn p (mem_filter.mp hp).1) hfac_odd
  have hsub_z : S1.filter (fun p => ¬ p = 2) ⊆ (Ioc 0 (Nat.floor z)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpP, hpz⟩ := hmem p (mem_filter.mp hp).1
    rw [mem_filter, mem_Ioc]
    exact ⟨⟨hpP.pos, Nat.le_floor hpz⟩, hpP⟩
  have hsum_le : ∑ p ∈ S1.filter (fun p => ¬ p = 2), (1 : ℝ) / p ≤
      Real.log (Real.log z) + C := by
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / p)
      hsub_z (fun _ _ _ => by positivity)
    have h2 := (abs_le.mp (le_trans (hCm z (by linarith)) (le_max_left Cm 0))).2
    linarith
  have hlz0 : 0 < Real.log z := by linarith
  have hodd_le : ∏ p ∈ S1.filter (fun p => ¬ p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ ≤
      Real.exp (3 * C) * Real.log z ^ 3 := by
    calc _ ≤ Real.exp (3 * (Real.log (Real.log z) + C)) :=
          le_trans hprod_exp (Real.exp_le_exp.mpr (by linarith))
      _ = Real.exp (3 * C) * Real.log z ^ 3 := by
          rw [show 3 * (Real.log (Real.log z) + C) = 3 * C + (3 : ℕ) * Real.log (Real.log z) by
            push_cast; ring, Real.exp_add, Real.exp_nat_mul, Real.exp_log hlz0]
  have hodd_nn : 0 ≤ ∏ p ∈ S1.filter (fun p => ¬ p = 2), (1 - (p : ℝ) ^ (-(1 - σ)))⁻¹ :=
    prod_nonneg fun p hp => hfac_nn p (mem_filter.mp hp).1
  calc _ ≤ 4 * (Real.exp (3 * C) * Real.log z ^ 3) :=
        mul_le_mul h2le hodd_le hodd_nn (by norm_num)
    _ = 4 * Real.exp (3 * C) * Real.log z ^ 3 := by ring

end

end KcShiftP71.TypeI.B5

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.GenAll.
Source SHA256 e0c01fe5a3fcf2f32970b23a3de22d10123b811a13805fe878f748cfb092fe35; Git blob b354ffcdd2b00fd481788129b33f59a5ef20d0d4.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-!
# Steps 2 and 3 for one multiplier `a`, with an explicit error

For a generic family of rough moduli `h i`, coefficients `κ i` and weights `ω i`:
`Σ_q G_a(q) Σ_i κ_i 1_(h_i ∣ v) ω_i(v) R_z(v / h_i)` equals
`(Σ_(e ∣ Π_a, ω(e) ≤ R) μ(e)/φ(e)) Σ_q G_a(q) Σ_i κ_i ω_i(v)/φ(h_i)` (with `v = a q + N`)
up to the Brun remainder and the Bombieri-Vinogradov remainders `E(Y; h_i e)`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- The truncated divisors of `Π_a`. -/
noncomputable def Dle (z : ℝ) (N : ℤ) (a R : ℕ) : Finset ℕ :=
  (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R)

noncomputable def Deq (z : ℝ) (N : ℤ) (a R : ℕ) : Finset ℕ :=
  (Pia z N a).divisors.filter (fun e => e.primeFactors.card = R + 1)

/-- `v = a q + N` as a natural number. -/
noncomputable def nq (N : ℤ) (a q : ℕ) : ℕ := Int.toNat ((a : ℤ) * (q : ℤ) + N)

theorem coprime_a_he (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (a : ℕ) (ha : a ≠ 0)
    (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) {h e : ℕ} (hh : h ≠ 0) (hR : Rz z h = 1)
    (he : e ∣ Pia z N a) : Nat.Coprime a (h * e) := by
  apply Nat.Coprime.mul_right
  · apply Nat.coprime_of_dvd
    intro p hp hpa hph
    have h1 := (Rz_eq_one_iff z hh).mp hR p hp hph
    have h2 := haz p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩)
    linarith
  · apply Nat.coprime_of_dvd
    intro p hp hpa hpe
    have := ((prime_dvd_Pia_iff z hz N a p hp).mp (hpe.trans he)).2
    exact this (Dvd.dvd.mul_right hpa _)

theorem coprime_N_he (z : ℝ) (hz : 0 ≤ z) (N : ℤ) (hN : N ≠ 0) (a : ℕ)
    (hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z) {h e : ℕ} (hh : h ≠ 0)
    (hR : Rz z h = 1) (he : e ∣ Pia z N a) : Int.gcd N ((h * e : ℕ) : ℤ) = 1 := by
  have hN0 : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN
  have : Nat.Coprime N.natAbs (h * e) := by
    apply Nat.Coprime.mul_right
    · apply Nat.coprime_of_dvd
      intro p hp hpN hph
      have h1 := (Rz_eq_one_iff z hh).mp hR p hp hph
      have h2 := hNz p (Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩)
      linarith
    · apply Nat.coprime_of_dvd
      intro p hp hpN hpe
      have := ((prime_dvd_Pia_iff z hz N a p hp).mp (hpe.trans he)).2
      exact this (Dvd.dvd.mul_left hpN _)
  unfold Int.gcd
  rw [Int.natAbs_natCast]
  exact this

/-- Steps 2 and 3 for one multiplier, generic family of moduli. -/
theorem gen_step23 (x Y z : ℝ) (hY : 0 ≤ Y) (hz : 0 ≤ z) (N : ℤ) (hN : N ≠ 0) (a : ℕ)
    (ha : 1 ≤ a) (hcop : Nat.Coprime a N.natAbs) (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z)
    (hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z)
    (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (hWm : ∀ s t, s ≤ t → W s ≤ W t)
    (u v : ℕ → ℝ) (hqN : (N.natAbs : ℝ) < (u a - N) / a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y) (R : ℕ)
    {ι : Type*} (I : Finset ι) (h : ι → ℕ) (κ : ι → ℝ) (ω : ι → ℕ → ℝ)
    (hI : ∀ i ∈ I, h i ≠ 0 ∧ (κ i ≠ 0 → Rz z (h i) = 1)) (Ω : ℝ) (hΩ : 0 ≤ Ω)
    (hω0 : ∀ i ∈ I, ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → 0 ≤ ω i n)
    (hωΩ : ∀ i ∈ I, ∀ n : ℕ, u a ≤ (n : ℝ) → (n : ℝ) ≤ v a → ω i n ≤ Ω)
    (hωm : ∀ i ∈ I, ∀ n n' : ℕ, u a ≤ (n : ℝ) → n ≤ n' → (n' : ℝ) ≤ v a → ω i n ≤ ω i n') :
    |∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
        (if h i ∣ nq N a q then ω i (nq N a q) * Rz z (nq N a q / h i) else 0) -
      (∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)) *
        ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i * ω i (nq N a q) / ((h i).totient : ℝ)| ≤
      ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I, |κ i| *
          ∑ e ∈ Deq z N a R, (if h i * e ∣ nq N a q then |ω i (nq N a q)| else 0) +
        ∑ i ∈ I, |κ i| * ∑ e ∈ Dle z N a R, 4 * Ω *
          (ChenCore.maxPrimeAPError Y (h i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ)) := by
  have ha0 : a ≠ 0 := by omega
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hNabs : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
  have hNabsR : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hu : (N : ℝ) < u a := by
    have : 0 < (u a - N) / a := lt_of_le_of_lt hNabs hqN
    have := (div_pos_iff_of_pos_right haR).mp this
    linarith
  have hu0 : 0 < u a := by
    have h1 : (N.natAbs : ℝ) * a < u a - N := by
      have := (lt_div_iff₀ haR).mp hqN
      linarith
    have h2 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    have h3 : (N.natAbs : ℝ) ≤ (N.natAbs : ℝ) * a := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast ha
      nlinarith
    linarith
  -- Step 2
  have hQ : ∀ q ∈ rng x N, Gw N W u v a q ≠ 0 → q.Prime ∧ N.natAbs < q ∧
      ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N ∧ nq N a q ≠ 0 := by
    intro q _ hG
    unfold Gw at hG
    have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
      by_contra hc; exact hG (if_neg hc)
    have hq1 : (u a - N) / a ≤ q := by
      rw [div_le_iff₀ haR]; linarith [hc.2.1]
    have hqN' : (N.natAbs : ℝ) < q := lt_of_lt_of_le hqN hq1
    have hpos : (0 : ℝ) < (a : ℝ) * (q : ℝ) + (N : ℝ) := by
      have : (0 : ℝ) ≤ (a : ℝ) * (q : ℝ) - (N.natAbs : ℝ) := by
        have : (q : ℝ) ≤ (a : ℝ) * (q : ℝ) := by
          have : (1 : ℝ) ≤ a := by exact_mod_cast ha
          nlinarith
        linarith
      have : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
      have : (0 : ℝ) < (N.natAbs : ℝ) + 1 - (N.natAbs : ℝ) := by norm_num
      nlinarith
    have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; exact hpos
      exact_mod_cast this
    refine ⟨hc.1, by exact_mod_cast hqN', Int.toNat_of_nonneg hposZ.le, ?_⟩
    unfold nq
    omega
  have S2 := step2_sum z hz N hN a hcop R (rng x N) (Gw N W u v a) (nq N a) hQ I h κ ω hI
  -- rearrange the main part of Step 2
  set M2 := ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
      ∑ e ∈ (Pia z N a).divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ) * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0)
    with hM2
  have hM2' : M2 = ∑ i ∈ I, κ i * ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) *
      ∑ q ∈ rng x N, Gw N W u v a q * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0) := by
    rw [hM2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro q _
    ring
  set M3 := ∑ i ∈ I, κ i * ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) *
      ((1 / ((h i * e).totient : ℝ)) * ∑ q ∈ rng x N, Gw N W u v a q * ω i (nq N a q))
    with hM3
  -- Step 3 for each modulus
  have S3 : |M2 - M3| ≤ ∑ i ∈ I, |κ i| * ∑ e ∈ Dle z N a R, 4 * Ω *
      (ChenCore.maxPrimeAPError Y (h i * e) +
        ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ)) := by
    rw [hM2', hM3, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [← mul_sub, abs_mul]
    by_cases hκ : κ i = 0
    · rw [hκ, abs_zero, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro e he
    rw [← mul_sub, abs_mul]
    have hμ : |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
      rcases ArithmeticFunction.moebius_eq_or e with h0 | h0 | h0 <;> rw [h0] <;> norm_num
    have hR := (hI i hi).2 hκ
    have hh0 := (hI i hi).1
    have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
    have hm1 : 1 ≤ h i * e := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero hh0 (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1).ne')
    have hst := step3_term x Y hY N a ha W hW0 hW1 hWm u v hu hu0 hvx hvY (ω i) Ω hΩ
      (hω0 i hi) (hωΩ i hi) (hωm i hi) (h i * e) hm1
      (coprime_a_he z hz N a ha0 haz hh0 hR hed) (coprime_N_he z hz N hN a hNz hh0 hR hed)
    have hE : 0 ≤ 4 * Ω * (ChenCore.maxPrimeAPError Y (h i * e) +
        ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ)) := by
      have h1 := PrimeBV.maxPrimeAPError_nonneg Y (h i * e)
      have h2 := PrimeBV.maxPrimeAPError_nonneg Y 1
      positivity
    calc |(ArithmeticFunction.moebius e : ℝ)| *
          |∑ q ∈ rng x N, Gw N W u v a q * (if h i * e ∣ nq N a q then ω i (nq N a q) else 0) -
            1 / ((h i * e).totient : ℝ) * ∑ q ∈ rng x N, Gw N W u v a q * ω i (nq N a q)|
        ≤ 1 * (4 * Ω * (ChenCore.maxPrimeAPError Y (h i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((h i * e).totient : ℝ))) :=
          mul_le_mul hμ hst (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- the main term
  have hM3' : M3 = (∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)) *
      ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i * ω i (nq N a q) / ((h i).totient : ℝ) := by
    rw [hM3]
    have ht : ∀ i ∈ I, κ i ≠ 0 → ∀ e ∈ Dle z N a R,
        ((h i * e).totient : ℝ) = ((h i).totient : ℝ) * (e.totient : ℝ) := by
      intro i hi hκ e he
      have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
      have hc := coprime_of_rough_of_dvd_Pia z hz N a (hI i hi).1 ((hI i hi).2 hκ) hed
      rw [Nat.totient_mul hc]
      push_cast
      ring
    set T : ι → ℕ → ℕ → ℝ := fun i e q =>
      (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ) *
        (Gw N W u v a q * (κ i * ω i (nq N a q) / ((h i).totient : ℝ))) with hT
    calc ∑ i ∈ I, κ i * ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) *
          ((1 / ((h i * e).totient : ℝ)) * ∑ q ∈ rng x N, Gw N W u v a q * ω i (nq N a q))
        = ∑ i ∈ I, ∑ e ∈ Dle z N a R, ∑ q ∈ rng x N, T i e q := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          simp only [hT]
          by_cases hκ : κ i = 0
          · rw [hκ]; ring
          rw [ht i hi hκ e he]
          ring
      _ = ∑ e ∈ Dle z N a R, ∑ i ∈ I, ∑ q ∈ rng x N, T i e q := Finset.sum_comm
      _ = ∑ e ∈ Dle z N a R, ∑ q ∈ rng x N, ∑ i ∈ I, T i e q :=
          Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
      _ = _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro e _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          simp only [hT, Finset.mul_sum]
  rw [← hM3']
  calc |∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
          (if h i ∣ nq N a q then ω i (nq N a q) * Rz z (nq N a q / h i) else 0) - M3|
      ≤ |∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I, κ i *
          (if h i ∣ nq N a q then ω i (nq N a q) * Rz z (nq N a q / h i) else 0) - M2| +
        |M2 - M3| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add S2 S3

end KcShiftP71.TypeI

end SourcePart002

