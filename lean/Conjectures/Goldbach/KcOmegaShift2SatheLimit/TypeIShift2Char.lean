import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift
import Conjectures.Goldbach.KcOmegaTargetModmV2.DirichletPowGrh
import Conjectures.Goldbach.KcOmegaTargetModmV2.CharProgZ
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhi
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalRoughBounds
import Conjectures.Goldbach.KcOmegaShift2SatheLimit.Common

/-!
# Shift +2 Character Decomposition and Non-Principal GRH Bounds

Basic shift +2 rough-number and prime-pool lemmas, odd-integer non-principal
Dirichlet character bounds from `DirichletPowGrh`, and `rough_prog_char_decomp_shift2`.
-/

namespace KcOmegaShift2SatheLimit

open Finset ArithmeticFunction
open KcOmegaTargetModmV2.DirichletPowGrh
open KcOmegaTargetModmV2.CharProgZ
open KcOmegaTargetModmV2.PrincipalRoughBounds
open scoped BigOperators Classical ArithmeticFunction.Moebius

noncomputable section
/-! ### 1. Basic Lemmas for Shift +2 and Prime Pools -/

lemma mem_P1_two_iff {z p : ℕ} :
    p ∈ P1 z 2 ↔ 1 ≤ p ∧ p ≤ z ∧ Nat.Prime p ∧ 2 < p := by
  simp only [P1, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hpr, hcop⟩
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd (dvd_refl 2) (dvd_refl 2)
      omega
    exact ⟨h1, h2, hpr, by have := hpr.two_le; omega⟩
  · rintro ⟨h1, h2, hpr, hgt2⟩
    refine ⟨⟨h1, h2⟩, hpr, hpr.coprime_iff_not_dvd.mpr fun hd => ?_⟩
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
    omega

lemma coprime_two_iff_odd (n : ℕ) : n.Coprime 2 ↔ Odd n := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two, Nat.odd_iff,
    Nat.dvd_iff_mod_eq_zero]
  omega

lemma odd_of_isRoughZ {z n : ℕ} (hz : 2 ≤ z) (hr : isRoughZ z n) : Odd n := by
  rw [Nat.odd_iff]
  by_contra hne
  have h2n : 2 ∣ n := by omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, by have := hr.1; omega⟩
  have hgt := hr.2 2 hmem
  omega

lemma q07_two_eq_indicator {z n : ℕ} (hz : 2 ≤ z) (hn : 1 ≤ n) :
    GoldbachVaughan.q07 z 2 n = if isRoughZ z n then 1 else 0 := by
  unfold GoldbachVaughan.q07 GoldbachTypeI.q2z
  by_cases hr : isRoughZ z n
  · have hodd : Odd n := odd_of_isRoughZ hz hr
    have hcop : n.Coprime 2 := (coprime_two_iff_odd n).mpr hodd
    rw [ite_eq_left hr.2, ite_eq_left hcop, ite_eq_left hr, mul_one]
  · have hnot : ¬ ∀ p ∈ n.primeFactors, z < p := fun h => hr ⟨hn, h⟩
    rw [ite_eq_right hnot, ite_eq_right hr, zero_mul]

private lemma isRoughZ_iff_odd_avoid_P1 {z c : ℕ} (hz : 8 ≤ z) (hc : 1 ≤ c) :
    isRoughZ z c ↔ Odd c ∧ ∀ p ∈ P1 z 2, ¬ p ∣ c := by
  constructor
  · intro hr
    refine ⟨odd_of_isRoughZ (by omega) hr, fun p hp hpc => ?_⟩
    rcases mem_P1_two_iff.mp hp with ⟨_, hpz, hpr, _⟩
    have hgt := hr.2 p (Nat.mem_primeFactors.mpr ⟨hpr, hpc, by omega⟩)
    omega
  · rintro ⟨hodd, hav⟩
    refine ⟨hc, fun p hp => ?_⟩
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpc := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      have := Nat.odd_iff.mp hodd
      omega
    have hp_gt2 : 2 < p := by have := hpr.two_le; omega
    by_contra hle
    push Not at hle
    exact hav p (mem_P1_two_iff.mpr ⟨hpr.one_le, hle, hpr, hp_gt2⟩) hpc

lemma q02_subset_P1_two {x j : ℕ} (hx : 16 ≤ x) (hj : j < GoldbachTypeI.q6j x) :
    GoldbachTypeI.q02 x 2 j ⊆ P1 (GoldbachTypeI.q1n x) 2 := by
  intro p hp
  have hpr : Nat.Prime p := GoldbachTypeI.q1z hp
  have hcop : p.Coprime 2 := GoldbachTypeI.q5k hp
  have hlez : p ≤ GoldbachTypeI.q1n x := GoldbachTypeI.q9q hx hj hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hlez⟩, hpr, hcop⟩

def avoidPools (x : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Finset.range (GoldbachTypeI.q6j x)).filter (fun j => j ∉ J ∧ ∃ i ∈ J, j < i)

lemma avoidPools_subset (x : ℕ) (J : Finset ℕ) :
    avoidPools x J ⊆ Finset.range (GoldbachTypeI.q6j x) :=
  Finset.filter_subset _ _

private lemma qdd_iff_hit_avoid {x k : ℕ} {J : Finset ℕ}
    (hJsub : J ⊆ Finset.range (GoldbachTypeI.q6j x)) (hJcard : J.card = 3 * k) (u : ℕ) :
    GoldbachTypeI.qdd x 2 k J u ↔
      (∀ j ∈ J, ∃ p ∈ GoldbachTypeI.q02 x 2 j, p ∣ u) ∧
      (∀ j ∈ avoidPools x J, ∀ p ∈ GoldbachTypeI.q02 x 2 j, ¬ p ∣ u) := by
  have hmem_q9h : ∀ j, j ∈ GoldbachTypeI.q9h x 2 u ↔
      j ∈ Finset.range (GoldbachTypeI.q6j x) ∧ ∃ p ∈ GoldbachTypeI.q02 x 2 j, p ∣ u := by
    intro j
    unfold GoldbachTypeI.q9h GoldbachTypeI.q3m
    simp only [Finset.mem_filter, Finset.card_pos]
    constructor
    · rintro ⟨hj, ⟨p, hp⟩⟩
      exact ⟨hj, p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    · rintro ⟨hj, p, hp, hpu⟩
      exact ⟨hj, ⟨p, Finset.mem_filter.mpr ⟨hp, hpu⟩⟩⟩
  constructor
  · rintro ⟨hsub, _, hmin⟩
    refine ⟨fun j hj => ((hmem_q9h j).mp (hsub hj)).2, fun j hj p hp hpu => ?_⟩
    rcases Finset.mem_filter.mp hj with ⟨hjR, hjnJ, i, hiJ, hji⟩
    have hj_in : j ∈ GoldbachTypeI.q9h x 2 u := (hmem_q9h j).mpr ⟨hjR, p, hp, hpu⟩
    have hlt := hmin j hj_in hjnJ i hiJ
    omega
  · rintro ⟨hhit, hav⟩
    refine ⟨fun j hj => (hmem_q9h j).mpr ⟨hJsub hj, hhit j hj⟩, hJcard, fun j hj hjnJ i hiJ => ?_⟩
    rcases (hmem_q9h j).mp hj with ⟨hjR, p, hp, hpu⟩
    by_contra hge
    have hne : j ≠ i := fun heq => hjnJ (heq ▸ hiJ)
    have hji : j < i := by omega
    exact hav j (Finset.mem_filter.mpr ⟨hjR, hjnJ, i, hiJ, hji⟩) p hp hpu

lemma F_J_eq_pool_indicator {x k : ℕ} {J : Finset ℕ}
    (hJsub : J ⊆ Finset.range (GoldbachTypeI.q6j x)) (hJcard : J.card = 3 * k) (z_c : ℂ) (u : ℕ) :
    F_J x k J z_c u =
      if (∀ j ∈ J, ∃ p ∈ GoldbachTypeI.q02 x 2 j, p ∣ u) ∧
         (∀ j ∈ avoidPools x J, ∀ p ∈ GoldbachTypeI.q02 x 2 j, ¬ p ∣ u)
      then z_c ^ ArithmeticFunction.cardFactors u else 0 := by
  unfold F_J GoldbachTypeI.q1f
  have hiff := qdd_iff_hit_avoid hJsub hJcard u
  by_cases h : GoldbachTypeI.qdd x 2 k J u
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), Complex.ofReal_one, mul_one]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h), Complex.ofReal_zero, mul_zero]

lemma card_powerset_le_bound {α : Type*} [DecidableEq α] (U : Finset α) (m : ℕ) :
    ((U.powersetCard m).card : ℝ) ≤ (U.card : ℝ) ^ m ∧
    ((U.powerset.filter (fun t => t.card ≤ m)).card : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * ((U.card + 1 : ℕ) : ℝ) ^ m := by
  constructor
  · rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_pow U.card m
  · have hsub : U.powerset.filter (fun t => t.card ≤ m) ⊆
        (Finset.range (m + 1)).biUnion (fun r => U.powersetCard r) := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htU, htc⟩
      exact Finset.mem_biUnion.mpr ⟨t.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp htU, rfl⟩⟩
    have hcard : (U.powerset.filter (fun t => t.card ≤ m)).card ≤
        ∑ r ∈ Finset.range (m + 1), (U.powersetCard r).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hnat : (U.powerset.filter (fun t => t.card ≤ m)).card ≤ (m + 1) * (U.card + 1) ^ m := by
      calc _ ≤ ∑ r ∈ Finset.range (m + 1), (U.card + 1) ^ m := hcard.trans (Finset.sum_le_sum fun r hr => by
            rw [Finset.card_powersetCard]
            calc U.card.choose r ≤ U.card ^ r := Nat.choose_le_pow U.card r
              _ ≤ (U.card + 1) ^ r := Nat.pow_le_pow_left (Nat.le_succ _) r
              _ ≤ (U.card + 1) ^ m := Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)))
        _ = (m + 1) * (U.card + 1) ^ m := by simp
    exact_mod_cast hnat

lemma pow_div_factorial_le_inv_pow_mul_exp {S t : ℝ} (hS : 0 ≤ S) (ht : 0 < t) (m : ℕ) :
    S ^ m / (Nat.factorial m : ℝ) ≤ t⁻¹ ^ m * Real.exp (t * S) := by
  have h1 : (t * S) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (t * S) :=
    Real.pow_div_factorial_le_exp (t * S) (mul_nonneg ht.le hS) m
  have hrew : S ^ m / (Nat.factorial m : ℝ) = t⁻¹ ^ m * ((t * S) ^ m / (Nat.factorial m : ℝ)) := by
    rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ht.ne', one_pow, one_mul]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (inv_nonneg.mpr ht.le) m)

lemma prod_one_add_le_exp_sum {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ s, 0 ≤ f p) :
    ∏ p ∈ s, (1 + f p) ≤ Real.exp (∑ p ∈ s, f p) := by
  rw [Real.exp_sum]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a u)
    have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
    have h2 : ∏ p ∈ u, (1 + f p) ≤ ∏ p ∈ u, Real.exp (f p) :=
      ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hnn : 0 ≤ ∏ p ∈ u, (1 + f p) :=
      Finset.prod_nonneg fun p hp => by linarith [hf p (Finset.mem_insert_of_mem hp)]
    exact mul_le_mul h1 h2 hnn (Real.exp_nonneg _)

private lemma card_Ioc_dvd_le {d A B : ℕ} (hd : 1 ≤ d) (hAB : A ≤ B) :
    ((Finset.Ioc A B).filter (fun u => d ∣ u)).card ≤ (B - A) / d + 1 := by
  have hcard_eq : ((Finset.Ioc A B).filter (fun u => d ∣ u)).card = (Finset.Ioc (A / d) (B / d)).card := by
    refine Finset.card_bij (fun u _ => u / d) ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hdu⟩
      rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
      have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdu
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right huB⟩
      by_contra hle
      push Not at hle
      have h1 : d * (u / d) ≤ d * (A / d) := Nat.mul_le_mul_left d hle
      have h2 : d * (A / d) ≤ A := Nat.mul_div_le A d
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
      have hA_lt : A < d * k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp hAk
        rw [mul_comm] at this
        exact this
      have hB_le : d * k ≤ B := (Nat.mul_le_mul_left d hkB).trans (Nat.mul_div_le B d)
      exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, dvd_mul_right d k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
  rw [hcard_eq, Nat.card_Ioc]
  have h1 : B / d ≤ (B - A) / d + A / d + 1 := by
    have hB : B = (B - A) + A := (Nat.sub_add_cancel hAB).symm
    have hlt1 : B - A < ((B - A) / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := B - A) (by omega : 0 < d)
      linarith
    have hlt2 : A < (A / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := A) (by omega : 0 < d)
      linarith
    have hsum : B < ((B - A) / d + A / d + 2) * d := by nlinarith
    have hdiv := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hsum)
    omega
  exact Nat.sub_le_of_le_add (by omega)

private lemma card_Ioc_modEq_two_and_dvd_le {Q d A B : ℕ} (hQ : 1 ≤ Q) (hd : 1 ≤ d)
    (hd2 : d.Coprime 2) (hAB : A ≤ B) :
    ((Finset.Ioc A B).filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)).card ≤
      (B - A) / (Q * d) + 1 := by
  by_cases hdQ : d.Coprime Q
  · set M := Q * d
    have hMpos : 0 < M := Nat.mul_pos hQ hd
    set S := (Finset.Ioc A B).filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)
    by_cases hS : S.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hS
      rcases Finset.mem_filter.mp hu₀ with ⟨_, hu₀Q, hu₀d⟩
      have hsame_mod : ∀ u ∈ S, u % M = u₀ % M := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨_, huQ, hud⟩
        have hmodQ : u ≡ u₀ [MOD Q] := by
          have h1 : (u : ZMod Q) = (u₀ : ZMod Q) := huQ.symm.trans hu₀Q
          exact (ZMod.natCast_eq_natCast_iff u u₀ Q).mp h1
        have hmodd : u ≡ u₀ [MOD d] := by
          change u % d = u₀ % d
          rw [Nat.mod_eq_zero_of_dvd hud, Nat.mod_eq_zero_of_dvd hu₀d]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hdQ.symm).mp ⟨hmodQ, hmodd⟩
      have hcard_le : S.card ≤ (Finset.range ((B - A) / M + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun u => (u - A - 1) / M) ?_ ?_
        · intro u hu
          have huI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
          have hle : u - A - 1 ≤ B - A := by omega
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
        · intro u₁ hu₁ u₂ hu₂ heq
          have h1I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu₁).1
          have h2I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu₂).1
          have hm : u₁ % M = u₂ % M := (hsame_mod u₁ hu₁).trans (hsame_mod u₂ hu₂).symm
          have hdiff_lt : (u₁ - A - 1) < ((u₁ - A - 1) / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := u₁ - A - 1) hMpos; linarith
          have hdiff_ge : ((u₁ - A - 1) / M) * M ≤ u₁ - A - 1 := by
            rw [mul_comm]; exact Nat.mul_div_le _ _
          have hdiff2_lt : (u₂ - A - 1) < ((u₂ - A - 1) / M + 1) * M := by
            have := Nat.lt_div_mul_add (a := u₂ - A - 1) hMpos; linarith
          have hdiff2_ge : ((u₂ - A - 1) / M) * M ≤ u₂ - A - 1 := by
            rw [mul_comm]; exact Nat.mul_div_le _ _
          dsimp only at heq
          rw [heq] at hdiff_lt hdiff_ge
          have hM_mul : ((u₂ - A - 1) / M + 1) * M = ((u₂ - A - 1) / M) * M + M := by ring
          rw [hM_mul] at hdiff_lt hdiff2_lt
          have hgap : (u₁ ≤ u₂ ∧ u₂ - u₁ < M) ∨ (u₂ ≤ u₁ ∧ u₁ - u₂ < M) := by omega
          rcases hgap with ⟨hle, hlt⟩ | ⟨hle, hlt⟩
          · have hdvd : M ∣ u₂ - u₁ := by
              have : (u₂ - u₁) % M = 0 := by
                have hsub : u₁ + (u₂ - u₁) = u₂ := Nat.add_sub_of_le hle
                have h2 : (u₁ % M + (u₂ - u₁) % M) % M = u₁ % M := by
                  rw [← Nat.add_mod, hsub, hm]
                have hlt1 : u₁ % M < M := Nat.mod_lt u₁ hMpos
                have hlt2 : (u₂ - u₁) % M < M := Nat.mod_lt (u₂ - u₁) hMpos
                by_cases hs : u₁ % M + (u₂ - u₁) % M < M
                · rw [Nat.mod_eq_of_lt hs] at h2; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
              exact Nat.dvd_of_mod_eq_zero this
            have h0 : u₂ - u₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
          · have hdvd : M ∣ u₁ - u₂ := by
              have : (u₁ - u₂) % M = 0 := by
                have hsub : u₂ + (u₁ - u₂) = u₁ := Nat.add_sub_of_le hle
                have h2 : (u₂ % M + (u₁ - u₂) % M) % M = u₂ % M := by
                  rw [← Nat.add_mod, hsub, hm]
                have hlt1 : u₂ % M < M := Nat.mod_lt u₂ hMpos
                have hlt2 : (u₁ - u₂) % M < M := Nat.mod_lt (u₁ - u₂) hMpos
                by_cases hs : u₂ % M + (u₁ - u₂) % M < M
                · rw [Nat.mod_eq_of_lt hs] at h2; omega
                · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
              exact Nat.dvd_of_mod_eq_zero this
            have h0 : u₁ - u₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
            omega
      simpa only [Finset.card_range] using hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Nat.zero_le _
  · have hemp : (Finset.Ioc A B).filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q) ∧ d ∣ u) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, huQ, hdu⟩
      have hg_ne1 : Nat.gcd d Q ≠ 1 := hdQ
      obtain ⟨p, hpr, hpg⟩ := Nat.exists_prime_and_dvd hg_ne1
      have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_left d Q)
      have hpQ : p ∣ Q := dvd_trans hpg (Nat.gcd_dvd_right d Q)
      have hpu : p ∣ u := dvd_trans hpd hdu
      have hmodQ : 2 ≡ u [MOD Q] := (ZMod.natCast_eq_natCast_iff 2 u Q).mp (by simpa using huQ)
      have hmodp : 2 ≡ u [MOD p] := hmodQ.of_dvd hpQ
      have hp2 : p ∣ 2 := Nat.dvd_of_mod_eq_zero (by rw [hmodp, Nat.mod_eq_zero_of_dvd hpu])
      exact hpr.ne_one (Nat.dvd_one.mp (hd2 ▸ Nat.dvd_gcd hpd hp2))
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

private lemma phiJ_indicator_expand_C (hit : ℕ → ℕ → Prop) (J Avoid : Finset ℕ) (u : ℕ) :
    (if (∀ j ∈ J, hit j u) ∧ (∀ j ∈ Avoid, ¬ hit j u) then (1 : ℂ) else 0) =
      ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card * (if ∀ j ∈ J' ∪ Avoid, ¬ hit j u then (1 : ℂ) else 0) := by
  by_cases hAv : ∀ j ∈ Avoid, ¬ hit j u
  · have hif : (if (∀ j ∈ J, hit j u) ∧ (∀ j ∈ Avoid, ¬ hit j u) then (1 : ℂ) else 0) =
        if ∀ j ∈ J, hit j u then (1 : ℂ) else 0 := by split_ifs <;> tauto
    rw [hif]
    have hprod : (if ∀ j ∈ J, hit j u then (1 : ℂ) else 0) =
        ∏ j ∈ J, ((1 : ℂ) + if ¬ hit j u then (-1 : ℂ) else 0) := by
      by_cases hJ : ∀ j ∈ J, hit j u
      · rw [ite_eq_left hJ]
        symm
        refine Finset.prod_eq_one fun j hj => by rw [ite_eq_right (not_not.mpr (hJ j hj)), add_zero]
      · rw [ite_eq_right hJ]
        push Not at hJ
        obtain ⟨j₀, hj₀, hnh⟩ := hJ
        symm
        exact Finset.prod_eq_zero hj₀ (by rw [ite_eq_left hnh]; norm_num)
    rw [hprod, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun J' _ => ?_
    by_cases hJ' : ∀ j ∈ J', ¬ hit j u
    · have hu' : ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun j hj =>
        (Finset.mem_union.mp hj).elim (hJ' j) (hAv j)
      rw [ite_eq_left hu', mul_one]
      calc ∏ j ∈ J', (if ¬ hit j u then (-1 : ℂ) else 0)
          = ∏ _j ∈ J', (-1 : ℂ) := Finset.prod_congr rfl fun j hj => ite_eq_left (hJ' j hj)
        _ = (-1 : ℂ) ^ J'.card := Finset.prod_const _
    · have nhu' : ¬ ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun h => hJ' fun j hj => h j (Finset.mem_union_left _ hj)
      rw [ite_eq_right nhu', mul_zero]
      push Not at hJ'
      obtain ⟨j₀, hj₀, hh⟩ := hJ'
      exact Finset.prod_eq_zero hj₀ (ite_eq_right (not_not.mpr hh))
  · rw [ite_eq_right (fun h => hAv h.2)]
    symm
    refine Finset.sum_eq_zero fun J' _ => ?_
    have nhu' : ¬ ∀ j ∈ J' ∪ Avoid, ¬ hit j u := fun h => hAv fun j hj => h j (Finset.mem_union_right _ hj)
    rw [ite_eq_right nhu', mul_zero]

/-! ### 2. Non-Principal GRH Character Bounds on Odd Integers -/

private lemma norm_sum_Ioc_dvd_mono_le {C_grh : ℝ} (hC : 0 < C_grh)
    (hGRH_Ioc : ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (A B : ℕ), A ≤ B → 2 ≤ B →
        ‖∑ n ∈ Finset.Ioc A B, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
          C_grh * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ))
    {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1)
    {X m A B : ℕ} (hX : 2 ≤ X) (hm : 1 ≤ m) (hAB : A ≤ B) (hBX : B ≤ X)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max) (hw_bd : ∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max)
    (hw_mono : MonotoneOn w (Finset.Ioc A B : Set ℕ)) :
    ‖∑ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
      2 * (C_grh + 1) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  have hbij : (∑ u ∈ (Finset.Ioc A B).filter (fun u => m ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
      (z_c ^ ArithmeticFunction.cardFactors m * χ (m : ZMod Q)) *
        ∑ k ∈ Finset.Ioc (A / m) (B / m),
          (w (m * k) : ℂ) * (z_c ^ ArithmeticFunction.cardFactors k * χ (k : ZMod Q)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u / m) ?_ ?_ ?_ ?_
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hmu⟩
      rcases Finset.mem_Ioc.mp huI with ⟨hAu, huB⟩
      have hmul : m * (u / m) = u := Nat.mul_div_cancel' hmu
      refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right huB⟩
      by_contra hle
      push Not at hle
      have h1 : m * (u / m) ≤ m * (A / m) := Nat.mul_le_mul_left m hle
      have h2 : m * (A / m) ≤ A := Nat.mul_div_le A m
      omega
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2
      rw [← h1, ← h2, heq]
    · intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
      have hA_lt : A < m * k := by
        have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hAk
        rw [mul_comm] at this
        exact this
      have hB_le : m * k ≤ B := (Nat.mul_le_mul_left m hkB).trans (Nat.mul_div_le B m)
      exact ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩, dvd_mul_right m k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huI, hmu⟩
      have hmul : m * (u / m) = u := Nat.mul_div_cancel' hmu
      have hu_pos : 0 < u := Nat.zero_lt_of_lt (Finset.mem_Ioc.mp huI).1
      have hk_ne : u / m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
      have hcf : ArithmeticFunction.cardFactors u =
          ArithmeticFunction.cardFactors m + ArithmeticFunction.cardFactors (u / m) := by
        conv_lhs => rw [← hmul]
        exact ArithmeticFunction.cardFactors_mul (by omega) hk_ne
      have hch : χ (u : ZMod Q) = χ (m : ZMod Q) * χ ((u / m : ℕ) : ZMod Q) := by
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, map_mul]
      rw [hmul, hcf, pow_add, hch]; ring
  rw [hbij, norm_mul]
  have hfac_le : ‖z_c ^ ArithmeticFunction.cardFactors m * χ (m : ZMod Q)‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    have h1 : ‖z_c‖ ^ ArithmeticFunction.cardFactors m ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    have h2 : ‖χ (m : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    nlinarith [norm_nonneg (χ (m : ZMod Q)), pow_nonneg (norm_nonneg z_c) (ArithmeticFunction.cardFactors m)]
  refine (mul_le_mul_of_nonneg_right hfac_le (norm_nonneg _)).trans ?_
  rw [one_mul]
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ (1 / 1000 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne Q))) (by norm_num)
  have hX78 : (1 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  let M_bd : ℝ := (C_grh + 1) * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)
  have hM_nn : 0 ≤ M_bd := by dsimp only [M_bd]; positivity
  have hBm_le : B / m ≤ X := (Nat.div_le_self B m).trans hBX
  have hsub_bd : ∀ k, A / m ≤ k → k ≤ B / m →
      ‖∑ n ∈ Finset.Ioc (A / m) k, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖ ≤ M_bd := by
    intro k hk1 hk2
    by_cases hk_ge2 : 2 ≤ k
    · have h1 := hGRH_Ioc z_c hz Q χ hχ (A / m) k hk1 hk_ge2
      have hkX : (k : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) ^ (7 / 8 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast hk2.trans hBm_le) (by norm_num)
      calc _ ≤ C_grh * (k : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := h1
        _ ≤ C_grh * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkX hC.le) (by positivity)
        _ ≤ M_bd := by
            dsimp only [M_bd]
            have hnn : 0 ≤ (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by positivity
            nlinarith
    · have hk_le1 : k ≤ 1 := by omega
      have hcard : (Finset.Ioc (A / m) k).card ≤ 1 := by
        rw [Nat.card_Ioc]; exact (Nat.sub_le _ _).trans hk_le1
      calc ‖∑ n ∈ Finset.Ioc (A / m) k, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖
          ≤ ∑ n ∈ Finset.Ioc (A / m) k, ‖z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ioc (A / m) k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_pow]
            have h1 := pow_le_one₀ (norm_nonneg z_c) hz (n := ArithmeticFunction.cardFactors n)
            have h2 := DirichletCharacter.norm_le_one χ (n : ZMod Q)
            nlinarith [norm_nonneg (χ (n : ZMod Q))]
        _ = ((Finset.Ioc (A / m) k).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
        _ ≤ M_bd := by
            have hprod : 1 ≤ (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by nlinarith
            dsimp only [M_bd]; nlinarith
  have hmap_mem : ∀ k ∈ Finset.Ioc (A / m) (B / m), m * k ∈ Finset.Ioc A B := by
    intro k hk
    rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩
    have hA_lt : A < m * k := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mp hAk; rw [mul_comm] at this; exact this
    have hB_le : m * k ≤ B := (Nat.mul_le_mul_left m hkB).trans (Nat.mul_div_le B m)
    exact Finset.mem_Ioc.mpr ⟨hA_lt, hB_le⟩
  have habel := norm_sum_Ioc_mul_monotone_le (A := A / m) (B := B / m)
    (f := fun n => z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod Q))
    (w := fun k => w (m * k)) (W := W_max) (M := M_bd)
    (hM := hM_nn) (hW := hW) (hAB := Nat.div_le_div_right hAB)
    (fun k hk => (hw_bd (m * k) (hmap_mem k hk)).1)
    (fun k hk => (hw_bd (m * k) (hmap_mem k hk)).2)
    (fun n hn1 hn2 => hw_mono (hmap_mem n (Finset.mem_Ioc.mpr ⟨hn1, hn2.le⟩))
      (hmap_mem (n + 1) (Finset.mem_Ioc.mpr ⟨by omega, hn2⟩)) (Nat.mul_le_mul_left m (Nat.le_succ n)))
    hsub_bd
  calc _ ≤ 2 * W_max * M_bd := habel
    _ = 2 * (C_grh + 1) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
        dsimp only [M_bd]; ring

private lemma norm_sum_Ioc_odd_dvd_mono_le {C_grh : ℝ} (hC : 0 < C_grh)
    (hGRH_Ioc : ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (A B : ℕ), A ≤ B → 2 ≤ B →
        ‖∑ n ∈ Finset.Ioc A B, z_c ^ ArithmeticFunction.cardFactors n * χ (n : ZMod q)‖ ≤
          C_grh * (B : ℝ) ^ (7 / 8 : ℝ) * (q : ℝ) ^ (1 / 1000 : ℝ))
    {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) {Q : ℕ} [NeZero Q] {χ : DirichletCharacter ℂ Q} (hχ : χ ≠ 1)
    {X r A B : ℕ} (hX : 2 ≤ X) (hr : 1 ≤ r) (hrodd : Odd r) (hAB : A ≤ B) (hBX : B ≤ X)
    {w : ℕ → ℝ} {W_max : ℝ} (hW : 0 ≤ W_max) (hw_bd : ∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max)
    (hw_mono : MonotoneOn w (Finset.Ioc A B : Set ℕ)) :
    ‖∑ u ∈ ((Finset.Ioc A B).filter Odd).filter (fun u => r ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
      4 * (C_grh + 1) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  have hr2 : (2 : ℕ).Coprime r := ((coprime_two_iff_odd r).mpr hrodd).symm
  have hsplit : (∑ u ∈ ((Finset.Ioc A B).filter Odd).filter (fun u => r ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
      (∑ u ∈ (Finset.Ioc A B).filter (fun u => r ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) -
      (∑ u ∈ (Finset.Ioc A B).filter (fun u => (2 * r) ∣ u),
        (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not ((Finset.Ioc A B).filter (fun u => r ∣ u))
      (fun u => Odd u)
      (fun u => (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))).symm
    have hf1 : ((Finset.Ioc A B).filter (fun u => r ∣ u)).filter Odd =
        ((Finset.Ioc A B).filter Odd).filter (fun u => r ∣ u) := by
      ext u; simp only [Finset.mem_filter]; tauto
    have hf2 : ((Finset.Ioc A B).filter (fun u => r ∣ u)).filter (fun u => ¬ Odd u) =
        (Finset.Ioc A B).filter (fun u => (2 * r) ∣ u) := by
      ext u
      simp only [Finset.mem_filter, Nat.not_odd_iff_even, even_iff_two_dvd]
      constructor
      · rintro ⟨⟨huI, hru⟩, h2u⟩
        exact ⟨huI, hr2.mul_dvd_of_dvd_of_dvd h2u hru⟩
      · rintro ⟨huI, h2ru⟩
        exact ⟨⟨huI, dvd_trans (dvd_mul_left r 2) h2ru⟩, dvd_trans (dvd_mul_right 2 r) h2ru⟩
    rw [hf1, hf2] at hpart
    linear_combination -hpart
  rw [hsplit]
  have h1 := norm_sum_Ioc_dvd_mono_le hC hGRH_Ioc hz hχ hX hr hAB hBX hW hw_bd hw_mono
  have h2 := norm_sum_Ioc_dvd_mono_le hC hGRH_Ioc hz hχ hX (by omega : 1 ≤ 2 * r) hAB hBX hW hw_bd hw_mono
  exact (norm_sub_le _ _).trans (by linarith only [h1, h2])

private lemma indicator_modEq_two_decomp {Q : ℕ} [NeZero Q] (hQ2 : Q.Coprime 2) (u : ℕ) :
    (if (2 : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) =
      ((Q.totient : ℂ)⁻¹ * (if u.Coprime Q then (1 : ℂ) else 0)) +
      (Q.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
          χ (2 : ZMod Q)⁻¹ * χ (u : ZMod Q) := by
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hphi_ne : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hQpos).ne'
  have h2unit : IsUnit ((2 : ℕ) : ZMod Q) := (ZMod.isUnit_iff_coprime 2 Q).mpr hQ2.symm
  have h2unit' : IsUnit (2 : ZMod Q) := by simpa using h2unit
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) h2unit' (u : ZMod Q)
  have h1 : (if (2 : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) =
      (Q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, χ (2 : ZMod Q)⁻¹ * χ (u : ZMod Q) := by
    rw [horth]
    split_ifs
    · exact (inv_mul_cancel₀ hphi_ne).symm
    · rw [mul_zero]
  rw [h1]
  have hsplit : (∑ χ : DirichletCharacter ℂ Q, χ (2 : ZMod Q)⁻¹ * χ (u : ZMod Q)) =
      ((1 : DirichletCharacter ℂ Q) (2 : ZMod Q)⁻¹ * (1 : DirichletCharacter ℂ Q) (u : ZMod Q)) +
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
        χ (2 : ZMod Q)⁻¹ * χ (u : ZMod Q) := by
    have hs := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ Q))
      (fun χ => χ (2 : ZMod Q)⁻¹ * χ (u : ZMod Q)) (Finset.mem_univ (1 : DirichletCharacter ℂ Q))
    rw [← hs]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext χ; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
  rw [hsplit, mul_add]
  congr 2
  have h2inv_unit : IsUnit ((2 : ZMod Q)⁻¹) :=
    isUnit_iff_exists_inv.mpr ⟨(2 : ZMod Q), (ZMod.inv_mul_eq_one_of_isUnit h2unit' (2 : ZMod Q)).mpr rfl⟩
  have h12 : (1 : DirichletCharacter ℂ Q) (2 : ZMod Q)⁻¹ = 1 := MulChar.one_apply h2inv_unit
  rw [h12, one_mul]
  by_cases hu : u.Coprime Q
  · rw [ite_eq_left hu]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime u Q).mpr hu)
  · rw [ite_eq_right hu]
    exact MulChar.map_nonunit (1 : DirichletCharacter ℂ Q) (by rwa [ZMod.isUnit_iff_coprime])

private lemma nonprincipal_avg_avoid_primes_shift2_bound (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (X Q : ℕ) [NeZero Q], Q.Coprime 2 → 2 ≤ X →
      ∀ (A B : ℕ), A ≤ B → B ≤ X →
      ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ 2 < p) →
      ∀ (R : ℕ),
      ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc A B, 0 ≤ w u ∧ w u ≤ W_max) →
        MonotoneOn w (Finset.Ioc A B : Set ℕ) →
        ‖(Q.totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1),
              χ (2 : ZMod Q)⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ ∀ p ∈ P, ¬ p ∣ u),
                  (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)‖ ≤
          2 * W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
            ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
            ((P.powersetCard (2 * R)).card : ℝ)) +
          C * ((P.powerset.filter (fun s => s.card ≤ 2 * R)).card : ℝ) *
            W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
  obtain ⟨C_grh, hCgrh, hGRH_Ioc⟩ := norm_sum_Ioc_cpow_cardFactors_mul_char_le hGRH
  refine ⟨4 * (C_grh + 1), by positivity, fun z_c hz X Q _ hQ2 hX A B hAB hBX P hP R w W_max hW hw_bd hw_mono => ?_⟩
  have hQpos : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  have hphi_pos : 0 < Q.totient := Nat.totient_pos.mpr hQpos
  have hphi_posR : (0 : ℝ) < (Q.totient : ℝ) := Nat.cast_pos.mpr hphi_pos
  have hphi_ge1 : (1 : ℝ) ≤ (Q.totient : ℝ) := by exact_mod_cast hphi_pos
  have hphi_le_Q : (Q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
  set S_bonf := P.powerset.filter (fun s => s.card ≤ 2 * R)
  set U_base := (Finset.Ioc A B).filter Odd
  set X_np := Finset.univ.filter (fun χ : DirichletCharacter ℂ Q => χ ≠ 1)
  let B_ind : ℕ → ℝ := fun u => ∑ s ∈ S_bonf, if (∏ p ∈ s, p) ∣ u then (-1 : ℝ) ^ s.card else 0
  let Err_ind : ℕ → ℝ := fun u => (if ∀ p ∈ P, ¬ p ∣ u then (1 : ℝ) else 0) - B_ind u
  let M_part : ℂ := (Q.totient : ℂ)⁻¹ *
      ∑ χ ∈ X_np, χ (2 : ZMod Q)⁻¹ *
        ∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))
  let E_part : ℂ := (Q.totient : ℂ)⁻¹ *
      ∑ χ ∈ X_np, χ (2 : ZMod Q)⁻¹ *
        ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))
  have hsplit : (Q.totient : ℂ)⁻¹ *
        ∑ χ ∈ X_np, χ (2 : ZMod Q)⁻¹ *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ ∀ p ∈ P, ¬ p ∣ u),
            (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) = M_part + E_part := by
    dsimp only [M_part, E_part]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    have hfilt : (Finset.Ioc A B).filter (fun u => Odd u ∧ ∀ p ∈ P, ¬ p ∣ u) =
        U_base.filter (fun u => ∀ p ∈ P, ¬ p ∣ u) := by
      ext u; simp only [U_base, Finset.mem_filter, and_assoc]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [Err_ind]
    split_ifs <;> push_cast <;> ring
  rw [hsplit]
  have hM_le : ‖M_part‖ ≤ 4 * (C_grh + 1) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
    dsimp only [M_part]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hcard_le : (X_np.card : ℝ) ≤ (Q.totient : ℝ) := by
      have h1 : X_np.card ≤ Fintype.card (DirichletCharacter ℂ Q) :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq Finset.card_univ
      have h2 : Fintype.card (DirichletCharacter ℂ Q) = Q.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ Q
      exact_mod_cast (h2 ▸ h1)
    have hsingle : ∀ χ ∈ X_np,
        ‖∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))‖ ≤
          4 * (C_grh + 1) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
      intro χ hχ_mem
      have hχ_ne : χ ≠ 1 := (Finset.mem_filter.mp hχ_mem).2
      have hswap : (∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))) =
          ∑ s ∈ S_bonf, (-1 : ℂ) ^ s.card *
            ∑ u ∈ U_base.filter (fun u => (∏ p ∈ s, p) ∣ u),
              (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q) := by
        dsimp only [B_ind]
        simp_rw [Complex.ofReal_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter (s := U_base)]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp [mul_assoc]
      rw [hswap]
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _s ∈ S_bonf, 4 * (C_grh + 1) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            have hsP : s ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
            have hr1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hP p (hsP hp)).1.one_le
            have hrodd : Odd (∏ p ∈ s, p) := by
              rw [← coprime_two_iff_odd]
              refine Nat.Coprime.prod_left fun p hp => ?_
              have hpr := (hP p (hsP hp)).1
              have hgt2 := (hP p (hsP hp)).2
              exact (coprime_two_iff_odd p).mpr (hpr.odd_of_ne_two (by omega))
            exact norm_sum_Ioc_odd_dvd_mono_le hCgrh hGRH_Ioc hz hχ_ne hX hr1 hrodd hAB hBX hW hw_bd hw_mono
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hsum_le : ‖∑ χ ∈ X_np, χ (2 : ZMod Q)⁻¹ *
          ∑ u ∈ U_base, (B_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))‖ ≤
        (X_np.card : ℝ) * (4 * (C_grh + 1) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _χ ∈ X_np, (4 * (C_grh + 1) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun χ hχ => ?_
            rw [norm_mul]
            have h1 : ‖χ (2 : ZMod Q)⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
            exact (mul_le_mul h1 (hsingle χ hχ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc (Q.totient : ℝ)⁻¹ * ‖∑ χ ∈ X_np, _‖
        ≤ (Q.totient : ℝ)⁻¹ * ((X_np.card : ℝ) * (4 * (C_grh + 1) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hphi_posR.le)
      _ ≤ (Q.totient : ℝ)⁻¹ * ((Q.totient : ℝ) * (4 * (C_grh + 1) * (S_bonf.card : ℝ) * W_max * (X : ℝ) ^ (7 / 8 : ℝ) * (Q : ℝ) ^ (1 / 1000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le (by positivity)) (inv_nonneg.mpr hphi_posR.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hphi_posR.ne', one_mul]
  have hE_le : ‖E_part‖ ≤ 2 * W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
        ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
        ((P.powersetCard (2 * R)).card : ℝ)) := by
    have hE_rew : E_part =
        (∑ u ∈ U_base.filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q)),
          (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)) -
        (Q.totient : ℂ)⁻¹ *
          ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u) := by
      dsimp only [E_part]
      have hswap : (Q.totient : ℂ)⁻¹ *
            ∑ χ ∈ X_np, χ (2 : ZMod Q)⁻¹ *
              ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q)) =
          ∑ u ∈ U_base,
            ((Q.totient : ℂ)⁻¹ * ∑ χ ∈ X_np, χ (2 : ZMod Q)⁻¹ * χ (u : ZMod Q)) *
              ((Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)) := by
        rw [Finset.mul_sum]
        have h1 : ∀ χ ∈ X_np, (Q.totient : ℂ)⁻¹ * (χ (2 : ZMod Q)⁻¹ *
              ∑ u ∈ U_base, (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod Q))) =
            ∑ u ∈ U_base, (Q.totient : ℂ)⁻¹ * (χ (2 : ZMod Q)⁻¹ * χ (u : ZMod Q)) *
              ((Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)) := fun χ _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum, Finset.sum_mul]
      rw [hswap, Finset.sum_filter (s := U_base), Finset.sum_filter (s := U_base),
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      have horth := indicator_modEq_two_decomp hQ2 u
      have hsub : (Q.totient : ℂ)⁻¹ * ∑ χ ∈ X_np, χ (2 : ZMod Q)⁻¹ * χ (u : ZMod Q) =
          (if (2 : ZMod Q) = (u : ZMod Q) then (1 : ℂ) else 0) -
          (Q.totient : ℂ)⁻¹ * (if u.Coprime Q then (1 : ℂ) else 0) := by
        dsimp only [X_np]; linear_combination -horth
      rw [hsub]; split_ifs <;> ring
    have hpt_err : ∀ u ∈ U_base,
        ‖(Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)‖ ≤
          W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
      intro u hu
      have huI : u ∈ Finset.Ioc A B := (Finset.mem_filter.mp hu).1
      have hwu := hw_bd u huI
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hwu.1, norm_pow]
      have h1 : |Err_ind u| ≤ ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
        bonferroni_avoid_primes (fun p hp => (hP p hp).1) R u
      have h2 : w u * ‖z_c‖ ^ ArithmeticFunction.cardFactors u ≤ W_max := by
        have ha : ‖z_c‖ ^ ArithmeticFunction.cardFactors u ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
        exact (mul_le_mul hwu.2 ha (by positivity) hW).trans_eq (mul_one _)
      exact (mul_le_mul h1 h2 (mul_nonneg hwu.1 (by positivity))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans_eq (mul_comm _ _)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * R) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmult : ∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]
      have hrew_prod : ∀ s ∈ P.powersetCard (2 * R),
          (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := fun s _ => by
        rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ => (one_div _).symm
      rw [Finset.sum_congr rfl hrew_prod]
      exact sum_powersetCard_prod_le (fun _ _ => by positivity) (2 * R)
    have hE1 : ‖∑ u ∈ U_base.filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q)),
          (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)‖ ≤
        W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
          ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
          ((P.powersetCard (2 * R)).card : ℝ)) := by
      calc _ ≤ ∑ u ∈ U_base.filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q)),
              W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => hpt_err u (Finset.mem_filter.mp hu).1)
        _ ≤ ∑ u ∈ (Finset.Ioc A B).filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q)),
              W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ =>
              mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
            rcases Finset.mem_filter.mp hu with ⟨huU, huQ⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp huU).1, huQ⟩
        _ = W_max * ∑ s ∈ P.powersetCard (2 * R),
              (((Finset.Ioc A B).filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q) ∧ (∏ p ∈ s, p) ∣ u)).card : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext u; simp only [Finset.mem_filter, and_assoc]
        _ ≤ W_max * ∑ s ∈ P.powersetCard (2 * R),
              (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
            have hsP := (Finset.mem_powersetCard.mp hs).1
            set d := ∏ p ∈ s, p
            have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP p (hsP hp)).1.one_le
            have hd2 : d.Coprime 2 := Nat.Coprime.prod_left fun p hp =>
              (coprime_two_iff_odd p).mpr ((hP p (hsP hp)).1.odd_of_ne_two (by have := (hP p (hsP hp)).2; omega))
            have hcnt : (((Finset.Ioc A B).filter (fun u : ℕ => (2 : ZMod Q) = (u : ZMod Q) ∧ d ∣ u)).card : ℝ) ≤
                (((B - A) / (Q * d) : ℕ) : ℝ) + 1 := by
              exact_mod_cast card_Ioc_modEq_two_and_dvd_le hQpos hd1 hd2 hAB
            have hdiv : (((B - A) / (Q * d) : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / ((Q : ℝ) * (d : ℝ)) := by
              rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hQpos) (Nat.cast_pos.mpr hd1))]
              exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (B - A) (Q * d))
            have hphiQ : ((B - A : ℕ) : ℝ) / ((Q : ℝ) * (d : ℝ)) ≤
                ((B - A : ℕ) : ℝ) / (Q.totient : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
              rw [mul_one_div, div_div]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hphi_posR (Nat.cast_pos.mpr hd1))
                (mul_le_mul_of_nonneg_right hphi_le_Q (Nat.cast_nonneg d))
            linarith
        _ = W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
              (∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
              ((P.powersetCard (2 * R)).card : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (by positivity)) le_rfl) hW
    have hE2 : ‖(Q.totient : ℂ)⁻¹ *
          ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)‖ ≤
        W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
          ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
          ((P.powersetCard (2 * R)).card : ℝ)) := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hinner : ‖∑ u ∈ U_base.filter (fun u => u.Coprime Q),
            (Err_ind u : ℂ) * ((w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u)‖ ≤
          W_max * (((B - A : ℕ) : ℝ) *
            ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
            ((P.powersetCard (2 * R)).card : ℝ)) := by
        calc _ ≤ ∑ u ∈ U_base.filter (fun u => u.Coprime Q),
                W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => hpt_err u (Finset.mem_filter.mp hu).1)
          _ ≤ ∑ u ∈ Finset.Ioc A B,
                W_max * ∑ s ∈ P.powersetCard (2 * R), if (∏ p ∈ s, p) ∣ u then (1 : ℝ) else 0 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1)
                (fun _ _ _ => mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
          _ = W_max * ∑ s ∈ P.powersetCard (2 * R),
                (((Finset.Ioc A B).filter (fun u => (∏ p ∈ s, p) ∣ u)).card : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
              refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter]; simp
          _ ≤ W_max * ∑ s ∈ P.powersetCard (2 * R),
                (((B - A : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
              have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp =>
                (hP p ((Finset.mem_powersetCard.mp hs).1 hp)).1.one_le
              have h1 : (((Finset.Ioc A B).filter (fun u => (∏ p ∈ s, p) ∣ u)).card : ℝ) ≤
                  (((B - A) / (∏ p ∈ s, p) : ℕ) : ℝ) + 1 := by exact_mod_cast card_Ioc_dvd_le hd1 hAB
              have h2 : (((B - A) / (∏ p ∈ s, p) : ℕ) : ℝ) ≤
                  ((B - A : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
                rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hd1)]
                exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (B - A) (∏ p ∈ s, p))
              linarith
          _ = W_max * (((B - A : ℕ) : ℝ) * (∑ s ∈ P.powersetCard (2 * R), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
                ((P.powersetCard (2 * R)).card : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
          _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (Nat.cast_nonneg _)) le_rfl) hW
      have hinv1 : (Q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hphi_ge1
      calc (Q.totient : ℝ)⁻¹ * ‖∑ u ∈ _, _‖
          ≤ (Q.totient : ℝ)⁻¹ * (W_max * (((B - A : ℕ) : ℝ) *
              ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
              ((P.powersetCard (2 * R)).card : ℝ))) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hphi_posR.le)
        _ = W_max * (((B - A : ℕ) : ℝ) / (Q.totient : ℝ) *
              ((∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ (2 * R) / (Nat.factorial (2 * R) : ℝ)) +
              (Q.totient : ℝ)⁻¹ * ((P.powersetCard (2 * R)).card : ℝ)) := by ring
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hW
            exact (mul_le_mul_of_nonneg_right hinv1 (Nat.cast_nonneg _)).trans_eq (one_mul _)
    rw [hE_rew]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hE1, hE2]
  exact (norm_add_le M_part E_part).trans (by linarith [hM_le, hE_le])

/-! ### 3. Character Decomposition for Rough Progressions `q * c + 2` -/

private lemma reindex_prog_add_two {q d N₁ N₂ : ℕ} (hq : 1 ≤ q) (hq_odd : Odd q) (hd : 1 ≤ d)
    (g : ℕ → ℂ) :
    (∑ c ∈ ((Finset.Ioc N₁ N₂).filter Odd).filter (fun c => d ∣ c), g (q * c + 2)) =
      ∑ u ∈ ((Finset.Ioc (q * N₁ + 2) (q * N₂ + 2)).filter Odd).filter
          (fun u : ℕ => (2 : ZMod (q * d)) = (u : ZMod (q * d))), g u := by
  have hqd_pos : 0 < q * d := Nat.mul_pos hq hd
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  have hodd_iff : ∀ c : ℕ, Odd (q * c + 2) ↔ Odd c := by
    intro c
    rw [Nat.odd_iff, Nat.odd_iff, Nat.add_mod, Nat.mul_mod, hq_mod, one_mul]
    omega
  refine Finset.sum_bij (fun c _ => q * c + 2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro c hc
    rcases Finset.mem_filter.mp hc with ⟨hc1, hdc⟩
    rcases Finset.mem_filter.mp hc1 with ⟨hcI, hcodd⟩
    rcases Finset.mem_Ioc.mp hcI with ⟨hN1c, hcN2⟩
    have hlo : q * N₁ + 2 < q * c + 2 := by
      have h1 : q * N₁ < q * c := Nat.mul_lt_mul_of_pos_left hN1c hq
      omega
    have hhi : q * c + 2 ≤ q * N₂ + 2 := by
      have h1 : q * c ≤ q * N₂ := Nat.mul_le_mul_left q hcN2
      omega
    have hmod : (2 : ZMod (q * d)) = ((q * c + 2 : ℕ) : ZMod (q * d)) := by
      rw [show (2 : ZMod (q * d)) = ((2 : ℕ) : ZMod (q * d)) by simp, ZMod.natCast_eq_natCast_iff]
      obtain ⟨k, rfl⟩ := hdc
      change 2 % (q * d) = (q * (d * k) + 2) % (q * d)
      rw [show q * (d * k) + 2 = 2 + (q * d) * k by ring, Nat.add_mul_mod_self_left]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlo, hhi⟩, (hodd_iff c).mpr hcodd⟩, hmod⟩
  · intro c₁ _ c₂ _ heq
    have hqc : q * c₁ = q * c₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left hq hqc
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu1, huQ⟩
    rcases Finset.mem_filter.mp hu1 with ⟨huI, huodd⟩
    rcases Finset.mem_Ioc.mp huI with ⟨hlo, hhi⟩
    have h2_le : 2 ≤ u := by omega
    have hmod : 2 ≡ u [MOD q * d] := (ZMod.natCast_eq_natCast_iff 2 u (q * d)).mp (by simpa using huQ)
    have hqd_dvd : q * d ∣ u - 2 := by
      have : (u - 2) % (q * d) = 0 := by
        have hsub : 2 + (u - 2) = u := Nat.add_sub_of_le h2_le
        have h1 : (2 % (q * d) + (u - 2) % (q * d)) % (q * d) = 2 % (q * d) := by
          rw [← Nat.add_mod, hsub]; exact hmod.symm
        have hlt1 : 2 % (q * d) < q * d := Nat.mod_lt 2 hqd_pos
        have hlt2 : (u - 2) % (q * d) < q * d := Nat.mod_lt (u - 2) hqd_pos
        by_cases hs : 2 % (q * d) + (u - 2) % (q * d) < q * d
        · rw [Nat.mod_eq_of_lt hs] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
      exact Nat.dvd_of_mod_eq_zero this
    obtain ⟨k, hk⟩ := hqd_dvd
    set c := d * k
    have hqc_eq : q * c = u - 2 := by dsimp only [c]; rw [← mul_assoc, ← hk]
    have hu_eq : q * c + 2 = u := by omega
    have hN1c : N₁ < c := by
      have h1 : q * N₁ < q * c := by omega
      exact Nat.lt_of_mul_lt_mul_left h1
    have hcN2 : c ≤ N₂ := by
      have h1 : q * c ≤ q * N₂ := by omega
      exact Nat.le_of_mul_le_mul_left h1 hq
    have hcodd : Odd c := (hodd_iff c).mp (hu_eq.symm ▸ huodd)
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hN1c, hcN2⟩, hcodd⟩,
      dvd_mul_right d k⟩, hu_eq⟩

lemma rough_prog_char_decomp_shift2 (hGRH : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z_c : ℂ), ‖z_c‖ ≤ 1 →
      ∀ (X z q N₁ N₂ R₁ R₂ : ℕ), 2 ≤ X → 8 ≤ z →
        1 ≤ q → (∀ p ∈ q.primeFactors, z < p) →
        N₁ ≤ N₂ → q * N₂ + 2 ≤ X →
      ∀ (J Avoid : Finset ℕ) (Pool : ℕ → Finset ℕ) (P_all : Finset ℕ),
        (∀ j ∈ J ∪ Avoid, Pool j ⊆ P_all) →
        (∀ p ∈ P_all, Nat.Prime p ∧ 2 < p) →
      ∀ (w : ℕ → ℝ) (W_max : ℝ), 0 ≤ W_max →
        (∀ u ∈ Finset.Ioc (q * N₁ + 2) (q * N₂ + 2), 0 ≤ w u ∧ w u ≤ W_max) →
        MonotoneOn w (Finset.Ioc (q * N₁ + 2) (q * N₂ + 2) : Set ℕ) →
      let F_J : ℕ → ℂ := fun u =>
        if (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ∀ p ∈ Pool j, ¬ p ∣ u)
        then z_c ^ ArithmeticFunction.cardFactors u else 0
      let S1 := (P1 z 2).powerset.filter (fun s => s.card ≤ 2 * R₁)
      let A := q * N₁ + 2
      let B := q * N₂ + 2
      ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
          (w (q * c + 2) : ℂ) * F_J (q * c + 2)) -
        ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ u.Coprime (q * ∏ p ∈ s, p)),
            (w u : ℂ) * F_J u‖ ≤
        W_max * (((N₂ - N₁ : ℕ) : ℝ) * ((∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) +
          (((P1 z 2).powersetCard (2 * R₁)).card : ℝ)) +
        (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              (S1.card : ℝ) * ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C * (S1.card : ℝ) * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
  obtain ⟨C_np, hCnp, hAvg⟩ := nonprincipal_avg_avoid_primes_shift2_bound hGRH
  refine ⟨C_np, hCnp, fun z_c hz X z q N₁ N₂ R₁ R₂ hX hz8 hq hq_rough hN12 hqN2
    J Avoid Pool P_all hPool_sub hPall w W_max hW hw_bd hw_mono => ?_⟩
  intro F_J S1 A B
  have hq_odd : Odd q := odd_of_isRoughZ (by omega) ⟨hq, hq_rough⟩
  have hq2 : q.Coprime 2 := (coprime_two_iff_odd q).mpr hq_odd
  have hAB : A ≤ B := by
    dsimp only [A, B]
    have : q * N₁ ≤ q * N₂ := Nat.mul_le_mul_left q hN12
    omega
  have hBA_eq : B - A = q * (N₂ - N₁) := by
    dsimp only [A, B]
    rw [Nat.mul_sub]
    have : q * N₁ ≤ q * N₂ := Nat.mul_le_mul_left q hN12
    omega
  have hP1_pr : ∀ p ∈ P1 z 2, Nat.Prime p := fun p hp => (mem_P1_two_iff.mp hp).2.2.1
  set C_base := (Finset.Ioc N₁ N₂).filter Odd
  have hC_eq : (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c) =
      C_base.filter (fun c => ∀ p ∈ P1 z 2, ¬ p ∣ c) := by
    ext c
    simp only [C_base, Finset.mem_filter]
    constructor
    · rintro ⟨hcI, hrough⟩
      have hc1 : 1 ≤ c := by have := (Finset.mem_Ioc.mp hcI).1; omega
      have h := (isRoughZ_iff_odd_avoid_P1 hz8 hc1).mp hrough
      exact ⟨⟨hcI, h.1⟩, h.2⟩
    · rintro ⟨⟨hcI, hodd⟩, hav⟩
      have hc1 : 1 ≤ c := by have := (Finset.mem_Ioc.mp hcI).1; omega
      exact ⟨hcI, (isRoughZ_iff_odd_avoid_P1 hz8 hc1).mpr ⟨hodd, hav⟩⟩
  let B1 : ℕ → ℝ := fun c => ∑ s ∈ S1, if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0
  let Bonf_c : ℂ := ∑ c ∈ C_base, (B1 c : ℂ) * ((w (q * c + 2) : ℂ) * F_J (q * c + 2))
  have hstep1 : ‖(∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (q * c + 2) : ℂ) * F_J (q * c + 2)) - Bonf_c‖ ≤
      W_max * (((N₂ - N₁ : ℕ) : ℝ) * ((∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ)) +
        (((P1 z 2).powersetCard (2 * R₁)).card : ℝ)) := by
    rw [hC_eq, Finset.sum_filter]
    dsimp only [Bonf_c]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ c ∈ C_base,
        ‖(if ∀ p ∈ P1 z 2, ¬ p ∣ c then (w (q * c + 2) : ℂ) * F_J (q * c + 2) else 0) -
          (B1 c : ℂ) * ((w (q * c + 2) : ℂ) * F_J (q * c + 2))‖ ≤
        W_max * ∑ s ∈ (P1 z 2).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 := by
      intro c hc
      have hcI := (Finset.mem_filter.mp hc).1
      rcases Finset.mem_Ioc.mp hcI with ⟨hN1c, hcN2⟩
      have hu_mem : q * c + 2 ∈ Finset.Ioc A B := by
        dsimp only [A, B]
        have h1 : q * c ≤ q * N₂ := Nat.mul_le_mul_left q hcN2
        have h2 : q * N₁ < q * c := Nat.mul_lt_mul_of_pos_left hN1c hq
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      have hwu := hw_bd (q * c + 2) hu_mem
      have hrew : (if ∀ p ∈ P1 z 2, ¬ p ∣ c then (w (q * c + 2) : ℂ) * F_J (q * c + 2) else 0) -
            (B1 c : ℂ) * ((w (q * c + 2) : ℂ) * F_J (q * c + 2)) =
          (((if ∀ p ∈ P1 z 2, ¬ p ∣ c then (1 : ℝ) else 0) - B1 c : ℝ) : ℂ) *
            ((w (q * c + 2) : ℂ) * F_J (q * c + 2)) := by split_ifs <;> push_cast <;> ring
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hwu.1]
      have h1 := bonferroni_avoid_primes hP1_pr R₁ c
      have hF1 : ‖F_J (q * c + 2)‖ ≤ 1 := by
        dsimp only [F_J]; split_ifs
        · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
        · simp
      have h2 : w (q * c + 2) * ‖F_J (q * c + 2)‖ ≤ W_max :=
        (mul_le_mul hwu.2 hF1 (norm_nonneg _) hW).trans_eq (mul_one _)
      exact (mul_le_mul h1 h2 (mul_nonneg hwu.1 (norm_nonneg _))
        (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)).trans_eq (mul_comm _ _)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (2 * R₁) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmult : ∑ s ∈ (P1 z 2).powersetCard (2 * R₁), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) ≤
        (∑ p ∈ P1 z 2, (1 : ℝ) / (p : ℝ)) ^ (2 * R₁) / (Nat.factorial (2 * R₁) : ℝ) := by
      rw [le_div_iff₀ hfac_pos, mul_comm]
      have hrew_prod : ∀ s ∈ (P1 z 2).powersetCard (2 * R₁),
          (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (1 : ℝ) / (p : ℝ) := fun s _ => by
        rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ => (one_div _).symm
      rw [Finset.sum_congr rfl hrew_prod]
      exact sum_powersetCard_prod_le (fun _ _ => by positivity) (2 * R₁)
    calc _ ≤ ∑ c ∈ C_base, W_max * ∑ s ∈ (P1 z 2).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hpt)
      _ ≤ ∑ c ∈ Finset.Ioc N₁ N₂, W_max * ∑ s ∈ (P1 z 2).powersetCard (2 * R₁), if (∏ p ∈ s, p) ∣ c then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg hW (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      _ = W_max * ∑ s ∈ (P1 z 2).powersetCard (2 * R₁),
            (((Finset.Ioc N₁ N₂).filter (fun c => (∏ p ∈ s, p) ∣ c)).card : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun s _ => by rw [← Finset.sum_filter]; simp
      _ ≤ W_max * ∑ s ∈ (P1 z 2).powersetCard (2 * R₁),
            (((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) + 1) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => ?_) hW
          have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hP1_pr p ((Finset.mem_powersetCard.mp hs).1 hp)).one_le
          have h1 : (((Finset.Ioc N₁ N₂).filter (fun c => (∏ p ∈ s, p) ∣ c)).card : ℝ) ≤
              (((N₂ - N₁) / (∏ p ∈ s, p) : ℕ) : ℝ) + 1 := by exact_mod_cast card_Ioc_dvd_le hd1 hN12
          have h2 : (((N₂ - N₁) / (∏ p ∈ s, p) : ℕ) : ℝ) ≤
              ((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
            rw [mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hd1)]
            exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (N₂ - N₁) (∏ p ∈ s, p))
          linarith
      _ = W_max * (((N₂ - N₁ : ℕ) : ℝ) * (∑ s ∈ (P1 z 2).powersetCard (2 * R₁), (1 : ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) +
            (((P1 z 2).powersetCard (2 * R₁)).card : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmult (Nat.cast_nonneg _)) le_rfl) hW
  set Princ_sum : ℂ := ∑ s ∈ S1, ((-1 : ℂ) ^ s.card / (((q * ∏ p ∈ s, p).totient : ℕ) : ℂ)) *
      ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ u.Coprime (q * ∏ p ∈ s, p)),
        (w u : ℂ) * F_J u
  have hBonf_diff : Bonf_c - Princ_sum =
      ∑ s ∈ S1, (-1 : ℂ) ^ s.card *
        (((q * ∏ p ∈ s, p).totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * ∏ p ∈ s, p) => χ ≠ 1),
            χ (2 : ZMod (q * ∏ p ∈ s, p))⁻¹ *
              ∑ u ∈ (Finset.Ioc A B).filter Odd,
                (w u : ℂ) * F_J u * χ (u : ZMod (q * ∏ p ∈ s, p))) := by
    have hswap : Bonf_c = ∑ s ∈ S1, (-1 : ℂ) ^ s.card *
        ∑ u ∈ ((Finset.Ioc A B).filter Odd).filter
            (fun u : ℕ => (2 : ZMod (q * ∏ p ∈ s, p)) = (u : ZMod (q * ∏ p ∈ s, p))),
          (w u : ℂ) * F_J u := by
      dsimp only [Bonf_c, B1]
      simp_rw [Complex.ofReal_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hd1 : 1 ≤ ∏ p ∈ s, p := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
      have h1 : (∑ c ∈ C_base, ((if (∏ p ∈ s, p) ∣ c then (-1 : ℝ) ^ s.card else 0 : ℝ) : ℂ) *
            ((w (q * c + 2) : ℂ) * F_J (q * c + 2))) =
          (-1 : ℂ) ^ s.card * ∑ c ∈ C_base.filter (fun c => (∏ p ∈ s, p) ∣ c), (w (q * c + 2) : ℂ) * F_J (q * c + 2) := by
        rw [Finset.mul_sum, Finset.sum_filter (s := C_base)]
        refine Finset.sum_congr rfl fun c _ => by split_ifs <;> push_cast <;> ring
      rw [h1, reindex_prog_add_two hq hq_odd hd1 (fun u => (w u : ℂ) * F_J u)]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
    set d := ∏ p ∈ s, p
    have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
    have hd2 : d.Coprime 2 := Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsP hp)).2.2
    have hQ_pos : 0 < q * d := Nat.mul_pos hq hd1
    have : NeZero (q * d) := ⟨hQ_pos.ne'⟩
    have hQ2 : (q * d).Coprime 2 := hq2.mul_left hd2
    set U_base := (Finset.Ioc A B).filter Odd
    have horth_sum : (∑ u ∈ U_base.filter (fun u : ℕ => (2 : ZMod (q * d)) = (u : ZMod (q * d))), (w u : ℂ) * F_J u) =
        ((q * d).totient : ℂ)⁻¹ * (∑ u ∈ U_base.filter (fun u => u.Coprime (q * d)), (w u : ℂ) * F_J u) +
        ((q * d).totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
            χ (2 : ZMod (q * d))⁻¹ * ∑ u ∈ U_base, (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) := by
      rw [Finset.sum_filter (s := U_base), Finset.sum_filter (s := U_base)]
      have hrew1 : (∑ u ∈ U_base, if (2 : ZMod (q * d)) = (u : ZMod (q * d)) then (w u : ℂ) * F_J u else 0) =
          ∑ u ∈ U_base, (if (2 : ZMod (q * d)) = (u : ZMod (q * d)) then (1 : ℂ) else 0) * ((w u : ℂ) * F_J u) :=
        Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [hrew1]
      have hsub2 : ∀ u ∈ U_base,
          (if (2 : ZMod (q * d)) = (u : ZMod (q * d)) then (1 : ℂ) else 0) * ((w u : ℂ) * F_J u) =
          ((q * d).totient : ℂ)⁻¹ * (if u.Coprime (q * d) then (w u : ℂ) * F_J u else 0) +
          ((q * d).totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (2 : ZMod (q * d))⁻¹ * ((w u : ℂ) * F_J u * χ (u : ZMod (q * d))) := fun u _ => by
        rw [indicator_modEq_two_decomp hQ2 u, add_mul]
        congr 1
        · split_ifs <;> ring
        · rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun χ _ => by ring
      rw [Finset.sum_congr rfl hsub2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      congr 2; refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
    have hfilt_cop : U_base.filter (fun u => u.Coprime (q * d)) =
        (Finset.Ioc A B).filter (fun u => Odd u ∧ u.Coprime (q * d)) := by
      ext u; simp only [U_base, Finset.mem_filter, and_assoc]
    rw [horth_sum, hfilt_cop, mul_add]
    have hdiv : (-1 : ℂ) ^ s.card * (((q * d).totient : ℂ)⁻¹ *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ u.Coprime (q * d)), (w u : ℂ) * F_J u) =
        ((-1 : ℂ) ^ s.card / ((q * d).totient : ℂ)) *
          ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ u.Coprime (q * d)), (w u : ℂ) * F_J u := by
      rw [div_eq_mul_inv]; ring
    rw [hdiv, add_sub_cancel_left]
  have hstep2 : ‖Bonf_c - Princ_sum‖ ≤
      (2 : ℝ) ^ J.card *
        (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
            (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
            ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
            (S1.card : ℝ) * ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
         C_np * (S1.card : ℝ) * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
           W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
    rw [hBonf_diff]
    refine (norm_sum_le _ _).trans ?_
    have hper_s : ∀ s ∈ S1,
        ‖(-1 : ℂ) ^ s.card *
          (((q * ∏ p ∈ s, p).totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * ∏ p ∈ s, p) => χ ≠ 1),
              χ (2 : ZMod (q * ∏ p ∈ s, p))⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter Odd,
                  (w u : ℂ) * F_J u * χ (u : ZMod (q * ∏ p ∈ s, p)))‖ ≤
        (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
      intro s hs
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hsP := Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1
      have hs_card : s.card ≤ 2 * R₁ := (Finset.mem_filter.mp hs).2
      set d := ∏ p ∈ s, p
      have hd1 : 1 ≤ d := Finset.one_le_prod fun p hp => (hP1_pr p (hsP hp)).one_le
      have hd2 : d.Coprime 2 := Nat.Coprime.prod_left fun p hp => (Finset.mem_filter.mp (hsP hp)).2.2
      have hqd_cop : q.Coprime d := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hpr := hP1_pr p (hsP hp)
        have hpz : p ≤ z := (mem_P1_two_iff.mp (hsP hp)).2.1
        refine (hpr.coprime_iff_not_dvd.mpr fun hpq => ?_).symm
        have hgt := hq_rough p (Nat.mem_primeFactors.mpr ⟨hpr, hpq, by omega⟩)
        omega
      have hQ_pos : 0 < q * d := Nat.mul_pos hq hd1
      have : NeZero (q * d) := ⟨hQ_pos.ne'⟩
      have hQ2 : (q * d).Coprime 2 := hq2.mul_left hd2
      have hFJ_exp :
          ((q * d).totient : ℂ)⁻¹ *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (2 : ZMod (q * d))⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter Odd,
                  (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) =
          ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
            (((q * d).totient : ℂ)⁻¹ *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
                χ (2 : ZMod (q * d))⁻¹ *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧
                      ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u),
                    (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d))) := by
        have hinner_u : ∀ χ : DirichletCharacter ℂ (q * d),
            (∑ u ∈ (Finset.Ioc A B).filter Odd, (w u : ℂ) * F_J u * χ (u : ZMod (q * d))) =
            ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
              ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u),
                (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d)) := by
          intro χ
          have h1 : ∀ u ∈ (Finset.Ioc A B).filter Odd,
              (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) =
              ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                (if ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u then
                  (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d)) else 0) := by
            intro u _
            have hF_eq : F_J u =
                (∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                  (if ∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u then (1 : ℂ) else 0)) *
                z_c ^ ArithmeticFunction.cardFactors u := by
              have h1eq : (if (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ ∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u then (1 : ℂ) else 0) =
                  ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                    (if ∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u then (1 : ℂ) else 0) := by
                convert phiJ_indicator_expand_C (fun j u => ∃ p ∈ Pool j, p ∣ u) J Avoid u
              rw [← h1eq]
              dsimp only [F_J]
              have hiff : ((∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ∀ p ∈ Pool j, ¬ p ∣ u)) ↔
                  ((∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u)) :=
                ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj ⟨p, hp, hpu⟩ => h2 j hj p hp hpu⟩,
                 fun ⟨h1, h2⟩ => ⟨h1, fun j hj p hp hpu => h2 j hj ⟨p, hp, hpu⟩⟩⟩
              by_cases h : (∀ j ∈ J, ∃ p ∈ Pool j, p ∣ u) ∧ (∀ j ∈ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u)
              · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, one_mul]
              · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, zero_mul]
            rw [hF_eq, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun J' _ => ?_
            have hav_iff : (∀ j ∈ J' ∪ Avoid, ¬ ∃ p ∈ Pool j, p ∣ u) ↔ (∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u) :=
              ⟨fun h p hp hpu => by rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩; exact h j hj ⟨p, hpj, hpu⟩,
               fun h j hj ⟨p, hpj, hpu⟩ => h p (Finset.mem_biUnion.mpr ⟨j, hj, hpj⟩) hpu⟩
            simp only [hav_iff]; split_ifs <;> ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun J' _ => ?_
          rw [← Finset.mul_sum, ← Finset.sum_filter]
          congr 2; ext u; simp only [Finset.mem_filter, and_assoc]
        have hstepA : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (2 : ZMod (q * d))⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter Odd, (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) =
            ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
                χ (2 : ZMod (q * d))⁻¹ *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u),
                    (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d)) := by
          have h1 : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ (q * d) => χ ≠ 1),
              χ (2 : ZMod (q * d))⁻¹ *
                ∑ u ∈ (Finset.Ioc A B).filter Odd, (w u : ℂ) * F_J u * χ (u : ZMod (q * d)) =
              ∑ J' ∈ J.powerset, (-1 : ℂ) ^ J'.card *
                (χ (2 : ZMod (q * d))⁻¹ *
                  ∑ u ∈ (Finset.Ioc A B).filter (fun u => Odd u ∧ ∀ p ∈ (J' ∪ Avoid).biUnion Pool, ¬ p ∣ u),
                    (w u : ℂ) * z_c ^ ArithmeticFunction.cardFactors u * χ (u : ZMod (q * d))) := fun χ _ => by
            rw [hinner_u χ, Finset.mul_sum]
            refine Finset.sum_congr rfl fun J' _ => by ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun J' _ => (Finset.mul_sum _ _ _).symm
        rw [hstepA, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J' _ => by ring
      rw [hFJ_exp]
      refine (norm_sum_le _ _).trans ?_
      have hphi_mul : ((q * d).totient : ℝ) = (q.totient : ℝ) * (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_mul hqd_cop
      have hBA_div : ((B - A : ℕ) : ℝ) / ((q * d).totient : ℝ) =
          ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) * ((1 : ℝ) / (d.totient : ℝ)) := by
        rw [hBA_eq, Nat.cast_mul, hphi_mul]; ring
      have hQ_le : ((q * d : ℕ) : ℝ) ≤ (q : ℝ) * (z : ℝ) ^ (2 * R₁) := by
        rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q)
        have hd_le : d ≤ z ^ s.card := by
          calc d = ∏ p ∈ s, p := rfl
            _ ≤ ∏ _p ∈ s, z := Finset.prod_le_prod fun p hp => (mem_P1_two_iff.mp (hsP hp)).2.1
            _ = z ^ s.card := Finset.prod_const z
        exact_mod_cast (hd_le.trans (Nat.pow_le_pow_right (by omega) hs_card))
      have hQ_rpow : ((q * d : ℕ) : ℝ) ^ (1 / 1000 : ℝ) ≤ ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by norm_num)
      calc _ ≤ ∑ _J' ∈ J.powerset,
            (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                ((1 : ℝ) / (d.totient : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
                ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
             C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
               W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) := by
            refine Finset.sum_le_sum fun J' hJ' => ?_
            rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            set P' := (J' ∪ Avoid).biUnion Pool
            have hP'_sub : P' ⊆ P_all := by
              intro p hp
              rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
              have hjU : j ∈ J ∪ Avoid := by
                rcases Finset.mem_union.mp hj with hj1 | hj2
                · exact Finset.mem_union_left _ (Finset.mem_powerset.mp hJ' hj1)
                · exact Finset.mem_union_right _ hj2
              exact hPool_sub j hjU hpj
            have hP'_pr : ∀ p ∈ P', Nat.Prime p ∧ 2 < p := fun p hp => hPall p (hP'_sub hp)
            have havg := hAvg z_c hz X (q * d) hQ2 hX A B hAB hqN2 P' hP'_pr R₂ w W_max hW hw_bd hw_mono
            have hS_le : ∑ p ∈ P', (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ P_all, (1 : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hP'_sub fun _ _ _ => by positivity
            have hcard1 : ((P'.powersetCard (2 * R₂)).card : ℝ) ≤ ((P_all.powersetCard (2 * R₂)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.powersetCard_mono hP'_sub)
            have hcard2 : ((P'.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) ≤
                ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) := by
              exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.powerset_mono.mpr hP'_sub))
            have hpow_le : (∑ p ∈ P', (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ) ≤
                (∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hS_le _)
                (Nat.cast_nonneg _)
            refine havg.trans (add_le_add ?_ ?_)
            · rw [hBA_div]
              exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hcard1)
                (by positivity)
            · have h1 : C_np * ((P'.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
                  W_max * (X : ℝ) ^ (7 / 8 : ℝ) ≤
                  C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
                  W_max * (X : ℝ) ^ (7 / 8 : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hcard2 hCnp.le) hW) (by positivity)
              exact mul_le_mul h1 hQ_rpow (by positivity) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc _ ≤ ∑ s ∈ S1, (2 : ℝ) ^ J.card *
          (2 * W_max * (((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
              ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
              ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) +
              ((P_all.powersetCard (2 * R₂)).card : ℝ)) +
           C_np * ((P_all.powerset.filter (fun t => t.card ≤ 2 * R₂)).card : ℝ) *
             W_max * (X : ℝ) ^ (7 / 8 : ℝ) * ((q : ℝ) * (z : ℝ) ^ (2 * R₁)) ^ (1 / 1000 : ℝ)) :=
          Finset.sum_le_sum hper_s
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
            Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
          have hpull : ∑ s ∈ S1, ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                ((1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) =
              ((q : ℝ) / (q.totient : ℝ)) * ((N₂ - N₁ : ℕ) : ℝ) *
                (∑ s ∈ S1, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℕ) : ℝ)) *
                ((∑ p ∈ P_all, (1 : ℝ) / (p : ℝ)) ^ (2 * R₂) / (Nat.factorial (2 * R₂) : ℝ)) := by
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hpull]; ring
  have htri : (∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (q * c + 2) : ℂ) * F_J (q * c + 2)) - Princ_sum =
      ((∑ c ∈ (Finset.Ioc N₁ N₂).filter (fun c => isRoughZ z c),
        (w (q * c + 2) : ℂ) * F_J (q * c + 2)) - Bonf_c) + (Bonf_c - Princ_sum) := by ring
  rw [htri]
  exact (norm_add_le _ _).trans (add_le_add hstep1 hstep2)


end

end KcOmegaShift2SatheLimit
