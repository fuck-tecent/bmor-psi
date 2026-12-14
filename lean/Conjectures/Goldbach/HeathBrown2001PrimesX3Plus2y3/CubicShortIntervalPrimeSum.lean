import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicShortBoxDiscrepancy
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparisonBridgeFundLemma

/-!
# Short-Interval Degree-1 Prime Density & Rough Main-Term Constancy

Provides the analytic short-interval prime-density machinery needed by
`CubicTypeIIRoughMainTerm`:
1. `abs_idealTypeIDensity_sub_deg1_count_div_le`: for every rational prime `q ≥ 5`,
   `|idealTypeIDensity q - #{π ∈ canonPrimesOver q : N(π) = q} / q| ≤ 12 / q^2`.
2. `deg1_prime_short_interval_asymptotic`: 1D short-interval asymptotic for degree-1
   canonical primes in `fundDomainIoc A Δ` via the 4 torus quadrants of
   `sw_halfOpenCell_deg1_prime_asymptotic`.
3. `sum_idealTypeIDensity_short_interval`: short-interval asymptotic for
   `∑_{q ∈ (⌊A⌋₊, ⌊A + Δ⌋₊], q prime} idealTypeIDensity q = Δ / (A * log A) + O(...)`.
4. `primeProdSet r U_lo P_hi`: squarefree products of `r` distinct primes in `[U_lo, P_hi]`,
   exact largest-prime decomposition `sum_primeProdSet_succ`, harmonic band upper bounds,
   short-band upper bounds, and short-interval constancy of `roughMainH` across
   `v ∈ [X / (log X)^4, X]`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: `idealTypeIDensity` vs Degree-1 Prime Count & 1D Short-Interval Asymptotic -/

private lemma prod_one_sub_approx {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1) :
    0 ≤ (∑ x ∈ S, f x) - (1 - ∏ x ∈ S, (1 - f x)) ∧
    (∑ x ∈ S, f x) - (1 - ∏ x ∈ S, (1 - f x)) ≤ (∑ x ∈ S, f x) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf0_s : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
    have hf1_s : ∀ x ∈ s, f x ≤ 1 := fun x hx => hf1 x (Finset.mem_insert_of_mem hx)
    have hih := ih hf0_s hf1_s
    have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have hfa1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hA0 : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hf0_s
    have hP0 : 0 ≤ ∏ x ∈ s, (1 - f x) := Finset.prod_nonneg fun x hx => by linarith [hf1_s x hx]
    have hP1 : ∏ x ∈ s, (1 - f x) ≤ 1 := by
      clear ha ih hih hfa0 hfa1 hA0 hP0 hf0 hf1
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [Finset.prod_insert hb]
        have h1 : 0 ≤ 1 - f b := by linarith [hf1_s b (Finset.mem_insert_self b t)]
        have h2 : 1 - f b ≤ 1 := by linarith [hf0_s b (Finset.mem_insert_self b t)]
        have h3 : 0 ≤ ∏ x ∈ t, (1 - f x) :=
          Finset.prod_nonneg fun x hx => by linarith [hf1_s x (Finset.mem_insert_of_mem hx)]
        have h4 : ∏ x ∈ t, (1 - f x) ≤ 1 :=
          iht (fun x hx => hf0_s x (Finset.mem_insert_of_mem hx))
            (fun x hx => hf1_s x (Finset.mem_insert_of_mem hx))
        nlinarith
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hrew : (f a + ∑ x ∈ s, f x) - (1 - (1 - f a) * ∏ x ∈ s, (1 - f x)) =
        ((∑ x ∈ s, f x) - (1 - ∏ x ∈ s, (1 - f x))) + f a * (1 - ∏ x ∈ s, (1 - f x)) := by ring
    rw [hrew]
    constructor
    · nlinarith
    · have h1mP : 1 - ∏ x ∈ s, (1 - f x) ≤ ∑ x ∈ s, f x := by linarith [hih.1]
      have hmul : f a * (1 - ∏ x ∈ s, (1 - f x)) ≤ f a * (∑ x ∈ s, f x) :=
        mul_le_mul_of_nonneg_left h1mP hfa0
      nlinarith [sq_nonneg (f a)]

/-- For every rational prime `q ≥ 5`, `idealTypeIDensity q` agrees with the degree-1
    prime density `#{π ∈ canonPrimesOver q : N(π) = q} / q` up to `12 / q^2`. -/
theorem abs_idealTypeIDensity_sub_deg1_count_div_le {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    |idealTypeIDensity q -
      ((((canonPrimesOver q).filter (fun π => π.norm.natAbs = q)).card : ℝ) / (q : ℝ))| ≤
      12 / (q : ℝ) ^ 2 := by
  set S := canonPrimesOver q
  set f : CubicInt → ℝ := fun π => 1 / (π.norm.natAbs : ℝ)
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hq5R : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq5
  have hcard3 : (S.card : ℝ) ≤ 3 := by exact_mod_cast card_canonPrimesOver_le_three hq
  have hf_bounds : ∀ π ∈ S, 0 ≤ f π ∧ f π ≤ 1 / (q : ℝ) := by
    intro π hπ
    dsimp only [f]
    have hpow := norm_natAbs_eq_pow_of_mem_canonPrimesOver hq hπ
    have hge : (q : ℝ) ≤ (π.norm.natAbs : ℝ) := by
      rcases hpow with h1 | h2 | h3
      · rw [h1]
      · rw [h2]; push_cast; nlinarith
      · rw [h3]; push_cast; nlinarith [sq_nonneg (q : ℝ)]
    exact ⟨by positivity, one_div_le_one_div_of_le hqpos hge⟩
  have hf1 : ∀ π ∈ S, f π ≤ 1 := fun π hπ =>
    le_trans (hf_bounds π hπ).2 ((div_le_one hqpos).mpr (by linarith))
  have hprod := prod_one_sub_approx S f (fun π hπ => (hf_bounds π hπ).1) hf1
  have hsum_le : ∑ π ∈ S, f π ≤ 3 / (q : ℝ) := by
    calc ∑ π ∈ S, f π ≤ ∑ _π ∈ S, (1 / (q : ℝ)) := Finset.sum_le_sum fun π hπ => (hf_bounds π hπ).2
      _ = (S.card : ℝ) * (1 / (q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_right hcard3 (by positivity)
      _ = 3 / (q : ℝ) := by ring
  have h1 : |idealTypeIDensity q - ∑ π ∈ S, f π| ≤ 9 / (q : ℝ) ^ 2 := by
    unfold idealTypeIDensity idealLocalSurvival
    rw [abs_sub_comm, abs_of_nonneg hprod.1]
    calc (∑ π ∈ S, f π) - (1 - ∏ π ∈ S, (1 - f π)) ≤ (∑ π ∈ S, f π) ^ 2 := hprod.2
      _ ≤ (3 / (q : ℝ)) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun π hπ => (hf_bounds π hπ).1) hsum_le 2
      _ = 9 / (q : ℝ) ^ 2 := by ring
  set S1 := S.filter (fun π => π.norm.natAbs = q)
  set S2 := S.filter (fun π => π.norm.natAbs ≠ q)
  have hsplit : ∑ π ∈ S, f π = (S1.card : ℝ) / (q : ℝ) + ∑ π ∈ S2, f π := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun π => π.norm.natAbs = q) f]
    congr 1
    have heq : ∑ π ∈ S1, f π = ∑ _π ∈ S1, (1 / (q : ℝ)) :=
      Finset.sum_congr rfl fun π hπ => by dsimp only [f]; rw [(Finset.mem_filter.mp hπ).2]
    rw [heq, Finset.sum_const, nsmul_eq_mul]; ring
  have hS2_le : 0 ≤ ∑ π ∈ S2, f π ∧ ∑ π ∈ S2, f π ≤ 3 / (q : ℝ) ^ 2 := by
    have hpt : ∀ π ∈ S2, 0 ≤ f π ∧ f π ≤ 1 / (q : ℝ) ^ 2 := by
      intro π hπ
      have ⟨hπS, hne⟩ := Finset.mem_filter.mp hπ
      dsimp only [f]
      rcases norm_natAbs_eq_pow_of_mem_canonPrimesOver hq hπS with h1 | h2 | h3
      · exact absurd h1 hne
      · rw [h2]; push_cast; exact ⟨by positivity, le_rfl⟩
      · rw [h3]; push_cast
        exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg (q : ℝ)])⟩
    have hS2_card : (S2.card : ℝ) ≤ 3 := le_trans (by exact_mod_cast Finset.card_filter_le S _) hcard3
    refine ⟨Finset.sum_nonneg fun π hπ => (hpt π hπ).1, ?_⟩
    calc ∑ π ∈ S2, f π ≤ ∑ _π ∈ S2, (1 / (q : ℝ) ^ 2) := Finset.sum_le_sum fun π hπ => (hpt π hπ).2
      _ = (S2.card : ℝ) * (1 / (q : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (1 / (q : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hS2_card (by positivity)
      _ = 3 / (q : ℝ) ^ 2 := by ring
  have hrew : idealTypeIDensity q - (S1.card : ℝ) / (q : ℝ) =
      (idealTypeIDensity q - ∑ π ∈ S, f π) + ∑ π ∈ S2, f π := by rw [hsplit]; ring
  rw [hrew]
  have htri := abs_add_le (idealTypeIDensity q - ∑ π ∈ S, f π) (∑ π ∈ S2, f π)
  rw [abs_of_nonneg hS2_le.1] at htri
  have hsum12 : 9 / (q : ℝ) ^ 2 + 3 / (q : ℝ) ^ 2 = 12 / (q : ℝ) ^ 2 := by ring
  linarith

private lemma cubicUnitResidues_one_eq : cubicUnitResidues 1 = {(0 : CubicInt)} := by
  ext r
  simp only [cubicUnitResidues, Finset.mem_filter, mem_cubicResidueFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩, _⟩
    apply CubicInt.ext <;> simp <;> omega
  · rintro rfl; simp

private lemma cubicCongr_one_zero (z : CubicInt) : cubicCongr 1 z 0 := by
  simp [cubicCongr]

/-- 1D short-interval asymptotic for degree-1 canonical primes in `fundDomainIoc A Δ`,
    obtained by summing the 4 torus quadrants `[0, 1/2), [1/2, 1)` of
    `sw_halfOpenCell_deg1_prime_asymptotic 0 20`. -/
theorem deg1_prime_short_interval_asymptotic :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {A Δ : ℝ}, X₀ ≤ A → 0 ≤ Δ → Δ ≤ A →
        |((((fundDomainIoc A Δ).filter isDeg1CanonPrime).card : ℝ) - Δ / Real.log A)| ≤
          C * (A / (Real.log A) ^ 20 + Δ ^ 2 / (A * (Real.log A) ^ 2)) := by
  obtain ⟨C1, X1, hC1_pos, hX1_16, hsw⟩ := sw_halfOpenCell_deg1_prime_asymptotic 0 20
  refine ⟨4 * C1, X1, by positivity, hX1_16, fun {A} {Δ} hA hΔ0 hΔA => ?_⟩
  have h0_mem : (0 : CubicInt) ∈ cubicUnitResidues 1 := by
    rw [cubicUnitResidues_one_eq]; exact Finset.mem_singleton_self _
  have hcard1 : ((cubicUnitResidues 1).card : ℝ) = 1 := by
    rw [cubicUnitResidues_one_eq]; simp
  let quad : Fin 2 × Fin 2 → Finset CubicInt := fun p =>
    let a : ℝ := if p.1 = 0 then 0 else 1 / 2
    let b : ℝ := if p.1 = 0 then 1 / 2 else 1
    let c : ℝ := if p.2 = 0 then 0 else 1 / 2
    let d : ℝ := if p.2 = 0 then 1 / 2 else 1
    (halfOpenCell A Δ a b c d).filter (fun π => cubicCongr 1 π 0 ∧ isDeg1CanonPrime π)
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
  have hdisj : ((Finset.univ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)).PairwiseDisjoint quad := by
    intro p _ q _ hpq
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [quad, halfOpenCell, Finset.mem_filter] at hz1 hz2
    have h1 := hz1.1.2; have h2 := hz2.1.2
    rcases hfin2 p.1 with hp1 | hp1 <;> rcases hfin2 q.1 with hq1 | hq1 <;>
    rcases hfin2 p.2 with hp2 | hp2 <;> rcases hfin2 q.2 with hq2 | hq2 <;>
    simp only [hp1, hq1, hp2, hq2, ↓reduceIte, one_ne_zero] at h1 h2
    all_goals first | linarith | exact hpq (Prod.ext (by rw [hp1, hq1]) (by rw [hp2, hq2]))
  have hcov : (fundDomainIoc A Δ).filter isDeg1CanonPrime = Finset.univ.biUnion quad := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, quad, halfOpenCell]
    constructor
    · rintro ⟨hioc, hdp⟩
      have hu := torusU_mem_Ico_of_inFundDomain (mem_fundDomainIoc_iff.mp hioc).1
      have hv := torusVFrac_mem_Ico z
      by_cases hu12 : torusU z < 1 / 2
      · by_cases hv12 : torusVFrac z < 1 / 2
        · refine ⟨(0, 0), ?_⟩; simp only [↓reduceIte]; exact ⟨⟨hioc, hu.1, hu12, hv.1, hv12⟩, cubicCongr_one_zero z, hdp⟩
        · refine ⟨(0, 1), ?_⟩; simp only [↓reduceIte, one_ne_zero]; exact ⟨⟨hioc, hu.1, hu12, by linarith, hv.2⟩, cubicCongr_one_zero z, hdp⟩
      · by_cases hv12 : torusVFrac z < 1 / 2
        · refine ⟨(1, 0), ?_⟩; simp only [↓reduceIte, one_ne_zero]; exact ⟨⟨hioc, by linarith, hu.2, hv.1, hv12⟩, cubicCongr_one_zero z, hdp⟩
        · refine ⟨(1, 1), ?_⟩; simp only [↓reduceIte, one_ne_zero]; exact ⟨⟨hioc, by linarith, hu.2, by linarith, hv.2⟩, cubicCongr_one_zero z, hdp⟩
    · rintro ⟨_, ⟨hioc, _⟩, _, hdp⟩; exact ⟨hioc, hdp⟩
  have hcard_sum : (((fundDomainIoc A Δ).filter isDeg1CanonPrime).card : ℝ) =
      ∑ p : Fin 2 × Fin 2, ((quad p).card : ℝ) := by
    rw [hcov, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hq_bd : ∀ p : Fin 2 × Fin 2,
      |((quad p).card : ℝ) - (1 / 4) * (Δ / Real.log A)| ≤
        C1 * (A / (Real.log A) ^ 20 + Δ ^ 2 / (A * (Real.log A) ^ 2)) := by
    intro p
    rcases hfin2 p.1 with hp1 | hp1 <;> rcases hfin2 p.2 with hp2 | hp2
    · have h := hsw (M := 1) le_rfl h0_mem hA (by simp) hΔ0 hΔA (a := 0) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := 0) (d := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hcard1, show ((1 : ℝ) / 2 - 0) * ((1 : ℝ) / 2 - 0) / 1 = 1 / 4 by norm_num] at h
      dsimp only [quad]; simp only [hp1, hp2, ↓reduceIte]; exact h
    · have h := hsw (M := 1) le_rfl h0_mem hA (by simp) hΔ0 hΔA (a := 0) (b := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := 1 / 2) (d := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hcard1, show ((1 : ℝ) / 2 - 0) * (1 - (1 : ℝ) / 2) / 1 = 1 / 4 by norm_num] at h
      dsimp only [quad]; simp only [hp1, hp2, ↓reduceIte, one_ne_zero]; exact h
    · have h := hsw (M := 1) le_rfl h0_mem hA (by simp) hΔ0 hΔA (a := 1 / 2) (b := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := 0) (d := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hcard1, show (1 - (1 : ℝ) / 2) * ((1 : ℝ) / 2 - 0) / 1 = 1 / 4 by norm_num] at h
      dsimp only [quad]; simp only [hp1, hp2, ↓reduceIte, one_ne_zero]; exact h
    · have h := hsw (M := 1) le_rfl h0_mem hA (by simp) hΔ0 hΔA (a := 1 / 2) (b := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (c := 1 / 2) (d := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rw [hcard1, show (1 - (1 : ℝ) / 2) * (1 - (1 : ℝ) / 2) / 1 = 1 / 4 by norm_num] at h
      dsimp only [quad]; simp only [hp1, hp2, ↓reduceIte, one_ne_zero]; exact h
  rw [hcard_sum]
  have hmain_eq : Δ / Real.log A = ∑ _p : Fin 2 × Fin 2, ((1 / 4 : ℝ) * (Δ / Real.log A)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num; ring
  rw [hmain_eq, ← Finset.sum_sub_distrib]
  calc |∑ p : Fin 2 × Fin 2, (((quad p).card : ℝ) - (1 / 4) * (Δ / Real.log A))|
      ≤ ∑ p : Fin 2 × Fin 2, |((quad p).card : ℝ) - (1 / 4) * (Δ / Real.log A)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin 2 × Fin 2, (C1 * (A / (Real.log A) ^ 20 + Δ ^ 2 / (A * (Real.log A) ^ 2))) :=
        Finset.sum_le_sum fun p _ => hq_bd p
    _ = 4 * C1 * (A / (Real.log A) ^ 20 + Δ ^ 2 / (A * (Real.log A) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num; ring

private lemma sum_inv_sq_Ioc_le {A : ℝ} (hA : 2 ≤ A) (B : ℕ) :
    ∑ q ∈ Finset.Ioc ⌊A⌋₊ B, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 / A := by
  have hApos : 0 < A := by linarith
  have hfl1 : 1 ≤ ⌊A⌋₊ := Nat.le_floor (by norm_num; linarith)
  have htele : ∑ q ∈ Finset.Ioc ⌊A⌋₊ B, (1 : ℝ) / (q : ℝ) ^ 2 ≤
      ∑ q ∈ Finset.Ioc ⌊A⌋₊ B, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - (1 : ℝ) / (q : ℝ)) := by
    refine Finset.sum_le_sum fun q hq => ?_
    have hq_gt := (Finset.mem_Ioc.mp hq).1
    have hq2 : 2 ≤ q := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hq_sub1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
    rw [hcast]
    have hdiff : 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) = 1 / (((q : ℝ) - 1) * (q : ℝ)) := by
      field_simp [hq_pos.ne', hq_sub1_pos.ne']
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (mul_pos hq_sub1_pos hq_pos) (by nlinarith)
  have hsum_tele : ∀ n : ℕ, ⌊A⌋₊ ≤ n →
      ∑ q ∈ Finset.Ioc ⌊A⌋₊ n, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - (1 : ℝ) / (q : ℝ)) =
      1 / (⌊A⌋₊ : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Finset.Ioc ⌊A⌋₊ (k + 1) = insert (k + 1) (Finset.Ioc ⌊A⌋₊ k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih]; simp
  have hle_inv : ∑ q ∈ Finset.Ioc ⌊A⌋₊ B, ((1 : ℝ) / ((q - 1 : ℕ) : ℝ) - (1 : ℝ) / (q : ℝ)) ≤
      1 / (⌊A⌋₊ : ℝ) := by
    by_cases hB : ⌊A⌋₊ ≤ B
    · rw [hsum_tele B hB]; have : 0 ≤ (1 : ℝ) / (B : ℝ) := by positivity
      linarith
    · have hemp : Finset.Ioc ⌊A⌋₊ B = ∅ := by ext x; simp; omega
      rw [hemp, Finset.sum_empty]; positivity
  have hfl_ge : A / 2 ≤ (⌊A⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one A]
  have hinv_le : 1 / (⌊A⌋₊ : ℝ) ≤ 2 / A := by
    calc 1 / (⌊A⌋₊ : ℝ) ≤ 1 / (A / 2) := one_div_le_one_div_of_le (by linarith) hfl_ge
      _ = 2 / A := by field_simp [hApos.ne']
  exact le_trans htele (le_trans hle_inv hinv_le)

/-- **1D Short-Interval Asymptotic for `idealTypeIDensity`**:
    for `A ≥ X₀` and `0 ≤ Δ ≤ A / 2`,
    `∑_{q ∈ (⌊A⌋₊, ⌊A+Δ⌋₊], q prime} idealTypeIDensity q = Δ / (A * log A) + O(1/(log A)^20 + Δ^2/(A^2*log A) + 1/A)`. -/
theorem sum_idealTypeIDensity_short_interval :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {A Δ : ℝ}, X₀ ≤ A → 0 ≤ Δ → Δ ≤ A / 2 →
        |(∑ q ∈ (Finset.Ioc ⌊A⌋₊ ⌊A + Δ⌋₊).filter Nat.Prime, idealTypeIDensity q) -
            Δ / (A * Real.log A)| ≤
          C * (1 / (Real.log A) ^ 20 + Δ ^ 2 / (A ^ 2 * Real.log A) + 1 / A) := by
  obtain ⟨C1, X1, hC1_pos, hX1_16, hdeg1⟩ := deg1_prime_short_interval_asymptotic
  refine ⟨4 * C1 + 30, max X1 16, by positivity, le_max_right _ _, fun {A} {Δ} hA hΔ0 hΔA => ?_⟩
  have hAX1 : X1 ≤ A := le_trans (le_max_left _ _) hA
  have hA16 : 16 ≤ A := le_trans (le_max_right _ _) hA
  have hApos : 0 < A := by linarith
  have hlog_ge1 : 1 ≤ Real.log A := by
    have he : Real.exp 1 ≤ A := le_trans (by linarith [Real.exp_one_lt_d9]) hA16
    have := Real.log_le_log (Real.exp_pos 1) he; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log A := by linarith
  set Q := (Finset.Ioc ⌊A⌋₊ ⌊A + Δ⌋₊).filter Nat.Prime
  set deg1 : ℕ → ℕ := fun q => ((canonPrimesOver q).filter (fun π => π.norm.natAbs = q)).card
  have hstep1 : |(∑ q ∈ Q, idealTypeIDensity q) - (∑ q ∈ Q, (deg1 q : ℝ) / (q : ℝ))| ≤ 24 / A := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ q ∈ Q, |idealTypeIDensity q - (deg1 q : ℝ) / (q : ℝ)|
        ≤ ∑ q ∈ Q, 12 / (q : ℝ) ^ 2 := Finset.sum_le_sum fun q hq => by
          have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hq
          have hq5 : 5 ≤ q := by
            have hfl : 16 ≤ ⌊A⌋₊ := Nat.le_floor hA16
            have := (Finset.mem_Ioc.mp hIoc).1; omega
          exact abs_idealTypeIDensity_sub_deg1_count_div_le hpr hq5
      _ = 12 * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ 12 * ∑ q ∈ Finset.Ioc ⌊A⌋₊ ⌊A + Δ⌋₊, (1 : ℝ) / (q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 12 * (2 / A) := mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc_le (by linarith) _) (by norm_num)
      _ = 24 / A := by ring
  have hfib_card : ∑ q ∈ Q, deg1 q = ((fundDomainIoc A Δ).filter isDeg1CanonPrime).card := by
    have hmaps : ∀ π ∈ (fundDomainIoc A Δ).filter isDeg1CanonPrime, π.norm.natAbs ∈ Q := by
      intro π hπ
      have ⟨hioc, hcp, hpr⟩ := Finset.mem_filter.mp hπ
      have ⟨hdom, hlo, hhi⟩ := mem_fundDomainIoc_iff.mp hioc
      have hZ : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg (norm_pos_of_inFundDomain hdom).le
      have hR : (π.norm.natAbs : ℝ) = (π.norm : ℝ) := by rw [← Int.cast_natCast (R := ℝ), hZ]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
      · exact (Nat.floor_lt (by linarith)).mpr (by linarith)
      · exact (Nat.le_floor_iff (by linarith)).mpr (by linarith)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun q hq => ?_
    have ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hq
    apply congr_arg Finset.card; ext π
    simp only [Finset.mem_filter, mem_fundDomainIoc_iff, isDeg1CanonPrime]
    constructor
    · rintro ⟨hπ_over, hnorm⟩
      have hcp := ((mem_canonPrimesOver_iff hpr).mp hπ_over).1
      have hZ : (π.norm.natAbs : ℤ) = π.norm := Int.natAbs_of_nonneg (norm_pos_of_inFundDomain hcp.1).le
      have hR : (π.norm.natAbs : ℝ) = (π.norm : ℝ) := by rw [← Int.cast_natCast (R := ℝ), hZ]
      have hq_lo : A < (q : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hIoc).1
      have hq_hi : (q : ℝ) ≤ A + Δ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hIoc).2
      have hnorm_eq : (π.norm : ℝ) = (q : ℝ) := by rw [← hR, hnorm]
      exact ⟨⟨⟨hcp.1, by linarith, by linarith⟩, hcp, hnorm ▸ hpr⟩, hnorm⟩
    · rintro ⟨⟨_, hcp, _⟩, hnorm⟩
      obtain ⟨r, ⟨hr_pr, hπ_over⟩, _⟩ := mem_canonPrimesOver_unique hcp
      have hr_dvd : r ∣ q := by
        have h1 := (prime_dvd_norm_natAbs_iff hr_pr (ne_zero_of_inFundDomain hcp.1)).mpr ⟨π, hπ_over, dvd_refl _⟩
        rwa [hnorm] at h1
      have hr_eq : r = q := (Nat.prime_dvd_prime_iff_eq hr_pr hpr).mp hr_dvd
      exact ⟨hr_eq ▸ hπ_over, hnorm⟩
  have hdeg1_bd := hdeg1 hAX1 hΔ0 (by linarith)
  set N_deg1 : ℝ := (((fundDomainIoc A Δ).filter isDeg1CanonPrime).card : ℝ)
  have hNdeg1_le : N_deg1 ≤ Δ / Real.log A + C1 * (A / (Real.log A) ^ 20 + Δ ^ 2 / (A * (Real.log A) ^ 2)) := by
    linarith [(abs_sub_le_iff.mp hdeg1_bd).1]
  have hstep2 : |(∑ q ∈ Q, (deg1 q : ℝ) / (q : ℝ)) - N_deg1 / A| ≤ (Δ / A ^ 2) * N_deg1 := by
    have hsum_N : N_deg1 / A = ∑ q ∈ Q, (deg1 q : ℝ) / A := by
      dsimp only [N_deg1]; rw [← hfib_card, Nat.cast_sum, Finset.sum_div]
    rw [hsum_N, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hpt : ∀ q ∈ Q, |(deg1 q : ℝ) / (q : ℝ) - (deg1 q : ℝ) / A| ≤ (Δ / A ^ 2) * (deg1 q : ℝ) := by
      intro q hq
      have hIoc := (Finset.mem_filter.mp hq).1
      have hq_lo : A < (q : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hIoc).1
      have hq_hi : (q : ℝ) ≤ A + Δ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Ioc.mp hIoc).2
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hrew : (deg1 q : ℝ) / (q : ℝ) - (deg1 q : ℝ) / A =
          (deg1 q : ℝ) * (A - (q : ℝ)) / ((q : ℝ) * A) := by field_simp [hq_pos.ne', hApos.ne']
      rw [hrew, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (mul_pos hq_pos hApos),
        abs_sub_comm, abs_of_pos (by linarith)]
      have hle : ((q : ℝ) - A) / ((q : ℝ) * A) ≤ Δ / A ^ 2 := by
        calc ((q : ℝ) - A) / ((q : ℝ) * A) ≤ Δ / ((q : ℝ) * A) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ ≤ Δ / (A * A) := div_le_div_of_nonneg_left hΔ0 (by positivity) (mul_le_mul_of_nonneg_right hq_lo.le hApos.le)
          _ = Δ / A ^ 2 := by ring
      have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (deg1 q))
      linarith [show (deg1 q : ℝ) * (((q : ℝ) - A) / ((q : ℝ) * A)) = (deg1 q : ℝ) * ((q : ℝ) - A) / ((q : ℝ) * A) by ring,
        show (deg1 q : ℝ) * (Δ / A ^ 2) = Δ / A ^ 2 * (deg1 q : ℝ) by ring]
    calc ∑ q ∈ Q, |(deg1 q : ℝ) / (q : ℝ) - (deg1 q : ℝ) / A|
        ≤ ∑ q ∈ Q, (Δ / A ^ 2) * (deg1 q : ℝ) := Finset.sum_le_sum hpt
      _ = (Δ / A ^ 2) * ∑ q ∈ Q, (deg1 q : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = (Δ / A ^ 2) * N_deg1 := by dsimp only [N_deg1]; rw [← hfib_card, Nat.cast_sum]
  have hstep2_clean : (Δ / A ^ 2) * N_deg1 ≤
      (1 + C1) * (1 / (Real.log A) ^ 20 + Δ ^ 2 / (A ^ 2 * Real.log A)) := by
    have hΔA_le : Δ / A ≤ 1 := (div_le_one hApos).mpr (by linarith)
    have ht1 : (Δ / A ^ 2) * (Δ / Real.log A) = Δ ^ 2 / (A ^ 2 * Real.log A) := by ring
    have ht2 : (Δ / A ^ 2) * (A / (Real.log A) ^ 20) ≤ 1 / (Real.log A) ^ 20 := by
      have hrew : (Δ / A ^ 2) * (A / (Real.log A) ^ 20) = (Δ / A) * (1 / (Real.log A) ^ 20) := by
        field_simp [hApos.ne']
      rw [hrew]; nlinarith [show 0 ≤ 1 / (Real.log A) ^ 20 by positivity]
    have ht3 : (Δ / A ^ 2) * (Δ ^ 2 / (A * (Real.log A) ^ 2)) ≤ Δ ^ 2 / (A ^ 2 * Real.log A) := by
      have hrew : (Δ / A ^ 2) * (Δ ^ 2 / (A * (Real.log A) ^ 2)) =
          ((Δ / A) / Real.log A) * (Δ ^ 2 / (A ^ 2 * Real.log A)) := by field_simp [hApos.ne', hlog_pos.ne']
      rw [hrew]
      have hfac : (Δ / A) / Real.log A ≤ 1 := (div_le_one hlog_pos).mpr (le_trans hΔA_le hlog_ge1)
      nlinarith [show 0 ≤ Δ ^ 2 / (A ^ 2 * Real.log A) by positivity]
    calc (Δ / A ^ 2) * N_deg1
        ≤ (Δ / A ^ 2) * (Δ / Real.log A + C1 * (A / (Real.log A) ^ 20 + Δ ^ 2 / (A * (Real.log A) ^ 2))) :=
          mul_le_mul_of_nonneg_left hNdeg1_le (by positivity)
      _ = (Δ / A ^ 2) * (Δ / Real.log A) + C1 * ((Δ / A ^ 2) * (A / (Real.log A) ^ 20) +
          (Δ / A ^ 2) * (Δ ^ 2 / (A * (Real.log A) ^ 2))) := by ring
      _ ≤ Δ ^ 2 / (A ^ 2 * Real.log A) + C1 * (1 / (Real.log A) ^ 20 + Δ ^ 2 / (A ^ 2 * Real.log A)) := by
          rw [ht1]; nlinarith
      _ ≤ (1 + C1) * (1 / (Real.log A) ^ 20 + Δ ^ 2 / (A ^ 2 * Real.log A)) := by
          have : 0 ≤ 1 / (Real.log A) ^ 20 := by positivity
          nlinarith
  have hstep3 : |N_deg1 / A - Δ / (A * Real.log A)| ≤
      C1 * (1 / (Real.log A) ^ 20 + Δ ^ 2 / (A ^ 2 * Real.log A)) := by
    have hrew : N_deg1 / A - Δ / (A * Real.log A) = (N_deg1 - Δ / Real.log A) / A := by
      field_simp [hApos.ne', hlog_pos.ne']
    rw [hrew, abs_div, abs_of_pos hApos]
    calc |N_deg1 - Δ / Real.log A| / A
        ≤ C1 * (A / (Real.log A) ^ 20 + Δ ^ 2 / (A * (Real.log A) ^ 2)) / A :=
          div_le_div_of_nonneg_right hdeg1_bd hApos.le
      _ = C1 * (1 / (Real.log A) ^ 20 + Δ ^ 2 / (A ^ 2 * (Real.log A) ^ 2)) := by
          field_simp [hApos.ne', hlog_pos.ne']
      _ ≤ C1 * (1 / (Real.log A) ^ 20 + Δ ^ 2 / (A ^ 2 * Real.log A)) := by
          refine mul_le_mul_of_nonneg_left ?_ hC1_pos.le
          have hle : Δ ^ 2 / (A ^ 2 * (Real.log A) ^ 2) ≤ Δ ^ 2 / (A ^ 2 * Real.log A) :=
            div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity)
              (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg A))
          linarith
  have hsplit : (∑ q ∈ Q, idealTypeIDensity q) - Δ / (A * Real.log A) =
      ((∑ q ∈ Q, idealTypeIDensity q) - (∑ q ∈ Q, (deg1 q : ℝ) / (q : ℝ))) +
      ((∑ q ∈ Q, (deg1 q : ℝ) / (q : ℝ)) - N_deg1 / A) +
      (N_deg1 / A - Δ / (A * Real.log A)) := by ring
  rw [hsplit]
  have htri1 := abs_add_le
    (((∑ q ∈ Q, idealTypeIDensity q) - (∑ q ∈ Q, (deg1 q : ℝ) / (q : ℝ))) +
      ((∑ q ∈ Q, (deg1 q : ℝ) / (q : ℝ)) - N_deg1 / A))
    (N_deg1 / A - Δ / (A * Real.log A))
  have htri2 := abs_add_le
    ((∑ q ∈ Q, idealTypeIDensity q) - (∑ q ∈ Q, (deg1 q : ℝ) / (q : ℝ)))
    ((∑ q ∈ Q, (deg1 q : ℝ) / (q : ℝ)) - N_deg1 / A)
  have hnn1 : 0 ≤ 1 / (Real.log A) ^ 20 + Δ ^ 2 / (A ^ 2 * Real.log A) := by positivity
  have hnn2 : 0 ≤ 1 / A := by positivity
  have h24 : 24 / A = 24 * (1 / A) := by ring
  nlinarith

/-! ## Section 2: `primeProdSet`, Exact Largest-Prime Decomposition & Band Bounds -/

/-- Squarefree products of `r` distinct primes in `[U_lo, P_hi]`. -/
def primeProdSet (r U_lo P_hi : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (P_hi ^ r)).filter (fun m =>
    Squarefree m ∧ m.primeFactors.card = r ∧
    ∀ p ∈ m.primeFactors, U_lo ≤ p ∧ p ≤ P_hi)

lemma mem_primeProdSet_iff {r U_lo P_hi m : ℕ} :
    m ∈ primeProdSet r U_lo P_hi ↔
      1 ≤ m ∧ m ≤ P_hi ^ r ∧ Squarefree m ∧ m.primeFactors.card = r ∧
      ∀ p ∈ m.primeFactors, U_lo ≤ p ∧ p ≤ P_hi := by
  simp [primeProdSet, and_assoc]

lemma primeProdSet_zero (U_lo P_hi : ℕ) : primeProdSet 0 U_lo P_hi = {1} := by
  ext m
  simp only [mem_primeProdSet_iff, pow_zero, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, hle, _⟩; omega
  · rintro rfl; simp

/-- Largest prime factor of `m` (`0` if `m ≤ 1`). -/
def maxPrimeFac (m : ℕ) : ℕ :=
  if h : m.primeFactors.Nonempty then m.primeFactors.max' h else 0

lemma maxPrimeFac_eq_zero_of_eq_one : maxPrimeFac 1 = 0 := by
  simp [maxPrimeFac]

lemma lt_maxPrimeFac_iff {m q : ℕ} :
    maxPrimeFac m < q ↔ (∀ p ∈ m.primeFactors, p < q) ∧ 0 < q := by
  unfold maxPrimeFac
  split_ifs with h
  · constructor
    · intro hlt
      have hmem := Finset.max'_mem m.primeFactors h
      have hpos : 0 < m.primeFactors.max' h := (Nat.prime_of_mem_primeFactors hmem).pos
      exact ⟨fun p hp => lt_of_le_of_lt (Finset.le_max' m.primeFactors p hp) hlt, by omega⟩
    · rintro ⟨hall, _⟩
      exact hall _ (Finset.max'_mem m.primeFactors h)
  · simp only [Finset.not_nonempty_iff_eq_empty] at h
    simp [h]

/-- Exact bijective decomposition of `primeProdSet (r + 1) U_lo P_hi` by largest prime factor. -/
theorem sum_primeProdSet_succ {r U_lo P_hi : ℕ} (g : ℕ → ℝ) :
    ∑ m ∈ primeProdSet (r + 1) U_lo P_hi, g m =
      ∑ m' ∈ primeProdSet r U_lo P_hi,
        ∑ q ∈ ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q),
          g (m' * q) := by
  set S := primeProdSet r U_lo P_hi
  set Q : ℕ → Finset ℕ := fun m' =>
    ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)
  change ∑ m ∈ primeProdSet (r + 1) U_lo P_hi, g m = ∑ m' ∈ S, ∑ q ∈ Q m', g (m' * q)
  have hsig : ∑ m' ∈ S, ∑ q ∈ Q m', g (m' * q) = ∑ x ∈ S.sigma Q, g (x.1 * x.2) :=
    Finset.sum_sigma' S Q (fun m' q => g (m' * q))
  rw [hsig]
  symm
  refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => x.1 * x.2) ?_ ?_ ?_ ?_
  · rintro ⟨m', q⟩ hx
    have ⟨hm', hq⟩ := Finset.mem_sigma.mp hx
    have ⟨hm'1, hm'le, hsqf', hcard', hpf'⟩ := mem_primeProdSet_iff.mp hm'
    have ⟨hq_mem, hlt⟩ := Finset.mem_filter.mp hq
    have ⟨hq_Icc, hq_pr⟩ := Finset.mem_filter.mp hq_mem
    have ⟨hq_lo, hq_hi⟩ := Finset.mem_Icc.mp hq_Icc
    have hall_lt : ∀ p ∈ m'.primeFactors, p < q := (lt_maxPrimeFac_iff.mp hlt).1
    have hq_not_m' : q ∉ m'.primeFactors := fun h => lt_irrefl q (hall_lt q h)
    have hm'_ne : m' ≠ 0 := Nat.ne_of_gt hm'1
    have hcop : Nat.Coprime m' q := ((Nat.Prime.coprime_iff_not_dvd hq_pr).mpr fun hdvd =>
      hq_not_m' (Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, hm'_ne⟩)).symm
    have hpf_eq : (m' * q).primeFactors = insert q m'.primeFactors := by
      rw [Nat.primeFactors_mul hm'_ne hq_pr.ne_zero, hq_pr.primeFactors]
      ext p; simp [or_comm]
    refine mem_primeProdSet_iff.mpr ⟨Nat.mul_pos hm'1 hq_pr.pos, ?_, ?_, ?_, ?_⟩
    · rw [pow_succ]; exact Nat.mul_le_mul hm'le hq_hi
    · exact (Nat.squarefree_mul hcop).mpr ⟨hsqf', hq_pr.squarefree⟩
    · rw [hpf_eq, Finset.card_insert_of_notMem hq_not_m', hcard']
    · intro p hp
      rw [hpf_eq, Finset.mem_insert] at hp
      rcases hp with rfl | hp'
      · exact ⟨hq_lo, hq_hi⟩
      · exact hpf' p hp'
  · rintro ⟨m₁, q₁⟩ hx₁ ⟨m₂, q₂⟩ hx₂ heq
    have hmax : ∀ m' q, (⟨m', q⟩ : Σ _ : ℕ, ℕ) ∈ S.sigma Q → maxPrimeFac (m' * q) = q := by
      intro m' q hx
      have ⟨hm', hq⟩ := Finset.mem_sigma.mp hx
      have ⟨hm'1, _, _, _, _⟩ := mem_primeProdSet_iff.mp hm'
      have ⟨hq_mem, hlt⟩ := Finset.mem_filter.mp hq
      have hq_pr := (Finset.mem_filter.mp hq_mem).2
      have hall_lt := (lt_maxPrimeFac_iff.mp hlt).1
      have hm'_ne : m' ≠ 0 := Nat.ne_of_gt hm'1
      have hpf_eq : (m' * q).primeFactors = insert q m'.primeFactors := by
        rw [Nat.primeFactors_mul hm'_ne hq_pr.ne_zero, hq_pr.primeFactors]
        ext p; simp [or_comm]
      have hne : (m' * q).primeFactors.Nonempty := ⟨q, hpf_eq ▸ Finset.mem_insert_self _ _⟩
      unfold maxPrimeFac; rw [dif_pos hne]
      refine le_antisymm (Finset.max'_le _ _ _ fun p hp => ?_)
        (Finset.le_max' _ _ (hpf_eq ▸ Finset.mem_insert_self _ _))
      rw [hpf_eq, Finset.mem_insert] at hp
      rcases hp with rfl | hp'
      · exact le_rfl
      · exact (hall_lt p hp').le
    have hq_eq : q₁ = q₂ := by
      have h1 := hmax m₁ q₁ hx₁
      have h2 := hmax m₂ q₂ hx₂
      rw [← h1, heq, h2]
    have hq2_pos : 0 < q₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).1).2.pos
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hq2_pos (hq_eq ▸ heq)
    subst hm_eq hq_eq; rfl
  · intro m hm
    have ⟨hm1, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hm
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    set q : ℕ := m.primeFactors.max' hne
    have hq_mem : q ∈ m.primeFactors := Finset.max'_mem _ hne
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_rng := hpf q hq_mem
    set m' : ℕ := m / q
    have hm_eq : m = m' * q := (Nat.div_mul_cancel hq_dvd).symm
    have hm'1 : 1 ≤ m' := Nat.div_pos (Nat.le_of_dvd (by omega) hq_dvd) hq_pr.pos
    have hm'_ne : m' ≠ 0 := Nat.ne_of_gt hm'1
    have hcop : Nat.Coprime m' q := ((Nat.Prime.coprime_iff_not_dvd hq_pr).mpr fun hq_m' => by
      rcases hq_m' with ⟨k, hk⟩
      exact hq_pr.not_isUnit (hsqf q ⟨k, by rw [hm_eq, hk]; ring⟩)).symm
    have hsqf' : Squarefree m' := Squarefree.squarefree_of_dvd ⟨q, hm_eq⟩ hsqf
    have hpf_eq : m.primeFactors = insert q m'.primeFactors := by
      rw [hm_eq, Nat.primeFactors_mul hm'_ne hq_pr.ne_zero, hq_pr.primeFactors]
      ext p; simp [or_comm]
    have hq_not_m' : q ∉ m'.primeFactors := fun h =>
      (Nat.Prime.coprime_iff_not_dvd hq_pr).mp hcop.symm (Nat.dvd_of_mem_primeFactors h)
    have hcard' : m'.primeFactors.card = r := by
      rw [hpf_eq, Finset.card_insert_of_notMem hq_not_m'] at hcard; omega
    have hpf' : ∀ p ∈ m'.primeFactors, U_lo ≤ p ∧ p ≤ P_hi := fun p hp =>
      hpf p (hpf_eq ▸ Finset.mem_insert_of_mem hp)
    have hm'_le : m' ≤ P_hi ^ r := by
      calc m' = ∏ p ∈ m'.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsqf').symm
        _ ≤ ∏ _p ∈ m'.primeFactors, P_hi := Finset.prod_le_prod' fun p hp => (hpf' p hp).2
        _ = P_hi ^ r := by rw [Finset.prod_const, hcard']
    have hlt' : maxPrimeFac m' < q := lt_maxPrimeFac_iff.mpr ⟨fun p hp => by
      have hle := Finset.le_max' m.primeFactors p (hpf_eq ▸ Finset.mem_insert_of_mem hp)
      have hne_pq : p ≠ q := fun he => hq_not_m' (he ▸ hp)
      omega, hq_pr.pos⟩
    refine ⟨⟨m', q⟩, Finset.mem_sigma.mpr ⟨mem_primeProdSet_iff.mpr ⟨hm'1, hm'_le, hsqf', hcard', hpf'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hq_rng, hq_pr⟩, hlt'⟩⟩, hm_eq.symm⟩
  · intro _ _; rfl

lemma idealTypeIDensityMul_mul_prime_of_lt {m' q : ℕ} (hm'1 : 1 ≤ m') (hq : q.Prime)
    (hlt : maxPrimeFac m' < q) :
    idealTypeIDensityMul (m' * q) = idealTypeIDensityMul m' * idealTypeIDensity q := by
  have hall := (lt_maxPrimeFac_iff.mp hlt).1
  have hnot : q ∉ m'.primeFactors := fun h => lt_irrefl q (hall q h)
  have hpf : (m' * q).primeFactors = insert q m'.primeFactors := by
    rw [Nat.primeFactors_mul (by omega) hq.ne_zero, hq.primeFactors]
    ext p; simp [Finset.mem_union, or_comm]
  unfold idealTypeIDensityMul
  rw [hpf, Finset.prod_insert hnot, mul_comm]

/-- Elementary sum bound for `idealTypeIDensity q` over primes in `[U₁, U₂]`. -/
lemma sum_idealTypeIDensity_Icc_le {U₁ U₂ : ℕ} (hU₁ : 5 ≤ U₁) (hU : U₁ ≤ U₂) :
    ∑ q ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, idealTypeIDensity q ≤
      32 * (Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) + 1 / Real.log (U₁ : ℝ)) := by
  have h1 : ∑ q ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, idealTypeIDensity q ≤
      4 * ∑ q ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (1 : ℝ) / (q : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hq
    have hq5 : 5 ≤ q := le_trans hU₁ (Finset.mem_Icc.mp hIcc).1
    have hle := idealTypeIDensity_le_four_div hpr hq5
    linarith [show 4 * ((1 : ℝ) / (q : ℝ)) = 4 / (q : ℝ) by ring]
  have h2 := sum_inv_prime_Icc_le (by omega : 2 ≤ U₁) hU
  linarith

/-- Band bound for `idealTypeIDensity` over primes in `(A, B] ∩ [U_lo, P_hi]` when `B ≤ K * A`. -/
lemma sum_idealTypeIDensity_band_le {τ X A B K : ℝ} {U_lo P_hi : ℕ}
    (hτ0 : 0 < τ) (hX : max (Real.exp (2 / τ)) ((5 : ℝ) ^ (1 / τ)) ≤ X)
    (hUlo : X ^ τ ≤ (U_lo : ℝ)) (hK : 1 ≤ K) (hA0 : 0 < A) (hBK : B ≤ K * A) :
    ∑ q ∈ ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q : ℕ => A < (q : ℝ) ∧ (q : ℝ) ≤ B),
      idealTypeIDensity q ≤ 32 * (Real.log K + 1) / (τ * Real.log X) := by
  have hX_exp : Real.exp (2 / τ) ≤ X := le_trans (le_max_left _ _) hX
  have hX_5 : (5 : ℝ) ^ (1 / τ) ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_exp
  have hlogX_ge : 2 / τ ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX_exp; rwa [Real.log_exp] at this
  have hτlogX_ge : 2 ≤ τ * Real.log X := by
    have := mul_le_mul_of_nonneg_left hlogX_ge hτ0.le
    rwa [mul_div_cancel₀ _ hτ0.ne'] at this
  have hUlo_5 : 5 ≤ U_lo := by
    have h1 : (5 : ℝ) ≤ X ^ τ := by
      have := Real.rpow_le_rpow (by positivity) hX_5 hτ0.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ0.ne', Real.rpow_one] at this
    exact_mod_cast (le_trans h1 hUlo)
  set S := ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q : ℕ => A < (q : ℝ) ∧ (q : ℝ) ≤ B)
  by_cases hS : S = ∅
  · rw [hS, Finset.sum_empty]; have := Real.log_nonneg hK; positivity
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  set U₁ : ℕ := max U_lo (⌊A⌋₊ + 1)
  set U₂ : ℕ := ⌊B⌋₊
  have hU₁5 : 5 ≤ U₁ := le_trans hUlo_5 (le_max_left _ _)
  have hU₁_le_U₂ : U₁ ≤ U₂ := by
    obtain ⟨q, hq⟩ := hne
    have ⟨hq1, hqA, hqB⟩ := Finset.mem_filter.mp hq
    have hq_lo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1).1
    have hq_flA : ⌊A⌋₊ + 1 ≤ q := (Nat.floor_lt hA0.le).mpr hqA
    have hq_flB : q ≤ ⌊B⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hqB
    omega
  have hsub : S ⊆ (Finset.Icc U₁ U₂).filter Nat.Prime := by
    intro q hq
    have ⟨hq1, hqA, hqB⟩ := Finset.mem_filter.mp hq
    have ⟨hq_Icc, hq_pr⟩ := Finset.mem_filter.mp hq1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hq_pr⟩
    · exact max_le (Finset.mem_Icc.mp hq_Icc).1 ((Nat.floor_lt hA0.le).mpr hqA)
    · exact (Nat.le_floor_iff (by linarith)).mpr hqB
  have hlogU₁_ge : τ * Real.log X ≤ Real.log (U₁ : ℝ) := by
    have hU₁_ge : X ^ τ ≤ (U₁ : ℝ) := le_trans hUlo (by exact_mod_cast le_max_left U_lo _)
    have := Real.log_le_log (Real.rpow_pos_of_pos hXpos τ) hU₁_ge
    rwa [Real.log_rpow hXpos] at this
  have hlogU₁_pos : 0 < Real.log (U₁ : ℝ) := by linarith
  have hU₂_le_KU₁ : (U₂ : ℝ) ≤ K * (U₁ : ℝ) := by
    have hA_le_U₁ : A ≤ (U₁ : ℝ) := by
      have h1 : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A
      have h2 : ((⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast le_max_right U_lo (⌊A⌋₊ + 1)
      push_cast at h2; linarith
    have hB_pos : 0 ≤ B := by
      obtain ⟨q, hq⟩ := hne; linarith [(Finset.mem_filter.mp hq).2.2, Nat.cast_nonneg (α := ℝ) q]
    calc (U₂ : ℝ) ≤ B := Nat.floor_le hB_pos
      _ ≤ K * A := hBK
      _ ≤ K * (U₁ : ℝ) := mul_le_mul_of_nonneg_left hA_le_U₁ (by linarith)
  have hlog_ratio : Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) ≤ Real.log K / (τ * Real.log X) := by
    have hU₁pos : (0 : ℝ) < (U₁ : ℝ) := by exact_mod_cast (show 0 < U₁ by omega)
    have hU₂pos : (0 : ℝ) < (U₂ : ℝ) := by exact_mod_cast (show 0 < U₂ by omega)
    have hlogU₂_le : Real.log (U₂ : ℝ) ≤ Real.log K + Real.log (U₁ : ℝ) := by
      have h := Real.log_le_log hU₂pos hU₂_le_KU₁
      rwa [Real.log_mul (by linarith) hU₁pos.ne'] at h
    have hdiv_le : Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) ≤ 1 + Real.log K / Real.log (U₁ : ℝ) := by
      rw [div_le_iff₀ hlogU₁_pos]
      have hrew : (1 + Real.log K / Real.log (U₁ : ℝ)) * Real.log (U₁ : ℝ) =
          Real.log (U₁ : ℝ) + Real.log K := by field_simp [hlogU₁_pos.ne']
      linarith
    have hdiv_pos : 0 < Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) :=
      div_pos (lt_of_lt_of_le hlogU₁_pos (Real.log_le_log hU₁pos (by exact_mod_cast hU₁_le_U₂))) hlogU₁_pos
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    calc Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ))
        ≤ Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) - 1 := h1
      _ ≤ Real.log K / Real.log (U₁ : ℝ) := by linarith
      _ ≤ Real.log K / (τ * Real.log X) :=
          div_le_div_of_nonneg_left (Real.log_nonneg hK) (by linarith) hlogU₁_ge
  have hinv_le : 1 / Real.log (U₁ : ℝ) ≤ 1 / (τ * Real.log X) :=
    one_div_le_one_div_of_le (by linarith) hlogU₁_ge
  calc ∑ q ∈ S, idealTypeIDensity q
      ≤ ∑ q ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, idealTypeIDensity q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
          idealTypeIDensity_nonneg (Finset.mem_filter.mp hq).2
    _ ≤ 32 * (Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) + 1 / Real.log (U₁ : ℝ)) :=
        sum_idealTypeIDensity_Icc_le hU₁5 hU₁_le_U₂
    _ ≤ 32 * (Real.log K / (τ * Real.log X) + 1 / (τ * Real.log X)) := by linarith
    _ = 32 * (Real.log K + 1) / (τ * Real.log X) := by ring

/-- Total harmonic weight of `primeProdSet r U_lo P_hi` when `U_lo ≥ X^τ` and `P_hi ≤ X`. -/
theorem sum_idealTypeIDensityMul_primeProdSet_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (r : ℕ) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ {X : ℝ} {U_lo P_hi : ℕ}, X₀ ≤ X → X ^ τ ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
        ∑ m ∈ primeProdSet r U_lo P_hi, idealTypeIDensityMul m ≤ (64 / τ) ^ r := by
  refine ⟨max (max (Real.exp (2 / τ)) ((5 : ℝ) ^ (1 / τ))) 16, le_max_right _ _, ?_⟩
  intro X U_lo P_hi hX hUlo hPhi
  have hX_exp : Real.exp (2 / τ) ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX_5 : (5 : ℝ) ^ (1 / τ) ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX_exp
  have hlogX_ge : 2 / τ ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hX_exp; rwa [Real.log_exp] at this
  have hτlogX_ge : 2 ≤ τ * Real.log X := by
    have := mul_le_mul_of_nonneg_left hlogX_ge hτ0.le
    rwa [mul_div_cancel₀ _ hτ0.ne'] at this
  have hUlo_5 : 5 ≤ U_lo := by
    have h1 : (5 : ℝ) ≤ X ^ τ := by
      have := Real.rpow_le_rpow (by positivity) hX_5 hτ0.le
      rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hτ0.ne', Real.rpow_one] at this
    exact_mod_cast (le_trans h1 hUlo)
  have hprime_sum : ∑ q ∈ (Finset.Icc U_lo P_hi).filter Nat.Prime, idealTypeIDensity q ≤ 64 / τ := by
    by_cases hUP : U_lo ≤ P_hi
    · have hlogU_ge : τ * Real.log X ≤ Real.log (U_lo : ℝ) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hXpos τ) hUlo
        rwa [Real.log_rpow hXpos] at this
      have hlogP_le : Real.log (P_hi : ℝ) ≤ Real.log X :=
        Real.log_le_log (by exact_mod_cast (show 0 < P_hi by omega)) hPhi
      have hdiv_le : Real.log (P_hi : ℝ) / Real.log (U_lo : ℝ) ≤ 1 / τ := by
        rw [div_le_div_iff₀ (by linarith) hτ0]
        calc Real.log (P_hi : ℝ) * τ ≤ Real.log X * τ := mul_le_mul_of_nonneg_right hlogP_le hτ0.le
          _ = 1 * (τ * Real.log X) := by ring
          _ ≤ 1 * Real.log (U_lo : ℝ) := mul_le_mul_of_nonneg_left hlogU_ge (by norm_num)
      have hlog_invτ : Real.log (1 / τ) ≤ 1 / τ := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 / τ by positivity); linarith
      have hlog_rat : Real.log (Real.log (P_hi : ℝ) / Real.log (U_lo : ℝ)) ≤ 1 / τ := by
        have hUlo_posR : (0 : ℝ) < (U_lo : ℝ) := by exact_mod_cast (show 0 < U_lo by omega)
        have hlogP_ge : Real.log (U_lo : ℝ) ≤ Real.log (P_hi : ℝ) :=
          Real.log_le_log hUlo_posR (by exact_mod_cast hUP)
        have hpos : 0 < Real.log (P_hi : ℝ) / Real.log (U_lo : ℝ) := div_pos (by linarith) (by linarith)
        exact le_trans (Real.log_le_log hpos hdiv_le) hlog_invτ
      have hinv : 1 / Real.log (U_lo : ℝ) ≤ 1 / τ := by
        calc 1 / Real.log (U_lo : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          _ ≤ 1 / τ := by rw [div_le_div_iff₀ (by norm_num) hτ0]; linarith
      have h1 := sum_idealTypeIDensity_Icc_le hUlo_5 hUP
      linarith [show 32 * (1 / τ + 1 / τ) = 64 / τ by ring]
    · have hemp : Finset.Icc U_lo P_hi = ∅ := by ext q; simp; omega
      rw [hemp, Finset.filter_empty, Finset.sum_empty]; positivity
  induction r with
  | zero =>
    rw [primeProdSet_zero, Finset.sum_singleton, pow_zero]
    simp [idealTypeIDensityMul]
  | succ k ih =>
    rw [sum_primeProdSet_succ, pow_succ]
    calc ∑ m' ∈ primeProdSet k U_lo P_hi,
          ∑ q ∈ ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q),
            idealTypeIDensityMul (m' * q)
        ≤ ∑ m' ∈ primeProdSet k U_lo P_hi, idealTypeIDensityMul m' * (64 / τ) := by
          refine Finset.sum_le_sum fun m' hm' => ?_
          have hm'1 := (mem_primeProdSet_iff.mp hm').1
          have hid_nn : 0 ≤ idealTypeIDensityMul m' :=
            Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
          have hrew : ∑ q ∈ ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q),
                idealTypeIDensityMul (m' * q) =
              idealTypeIDensityMul m' *
                ∑ q ∈ ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q),
                  idealTypeIDensity q := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q hq =>
              idealTypeIDensityMul_mul_prime_of_lt hm'1 (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
                (Finset.mem_filter.mp hq).2
          rw [hrew]
          refine mul_le_mul_of_nonneg_left ?_ hid_nn
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ =>
            idealTypeIDensity_nonneg (Finset.mem_filter.mp hq).2) hprime_sum
      _ = (∑ m' ∈ primeProdSet k U_lo P_hi, idealTypeIDensityMul m') * (64 / τ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (64 / τ) ^ k * (64 / τ) := mul_le_mul_of_nonneg_right ih (by positivity)

/-- Harmonic band upper bound for `primeProdSet r U_lo P_hi` on `(A, B]` (`B ≤ K * A`). -/
theorem primeProdSet_harmonic_band_bound {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {r : ℕ} (hr : 1 ≤ r) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧
      ∀ {X A B K : ℝ} {U_lo P_hi : ℕ}, X₀ ≤ X → X ^ τ ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
        0 < A → 1 ≤ K → B ≤ K * A →
        ∑ m ∈ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) ≤ B),
          idealTypeIDensityMul m ≤
          (64 / τ) ^ (r - 1) * (32 * (Real.log K + 1) / (τ * Real.log X)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨X1, hX1_16, hsum_r'⟩ := sum_idealTypeIDensityMul_primeProdSet_le hτ0 hτ1 r'
  refine ⟨max X1 (max (Real.exp (2 / τ)) ((5 : ℝ) ^ (1 / τ))), le_trans hX1_16 (le_max_left _ _), ?_⟩
  intro X A B K U_lo P_hi hX hUlo hPhi hA0 hK hBK
  have hX1 : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : max (Real.exp (2 / τ)) ((5 : ℝ) ^ (1 / τ)) ≤ X := le_trans (le_max_right _ _) hX
  rw [Finset.sum_filter, sum_primeProdSet_succ]
  simp only [Nat.succ_sub_one]
  calc ∑ m' ∈ primeProdSet r' U_lo P_hi,
        ∑ q ∈ ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q),
          (if A < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ B then idealTypeIDensityMul (m' * q) else 0)
      ≤ ∑ m' ∈ primeProdSet r' U_lo P_hi,
          idealTypeIDensityMul m' * (32 * (Real.log K + 1) / (τ * Real.log X)) := by
        refine Finset.sum_le_sum fun m' hm' => ?_
        have hm'1 := (mem_primeProdSet_iff.mp hm').1
        have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
        have hid_nn : 0 ≤ idealTypeIDensityMul m' :=
          Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
        rw [← Finset.sum_filter]
        have hrew : ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
              (fun q => A < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ B), idealTypeIDensityMul (m' * q) =
            idealTypeIDensityMul m' *
              ∑ q ∈ (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
                (fun q => A < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ B), idealTypeIDensity q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq =>
            idealTypeIDensityMul_mul_prime_of_lt hm'1
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ hid_nn
        have hsub : (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
              (fun q => A < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ B) ⊆
            ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter
              (fun q => A / (m' : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ B / (m' : ℝ)) := by
          intro q hq
          have ⟨hq0, hqA, hqB⟩ := Finset.mem_filter.mp hq
          have hq1 := (Finset.mem_filter.mp hq0).1
          push_cast at hqA hqB
          exact Finset.mem_filter.mpr ⟨hq1, (div_lt_iff₀ hm'pos).mpr (by linarith),
            (le_div_iff₀ hm'pos).mpr (by linarith)⟩
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
          idealTypeIDensity_nonneg (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2) ?_
        exact sum_idealTypeIDensity_band_le hτ0 hX2 hUlo hK (div_pos hA0 hm'pos)
          (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hBK hm'pos.le)
    _ = (∑ m' ∈ primeProdSet r' U_lo P_hi, idealTypeIDensityMul m') *
          (32 * (Real.log K + 1) / (τ * Real.log X)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (64 / τ) ^ r' * (32 * (Real.log K + 1) / (τ * Real.log X)) := by
        have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) (le_trans (le_max_left _ _) hX2)
        have hlogX_pos : 0 < Real.log X := by
          have := Real.log_le_log (Real.exp_pos _) (le_trans (le_max_left _ _) hX2)
          rw [Real.log_exp] at this; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hτ0]
        have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
        exact mul_le_mul_of_nonneg_right (hsum_r' hX1 hUlo hPhi) (by positivity)

set_option maxHeartbeats 600000 in
/-- Short-band upper bound for `primeProdSet r U_lo P_hi` on `(A, (1 + η) * A]` (`0 ≤ η ≤ 1/2`),
    giving `O(η / log X + 1 / (log X)^20)`. -/
theorem primeProdSet_short_band_bound {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {r : ℕ} (hr : 1 ≤ r) :
    ∃ (C X₀ : ℝ), 0 < C ∧ 16 ≤ X₀ ∧
      ∀ {X A η : ℝ} {U_lo P_hi : ℕ}, X₀ ≤ X → X ^ τ ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
        0 < A → 0 ≤ η → η ≤ 1 / 2 →
        ∑ m ∈ (primeProdSet r U_lo P_hi).filter (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) ≤ (1 + η) * A),
          idealTypeIDensityMul m ≤
          C * (η / Real.log X + 1 / (Real.log X) ^ 20) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  obtain ⟨X1, hX1_16, hsum_r'⟩ := sum_idealTypeIDensityMul_primeProdSet_le hτ0 hτ1 r'
  obtain ⟨C_si, X_si, hCsi_pos, hXsi_16, hsi⟩ := sum_idealTypeIDensity_short_interval
  have hlim_inv : Tendsto (fun X : ℝ => (Real.log X) ^ 20 / X ^ τ) atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 20).comp
      (Filter.Tendsto.const_mul_atTop hτ0 Real.tendsto_log_atTop)
    have h2 := h1.const_mul ((1 / τ) ^ 20)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with X hX
    have hXpos : 0 < X := by linarith
    dsimp only [Function.comp]
    rw [← mul_assoc, ← mul_pow, show (1 / τ) * (τ * Real.log X) = Real.log X by field_simp [hτ0.ne'],
      Real.rpow_def_of_pos hXpos, Real.exp_neg, ← div_eq_mul_inv]
    congr 2; ring
  obtain ⟨X_inv, hXinv⟩ := (Metric.tendsto_atTop.mp hlim_inv) 1 zero_lt_one
  set X₀ : ℝ := max (max X1 (max X_inv ((2 * X_si) ^ (1 / τ)))) (max (Real.exp (2 / τ)) 16)
  refine ⟨(64 / τ) ^ r' * ((1 + C_si) * (2 / τ) ^ 20 + 4 * C_si / τ + 4), X₀, by positivity,
    le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro X A η U_lo P_hi hX hUlo hPhi hA0 hη0 hη12
  have hX1 : X1 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hXinv_le : X_inv ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hXsi_pow : (2 * X_si) ^ (1 / τ) ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  have hXexp : Real.exp (2 / τ) ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hlogX_ge : 2 / τ ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos _) hXexp; rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by positivity) hlogX_ge
  have hXτ_ge : 2 * X_si ≤ X ^ τ := by
    have := Real.rpow_le_rpow (by positivity) hXsi_pow hτ0.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hτ0.ne', Real.rpow_one] at this
  have hinv_Xτ : 1 / X ^ τ ≤ 1 / (Real.log X) ^ 20 := by
    have h1 := hXinv X hXinv_le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 : (Real.log X) ^ 20 ≤ X ^ τ := by
      have := (div_lt_iff₀ (Real.rpow_pos_of_pos hXpos τ)).mp h1; linarith
    exact one_div_le_one_div_of_le (by positivity) h2
  rw [Finset.sum_filter, sum_primeProdSet_succ]
  set B_q : ℝ := ((1 + C_si) * (2 / τ) ^ 20 + 4 * C_si / τ + 4) * (η / Real.log X + 1 / (Real.log X) ^ 20)
  have hBq_nn : 0 ≤ B_q := by positivity
  calc ∑ m' ∈ primeProdSet r' U_lo P_hi,
        ∑ q ∈ ((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q),
          (if A < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ (1 + η) * A then idealTypeIDensityMul (m' * q) else 0)
      ≤ ∑ m' ∈ primeProdSet r' U_lo P_hi, idealTypeIDensityMul m' * B_q := by
        refine Finset.sum_le_sum fun m' hm' => ?_
        have hm'1 := (mem_primeProdSet_iff.mp hm').1
        have hm'pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'1
        have hid_nn : 0 ≤ idealTypeIDensityMul m' :=
          Finset.prod_nonneg fun p hp => idealTypeIDensity_nonneg (Nat.prime_of_mem_primeFactors hp)
        rw [← Finset.sum_filter]
        set Qm := (((Finset.Icc U_lo P_hi).filter Nat.Prime).filter (fun q => maxPrimeFac m' < q)).filter
          (fun q => A < ((m' * q : ℕ) : ℝ) ∧ ((m' * q : ℕ) : ℝ) ≤ (1 + η) * A)
        have hrew : ∑ q ∈ Qm, idealTypeIDensityMul (m' * q) =
            idealTypeIDensityMul m' * ∑ q ∈ Qm, idealTypeIDensity q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq =>
            idealTypeIDensityMul_mul_prime_of_lt hm'1
              (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
              (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ hid_nn
        by_cases hQm : Qm = ∅
        · rw [hQm, Finset.sum_empty]; exact hBq_nn
        -- Nonempty: `X^τ ≤ U_lo ≤ q ≤ (1 + η) * A / m'`, so `A' := A / m' ≥ X^τ / 2 ≥ X_si`!
        obtain ⟨q0, hq0⟩ := Finset.nonempty_iff_ne_empty.mpr hQm
        have ⟨hq0_a, _, hq0_hi⟩ := Finset.mem_filter.mp hq0
        have hq0_1 := (Finset.mem_filter.mp hq0_a).1
        have hq0_lo : U_lo ≤ q0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq0_1).1).1
        push_cast at hq0_hi
        set A' : ℝ := A / (m' : ℝ)
        have hA'_pos : 0 < A' := div_pos hA0 hm'pos
        have hA'_ge : X ^ τ / 2 ≤ A' := by
          have h1 : X ^ τ ≤ (1 + η) * A' := by
            have hqR : X ^ τ ≤ (q0 : ℝ) := le_trans hUlo (by exact_mod_cast hq0_lo)
            have hle : (q0 : ℝ) ≤ (1 + η) * A' := by
              dsimp only [A']; rw [← mul_div_assoc, le_div_iff₀ hm'pos]; linarith
            linarith
          nlinarith
        have hA'_Xsi : X_si ≤ A' := by linarith
        have hlogA'_ge : (τ / 2) * Real.log X ≤ Real.log A' := by
          have h1 : Real.log (X ^ τ / 2) ≤ Real.log A' := Real.log_le_log (by positivity) hA'_ge
          rw [Real.log_div (Real.rpow_pos_of_pos hXpos τ).ne' (by norm_num), Real.log_rpow hXpos] at h1
          have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          have hτL : 2 ≤ τ * Real.log X := by
            have := mul_le_mul_of_nonneg_left hlogX_ge hτ0.le; rwa [mul_div_cancel₀ _ hτ0.ne'] at this
          linarith
        have hlogA'_pos : 0 < Real.log A' := lt_of_lt_of_le (by positivity) hlogA'_ge
        have hsub : Qm ⊆ (Finset.Ioc ⌊A'⌋₊ ⌊A' + η * A'⌋₊).filter Nat.Prime := by
          intro q hq
          have ⟨hq_a, hqA, hqB⟩ := Finset.mem_filter.mp hq
          have hq1 := (Finset.mem_filter.mp hq_a).1
          push_cast at hqA hqB
          have hq_lo : A' < (q : ℝ) := (div_lt_iff₀ hm'pos).mpr (by linarith)
          have hq_hi : (q : ℝ) ≤ A' + η * A' := by
            have h1 : (q : ℝ) ≤ (1 + η) * A' := by dsimp only [A']; rw [← mul_div_assoc, le_div_iff₀ hm'pos]; linarith
            linarith
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt hA'_pos.le).mpr hq_lo,
            (Nat.le_floor_iff (by positivity)).mpr hq_hi⟩, (Finset.mem_filter.mp hq1).2⟩
        have hsi_bd := hsi hA'_Xsi (mul_nonneg hη0 hA'_pos.le) (by nlinarith)
        have hsi_hi : ∑ q ∈ (Finset.Ioc ⌊A'⌋₊ ⌊A' + η * A'⌋₊).filter Nat.Prime, idealTypeIDensity q ≤
            (η * A') / (A' * Real.log A') +
            C_si * (1 / (Real.log A') ^ 20 + (η * A') ^ 2 / (A' ^ 2 * Real.log A') + 1 / A') := by
          linarith [(abs_sub_le_iff.mp hsi_bd).1]
        have ht1 : (η * A') / (A' * Real.log A') ≤ (2 / τ) * (η / Real.log X) := by
          have heq : (η * A') / (A' * Real.log A') = η / Real.log A' := by field_simp [hA'_pos.ne', hlogA'_pos.ne']
          rw [heq]
          calc η / Real.log A' ≤ η / ((τ / 2) * Real.log X) :=
                div_le_div_of_nonneg_left hη0 (by positivity) hlogA'_ge
            _ = (2 / τ) * (η / Real.log X) := by field_simp [hτ0.ne', hlogX_pos.ne']
        have ht2 : 1 / (Real.log A') ^ 20 ≤ (2 / τ) ^ 20 * (1 / (Real.log X) ^ 20) := by
          have hpow : ((τ / 2) * Real.log X) ^ 20 ≤ (Real.log A') ^ 20 :=
            pow_le_pow_left₀ (by positivity) hlogA'_ge 20
          calc 1 / (Real.log A') ^ 20 ≤ 1 / ((τ / 2) * Real.log X) ^ 20 :=
                one_div_le_one_div_of_le (by positivity) hpow
            _ = (2 / τ) ^ 20 * (1 / (Real.log X) ^ 20) := by rw [mul_pow]; field_simp [hτ0.ne', hlogX_pos.ne']
        have ht3 : (η * A') ^ 2 / (A' ^ 2 * Real.log A') ≤ (2 / τ) * (η / Real.log X) := by
          have heq : (η * A') ^ 2 / (A' ^ 2 * Real.log A') = η * (η / Real.log A') := by
            field_simp [hA'_pos.ne', hlogA'_pos.ne']
          rw [heq]
          have hle1 : η * (η / Real.log A') ≤ 1 * (η / Real.log A') :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hη0 hlogA'_pos.le)
          have hle2 : η / Real.log A' ≤ (2 / τ) * (η / Real.log X) := by
            calc η / Real.log A' ≤ η / ((τ / 2) * Real.log X) :=
                  div_le_div_of_nonneg_left hη0 (by positivity) hlogA'_ge
              _ = (2 / τ) * (η / Real.log X) := by field_simp [hτ0.ne', hlogX_pos.ne']
          linarith
        have ht4 : 1 / A' ≤ 2 * (1 / (Real.log X) ^ 20) := by
          calc 1 / A' ≤ 1 / (X ^ τ / 2) := one_div_le_one_div_of_le (by positivity) hA'_ge
            _ = 2 * (1 / X ^ τ) := by field_simp [(Real.rpow_pos_of_pos hXpos τ).ne']
            _ ≤ 2 * (1 / (Real.log X) ^ 20) := by linarith
        have h2τ_le : 2 / τ ≤ (2 / τ) ^ 20 := le_self_pow₀ (by rw [le_div_iff₀ hτ0]; linarith) (by norm_num : 20 ≠ 0)
        calc ∑ q ∈ Qm, idealTypeIDensity q
            ≤ ∑ q ∈ (Finset.Ioc ⌊A'⌋₊ ⌊A' + η * A'⌋₊).filter Nat.Prime, idealTypeIDensity q :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ =>
                idealTypeIDensity_nonneg (Finset.mem_filter.mp hq).2
          _ ≤ (η * A') / (A' * Real.log A') +
              C_si * (1 / (Real.log A') ^ 20 + (η * A') ^ 2 / (A' ^ 2 * Real.log A') + 1 / A') := hsi_hi
          _ ≤ (2 / τ) * (η / Real.log X) +
              C_si * ((2 / τ) ^ 20 * (1 / (Real.log X) ^ 20) + (2 / τ) * (η / Real.log X) +
                2 * (1 / (Real.log X) ^ 20)) := by nlinarith
          _ ≤ B_q := by
              dsimp only [B_q]
              have hnn_a : 0 ≤ η / Real.log X := div_nonneg hη0 hlogX_pos.le
              have hnn_b : 0 ≤ 1 / (Real.log X) ^ 20 := by positivity
              have h1_le_20 : (1 : ℝ) ≤ (2 / τ) ^ 20 := by
                have : 1 ≤ 2 / τ := by rw [le_div_iff₀ hτ0]; linarith
                exact one_le_pow₀ this
              have h2C : 2 * C_si ≤ 4 * C_si / τ := by rw [le_div_iff₀ hτ0]; nlinarith
              have ha_c : 2 / τ + C_si * (2 / τ) ≤ (1 + C_si) * (2 / τ) ^ 20 + 4 * C_si / τ + 4 := by
                have : 0 ≤ C_si / τ := by positivity
                nlinarith [show C_si * (2 / τ) = 2 * (C_si / τ) by ring, show 4 * C_si / τ = 4 * (C_si / τ) by ring]
              have hb_c : C_si * (2 / τ) ^ 20 + 2 * C_si ≤ (1 + C_si) * (2 / τ) ^ 20 + 4 * C_si / τ + 4 := by
                nlinarith
              have hma := mul_le_mul_of_nonneg_right ha_c hnn_a
              have hmb := mul_le_mul_of_nonneg_right hb_c hnn_b
              linarith [show 2 / τ * (η / Real.log X) +
                  C_si * ((2 / τ) ^ 20 * (1 / Real.log X ^ 20) + 2 / τ * (η / Real.log X) + 2 * (1 / Real.log X ^ 20)) =
                  (2 / τ + C_si * (2 / τ)) * (η / Real.log X) + (C_si * (2 / τ) ^ 20 + 2 * C_si) * (1 / Real.log X ^ 20) by ring,
                show ((1 + C_si) * (2 / τ) ^ 20 + 4 * C_si / τ + 4) * (η / Real.log X + 1 / Real.log X ^ 20) =
                  ((1 + C_si) * (2 / τ) ^ 20 + 4 * C_si / τ + 4) * (η / Real.log X) +
                  ((1 + C_si) * (2 / τ) ^ 20 + 4 * C_si / τ + 4) * (1 / Real.log X ^ 20) by ring]
    _ = (∑ m' ∈ primeProdSet r' U_lo P_hi, idealTypeIDensityMul m') * B_q := (Finset.sum_mul _ _ _).symm
    _ ≤ (64 / τ) ^ r' * B_q := mul_le_mul_of_nonneg_right (hsum_r' hX1 hUlo hPhi) hBq_nn
    _ = ((64 / τ) ^ r' * ((1 + C_si) * (2 / τ) ^ 20 + 4 * C_si / τ + 4)) *
          (η / Real.log X + 1 / (Real.log X) ^ 20) := by dsimp only [B_q]; ring


end

end HeathBrown2001
