import Conjectures.Erdos.P1057.Part024

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
namespace Bounty
open Real Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_prime_predecessor_reciprocal_tendsto {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L : ℝ => ∑ p ∈ primeBand (exp (a*L)) (exp (b*L)),
      1 / ((p : ℝ)-1)) atTop (nhds (log (b/a))) := by
  have he : Tendsto (fun L : ℝ => exp (a*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  have hi : Tendsto (fun L : ℝ => 2/exp (a*L)) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp he).const_mul 2
  have hH := exponential_prime_band_harmonic_tendsto ha hab
  have hupper : Tendsto (fun L : ℝ => (2/exp (a*L))*
      primeBandHarmonic (exp (a*L)) (exp (b*L))) atTop (nhds 0) := by
    simpa only [zero_mul] using hi.mul hH
  have hbounds : ∀ᶠ L : ℝ in atTop,
      0 ≤ (∑ p ∈ primeBand (exp (a*L)) (exp (b*L)), 1 / ((p : ℝ)-1)) -
        primeBandHarmonic (exp (a*L)) (exp (b*L)) ∧
      (∑ p ∈ primeBand (exp (a*L)) (exp (b*L)), 1 / ((p : ℝ)-1)) -
        primeBandHarmonic (exp (a*L)) (exp (b*L)) ≤
      (2/exp (a*L))*primeBandHarmonic (exp (a*L)) (exp (b*L)) := by
    filter_upwards [he.eventually (eventually_ge_atTop (2 : ℝ)),
      eventually_ge_atTop (0 : ℝ)] with L h2 hL
    exact prime_band_predecessor_reciprocal_error h2
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hL))
  have hzero := squeeze_zero' (hbounds.mono (fun _ h => h.1))
    (hbounds.mono (fun _ h => h.2)) hupper
  simpa only [sub_add_cancel, zero_add] using hzero.add hH
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem large_square_divisor_card_le {N : ℕ} {z : ℝ} (hz : 0 < z)
    (F : Finset ℕ) (hF : F ⊆ Ioc 0 N)
    (hsquare : ∀ n ∈ F, ∃ p : ℕ, z < (p : ℝ) ∧ p ^ 2 ∣ n) :
    (F.card : ℝ) ≤ 2 * (N : ℝ) / z := by
  classical
  let P := Ioo ⌊z⌋₊ (N + 1)
  let M := fun p : ℕ => (Ioc 0 N).filter (fun n => p ^ 2 ∣ n)
  have hsub : F ⊆ P.biUnion M := by
    intro n hn
    obtain ⟨p, hpz, hpn⟩ := hsquare n hn
    have hnI := mem_Ioc.mp (hF hn)
    have hpN : p ≤ N := (Nat.le_self_pow (by norm_num) p).trans
      ((Nat.le_of_dvd hnI.1 hpn).trans hnI.2)
    exact mem_biUnion.mpr ⟨p,
      mem_Ioo.mpr ⟨(Nat.floor_lt hz.le).mpr hpz, by omega⟩,
      mem_filter.mpr ⟨hF hn, hpn⟩⟩
  calc
    (F.card : ℝ) ≤ ((P.biUnion M).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ P, ((M p).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      dsimp only [M]
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      simpa only [Nat.cast_pow] using (Nat.cast_div_le (m := N) (n := p ^ 2) :
        ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p ^ 2 : ℕ))
    _ = (N : ℝ) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
      simp only [div_eq_mul_inv, mul_sum]
    _ ≤ (N : ℝ) * (2 / ((⌊z⌋₊ : ℝ) + 1)) := by
      exact mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le ⌊z⌋₊ (N + 1)) (Nat.cast_nonneg _)
    _ ≤ 2 * (N : ℝ) / z := by
      have hdiv : 2 / ((⌊z⌋₊ : ℝ) + 1) ≤ 2 / z :=
        div_le_div_of_nonneg_left (by norm_num) hz (Nat.lt_floor_add_one z).le
      have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg N)
      calc
        _ ≤ (N : ℝ) * (2 / z) := hmul
        _ = 2 * (N : ℝ) / z := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_band_nonsquarefree_card_le {A B z : ℝ} (hB : 0 ≤ B) (hz : 0 < z) :
    (((roughBand A B z).filter (fun n => ¬ Squarefree n)).card : ℝ) ≤ 2 * B / z := by
  classical
  let F := (roughBand A B z).filter (fun n => ¬ Squarefree n)
  have hF : F ⊆ Ioc 0 ⌊B⌋₊ := by
    intro n hn
    have hnR := (mem_filter.mp hn).1
    have hnI := mem_Icc.mp (roughBand_subset_Icc A B z hnR)
    exact mem_Ioc.mpr ⟨hnI.1, hnI.2⟩
  have hsquare : ∀ n ∈ F, ∃ p : ℕ, z < (p : ℝ) ∧ p ^ 2 ∣ n := by
    intro n hn
    obtain ⟨hnR, hnsq⟩ := mem_filter.mp hn
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨p, hp, hpn⟩ := hnsq
    have hpn' : p ∣ n := dvd_trans (dvd_mul_right p p) hpn
    have hpF := hp.mem_primeFactors hpn' (roughBand_pos hnR).ne'
    have hpz := (mem_filter.mp hnR).2 p hpF
    exact ⟨p, hpz, by simpa only [pow_two] using hpn⟩
  apply (large_square_divisor_card_le hz F hF hsquare).trans
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.floor_le hB) (by norm_num)) hz.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_logarithmic_cell_nonsquarefree_card_le {γ L S Y : ℝ}
    (hL : 1 ≤ L) (hS : 0 ≤ S) (hY : 0 ≤ Y) :
    (((roughBand Y (Real.exp (L ^ (-S)) * Y) (Real.exp (γ * L))).filter
      (fun n => ¬ Squarefree n)).card : ℝ) ≤
        6 * Y * Real.exp (-γ * L) := by
  have hδ : L ^ (-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr hS)
  have he : Real.exp (L ^ (-S)) ≤ 3 :=
    (Real.exp_le_exp.mpr hδ).trans (by linarith [Real.exp_one_lt_d9])
  have hb := rough_band_nonsquarefree_card_le (A := Y) (B := Real.exp (L ^ (-S)) * Y)
    (mul_nonneg (Real.exp_nonneg _) hY) (Real.exp_pos (γ * L))
  apply hb.trans
  have hb' : 2 * (Real.exp (L ^ (-S)) * Y) ≤ 6 * Y := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hb' (Real.exp_nonneg (γ * L))
  simpa only [neg_mul, Real.exp_neg, div_eq_mul_inv] using hdiv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_logarithmic_cell_nonsquarefree_power_bound
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ γ : ℝ, γ₀ ≤ γ → ∀ S : ℝ, 0 ≤ S →
      ∀ Y : ℝ, 0 ≤ Y →
      (((roughBand Y (Real.exp (L ^ (-S)) * Y) (Real.exp (γ * L))).filter
        (fun n => ¬ Squarefree n)).card : ℝ) ≤ L ^ (-Bsave) * Y := by
  filter_upwards [eventually_linear_exponential_profile_le_rpow hγ₀ hγ₀ 6 0 Bsave,
    eventually_ge_atTop (1 : ℝ)] with L hdecay hL
  intro γ hγ S hS Y hY
  have hmono : Real.exp (-γ * L) ≤ Real.exp (-γ₀ * L) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ ≤ 6 * Y * Real.exp (-γ * L) :=
      rough_logarithmic_cell_nonsquarefree_card_le hL hS hY
    _ ≤ 6 * Y * Real.exp (-γ₀ * L) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (6 * Real.exp (-γ₀ * L)) * Y := by ring
    _ ≤ L ^ (-Bsave) * Y := by
      apply mul_le_mul_of_nonneg_right _ hY
      simpa only [zero_mul, zero_add, add_zero] using hdecay
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_band_squarefree_count_error (A B z : ℝ) :
    |((roughBand A B z).card : ℝ) -
      (((roughBand A B z).filter Squarefree).card : ℝ)| =
        (((roughBand A B z).filter (fun n => ¬ Squarefree n)).card : ℝ) := by
  classical
  have hcard : (((roughBand A B z).filter Squarefree).card : ℝ) +
      (((roughBand A B z).filter (fun n => ¬ Squarefree n)).card : ℝ) =
        ((roughBand A B z).card : ℝ) := by
    exact_mod_cast (card_filter_add_card_filter_not (s := roughBand A B z) Squarefree)
  rw [← hcard, add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_logarithmic_cell_squarefree_count_error
    {γ₀ S : ℝ} (hγ₀ : 0 < γ₀) (hS : 0 ≤ S) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ γ : ℝ, γ₀ ≤ γ → ∀ Y : ℝ, 0 ≤ Y →
      |((roughBand Y (Real.exp (L ^ (-S)) * Y) (Real.exp (γ * L))).card : ℝ) -
        (((roughBand Y (Real.exp (L ^ (-S)) * Y) (Real.exp (γ * L))).filter
          Squarefree).card : ℝ)| ≤
        L ^ (-Bsave) * ((Real.exp (L ^ (-S)) * Y - Y) / L) := by
  filter_upwards [eventually_rough_logarithmic_cell_nonsquarefree_power_bound
    hγ₀ (Bsave + S + 1), eventually_gt_atTop (0 : ℝ)] with L hcount hL
  intro γ hγ Y hY
  rw [rough_band_squarefree_count_error]
  calc
    _ ≤ L ^ (-(Bsave + S + 1)) * Y := hcount γ hγ S hS Y hY
    _ = L ^ (-Bsave) * (L ^ (-S) * Y / L) := by
      rw [show -(Bsave + S + 1) = (-Bsave + -S) - 1 by ring,
        Real.rpow_sub hL, Real.rpow_add hL, Real.rpow_one]
      ring
    _ ≤ L ^ (-Bsave) * ((Real.exp (L ^ (-S)) * Y - Y) / L) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL.le _)
      apply div_le_div_of_nonneg_right _ hL.le
      have he := Real.add_one_le_exp (L ^ (-S))
      nlinarith
end Bounty
end
section
open Finset
namespace Bounty
section Full
variable {J : Type uJ} {K : Type uK} {N : ℕ} {P : Fin N → Type uP}
  [∀ g, DecidableEq (P g)] [∀ g, Fintype (P g)]
  (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)] {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Full
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_omission_bounds {s : ℝ} (hs : 0 < s)
    (ell : ℕ) (C₂ : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      (Real.exp (L ^ (1/5 : ℝ))) ^ (ell * (candidateSmallPIndices s L).card) <
        Real.exp (L ^ (3/10 : ℝ)) ∧
      L ^ C₂ < Real.exp (L ^ (3/10 : ℝ)) ∧
      (∀ j ∈ candidateSmallPIndices s L, ∀ p ∈ candidatePBand (s * L) j,
        (p : ℝ) ≤ Real.exp (L ^ (1/5 : ℝ))) ∧
      (∀ j ∈ candidateBigPIndices s L, ∀ p ∈ candidatePBand (s * L) j,
        Nat.Prime p ∧ Real.exp (L ^ (3/10 : ℝ)) < (p : ℝ)) ∧
      (∀ j ∈ candidatePIndices s L, ∀ p ∈ candidatePBand (s * L) j, Nat.Prime p) ∧
      Pairwise (fun i j : ℕ => Disjoint (candidatePBand (s * L) i)
        (candidatePBand (s * L) j)) := by
  obtain ⟨vs, Vs, _, _, hsmall⟩ := eventually_candidate_P_groups
    (α := (1/10 : ℝ)) (β := (1/5 : ℝ)) hs (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨vb, Vb, _, _, hbig⟩ := eventually_candidate_P_groups
    (α := (3/10 : ℝ)) (β := (2/5 : ℝ)) hs (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hsmall, hbig,
    eventually_small_omission_power_lt (show (1/5 : ℝ) < 3/10 by norm_num)
      ell (1 / (5 * Real.log 2)),
    eventually_log_times_rpow_lt (show (0 : ℝ) < 3/10 by norm_num) C₂,
    eventually_gt_atTop (0 : ℝ)] with L hsL hbL hpower hstep hL
  have hcard : ((candidateSmallPIndices s L).card : ℝ) ≤
      (1 / (5 * Real.log 2)) * Real.log L := by
    have hc := hsL.2.1
    change ((candidateSmallPIndices s L).card : ℝ) ≤ _ at hc
    rw [show 2 * ((1/5 : ℝ) - 1/10) / Real.log 2 = 1 / (5 * Real.log 2) by ring] at hc
    exact hc
  refine ⟨hpower _ hcard, ?_, ?_, ?_, ?_, hsL.2.2.1⟩
  · rw [Real.rpow_def_of_pos hL]
    apply Real.exp_lt_exp.mpr
    simpa only [Real.rpow_zero, mul_one, mul_comm] using hstep
  · intro j hj p hp
    exact ((hsL.2.2.2 j hj).2.2 p hp).2.2
  · intro j hj p hp
    exact ⟨((hbL.2.2.2 j hj).2.2 p hp).1, ((hbL.2.2.2 j hj).2.2 p hp).2.1⟩
  · intro j hj p hp
    rcases mem_union.mp hj with hj | hj
    · exact ((hsL.2.2.2 j hj).2.2 p hp).1
    · exact ((hbL.2.2.2 j hj).2.2 p hp).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_small_big_indices_disjoint {s : ℝ} (hs : 0 < s) :
    ∀ᶠ L : ℝ in atTop, Disjoint (candidateSmallPIndices s L) (candidateBigPIndices s L) := by
  obtain ⟨vb, Vb, hvb, _, hbig⟩ := eventually_candidate_P_groups
    (α := (3/10 : ℝ)) (β := (2/5 : ℝ)) hs (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hbig, eventually_candidate_omission_bounds hs 0 0,
    eventually_ge_atTop (1 : ℝ)] with L hb hL hOne
  apply disjoint_left.mpr
  intro j hjs hjb
  have hne : (candidatePBand (s * L) j).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    have hv := (hb.2.2.2 j hjb).1
    rw [he, sum_empty] at hv
    exact (not_le_of_gt hvb) hv
  obtain ⟨p, hp⟩ := hne
  have hsUpper := hL.2.2.1 j hjs p hp
  have hbLower := (hL.2.2.2.1 j hjb p hp).2
  have horder : Real.exp (L ^ (1/5 : ℝ)) ≤ Real.exp (L ^ (3/10 : ℝ)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hOne (by norm_num))
  exact (not_lt_of_ge (hsUpper.trans horder)) hbLower
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_promoting_event_eligible {P : Type*}
    (n : P → ℕ) (Δ D : ℤ) (t B : ℕ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s) (hp : e.2.1 ≠ ∅) :
    (unrestrictedResidueEligible n Δ D s.2.2).Nonempty := by
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hp
  exact ⟨(e.2.2.1 ⟨i, hi⟩).val, (e.2.2.1 ⟨i, hi⟩).property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_eligible_physical_congruence {P : Type*} {N : ℕ}
    (n : P → ℕ) (k : ℤ) (D : ℕ) (old : Fin N → UnrestrictedResidueParticle n) :
    (unrestrictedResidueEligible n (-(k * (D : ℤ))) D old).Nonempty ↔
      ∃ j : Fin N, ¬ n (old j).1 ∣ D ∧
        (old j).2 + (k : ZMod (n (old j).1)) * (D : ZMod (n (old j).1)) = 0 := by
  simp only [Finset.Nonempty, mem_unrestrictedResidueEligible, Int.cast_neg, Int.cast_mul,
    Int.cast_natCast, Int.natCast_dvd_natCast, eq_neg_iff_add_eq_zero]
  exact exists_congr fun _ => and_comm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sparse_average_sq_le {A : Type*} [Fintype A]
    (π : A → ℝ) (hπ : ∀ a, 0 ≤ π a) (bad : A → Prop)
    (F : A → ℂ) (hzero : ∀ a, ¬ bad a → F a = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmass : (∑ a, if bad a then π a else 0) ≤ δ) :
    ‖∑ a, (π a : ℂ) * F a‖ ^ 2 ≤ δ * ∑ a, π a * ‖F a‖ ^ 2 := by
  let q : A → ℝ := fun a => if bad a then π a else 0
  have hq : ∀ a, 0 ≤ q a := by
    intro a
    dsimp only [q]
    split_ifs
    · exact hπ a
    · exact le_rfl
  have he : (∑ a, (π a : ℂ) * F a) = ∑ a, (q a : ℂ) * F a := by
    apply sum_congr rfl
    intro a _
    by_cases ha : bad a
    · simp only [q, if_pos ha]
    · simp only [q, if_neg ha, hzero a ha, mul_zero]
  rw [he]
  apply (finite_weighted_sum_cauchy univ q (fun a _ => hq a) F).trans
  apply mul_le_mul hmass _ _ hδ
  · apply sum_le_sum
    intro a _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp only [q]
    split_ifs
    · exact le_rfl
    · exact hπ a
  · exact sum_nonneg fun a _ => mul_nonneg (hq a) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sparse_average_energy_le {A X : Type*} [Fintype A] [Fintype X]
    (π : A → ℝ) (hπ : ∀ a, 0 ≤ π a) (hπmass : ∑ a, π a ≤ 1)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : A → X → Prop) (F : A → X → ℂ)
    (hzero : ∀ a x, ¬ bad a x → F a x = 0)
    {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hmass : ∀ x, (∑ a, if bad a x then π a else 0) ≤ δ)
    (f : X → ℂ) (hF : ∀ a, finiteWeightedEnergy w (F a) ≤ K * finiteWeightedEnergy w f) :
    finiteWeightedEnergy w (fun x => ∑ a, (π a : ℂ) * F a x) ≤
      δ * K * finiteWeightedEnergy w f := by
  have hE : 0 ≤ finiteWeightedEnergy w f :=
    sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  calc
    _ ≤ ∑ x, w x * (δ * ∑ a, π a * ‖F a x‖ ^ 2) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (finite_sparse_average_sq_le π hπ (fun a => bad a x) (fun a => F a x)
          (fun a => hzero a x) hδ (hmass x)) (hw x)
    _ = δ * ∑ a, π a * finiteWeightedEnergy w (F a) := by
      simp only [finiteWeightedEnergy, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ δ * ∑ a, π a * (K * finiteWeightedEnergy w f) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hF a) (hπ a)) hδ
    _ = δ * ((∑ a, π a) * (K * finiteWeightedEnergy w f)) := by rw [sum_mul]
    _ ≤ δ * (1 * (K * finiteWeightedEnergy w f)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hπmass (mul_nonneg hK hE)) hδ
    _ = _ := by ring
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable
  {P : Type*}
  [sharedInstance1 : Fintype P]
  (n : P → ℕ)
  [sharedInstance3 : ∀ p, NeZero (n p)]
  (μ : P → ℝ)
  (Δ D : ℤ)
  (ρ : ℝ)
  {V : ℝ}
  (hV : V ≠ 0)
  (t Bsrc Btgt : ℕ)
  (w : Finset (Fin t) → Finset (Fin t) → ℂ)
  (F H : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
  (hF : ∀ source, OrderedTupleSymmetric (F source))
  (hH : ∀ target, OrderedTupleSymmetric (H target))
include P sharedInstance1 n sharedInstance3 μ Δ D ρ V hV t Bsrc Btgt w F H hF hH
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_weighted_bounded_action_pairing_reverse  :
    (∑ N ∈ range (Bsrc + 1),
      unrestrictedWeightedActionLevelPairing n μ Δ D ρ V t N Btgt w F H) =
    ∑ M ∈ range (Btgt + 1),
      unrestrictedWeightedActionLevelPairing n μ (-Δ) D ρ V t M Bsrc
        (fun S T => ((V ^ T.card / V ^ S.card : ℝ) : ℂ) * w T S) H F := by
  simp_rw [unrestricted_weighted_action_level_pairing_slots]
  rw [unrestricted_three_sum_rotate, unrestricted_three_sum_rotate]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro T hT
  conv_lhs => rw [← mul_sum]
  conv_rhs => rw [← mul_sum]
  have hc : (((V ^ S.card / V ^ T.card : ℝ) : ℂ) * w S T) *
      ((1 / V ^ S.card : ℝ) : ℂ) = w S T * ((1 / V ^ T.card : ℝ) : ℂ) := by
    have hr : ((V ^ S.card / V ^ T.card : ℝ) : ℂ) *
        ((1 / V ^ S.card : ℝ) : ℂ) = ((1 / V ^ T.card : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    calc
      _ = w S T * (((V ^ S.card / V ^ T.card : ℝ) : ℂ) *
          ((1 / V ^ S.card : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hr]
  conv_rhs => rw [hc]
  apply congrArg (fun z : ℂ => (w S T * ((1 / V ^ T.card : ℝ) : ℂ)) * z)
  have hr := unrestricted_fixed_slot_bounded_reverse n μ Δ D t Bsrc Btgt S T
    (unrestrictedDampedPair n ρ F H)
    (unrestricted_damped_pair_source_symmetric n ρ F H hF)
    (unrestricted_damped_pair_target_symmetric n ρ F H hH)
  refine hr.trans ?_
  apply sum_congr rfl
  intro M hM
  apply congrArg (unrestrictedFixedSlotPairing n μ (-Δ) D t M T S)
  funext target source Y X
  split_ifs
  · unfold unrestrictedDampedPair
    push_cast
    ring
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_masked_pairing_reverse  :
    (∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t Bsrc,
      (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
        F s.1 (boundedOrderedTupleToFinite s.2) *
        unrestrictedResidueEdgeAction n Δ D s.1 s.2.2 μ ρ V Btgt
          (fun S T _ _ => w S T) H) =
    ∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t Btgt,
      (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
        unrestrictedResidueEdgeAction n (-Δ) D s.1 s.2.2 μ ρ V Bsrc
          (fun S T _ _ => ((V ^ T.card / V ^ S.card : ℝ) : ℂ) * w T S) F *
        H s.1 (boundedOrderedTupleToFinite s.2) := by
  let A (source : Fin t → P) (q : FiniteOrderedTuple (UnrestrictedResidueParticle n)) : ℂ :=
    unrestrictedResidueEdgeAction n Δ D source q.2 μ ρ V Btgt (fun S T _ _ => w S T) H
  let R (source : Fin t → P) (q : FiniteOrderedTuple (UnrestrictedResidueParticle n)) : ℂ :=
    unrestrictedResidueEdgeAction n (-Δ) D source q.2 μ ρ V Bsrc
      (fun S T _ _ => ((V ^ T.card / V ^ S.card : ℝ) : ℂ) * w T S) F
  have hl := bounded_ordered_pairing_levels μ (unrestrictedResidueWeight μ) t Bsrc F A
  have hr := bounded_ordered_pairing_levels μ (unrestrictedResidueWeight μ) t Btgt H R
  calc
    _ = ∑ N ∈ range (Bsrc + 1),
        unrestrictedWeightedActionLevelPairing n μ Δ D ρ V t N Btgt w F H := hl
    _ = ∑ M ∈ range (Btgt + 1),
        unrestrictedWeightedActionLevelPairing n μ (-Δ) D ρ V t M Bsrc
          (fun S T => ((V ^ T.card / V ^ S.card : ℝ) : ℂ) * w T S) H F :=
      unrestricted_weighted_bounded_action_pairing_reverse n μ Δ D ρ hV t Bsrc Btgt w F H hF hH
    _ = ∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t Btgt,
        (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
          H s.1 (boundedOrderedTupleToFinite s.2) * R s.1 (boundedOrderedTupleToFinite s.2) := hr.symm
    _ = _ := by
      apply sum_congr rfl
      intro s hs
      change (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
          H s.1 (boundedOrderedTupleToFinite s.2) * R s.1 (boundedOrderedTupleToFinite s.2) =
        (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
          R s.1 (boundedOrderedTupleToFinite s.2) * H s.1 (boundedOrderedTupleToFinite s.2)
      ring
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedSlotOperator {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ)
    (w : Finset (Fin t) → Finset (Fin t) → ℂ) :=
  unrestrictedBoundedOperator n Δ D μ ρ V t B (fun _ S T _ _ => w S T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_slot_operator_symmetric {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ)
    (ρ V : ℝ) (t B : ℕ) (w : Finset (Fin t) → Finset (Fin t) → ℂ)
    (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ)
    (hf : BoundedOrderedSymmetric f) :
    BoundedOrderedSymmetric (unrestrictedSlotOperator n Δ D μ ρ V t B w f) := by
  intro active N old τ
  unfold unrestrictedSlotOperator unrestrictedBoundedOperator unrestrictedBoundedAction
    unrestrictedResidueEdgeAction
  dsimp only
  rw [unrestricted_residue_eligible_perm]
  apply unrestricted_edge_action_perm
  · intros; rfl
  · exact (boundedOrderedZeroExtension_symmetric_iff f).mpr hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_slot_operator_pairing_reverse {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ) (ρ : ℝ)
    {V : ℝ} (hV : V ≠ 0) (t B : ℕ)
    (w : Finset (Fin t) → Finset (Fin t) → ℂ)
    (f g : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ)
    (hf : BoundedOrderedSymmetric f) (hg : BoundedOrderedSymmetric g) :
    (∑ s, (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) * f s *
      unrestrictedSlotOperator n Δ D μ ρ V t B w g s) =
    ∑ s, (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
      unrestrictedSlotOperator n (-Δ) D μ ρ V t B
        (fun S T => ((V ^ T.card / V ^ S.card : ℝ) : ℂ) * w T S) f s * g s := by
  have h := unrestricted_bounded_masked_pairing_reverse n μ Δ D ρ hV t B B w
    (boundedOrderedZeroExtension f) (boundedOrderedZeroExtension g)
    ((boundedOrderedZeroExtension_symmetric_iff f).mpr hf)
    ((boundedOrderedZeroExtension_symmetric_iff g).mpr hg)
  simpa only [boundedOrderedZeroExtension_apply, unrestrictedSlotOperator,
    unrestrictedBoundedOperator, unrestrictedBoundedAction] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_condition_weighted_sum
    {G E : Type*} [Fintype G] [DecidableEq G] [Fintype E]
    {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (q : ℝ) (r : PhysicalResidues P) (d : PhysicalSharedLists P J)
    (a : E → ℂ) (f : E → PhysicalMarkLists P J ell → ℂ) :
    physicalSmallCondition V q r d (fun L => ∑ e, a e * f e L) =
      ∑ e, a e * physicalSmallCondition V q r d (f e) := by
  simp only [physical_small_condition_eq_vertex_sum, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro L _
  by_cases h : physicalSharedPrefix L = d
  · simp only [if_pos h, mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  · simp only [if_neg h, mul_zero, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_bilinear_events_with_prefix
    {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (q ζ : ℝ) (k : ℤ) (r : PhysicalResidues P)
    (aux : PhysicalAuxLabels P (fun _ => (∅ : Finset (Fin J))))
    (κ : PhysicalSharedLists P J → ℂ)
    (E : PhysicalSharedLists P J → Type*) [∀ d, Fintype (E d)]
    (a : ∀ d, PhysicalResidues P → E d → ℂ)
    (f : PhysicalMarkLists P J ell → ℂ)
    (g : ∀ d, E d → PhysicalResidues P → PhysicalMarkLists P J ell → ℂ) :
    let tr := fun d : PhysicalSharedLists P J =>
      physicalTranslateResidues r (k * (physicalSharedProduct d : ℕ))
    (∑ L, ∑ R, (physicalStateMass V J ell : ℂ) * (starRingEnd ℂ) (f L) *
      physicalBarePatternScalar V (fun _ => (∅ : Finset (Fin J))) ζ
        (fun L _ _ => κ (physicalSharedPrefix L)) aux L R *
      ((physicalResidueVertexWeight L (Real.sqrt q) r *
        physicalResidueVertexWeight R (Real.sqrt q) (tr (physicalSharedPrefix L)) : ℝ) : ℂ) *
      (∑ e : E (physicalSharedPrefix L),
        a (physicalSharedPrefix L) (tr (physicalSharedPrefix L)) e *
          g (physicalSharedPrefix L) e (tr (physicalSharedPrefix L)) R)) =
    ∑ d, (starRingEnd ℂ) (physicalSmallCondition V q r d f) *
      (κ d * physicalPhase ζ (physicalSharedProduct d)) *
      (∑ e : E d, a d (tr d) e * physicalSmallCondition V q (tr d) d (g d e (tr d))) := by
  intro tr
  rw [physical_small_bilinear_factorization_with_prefix V hV q ζ k r aux κ f
    (fun d s R => ∑ e : E d, a d s e * g d e s R)]
  apply sum_congr rfl
  intro d _
  rw [physical_small_condition_weighted_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_condition_full_active_average
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {J ell : ℕ}
    (Vs : S → ℝ) (q : ℝ) (r : PhysicalResidues Ps) (d : PhysicalSharedLists Ps J)
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z M B → PhysicalMarkLists Ps J ell → ℂ)
    (x : ProductBoundedOrderedState P Z M B) :
    physicalSmallCondition Vs q r d (fun L => fullActiveAverage (fun y => f y L) x) =
      fullActiveAverage (fun y => physicalSmallCondition Vs q r d (f y)) x := by
  unfold fullActiveAverage
  exact physical_small_condition_weighted_sum Vs q r d
    (fun τ => (fullActivePermutationWeight M τ : ℂ))
    (fun τ => f (fullActivePermutation τ x))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def smallSourcePrimeOmissions {S : Type*} {P : S → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell)
    (A : GroupedOmissionSubsets S (PhysicalSlots J ell) ell) :
    PrimeOmissionChoices (physicalGroupMarks labels) ell :=
  fun g => ⟨(A g).val.map (physicalGroupMarkEmbedding labels g),
    mem_powersetCard.mpr ⟨map_subset_map.mpr (mem_powersetCard.mp (A g).property).1,
      by simpa only [card_map] using (mem_powersetCard.mp (A g).property).2⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_source_prime_omissions_injective {S : Type*}
    {P : S → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell) :
    Function.Injective (smallSourcePrimeOmissions labels) := by
  intro A B h
  funext g
  apply Subtype.ext
  apply map_injective (physicalGroupMarkEmbedding labels g)
  exact congrArg Subtype.val (congrFun h g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def smallSourcePermutationDilation {S : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell)
    (D_B : ℕ) (σ : S → Equiv.Perm (PhysicalSlots J ell)) : ℕ :=
  D_B * ∏ g, ∏ j : Fin J, (labels g (σ g (Sum.inl j))).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_source_permutation_dilation_eq {S : Type*} [Fintype S]
    {P : S → Finset ℕ} {J ell : ℕ} (labels : PhysicalMarkLists P J ell)
    (D_B : ℕ) (σ : S → Equiv.Perm (PhysicalSlots J ell)) :
    smallSourcePermutationDilation labels D_B σ =
      primeOmissionDilation (physicalGroupMarks labels) ell D_B
        (smallSourcePrimeOmissions labels
          (groupedPermutedOmissions (physicalOmissionSlots J ell)
            (physical_omission_slots_card J ell) σ)) := by
  unfold smallSourcePermutationDilation primeOmissionDilation primeRetainedProduct
  congr 1
  apply prod_congr rfl
  intro g _
  have he : (smallSourcePrimeOmissions labels
      (groupedPermutedOmissions (physicalOmissionSlots J ell)
        (physical_omission_slots_card J ell) σ) g).val =
      physicalLastMarks (physicalPermuteLabels σ labels) g := by
    simp only [smallSourcePrimeOmissions, groupedPermutedOmissions, permutedOmissionSubset,
      physicalOmissionSlots, physicalLastMarks, map_map]
    congr 1
  rw [he, ← physical_group_marks_permute σ labels g, physical_group_marks_sdiff_last]
  simp only [physicalFirstMarks, prod_map, Function.Embedding.trans_apply,
    Function.Embedding.inl_apply, physicalGroupMarkEmbedding, physicalPermuteLabels]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_source_permutation_eligible_fraction_le {S Particle : Type*}
    [Fintype S] {P : S → Finset ℕ} {J ell : ℕ}
    (labels : PhysicalMarkLists P J ell)
    (hP : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (D_B : ℕ) (pending : Finset Particle) (p : Particle → ℕ)
    (hp : ∀ z, (p z).Prime) (r : ∀ z, ZMod (p z)) (k : ℤ)
    (hk : ∀ z ∈ pending, ¬ (p z : ℤ) ∣ k)
    (hlt : ∀ z ∈ pending, ∀ A : PrimeOmissionChoices (physicalGroupMarks labels) ell,
      primeOmissionProduct (physicalGroupMarks labels) ell A < p z) :
    letI : DecidableEq S := Classical.decEq _
    letI : DecidableEq (PhysicalSlots J ell) := Classical.decEq _
    ((univ.filter (fun σ : S → Equiv.Perm (PhysicalSlots J ell) =>
        ∃ z ∈ pending, ¬ p z ∣ smallSourcePermutationDilation labels D_B σ ∧
          r z + (k : ZMod (p z)) * (smallSourcePermutationDilation labels D_B σ : ZMod (p z)) = 0)).card : ℝ) /
        (Fintype.card (S → Equiv.Perm (PhysicalSlots J ell)) : ℝ) ≤
      (pending.card : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ) := by
  let _ : DecidableEq S := Classical.decEq _
  let _ : DecidableEq (PhysicalSlots J ell) := Classical.decEq _
  let U := fun A : GroupedOmissionSubsets S (PhysicalSlots J ell) ell =>
    primeOmissionProduct (physicalGroupMarks labels) ell (smallSourcePrimeOmissions labels A)
  let D := fun A : GroupedOmissionSubsets S (PhysicalSlots J ell) ell =>
    primeOmissionDilation (physicalGroupMarks labels) ell D_B (smallSourcePrimeOmissions labels A)
  let bad := rareOmissionChoices univ pending
    (fun z A => ¬ p z ∣ D A ∧ r z + (k : ZMod (p z)) * (D A : ZMod (p z)) = 0)
  have hU : Function.Injective U :=
    (prime_omission_product_injective (physicalGroupMarks labels) ell
      (fun g q hq => hP g q (physical_group_marks_subset labels g hq))
      (fun g h hne => (hdis hne).mono (physical_group_marks_subset labels g)
        (physical_group_marks_subset labels h))).comp (small_source_prime_omissions_injective labels)
  have hbad : bad.card ≤ pending.card :=
    modular_eligible_omission_card_le univ pending U hU p hp (fun _ => D)
      (fun _ => D_B * primeFullProduct (physicalGroupMarks labels))
      (fun _ A => prime_omission_mul_dilation_eq (physicalGroupMarks labels) ell D_B
        (smallSourcePrimeOmissions labels A)) r k hk
      (fun z hz A => hlt z hz (smallSourcePrimeOmissions labels A))
  have hevent (σ : S → Equiv.Perm (PhysicalSlots J ell)) :
      groupedPermutedOmissions (physicalOmissionSlots J ell) (physical_omission_slots_card J ell) σ ∈ bad ↔
      ∃ z ∈ pending, ¬ p z ∣ smallSourcePermutationDilation labels D_B σ ∧
        r z + (k : ZMod (p z)) * (smallSourcePermutationDilation labels D_B σ : ZMod (p z)) = 0 := by
    simp only [bad, rareOmissionChoices, mem_filter, mem_univ, true_and, D,
      ← small_source_permutation_dilation_eq]
  have h := grouped_uniform_bad_omission_fraction_le (physicalOmissionSlots J ell)
    (physical_omission_slots_card J ell) bad pending.card hbad
  have hslots : Fintype.card (PhysicalSlots J ell) = J + ell := by
    simp only [PhysicalSlots, Fintype.card_sum, Fintype.card_fin]
  rw [hslots] at h
  simpa only [hevent] using h
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_compose_append {I : Type*} [DecidableEq I]
    {X : I → Type*} (A : ∀ i, (X i → ℂ) → X i → ℂ) (is js : List I)
    (f : (∀ i, X i) → ℂ) :
    finiteCoordinateCompose A (is ++ js) f =
      finiteCoordinateCompose A is (finiteCoordinateCompose A js f) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, finiteCoordinateCompose, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_bilinear_split {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ) (i : I)
    (f g : (∀ i, X i) → ℂ) :
    (∑ x, (finiteProductWeight μ x : ℂ) * f x * g x) =
      ∑ z : (∀ j : {j : I // j ≠ i}, X j.val),
        ((∏ j, μ j.val (z j) : ℝ) : ℂ) *
          ∑ y : X i, (μ i y : ℂ) * f ((Equiv.piSplitAt i X).symm (y, z)) *
            g ((Equiv.piSplitAt i X).symm (y, z)) := by
  let E := Equiv.piSplitAt i X
  rw [← E.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro z hz
  rw [mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [finite_product_weight_split μ i]
  have hE := E.apply_symm_apply (y, z)
  have hfirst : E.symm (y, z) i = y := congrArg Prod.fst hE
  have hrest : (fun j : {j : I // j ≠ i} => E.symm (y, z) j.val) = z :=
    congrArg Prod.snd hE
  have hprod : (∏ j : {j : I // j ≠ i}, μ j.val (E.symm (y, z) j.val)) =
      ∏ j, μ j.val (z j) := congrArg (fun q => ∏ j, μ j.val (q j)) hrest
  rw [hfirst, hprod, Complex.ofReal_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_pi_slice_symmetric {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ} (i : G)
    (f : ProductBoundedOrderedState P Z t B → ℂ) (hf : ProductMemorySymmetric f)
    (z : ∀ j : {j : G // j ≠ i}, BoundedOrderedState (P j.val) (Z j.val) (t j.val) B) :
    BoundedOrderedSymmetric (fun y => f ((Equiv.piSplitAt i
      (fun j => BoundedOrderedState (P j) (Z j) (t j) B)).symm (y, z))) := by
  intro active N q τ
  let E := Equiv.piSplitAt i (fun j => BoundedOrderedState (P j) (Z j) (t j) B)
  let x := E.symm ((active, ⟨N, q⟩), z)
  have hx : x i = (active, ⟨N, q⟩) := congrArg Prod.fst (E.apply_symm_apply _)
  have hp : BoundedMemoryPermutationRelation (x i) (active, ⟨N, q ∘ τ⟩) := by
    rw [hx]
    exact ⟨τ, rfl⟩
  have h := (product_memory_symmetric_iff_coordinate f).mp hf i x _ hp
  have he : Function.update x i (active, ⟨N, q ∘ τ⟩) =
      E.symm ((active, ⟨N, q ∘ τ⟩), z) := by
    rw [← finite_split_replace_eq_update]
    simp only [x, E, Equiv.apply_symm_apply]
  rw [he] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_coordinate_pairing {G : Type*} [Fintype G] [dG : DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {t : G → ℕ} {B : ℕ} (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ) (i : G)
    (A R : (BoundedOrderedState (P i) (Z i) (t i) B → ℂ) →
      BoundedOrderedState (P i) (Z i) (t i) B → ℂ)
    (hpair : ∀ f g, BoundedOrderedSymmetric f → BoundedOrderedSymmetric g →
      (∑ x, (boundedOrderedStateWeight (μ i) (ν i) x : ℂ) * f x * A g x) =
        ∑ x, (boundedOrderedStateWeight (μ i) (ν i) x : ℂ) * R f x * g x)
    (f g : ProductBoundedOrderedState P Z t B → ℂ)
    (hf : ProductMemorySymmetric f) (hg : ProductMemorySymmetric g) :
    (∑ x, (productMemoryWeight μ ν x : ℂ) * f x * finiteCoordinateLift i A g x) =
      ∑ x, (productMemoryWeight μ ν x : ℂ) * finiteCoordinateLift i R f x * g x := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  change (∑ x, (finiteProductWeight (fun j => boundedOrderedStateWeight (μ j) (ν j)) x : ℂ) *
    f x * finiteCoordinateLift i A g x) =
      ∑ x, (finiteProductWeight (fun j => boundedOrderedStateWeight (μ j) (ν j)) x : ℂ) *
        finiteCoordinateLift i R f x * g x
  rw [finite_product_bilinear_split (fun j => boundedOrderedStateWeight (μ j) (ν j)) i,
    finite_product_bilinear_split (fun j => boundedOrderedStateWeight (μ j) (ν j)) i]
  apply sum_congr rfl
  intro z hz
  congr 1
  simp only [finite_coordinate_lift_split]
  have hp := hpair _ _ (product_memory_pi_slice_symmetric i f hf z)
    (product_memory_pi_slice_symmetric i g hg z)
  refine Eq.trans ?_ (Eq.trans hp ?_)
  all_goals
    apply sum_congr
    · exact congrArg (fun inst : Fintype _ => @Finset.univ _ inst) (Subsingleton.elim _ _)
    · intro x hx; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_compose_pairing_reverse {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {t : G → ℕ} {B : ℕ} (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (A R : ∀ i, (BoundedOrderedState (P i) (Z i) (t i) B → ℂ) →
      BoundedOrderedState (P i) (Z i) (t i) B → ℂ)
    (hA : ∀ i f, BoundedOrderedSymmetric f → BoundedOrderedSymmetric (A i f))
    (hR : ∀ i f, BoundedOrderedSymmetric f → BoundedOrderedSymmetric (R i f))
    (hpair : ∀ i f g, BoundedOrderedSymmetric f → BoundedOrderedSymmetric g →
      (∑ x, (boundedOrderedStateWeight (μ i) (ν i) x : ℂ) * f x * A i g x) =
        ∑ x, (boundedOrderedStateWeight (μ i) (ν i) x : ℂ) * R i f x * g x)
    (is : List G) (f g : ProductBoundedOrderedState P Z t B → ℂ)
    (hf : ProductMemorySymmetric f) (hg : ProductMemorySymmetric g) :
    (∑ x, (productMemoryWeight μ ν x : ℂ) * f x * finiteCoordinateCompose A is g x) =
      ∑ x, (productMemoryWeight μ ν x : ℂ) * finiteCoordinateCompose R is.reverse f x * g x := by
  induction is generalizing f with
  | nil => rfl
  | cons i is ih =>
    change (∑ x, (productMemoryWeight μ ν x : ℂ) * f x *
      finiteCoordinateLift i (A i) (finiteCoordinateCompose A is g) x) = _
    rw [product_memory_coordinate_pairing μ ν i (A i) (R i) (hpair i) f
      (finiteCoordinateCompose A is g) hf (product_memory_compose_symmetric A hA is g hg)]
    have hf' : ProductMemorySymmetric (finiteCoordinateLift i (R i) f) :=
      product_memory_compose_symmetric R hR [i] f hf
    rw [ih _ hf']
    simp only [List.reverse_cons, finite_coordinate_compose_append, finiteCoordinateCompose]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_local_event_compose_reverse {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)]
    (E : ∀ i, X i → Type*) [∀ i x, Fintype (E i x)]
    (weight : ∀ i x, E i x → ℝ) (target : ∀ i x, E i x → X i)
    (is : List I) (his : is.Nodup) (f : (∀ i, X i) → ℂ) :
    finiteCoordinateCompose (finiteLocalEventAction E weight target) is.reverse f =
      finiteCoordinateCompose (finiteLocalEventAction E weight target) is f := by
  have hf : f = fun z => ∑ y : (∀ i, X i),
      f y * ∏ i, (if z i = y i then (1 : ℂ) else 0) :=
    funext (finite_product_delta_expansion f)
  rw [hf]
  funext x
  simp only [finite_local_event_compose_sum, finite_local_event_compose_const_mul]
  apply sum_congr rfl
  intro y hy
  rw [finite_local_event_compose_prod E weight target is.reverse (List.nodup_reverse.mpr his)
      (fun i a => if a = y i then (1 : ℂ) else 0) x,
    finite_local_event_compose_prod E weight target is his
      (fun i a => if a = y i then (1 : ℂ) else 0) x]
  simp only [List.mem_reverse]
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPrimeGroups {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (groups : Finset G) : Finset (PhysicalPrime P) :=
  univ.filter (fun a => a.1 ∈ groups)
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {P : G → Finset ℕ}
include G sharedInstance1 sharedInstance2 P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_groups_prod  (groups : Finset G) (f : PhysicalPrime P → ℝ) :
    (∏ a ∈ physicalPrimeGroups P groups, f a) = ∏ g ∈ groups, ∏ p : ↥(P g), f ⟨g, p⟩ := by
  classical
  simp only [physicalPrimeGroups, prod_filter]
  rw [Fintype.prod_sigma]
  calc
    _ = ∏ g, if g ∈ groups then ∏ p : ↥(P g), f ⟨g, p⟩ else 1 := by
      apply prod_congr rfl
      intro g hg
      by_cases h : g ∈ groups <;> simp [h]
    _ = _ := by rw [← prod_filter]; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_groups_split  (groups : Finset G) (f : PhysicalPrime P → ℝ) :
    (∏ a : PhysicalPrime P, f a) =
      (∏ a ∈ physicalPrimeGroups P groups, f a) *
      (∏ a ∈ physicalPrimeGroups P groupsᶜ, f a) := by
  classical
  rw [physical_prime_groups_prod, physical_prime_groups_prod, Fintype.prod_sigma]
  exact (prod_mul_prod_compl groups _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_group_run_weights  {J ell : ℕ} (groups : Finset G) (V : G → ℝ)
    (L : ℕ → PhysicalMarkLists P J ell) (C : ℕ → G → Finset (Fin J)) (n : ℕ)
    (hnew : ∀ j < n, ∀ g ∈ groups,
      (physicalGroupMarks (L (j + 1)) g \ physicalGroupMarks (L j) g).card =
        ell + (C j g).card) :
    (∏ a ∈ physicalPrimeGroups P groups,
      (V a.1)⁻¹ ^ ghostPhaseRunCount (fun j => decide (a ∈ physicalMarkedPrimes (L j))) n) =
      ∏ g ∈ groups, (1 / V g) ^ ((J + ell) + ∑ j ∈ range n, (ell + (C j g).card)) := by
  classical
  rw [physical_prime_groups_prod]
  apply prod_congr rfl
  intro g hg
  simp only [physical_phase_run_count]
  rw [show (∏ p : ↥(P g), (V g)⁻¹ ^ activeRunCount (fun j => physicalGroupMarks (L j) g) n p.val) =
    ∏ p ∈ P g, (V g)⁻¹ ^ activeRunCount (fun j => physicalGroupMarks (L j) g) n p from
      prod_coe_sort (P g) (fun p => (V g)⁻¹ ^ activeRunCount (fun j => physicalGroupMarks (L j) g) n p)]
  simp only [← one_div]
  rw [prod_pow_eq_pow_sum, physical_group_run_count L C n g (fun j hj => hnew j hj g hg)]
end
end Bounty
end
section
open scoped Classical
namespace Bounty
section Groups
variable {G : Type*} (small : G → Prop) (P : G → Finset ℕ) (J ell : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMarkGroupSplit :
    PhysicalMarkLists P J ell ≃
      PhysicalMarkLists (fun g : {g // small g} => P g.val) J ell ×
      PhysicalMarkLists (fun g : {g // ¬small g} => P g.val) J ell :=
  Equiv.piEquivPiSubtypeProd small (fun g => PhysicalSlots J ell ↪ ↥(P g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAuxGroupSplit (C : G → Finset (Fin J)) :
    PhysicalAuxLabels P C ≃
      PhysicalAuxLabels (fun g : {g // small g} => P g.val) (fun g => C g.val) ×
      PhysicalAuxLabels (fun g : {g // ¬small g} => P g.val) (fun g => C g.val) :=
  Equiv.piEquivPiSubtypeProd small (fun g => ↥(C g) → ↥(P g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPermutationGroupSplit :
    PhysicalPermutations G J ell ≃
      PhysicalPermutations {g // small g} J ell × PhysicalPermutations {g // ¬small g} J ell :=
  Equiv.piEquivPiSubtypeProd small (fun _ => Equiv.Perm (PhysicalSlots J ell))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_group_merge_restrict (L : PhysicalMarkLists P J ell) :
    (physicalMarkGroupSplit small P J ell).symm ((fun g => L g.val), (fun g => L g.val)) = L :=
  (physicalMarkGroupSplit small P J ell).symm_apply_apply L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_aux_group_merge_restrict (C : G → Finset (Fin J)) (a : PhysicalAuxLabels P C) :
    (physicalAuxGroupSplit small P J C).symm ((fun g => a g.val), (fun g => a g.val)) = a :=
  (physicalAuxGroupSplit small P J C).symm_apply_apply a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_permute_group_restrict (σ : PhysicalPermutations G J ell)
    (L : PhysicalMarkLists P J ell) :
    (fun g : {g // small g} => physicalPermuteLabels σ L g.val) =
      physicalPermuteLabels (fun g : {g // small g} => σ g.val) (fun g => L g.val) := rfl
end Groups
section Cardinal
variable {G : Type*} [Fintype G] (small : G → Prop) (J ell : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_permutation_group_card :
    Fintype.card (PhysicalPermutations G J ell) =
      Fintype.card (PhysicalPermutations {g // small g} J ell) *
        Fintype.card (PhysicalPermutations {g // ¬small g} J ell) := by
  rw [Fintype.card_congr (physicalPermutationGroupSplit small J ell), Fintype.card_prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_permutation_group_normalization :
    (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ *
      (Fintype.card (PhysicalPermutations G J ell) : ℂ)⁻¹ =
      ((Fintype.card (PhysicalPermutations {g // small g} J ell) : ℂ)⁻¹ *
        (Fintype.card (PhysicalPermutations {g // small g} J ell) : ℂ)⁻¹) *
      ((Fintype.card (PhysicalPermutations {g // ¬small g} J ell) : ℂ)⁻¹ *
        (Fintype.card (PhysicalPermutations {g // ¬small g} J ell) : ℂ)⁻¹) := by
  rw [physical_permutation_group_card small J ell, Nat.cast_mul, mul_inv_rev]
  ring
end Cardinal
end Bounty
end
section
namespace Bounty
section Reindex
variable {G H : Type*} (e : G ≃ H) (P : G → Finset ℕ) (J ell : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMarkGroupReindex : PhysicalMarkLists P J ell ≃
    PhysicalMarkLists (fun h => P (e.symm h)) J ell :=
  Equiv.piCongrLeft' (fun g => PhysicalSlots J ell ↪ ↥(P g)) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalAuxGroupReindex (C : G → Finset (Fin J)) : PhysicalAuxLabels P C ≃
    PhysicalAuxLabels (fun h => P (e.symm h)) (fun h => C (e.symm h)) :=
  Equiv.piCongrLeft' (fun g => ↥(C g) → ↥(P g)) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalPermutationGroupReindex : PhysicalPermutations G J ell ≃ PhysicalPermutations H J ell :=
  Equiv.piCongrLeft' (fun _ => Equiv.Perm (PhysicalSlots J ell)) e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_permute_group_reindex (σ : PhysicalPermutations G J ell)
    (L : PhysicalMarkLists P J ell) :
    physicalMarkGroupReindex e P J ell (physicalPermuteLabels σ L) =
      physicalPermuteLabels (physicalPermutationGroupReindex e J ell σ)
        (physicalMarkGroupReindex e P J ell L) := rfl
end Reindex
end Bounty
end
section
namespace Complex
end Complex
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Differentiable.comp_ofReal {e : ℂ → ℂ} (h : Differentiable ℂ e) :
    Differentiable ℝ (fun x : ℝ ↦ e x) :=
  fun _ ↦ h.differentiableAt.comp_ofReal
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Differentiable.ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) :=
  fun _ ↦ hf.differentiableAt.ofReal_comp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]
end
section
open Filter Real
end
section
namespace Function
variable {α : Type*} [Zero α]
end Function
end
section
open scoped Complex ComplexConjugate
end
section
open Complex Set Topology
open scoped Interval
variable {z w : ℂ} {c : ℝ}
namespace Rectangle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma symm : Rectangle z w = Rectangle w z := by
  simp [Rectangle, uIcc_comm]
end Rectangle
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def RectangleBorder (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rectangleBorder_disjoint_singleton {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (RectangleBorder z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [RectangleBorder, Set.mem_union, not_or]
  exact ⟨⟨⟨fun hc ↦ h.2.2.1 hc.2, fun hc ↦ h.1 hc.1⟩, fun hc ↦ h.2.2.2 hc.2⟩,
    fun hc ↦ h.2.1 hc.1⟩
end
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by exact (RCLike.ofRealCLM (K := 𝕜)).continuous.comp_aestronglyMeasurable aestronglyMeasurable_B1) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end
section
open Filter Asymptotics
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def buchstabDepthDensity : ℕ → ℝ → ℝ → ℝ
  | 0, _, w => 1/w
  | n+1, γ, w => 1/w + ∫ α in γ..max γ (w/2), buchstabDepthDensity n α (w-α)/α
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_density_step_eq {γ w : ℝ} (hγ : 0 < γ) (n : ℕ)
    (hw : w ≤ ((n : ℝ)+2)*γ) :
    buchstabDepthDensity (n+1) γ w = buchstabDepthDensity n γ w := by
  induction n generalizing γ w with
  | zero =>
    have hhalf : w/2 ≤ γ := by norm_num at hw; linarith
    simp only [buchstabDepthDensity, max_eq_left hhalf, intervalIntegral.integral_same, add_zero]
  | succ n ih =>
    by_cases hhalf : w/2 ≤ γ
    · simp only [buchstabDepthDensity, max_eq_left hhalf, intervalIntegral.integral_same, add_zero]
    · have hhalf' : γ ≤ w/2 := le_of_lt (lt_of_not_ge hhalf)
      simp only [buchstabDepthDensity, max_eq_right hhalf']
      congr 1
      apply intervalIntegral.integral_congr
      intro α hα
      have hαg : γ ≤ α := (Set.mem_Icc.mp (by simpa only [Set.uIcc_of_le hhalf'] using hα)).1
      have hα0 : 0 < α := hγ.trans_le hαg
      have hwa : w-α ≤ ((n : ℝ)+2)*α := by
        have hm := mul_le_mul_of_nonneg_left hαg (show 0 ≤ (n : ℝ)+3 by positivity)
        push_cast at hw
        nlinarith
      change buchstabDepthDensity (n+1) α (w-α)/α = buchstabDepthDensity n α (w-α)/α
      rw [ih hα0 hwa]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_density_add_eq {γ w : ℝ} (hγ : 0 < γ) (n k : ℕ)
    (hw : w ≤ ((n : ℝ)+2)*γ) :
    buchstabDepthDensity (n+k) γ w = buchstabDepthDensity n γ w := by
  induction k with
  | zero => simp only [Nat.add_zero]
  | succ k ih =>
    rw [Nat.add_succ, buchstab_depth_density_step_eq hγ (n+k), ih]
    push_cast
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_density_stable {γ w : ℝ} (hγ : 0 < γ) (m n : ℕ)
    (hm : w ≤ ((m : ℝ)+2)*γ) (hn : w ≤ ((n : ℝ)+2)*γ) :
    buchstabDepthDensity m γ w = buchstabDepthDensity n γ w := by
  by_cases hmn : m ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact (buchstab_depth_density_add_eq hγ m k hm).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hmn)
    exact buchstab_depth_density_add_eq hγ n k hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def buchstabDensity (γ w : ℝ) : ℝ :=
  buchstabDepthDensity ⌊w/γ⌋₊ γ w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_depth_bound {γ w : ℝ} (hγ : 0 < γ) :
    w ≤ ((⌊w/γ⌋₊ : ℝ)+2)*γ := by
  have hf := Nat.lt_floor_add_one (w/γ)
  have hh := (div_lt_iff₀ hγ).mp hf
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_depth_density_eq_density {γ w : ℝ} (hγ : 0 < γ) (n : ℕ)
    (hw : w ≤ ((n : ℝ)+2)*γ) :
    buchstabDepthDensity n γ w = buchstabDensity γ w :=
  buchstab_depth_density_stable hγ n ⌊w/γ⌋₊ hw (buchstab_density_depth_bound hγ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_integral_recursion {γ w : ℝ} (hγ : 0 < γ) :
    buchstabDensity γ w = 1/w +
      ∫ α in γ..max γ (w/2), buchstabDensity α (w-α)/α := by
  let n := ⌊w/γ⌋₊
  have hw : w ≤ ((n : ℝ)+2)*γ := buchstab_density_depth_bound hγ
  have hs := buchstab_depth_density_step_eq hγ n hw
  change buchstabDepthDensity n γ w = _
  rw [← hs, buchstabDepthDensity]
  congr 1
  by_cases hhalf : w/2 ≤ γ
  · simp only [max_eq_left hhalf, intervalIntegral.integral_same]
  · have hhalf' : γ ≤ w/2 := le_of_lt (lt_of_not_ge hhalf)
    rw [max_eq_right hhalf']
    apply intervalIntegral.integral_congr
    intro α hα
    have hαg : γ ≤ α := (Set.mem_Icc.mp (by simpa only [Set.uIcc_of_le hhalf'] using hα)).1
    have hα0 : 0 < α := hγ.trans_le hαg
    have hwa : w-α ≤ ((n : ℝ)+2)*α := by
      have hm := mul_le_mul_of_nonneg_left hαg (show 0 ≤ (n : ℝ)+2 by positivity)
      linarith
    change buchstabDepthDensity n α (w-α)/α = buchstabDensity α (w-α)/α
    rw [buchstab_depth_density_eq_density hα0 n hwa]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_density_integral_identity {b : ℝ} (hb : 0 < b) (hbhalf : b ≤ 1/2) :
    (∫ α in b..(1/2 : ℝ), buchstabDensity α (1-α)/α) = buchstabDensity b 1-1 := by
  have h := buchstab_density_integral_recursion (w := 1) hb
  rw [max_eq_right hbhalf] at h
  norm_num at h
  linarith
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binomial_omission_power_lower (J ell n : ℕ) (c L : ℝ)
    (hL : 0 < L) (hn : c * Real.log L ≤ (n : ℝ)) :
    L ^ (c * Real.log (((J + ell).choose ell : ℕ) : ℝ)) ≤
      (((J + ell).choose ell : ℕ) : ℝ) ^ n := by
  have hq : 0 < (J + ell).choose ell := Nat.choose_pos (by omega)
  have hqR : 0 < (((J + ell).choose ell : ℕ) : ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (((J + ell).choose ell : ℕ) : ℝ) := by exact_mod_cast hq
  calc
    _ = (((J + ell).choose ell : ℕ) : ℝ) ^ (c * Real.log L) := by
      rw [Real.rpow_def_of_pos hL, Real.rpow_def_of_pos hqR]
      congr 1
      ring
    _ ≤ (((J + ell).choose ell : ℕ) : ℝ) ^ (n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq1 hn
    _ = _ := Real.rpow_natCast _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ceil_square_omission_sqrt_le (J ell n : ℕ) (c L : ℝ)
    (hL : 1 ≤ L) (hn : c * Real.log L ≤ (n : ℝ)) :
    Real.sqrt ((⌈L ^ 2⌉₊ : ℝ) / (((J + ell).choose ell) ^ n : ℕ)) ≤
      2 * L ^ (1 - (c / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hB : (⌈L ^ 2⌉₊ : ℝ) ≤ 4 * L ^ 2 := by
    have hceil := Nat.ceil_lt_add_one (sq_nonneg L)
    nlinarith
  have hden := binomial_omission_power_lower J ell n c L hL0 hn
  have hq : 0 < (((J + ell).choose ell : ℕ) : ℝ) := by
    exact_mod_cast (Nat.choose_pos (show ell ≤ J + ell by omega))
  have hsquare :
      (2 * L ^ (1 - (c / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ))) ^ 2 =
        4 * L ^ 2 / L ^ (c * Real.log (((J + ell).choose ell : ℕ) : ℝ)) := by
    calc
      _ = 4 * (L ^ (1 - (c / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ)) *
        L ^ (1 - (c / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ))) := by ring
      _ = 4 * L ^ ((2 : ℝ) - c * Real.log (((J + ell).choose ell : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hL0]
        congr 1
        congr 1
        ring
      _ = _ := by rw [Real.rpow_sub hL0, Real.rpow_two]; ring
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [hsquare, Nat.cast_pow]
  calc
    _ ≤ (4 * L ^ 2) / ((((J + ell).choose ell : ℕ) : ℝ) ^ n) :=
      div_le_div_of_nonneg_right hB (pow_nonneg hq.le _)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos hL0 _) hden
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_mul_rpow_le_half_of_gap (a b L : ℝ)
    (hgap : a + 2 ≤ b) (hL : 4 ≤ L) :
    4 * L ^ a ≤ (1 / 2 : ℝ) * L ^ b := by
  have hL0 : 0 < L := by linarith
  have hcoeff : (4 : ℝ) ≤ L ^ 2 / 2 := by nlinarith
  calc
    _ ≤ (L ^ 2 / 2) * L ^ a :=
      mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hL0.le _)
    _ = (1 / 2 : ℝ) * L ^ (a + 2) := by
      rw [Real.rpow_add hL0, Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hgap) (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_rare_transfer_decay {s : ℝ} (hs : 0 < s) (ell : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (J : ℕ) (A E : ℝ),
      ((1 / (20 * Real.log 2)) / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ) > A + E + 3 →
      2 * L ^ A * Real.sqrt ((⌈L ^ 2⌉₊ : ℝ) /
        (((J + ell).choose ell) ^ (candidateSmallPIndices s L).card : ℕ)) ≤
          (1 / 2 : ℝ) * L ^ (-E) := by
  obtain ⟨v, V, _, _, hpool⟩ := exists_candidate_P_pool_bounds hs
  filter_upwards [hpool, eventually_ge_atTop (4 : ℝ)] with L hp hL
  intro J A E hgain
  have hL0 : 0 < L := by linarith
  have hr := ceil_square_omission_sqrt_le J ell (candidateSmallPIndices s L).card
    (1 / (20 * Real.log 2)) L (by linarith) hp.2.1
  calc
    _ ≤ 2 * L ^ A * (2 * L ^ (1 - ((1 / (20 * Real.log 2)) / 2) *
        Real.log (((J + ell).choose ell : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 4 * L ^ (A + 1 - ((1 / (20 * Real.log 2)) / 2) *
        Real.log (((J + ell).choose ell : ℕ) : ℝ)) := by
      rw [show A + 1 - ((1 / (20 * Real.log 2)) / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ) =
        A + (1 - ((1 / (20 * Real.log 2)) / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ)) by ring,
        Real.rpow_add hL0]
      ring
    _ ≤ _ := four_mul_rpow_le_half_of_gap _ _ L (by linarith) hL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_rare_transfer_parameter {s : ℝ} (hs : 0 < s)
    (ell : ℕ) (hell : 0 < ell) (J₀ : ℕ) (A E : ℝ) :
    ∃ J : ℕ, J₀ ≤ J ∧
      ((1 / (20 * Real.log 2)) / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ) > A + E + 3 ∧
      ∀ᶠ L : ℝ in atTop,
        2 * L ^ A * Real.sqrt ((⌈L ^ 2⌉₊ : ℝ) /
          (((J + ell).choose ell) ^ (candidateSmallPIndices s L).card : ℕ)) ≤
            (1 / 2 : ℝ) * L ^ (-E) := by
  have hc : 0 < (1 / (20 * Real.log 2) : ℝ) / 2 := by
    have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    positivity
  obtain ⟨J, hJ, hlog⟩ := exists_log_choose_add_gt_ge ell hell
    ((A + E + 3) / ((1 / (20 * Real.log 2)) / 2)) J₀
  have hgain : ((1 / (20 * Real.log 2)) / 2) * Real.log (((J + ell).choose ell : ℕ) : ℝ) > A + E + 3 := by
    simpa only [mul_comm] using (div_lt_iff₀ hc).mp hlog
  refine ⟨J, hJ, hgain, ?_⟩
  filter_upwards [eventually_candidate_rare_transfer_decay hs ell] with L hL
  exact hL J A E hgain
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestStageCondition {N L : ℕ} {α : Type*}
    (owner : Fin N → Fin L) (u : Fin L) (values : Fin N → Option α) (code : BirthForestCode N) : Prop :=
  ∀ i, owner i = u → match code i with
    | none => True
    | some p => (values (birthForestParentEmbedding i p)).isSome = true ∧
        (values i).isSome = true ∧ values (birthForestParentEmbedding i p) = values i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_compatible_iff_stages {N L : ℕ} {α : Type*}
    (owner : Fin N → Fin L) (values : Fin N → Option α) (code : BirthForestCode N) :
    birthForestCompatible (fun i => (values i).isSome = true) values code ↔
      ∀ u, birthForestStageCondition owner u values code := by
  constructor
  · intro h u i _
    exact h i
  · intro h i
    exact h (owner i) i rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_stage_congr {N L : ℕ} {α : Type*}
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (values other : Fin N → Option α) (code : BirthForestCode N)
    (hvalues : ∀ i, owner i ≤ u → values i = other i) :
    birthForestStageCondition owner u values code ↔ birthForestStageCondition owner u other code := by
  have hi : ∀ i (_hu : owner i = u),
      (match code i with
        | none => True
        | some p => (values (birthForestParentEmbedding i p)).isSome = true ∧
            (values i).isSome = true ∧ values (birthForestParentEmbedding i p) = values i) ↔
      (match code i with
        | none => True
        | some p => (other (birthForestParentEmbedding i p)).isSome = true ∧
            (other i).isSome = true ∧ other (birthForestParentEmbedding i p) = other i) := by
    intro i hu
    cases hc : code i with
    | none => exact Iff.rfl
    | some p =>
      have hp : owner (birthForestParentEmbedding i p) ≤ u :=
        (hmono (show birthForestParentEmbedding i p ≤ i from Nat.le_of_lt p.isLt)).trans hu.le
      dsimp only
      rw [hvalues i hu.le, hvalues _ hp]
  constructor <;> intro h i hu
  · exact (hi i hu).mp (h i hu)
  · exact (hi i hu).mpr (h i hu)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_condition_indicators {I : Type*} [Fintype I]
    (C : I → Prop) [DecidablePred C] :
    (∏ i, if C i then (1 : ℝ) else 0) = if ∀ i, C i then 1 else 0 := by
  by_cases h : ∀ i, C i
  · simp only [if_pos h, if_pos (h _), prod_const_one]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_log_sum {A B : ℝ} (hAB : A ≤ B) :
    (∑ p ∈ primeBand A B, Real.log (p : ℝ)) = Chebyshev.theta B - Chebyshev.theta A := by
  have hfloor := Nat.floor_le_floor hAB
  have hset : Ioc ⌊A⌋₊ ⌊B⌋₊ = Ico (⌊A⌋₊ + 1) (⌊B⌋₊ + 1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  have hsum := sum_Ico_eq_sub (fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0)
    (Nat.add_le_add_right hfloor 1)
  rw [← hset] at hsum
  simpa only [primeBand, Chebyshev.theta_eq_sum_Icc, sum_filter,
    Nat.range_succ_eq_Icc_zero] using hsum
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_card_log_bounds {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    (primeBand A B).card * Real.log A ≤ Chebyshev.theta B - Chebyshev.theta A ∧
    Chebyshev.theta B - Chebyshev.theta A ≤ (primeBand A B).card * Real.log B := by
  rw [← ordinary_prime_band_log_sum hAB]
  constructor
  · calc
      _ = ∑ p ∈ primeBand A B, Real.log A := by simp
      _ ≤ _ := sum_le_sum fun p hp => by
        have hm := (mem_primeBand_iff (by linarith) (by linarith) p).mp hp
        exact Real.log_le_log (by linarith) hm.2.1.le
  · calc
      _ ≤ ∑ p ∈ primeBand A B, Real.log B := sum_le_sum fun p hp => by
        have hm := (mem_primeBand_iff (by linarith) (by linarith) p).mp hp
        exact Real.log_le_log (by linarith) hm.2.2
      _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary_prime_band_relative_error {A B ε : ℝ}
    (hA : 1 < A) (hAB : A ≤ B) (hε : 0 ≤ ε)
    (hθ : |(Chebyshev.theta B - Chebyshev.theta A) - (B-A)| ≤ ε*(B-A))
    (hlog : Real.log B ≤ (1+ε)*Real.log A) :
    |(primeBand A B).card - (B-A)/Real.log A| ≤ 2*ε*((B-A)/Real.log A) := by
  have hL : 0 < Real.log A := Real.log_pos hA
  have hH : 0 ≤ B-A := sub_nonneg.mpr hAB
  have hN : (0 : ℝ) ≤ (primeBand A B).card := Nat.cast_nonneg _
  have hb := ordinary_prime_band_card_log_bounds hA hAB
  have he := abs_le.mp hθ
  have hupper : (primeBand A B).card * Real.log A ≤ (1+ε)*(B-A) := by linarith
  have hfactor : (1-ε)*(B-A) ≤ (1+ε)*((primeBand A B).card * Real.log A) := by
    have hh := mul_le_mul_of_nonneg_left hlog hN
    nlinarith
  have hden : 0 < 1+ε := by linarith
  have hlo : (1-2*ε)*(B-A) ≤ (primeBand A B).card * Real.log A := by
    calc
      _ ≤ (1-ε)*(B-A)/(1+ε) := (le_div_iff₀ hden).mpr (by
        nlinarith [mul_nonneg (sq_nonneg ε) hH])
      _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith [hfactor])
  have hlo' : (1-2*ε)*((B-A)/Real.log A) ≤ (primeBand A B).card := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hL).mpr hlo
  have hup' : (primeBand A B).card ≤ (1+ε)*((B-A)/Real.log A) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hL).mpr hupper
  have hM : 0 ≤ (B-A)/Real.log A := div_nonneg hH hL.le
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg hε hM]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_odd_prime_sieve_remainders_le (P Q : Finset ℕ) (D : ℝ) (N : ℕ)
    (r : ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ p ∈ Q, p.Prime)
    (hPodd : ∀ p ∈ P, p ≠ 2) (hQodd : ∀ p ∈ Q, p ≠ 2)
    (hout : ∀ p ∈ Q, p ∉ P)
    (hlevel : ∀ p ∈ Q, ∀ d ∈ blockSieveModuli P D, p * d ≤ N) :
    (∑ p ∈ Q, ∑ d ∈ blockSieveModuli P D, |r (p * d)|) ≤
      ∑ m ∈ oddSquarefreeModuli N, |r m| := by
  classical
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  have hsubset : (Q ×ˢ blockSieveModuli P D).image f ⊆ oddSquarefreeModuli N := by
    intro m hm
    obtain ⟨⟨p, d⟩, hpd, rfl⟩ := mem_image.mp hm
    obtain ⟨hp, hd⟩ := mem_product.mp hpd
    have hdprop := block_sieve_modulus_properties P hP D hd
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (hQ p hp).pos hdprop.1, hlevel p hp d hd⟩, ?_⟩
    refine ⟨Nat.squarefree_mul_iff.mpr
      ⟨aimeBeyond_prime_coprime_sieve_modulus P hP (hQ p hp) (hout p hp) hd,
        (hQ p hp).squarefree, hdprop.2.2.1⟩, ?_⟩
    have hprod : Odd (∏ q ∈ P, q) := by
      apply prod_induction (fun q : ℕ => q) Odd
      · intro a b ha hb
        exact ha.mul hb
      · decide
      · intro q hq
        exact (hP q hq).odd_of_ne_two (hPodd q hq)
    exact ((hQ p hp).odd_of_ne_two (hQodd p hp)).mul
      (hprod.of_dvd_nat hdprop.2.2.2)
  calc
    _ = ∑ x ∈ Q ×ˢ blockSieveModuli P D, |r (f x)| := (sum_product _ _ _).symm
    _ = ∑ m ∈ (Q ×ˢ blockSieveModuli P D).image f, |r m| :=
      (sum_image (f := fun m => |r m|)
        (separated_prime_sieve_product_injective P Q D hP hQ hout)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset (fun m _ _ => abs_nonneg (r m))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_summed_aimeBeyond_odd_prime_shifted_sieve :
    ∃ K : ℝ, 0 < K ∧ ∀ (P Q T : Finset ℕ) (μ : ℕ → ℝ) (N : ℕ)
      {z : ℝ} {h : ℕ},
      1 < z → 1 ≤ h → Even h →
      (∀ q ∈ P, q.Prime) → (∀ q ∈ P, q ≠ 2) →
      (∀ q ∈ P, (q : ℝ) ≤ z) → (∀ p ∈ Q, p.Prime) →
      (∀ p ∈ Q, p ≠ 2) → (∀ p ∈ Q, p ∉ P) → (∀ u ∈ T, 0 ≤ μ u) →
      (∀ p ∈ Q, ∀ d ∈ blockSieveModuli P (z^(4 * (h : ℝ) + 2)), p*d ≤ N) →
      |(∑ p ∈ Q, ∑ u ∈ T.filter
          (fun u => p ∣ 2*u + 1 ∧ ∀ q ∈ P, ¬q ∣ 2*u + 1), μ u) -
          (∑ u ∈ T, μ u) * (∏ q ∈ P, (1 - 1 / ((q : ℝ) - 1))) *
            (∑ p ∈ Q, 1 / ((p : ℝ) - 1))| ≤
        (∑ u ∈ T, μ u) * (∏ q ∈ P, (1 - 1 / ((q : ℝ) - 1))) *
          (∑ p ∈ Q, 1 / ((p : ℝ) - 1)) * K * Real.exp (-(h : ℝ)) +
          ∑ m ∈ oddSquarefreeModuli N, |shiftedTotientSieveRemainder T μ m| := by
  obtain ⟨K, hK, hsieve⟩ := exists_fixed_prime_shifted_sieve
  refine ⟨K, hK, ?_⟩
  intro P Q T μ N z h hz hh heven hP hodd hPz hQ hQodd hout hμ hlevel
  let X : ℝ := ∑ u ∈ T, μ u
  let A : ℝ := ∏ q ∈ P, (1 - 1 / ((q : ℝ) - 1))
  let H : ℝ := ∑ p ∈ Q, 1 / ((p : ℝ) - 1)
  let D : ℝ := z^(4 * (h : ℝ) + 2)
  let r : ℕ → ℝ := shiftedTotientSieveRemainder T μ
  let F : ℕ → ℝ := fun p => ∑ u ∈ T.filter
    (fun u => p ∣ 2*u + 1 ∧ ∀ q ∈ P, ¬q ∣ 2*u + 1), μ u
  have hfixed : ∀ p ∈ Q,
      |F p - (X / ((p : ℝ) - 1)) * A| ≤
        (X / ((p : ℝ) - 1)) * A * K * Real.exp (-(h : ℝ)) +
          ∑ d ∈ blockSieveModuli P D, |r (p*d)| := by
    intro p hp
    exact hsieve P T μ p hz hh heven (hQ p hp) (hout p hp) hP hodd hPz hμ
  have hmain : (∑ p ∈ Q, (X / ((p : ℝ) - 1)) * A) = X*A*H := by
    dsimp only [H]
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    ring
  change |(∑ p ∈ Q, F p) - X*A*H| ≤
    X*A*H*K*Real.exp (-(h : ℝ)) + ∑ m ∈ oddSquarefreeModuli N, |r m|
  calc
    _ = |∑ p ∈ Q, (F p - (X / ((p : ℝ) - 1)) * A)| := by
      rw [sum_sub_distrib, hmain]
    _ ≤ ∑ p ∈ Q, |F p - (X / ((p : ℝ) - 1)) * A| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Q, ((X / ((p : ℝ) - 1)) * A * K * Real.exp (-(h : ℝ)) +
        ∑ d ∈ blockSieveModuli P D, |r (p*d)|) := sum_le_sum hfixed
    _ = X*A*H*K*Real.exp (-(h : ℝ)) +
        ∑ p ∈ Q, ∑ d ∈ blockSieveModuli P D, |r (p*d)| := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, hmain]
    _ ≤ _ := add_le_add le_rfl
      (separated_odd_prime_sieve_remainders_le P Q D N r hP hQ hodd hQodd hout hlevel)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Fixed
variable {G : Type*} {P : G → Type*} (n : ∀ g, P g → ℕ)
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ) {A : Type*}
  (Δ D : SharedActiveLabels P S → A → G → ℤ)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullActiveFixedAuxEvent (a : A)
    (e : FullActiveEdgeEvent n S B (fun _ => Unit)
      (fun c _ => Δ c a) (fun c _ => D c a) x) :
    FullActiveEdgeEvent n S B (fun _ => A) Δ D x := ⟨a, e.2⟩
end Fixed
end Bounty
end
section
open scoped BigOperators InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finitePositionVector {X : Type*} (position : X → ℤ)
    (mass : ℝ) (f : ℤ → ℂ) : EuclideanSpace ℂ X :=
  WithLp.toLp 2 (fun x => (Real.sqrt mass : ℂ) * f (position x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_position_vector_fiber_sum {X : Type*} [Fintype X]
    (position : X → ℤ) (mass : ℝ) (f : ℤ → ℂ) (S : Finset ℤ)
    (hf : ∀ x, position x ∉ S → f (position x) = 0) :
    finitePositionVector position mass f =
      ∑ n ∈ S, f n • finiteFiberVector position mass n := by
  classical
  ext x
  by_cases hx : position x ∈ S
  · simp [finitePositionVector, finiteFiberVector, finiteFiberIndicator,
      mul_ite, hx, eq_comm, mul_comm]
  · simp [finitePositionVector, finiteFiberVector, finiteFiberIndicator,
      mul_ite, hx, hf x hx, eq_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_position_vector_norm_sq {X : Type*} [Fintype X]
    (position : X → ℤ) {mass : ℝ} (hmass : 0 ≤ mass) (f : ℤ → ℂ) :
    ‖finitePositionVector position mass f‖ ^ 2 =
      mass * ∑ x, ‖f (position x)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change ‖(Real.sqrt mass : ℂ) * f (position x)‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg mass), mul_pow, Real.sq_sqrt hmass]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_position_vector_kernel_pairing {X : Type*} [Fintype X]
    (position : X → ℤ) {mass : ℝ} (hmass : 0 ≤ mass)
    (K : X → X → ℂ) (f g : ℤ → ℂ) :
    inner ℂ (finitePositionVector position mass f)
      (finiteKernelOperator K (finitePositionVector position mass g)) =
      (mass : ℂ) * ∑ x, ∑ y,
        (starRingEnd ℂ) (f (position x)) * K x y * g (position y) := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [finite_kernel_operator_apply]
  change (∑ y, K x y * ((Real.sqrt mass : ℂ) * g (position y))) *
      (starRingEnd ℂ) ((Real.sqrt mass : ℂ) * f (position x)) = _
  rw [Finset.sum_mul, Finset.mul_sum, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro y _
  have hs : (Real.sqrt mass : ℂ) * (Real.sqrt mass : ℂ) = (mass : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hmass]
  calc
    _ = ((Real.sqrt mass : ℂ) * (Real.sqrt mass : ℂ)) *
        ((starRingEnd ℂ) (f (position x)) * K x y * g (position y)) := by ring
    _ = _ := by rw [hs]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_identities {m m' n e h h' : ℤ}
    (ha : m * n = 2 * e * h + 1) (hb : m' * n = 2 * e * h' + 1) :
    m' - m = 2 * e * (m * h' - m' * h) ∧
      h' - h = (m * h' - m' * h) * n := by
  constructor
  · linear_combination m * hb - m' * ha
  · linear_combination h * hb - h' * ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_unique {m m' n e h h' : ℤ}
    (ha : m * n = 2 * e * h + 1) (hb : m' * n = 2 * e * h' + 1)
    (hne : m ≠ m') :
    ∃! k : ℤ, k ≠ 0 ∧ m' - m = 2 * e * k ∧ h' - h = k * n ∧
      m * h' - m' * h = k := by
  obtain ⟨hm, hh⟩ := typeII_determinant_identities ha hb
  refine ⟨m * h' - m' * h, ⟨?_, hm, hh, rfl⟩, ?_⟩
  · intro hz
    rw [hz, mul_zero] at hm
    exact hne (sub_eq_zero.mp hm).symm
  · intro k hk
    exact hk.2.2.2.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_reconstruction_identity {m m' e h h' k : ℤ}
    (hd : m * h' - m' * h = k) (he : m' - m = 2 * e * k) :
    m * (h' - h) = k * (2 * e * h + 1) := by
  linear_combination hd + h * he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_reconstruct {m m' e h h' k : ℤ}
    (hm : m ≠ 0) (hc : IsCoprime m k)
    (hd : m * h' - m' * h = k) (he : m' - m = 2 * e * k) :
    ∃! n : ℤ, m * n = 2 * e * h + 1 ∧ m' * n = 2 * e * h' + 1 ∧
      h' - h = k * n := by
  have hi := typeII_determinant_reconstruction_identity hd he
  have hdiv : m ∣ 2 * e * h + 1 :=
    hc.dvd_of_dvd_mul_left ⟨h' - h, hi.symm⟩
  obtain ⟨n, hn⟩ := hdiv
  have hstep : h' - h = k * n := by
    apply mul_left_cancel₀ hm
    rw [hi, hn]
    ring
  have hn' : m' * n = 2 * e * h' + 1 := by
    linear_combination -hn + n * he - 2 * e * hstep
  refine ⟨n, ⟨hn.symm, hn', hstep⟩, ?_⟩
  intro n' hn'
  exact mul_left_cancel₀ hm (hn'.1.trans hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_reconstruct_positive {m m' e h h' k : ℤ}
    (hm : 0 < m) (hepos : 0 < e) (hh : 0 ≤ h)
    (hc : IsCoprime m k) (hd : m * h' - m' * h = k)
    (he : m' - m = 2 * e * k) :
    ∃! n : ℤ, 0 < n ∧ m * n = 2 * e * h + 1 ∧
      m' * n = 2 * e * h' + 1 ∧ h' - h = k * n := by
  obtain ⟨n, hn, huniq⟩ := typeII_determinant_reconstruct hm.ne' hc hd he
  have hnpos : 0 < n := by
    have hprod : 0 < m * n := by rw [hn.1]; positivity
    exact (mul_pos_iff_of_pos_left hm).mp hprod
  exact ⟨n, ⟨hnpos, hn⟩, fun n' hn' => huniq n' hn'.2⟩
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def endpointTripleConvolution (α β γ : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ m ∈ n.divisors, ∑ p ∈ (n / m).divisors, α m * β p * γ (n / m / p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_triple_convolution_norm_le (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (n : ℕ) :
    ‖endpointTripleConvolution α β γ n‖ ≤ A * B * C * (n.divisors.card : ℝ) ^ 2 := by
  classical
  have hABC : 0 ≤ A * B * C := mul_nonneg (mul_nonneg hA hB) hC
  calc
    _ ≤ ∑ m ∈ n.divisors, ∑ p ∈ (n / m).divisors, ‖α m * β p * γ (n / m / p)‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun m _ => norm_sum_le _ _))
    _ ≤ ∑ m ∈ n.divisors, ∑ _p ∈ (n / m).divisors, A * B * C := by
      apply Finset.sum_le_sum
      intro m _
      apply Finset.sum_le_sum
      intro p _
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hα m) (hβ p) (norm_nonneg _) hA)
        (hγ _) (norm_nonneg _) (mul_nonneg hA hB)
    _ ≤ ∑ _m ∈ n.divisors, (n.divisors.card : ℝ) * (A * B * C) := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hABC
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd
        (Nat.ne_zero_of_mem_divisors hm) (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm)))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def invariantTripleEndpoint (P : Finset ℕ)
    (α β γ : ℕ → ℂ) (n : ℕ) : ℂ :=
  endpointTripleConvolution α β γ (primePoolFreePart P n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_norm_le (P : Finset ℕ) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (n : ℕ) :
    ‖invariantTripleEndpoint P α β γ n‖ ≤
      A * B * C * ((primePoolFreePart P n).divisors.card : ℝ) ^ 2 :=
  endpoint_triple_convolution_norm_le α β γ hA hB hC hα hβ hγ _
end Bounty
end
section
open Finset ArithmeticFunction
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_zeta_power_prime_pow (r a : ℕ) {p : ℕ} (hp : p.Prime) :
    (ArithmeticFunction.zeta ^ (r + 1)) (p ^ a) = (a + r).choose r := by
  induction r generalizing a with
  | zero => simp [ArithmeticFunction.zeta_apply_ne (pow_ne_zero _ hp.ne_zero)]
  | succ r ih =>
    rw [pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    simpa only [Nat.add_assoc] using Nat.sum_range_add_choose a r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourth_power_le_choose_fifteen (a : ℕ) : (a + 1) ^ 4 ≤ (a + 15).choose 15 := by
  induction a with
  | zero => norm_num
  | succ a ih =>
    have hr := Nat.choose_mul_succ_eq (a + 15) 15
    have hs : a + 15 + 1 - 15 = a + 1 := by omega
    rw [hs] at hr
    have hpoly : (a + 2) ^ 4 ≤ (a + 16) * (a + 1) ^ 3 := by
      nlinarith [Nat.zero_le (a ^ 3)]
    have hmul := Nat.mul_le_mul_right (a + 1) hpoly
    have hih := Nat.mul_le_mul_left (a + 16) ih
    have hfinal : (a + 1) * (a + 2) ^ 4 ≤
        (a + 1) * (a + 16).choose 15 := by
      calc
        _ ≤ (a + 16) * (a + 1) ^ 4 := by nlinarith only [hmul]
        _ ≤ (a + 16) * (a + 15).choose 15 := hih
        _ = _ := by nlinarith only [hr]
    have hres : (a + 2) ^ 4 ≤ (a + 16).choose 15 := by nlinarith only [hfinal]
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using hres
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_fourth_power_le_zeta_sixteen (n : ℕ) :
    n.divisors.card ^ 4 ≤ (ArithmeticFunction.zeta ^ 16) n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.card_divisors hn,
    (ArithmeticFunction.isMultiplicative_zeta.pow (k := 16)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, ← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [show 16 = 15 + 1 by omega, divisor_zeta_power_prime_pow 15 _ hp']
  exact fourth_power_le_choose_fifteen _
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_proxy_gap_arithmetic
    {d L X C κ Rpre Rmesh A U B : ℝ}
    (_hd : 0 < d) (hL : 0 < L) (hX : 0 ≤ X)
    (hC : C / L ≤ d / 12)
    (hgap : d / 2 < Rpre - Rmesh - C * κ)
    (hA : (Rpre - d / 24) * X / L ≤ A)
    (hU : U ≤ (Rmesh + d / 24) * X / L)
    (hB : B ≤ C * (κ + 1 / L) * X / L) :
    (d / 3) * X / L ≤ A - U - B := by
  have hscalar : d / 3 ≤ (Rpre - d / 24) - (Rmesh + d / 24) - C * (κ + 1 / L) := by
    have hsplit : C * (κ + 1 / L) = C * κ + C / L := by ring
    rw [hsplit]
    linarith
  have hscale : 0 ≤ X / L := div_nonneg hX hL.le
  calc
    (d / 3) * X / L = (d / 3) * (X / L) := by ring
    _ ≤ ((Rpre - d / 24) - (Rmesh + d / 24) - C * (κ + 1 / L)) * (X / L) :=
      mul_le_mul_of_nonneg_right hscalar hscale
    _ = (Rpre - d / 24) * X / L - (Rmesh + d / 24) * X / L -
          C * (κ + 1 / L) * X / L := by ring
    _ ≤ A - U - B := by linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_proxy_gap_reciprocal_bound {d C : ℝ} (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ C / L ≤ d / 12 := by
  filter_upwards [eventually_ge_atTop (max 1 (12 * C / d))] with L hbound
  have hLone : 1 ≤ L := (le_max_left _ _).trans hbound
  have hL : 0 < L := by linarith
  refine ⟨hL, ?_⟩
  have hCL : 12 * C / d ≤ L := (le_max_right _ _).trans hbound
  have hCL' : 12 * C ≤ L * d := (div_le_iff₀ hd).mp hCL
  apply (div_le_iff₀ hL).mpr
  nlinarith
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_polynomial_mass_absorption (C : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp L * L ^ (-(C + 2)) ≤ σ * (Real.exp L * L ^ (-C)) / L := by
  filter_upwards [eventually_ge_atTop (max 1 (1 / σ))] with L hbound
  have hLone : 1 ≤ L := (le_max_left _ _).trans hbound
  have hL : 0 < L := by linarith
  have hσL : 1 ≤ σ * L := by
    have hrecip : 1 / σ ≤ L := (le_max_right _ _).trans hbound
    have := (div_le_iff₀ hσ).mp hrecip
    nlinarith
  have hp : L ^ (-(C + 2)) = L ^ (-C) / (L * L) := by
    rw [show -(C + 2) = -C - 2 by ring, Real.rpow_sub hL]
    norm_num [pow_two]
  have hK : 0 ≤ Real.exp L * L ^ (-C) := by positivity
  rw [hp, ← mul_div_assoc]
  apply (div_le_iff₀ (mul_pos hL hL)).mpr
  have hid : (σ * (Real.exp L * L ^ (-C)) / L) * (L * L) =
      (σ * L) * (Real.exp L * L ^ (-C)) := by
    field_simp
  rw [hid]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hσL hK
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_polynomial_mass_lower_transfer
    (C : ℝ) {σ : ℝ} (hσ : 0 < σ) {X m : ℝ → ℝ}
    (hX : ∀ᶠ L : ℝ in atTop, Real.exp L * L ^ (-C) ≤ X L)
    (hm : ∀ᶠ L : ℝ in atTop, σ * X L / L ≤ m L) :
    ∀ᶠ L : ℝ in atTop, Real.exp L * L ^ (-(C + 2)) ≤ m L := by
  filter_upwards [eventually_polynomial_mass_absorption C hσ, hX, hm,
    eventually_gt_atTop (0 : ℝ)] with L habsorb hmass htarget hL
  apply habsorb.trans
  apply le_trans _ htarget
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hσ.le) hL.le
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMarkProduct {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (L : PhysicalMarkLists P J ell) : ℕ :=
  ∏ p ∈ physicalMarkedPrimes L, p.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_product_inverse {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (L : PhysicalMarkLists P J ell) :
    1 / (physicalMarkProduct L : ℝ) = ∏ g, ∏ s, 1 / ((L g s).val : ℝ) := by
  rw [← physical_marked_probability_product L]
  simp only [physicalMarkProduct, Nat.cast_prod, prod_div_distrib, prod_const_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_product_dvd_iff {G : Type*} [Fintype G]
    {P : G → Finset ℕ} (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    {J ell : ℕ} (L : PhysicalMarkLists P J ell) (n : ℤ) :
    physicalMarkProduct L ∣ n.natAbs ↔ ∀ g s, ((L g s).val : ℤ) ∣ n := by
  rw [← physical_marked_divisibility_iff L n]
  constructor
  · intro hn p hp
    apply Int.natCast_dvd.mpr
    exact (dvd_prod_of_mem (fun p : PhysicalPrime P => p.2.val) hp).trans hn
  · intro hn
    apply prod_dvd_of_isRelPrime
    · intro p _ q _ hpq
      exact Nat.coprime_iff_isRelPrime.mp (physical_prime_pool_coprime hP hprime hpq)
    · intro p hp
      exact Int.natCast_dvd.mp (hn p hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_product_supported {G : Type*} [Fintype G]
    {P : G → Finset ℕ} (hprime : ∀ g p, p ∈ P g → p.Prime)
    (Q : Finset ℕ) (hQ : ∀ g, P g ⊆ Q)
    {J ell : ℕ} (L : PhysicalMarkLists P J ell) :
    physicalMarkProduct L ∈ Nat.factoredNumbers Q := by
  unfold physicalMarkProduct
  apply prod_induction
  · exact fun _ _ => Nat.mul_mem_factoredNumbers
  · exact Nat.mem_factoredNumbers_of_primeFactors_subset (by decide) (by simp)
  · intro p _
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (hprime p.1 p.2.val p.2.property).ne_zero
    rw [(hprime p.1 p.2.val p.2.property).primeFactors]
    exact singleton_subset_iff.mpr (hQ p.1 p.2.property)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def orderedSlotResidual {N : ℕ} (R : ℝ) (δ v : Fin N → ℝ)
    (i : Fin N) : ℝ := R-∑ j∈univ.filter (fun j => j < i), δ j*v j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def orderedSlotFrequency {N : ℕ} (δ a : Fin N → ℝ)
    (j : Fin N) : ℝ := -a j-δ j*(∑ i∈univ.filter (fun i => j < i), a i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_phase_separation {N : ℕ} (R : ℝ) (δ v a : Fin N → ℝ) :
    (∑ i, a i*(orderedSlotResidual R δ v i-v i)) =
      R*(∑ i, a i)+∑ j, v j*orderedSlotFrequency δ a j := by
  have hswap : (∑ i, a i*(∑ j∈univ.filter (fun j => j < i), δ j*v j)) =
      ∑ j, v j*δ j*(∑ i∈univ.filter (fun i => j < i), a i) := by
    simp only [mul_sum, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    apply sum_congr rfl
    intro i hi
    by_cases h : j < i <;> simp only [h, if_true, if_false, mul_zero]
    ring
  have hmul : (∑ i, a i*v i) = ∑ i, v i*a i := by
    apply sum_congr rfl
    intro i hi
    ring
  simp only [orderedSlotResidual, orderedSlotFrequency, mul_sub, mul_neg,
    sum_sub_distrib, sum_neg_distrib, ← mul_assoc]
  rw [hswap, hmul]
  simp only [sum_mul, mul_comm R]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_exponential_separation {N : ℕ}
    (R : ℝ) (δ v a : Fin N → ℝ) :
    Complex.exp (Complex.I*((∑ i, a i*(orderedSlotResidual R δ v i-v i) : ℝ) : ℂ)) =
      Complex.exp (Complex.I*((R*(∑ i, a i) : ℝ) : ℂ))*
        ∏ j, Complex.exp (Complex.I*((v j*orderedSlotFrequency δ a j : ℝ) : ℂ)) := by
  rw [ordered_slot_phase_separation]
  simp only [Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_sum,
    mul_sum, Complex.exp_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_prime_power_separation {N : ℕ}
    (R : ℝ) (δ p a : Fin N → ℝ) (hp : ∀ i, 0 < p i) :
    Complex.exp (Complex.I*((∑ i, a i*
      (orderedSlotResidual R δ (fun j => Real.log (p j)) i-Real.log (p i)) : ℝ) : ℂ)) =
      Complex.exp (Complex.I*((R*(∑ i, a i) : ℝ) : ℂ))*
        ∏ j, (p j : ℂ)^((orderedSlotFrequency δ a j : ℂ)*Complex.I) := by
  rw [ordered_slot_exponential_separation]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (hp j).ne'),
    ← Complex.ofReal_log (hp j).le]
  congr 1
  push_cast
  ring
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def smoothSlotTakeProbability (v s R : ℝ) (active : Bool) : ℝ :=
  if active then smoothTransition ((R-v)/s) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def smoothSlotTransition (v s R : ℝ) (active take : Bool) : ℝ :=
  if take then smoothSlotTakeProbability v s R active
  else 1-smoothSlotTakeProbability v s R active
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def smoothAllocationWeight : (n : ℕ) → (Fin n → ℝ) → (Fin n → ℝ) →
    (Fin n → Bool) → ℝ → (Fin n → Bool) → ℝ
  | 0, _, _, _, _, _ => 1
  | n+1, v, s, active, R, take =>
    smoothSlotTransition (v 0) (s 0) R (active 0) (take 0) *
      smoothAllocationWeight n (Fin.tail v) (Fin.tail s) (Fin.tail active)
        (R-if take 0 then v 0 else 0) (Fin.tail take)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_slot_take_bounds (v s R : ℝ) (active : Bool) :
    0 ≤ smoothSlotTakeProbability v s R active ∧ smoothSlotTakeProbability v s R active ≤ 1 := by
  cases active <;> simp only [smoothSlotTakeProbability, Bool.false_eq_true, if_false, if_true]
  · norm_num
  · exact ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_slot_transition_nonneg (v s R : ℝ) (active take : Bool) :
    0 ≤ smoothSlotTransition v s R active take := by
  obtain ⟨h0,h1⟩ := smooth_slot_take_bounds v s R active
  cases take <;> simp only [smoothSlotTransition, Bool.false_eq_true, if_false, if_true]
  · linarith
  · exact h0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_slot_transition_sum (v s R : ℝ) (active : Bool) :
    (∑ take : Bool, smoothSlotTransition v s R active take) = 1 := by
  rw [Fintype.sum_bool]
  simp only [smoothSlotTransition, Bool.false_eq_true, if_true, if_false]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_weight_nonneg (n : ℕ) (v s : Fin n → ℝ)
    (active : Fin n → Bool) (R : ℝ) (take : Fin n → Bool) :
    0 ≤ smoothAllocationWeight n v s active R take := by
  induction n generalizing R with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (smooth_slot_transition_nonneg _ _ _ _ _) (ih _ _ _ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_total_mass (n : ℕ) (v s : Fin n → ℝ)
    (active : Fin n → Bool) (R : ℝ) :
    (∑ take : Fin n → Bool, smoothAllocationWeight n v s active R take) = 1 := by
  induction n generalizing R with
  | zero => simp [smoothAllocationWeight]
  | succ n ih =>
    have he := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool))
      (fun t => smoothAllocationWeight (n+1) v s active R (Fin.cons t.1 t.2))
      (fun take => smoothAllocationWeight (n+1) v s active R take) (fun _ => rfl)
    rw [← he, Fintype.sum_prod_type]
    simp only [smoothAllocationWeight, Fin.cons_zero, Fin.tail_cons, ← mul_sum, ih, mul_one]
    exact smooth_slot_transition_sum _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_positive_factors {n : ℕ} {v s : Fin (n+1) → ℝ}
    {active : Fin (n+1) → Bool} {R : ℝ} {take : Fin (n+1) → Bool}
    (h : 0 < smoothAllocationWeight (n+1) v s active R take) :
    0 < smoothSlotTransition (v 0) (s 0) R (active 0) (take 0) ∧
      0 < smoothAllocationWeight n (Fin.tail v) (Fin.tail s) (Fin.tail active)
        (R-if take 0 then v 0 else 0) (Fin.tail take) := by
  have ht := smooth_slot_transition_nonneg (v 0) (s 0) R (active 0) (take 0)
  have hr := smooth_allocation_weight_nonneg n (Fin.tail v) (Fin.tail s) (Fin.tail active)
    (R-if take 0 then v 0 else 0) (Fin.tail take)
  change 0 < _*_ at h
  constructor <;> nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_allocation_inactive_not_taken (n : ℕ) (v s : Fin n → ℝ)
    (active : Fin n → Bool) (R : ℝ) (take : Fin n → Bool)
    (h : 0 < smoothAllocationWeight n v s active R take) :
    ∀ i, active i = false → take i = false := by
  induction n generalizing R with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨hh,ht⟩ := smooth_allocation_positive_factors h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro ha
      cases hb : take 0
      · rfl
      · simp only [smoothSlotTransition, smoothSlotTakeProbability, ha, hb,
          Bool.false_eq_true, if_false, if_true] at hh
        linarith
    · exact ih (Fin.tail v) (Fin.tail s) (Fin.tail active) _ (Fin.tail take) ht j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_slot_take_requires_room {v s R : ℝ} (hs : 0 < s) {active : Bool}
    (h : 0 < smoothSlotTransition v s R active true) : v < R := by
  cases active
  · simp [smoothSlotTransition,smoothSlotTakeProbability] at h
  · have hn : smoothTransition ((R-v)/s) ≠ 0 := ne_of_gt h
    have hp : 0 < (R-v)/s := lt_of_not_ge (fun hz => hn (smoothTransition.zero_of_nonpos hz))
    have hh := (div_pos_iff_of_pos_right hs).mp hp
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem smooth_slot_skip_requires_room {v s R : ℝ} (hs : 0 < s)
    (h : 0 < smoothSlotTransition v s R true false) : R < v+s := by
  have hn : smoothTransition ((R-v)/s) ≠ 1 := by
    change 0 < 1-smoothTransition ((R-v)/s) at h
    linarith
  have hp : (R-v)/s < 1 := lt_of_not_ge (fun hz => hn (smoothTransition.one_of_one_le hz))
  have hh := (div_lt_one hs).mp hp
  linarith
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_gram_scaling_bound {R : ℕ} (hR : 1 ≤ R)
    {X U T : ℝ} (hX : 0 < X) (hU : 1 ≤ U) (hT : 0 ≤ T) :
    (3 * (X * U ^ 2)) ^ (1 / 2 : ℝ) *
      (X * U ^ 2) ^ ((1 - 1 / (R : ℝ)) / 2) *
      (X * T ^ (2 * R)) ^ (1 / (2 * (R : ℝ))) ≤
        Real.sqrt 3 * X * U ^ 2 * T := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hXU : 0 < X * U ^ 2 := mul_pos hX (sq_pos_of_pos hU0)
  have he : (1 / 2 : ℝ) + (1 - 1 / (R : ℝ)) / 2 = 1 - 1 / (2 * (R : ℝ)) := by ring
  have ht : (T ^ (2 * R)) ^ (1 / (2 * (R : ℝ))) = T := by
    rw [← Real.rpow_natCast_mul hT]
    have he' : ((2 * R : ℕ) : ℝ) * (1 / (2 * (R : ℝ))) = 1 := by
      push_cast
      field_simp
    rw [he', Real.rpow_one]
  have hu : (U ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) = U ^ (2 - 1 / (R : ℝ)) := by
    rw [← Real.rpow_natCast_mul hU0.le]
    congr 1
    norm_num
    ring
  have hcomb : (X * U ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
      (X * T ^ (2 * R)) ^ (1 / (2 * (R : ℝ))) =
      X * U ^ (2 - 1 / (R : ℝ)) * T := by
    rw [Real.mul_rpow hX.le (sq_nonneg U), Real.mul_rpow hX.le (pow_nonneg hT _), ht, hu]
    calc
      _ = (X ^ (1 - 1 / (2 * (R : ℝ))) * X ^ (1 / (2 * (R : ℝ)))) *
          U ^ (2 - 1 / (R : ℝ)) * T := by ring
      _ = _ := by rw [← Real.rpow_add hX]; simp
  calc
    _ = (3 : ℝ) ^ (1 / 2 : ℝ) *
        ((X * U ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
          (X * T ^ (2 * R)) ^ (1 / (2 * (R : ℝ)))) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hXU.le,
        ← mul_assoc, mul_assoc ((3 : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_add hXU, he]
    _ = Real.sqrt 3 * X * U ^ (2 - 1 / (R : ℝ)) * T := by
      rw [hcomb, Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hT
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.sqrt_nonneg _) hX.le)
      have h := Real.rpow_le_rpow_of_exponent_le hU
        (show 2 - 1 / (R : ℝ) ≤ 2 by linarith [one_div_pos.mpr hR0])
      simpa only [Real.rpow_two] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_gram_of_energy_bounds {R : ℕ} (hR : 1 ≤ R)
    {Q F G Z B X U T : ℝ} (hF0 : 0 ≤ F) (hG0 : 0 ≤ G) (hZ0 : 0 ≤ Z)
    (hB : 0 ≤ B) (hX : 0 < X) (hU : 1 ≤ U) (hT : 0 ≤ T)
    (hblock : Q ^ (1 / (2 * (R : ℝ))) ≤ B)
    (hF : F ≤ X * U ^ 2) (hG : G ≤ X * U ^ 2) (hZ : Z ≤ X * T ^ (2 * R)) :
    Q ^ (1 / (2 * (R : ℝ))) * (3 * G) ^ (1 / 2 : ℝ) *
      F ^ ((1 - 1 / (R : ℝ)) / 2) * Z ^ (1 / (2 * (R : ℝ))) ≤
        B * Real.sqrt 3 * X * U ^ 2 * T := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := lt_of_lt_of_le zero_lt_one hR1
  have htheta : 0 ≤ (1 - 1 / (R : ℝ)) / 2 := by
    have hh : 1 / (R : ℝ) ≤ 1 := (div_le_one hR0).mpr hR1
    linarith
  calc
    _ ≤ B * (3 * (X * U ^ 2)) ^ (1 / 2 : ℝ) *
        (X * U ^ 2) ^ ((1 - 1 / (R : ℝ)) / 2) *
        (X * T ^ (2 * R)) ^ (1 / (2 * (R : ℝ))) := by
      gcongr
    _ = B * ((3 * (X * U ^ 2)) ^ (1 / 2 : ℝ) *
        (X * U ^ 2) ^ ((1 - 1 / (R : ℝ)) / 2) *
        (X * T ^ (2 * R)) ^ (1 / (2 * (R : ℝ)))) := by ring
    _ ≤ B * (Real.sqrt 3 * X * U ^ 2 * T) :=
      mul_le_mul_of_nonneg_left (block_gram_scaling_bound hR hX hU hT) hB
    _ = _ := by ring
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geometric_rank_tail_le_exp {A a b c E : ℝ} (r : ℕ)
    (hAc : A ≤ Real.exp c) (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hab : a ≤ Real.exp (-b)) (hmargin : c + E + Real.log 2 ≤ b * r) :
    A * a ^ r / (1 - a) ≤ Real.exp (-E) := by
  have hden : 0 < 1 - a := by linarith
  have hp : a ^ r ≤ Real.exp (-b * r) := by
    calc
      _ ≤ Real.exp (-b) ^ r := pow_le_pow_left₀ ha hab r
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hnum : A * a ^ r ≤ Real.exp (-E) / 2 := by
    calc
      _ ≤ Real.exp c * Real.exp (-b * r) := mul_le_mul hAc hp (pow_nonneg ha _) (Real.exp_pos c).le
      _ = Real.exp (c - b * r) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-E - Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ Real.exp (-E) / 2 := hnum
    _ ≤ Real.exp (-E) * (1 - a) := by nlinarith [Real.exp_pos (-E)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem forest_rank_cutoff_tail {L C E b A a : ℝ} (N : ℕ)
    (hL : 2 ≤ L) (hC : 0 ≤ C) (hb : Real.log 2 ≤ b)
    (hN : 1 ≤ N) (hAb : A ≤ L ^ (C * ((N : ℝ) + 1)))
    (ha : 0 ≤ a) (hab : a ≤ Real.exp (-b)) :
    A * a ^ (Nat.ceil (((2 * C + E + 1) * N * Real.log L) / b)) / (1 - a) ≤
      L ^ (-(E * N)) := by
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hlog : 0 < Real.log L := Real.log_pos (by linarith)
  have hb0 : 0 < b := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le hb
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hceil := Nat.le_ceil (((2 * C + E + 1) * N * Real.log L) / b)
  have hprod : (2 * C + E + 1) * N * Real.log L ≤
      b * (Nat.ceil (((2 * C + E + 1) * N * Real.log L) / b) : ℝ) := by
    have h := (div_le_iff₀ hb0).mp hceil
    nlinarith
  have hlog2 : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  have hmargin : C * ((N : ℝ) + 1) * Real.log L + (E * N) * Real.log L + Real.log 2 ≤
      b * (Nat.ceil (((2 * C + E + 1) * N * Real.log L) / b) : ℝ) := by
    have hcN : 0 ≤ C * ((N : ℝ) - 1) * Real.log L := by positivity
    have hnlog : Real.log 2 ≤ (N : ℝ) * Real.log L := by nlinarith
    nlinarith
  have ha2 : a ≤ 1 / 2 := by
    calc
      a ≤ Real.exp (-b) := hab
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hAc : A ≤ Real.exp (C * ((N : ℝ) + 1) * Real.log L) := by
    simpa only [Real.rpow_def_of_pos hL0, mul_comm (Real.log L)] using hAb
  have h := geometric_rank_tail_le_exp
    (Nat.ceil (((2 * C + E + 1) * N * Real.log L) / b)) hAc ha ha2 hab hmargin
  simpa only [Real.rpow_def_of_pos hL0, neg_mul, mul_neg, mul_comm (Real.log L)] using h
end Bounty
end
section
open MeasureTheory
open scoped FourierTransform ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIISmoothRho (A t : ℝ) : ℝ :=
  Real.smoothTransition (t + A + 1) * Real.smoothTransition (A + 1 - t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIISmoothCutoff (A : ℝ) (active : Bool) (t : ℝ) : ℝ :=
  typeIISmoothRho A t *
    (if active then Real.smoothTransition t else 1 - Real.smoothTransition t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_rho_bounds (A t : ℝ) :
    0 ≤ typeIISmoothRho A t ∧ typeIISmoothRho A t ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · calc
      _ ≤ 1 * Real.smoothTransition (A + 1 - t) :=
        mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      _ ≤ 1 := by simpa using Real.smoothTransition.le_one (A + 1 - t)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_rho_eq_one {A t : ℝ} (ht : t ∈ Set.Icc (-A) A) :
    typeIISmoothRho A t = 1 := by
  unfold typeIISmoothRho
  rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
    Real.smoothTransition.one_of_one_le (by linarith [ht.2]), mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_rho_eq_zero {A t : ℝ} (ht : t ∉ Set.Icc (-A - 1) (A + 1)) :
    typeIISmoothRho A t = 0 := by
  unfold typeIISmoothRho
  by_cases hlo : t < -A - 1
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have hhi : A + 1 < t := lt_of_not_ge (fun h => ht ⟨le_of_not_gt hlo, h⟩)
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : A + 1 - t ≤ 0), mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_rho_contDiff (A : ℝ) : ContDiff ℝ ∞ (typeIISmoothRho A) := by
  unfold typeIISmoothRho
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_rho_hasCompactSupport (A : ℝ) : HasCompactSupport (typeIISmoothRho A) :=
  HasCompactSupport.intro isCompact_Icc (fun _ ht => typeII_smooth_rho_eq_zero ht)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_cutoff_contDiff (A : ℝ) (active : Bool) :
    ContDiff ℝ ∞ (typeIISmoothCutoff A active) := by
  cases active <;> unfold typeIISmoothCutoff <;> simp only [Bool.false_eq_true, if_false, if_true]
  · exact (typeII_smooth_rho_contDiff A).mul (contDiff_const.sub Real.smoothTransition.contDiff)
  · exact (typeII_smooth_rho_contDiff A).mul Real.smoothTransition.contDiff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_cutoff_hasCompactSupport (A : ℝ) (active : Bool) :
    HasCompactSupport (typeIISmoothCutoff A active) :=
  (typeII_smooth_rho_hasCompactSupport A).mul_right
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_cutoff_bounds (A t : ℝ) (active : Bool) :
    0 ≤ typeIISmoothCutoff A active t ∧ typeIISmoothCutoff A active t ≤ 1 := by
  have hr := typeII_smooth_rho_bounds A t
  have ht0 := Real.smoothTransition.nonneg t
  have ht1 := Real.smoothTransition.le_one t
  cases active <;> simp only [typeIISmoothCutoff, Bool.false_eq_true, if_false, if_true]
  · constructor
    · exact mul_nonneg hr.1 (by linarith)
    · calc
        _ ≤ typeIISmoothRho A t * 1 := mul_le_mul_of_nonneg_left (by linarith) hr.1
        _ ≤ 1 := by simpa using hr.2
  · constructor
    · exact mul_nonneg hr.1 ht0
    · calc
        _ ≤ typeIISmoothRho A t * 1 := mul_le_mul_of_nonneg_left ht1 hr.1
        _ ≤ 1 := by simpa using hr.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_cutoff_eq_transition {A t : ℝ} (active : Bool)
    (ht : t ∈ Set.Icc (-A) A) :
    typeIISmoothCutoff A active t =
      (if active then Real.smoothTransition t else 1 - Real.smoothTransition t) := by
  rw [typeIISmoothCutoff, typeII_smooth_rho_eq_one ht, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_complex_cutoff_contDiff (A : ℝ) (active : Bool) :
    ContDiff ℝ ∞ (fun t => (typeIISmoothCutoff A active t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (typeII_smooth_cutoff_contDiff A active)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_complex_cutoff_hasCompactSupport (A : ℝ) (active : Bool) :
    HasCompactSupport (fun t => (typeIISmoothCutoff A active t : ℂ)) :=
  (typeII_smooth_cutoff_hasCompactSupport A active).comp_left
    (g := fun x : ℝ => (x : ℂ)) (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIICutoffSchwartz (A : ℝ) (active : Bool) : SchwartzMap ℝ ℂ :=
  (typeII_complex_cutoff_hasCompactSupport A active).toSchwartzMap
    (typeII_complex_cutoff_contDiff A active)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIICutoffFourier (A : ℝ) (active : Bool) : SchwartzMap ℝ ℂ :=
  𝓕 (typeIICutoffSchwartz A active)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cutoff_fourier_integrable (A : ℝ) (active : Bool) :
    Integrable (typeIICutoffFourier A active) := (typeIICutoffFourier A active).integrable
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cutoff_fourier_inversion (A t : ℝ) (active : Bool) :
    (typeIISmoothCutoff A active t : ℂ) =
      ∫ ξ : ℝ, Complex.exp ((2 * Real.pi * ξ * t : ℝ) * Complex.I) *
        typeIICutoffFourier A active ξ := by
  have hi := congrArg (fun f : SchwartzMap ℝ ℂ => f t)
    (FourierPair.fourierInv_fourier_eq (E := SchwartzMap ℝ ℂ)
      (F := SchwartzMap ℝ ℂ) (typeIICutoffSchwartz A active))
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hi
  change (∫ ξ : ℝ, Complex.exp ((2 * Real.pi * inner ℝ ξ t : ℝ) * Complex.I) •
    typeIICutoffFourier A active ξ) = (typeIISmoothCutoff A active t : ℂ) at hi
  rw [← hi]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, smul_eq_mul]
  congr 2
  push_cast
  ring
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schwartz_norm_tail_le_moment (g : SchwartzMap ℝ ℂ) (M : ℕ)
    {R : ℝ} (hR : 0 < R) :
    (∫ x in {x : ℝ | R < ‖x‖}, ‖g x‖) ≤
      (∫ x : ℝ, ‖x‖ ^ M * ‖g x‖) / R ^ M := by
  have hs : MeasurableSet {x : ℝ | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hw := g.integrable_pow_mul volume M
  have hcomp :
      (∫ x in {x : ℝ | R < ‖x‖}, R ^ M * ‖g x‖) ≤
        ∫ x in {x : ℝ | R < ‖x‖}, ‖x‖ ^ M * ‖g x‖ := by
    apply setIntegral_mono_on (g.integrable.norm.const_mul (R ^ M)).integrableOn
      hw.integrableOn hs
    intro x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hx.le M) (norm_nonneg _)
  rw [integral_const_mul] at hcomp
  have hwhole : (∫ x in {x : ℝ | R < ‖x‖}, ‖x‖ ^ M * ‖g x‖) ≤
      ∫ x : ℝ, ‖x‖ ^ M * ‖g x‖ := by
    exact setIntegral_le_integral hw
      (Filter.Eventually.of_forall (fun x => mul_nonneg (pow_nonneg (norm_nonneg x) M)
        (norm_nonneg (g x))))
  apply (le_div_iff₀ (pow_pos hR M)).2
  calc
    _ = R ^ M * (∫ x in {x : ℝ | R < ‖x‖}, ‖g x‖) := mul_comm _ _
    _ ≤ _ := hcomp.trans hwhole
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schwartz_norm_rapid_tail (g : SchwartzMap ℝ ℂ) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∫ x in {x : ℝ | R < ‖x‖}, ‖g x‖) ≤ C * R ^ (-(M : ℝ)) := by
  let I : ℝ := ∫ x : ℝ, ‖x‖ ^ M * ‖g x‖
  have hI : 0 ≤ I := integral_nonneg (fun x =>
    mul_nonneg (pow_nonneg (norm_nonneg x) M) (norm_nonneg (g x)))
  refine ⟨I + 1, by linarith, ?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  calc
    _ ≤ I / R ^ M := schwartz_norm_tail_le_moment g M hRpos
    _ ≤ (I + 1) / R ^ M := div_le_div_of_nonneg_right (by linarith) (pow_nonneg hRpos.le M)
    _ = (I + 1) * R ^ (-(M : ℝ)) := by
      rw [Real.rpow_neg hRpos.le, Real.rpow_natCast, div_eq_mul_inv]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_finset_product_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ C) (hg : ∀ i ∈ s, ‖g i‖ ≤ C)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ s.card * ε * C ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, ‖f i‖ ≤ C := fun i hi => hf i (mem_insert_of_mem hi)
    have hgs : ∀ i ∈ s, ‖g i‖ ≤ C := fun i hi => hg i (mem_insert_of_mem hi)
    have hes : ∀ i ∈ s, ‖f i - g i‖ ≤ ε := fun i hi => he i (mem_insert_of_mem hi)
    have hp : ‖∏ i ∈ s, g i‖ ≤ C ^ s.card := by
      rw [norm_prod]
      calc
        _ ≤ ∏ _i ∈ s, C := prod_le_prod₀ (fun i _ => norm_nonneg (g i)) hgs
        _ = _ := by simp
    rw [prod_insert ha, prod_insert ha]
    have hid : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) +
          (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [hid]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    have hb := add_le_add
      (mul_le_mul (hf a (mem_insert_self a s)) (ih hfs hgs hes)
        (norm_nonneg _) hC)
      (mul_le_mul (he a (mem_insert_self a s)) hp (norm_nonneg _) hε)
    apply hb.trans
    rw [card_insert_of_notMem ha]
    cases hn : s.card with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
      ring_nf
      exact le_rfl
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_P_harmonic_term_nonneg (c L : ℝ) {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ candidatePHarmonicTerm c L q n := by
  apply div_nonneg
  · exact marked_divisor_weight_nonneg _ _ hq _ _
      (fun _ _ => sum_nonneg (fun _ _ => by positivity)) _
  · exact Nat.cast_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_finite_P_tail_le {c L q : ℝ} (hcL : 0 ≤ c*L) (hq : 0 ≤ q)
    (X : ℝ) (S : Finset ℕ)
    (hsupport : ∀ p ∈ S, p ∈ Nat.factoredNumbers
      ((candidatePIndices c L).biUnion (candidatePBand (c*L))))
    (hcut : ∀ p ∈ S, X ≤ (p : ℝ)) :
    (∑ p ∈ S, candidatePWeight c L q p / (p : ℝ)) ≤
      candidateMarkedSmoothTail c L q 1 X := by
  classical
  let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
  let T : Finset (Nat.factoredNumbers P) := S.subtype (fun p => p ∈ Nat.factoredNumbers P)
  have hbig : Summable (fun p : Nat.factoredNumbers P =>
      if X ≤ (p.val : ℝ) then candidatePHarmonicTerm c L q p.val else 0) := by
    simpa only [Set.indicator, Set.mem_ofPred_eq] using!
      (candidate_P_harmonic_summable hcL q).indicator {p | X ≤ (p.val : ℝ)}
  calc
    _ = ∑ p ∈ S, candidatePHarmonicTerm c L q p := by
      apply sum_congr rfl
      intro p hp
      exact candidate_P_weight_harmonic c L q (Nat.ne_zero_of_mem_factoredNumbers (hsupport p hp))
    _ = ∑ p ∈ T, candidatePHarmonicTerm c L q p.val := by
      symm
      exact sum_subtype_of_mem _ hsupport
    _ = ∑ p ∈ T, if X ≤ (p.val : ℝ) then candidatePHarmonicTerm c L q p.val else 0 := by
      apply sum_congr rfl
      intro p hp
      exact (if_pos (hcut p.val (mem_subtype.mp hp))).symm
    _ ≤ ∑' p : Nat.factoredNumbers P,
        if X ≤ (p.val : ℝ) then candidatePHarmonicTerm c L q p.val else 0 := by
      apply hbig.sum_le_tsum
      intro p hp
      split_ifs
      · exact candidate_P_harmonic_term_nonneg c L hq p.val
      · rfl
    _ = candidateMarkedSmoothTail c L q 1 X := rfl
end Bounty
end
end
