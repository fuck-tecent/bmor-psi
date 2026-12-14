import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRough
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Prop1And2

open scoped BigOperators Classical
open Finset

namespace Chen1978

/-!
# Final Bridge from `H_lim (22 / 10) ≥ 210 / 10000` to Chen (1978) `3.9171`

Converts the double-sieve improvement `H_lim (22 / 10) ≥ 210 / 10000` into the
exact frozen Goldbach upper-bound theorem with constant `39171 / 10000`.
-/

/-- Explicit closed form for `Theta N []`. -/
lemma Theta_nil_eq {N : ℕ} (hN : 4 ≤ N) :
    Theta N [] =
      (4 / (1 - 2 * δ₀)) * (2 * ChenCore.singularFactor N 1) *
        (ChenCore.li2 (N : ℝ) / Real.log (N : ℝ)) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  unfold Theta
  have hsum : ∑ d ∈ Finset.Icc 1 N,
      sigmaWeight N [] d * ChenCore.singularFactor N d /
        ((d.totient : ℝ) * Real.log (dBar N d)) =
      ChenCore.singularFactor N 1 / Real.log (Qlevel N) := by
    rw [Finset.sum_eq_single 1]
    · simp [sigmaWeight, dBar]
    · intro d _ hd1; simp [sigmaWeight, hd1]
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) h1
  rw [hsum]
  have hlogQ : Real.log (Qlevel N) = ((1 / 2 : ℝ) - δ₀) * Real.log (N : ℝ) := by
    unfold Qlevel
    exact Real.log_rpow hNpos _
  rw [hlogQ]
  have hδ1 : (1 - 2 * δ₀) ≠ 0 := by unfold δ₀; norm_num
  have hδ2 : ((1 / 2 : ℝ) - δ₀) ≠ 0 := by unfold δ₀; norm_num
  field_simp [hlogN.ne', hδ1, hδ2]

/-- Every Goldbach prime pair `(p, N - p)` with `p ∤ N` and `N - p ≥ z` is counted in
`siftCount N 1 z`, so `r(N) ≤ siftCount N 1 z + z + Nat.log 2 N + 2`. -/
lemma goldbach_card_le_siftCount_add {N : ℕ} (hN : 4 ≤ N) (_hEven : Even N)
    {z : ℝ} (hz : 2 ≤ z) :
    (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
      siftCount N 1 z + z + (Nat.log 2 N : ℝ) + 2 := by
  set G : Finset ℕ := (Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))
  set G_dvd : Finset ℕ := G.filter (fun p : ℕ => p ∣ N)
  set G_small : Finset ℕ := G.filter (fun p : ℕ => ¬ p ∣ N ∧ ((N - p : ℕ) : ℝ) < z)
  set G_main : Finset ℕ := G.filter (fun p : ℕ => ¬ p ∣ N ∧ z ≤ ((N - p : ℕ) : ℝ))
  have hcov : G ⊆ G_dvd ∪ (G_small ∪ G_main) := by
    intro p hp
    by_cases hdvd : p ∣ N
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hdvd⟩)
    · rcases lt_or_ge ((N - p : ℕ) : ℝ) z with hlt | hge
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hdvd, hlt⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hdvd, hge⟩))
  have hcard_tot : G.card ≤ G_dvd.card + G_small.card + G_main.card := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le G_dvd (G_small ∪ G_main)
    have h3 := Finset.card_union_le G_small G_main
    omega
  -- Bound `G_dvd.card ≤ Nat.log 2 N`
  have hdvd_le : G_dvd.card ≤ Nat.log 2 N := by
    have hsub : G_dvd ⊆ N.primeFactors := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpG, hpdvd⟩
      have hpP : p.Prime := (Finset.mem_filter.mp hpG).2.1
      exact Nat.mem_primeFactors.mpr ⟨hpP, hpdvd, by omega⟩
    exact (Finset.card_le_card hsub).trans (SieveDirect.primeFactors_card_le_log2 (by omega))
  -- Bound `G_small.card ≤ ⌊z⌋₊ + 1`
  have hsmall_le : (G_small.card : ℝ) ≤ z + 1 := by
    have hinj : Set.InjOn (fun p : ℕ => N - p) (G_small : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 : p₁ ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2
      have h2 : p₂ ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2
      omega
    have hmaps : Finset.image (fun p : ℕ => N - p) G_small ⊆ Finset.range (Nat.floor z + 1) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      have hlt : ((N - p : ℕ) : ℝ) < z := (Finset.mem_filter.mp hp).2.2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hlt.le))
    have hc : G_small.card ≤ Nat.floor z + 1 := by
      calc G_small.card
          = (Finset.image (fun p : ℕ => N - p) G_small).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Nat.floor z + 1)).card := Finset.card_le_card hmaps
        _ = Nat.floor z + 1 := Finset.card_range _
    have hfl : (Nat.floor z : ℝ) ≤ z := Nat.floor_le (by linarith)
    have hcR : (G_small.card : ℝ) ≤ (Nat.floor z : ℝ) + 1 := by exact_mod_cast hc
    linarith
  -- Bound `G_main.card ≤ siftCount N 1 z`
  have hmain_le : (G_main.card : ℝ) ≤ siftCount N 1 z := by
    set S_sift : Finset ℕ :=
      ((candSet N).filter (fun m => 1 ∣ m)).filter
        (fun m => ∀ q ∈ ChenCore.siftPrimes N 1 z, ¬ q ∣ m)
    have hsift_eq : siftCount N 1 z = (S_sift.card : ℝ) := by
      unfold siftCount BuchstabSwitching.sieveCount
      simp [S_sift]
    rw [hsift_eq]
    have hinj : Set.InjOn (fun p : ℕ => N - p) (G_main : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have h1 : p₁ ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1).2
      have h2 : p₂ ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).1).2
      omega
    have hmaps : Finset.image (fun p : ℕ => N - p) G_main ⊆ S_sift := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hpG, hpndvd, hge⟩
      rcases Finset.mem_filter.mp hpG with ⟨hpIcc, hpP, hmpP⟩
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hpIcc).1
      have hpN : p ≤ N := (Finset.mem_Icc.mp hpIcc).2
      have hmp2 : 2 ≤ N - p := hmpP.two_le
      have hpN2 : p ≤ N - 2 := by omega
      have hcand : N - p ∈ candSet N := by
        unfold candSet ChenCore.shiftedCand ChenCore.candPrimes
        refine Finset.mem_image.mpr ⟨p, ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, hpN2⟩, hpP, ?_, hpndvd⟩
        change p % 1 = 0
        exact Nat.mod_one p
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hcand, one_dvd _⟩, ?_⟩
      intro q hq hqdvd
      rcases Finset.mem_filter.mp hq with ⟨hqr, hqP, _, _⟩
      have hqlt : (q : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_range.mp hqr)
      have hq_eq : q = N - p := (Nat.prime_dvd_prime_iff_eq hqP hmpP).mp hqdvd
      rw [hq_eq] at hqlt
      linarith
    have hc : G_main.card ≤ S_sift.card := by
      calc G_main.card
          = (Finset.image (fun p : ℕ => N - p) G_main).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ S_sift.card := Finset.card_le_card hmaps
    exact_mod_cast hc
  have htotR : (G.card : ℝ) ≤ (G_dvd.card : ℝ) + (G_small.card : ℝ) + (G_main.card : ℝ) := by
    exact_mod_cast hcard_tot
  have hdvdR : (G_dvd.card : ℝ) ≤ (Nat.log 2 N : ℝ) := by exact_mod_cast hdvd_le
  linarith

private lemma prod_le_one_of_bounds {s : Finset ℕ} {f : ℕ → ℝ}
    (h0 : ∀ p ∈ s, 0 ≤ f p) (h1 : ∀ p ∈ s, f p ≤ 1) : ∏ p ∈ s, f p ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have hfa1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
    have hpt1 : ∏ p ∈ t, f p ≤ 1 :=
      ih (fun p hp => h0 p (Finset.mem_insert_of_mem hp))
         (fun p hp => h1 p (Finset.mem_insert_of_mem hp))
    have hpt0 : 0 ≤ ∏ p ∈ t, f p :=
      Finset.prod_nonneg fun p hp => h0 p (Finset.mem_insert_of_mem hp)
    nlinarith

private lemma one_le_prod_of_ge_one {s : Finset ℕ} {f : ℕ → ℝ}
    (h1 : ∀ p ∈ s, 1 ≤ f p) : 1 ≤ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hfa1 : 1 ≤ f a := h1 a (Finset.mem_insert_self a t)
    have hpt1 : 1 ≤ ∏ p ∈ t, f p := ih fun p hp => h1 p (Finset.mem_insert_of_mem hp)
    nlinarith

/-- Lower bound `sing ≥ 1` for the truncated singular series (`N ≥ 16`). -/
lemma truncated_sing_ge_one {N : ℕ} (hN : 16 ≤ N) :
    let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)))
    let sing : ℝ :=
      2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
          (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
            (((p : ℝ) - 1) / ((p : ℝ) - 2)))
    (1 : ℝ) ≤ sing := by
  intro P sing
  have hP3 : 3 ≤ P := le_max_left 3 _
  have hprod1_ge : ChenCore.twinConst ≤
      ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
    have hP_eq : (Finset.Icc 3 P).filter Nat.Prime =
        (Finset.range (P + 1)).filter (fun p => p.Prime ∧ 2 < p) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨h3, hP⟩, hp⟩; exact ⟨by omega, hp, by omega⟩
      · rintro ⟨hP, hp, h2⟩; exact ⟨⟨by omega, by omega⟩, hp⟩
    rw [hP_eq]
    have hle : ∀ n : ℕ, ∏ p ∈ (Finset.range (P + 1 + n)).filter (fun p => p.Prime ∧ 2 < p),
          (1 - 1 / (((p : ℝ) - 1) ^ 2)) ≤
        ∏ p ∈ (Finset.range (P + 1)).filter (fun p => p.Prime ∧ 2 < p),
          (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
      intro n
      set A := (Finset.range (P + 1)).filter (fun p => p.Prime ∧ 2 < p)
      set B := (Finset.range (P + 1 + n)).filter (fun p => p.Prime ∧ 2 < p)
      have hAB : A ⊆ B := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hr, hpr⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), hpr⟩
      rw [← Finset.prod_sdiff hAB]
      have hA_nn : 0 ≤ ∏ p ∈ A, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := Finset.prod_nonneg fun p hp => by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have h2 : 2 < p := (Finset.mem_filter.mp hp).2.2
          exact_mod_cast (by omega : 3 ≤ p)
        have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
        linarith
      have hdiff_le1 : ∏ p ∈ B \ A, (1 - 1 / (((p : ℝ) - 1) ^ 2)) ≤ 1 :=
        prod_le_one_of_bounds (fun p hp => by
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            have h2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2
            exact_mod_cast (by omega : 3 ≤ p)
          have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
            rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
          linarith) (fun p _ => by
          have : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
          linarith)
      nlinarith
    have htend : Filter.Tendsto (fun n : ℕ =>
        ∏ p ∈ (Finset.range (P + 1 + n)).filter (fun p => p.Prime ∧ 2 < p),
          (1 - 1 / (((p : ℝ) - 1) ^ 2))) Filter.atTop (nhds ChenCore.twinConst) := by
      have hshift : Filter.Tendsto (fun n : ℕ => P + 1 + n) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun n => Nat.le_add_left n (P + 1)) Filter.tendsto_id
      exact tendsto_twinConst_partial_nat.comp hshift
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hprod2_ge : (1 : ℝ) ≤
      ∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
        (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
    one_le_prod_of_ge_one fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      rw [one_le_div (by linarith)]
      linarith
  have htc_ge : (1 / 2 : ℝ) ≤ ChenCore.twinConst := by
    have h1 := ChenCore.singularFactor_ge_half 1 1
    unfold ChenCore.singularFactor at h1
    simpa using h1
  dsimp [sing]
  have h2p : (1 : ℝ) ≤ 2 * ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
    linarith
  nlinarith

/-- Master bridge: `H_lim (22 / 10) ≥ 210 / 10000` implies the exact frozen Chen (1978) theorem. -/
theorem chen_1978_from_H_22 (h22 : (210 : ℝ) / 10000 ≤ H_lim (22 / 10)) :
    ∀ (ε : ℝ), 0 < ε →
      ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
          let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)))
          let sing : ℝ :=
            2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
                (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
                  (((p : ℝ) - 1) / ((p : ℝ) - 2)))
          (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
            (((39171 : ℝ) / 10000) + ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) := by
  intro ε hε
  have hH0_ge : (210 : ℝ) / 10000 ≤ H_k 0 (22 / 10) :=
    h22.trans (H_lim_le_H_k 0 (by norm_num) (by norm_num))
  obtain ⟨N_H, hNH_ge⟩ := exists_N0_H_kN_ge 0 (by norm_num : (1 : ℝ) ≤ 22 / 10)
    (by norm_num : (22 / 10 : ℝ) ≤ 10) (by norm_num : (0 : ℝ) < 1 / 100000)
  have hHkN_ge : (2099 : ℝ) / 100000 ≤ H_kN 0 N_H (22 / 10) := by
    have := hNH_ge N_H le_rfl; linarith
  set η : ℝ := 1 / 50000
  have hη : 0 < η := by dsimp [η]; norm_num
  obtain ⟨N_sing, hNsing16, hNsing⟩ := singularFactor_le_truncated_sing hη
  obtain ⟨N_li, hNli4, hNli⟩ := SieveDirect.li2_ratio_asymp hη
  obtain ⟨N_log, hNlog4, hNlog⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := ε / 4) (α := 1 / 2) (by positivity) (by norm_num) 3
  obtain ⟨N_z, hNz4, hNz⟩ := SieveDirect.exists_nat_log_pow_le_rpow
    (c := ε / 4) (α := 1 / 2) (by positivity) (by norm_num) 2
  set N₀ : ℕ := max (max 16 (max N_H (max N_sing N_li))) (max (max N_log N_z) 256)
  refine ⟨N₀, (le_max_left _ _).trans (le_max_left _ _), fun N hN h2N => ?_⟩
  intro P sing
  have hN16 : 16 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN256 : 256 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN4 : 4 ≤ N := by omega
  have hEven : Even N := even_iff_two_dvd.mpr h2N
  have hN_H : N_H ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hN
  have hN_sing : N_sing ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hN
  have hN_li : N_li ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))).trans hN
  have hN_log : N_log ≤ N :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hN_z : N_z ≤ N :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set z : ℝ := (Qlevel N) ^ (1 / (22 / 10 : ℝ))
  have hz_eq : z = (N : ℝ) ^ (((1 / 2 : ℝ) - δ₀) * (1 / (22 / 10 : ℝ))) := by
    unfold z Qlevel
    rw [← Real.rpow_mul hNpos.le]
  have hz_ge2 : 2 ≤ z := by
    rw [hz_eq]
    have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (N : ℝ) := by norm_num; exact_mod_cast hN256
    have hexp : (1 / 8 : ℝ) ≤ ((1 / 2 : ℝ) - δ₀) * (1 / (22 / 10 : ℝ)) := by unfold δ₀; norm_num
    calc (2 : ℝ) = ((2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (N : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h256 (by norm_num)
      _ ≤ (N : ℝ) ^ (((1 / 2 : ℝ) - δ₀) * (1 / (22 / 10 : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le hN1 hexp
  have hz_le_sqrt : z ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hz_eq]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by unfold δ₀; norm_num)
  -- Step 1: Double sieve upper bound on `Phi N [] (22 / 10) = siftCount N 1 z`
  have hPhi_eq : Phi N [] (22 / 10) = siftCount N 1 z := by
    unfold Phi
    rw [Finset.sum_eq_single 1]
    · simp [sigmaWeight, dBar, z]
    · intro d _ hd1; simp [sigmaWeight, hd1]
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h1
  have hTh_pos : 0 < Theta N [] := Theta_empty_pos hN4
  have hPhi_le : Phi N [] (22 / 10) ≤ (A_sieve (22 / 10) - H_kN 0 N_H (22 / 10)) * Theta N [] :=
    Phi_le_of_H_kN (by norm_num) (by norm_num) hN_H hEven (FactorSpec.empty 0 N) hTh_pos
  have hA22 : A_sieve (22 / 10) = 1 :=
    BjsBridge.u_F_on_zero_three (by norm_num) (by norm_num)
  rw [hPhi_eq, hA22] at hPhi_le
  have hsift_le : siftCount N 1 z ≤ (1 - (2099 : ℝ) / 100000) * Theta N [] :=
    hPhi_le.trans (mul_le_mul_of_nonneg_right (by linarith) hTh_pos.le)
  -- Step 2: Evaluate `Theta N []` against `sing * N / (log N)^2`
  have hsing_ge1 : (1 : ℝ) ≤ sing := truncated_sing_ge_one hN16
  have hsing_pos : 0 < sing := by linarith
  have hsf_le : 2 * ChenCore.singularFactor N 1 ≤ (1 + η) * sing := hNsing N hN_sing
  have hli_le : ChenCore.li2 (N : ℝ) ≤ (1 + η) * ((N : ℝ) / Real.log (N : ℝ)) := by
    have h1 := (abs_le.mp (hNli N hN_li)).2
    have hsc : 0 < (N : ℝ) / Real.log (N : ℝ) := div_pos hNpos hlogN
    have h2 := (div_le_iff₀ hsc).mp (by linarith : ChenCore.li2 (N : ℝ) / ((N : ℝ) / Real.log (N : ℝ)) ≤ 1 + η)
    exact h2
  have hTh_le : Theta N [] ≤
      (4 / (1 - 2 * δ₀)) * (1 + η) ^ 2 * (sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
    rw [Theta_nil_eq hN4]
    have hli_div : ChenCore.li2 (N : ℝ) / Real.log (N : ℝ) ≤
        (1 + η) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      have h1 := div_le_div_of_nonneg_right hli_le hlogN.le
      have h2 : (1 + η) * ((N : ℝ) / Real.log (N : ℝ)) / Real.log (N : ℝ) =
          (1 + η) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      linarith
    have h4pos : 0 < 4 / (1 - 2 * δ₀) := by unfold δ₀; norm_num
    have hsf_nn : 0 ≤ 2 * ChenCore.singularFactor N 1 := by
      have := ChenCore.singularFactor_pos N 1; linarith
    have hmul : (2 * ChenCore.singularFactor N 1) * (ChenCore.li2 (N : ℝ) / Real.log (N : ℝ)) ≤
        ((1 + η) * sing) * ((1 + η) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)) :=
      mul_le_mul hsf_le hli_div (div_nonneg (PrimeBV.li2_nonneg _) hlogN.le) (by positivity)
    have hmul' := mul_le_mul_of_nonneg_left hmul h4pos.le
    calc (4 / (1 - 2 * δ₀)) * (2 * ChenCore.singularFactor N 1) * (ChenCore.li2 (N : ℝ) / Real.log (N : ℝ))
        = (4 / (1 - 2 * δ₀)) * ((2 * ChenCore.singularFactor N 1) * (ChenCore.li2 (N : ℝ) / Real.log (N : ℝ))) := by ring
      _ ≤ (4 / (1 - 2 * δ₀)) * (((1 + η) * sing) * ((1 + η) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2))) := hmul'
      _ = (4 / (1 - 2 * δ₀)) * (1 + η) ^ 2 * (sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
  have hconst_le : (1 - (2099 : ℝ) / 100000) * ((4 / (1 - 2 * δ₀)) * (1 + η) ^ 2) ≤
      (39171 : ℝ) / 10000 := by
    unfold δ₀ η; norm_num
  have hmain_bound : siftCount N 1 z ≤
      ((39171 : ℝ) / 10000) * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have h1 := hsift_le.trans (mul_le_mul_of_nonneg_left hTh_le (by norm_num))
    have hsc_nn : 0 ≤ sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
    have h2 : (1 - (2099 : ℝ) / 100000) * ((4 / (1 - 2 * δ₀)) * (1 + η) ^ 2 *
        (sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2)) =
        ((1 - (2099 : ℝ) / 100000) * ((4 / (1 - 2 * δ₀)) * (1 + η) ^ 2)) *
        (sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
    have h3 : ((39171 : ℝ) / 10000) * (sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
        ((39171 : ℝ) / 10000) * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    calc siftCount N 1 z
        ≤ (1 - (2099 : ℝ) / 100000) * ((4 / (1 - 2 * δ₀)) * (1 + η) ^ 2 *
            (sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2)) := h1
      _ = ((1 - (2099 : ℝ) / 100000) * ((4 / (1 - 2 * δ₀)) * (1 + η) ^ 2)) *
            (sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := h2
      _ ≤ ((39171 : ℝ) / 10000) * (sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hconst_le hsc_nn
      _ = ((39171 : ℝ) / 10000) * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := h3
  -- Step 3: Bound the small tail `z + Nat.log 2 N + 2 ≤ ε * sing * N / (log N)^2`
  have htail_bound : z + (Nat.log 2 N : ℝ) + 2 ≤
      ε * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hN_half_sq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hz_term : z + 2 ≤ (ε / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have hz2 : z + 2 ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
      have h1 := hNz N hN_z
      have hlog2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlogN
      rw [le_div_iff₀ hlog2_pos]
      calc (z + 2) * (Real.log (N : ℝ)) ^ 2
          ≤ (2 * (N : ℝ) ^ (1 / 2 : ℝ)) * (ε / 4 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hz2 h1 (sq_nonneg _) (by positivity)
        _ = (ε / 2) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = (ε / 2) * (N : ℝ) := by rw [hN_half_sq]
    have hlog_term : (Nat.log 2 N : ℝ) ≤ (ε / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hnatlog : (Nat.log 2 N : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have h1 := SieveDirect.nat_log2_le_real_log_div (by omega : 2 ≤ N)
        have h2 : Real.log (N : ℝ) / Real.log 2 ≤ Real.log (N : ℝ) / (1 / 2) :=
          div_le_div_of_nonneg_left hlogN.le (by norm_num) hlog2_gt.le
        linarith
      have h1 := hNlog N hN_log
      have hlog2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlogN
      rw [le_div_iff₀ hlog2_pos]
      have hNhalf_le : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans (by simp)
      calc (Nat.log 2 N : ℝ) * (Real.log (N : ℝ)) ^ 2
          ≤ (2 * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hnatlog hlog2_pos.le
        _ = 2 * (Real.log (N : ℝ)) ^ 3 := by ring
        _ ≤ 2 * (ε / 4 * (N : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (ε / 2) * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
        _ ≤ (ε / 2) * (N : ℝ) := mul_le_mul_of_nonneg_left hNhalf_le (by positivity)
    have hsum_eps : z + (Nat.log 2 N : ℝ) + 2 ≤ ε * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      calc z + (Nat.log 2 N : ℝ) + 2
          ≤ (ε / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
            (ε / 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by linarith
        _ = ε * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    have hsing_mul : ε * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        ε * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hsing_ge1
        (div_nonneg (mul_nonneg hε.le hNpos.le) (sq_nonneg (Real.log (N : ℝ))))
      have h2 : 1 * (ε * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) = ε * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
      have h3 : sing * (ε * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
          ε * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
      linarith
    exact hsum_eps.trans hsing_mul
  -- Step 4: Combine
  have hcard := goldbach_card_le_siftCount_add hN4 hEven hz_ge2
  have hcombine : (((39171 : ℝ) / 10000) * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) +
      (ε * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
      (((39171 : ℝ) / 10000) + ε) * sing * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  linarith

end Chen1978
