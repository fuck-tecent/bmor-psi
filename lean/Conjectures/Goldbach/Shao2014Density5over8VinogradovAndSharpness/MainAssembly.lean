import Mathlib
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Sharpness
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Transference
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.LocalLemmas
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.Local5over8
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.PollardTransference
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.PrimeRestriction
import Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness.MajorantFourier

namespace Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness

open Finset Filter
open scoped BigOperators Topology

noncomputable section

/-- Existence of a prime in (Y, (1 + γ) Y] for all sufficiently large Y, from GRH PNT. -/
private lemma exists_prime_short_interval (γ : ℝ) (hγ : 0 < γ) :
    ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∃ M : ℕ, M.Prime ∧ Y < M ∧ (M : ℝ) ≤ (1 + γ) * (Y : ℝ) := by
  have hpi : Tendsto (fun X : ℕ => (piTotal X : ℝ) / ((X : ℝ) / Real.log (X : ℝ))) atTop (nhds 1) := by
    have h1 := tendsto_piAP_div_x_div_log 1 1 (by decide) (by decide)
    simp only [piAP_one_eq_piTotal, Nat.totient_one, Nat.cast_one, div_one] at h1
    exact h1
  let δ : ℝ := min (1 / 16) (γ / 16)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hpi δ hδ)
  -- For Y large enough, log((1 + γ) Y) / log Y <= 1 + min (1 / 16) (γ / 16).
  let μ : ℝ := min (1 / 16) (γ / 16)
  have hμ : 0 < μ := lt_min (by norm_num) (by positivity)
  have hlog_lim : Tendsto (fun Y : ℕ => Real.log ((1 + γ) * (Y : ℝ)) / Real.log (Y : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun Y : ℕ => 1 + Real.log (1 + γ) / Real.log (Y : ℝ)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with Y hY
    have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
    have hlogY : Real.log (Y : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < Y by omega))).ne'
    rw [Real.log_mul (by linarith) hYpos.ne', add_div, div_self hlogY]
    ring
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    (hlog_lim.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + μ)))
  let Y₀ : ℕ := max (max X₁ X₂) (max 10 (⌈8 / γ⌉₊ + 4))
  refine ⟨Y₀, by omega, fun Y hY => ?_⟩
  have hYX1 : X₁ ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hYX2 : X₂ ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hY10 : 10 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hYγ : 8 / γ ≤ (Y : ℝ) := by
    have : ⌈8 / γ⌉₊ ≤ Y := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  let Z : ℕ := ⌊(1 + γ) * (Y : ℝ)⌋₊
  have hZ_ge_Y : Y ≤ Z := Nat.le_floor (by nlinarith)
  have hZ_gt : (1 + γ / 2) * (Y : ℝ) ≤ (Z : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 + γ) * (Y : ℝ))
    have hγY : 8 ≤ γ * (Y : ℝ) := by linarith [(div_le_iff₀ hγ).mp hYγ]
    linarith
  have hZ_le : (Z : ℝ) ≤ (1 + γ) * (Y : ℝ) := Nat.floor_le (by positivity)
  have hZpos : (0 : ℝ) < (Z : ℝ) := by linarith
  have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hdY := hX₁ Y hYX1
  have hdZ := hX₁ Z (le_trans hYX1 hZ_ge_Y)
  rw [Real.dist_eq] at hdY hdZ
  have hpiY_ub : (piTotal Y : ℝ) ≤ (1 + δ) * ((Y : ℝ) / Real.log (Y : ℝ)) := by
    have h1 := (abs_lt.mp hdY).2
    have h2 : (piTotal Y : ℝ) / ((Y : ℝ) / Real.log (Y : ℝ)) ≤ 1 + δ := by linarith
    exact (div_le_iff₀ (div_pos hYpos hlogY_pos)).mp h2
  have hpiZ_lb : (1 - δ) * ((Z : ℝ) / Real.log (Z : ℝ)) ≤ (piTotal Z : ℝ) := by
    have h1 := (abs_lt.mp hdZ).1
    have h2 : 1 - δ ≤ (piTotal Z : ℝ) / ((Z : ℝ) / Real.log (Z : ℝ)) := by linarith
    exact (le_div_iff₀ (div_pos hZpos hlogZ_pos)).mp h2
  have hlogZ_le : Real.log (Z : ℝ) ≤ (1 + μ) * Real.log (Y : ℝ) := by
    have h1 : Real.log (Z : ℝ) ≤ Real.log ((1 + γ) * (Y : ℝ)) := Real.log_le_log hZpos hZ_le
    have h2 := (div_lt_iff₀ hlogY_pos).mp (hX₂ Y hYX2)
    linarith
  have hpiY_lt_Z : piTotal Y < piTotal Z := by
    have hR : (piTotal Y : ℝ) < (piTotal Z : ℝ) := by
      have hδ1 : δ ≤ γ / 16 := min_le_right _ _
      have hδ2 : δ ≤ 1 / 16 := min_le_left _ _
      have hμ1 : μ ≤ γ / 16 := min_le_right _ _
      have hμ2 : μ ≤ 1 / 16 := min_le_left _ _
      have hstep : (1 + δ) * (1 + μ) < (1 - δ) * (1 + γ / 2) := by
        nlinarith
      have h1 : (1 + δ) * ((Y : ℝ) / Real.log (Y : ℝ)) <
          (1 - δ) * ((1 + γ / 2) * (Y : ℝ) / ((1 + μ) * Real.log (Y : ℝ))) := by
        have hmul := mul_lt_mul_of_pos_right hstep (div_pos hYpos (mul_pos (by positivity : (0 : ℝ) < 1 + μ) hlogY_pos))
        have hL : (1 + δ) * (1 + μ) * ((Y : ℝ) / ((1 + μ) * Real.log (Y : ℝ))) =
            (1 + δ) * ((Y : ℝ) / Real.log (Y : ℝ)) := by
          have h1μ : (1 + μ) ≠ 0 := by positivity
          field_simp [h1μ, hlogY_pos.ne']
        have hR' : (1 - δ) * (1 + γ / 2) * ((Y : ℝ) / ((1 + μ) * Real.log (Y : ℝ))) =
            (1 - δ) * ((1 + γ / 2) * (Y : ℝ) / ((1 + μ) * Real.log (Y : ℝ))) := by ring
        rw [hL, hR'] at hmul
        exact hmul
      have h2 : (1 - δ) * ((1 + γ / 2) * (Y : ℝ) / ((1 + μ) * Real.log (Y : ℝ))) ≤
          (1 - δ) * ((Z : ℝ) / Real.log (Z : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact div_le_div₀ (by positivity) hZ_gt hlogZ_pos hlogZ_le
      linarith
    exact_mod_cast hR
  -- Extract a prime M in (Y, Z].
  have hsub : (Finset.Icc 1 Y).filter Nat.Prime ⊆ (Finset.Icc 1 Z).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 hZ_ge_Y⟩, hp.2⟩
  have hne : (((Finset.Icc 1 Z).filter Nat.Prime) \ ((Finset.Icc 1 Y).filter Nat.Prime)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hcard_lt : ((Finset.Icc 1 Y).filter Nat.Prime).card <
        ((Finset.Icc 1 Z).filter Nat.Prime).card := hpiY_lt_Z
    omega
  obtain ⟨M, hM⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc] at hM
  have hMY : Y < M := by
    by_contra hle; push Not at hle
    exact hM.2 ⟨⟨hM.1.1.1, hle⟩, hM.1.2⟩
  exact ⟨M, hM.1.2, hMY, (by exact_mod_cast hM.1.1.2 : (M : ℝ) ≤ (Z : ℝ)).trans hZ_le⟩

set_option maxHeartbeats 1600000 in
/-- Part 1 of Shao (2014) Theorem 1.1: any subset A of primes of lower relative prime density > 5/8
    represents all sufficiently large odd integers as a sum of three primes from A. -/
theorem part1_shao_theorem_1_1 :
    letI := Classical.propDecidable;
    ∀ (A : ℕ → Prop),
      (∀ n : ℕ, A n → n.Prime) →
      (∃ (δ : ℝ) (X₀ : ℕ),
        (5 : ℝ) / 8 < δ ∧ 2 ≤ X₀ ∧
        ∀ X : ℕ, X₀ ≤ X →
          δ * (((Finset.Icc 1 X).filter (fun p : ℕ => p.Prime)).card : ℝ) ≤
            (((Finset.Icc 1 X).filter (fun p : ℕ => A p)).card : ℝ)) →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → N % 2 = 1 →
        ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
          A p₁ ∧ A p₂ ∧ A p₃ ∧ p₁ + p₂ + p₃ = N := by
  classical
  intro A hA_prime ⟨δ₀, X₀, hδ₀, hX₀, hdens⟩
  let η : ℝ := min (1 / 16) ((δ₀ - 5 / 8) / 8)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le : η ≤ 1 / 16 := min_le_left _ _
  have hδ₀_ge : 5 / 8 + 8 * η ≤ δ₀ := by
    have : η ≤ (δ₀ - 5 / 8) / 8 := min_le_right _ _
    linarith
  let δ_tr : ℝ := η / 4
  have hδtr_pos : 0 < δ_tr := by positivity
  have hδtr_le1 : δ_tr ≤ 1 := by dsimp [δ_tr]; linarith
  -- Obtain absolute L^(5/2) restriction constant K.
  obtain ⟨K, hK_pos, hrest⟩ := wtricked_prime_restriction_5over2
  -- Obtain transference pseudorandomness tolerance ε.
  obtain ⟨ε, hε_pos, htrans⟩ := ternary_transference_shao ((5 : ℝ) / 2) K δ_tr
    (by norm_num) (by norm_num) hK_pos hδtr_pos hδtr_le1
  -- Obtain W-trick modulus W = prod_{p <= w} p and Fourier smallness.
  obtain ⟨w, hw5, hfour⟩ := wtricked_lambda_fourier_small ε hε_pos
  dsimp only at hfour
  let W : ℕ := ∏ p ∈ (Finset.Icc 1 w).filter Nat.Prime, p
  have h2_mem : 2 ∈ (Finset.Icc 1 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  have h3_mem : 3 ∈ (Finset.Icc 1 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
  have h5_mem : 5 ∈ (Finset.Icc 1 w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
  have hW_pos : 1 ≤ W := by
    have : 0 < W := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
    omega
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
  have h2_dvd_W : 2 ∣ W := Finset.dvd_prod_of_mem id h2_mem
  have hW_sqf : Squarefree W := by
    have hprod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert a s has ih =>
        intro hpr
        rw [Finset.prod_insert has]
        have ha : a.Prime := hpr a (Finset.mem_insert_self a s)
        have hs : Squarefree (∏ p ∈ s, p) := ih fun p hp => hpr p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
          refine Nat.Coprime.prod_right fun p hp => ?_
          exact (Nat.coprime_primes ha (hpr p (Finset.mem_insert_of_mem hp))).mpr (fun heq => has (heq ▸ hp))
        exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, hs⟩
    exact hprod _ fun p hp => (Finset.mem_filter.mp hp).2
  let m : ℕ := W / 2
  have hW_eq : W = 2 * m := (Nat.mul_div_cancel' h2_dvd_W).symm
  have hm_odd : m % 2 = 1 := by
    by_contra hne
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h4W : 2 * 2 ∣ W := by rw [hW_eq]; exact mul_dvd_mul_left 2 h2m
    exact (by decide : ¬ IsUnit (2 : ℕ)) (hW_sqf 2 h4W)
  have hm_sqf : Squarefree m := hW_sqf.squarefree_of_dvd ⟨2, by rw [hW_eq, mul_comm]⟩
  have hcop_2m : Nat.Coprime 2 m := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hm_ge3 : 3 ≤ m := by
    have h3W : 3 ∣ W := Finset.dvd_prod_of_mem id h3_mem
    have h3m : 3 ∣ m := by
      rw [hW_eq] at h3W
      exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3W
    have hm_pos : 0 < m := by omega
    exact Nat.le_of_dvd hm_pos h3m
  have : NeZero m := ⟨by omega⟩
  have htotW_eq : Nat.totient W = Nat.totient m := by
    rw [hW_eq, Nat.totient_mul hcop_2m, Nat.totient_two, one_mul]
  have htotW_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  -- Reduced residue classes mod W: U_W = {b in [1, W-1] : Coprime b W}.
  let UW : Finset ℕ := (Finset.Icc 1 (W - 1)).filter (fun b => Nat.Coprime b W)
  -- Lifting bijection from unitsFinset m to UW.
  let bOf : ZMod m → ℕ := fun z => if z.val % 2 = 1 then z.val else z.val + m
  have hbOf_mem : ∀ z ∈ LocalLemmas.unitsFinset m, bOf z ∈ UW := by
    intro z hz
    have hunit : IsUnit z := (Finset.mem_filter.mp hz).2
    have hcop_zm : Nat.Coprime z.val m := (ZMod.isUnit_iff_coprime z.val m).mp (by simpa using hunit)
    have hz_pos : 1 ≤ z.val := by
      by_contra h0
      have hz0 : z.val = 0 := by omega
      rw [hz0, Nat.coprime_zero_left] at hcop_zm
      omega
    have hz_lt : z.val < m := z.val_lt
    have hodd_b : bOf z % 2 = 1 := by
      dsimp only [bOf]; split_ifs with h <;> omega
    have hcop_bm : Nat.Coprime (bOf z) m := by
      dsimp only [bOf]
      split_ifs
      · exact hcop_zm
      · simpa [Nat.coprime_add_self_right] using hcop_zm
    have hcop_bW : Nat.Coprime (bOf z) W := by
      rw [hW_eq]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega) |>.symm).mul_right hcop_bm
    have hb_ge1 : 1 ≤ bOf z := by dsimp only [bOf]; split_ifs <;> omega
    have hb_ltW : bOf z ≤ W - 1 := by dsimp only [bOf]; split_ifs <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_ge1, hb_ltW⟩, hcop_bW⟩
  have hbOf_mod_m : ∀ z : ZMod m, (bOf z : ZMod m) = z := by
    intro z
    dsimp only [bOf]
    split_ifs <;> simp [ZMod.natCast_self]
  have hbOf_odd : ∀ z : ZMod m, bOf z % 2 = 1 := by
    intro z; dsimp only [bOf]; split_ifs <;> omega
  have hbOf_inj : Set.InjOn bOf (LocalLemmas.unitsFinset m : Set (ZMod m)) := by
    intro z₁ _ z₂ _ heq
    have := congrArg (fun k : ℕ => (k : ZMod m)) heq
    rwa [hbOf_mod_m, hbOf_mod_m] at this
  have hbOf_surj : (LocalLemmas.unitsFinset m).image bOf = UW := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hbOf_mem) ?_
    rw [Finset.card_image_of_injOn hbOf_inj, LocalLemmas.card_unitsFinset m, ← htotW_eq]
    have hUW_card : UW.card = Nat.totient W := by
      rw [Nat.totient_eq_card_coprime]
      refine Finset.card_bij (fun b _ => b) ?_ (fun _ _ _ _ h => h) ?_
      · intro b hb
        rw [Finset.mem_filter, Finset.mem_Icc] at hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb.2.symm⟩
      · intro b hb
        rw [Finset.mem_filter, Finset.mem_range] at hb
        have hb0 : b ≠ 0 := by
          intro h0; subst h0
          rw [Nat.coprime_zero_right] at hb
          omega
        exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hb.2.symm⟩, rfl⟩
    omega
  -- Uniform M threshold across all b in UW for restriction and Fourier smallness.
  have hM_unif_ex : ∃ M_u : ℕ, ⌈8 / δ_tr⌉₊ + 100 ≤ M_u ∧
      ∀ b ∈ UW, ∀ (M : ℕ) [NeZero M], M_u ≤ M →
        (∀ r : G M, ‖F (fun x => wtrickedLambda W b M x - 1) r‖ ≤ ε) ∧
        (∀ f : G M → ℝ, (∀ x, 0 ≤ f x) →
          (∀ x, f x ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W * x.val + b : ℕ) : ℝ)) →
          (∀ x, f x ≠ 0 → (W * x.val + b).Prime ∧ Real.sqrt (M : ℝ) < ((W * x.val + b : ℕ) : ℝ)) →
          (∑ r : G M, ‖F f r‖ ^ ((5 : ℝ) / 2)) ≤ K ^ ((5 : ℝ) / 2)) := by
    have hper : ∀ b ∈ UW, ∃ Mb : ℕ, ∀ (M : ℕ) [NeZero M], Mb ≤ M →
        (∀ r : G M, ‖F (fun x => wtrickedLambda W b M x - 1) r‖ ≤ ε) ∧
        (∀ f : G M → ℝ, (∀ x, 0 ≤ f x) →
          (∀ x, f x ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W * x.val + b : ℕ) : ℝ)) →
          (∀ x, f x ≠ 0 → (W * x.val + b).Prime ∧ Real.sqrt (M : ℝ) < ((W * x.val + b : ℕ) : ℝ)) →
          (∑ r : G M, ‖F f r‖ ^ ((5 : ℝ) / 2)) ≤ K ^ ((5 : ℝ) / 2)) := by
      intro b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at hb
      obtain ⟨M1, hM1⟩ := hfour b hb.1.1 (by omega) hb.2
      obtain ⟨M2, hM2⟩ := hrest W b hW_pos (by omega) hb.2
      exact ⟨max M1 M2, fun M _ hM =>
        ⟨hM1 M (le_trans (le_max_left _ _) hM), hM2 M (le_trans (le_max_right _ _) hM)⟩⟩
    choose Mb hMb using hper
    let M_u : ℕ := max (⌈8 / δ_tr⌉₊ + 100) (UW.sup fun b => if h : b ∈ UW then Mb b h else 0)
    refine ⟨M_u, le_max_left _ _, fun b hb M _ hM => ?_⟩
    have hle : Mb b hb ≤ M_u := by
      have h1 : (if h : b ∈ UW then Mb b h else 0) ≤ UW.sup fun b => if h : b ∈ UW then Mb b h else 0 :=
        Finset.le_sup (f := fun b => if h : b ∈ UW then Mb b h else 0) hb
      rw [dif_pos hb] at h1
      exact le_trans h1 (le_max_right _ _)
    exact hMb b hb M (le_trans hle hM)
  obtain ⟨M_u, hMu_ge, hMu⟩ := hM_unif_ex
  -- Uniform X threshold for piAP upper bounds, piTotal lower bound, and cutoff error.
  have hX_piAP_ex : ∃ X_ap : ℕ, ∀ b ∈ UW, ∀ X : ℕ, X_ap ≤ X →
      (piAP W b X : ℝ) ≤ (1 + η) * (piTotal X : ℝ) / (Nat.totient W : ℝ) := by
    have hper : ∀ b ∈ UW, ∃ Xb : ℕ, ∀ X : ℕ, Xb ≤ X →
        (piAP W b X : ℝ) ≤ (1 + η) * (piTotal X : ℝ) / (Nat.totient W : ℝ) := by
      intro b hb
      have hcop_b : Nat.Coprime b W := (Finset.mem_filter.mp hb).2
      have hlim := tendsto_piAP_div_piTotal W b (by omega) hcop_b
      have hlt : 1 / (Nat.totient W : ℝ) < (1 + η) / (Nat.totient W : ℝ) := by
        refine div_lt_div_of_pos_right (by linarith) htotW_pos
      obtain ⟨Xb, hXb⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hlt))
      refine ⟨max 2 Xb, fun X hX => ?_⟩
      have h2X : 2 ≤ X := le_trans (le_max_left _ _) hX
      have hpi_pos : (0 : ℝ) < (piTotal X : ℝ) := by
        have h2mem : 2 ∈ (Finset.Icc 1 X).filter (fun p : ℕ => p.Prime) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2X⟩, Nat.prime_two⟩
        exact_mod_cast Finset.card_pos.mpr ⟨2, h2mem⟩
      have hratio := (hXb X (le_trans (le_max_right _ _) hX)).le
      have := (div_le_iff₀ hpi_pos).mp hratio
      linarith [show (1 + η) / (Nat.totient W : ℝ) * (piTotal X : ℝ) =
        (1 + η) * (piTotal X : ℝ) / (Nat.totient W : ℝ) by ring]
    choose Xb hXb using hper
    refine ⟨UW.sup fun b => if h : b ∈ UW then Xb b h else 0, fun b hb X hX => ?_⟩
    have hle : Xb b hb ≤ X := by
      have h1 : (if h : b ∈ UW then Xb b h else 0) ≤ UW.sup fun b => if h : b ∈ UW then Xb b h else 0 :=
        Finset.le_sup (f := fun b => if h : b ∈ UW then Xb b h else 0) hb
      rw [dif_pos hb] at h1
      exact le_trans h1 hX
    exact hXb b hb X hle
  obtain ⟨X_ap, hX_ap⟩ := hX_piAP_ex
  have hpi_asymp : ∃ X_pi : ℕ, 100 ≤ X_pi ∧ ∀ X : ℕ, X_pi ≤ X →
      (1 - η / 2) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (piTotal X : ℝ) ∧
      (W : ℝ) ≤ η * (piTotal X : ℝ) ∧
      ((X : ℝ) ^ (1 - η / 8)) * Real.log (X : ℝ) ≤ (η / (16 * (W : ℝ))) * (X : ℝ) := by
    have hpi_lim : Tendsto (fun X : ℕ => (piTotal X : ℝ) / ((X : ℝ) / Real.log (X : ℝ))) atTop (nhds 1) := by
      have h1 := tendsto_piAP_div_x_div_log 1 1 (by decide) (by decide)
      simp only [piAP_one_eq_piTotal, Nat.totient_one, Nat.cast_one, div_one] at h1
      exact h1
    obtain ⟨Xa, hXa⟩ := Filter.eventually_atTop.mp
      (hpi_lim.eventually (Ioi_mem_nhds (by linarith : 1 - η / 2 < 1)))
    have hx_div_log : Tendsto (fun X : ℕ => (X : ℝ) / Real.log (X : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 2)) atTop atTop := h2
      refine tendsto_atTop_mono' atTop ?_ h3
      filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds one_pos),
        Filter.eventually_ge_atTop 2] with X hX1 hX2
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hXhalf : 0 < (X : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hXpos _
      have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
        ((div_lt_one hXhalf).mp hX1).le
      rw [le_div_iff₀ hlog_pos]
      have hsq : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      nlinarith
    obtain ⟨Xb, hXb⟩ := Filter.eventually_atTop.mp
      (hx_div_log.eventually_ge_atTop ((W : ℝ) / (η * (1 - η / 2))))
    have hcut_lim : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ) ^ (η / 8)) atTop (nhds 0) :=
      ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < η / 8)).tendsto_div_nhds_zero).comp
        tendsto_natCast_atTop_atTop
    obtain ⟨Xc, hXc⟩ := Filter.eventually_atTop.mp
      (hcut_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / (16 * (W : ℝ)))))
    refine ⟨max (max Xa Xb) (max Xc 100), le_trans (le_max_right _ _) (le_max_right _ _), fun X hX => ?_⟩
    have hXa' := hXa X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX)
    have hXb' := hXb X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX)
    have hXc' := hXc X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
    have hX100 : 100 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have h1 : (1 - η / 2) * ((X : ℝ) / Real.log (X : ℝ)) ≤ (piTotal X : ℝ) :=
      (le_div_iff₀ (div_pos hXpos hlog_pos)).mp hXa'.le
    have h2 : (W : ℝ) ≤ η * (piTotal X : ℝ) := by
      have hpos : 0 < η * (1 - η / 2) := by nlinarith
      have hW_le := (div_le_iff₀ hpos).mp hXb'
      nlinarith
    have h3 : ((X : ℝ) ^ (1 - η / 8)) * Real.log (X : ℝ) ≤ (η / (16 * (W : ℝ))) * (X : ℝ) := by
      have hη8_pos : 0 < (X : ℝ) ^ (η / 8) := Real.rpow_pos_of_pos hXpos _
      have hlog_le : Real.log (X : ℝ) ≤ (η / (16 * (W : ℝ))) * (X : ℝ) ^ (η / 8) :=
        (div_lt_iff₀ hη8_pos).mp hXc' |>.le
      have hmul := mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hXpos.le (1 - η / 8))
      have hpow : (X : ℝ) ^ (1 - η / 8) * (X : ℝ) ^ (η / 8) = (X : ℝ) := by
        rw [← Real.rpow_add hXpos]; norm_num
      have heq : (X : ℝ) ^ (1 - η / 8) * ((η / (16 * (W : ℝ))) * (X : ℝ) ^ (η / 8)) =
          (η / (16 * (W : ℝ))) * (X : ℝ) := by
        calc (X : ℝ) ^ (1 - η / 8) * ((η / (16 * (W : ℝ))) * (X : ℝ) ^ (η / 8))
            = (η / (16 * (W : ℝ))) * ((X : ℝ) ^ (1 - η / 8) * (X : ℝ) ^ (η / 8)) := by ring
          _ = (η / (16 * (W : ℝ))) * (X : ℝ) := by rw [hpow]
      linarith
    exact ⟨h1, h2, h3⟩
  obtain ⟨X_pi, hXpi_100, hX_pi⟩ := hpi_asymp
  -- Short interval primes: for Y >= Y_pr, exists prime M in (Y, (1 + η/8) Y].
  obtain ⟨Y_pr, hYpr_4, hYpr⟩ := exists_prime_short_interval (η / 8) (by positivity)
  -- Choose final N0 large enough for everything.
  let N₀ : ℕ := max (max (W * (max (max M_u Y_pr) (⌈200 / η⌉₊ + 100))) (3 * (max (max X₀ X_ap) X_pi) + 20 * W))
    (W * 1000 + 1000)
  refine ⟨N₀, fun N hN hNodd => ?_⟩
  have hN_W : W * (max (max M_u Y_pr) (⌈200 / η⌉₊ + 100)) ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_X : 3 * (max (max X₀ X_ap) X_pi) + 20 * W ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_1000 : W * 1000 + 1000 ≤ N := le_trans (le_max_right _ _) hN
  let QN : ℕ := N / W
  have hQN_Mu : M_u ≤ QN := by
    have h1 : W * M_u ≤ N := le_trans (Nat.mul_le_mul_left W (le_trans (le_max_left _ _) (le_max_left _ _))) hN_W
    exact (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact h1)
  have hQN_Ypr : Y_pr ≤ QN := by
    have h1 : W * Y_pr ≤ N := le_trans (Nat.mul_le_mul_left W (le_trans (le_max_right _ _) (le_max_left _ _))) hN_W
    exact (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact h1)
  have hQN_eta : ⌈200 / η⌉₊ + 100 ≤ QN := by
    have h1 : W * (⌈200 / η⌉₊ + 100) ≤ N := le_trans (Nat.mul_le_mul_left W (le_max_right _ _)) hN_W
    exact (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact h1)
  have hQN_1000 : 1000 ≤ QN := by
    have h1 : W * 1000 ≤ N := le_trans (Nat.le_add_right _ _) hN_1000
    exact (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact h1)
  let Y : ℕ := QN + 1
  obtain ⟨M, hM_prime, hMY, hM_ub⟩ := hYpr Y (by omega)
  have : Fact M.Prime := ⟨hM_prime⟩
  have : NeZero M := ⟨hM_prime.ne_zero⟩
  have hM_Mu : M_u ≤ M := by omega
  have hM_8d : 8 / δ_tr ≤ (M : ℝ) := by
    have : ⌈8 / δ_tr⌉₊ ≤ M := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_prime.pos
  let K₀ : ℕ := (2 * QN) / 3 - 4
  have hK0_lt_M : K₀ < M := by omega
  let X : ℕ := W * K₀
  have hX_ge_max : max (max X₀ X_ap) X_pi ≤ X := by
    have hdiv : W * QN + W > N := by
      have h1 := Nat.div_add_mod N W
      have h2 := Nat.mod_lt N hW_pos
      dsimp only [QN]
      omega
    have h3K0 : 3 * K₀ + 15 ≥ 2 * QN := by dsimp only [K₀]; omega
    have h3X : 3 * X + 15 * W ≥ 2 * (W * QN) := by
      dsimp only [X]; nlinarith
    have h3X' : 3 * X + 17 * W ≥ 2 * N := by nlinarith
    omega
  have hX_X0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_ge_max
  have hX_Xap : X_ap ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_ge_max
  have hX_Xpi : X_pi ≤ X := le_trans (le_max_right _ _) hX_ge_max
  obtain ⟨hpi_lb, hW_le_pi, hcut_err⟩ := hX_pi X hX_Xpi
  have hX100 : 100 ≤ X := le_trans hXpi_100 hX_Xpi
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hpi_pos : (0 : ℝ) < (piTotal X : ℝ) := by
    have : 0 < (1 - η / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
      have : 0 < 1 - η / 2 := by linarith
      positivity
    linarith
  -- Check ratio X / (W * M) = K0 / M >= (2 / 3) / (1 + η / 4).
  have hK0_over_M : (2 / 3 : ℝ) / (1 + η / 4) ≤ (K₀ : ℝ) / (M : ℝ) := by
    have hQN_R : (200 / η : ℝ) ≤ (QN : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈200 / η⌉₊ ≤ QN by omega))
    have hηQN : 200 ≤ η * (QN : ℝ) := by linarith [(div_le_iff₀ hη_pos).mp hQN_R]
    have hK0_lb : (2 / 3 : ℝ) * (QN : ℝ) - 5 ≤ (K₀ : ℝ) := by
      have h1 : 2 * QN ≤ 3 * (K₀ + 5) := by dsimp only [K₀]; omega
      have h1R : 2 * (QN : ℝ) ≤ 3 * ((K₀ : ℝ) + 5) := by exact_mod_cast h1
      linarith
    have hM_le2 : (M : ℝ) ≤ (1 + η / 8) * ((QN : ℝ) + 1) := by
      simpa only [Y, Nat.cast_add, Nat.cast_one] using hM_ub
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 1 + η / 4) hMpos]
    nlinarith only [hηQN, hK0_lb, hM_le2, hη_pos, hη_le]
  -- Local density function floc on ZMod m.
  let denom : ℝ := (1 + η) * (piTotal X : ℝ) / (Nat.totient W : ℝ)
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  let A_class : ℕ → Finset ℕ := fun b => (Finset.Icc 1 X).filter (fun p => A p ∧ p % W = b)
  let floc : ZMod m → ℝ := fun z => ((A_class (bOf z)).card : ℝ) / denom
  have hfloc_nn : ∀ z ∈ LocalLemmas.unitsFinset m, 0 ≤ floc z := fun z _ =>
    div_nonneg (Nat.cast_nonneg _) hdenom_pos.le
  have hfloc_le1 : ∀ z ∈ LocalLemmas.unitsFinset m, floc z ≤ 1 := by
    intro z hz
    have hb_mem : bOf z ∈ UW := hbOf_mem z hz
    have hb_ltW : bOf z < W := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
      omega
    have hsub : A_class (bOf z) ⊆ (Finset.Icc 1 X).filter (fun p => p.Prime ∧ p % W = (bOf z) % W) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hA_prime p hp.2.1, by rw [hp.2.2, Nat.mod_eq_of_lt hb_ltW]⟩
    have hcard : ((A_class (bOf z)).card : ℝ) ≤ (piAP W (bOf z) X : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    rw [div_le_one hdenom_pos]
    exact hcard.trans (hX_ap (bOf z) hb_mem X hX_Xap)
  -- Lower bound sum of floc over unitsFinset m.
  have hfloc_sum : (5 / 8 + 5 * η) * (Nat.totient m : ℝ) ≤
      ∑ z ∈ LocalLemmas.unitsFinset m, floc z := by
    -- Sum of |A_class b| over b in UW >= |(Icc 1 X).filter A| - W.
    have hA_total : (((Finset.Icc 1 X).filter (fun p => A p)).card : ℝ) - (W : ℝ) ≤
        ∑ b ∈ UW, ((A_class b).card : ℝ) := by
      have hdisj : (UW : Set ℕ).PairwiseDisjoint A_class := by
        intro b₁ _ b₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro p hp1 hp2
        exact hne ((Finset.mem_filter.mp hp1).2.2.symm.trans (Finset.mem_filter.mp hp2).2.2)
      have hcard_union : (UW.biUnion A_class).card = ∑ b ∈ UW, (A_class b).card :=
        Finset.card_biUnion hdisj
      have hdiff_sub : ((Finset.Icc 1 X).filter (fun p => A p)) \ (UW.biUnion A_class) ⊆
          Finset.Icc 1 W := by
        intro p hp
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
        have hp_pr : p.Prime := hA_prime p hp.1.2
        have hnot_cop : ¬ Nat.Coprime p W := by
          intro hcop
          have hmod_lt : p % W < W := Nat.mod_lt p hW_pos
          have hmod_cop : Nat.Coprime (p % W) W := by
            rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
            rwa [← Nat.gcd_rec, Nat.gcd_comm]
          have hmod_pos : 1 ≤ p % W := by
            by_contra h0
            have hz : p % W = 0 := by omega
            rw [hz, Nat.coprime_zero_left] at hmod_cop
            omega
          have hmem_UW : p % W ∈ UW :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmod_pos, by omega⟩, hmod_cop⟩
          have hmem_bi : p ∈ UW.biUnion A_class :=
            Finset.mem_biUnion.mpr ⟨p % W, hmem_UW, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr hp.1.1, hp.1.2, rfl⟩⟩
          exact hp.2 hmem_bi
        have hp_dvd_W : p ∣ W := (hp_pr.coprime_iff_not_dvd.not.mp hnot_cop) |> Classical.not_not.mp
        exact Finset.mem_Icc.mpr ⟨hp_pr.one_le, Nat.le_of_dvd hW_pos hp_dvd_W⟩
      have hle1 : (((Finset.Icc 1 X).filter (fun p => A p)).card : ℕ) ≤
          (UW.biUnion A_class).card + W := by
        have hs := Finset.card_le_card_sdiff_add_card
          (s := (Finset.Icc 1 X).filter (fun p => A p)) (t := UW.biUnion A_class)
        have hsd : (((Finset.Icc 1 X).filter (fun p => A p)) \ (UW.biUnion A_class)).card ≤ W := by
          simpa [Nat.card_Icc] using Finset.card_le_card hdiff_sub
        omega
      rw [hcard_union] at hle1
      have hleR : (((Finset.Icc 1 X).filter (fun p => A p)).card : ℝ) ≤
          (∑ b ∈ UW, ((A_class b).card : ℝ)) + (W : ℝ) := by exact_mod_cast hle1
      linarith
    have hsum_eq : ∑ z ∈ LocalLemmas.unitsFinset m, floc z =
        (∑ b ∈ UW, ((A_class b).card : ℝ)) / denom := by
      dsimp only [floc]
      rw [← Finset.sum_div, ← hbOf_surj, Finset.sum_image hbOf_inj]
    rw [hsum_eq, le_div_iff₀ hdenom_pos]
    have hdensX := hdens X hX_X0
    have hpi_eq : (@Finset.filter ℕ (fun p : ℕ => p.Prime) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card =
        piTotal X := by
      unfold piTotal; congr 1; ext p; simp
    have hA_eq : (@Finset.filter ℕ (fun p : ℕ => A p) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)).card =
        ((Finset.Icc 1 X).filter (fun p : ℕ => A p)).card := by congr 1
    rw [hpi_eq, hA_eq] at hdensX
    have hLHS_eq : (5 / 8 + 5 * η) * (Nat.totient m : ℝ) * denom =
        (5 / 8 + 5 * η) * (1 + η) * (piTotal X : ℝ) := by
      dsimp only [denom]; rw [← htotW_eq]; field_simp [htotW_pos.ne']
    rw [hLHS_eq]
    nlinarith only [hA_total, hdensX, hW_le_pi, hδ₀_ge, hη_pos, hη_le, hpi_pos]
  -- Apply Local5over8.prop_1_4 to gloc z = max 0 (floc z - 3 * η).
  let gloc : ZMod m → ℝ := fun z => max 0 (floc z - 3 * η)
  have hgloc_nn : ∀ z ∈ LocalLemmas.unitsFinset m, 0 ≤ gloc z := fun z _ => le_max_left _ _
  have hgloc_le1 : ∀ z ∈ LocalLemmas.unitsFinset m, gloc z ≤ 1 := fun z hz =>
    max_le zero_le_one (by linarith [hfloc_le1 z hz])
  have hgloc_avg : (5 / 8 : ℝ) * (Nat.totient m : ℝ) < ∑ z ∈ LocalLemmas.unitsFinset m, gloc z := by
    have h1 : (∑ z ∈ LocalLemmas.unitsFinset m, floc z) - 3 * η * (Nat.totient m : ℝ) ≤
        ∑ z ∈ LocalLemmas.unitsFinset m, gloc z := by
      have hpt : ∀ z ∈ LocalLemmas.unitsFinset m, floc z - 3 * η ≤ gloc z := fun z _ => le_max_right _ _
      calc (∑ z ∈ LocalLemmas.unitsFinset m, floc z) - 3 * η * (Nat.totient m : ℝ)
          = ∑ z ∈ LocalLemmas.unitsFinset m, (floc z - 3 * η) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, LocalLemmas.card_unitsFinset m, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ z ∈ LocalLemmas.unitsFinset m, gloc z := Finset.sum_le_sum hpt
    have htotm_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by rw [← htotW_eq]; exact htotW_pos
    nlinarith
  obtain ⟨z₁, hz₁, z₂, hz₂, z₃, hz₃, hz_sum, hg1, hg2, hg3, hg_sum⟩ :=
    Local5over8.prop_1_4 m hm_odd hm_sqf gloc hgloc_nn hgloc_le1 hgloc_avg (N : ZMod m)
  have hf_of_g : ∀ z, 0 < gloc z → gloc z = floc z - 3 * η := by
    intro z hgz
    dsimp only [gloc] at hgz ⊢
    rw [max_eq_right]
    by_contra hlt; push Not at hlt
    rw [max_eq_left hlt.le] at hgz
    exact lt_irrefl 0 hgz
  have hf1_gt : 3 * η < floc z₁ := by linarith [hf_of_g z₁ hg1]
  have hf2_gt : 3 * η < floc z₂ := by linarith [hf_of_g z₂ hg2]
  have hf3_gt : 3 * η < floc z₃ := by linarith [hf_of_g z₃ hg3]
  have hf_sum_gt : 3 / 2 + 9 * η < floc z₁ + floc z₂ + floc z₃ := by
    linarith [hf_of_g z₁ hg1, hf_of_g z₂ hg2, hf_of_g z₃ hg3]
  -- Lift z₁, z₂, z₃ to b₁, b₂, b₃ in UW with b₁ + b₂ + b₃ == N (mod W).
  let b₁ := bOf z₁
  let b₂ := bOf z₂
  let b₃ := bOf z₃
  have hb1_mem : b₁ ∈ UW := hbOf_mem z₁ hz₁
  have hb2_mem : b₂ ∈ UW := hbOf_mem z₂ hz₂
  have hb3_mem : b₃ ∈ UW := hbOf_mem z₃ hz₃
  have hb_sum_cong : (b₁ + b₂ + b₃) % W = N % W := by
    have hmod2 : (b₁ + b₂ + b₃) % 2 = N % 2 := by
      have h1 := hbOf_odd z₁; have h2 := hbOf_odd z₂; have h3 := hbOf_odd z₃
      omega
    have hmodm : (b₁ + b₂ + b₃) % m = N % m := by
      have hcast : ((b₁ + b₂ + b₃ : ℕ) : ZMod m) = (N : ZMod m) := by
        push_cast; rw [hbOf_mod_m, hbOf_mod_m, hbOf_mod_m]; exact hz_sum
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    have h2dvd : 2 ∣ Int.natAbs ((N : ℤ) - ((b₁ + b₂ + b₃ : ℕ) : ℤ)) := by
      have hle : b₁ + b₂ + b₃ ≤ N := by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1_mem).1).2
        have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb2_mem).1).2
        have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb3_mem).1).2
        omega
      rw [← Int.ofNat_sub hle, Int.natAbs_natCast]
      omega
    have hle : b₁ + b₂ + b₃ ≤ N := by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1_mem).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb2_mem).1).2
      have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb3_mem).1).2
      omega
    have h2sub : 2 ∣ (N - (b₁ + b₂ + b₃)) := by omega
    have hmsub : m ∣ (N - (b₁ + b₂ + b₃)) := by
      have h1 : (N - (b₁ + b₂ + b₃)) % m = 0 := by
        have : ((N - (b₁ + b₂ + b₃) : ℕ) : ZMod m) = 0 := by
          rw [Nat.cast_sub hle]
          have hcast : ((b₁ + b₂ + b₃ : ℕ) : ZMod m) = (N : ZMod m) := by
            push_cast; rw [hbOf_mod_m, hbOf_mod_m, hbOf_mod_m]; exact hz_sum
          rw [hcast, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp this |> Nat.mod_eq_zero_of_dvd
      exact Nat.dvd_of_mod_eq_zero h1
    have hWdvd : W ∣ (N - (b₁ + b₂ + b₃)) := by
      rw [hW_eq]; exact hcop_2m.mul_dvd_of_dvd_of_dvd h2sub hmsub
    obtain ⟨k, hk⟩ := hWdvd
    have hNeq : N = W * k + (b₁ + b₂ + b₃) := by omega
    rw [hNeq, Nat.mul_add_mod]
  have hb_sum_le : b₁ + b₂ + b₃ ≤ N := by
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1_mem).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb2_mem).1).2
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb3_mem).1).2
    omega
  let n_target : ℕ := (N - (b₁ + b₂ + b₃)) / W
  have hN_decomp : W * n_target + (b₁ + b₂ + b₃) = N := by
    have hWdvd : W ∣ (N - (b₁ + b₂ + b₃)) := by
      have h1 : ((N - (b₁ + b₂ + b₃) : ℕ) : ZMod W) = 0 := by
        have : NeZero W := ⟨by omega⟩
        rw [Nat.cast_sub hb_sum_le]
        have h2 : ((b₁ + b₂ + b₃ : ℕ) : ZMod W) = (N : ZMod W) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hb_sum_cong
        rw [h2, sub_self]
      have : NeZero W := ⟨by omega⟩
      exact (ZMod.natCast_eq_zero_iff _ _).mp h1
    have hmul := Nat.mul_div_cancel' hWdvd
    dsimp only [n_target]; omega
  have hntarget_lt_M : n_target < M := by
    have : W * n_target ≤ N := by omega
    have : n_target ≤ QN := (Nat.le_div_iff_mul_le hW_pos).mpr (by rw [mul_comm]; exact this)
    omega
  have hno_wrap : 3 * K₀ ≤ n_target + M := by
    have h1 : b₁ + b₂ + b₃ < 3 * W := by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1_mem).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb2_mem).1).2
      have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb3_mem).1).2
      omega
    have h2 : QN ≤ n_target + 3 := by
      have h3 : W * QN ≤ N := Nat.mul_div_le N W
      nlinarith
    dsimp only [K₀]
    omega
  -- Define f_i and u_i on G M.
  let mkF : ℕ → G M → ℝ := fun b x =>
    if x.val < K₀ ∧ A (W * x.val + b) ∧ Real.sqrt (M : ℝ) < ((W * x.val + b : ℕ) : ℝ) then
      ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W * x.val + b : ℕ) : ℝ)
    else 0
  let f₁ := mkF b₁
  let f₂ := mkF b₂
  let f₃ := mkF b₃
  let u₁ := wtrickedLambda W b₁ M
  let u₂ := wtrickedLambda W b₂ M
  let u₃ := wtrickedLambda W b₃ M
  -- Verify domination 0 <= f_i <= u_i.
  have hdom_one : ∀ b : ℕ, ∀ x : G M, 0 ≤ mkF b x ∧ mkF b x ≤ wtrickedLambda W b M x := by
    intro b x
    dsimp only [mkF, wtrickedLambda]
    split_ifs with h
    · have hpr : (W * x.val + b).Prime := hA_prime _ h.2.1
      rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
      exact ⟨mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast hpr.one_le)), le_refl _⟩
    · exact ⟨le_refl _, mul_nonneg (by positivity) ArithmeticFunction.vonMangoldt_nonneg⟩
  -- Verify restriction bounds for f₁, f₂, f₃.
  have hrest_one : ∀ b ∈ UW, (∑ r : G M, ‖F (mkF b) r‖ ^ ((5 : ℝ) / 2)) ≤ K ^ ((5 : ℝ) / 2) := by
    intro b hb
    refine (hMu b hb M hM_Mu).2 (mkF b) (fun x => (hdom_one b x).1) ?_ ?_
    · intro x
      dsimp only [mkF]
      split_ifs with h
      · exact le_refl _
      · have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ W * x.val + b by omega)))
    · intro x hne
      dsimp only [mkF] at hne
      split_ifs at hne with h
      · exact ⟨hA_prime _ h.2.1, h.2.2⟩
      · exact absurd rfl hne
  -- Verify mean lower bound E (mkF (bOf z)) >= ((2 / 3) / (1 + η / 4)) * floc z - η / 8.
  have hE_lower : ∀ z ∈ LocalLemmas.unitsFinset m,
      ((2 / 3 : ℝ) / (1 + η / 4)) * floc z - η / 8 ≤ E (mkF (bOf z)) := by
    intro z hz
    let b := bOf z
    have hb_mem : b ∈ UW := hbOf_mem z hz
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).1
    have hb_ltW : b < W := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
      omega
    let Ycut : ℕ := ⌊(X : ℝ) ^ (1 - η / 8)⌋₊
    have hYcut_ge_sqrt : Real.sqrt (M : ℝ) ≤ (Ycut : ℝ) := by
      have hM_le_2X : (M : ℝ) ≤ 2 * (X : ℝ) := by
        have h1 : (K₀ : ℝ) / (M : ℝ) ≥ 1 / 2 := by
          have : (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) / (1 + η / 4) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + η / 4)]; linarith
          linarith
        have hM_le_2K0 : (M : ℝ) ≤ 2 * (K₀ : ℝ) := by
          have := (le_div_iff₀ hMpos).mp h1; linarith
        have hK0_le_X : (K₀ : ℝ) ≤ (X : ℝ) := by
          dsimp only [X]; push_cast
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hW_pos)
        linarith
      have hsqrt_le : Real.sqrt (M : ℝ) + 1 ≤ (X : ℝ) ^ (1 - η / 8) := by
        have hX14 : (3 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := by
          have h100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
          have hpow : (3 : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by
            rw [← Real.rpow_natCast ((X : ℝ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hXpos.le]
            norm_num; linarith
          by_contra hlt; push Not at hlt
          have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hXpos.le _) (by decide : 4 ≠ 0)
          linarith
        have hsqrtM : Real.sqrt (M : ℝ) ≤ 2 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
          rw [← Real.sqrt_eq_rpow]
          calc Real.sqrt (M : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := Real.sqrt_le_sqrt hM_le_2X
            _ = Real.sqrt 2 * Real.sqrt (X : ℝ) := Real.sqrt_mul (by norm_num) _
            _ ≤ 2 * Real.sqrt (X : ℝ) := by
                gcongr; rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have h12_34 : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) = (X : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_add hXpos]; norm_num
        have h34_le : (X : ℝ) ^ ((3 : ℝ) / 4) ≤ (X : ℝ) ^ (1 - η / 8) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
        have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
          have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
          simpa using Real.rpow_le_rpow zero_le_one this (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hX12_nn : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by positivity
        have h3mul : 3 * (X : ℝ) ^ ((1 : ℝ) / 2) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) := by
          calc 3 * (X : ℝ) ^ ((1 : ℝ) / 2)
              ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 2) :=
                mul_le_mul_of_nonneg_right hX14 hX12_nn
            _ = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 4) := mul_comm _ _
            _ = (X : ℝ) ^ ((3 : ℝ) / 4) := h12_34
        linarith only [hsqrtM, h1_le, h3mul, h34_le]
      have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 - η / 8))
      linarith only [hsqrt_le, hlt]
    -- Every p in A_class b with p > Ycut maps injectively to x = p / W in G M.
    let A_big : Finset ℕ := (A_class b).filter (fun p => Ycut < p)
    have hcard_big : ((A_class b).card : ℝ) - (X : ℝ) ^ (1 - η / 8) ≤ (A_big.card : ℝ) := by
      have hsub : (A_class b) \ A_big ⊆ Finset.Icc 1 Ycut := by
        intro p hp
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
        have hle : p ≤ Ycut := by
          by_contra hgt; push Not at hgt
          exact hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hp.1.1, hp.1.2⟩, hgt⟩)
        exact Finset.mem_Icc.mpr ⟨hp.1.1.1, hle⟩
      have hle : (A_class b).card ≤ A_big.card + Ycut := by
        have hs := Finset.card_le_card_sdiff_add_card (s := A_class b) (t := A_big)
        have hsd : ((A_class b) \ A_big).card ≤ Ycut := by
          simpa [Nat.card_Icc] using Finset.card_le_card hsub
        omega
      have hYcut_le : (Ycut : ℝ) ≤ (X : ℝ) ^ (1 - η / 8) := Nat.floor_le (by positivity)
      have hleR : ((A_class b).card : ℝ) ≤ (A_big.card : ℝ) + (Ycut : ℝ) := by exact_mod_cast hle
      linarith
    have hsum_big : (A_big.card : ℝ) * (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) ≤
        ∑ x : G M, mkF b x := by
      let imgG : Finset (G M) := A_big.image (fun p => ((p / W : ℕ) : G M))
      have hpx : ∀ p ∈ A_big, p / W < K₀ ∧ W * (p / W) + b = p := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        have heq : W * (p / W) + b = p := by rw [← hp.1.2.2]; exact Nat.div_add_mod p W
        have hlt : p / W < K₀ := by
          by_contra hge; push Not at hge
          have : X ≤ W * (p / W) := Nat.mul_le_mul_left W hge
          omega
        exact ⟨hlt, heq⟩
      have hinj : Set.InjOn (fun p => ((p / W : ℕ) : G M)) (A_big : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 := hpx p₁ hp₁; have h2 := hpx p₂ hp₂
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (lt_trans h1.1 hK0_lt_M),
          ZMod.val_natCast_of_lt (lt_trans h2.1 hK0_lt_M)] at hval
        rw [← h1.2, ← h2.2, hval]
      calc (A_big.card : ℝ) * (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ)))
          = ∑ _p ∈ A_big, ((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ A_big, mkF b ((p / W : ℕ) : G M) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have h1 := hpx p hp
            have hp_gt : Ycut < p := (Finset.mem_filter.mp hp).2
            have hpA : A p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
            have hval : (((p / W : ℕ) : G M)).val = p / W :=
              ZMod.val_natCast_of_lt (lt_trans h1.1 hK0_lt_M)
            have hcond : (((p / W : ℕ) : G M)).val < K₀ ∧
                A (W * (((p / W : ℕ) : G M)).val + b) ∧
                Real.sqrt (M : ℝ) < ((W * (((p / W : ℕ) : G M)).val + b : ℕ) : ℝ) := by
              rw [hval, h1.2]
              refine ⟨h1.1, hpA, lt_of_le_of_lt hYcut_ge_sqrt (by exact_mod_cast hp_gt)⟩
            dsimp only [mkF]
            rw [if_pos hcond, hval, h1.2]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hp_ge_pow : (X : ℝ) ^ (1 - η / 8) ≤ (p : ℝ) := by
              have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ (1 - η / 8))
              have hp1 : (Ycut : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
              linarith
            calc (1 - η / 8) * Real.log (X : ℝ)
                = Real.log ((X : ℝ) ^ (1 - η / 8)) := (Real.log_rpow hXpos _).symm
              _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hp_ge_pow
        _ = ∑ x ∈ imgG, mkF b x := (Finset.sum_image hinj).symm
        _ ≤ ∑ x : G M, mkF b x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => (hdom_one b x).1
    have hE_ge : (A_big.card : ℝ) * (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ) ≤
        E (mkF b) := div_le_div_of_nonneg_right hsum_big hMpos.le
    -- Plug in hcard_big and hpi_lb.
    have hcoeff_ge1 : (1 : ℝ) ≤ (1 + η) * (1 - η / 2) * (1 - η / 8) := by
      have h12 : 1 + (3 / 8 : ℝ) * η ≤ (1 + η) * (1 - η / 2) := by nlinarith only [hη_pos, hη_le]
      nlinarith only [h12, hη_pos, hη_le]
    have hmain_term : ((K₀ : ℝ) / (M : ℝ)) * floc z ≤
        ((A_class b).card : ℝ) * (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ) := by
      have hfloc_eq : ((A_class b).card : ℝ) = floc z * denom := by
        dsimp only [floc, b]; exact (div_mul_cancel₀ _ hdenom_pos.ne').symm
      rw [hfloc_eq]
      have hX_eq : (X : ℝ) = (W : ℝ) * (K₀ : ℝ) := by dsimp [X]; push_cast; ring
      have hstep : (1 + η) * (1 - η / 2) * ((X : ℝ) / Real.log (X : ℝ)) / (Nat.totient W : ℝ) ≤ denom := by
        dsimp only [denom]
        rw [mul_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_lb (by linarith)) htotW_pos.le
      calc ((K₀ : ℝ) / (M : ℝ)) * floc z
          ≤ ((K₀ : ℝ) / (M : ℝ)) * floc z * ((1 + η) * (1 - η / 2) * (1 - η / 8)) := by
            have hnn : 0 ≤ ((K₀ : ℝ) / (M : ℝ)) * floc z := mul_nonneg (by positivity) (hfloc_nn z hz)
            exact le_mul_of_one_le_right hnn hcoeff_ge1
        _ = (floc z * ((1 + η) * (1 - η / 2) * ((X : ℝ) / Real.log (X : ℝ)) / (Nat.totient W : ℝ))) *
              (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ) := by
            field_simp [hW_posR.ne', htotW_pos.ne', hlogX_pos.ne', hMpos.ne']
            rw [hX_eq]; ring
        _ ≤ (floc z * denom) * (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ) := by
            have h1 : floc z * ((1 + η) * (1 - η / 2) * ((X : ℝ) / Real.log (X : ℝ)) / (Nat.totient W : ℝ)) ≤
                floc z * denom := mul_le_mul_of_nonneg_left hstep (hfloc_nn z hz)
            have h2 : 0 ≤ ((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ)) := by
              have : 0 ≤ 1 - η / 8 := by linarith
              positivity
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h2) hMpos.le
    have herr_term : ((X : ℝ) ^ (1 - η / 8)) *
        (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ) ≤ η / 8 := by
      have htot_le : (Nat.totient W : ℝ) / (W : ℝ) ≤ 1 :=
        (div_le_one hW_posR).mpr (by exact_mod_cast Nat.totient_le W)
      have h1sub : 1 - η / 8 ≤ 1 := by linarith
      have hX_over_M : (X : ℝ) / ((W : ℝ) * (M : ℝ)) ≤ 1 := by
        have hX_eq : (X : ℝ) = (W : ℝ) * (K₀ : ℝ) := by dsimp [X]; push_cast; ring
        rw [hX_eq, div_le_one (by positivity)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hK0_lt_M.le) hW_posR.le
      have hX_le_WM : (X : ℝ) ≤ (W : ℝ) * (M : ℝ) := (div_le_one (by positivity)).mp hX_over_M
      calc ((X : ℝ) ^ (1 - η / 8)) *
            (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ)
          = ((Nat.totient W : ℝ) / (W : ℝ)) * (1 - η / 8) *
              (((X : ℝ) ^ (1 - η / 8)) * Real.log (X : ℝ)) / (M : ℝ) := by ring
        _ ≤ 1 * 1 * ((η / (16 * (W : ℝ))) * (X : ℝ)) / (M : ℝ) := by
            have h1 : ((Nat.totient W : ℝ) / (W : ℝ)) * (1 - η / 8) ≤ 1 * 1 :=
              mul_le_mul htot_le h1sub (by linarith) zero_le_one
            exact div_le_div_of_nonneg_right
              (mul_le_mul h1 hcut_err (by positivity) (by positivity)) hMpos.le
        _ = (η / 16) * ((X : ℝ) / ((W : ℝ) * (M : ℝ))) := by
            field_simp [hW_posR.ne', hMpos.ne']
        _ ≤ (η / 16) * 1 := mul_le_mul_of_nonneg_left hX_over_M (by positivity)
        _ ≤ η / 8 := by linarith
    have hsplit_big : ((A_class b).card : ℝ) * (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ) -
        ((X : ℝ) ^ (1 - η / 8)) * (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ) ≤
        (A_big.card : ℝ) * (((Nat.totient W : ℝ) / (W : ℝ)) * ((1 - η / 8) * Real.log (X : ℝ))) / (M : ℝ) := by
      rw [← sub_div, ← sub_mul]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_big ?_) hMpos.le
      have : 0 ≤ 1 - η / 8 := by linarith
      positivity
    have hK0_mono : ((2 / 3 : ℝ) / (1 + η / 4)) * floc z ≤ ((K₀ : ℝ) / (M : ℝ)) * floc z :=
      mul_le_mul_of_nonneg_right hK0_over_M (hfloc_nn z hz)
    linarith
  have hE1 : δ_tr ≤ E f₁ := by
    have h1 := hE_lower z₁ hz₁
    have h2 : (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) / (1 + η / 4) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + η / 4)]; linarith
    have h3 : (1 / 2 : ℝ) * (3 * η) ≤ ((2 / 3 : ℝ) / (1 + η / 4)) * floc z₁ :=
      mul_le_mul h2 hf1_gt.le (by positivity) (by positivity)
    dsimp only [δ_tr]; linarith
  have hE2 : δ_tr ≤ E f₂ := by
    have h1 := hE_lower z₂ hz₂
    have h2 : (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) / (1 + η / 4) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + η / 4)]; linarith
    have h3 : (1 / 2 : ℝ) * (3 * η) ≤ ((2 / 3 : ℝ) / (1 + η / 4)) * floc z₂ :=
      mul_le_mul h2 hf2_gt.le (by positivity) (by positivity)
    dsimp only [δ_tr]; linarith
  have hE3 : δ_tr ≤ E f₃ := by
    have h1 := hE_lower z₃ hz₃
    have h2 : (1 / 2 : ℝ) ≤ (2 / 3 : ℝ) / (1 + η / 4) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + η / 4)]; linarith
    have h3 : (1 / 2 : ℝ) * (3 * η) ≤ ((2 / 3 : ℝ) / (1 + η / 4)) * floc z₃ :=
      mul_le_mul h2 hf3_gt.le (by positivity) (by positivity)
    dsimp only [δ_tr]; linarith
  have hEsum : 1 + δ_tr ≤ E f₁ + E f₂ + E f₃ := by
    have h1 := hE_lower z₁ hz₁
    have h2 := hE_lower z₂ hz₂
    have h3 := hE_lower z₃ hz₃
    have h4 : 1 + 2 * η ≤ ((2 / 3 : ℝ) / (1 + η / 4)) * (3 / 2 + 9 * η) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + η / 4)]
      nlinarith only [hη_pos, hη_le]
    have h5 : ((2 / 3 : ℝ) / (1 + η / 4)) * (3 / 2 + 9 * η) ≤
        ((2 / 3 : ℝ) / (1 + η / 4)) * (floc z₁ + floc z₂ + floc z₃) :=
      mul_le_mul_of_nonneg_left hf_sum_gt.le (by positivity)
    dsimp only [δ_tr]
    linarith
  -- Invoke PollardTransference.ternary_transference_shao!
  have hconv_pos : 0 < conv3 f₁ f₂ f₃ (n_target : G M) :=
    htrans M hM_8d f₁ f₂ f₃ u₁ u₂ u₃
      (fun x => ⟨(hdom_one b₁ x).1, (hdom_one b₁ x).2, (hdom_one b₂ x).1, (hdom_one b₂ x).2,
        (hdom_one b₃ x).1, (hdom_one b₃ x).2⟩)
      hE1 hE2 hE3 hEsum
      (hrest_one b₁ hb1_mem) (hrest_one b₂ hb2_mem) (hrest_one b₃ hb3_mem)
      (fun r => ⟨(hMu b₁ hb1_mem M hM_Mu).1 r, (hMu b₂ hb2_mem M hM_Mu).1 r,
        (hMu b₃ hb3_mem M hM_Mu).1 r⟩)
      (n_target : G M)
  -- Extract witness x₁, x₂, x₃ with f₁ x₁ > 0, f₂ x₂ > 0, f₃ x₃ > 0 and x₁ + x₂ + x₃ = n_target.
  have hex_x : ∃ x₁ x₂ : G M,
      0 < f₁ x₁ * (f₂ x₂ * f₃ ((n_target : G M) - x₁ - x₂)) := by
    by_contra hno
    push Not at hno
    have hle0 : conv3 f₁ f₂ f₃ (n_target : G M) ≤ 0 := by
      unfold conv3 conv2 E
      refine div_nonpos_of_nonpos_of_nonneg ?_ hMpos.le
      refine Finset.sum_nonpos fun x₁ _ => ?_
      rw [← mul_div_assoc]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hMpos.le
      rw [Finset.mul_sum]
      exact Finset.sum_nonpos fun x₂ _ => hno x₁ x₂
    linarith
  obtain ⟨x₁, x₂, hprod_pos⟩ := hex_x
  let x₃ : G M := (n_target : G M) - x₁ - x₂
  have hf1_ne : f₁ x₁ ≠ 0 := fun h0 => by simp [h0] at hprod_pos
  have hf2_ne : f₂ x₂ ≠ 0 := fun h0 => by simp [h0] at hprod_pos
  have hf3_ne : f₃ x₃ ≠ 0 := fun h0 => by simp [x₃, h0] at hprod_pos
  have hcond_of : ∀ b (x : G M), mkF b x ≠ 0 → x.val < K₀ ∧ A (W * x.val + b) := by
    intro b x hne
    dsimp only [mkF] at hne
    split_ifs at hne with h
    · exact ⟨h.1, h.2.1⟩
    · exact absurd rfl hne
  obtain ⟨hx1_lt, hA1⟩ := hcond_of b₁ x₁ hf1_ne
  obtain ⟨hx2_lt, hA2⟩ := hcond_of b₂ x₂ hf2_ne
  obtain ⟨hx3_lt, hA3⟩ := hcond_of b₃ x₃ hf3_ne
  have hsum_mod : (x₁.val + x₂.val + x₃.val) % M = n_target % M := by
    have hcast : ((x₁.val + x₂.val + x₃.val : ℕ) : G M) = (n_target : G M) := by
      push_cast; simp only [ZMod.natCast_zmod_val, x₃]; ring
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
  have hsum_eq : x₁.val + x₂.val + x₃.val = n_target := by
    rw [Nat.mod_eq_of_lt hntarget_lt_M] at hsum_mod
    have hlt_add : x₁.val + x₂.val + x₃.val < n_target + M := by omega
    have hdiv := Nat.div_add_mod (x₁.val + x₂.val + x₃.val) M
    rw [hsum_mod] at hdiv
    have hq0 : (x₁.val + x₂.val + x₃.val) / M = 0 := by
      by_contra hne
      have hge1 : 1 ≤ (x₁.val + x₂.val + x₃.val) / M := Nat.pos_of_ne_zero hne
      have : M ≤ M * ((x₁.val + x₂.val + x₃.val) / M) := Nat.le_mul_of_pos_right M hge1
      omega
    rw [hq0, mul_zero, zero_add] at hdiv
    exact hdiv.symm
  let p₁ := W * x₁.val + b₁
  let p₂ := W * x₂.val + b₂
  let p₃ := W * x₃.val + b₃
  have hp_sum : p₁ + p₂ + p₃ = N := by
    dsimp only [p₁, p₂, p₃]
    have : (W * x₁.val + b₁) + (W * x₂.val + b₂) + (W * x₃.val + b₃) =
        W * (x₁.val + x₂.val + x₃.val) + (b₁ + b₂ + b₃) := by ring
    rw [this, hsum_eq, hN_decomp]
  refine ⟨p₁, Finset.mem_Icc.mpr ⟨(hA_prime p₁ hA1).two_le, by omega⟩,
    p₂, Finset.mem_Icc.mpr ⟨(hA_prime p₂ hA2).two_le, by omega⟩,
    p₃, Finset.mem_Icc.mpr ⟨(hA_prime p₃ hA3).two_le, by omega⟩,
    hA1, hA2, hA3, hp_sum⟩

end

end Conjectures.Goldbach.Shao2014Density5over8VinogradovAndSharpness
