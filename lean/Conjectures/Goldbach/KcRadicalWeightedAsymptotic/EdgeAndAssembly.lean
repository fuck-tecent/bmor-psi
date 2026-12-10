import Mathlib
import Main
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.DefsAndAFacts
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.ZeroFreeHalf
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.TypeIIEta
import Conjectures.Goldbach.KcRadicalWeightedAsymptotic.TypeIAndModel
import Conjectures.Goldbach.KcTargetThm12Existence.KcMertensOfRh
import Conjectures.Goldbach.KcTargetLem169VaughanIdentityCutoffs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.MainTerm

namespace KcRadWAsym

open Complex Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### Edge bound for `AsetB` -/

theorem edge_bound_B (B : ℝ) (k : ℕ) :
    ∃ CE : ℝ, 0 < CE ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
        TedgeB B η N k ≤ CE * η * (N : ℝ) * KcSieveInterior.SN N := by
  obtain ⟨CS, hCS, N₁, hN₁⟩ := KcThm12.edge_sieve
  obtain ⟨c, hc, hcSN⟩ := KcThm12.SN_lower
  have hK : 0 ≤ CS * 2 ^ k := mul_nonneg hCS.le (by positivity)
  refine ⟨2 * (CS * 2 ^ k) + 1, by linarith, fun η hη _ => ?_⟩
  obtain ⟨N₂, hN₂⟩ := KcRadWAsym.Loc.edge_eventually_rpow_le (4 * (CS * 2 ^ k)) (η / 2) ((1 : ℝ) / 100)
    (by linarith) (by norm_num)
  obtain ⟨N₃, hN₃⟩ := KcRadWAsym.Loc.edge_eventually_log_le (η * c / 2) (by positivity)
  refine ⟨max (max N₁ N₂) (max N₃ 2), fun N hN hNeven hG => ?_⟩
  have hNN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNN₃ : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hSN : 0 ≤ KcThm12.SN N := hc.le.trans (hcSN N)
  have hS := hN₁ N hNN₁ hNeven
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
  have hinner : ∀ a ∈ AsetB B N k,
      ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
          (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤
      CS * 2 ^ k * KcThm12.SN N * ((2 * η * (N : ℝ) + 2) * (1 / (a : ℝ)) + 2) +
        2 * (N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2 := by
    intro a ha
    have ha1 : 1 ≤ a := AsetB_pos ha
    have hcop : Nat.Coprime a N := hG.cop a ha
    have hterm : ∀ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
          (p < KcSieveInterior.u0 η N ∨ KcSieveInterior.v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
        Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
      intro p hp
      obtain ⟨hpI, _, _, _, hq⟩ := Finset.mem_filter.mp hp
      exact KcRadWAsym.Loc.edge_term_le N a p (Finset.mem_Icc.mp hpI).1 (Finset.mem_Icc.mp hpI).2 hq
    have h1 := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at h1
    refine h1.trans ?_
    have hcard : (((Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
          (p < KcThm12.u0 η N ∨ KcThm12.v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime)).card : ℝ) ≤
        (((Finset.Ico ((N - KcThm12.u0 η N) / a + 1) ((N - KcThm12.u0 η N) / a + 1 + (KcThm12.u0 η N / a + 1))).filter
          (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) +
        (((Finset.Ico 0 (0 + ((N - KcThm12.v0 η N) / a + 1))).filter
          (fun q => q.Prime ∧ (N - a * q).Prime)).card : ℝ) := by
      exact_mod_cast KcRadWAsym.Loc.edge_card_le η N a ha1
    have hF1 := hS a ((N - KcThm12.u0 η N) / a + 1) (KcThm12.u0 η N / a + 1) ha1 hcop (Nat.le_add_left 1 _)
    have hF2 := hS a 0 ((N - KcThm12.v0 η N) / a + 1) ha1 hcop (Nat.le_add_left 1 _)
    have hρ : ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ (2 : ℝ) ^ k := by
      simpa [AsetB_card_pf ha] using KcRadWAsym.Loc.edge_rho_le N a hNeven hcop
    exact KcRadWAsym.Loc.edge_real_combine _ _ _ CS _ (KcThm12.SN N) _ _ _ _ (2 ^ k) _ hcard hF1 hF2 hL
      hCS.le hSN (KcRadWAsym.Loc.edge_rho_nonneg a) hρ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (KcRadWAsym.Loc.edge_len_le η N a hη.le ha1)
  have hTsum : TedgeB B η N k ≤ CS * 2 ^ k * KcThm12.SN N * (2 * η * (N : ℝ) + 2) +
      (N : ℝ) ^ ((1 : ℝ) / 100) * (2 * (CS * 2 ^ k * KcThm12.SN N) +
        2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2)) := by
    have h1 : TedgeB B η N k ≤ ∑ a ∈ AsetB B N k,
        (CS * 2 ^ k * KcThm12.SN N * (2 * η * (N : ℝ) + 2) * (1 / (a : ℝ)) +
          (2 * (CS * 2 ^ k * KcThm12.SN N) + 2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2))) := by
      unfold TedgeB
      refine Finset.sum_le_sum fun a ha => (hinner a ha).trans (le_of_eq (by ring))
    rw [KcRadWAsym.Loc.edge_sum_affine, hG.sum_inv] at h1
    have h2 : CS * 2 ^ k * KcThm12.SN N * (2 * η * (N : ℝ) + 2) * VnB B N k ≤
        CS * 2 ^ k * KcThm12.SN N * (2 * η * (N : ℝ) + 2) * 1 :=
      mul_le_mul_of_nonneg_left hG.V_hi (by positivity)
    have h3 : ((AsetB B N k).card : ℝ) * (2 * (CS * 2 ^ k * KcThm12.SN N) +
          2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2)) ≤
        (N : ℝ) ^ ((1 : ℝ) / 100) * (2 * (CS * 2 ^ k * KcThm12.SN N) +
          2 * ((N : ℝ) ^ ((1 : ℝ) / 3) * Real.log (N : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_right hG.card_le (by positivity)
    linarith
  have hX : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100) :=
    Real.one_le_rpow (by exact_mod_cast show 1 ≤ N by omega) (by norm_num)
  exact KcRadWAsym.Loc.edge_real_final _ (CS * 2 ^ k) (KcThm12.SN N) _ _ _ η c hK (hcSN N) hSN hX
    (Nat.cast_nonneg N) hη.le hTsum (hN₂ N hNN₂) (hN₃ N hNN₃)

/-! ### `kappa (99 / 100) N` approaches `SN N` -/

theorem kappa_close_99 (τ : ℝ) (hτ : 0 < τ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      |KcSieveInterior.kappa (99 / 100) N - KcSieveInterior.SN N| ≤ τ * KcSieveInterior.SN N := by
  have hC := KcThm12.mainTerm_C2_pos
  have hδ : 0 < τ * KcThm12.mainTerm_C2 / 2 := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp KcThm12.mainTerm_twin_tendsto (τ * KcThm12.mainTerm_C2 / 2) hδ
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ((99 : ℝ) / 100)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hlog
  have hz : Tendsto (fun N : ℕ => KcSieveInterior.zz (99 / 100) N) atTop atTop :=
    Real.tendsto_exp_atTop.comp hy
  have hsm : Tendsto (fun N : ℕ => (Real.log (N : ℝ) ^ ((99 : ℝ) / 100)) ^ 2 *
      Real.exp (-(Real.log (N : ℝ) ^ ((99 : ℝ) / 100)))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hy
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (3 : ℕ)).and
      ((hlog.eventually (eventually_ge_atTop (1 : ℝ))).and
        ((hz.eventually (eventually_ge_atTop (max 2 (M : ℝ)))).and
          (hsm.eventually (eventually_lt_nhds (show 0 < τ / 16 by positivity))))))
  refine ⟨N₀, fun N hN hev => ?_⟩
  obtain ⟨hN3, hL1, hzM, hsmall⟩ := hN₀ N hN
  have hN0 : N ≠ 0 := by omega
  have hz2 : 2 ≤ KcSieveInterior.zz (99 / 100) N := (le_max_left _ _).trans hzM
  have hMle : M ≤ Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1 := by
    have h1 : (M : ℝ) ≤ KcSieveInterior.zz (99 / 100) N := (le_max_right _ _).trans hzM
    have h2 : M ≤ Nat.floor (KcSieveInterior.zz (99 / 100) N) := Nat.le_floor h1
    omega
  have hA : |(∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1), KcThm12.mainTerm_twinF l) -
      KcThm12.mainTerm_C2| ≤ τ * KcThm12.mainTerm_C2 / 2 :=
    (Real.dist_eq _ _ ▸ hM _ hMle).le
  have hPN : ∏ l ∈ KcSieveInterior.PN (99 / 100) N, KcSieveInterior.tw l =
      ∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1) \ N.primeFactors,
        KcThm12.mainTerm_twinF l := by
    have hsub : KcSieveInterior.PN (99 / 100) N ⊆
        Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1) \ N.primeFactors := by
      intro l hl
      obtain ⟨hr, hp, hnd⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_sdiff.mpr ⟨hr, fun h => hnd (Nat.dvd_of_mem_primeFactors h)⟩
    have h1 : ∏ l ∈ KcSieveInterior.PN (99 / 100) N, KcSieveInterior.tw l =
        ∏ l ∈ KcSieveInterior.PN (99 / 100) N, KcThm12.mainTerm_twinF l := by
      refine Finset.prod_congr rfl fun l hl => ?_
      obtain ⟨_, hp, hnd⟩ := Finset.mem_filter.mp hl
      have hl2 : 2 < l := by
        have hne2 : l ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp hev)
        have := hp.two_le; omega
      exact (KcThm12.mainTerm_twinF_prime hp hl2).symm
    rw [h1]
    refine Finset.prod_subset hsub fun l hl hnot => ?_
    obtain ⟨hr, hnpf⟩ := Finset.mem_sdiff.mp hl
    refine KcThm12.mainTerm_twinF_of_not ?_
    rintro ⟨hp, h2⟩
    apply hnot
    refine Finset.mem_filter.mpr ⟨hr, hp, fun hd => hnpf (Nat.mem_primeFactors.mpr ⟨hp, hd, hN0⟩)⟩
  have hkappa : KcSieveInterior.kappa (99 / 100) N =
      2 * ((∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1), KcThm12.mainTerm_twinF l) *
        (∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1),
          KcThm12.mainTerm_twinF l)) *
        ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    have h3 : (∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1) \ N.primeFactors,
          KcThm12.mainTerm_twinF l) * (∏ l ∈ N.primeFactors, KcThm12.mainTerm_twinF l) =
        (∏ l ∈ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1), KcThm12.mainTerm_twinF l) *
        (∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1),
          KcThm12.mainTerm_twinF l) := by
      rw [← Finset.prod_union Finset.sdiff_disjoint, ← Finset.prod_union Finset.disjoint_sdiff,
        Finset.sdiff_union_self_eq_union, Finset.union_sdiff_self_eq_union]
    unfold KcSieveInterior.kappa
    rw [hPN, KcThm12.mainTerm_primeFactors_prod N hN0 hev, ← h3]; ring
  let tail := ∏ l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1),
    KcThm12.mainTerm_twinF l
  have htail0 : 0 ≤ tail := Finset.prod_nonneg fun l _ => (KcThm12.mainTerm_twinF_pos l).le
  have htail1 : tail ≤ 1 := Finset.prod_le_one₀ (fun l _ => (KcThm12.mainTerm_twinF_pos l).le)
    (fun l _ => KcThm12.mainTerm_twinF_le_one l)
  have htailLo : 1 - (N.primeFactors.card : ℝ) * (1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2) ≤ tail := by
    have hsq : 0 < (KcSieveInterior.zz (99 / 100) N - 1) ^ 2 := pow_pos (by linarith) 2
    have ht1 : 1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2 ≤ 1 := by rw [div_le_one hsq]; nlinarith
    have hfac : ∀ l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1),
        1 + -(1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2) ≤ KcThm12.mainTerm_twinF l := by
      intro l hl
      rw [Finset.mem_sdiff, Finset.mem_range, not_lt] at hl
      have hlp : l.Prime := Nat.prime_of_mem_primeFactors hl.1
      have hzl : KcSieveInterior.zz (99 / 100) N < (l : ℝ) := by
        have h1 := Nat.lt_floor_add_one (KcSieveInterior.zz (99 / 100) N)
        have h2 : ((Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.2
        push_cast at h2; linarith
      have h2l : 2 < l := by exact_mod_cast (by linarith : (2 : ℝ) < (l : ℝ))
      rw [KcThm12.mainTerm_twinF_prime hlp h2l]
      unfold KcThm12.tw
      have h4 : 1 / ((l : ℝ) - 1) ^ 2 ≤ 1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2 :=
        one_div_le_one_div_of_le hsq (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      linarith
    calc 1 - (N.primeFactors.card : ℝ) * (1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2)
        = 1 + (N.primeFactors.card : ℝ) * (-(1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2)) := by ring
      _ ≤ (1 + -(1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2)) ^ N.primeFactors.card :=
          one_add_mul_le_pow (by linarith) _
      _ ≤ (1 + -(1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2)) ^
            (N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1)).card :=
          pow_le_pow_of_le_one (by linarith)
            (by
              have hpos_inv : 0 < 1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2 := by positivity
              linarith)
            (Finset.card_le_card Finset.sdiff_subset)
      _ = ∏ _l ∈ N.primeFactors \ Finset.range (Nat.floor (KcSieveInterior.zz (99 / 100) N) + 1),
            (1 + -(1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2)) := by rw [Finset.prod_const]
      _ ≤ tail := Finset.prod_le_prod₀ (fun _ _ => by linarith) hfac
  have h1tail : 1 - tail ≤ τ / 2 := by
    have hcard := KcThm12.mainTerm_card_primeFactors_le N hN0
    have hy2 : Real.log (N : ℝ) ≤ (Real.log (N : ℝ) ^ ((99 : ℝ) / 100)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
    have h4 : 1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2 ≤ 4 * (1 / KcSieveInterior.zz (99 / 100) N) := by
      rw [div_le_iff₀ (pow_pos (by linarith) 2)]
      rw [show 4 * (1 / KcSieveInterior.zz (99 / 100) N) * (KcSieveInterior.zz (99 / 100) N - 1) ^ 2 =
        4 * (KcSieveInterior.zz (99 / 100) N - 1) ^ 2 / KcSieveInterior.zz (99 / 100) N by ring,
        le_div_iff₀ (by linarith)]
      nlinarith
    have hexp : Real.exp (-(Real.log (N : ℝ) ^ ((99 : ℝ) / 100))) = 1 / KcSieveInterior.zz (99 / 100) N := by
      unfold KcSieveInterior.zz KcSieveParameters.cutoff; rw [Real.exp_neg, one_div]
    rw [hexp] at hsmall
    have hbd : (N.primeFactors.card : ℝ) * (1 / (KcSieveInterior.zz (99 / 100) N - 1) ^ 2) ≤ τ / 2 := by
      calc _ ≤ (2 * (Real.log (N : ℝ) ^ ((99 : ℝ) / 100)) ^ 2) * (4 * (1 / KcSieveInterior.zz (99 / 100) N)) :=
            mul_le_mul (by linarith) h4 (by positivity) (by positivity)
        _ = 8 * ((Real.log (N : ℝ) ^ ((99 : ℝ) / 100)) ^ 2 * (1 / KcSieveInterior.zz (99 / 100) N)) := by ring
        _ ≤ 8 * (τ / 16) := by linarith
        _ = τ / 2 := by ring
    linarith
  have hρ0 : 0 ≤ ∏ p ∈ N.primeFactors, (if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) :=
    (zero_le_one : (0 : ℝ) ≤ 1).trans (KcThm12.mainTerm_rho_ge_one N)
  rw [hkappa, show KcSieveInterior.SN N = KcThm12.SN N from rfl, KcThm12.mainTerm_SN_eq]
  exact KcThm12.mainTerm_abs_bound hC hA htail0 htail1 h1tail hρ0 hτ

/-! ### Core assembly for `KcRadicalWeightedAsymptotic` -/

private theorem eventually_N_rpow_neg_le (K s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * Real.log (N : ℝ) ^ (-s) ≤ t := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := ((tendsto_rpow_neg_atTop hs).comp hlog).eventually_le_const
    (show 0 < t / (|K| + 1) by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (h1.and (hlog.eventually (eventually_gt_atTop (0 : ℝ))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hpow, hL0⟩ := hN₀ N hN
  have hK : K ≤ |K| + 1 := by linarith [le_abs_self K]
  calc K * Real.log (N : ℝ) ^ (-s)
      ≤ (|K| + 1) * Real.log (N : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL0.le _)
    _ ≤ (|K| + 1) * (t / (|K| + 1)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = t := by field_simp

private theorem eventually_N35_le_tau (t : ℝ) (ht : 0 < t) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) ^ ((3 : ℝ) / 5) ≤ t * (N : ℝ) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ ((2 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((h1.eventually (eventually_ge_atTop (1 / t))).and (eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h25, hN1⟩ := hN₀ N hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsplit : (N : ℝ) = (N : ℝ) ^ ((2 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 5) := by
    rw [← Real.rpow_add hN0]; norm_num
  have h1' : 1 ≤ t * (N : ℝ) ^ ((2 : ℝ) / 5) := by
    have := (div_le_iff₀ ht).mp h25; linarith
  calc (N : ℝ) ^ ((3 : ℝ) / 5) = 1 * (N : ℝ) ^ ((3 : ℝ) / 5) := (one_mul _).symm
    _ ≤ (t * (N : ℝ) ^ ((2 : ℝ) / 5)) * (N : ℝ) ^ ((3 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg hN0.le _)
    _ = t * ((N : ℝ) ^ ((2 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 5)) := by ring
    _ = t * (N : ℝ) := by rw [← hsplit]

private theorem basic_large_B (η : ℝ) (hη : 0 < η) (hη4 : η ≤ 1 / 4) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      3 ≤ N ∧ 1 ≤ Real.log (N : ℝ) ∧ KcSieveInterior.v0 η N < N ∧
      KcSieveInterior.V0 N < (KcSieveInterior.u0 η N : ℝ) ∧
      |((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) - (1 - 2 * η) * (N : ℝ)| ≤ 2 := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max 16 (Nat.ceil (4 / η) + 4))).and
      (h1.eventually (eventually_ge_atTop (2 / η))))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hNbig, hN35⟩ := hN₀ N hN
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := Real.exp_one_lt_three.le.trans (by exact_mod_cast show 3 ≤ N by omega)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have hvN : KcSieveInterior.v0 η N < N := by
    unfold KcSieveInterior.v0; rw [Nat.floor_lt (mul_nonneg (by linarith) hNpos.le)]; nlinarith
  have hV0u : KcSieveInterior.V0 N < (KcSieveInterior.u0 η N : ℝ) := by
    unfold KcSieveInterior.V0
    have hprod : (N : ℝ) ^ ((2 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 5) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hmul : (N : ℝ) ^ ((2 : ℝ) / 5) * (2 / η) ≤ (N : ℝ) := by
      calc _ ≤ (N : ℝ) ^ ((2 : ℝ) / 5) * (N : ℝ) ^ ((3 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left hN35 (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) := hprod
    have h2 : 2 * (N : ℝ) ^ ((2 : ℝ) / 5) ≤ η * (N : ℝ) := by
      have : (N : ℝ) ^ ((2 : ℝ) / 5) * 2 / η ≤ (N : ℝ) := by simpa [mul_div_assoc] using hmul
      have := (div_le_iff₀ hη).mp this; linarith
    have hpos25 : 0 < (N : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hNpos _
    exact (by linarith : (N : ℝ) ^ ((2 : ℝ) / 5) < η * (N : ℝ)).trans_le (Nat.le_ceil _)
  have hJ : |((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) - (1 - 2 * η) * (N : ℝ)| ≤ 2 := by
    have hu1 : η * (N : ℝ) ≤ (KcSieveInterior.u0 η N : ℝ) := Nat.le_ceil _
    have hu2 : (KcSieveInterior.u0 η N : ℝ) < η * (N : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg hη.le hNpos.le)
    have hv1 : (1 - η) * (N : ℝ) - 1 < (KcSieveInterior.v0 η N : ℝ) := by
      unfold KcSieveInterior.v0
      linarith [Nat.lt_floor_add_one ((1 - η) * (N : ℝ))]
    have hv2 : (KcSieveInterior.v0 η N : ℝ) ≤ (1 - η) * (N : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) hNpos.le)
    have huv : KcSieveInterior.u0 η N ≤ KcSieveInterior.v0 η N + 1 := by
      have : (KcSieveInterior.u0 η N : ℝ) ≤ (KcSieveInterior.v0 η N : ℝ) + 1 := by
        have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 4 ≤ N by omega
        nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub huv, Nat.cast_add_one, abs_le]
    constructor <;> linarith
  exact ⟨by omega, hL1, hvN, hV0u, hJ⟩

private theorem mid_combine_scalar (V L κ S J Z Tmid Φ1 Φ2 A1 A2 B1 B2 Elink ETI EB1 EB2 EΦ2 : ℝ)
    (hV0 : 0 < V) (hV1 : V ≤ 1) (hL0 : 0 < L) (hκ : 0 ≤ κ)
    (h1 : Φ1 = A1 + B1) (h2 : Φ2 = A2 + B2)
    (he1 : |Tmid - V * L * Φ1| ≤ Elink)
    (he2 : |(A1 - (κ / L) * A2)| ≤ ETI)
    (he3 : |B1| ≤ EB1)
    (he4 : |B2| ≤ EB2)
    (he5 : |Φ2 - (1 / V) * J * Z| ≤ EΦ2) :
    |Tmid - κ * J * Z| ≤ Elink + L * ETI + L * EB1 + κ * EB2 + κ * EΦ2 := by
  have hident : V * L * Φ1 - κ * J * Z =
      (V * L) * (A1 - (κ / L) * A2) + (V * L) * B1 - (V * κ) * B2 + (V * κ) * (Φ2 - (1 / V) * J * Z) := by
    rw [h1, h2]; field_simp [hV0.ne', hL0.ne']; ring
  have hVL : 0 ≤ V * L := mul_nonneg hV0.le hL0.le
  have hVL_le : V * L ≤ L := by nlinarith
  have hVκ : 0 ≤ V * κ := mul_nonneg hV0.le hκ
  have hVκ_le : V * κ ≤ κ := by nlinarith
  have hmid : |V * L * Φ1 - κ * J * Z| ≤ L * ETI + L * EB1 + κ * EB2 + κ * EΦ2 := by
    rw [hident]
    have htri1 := abs_add_le ((V * L) * (A1 - (κ / L) * A2) + (V * L) * B1 - (V * κ) * B2)
      ((V * κ) * (Φ2 - (1 / V) * J * Z))
    have htri2 := abs_sub ((V * L) * (A1 - (κ / L) * A2) + (V * L) * B1) ((V * κ) * B2)
    have htri3 := abs_add_le ((V * L) * (A1 - (κ / L) * A2)) ((V * L) * B1)
    rw [abs_mul (V * L), abs_mul (V * L), abs_of_nonneg hVL] at htri3
    rw [abs_mul (V * κ), abs_of_nonneg hVκ] at htri2 htri1
    have ha : (V * L) * |A1 - (κ / L) * A2| ≤ L * ETI :=
      mul_le_mul hVL_le he2 (abs_nonneg _) hL0.le
    have hb : (V * L) * |B1| ≤ L * EB1 := mul_le_mul hVL_le he3 (abs_nonneg _) hL0.le
    have hc : (V * κ) * |B2| ≤ κ * EB2 := mul_le_mul hVκ_le he4 (abs_nonneg _) hκ
    have hd : (V * κ) * |Φ2 - (1 / V) * J * Z| ≤ κ * EΦ2 := mul_le_mul hVκ_le he5 (abs_nonneg _) hκ
    linarith only [htri1, htri2, htri3, ha, hb, hc, hd]
  have htot := abs_sub_le Tmid (V * L * Φ1) (κ * J * Z)
  linarith only [htot, he1, hmid]

private theorem main_term_error_scalar (κ S J Z ck τ η N : ℝ)
    (hS : 0 < S) (hN : 0 < N) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hck0 : 0 < ck) (hck1 : ck ≤ 1)
    (hκ : |κ - S| ≤ τ * S) (hZ : |Z - ck| ≤ τ * ck)
    (hJ : |J - (1 - 2 * η) * N| ≤ 2) (hJ0 : 0 ≤ J) (hN2 : 2 ≤ τ * N) :
    |κ * J * Z - (1 - 2 * η) * ck * S * N| ≤ 8 * τ * S * N := by
  have hκ0 : 0 ≤ κ := by nlinarith [(abs_le.mp hκ).1]
  have hκ2 : κ ≤ 2 * S := by nlinarith [(abs_le.mp hκ).2]
  have hZ0 : 0 ≤ Z := by nlinarith [(abs_le.mp hZ).1]
  have hZ2 : Z ≤ 2 * ck := by nlinarith [(abs_le.mp hZ).2]
  have hJ2 : J ≤ 2 * N := by nlinarith [(abs_le.mp hJ).2]
  have h1 : κ * J * Z - (1 - 2 * η) * ck * S * N =
      (κ - S) * J * Z + S * (J - (1 - 2 * η) * N) * Z + S * ((1 - 2 * η) * N) * (Z - ck) := by ring
  rw [h1]
  have htri1 := abs_add_le ((κ - S) * J * Z + S * (J - (1 - 2 * η) * N) * Z) (S * ((1 - 2 * η) * N) * (Z - ck))
  have htri2 := abs_add_le ((κ - S) * J * Z) (S * (J - (1 - 2 * η) * N) * Z)
  have ht1 : |(κ - S) * J * Z| ≤ 4 * τ * S * N := by
    rw [abs_mul, abs_mul, abs_of_nonneg hJ0, abs_of_nonneg hZ0]
    calc |κ - S| * J * Z ≤ (τ * S) * (2 * N) * (2 * ck) := by gcongr
      _ = 4 * τ * S * N * ck := by ring
      _ ≤ 4 * τ * S * N * 1 := mul_le_mul_of_nonneg_left hck1 (by positivity)
      _ = 4 * τ * S * N := mul_one _
  have ht2 : |S * (J - (1 - 2 * η) * N) * Z| ≤ 2 * τ * S * N := by
    rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_nonneg hZ0]
    calc S * |J - (1 - 2 * η) * N| * Z ≤ S * (τ * N) * (2 * ck) := by
          gcongr; exact hJ.trans hN2
      _ = 2 * τ * S * N * ck := by ring
      _ ≤ 2 * τ * S * N * 1 := mul_le_mul_of_nonneg_left hck1 (by positivity)
      _ = 2 * τ * S * N := mul_one _
  have ht3 : |S * ((1 - 2 * η) * N) * (Z - ck)| ≤ τ * S * N := by
    rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_nonneg (by nlinarith : 0 ≤ (1 - 2 * η) * N)]
    have h12η : (1 - 2 * η) * N ≤ N := by nlinarith
    calc S * ((1 - 2 * η) * N) * |Z - ck| ≤ S * N * (τ * ck) := by gcongr
      _ = τ * S * N * ck := by ring
      _ ≤ τ * S * N * 1 := mul_le_mul_of_nonneg_left hck1 (by positivity)
      _ = τ * S * N := mul_one _
  have hτSN : 0 < τ * S * N := mul_pos (mul_pos hτ0 hS) hN
  linarith only [htri1, htri2, ht1, ht2, ht3, hτSN]

private theorem vaughan_re_99 (N : ℕ) (hN3 : 3 ≤ N) (hE : Even N) (F : ℕ → ℂ)
    (hF : ∀ v, F v ≠ 0 → KcSieveInterior.V0 N < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ)) :
    (KcSieveInterior.Phi (99 / 100) N F).re =
      (KcSieveInterior.T1 (99 / 100) N F - KcSieveInterior.T2 (99 / 100) N F).re +
        (KcSieveInterior.T3 (99 / 100) N F).re := by
  have h := Conjectures.Goldbach.KcTargetLem169VaughanIdentityCutoffs (99 / 100) (by norm_num) (by norm_num)
    N hN3 hE F hF
  have hEq : KcSieveInterior.Phi (99 / 100) N F =
      (KcSieveInterior.T1 (99 / 100) N F - KcSieveInterior.T2 (99 / 100) N F) +
        KcSieveInterior.T3 (99 / 100) N F := by
    unfold KcSieveInterior.Phi KcSieveInterior.T1 KcSieveInterior.T2 KcSieveInterior.T3
      KcSieveInterior.zz KcSieveParameters.cutoff KcSieveInterior.D0 KcSieveInterior.R0
      KcSieveInterior.U0 KcSieveInterior.V0 KcSieveInterior.nu KcSieveInterior.cV KcSieveInterior.Rz
    exact h
  rw [hEq, Complex.add_re]

private theorem mid_asymptotic_eta (hMertens : KcRadWAsym.Loc.MertensBand)
    (B : ℝ) (hB12 : 12 ≤ B) (k : ℕ) (hk1 : 1 ≤ k) (η τ : ℝ) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hT1 : ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      ‖KcSieveInterior.T3 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))‖ ≤
        K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-(121 / 100 : ℝ)))
    (hT2 : ∃ K₂ : ℝ, 0 < K₂ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      ‖KcSieveInterior.T3 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N))‖ ≤
        K₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-(71 / 100 : ℝ))) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → ABGood (99 / 100) B N k →
      |TmidB B η N k - (1 - 2 * η) * (Real.log 2) ^ k * KcSieveInterior.SN N * (N : ℝ)| ≤
        13 * τ * KcSieveInterior.SN N * (N : ℝ) := by
  have hB2 : 2 ≤ B := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  let ck : ℝ := (Real.log 2) ^ k
  have hck0 : 0 < ck := pow_pos hlog2 k
  have hck1 : ck ≤ 1 := pow_le_one₀ hlog2.le hlog2le
  obtain ⟨cS, hcS, hSN⟩ := KcThm12.SN_lower
  obtain ⟨K₁, hK₁, N_t1, hT3_1⟩ := hT1
  obtain ⟨K₂, hK₂, N_t2, hT3_2⟩ := hT2
  obtain ⟨N_ti, hTI⟩ := typeI_main_B B hB12 k η hη0 hη4
  obtain ⟨N_phi, hPhi2⟩ := phi2_eval_B B k η hη0 hη4
  obtain ⟨N_lnk, hLink⟩ := link_B B k η hη0 hη4
  obtain ⟨N_kap, hKap⟩ := kappa_close_99 τ hτ0
  obtain ⟨N_tot, hTot⟩ := sum_inv_totient_B_close hMertens B hB2 k hk1 τ hτ0
  obtain ⟨N_bas, hBas⟩ := basic_large_B η hη0 hη4
  obtain ⟨M₁, hM₁⟩ := eventually_N35_le_tau (τ * cS) (by positivity)
  obtain ⟨M₂, hM₂⟩ := eventually_N_rpow_neg_le 1 9 (τ * cS) (by norm_num) (by positivity)
  obtain ⟨M₃, hM₃⟩ := eventually_N_rpow_neg_le K₁ (21 / 100) (τ * cS) (by norm_num) (by positivity)
  obtain ⟨M₄, hM₄⟩ := eventually_N_rpow_neg_le (2 * K₂) (71 / 100) τ (by norm_num) hτ0
  obtain ⟨M₅, hM₅⟩ := eventually_N35_le_tau (τ / 2) (by positivity)
  let N₀ := N_t1 + N_t2 + N_ti + N_phi + N_lnk + N_kap + N_tot + N_bas +
    M₁ + M₂ + M₃ + M₄ + M₅ + (Nat.ceil (2 / τ) + 1)
  refine ⟨N₀, fun N hN hE hG => ?_⟩
  obtain ⟨hN3, hL1, hvN, hV0u, hJ⟩ := hBas N (by omega)
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hS : 0 < KcSieveInterior.SN N := hcS.trans_le (hSN N)
  have hVpos : 0 < VnB B N k := lt_of_lt_of_le (by positivity) hG.V_lo
  have hsupp : ∀ c : ℕ → ℂ, ∀ v : ℕ, FcB B η N k c v ≠ 0 →
      KcSieveInterior.V0 N < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ) := by
    intro c v hv; unfold FcB at hv
    by_cases hw : KcSieveInterior.u0 η N ≤ v ∧ v ≤ KcSieveInterior.v0 η N
    · exact ⟨hV0u.trans_le (by exact_mod_cast hw.1), by exact_mod_cast (hw.2.trans hvN.le)⟩
    · exact absurd (ite_eq_right hw) hv
  have hV1re := vaughan_re_99 N hN3 hE (FcB B η N k (KcSieveInterior.c1 N)) (hsupp _)
  have hV2re := vaughan_re_99 N hN3 hE (FcB B η N k (KcSieveInterior.c2 N)) (hsupp _)
  have hκ_cl := hKap N (by omega) hE
  have hκ0 : 0 ≤ KcSieveInterior.kappa (99 / 100) N := by nlinarith [(abs_le.mp hκ_cl).1]
  have hκ2 : KcSieveInterior.kappa (99 / 100) N ≤ 2 * KcSieveInterior.SN N := by
    nlinarith [(abs_le.mp hκ_cl).2]
  have hre_TI : |(KcSieveInterior.T1 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N)) -
        KcSieveInterior.T2 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))).re -
      (KcSieveInterior.kappa (99 / 100) N / Real.log (N : ℝ)) *
        (KcSieveInterior.T1 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N)) -
          KcSieveInterior.T2 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N))).re| ≤
      (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) := by
    have h := (Complex.abs_re_le_norm _).trans (hTI N (by omega) hE hG)
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h
  have hre_B1 : |(KcSieveInterior.T3 (99 / 100) N (FcB B η N k (KcSieveInterior.c1 N))).re| ≤
      K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-(121 / 100 : ℝ)) :=
    (Complex.abs_re_le_norm _).trans (hT3_1 N (by omega) hE hG)
  have hre_B2 : |(KcSieveInterior.T3 (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N))).re| ≤
      K₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-(71 / 100 : ℝ)) :=
    (Complex.abs_re_le_norm _).trans (hT3_2 N (by omega) hE hG)
  have hre_Φ2 : |(KcSieveInterior.Phi (99 / 100) N (FcB B η N k (KcSieveInterior.c2 N))).re -
      (1 / VnB B N k) * ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) *
        ∑ a ∈ AsetB B N k, (1 : ℝ) / (Nat.totient a : ℝ)| ≤ (N : ℝ) ^ ((3 : ℝ) / 5) := by
    have h := (Complex.abs_re_le_norm _).trans (hPhi2 N (by omega) hE hG)
    simpa only [Complex.sub_re, Complex.ofReal_re] using h
  have hmid_err := mid_combine_scalar (VnB B N k) (Real.log (N : ℝ)) (KcSieveInterior.kappa (99 / 100) N)
    (KcSieveInterior.SN N) ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ)
    (∑ a ∈ AsetB B N k, (1 : ℝ) / (Nat.totient a : ℝ)) (TmidB B η N k) _ _ _ _ _ _ _ _ _ _ _
    hVpos hG.V_hi hL0 hκ0 hV1re hV2re (hLink N (by omega) hE hG) hre_TI hre_B1 hre_B2 hre_Φ2
  have hcS_le : cS ≤ KcSieveInterior.SN N := hSN N
  have hτcSN : τ * cS * (N : ℝ) ≤ τ * KcSieveInterior.SN N * (N : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcS_le hτ0.le) hNpos.le
  have he_1 : (N : ℝ) ^ ((3 : ℝ) / 5) ≤ τ * KcSieveInterior.SN N * (N : ℝ) :=
    (hM₁ N (by omega)).trans hτcSN
  have he_2 : Real.log (N : ℝ) * ((N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ))) ≤
      τ * KcSieveInterior.SN N * (N : ℝ) := by
    have hp : Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ)) = Real.log (N : ℝ) ^ (-(9 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (Real.log (N : ℝ))]; rw [← Real.rpow_add hL0]; norm_num
    have h1 := hM₂ N (by omega); rw [one_mul] at h1
    calc _ = (N : ℝ) * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-(10 : ℝ))) := by ring
      _ = (N : ℝ) * Real.log (N : ℝ) ^ (-(9 : ℝ)) := by rw [hp]
      _ ≤ (N : ℝ) * (τ * cS) := mul_le_mul_of_nonneg_left h1 hNpos.le
      _ = τ * cS * (N : ℝ) := by ring
      _ ≤ τ * KcSieveInterior.SN N * (N : ℝ) := hτcSN
  have he_3 : Real.log (N : ℝ) * (K₁ * (N : ℝ) * Real.log (N : ℝ) ^ (-(121 / 100 : ℝ))) ≤
      τ * KcSieveInterior.SN N * (N : ℝ) := by
    have hp : Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-(121 / 100 : ℝ)) =
        Real.log (N : ℝ) ^ (-(21 / 100 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one (Real.log (N : ℝ))]; rw [← Real.rpow_add hL0]; norm_num
    have h1 := hM₃ N (by omega)
    calc _ = (N : ℝ) * (K₁ * (Real.log (N : ℝ) * Real.log (N : ℝ) ^ (-(121 / 100 : ℝ)))) := by ring
      _ = (N : ℝ) * (K₁ * Real.log (N : ℝ) ^ (-(21 / 100 : ℝ))) := by rw [hp]
      _ ≤ (N : ℝ) * (τ * cS) := mul_le_mul_of_nonneg_left h1 hNpos.le
      _ = τ * cS * (N : ℝ) := by ring
      _ ≤ τ * KcSieveInterior.SN N * (N : ℝ) := hτcSN
  have he_4 : KcSieveInterior.kappa (99 / 100) N * (K₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-(71 / 100 : ℝ))) ≤
      τ * KcSieveInterior.SN N * (N : ℝ) := by
    have h1 := hM₄ N (by omega)
    calc _ ≤ (2 * KcSieveInterior.SN N) * (K₂ * (N : ℝ) * Real.log (N : ℝ) ^ (-(71 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_right hκ2 (by positivity)
      _ = KcSieveInterior.SN N * (N : ℝ) * ((2 * K₂) * Real.log (N : ℝ) ^ (-(71 / 100 : ℝ))) := by ring
      _ ≤ KcSieveInterior.SN N * (N : ℝ) * τ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = τ * KcSieveInterior.SN N * (N : ℝ) := by ring
  have he_5 : KcSieveInterior.kappa (99 / 100) N * (N : ℝ) ^ ((3 : ℝ) / 5) ≤
      τ * KcSieveInterior.SN N * (N : ℝ) := by
    have h1 := hM₅ N (by omega)
    calc _ ≤ (2 * KcSieveInterior.SN N) * (τ / 2 * (N : ℝ)) :=
          mul_le_mul hκ2 h1 (by positivity) (by positivity)
      _ = τ * KcSieveInterior.SN N * (N : ℝ) := by ring
  have hN2τ : 2 ≤ τ * (N : ℝ) := by
    have h1 : 2 / τ ≤ (Nat.ceil (2 / τ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / τ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nat.ceil (2 / τ) ≤ N by omega)
    have := (div_le_iff₀ hτ0).mp (h1.trans h2); linarith
  have hmt := main_term_error_scalar (KcSieveInterior.kappa (99 / 100) N) (KcSieveInterior.SN N)
    ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ)
    (∑ a ∈ AsetB B N k, (1 : ℝ) / (Nat.totient a : ℝ)) ck τ η (N : ℝ)
    hS hNpos hτ0 hτ1 hη0 hη4 hck0 hck1 hκ_cl (hTot N (by omega) hE hG) hJ (Nat.cast_nonneg _) hN2τ
  have h := abs_sub_le (TmidB B η N k)
    (KcSieveInterior.kappa (99 / 100) N * ((KcSieveInterior.v0 η N + 1 - KcSieveInterior.u0 η N : ℕ) : ℝ) *
      ∑ a ∈ AsetB B N k, (1 : ℝ) / (Nat.totient a : ℝ))
    ((1 - 2 * η) * ck * KcSieveInterior.SN N * (N : ℝ))
  linarith only [h, hmid_err, he_1, he_2, he_3, he_4, he_5, hmt]

theorem main_asymptotic_k8 (k : ℕ) (hk : 8 ≤ k) :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      let S := KcSieveInterior.SN N
      let lhs := ∑ a ∈ Afrozen k B N, Wfrozen N a
      let M := S * (N : ℝ) * ∑ a ∈ Afrozen k B N, (1 / (a : ℝ)) *
        ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
      |lhs - M| ≤ ε * M ∧
      |lhs - (Real.log 2) ^ k * S * (N : ℝ)| ≤ ε * ((Real.log 2) ^ k * S * (N : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨B, hB12, hTII⟩ := exists_B_typeII_k8 k hk
  have hB2 : 2 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hMertens : KcRadWAsym.Loc.MertensBand :=
    KcRadWAsym.Loc.mertensBand_of_short (Conjectures.Goldbach.kc_mertens_of_rh riemannHypothesis) zeroFree_half
  obtain ⟨cS, hcS, hSN⟩ := KcThm12.SN_lower
  obtain ⟨CE, hCE, hEdge⟩ := edge_bound_B B k
  refine ⟨B, hB2, fun ε hε => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  let ck : ℝ := (Real.log 2) ^ k
  have hck0 : 0 < ck := pow_pos hlog2 k
  have hck1 : ck ≤ 1 := pow_le_one₀ hlog2.le hlog2le
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε / 4 := min_le_left _ _
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  let η : ℝ := min (1 / 4) (δ * ck / (4 * (CE + 2)))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hηb : (CE + 2) * η ≤ δ * ck / 4 := by
    have h1 : η ≤ δ * ck / (4 * (CE + 2)) := min_le_right _ _
    have h2 : (CE + 2) * (δ * ck / (4 * (CE + 2))) = δ * ck / 4 := by field_simp
    nlinarith
  let τ : ℝ := min (δ * ck / 40) (1 / 2)
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ1 : τ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hτb : τ ≤ δ * ck / 40 := min_le_left _ _
  obtain ⟨hT1, hT2⟩ := hTII η hη0 hη4
  obtain ⟨N_mid, hMid⟩ := mid_asymptotic_eta hMertens B hB12 k hk1 η τ hη0 hη4 hτ0 hτ1 hT1 hT2
  obtain ⟨N_edg, hEdg⟩ := hEdge η hη0 hη4
  obtain ⟨N_ag, hAG⟩ := aBGood_eventually hMertens (99 / 100) B (by norm_num) hB2 k
  obtain ⟨N_rho, hRho⟩ := sum_inv_rho_B_close hMertens B hB2 k hk1 δ hδ0
  obtain ⟨N_sc, hSc⟩ := eventually_polyLam_scales (99 / 100) B (by norm_num) k
  let N₀ := max 3 (N_mid + N_edg + N_ag + N_rho + N_sc)
  refine ⟨N₀, le_max_left _ _, fun N hN hE => ?_⟩
  have hNbig : N_mid + N_edg + N_ag + N_rho + N_sc ≤ N := (le_max_right _ _).trans hN
  have hG : ABGood (99 / 100) B N k := hAG N (by omega) hE
  obtain ⟨hLgt1, _, hsmall_sc, _⟩ := hSc N (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hS : 0 < KcSieveInterior.SN N := hcS.trans_le (hSN N)
  have hpowN : Real.exp (2 * polyLam B N k) ^ k ≤ (N : ℝ) := by
    rw [← Real.exp_nat_mul]
    calc Real.exp (↑k * (2 * polyLam B N k)) ≤ Real.exp (Real.log (N : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (N : ℝ) := Real.exp_log hNpos
  have hAeq : AsetB B N k = Afrozen k B N := AsetB_eq_Afrozen hB0 hk1 hLgt1 hpowN
  have hWfull : ∑ a ∈ Afrozen k B N, Wfrozen N a = TfullB B N k :=
    TfullB_eq_frozen hB0 hk1 hLgt1 hpowN
  have hmid_all := hMid N (by omega) hE hG
  have hedge := hEdg N (by omega) hE hG
  have hedge0 := TedgeB_nonneg B η N k
  have hfull_err : |TfullB B N k - ck * KcSieveInterior.SN N * (N : ℝ)| ≤
      δ * (ck * KcSieveInterior.SN N * (N : ℝ)) := by
    rw [TfullB_split B η N k]
    have hdiff : TmidB B η N k + TedgeB B η N k - ck * KcSieveInterior.SN N * (N : ℝ) =
        (TmidB B η N k - (1 - 2 * η) * ck * KcSieveInterior.SN N * (N : ℝ)) +
        (TedgeB B η N k - 2 * η * ck * KcSieveInterior.SN N * (N : ℝ)) := by ring
    rw [hdiff]
    have htri := abs_add_le (TmidB B η N k - (1 - 2 * η) * ck * KcSieveInterior.SN N * (N : ℝ))
      (TedgeB B η N k - 2 * η * ck * KcSieveInterior.SN N * (N : ℝ))
    have he_abs : |TedgeB B η N k - 2 * η * ck * KcSieveInterior.SN N * (N : ℝ)| ≤
        (CE + 2) * η * KcSieveInterior.SN N * (N : ℝ) := by
      have h2η : 2 * η * ck * KcSieveInterior.SN N * (N : ℝ) ≤ 2 * η * KcSieveInterior.SN N * (N : ℝ) := by
        have hpos : 0 ≤ 2 * η * KcSieveInterior.SN N * (N : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hck1 hpos]
      rw [abs_le]; constructor <;> nlinarith
    have hSNpos : 0 < KcSieveInterior.SN N * (N : ℝ) := mul_pos hS hNpos
    have hδck : 0 < δ * ck := mul_pos hδ0 hck0
    have hτ_fin : 13 * τ * (KcSieveInterior.SN N * (N : ℝ)) ≤ (δ * ck / 2) * (KcSieveInterior.SN N * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hτb, hδck]) hSNpos.le
    have hη_fin : (CE + 2) * η * (KcSieveInterior.SN N * (N : ℝ)) ≤ (δ * ck / 4) * (KcSieveInterior.SN N * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hηb hSNpos.le
    have h34 : (δ * ck / 2) * (KcSieveInterior.SN N * (N : ℝ)) +
        (δ * ck / 4) * (KcSieveInterior.SN N * (N : ℝ)) ≤
        δ * (ck * KcSieveInterior.SN N * (N : ℝ)) := by
      have hpos3 : 0 < δ * ck * (KcSieveInterior.SN N * (N : ℝ)) := mul_pos hδck hSNpos
      linarith
    linarith only [htri, hmid_all, he_abs, hτ_fin, hη_fin, h34]
  -- Now compare `lhs` and `M` via `ck * SN N * N`
  have hM_err : |KcSieveInterior.SN N * (N : ℝ) * ∑ a ∈ Afrozen k B N, (1 / (a : ℝ)) *
        (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) -
      ck * KcSieveInterior.SN N * (N : ℝ)| ≤ δ * (ck * KcSieveInterior.SN N * (N : ℝ)) := by
    rw [← hAeq]
    have h1 := hRho N (by omega) hE hG
    have hSN0 : 0 ≤ KcSieveInterior.SN N * (N : ℝ) := (mul_pos hS hNpos).le
    have heq : KcSieveInterior.SN N * (N : ℝ) * ∑ a ∈ AsetB B N k, (1 / (a : ℝ)) *
          (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) -
        ck * KcSieveInterior.SN N * (N : ℝ) =
        (KcSieveInterior.SN N * (N : ℝ)) * (∑ a ∈ AsetB B N k, (1 / (a : ℝ)) *
          (∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)) - ck) := by ring
    rw [heq, abs_mul, abs_of_nonneg hSN0]
    calc _ ≤ (KcSieveInterior.SN N * (N : ℝ)) * (δ * ck) := mul_le_mul_of_nonneg_left h1 hSN0
      _ = δ * (ck * KcSieveInterior.SN N * (N : ℝ)) := by ring
  dsimp only
  rw [hWfull]
  let P0 := ck * KcSieveInterior.SN N * (N : ℝ)
  have hP0 : 0 < P0 := by dsimp [P0]; positivity
  let Mval := KcSieveInterior.SN N * (N : ℝ) * ∑ a ∈ Afrozen k B N, (1 / (a : ℝ)) *
    ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hM_lo : (3 / 4 : ℝ) * P0 ≤ Mval := by
    have := (abs_le.mp hM_err).1
    change - (δ * P0) ≤ Mval - P0 at this
    nlinarith only [this, hδ4, hP0]
  have htri : |TfullB B N k - Mval| ≤ 2 * δ * P0 := by
    have h := abs_sub_le (TfullB B N k) P0 Mval
    rw [abs_sub_comm P0 Mval] at h
    linarith only [h, hfull_err, hM_err]
  constructor
  · change |TfullB B N k - Mval| ≤ ε * Mval
    nlinarith only [htri, hM_lo, hδε, hδ0, hP0]
  · change |TfullB B N k - P0| ≤ ε * P0
    nlinarith only [hfull_err, hδε, hδ0, hP0]

end

end KcRadWAsym
