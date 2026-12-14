import Mathlib
import Main
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612

/-!
# Fourier L² Decay for Gallagher (1975)

Uses the verified GRH Linnik-5 estimates in `Conjectures.Cuts.Taskd7633dd858178f9bdbc49612`
(`Lk5H.outside_mass` and `lk5_inputs` / `lk5_pair_energy`) to prove that for every `δ > 0`,
for sufficiently large `K` and all large `X`:
  `∑_{n ∈ I} (diffAvg X K n)^2 ≤ δ * (2 * X)`.
-/

namespace Gallagher1975

open Finset Filter MeasureTheory
open scoped BigOperators Classical Topology

noncomputable section

def diffAvg (X K n : ℕ) : ℝ :=
  (∑ t : Fin K → Fin (Goldbach.Linnik.ell (Goldbach.Y X)),
    ((ArithmeticFunction.vonMangoldt (n - Goldbach.Linnik.powSum t) : ℝ) -
      Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t))) /
    ((Goldbach.Linnik.ell (Goldbach.Y X) : ℝ) ^ K)

private lemma continuous_F (X : ℕ) : Continuous (Goldbach.F X) := by
  unfold Goldbach.F Goldbach.expSum
  refine continuous_finsetSum _ fun m _ => ?_
  exact continuous_const.mul (Goldbach.LinnikAssembly.continuous_e_mul (m : ℝ))

private lemma eventually_rpow_saving_small (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, C * Goldbach.x X ^ (1 - Goldbach.Linnik.saving) ≤ δ * (Goldbach.Y X : ℝ) := by
  have hs : 0 < Goldbach.Linnik.saving := by unfold Goldbach.Linnik.saving; norm_num
  have htend : Tendsto (fun X : ℕ => (X : ℝ) ^ (-Goldbach.Linnik.saving)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop
  have hpos : 0 < (2 * δ) / (|C| + 1) := by positivity
  filter_upwards [htend.eventually (gt_mem_nhds hpos), eventually_ge_atTop 1] with X hX hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hpow : (X : ℝ) ^ (1 - Goldbach.Linnik.saving) = (X : ℝ) * (X : ℝ) ^ (-Goldbach.Linnik.saving) := by
    rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]
  have hC : C ≤ |C| + 1 := by linarith [le_abs_self C]
  have hmul : (|C| + 1) * (X : ℝ) ^ (-Goldbach.Linnik.saving) ≤ 2 * δ := by
    have hlt := mul_lt_mul_of_pos_left hX (show 0 < |C| + 1 by positivity)
    have heq : (|C| + 1) * (2 * δ / (|C| + 1)) = 2 * δ := by
      field_simp [(show |C| + 1 ≠ 0 by positivity)]
    linarith [hlt, heq]
  unfold Goldbach.x Goldbach.Y
  push_cast
  rw [hpow]
  have hnn : 0 ≤ (X : ℝ) ^ (-Goldbach.Linnik.saving) := Real.rpow_nonneg hXpos.le _
  calc C * ((X : ℝ) * (X : ℝ) ^ (-Goldbach.Linnik.saving))
      ≤ (|C| + 1) * ((X : ℝ) * (X : ℝ) ^ (-Goldbach.Linnik.saving)) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg hXpos.le hnn)
    _ = ((|C| + 1) * (X : ℝ) ^ (-Goldbach.Linnik.saving)) * (X : ℝ) := by ring
    _ ≤ (2 * δ) * (X : ℝ) := mul_le_mul_of_nonneg_right hmul hXpos.le
    _ = δ * (2 * (X : ℝ)) := by ring

theorem fourier_L2_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      ∀ᶠ X : ℕ in atTop,
        (∫ α, ‖Goldbach.F X α‖ ^ 2 *
            ‖Goldbach.Linnik.zMean (Goldbach.Linnik.ell (Goldbach.Y X)) α‖ ^ (2 * K)
            ∂Goldbach.Linnik.haar) ≤
          δ * (Goldbach.Y X : ℝ) := by
  have hGRH : DirichletLZerosOnLine := LFunction_eq_zero_re
  obtain ⟨_, hpair_fn, hpb_fn, _⟩ := Goldbach.lk5_inputs
  have hpair := hpair_fn hGRH (hpb_fn hGRH) 1 one_pos
  obtain ⟨C_out, hC_out, hout⟩ := Goldbach.Lk5H.outside_mass hGRH
  let M_pair : ℝ := |Goldbach.Linnik5.pairConstant5| + 2
  have hM_pos : 0 < M_pair := by dsimp [M_pair]; positivity
  have hlam0 : 0 ≤ Goldbach.Linnik.lam := by unfold Goldbach.Linnik.lam; norm_num
  have hlam1 : Goldbach.Linnik.lam < 1 := by unfold Goldbach.Linnik.lam; norm_num
  have htend_lam : Tendsto (fun m : ℕ => Goldbach.Linnik.lam ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1
  obtain ⟨m₀, hm₀⟩ := (htend_lam.eventually (gt_mem_nhds (show 0 < (δ / 2) / M_pair by positivity))).exists_forall_of_atTop
  refine ⟨max 2 (m₀ + 2), le_max_left _ _, ?_⟩
  intro K hK
  have hK2 : 2 ≤ K := le_trans (le_max_left _ _) hK
  have hKm : m₀ ≤ 2 * K - 2 := by
    have : m₀ + 2 ≤ K := le_trans (le_max_right _ _) hK
    omega
  have hlam_bound : Goldbach.Linnik.lam ^ (2 * K - 2) * M_pair ≤ δ / 2 := by
    have hlt := hm₀ (2 * K - 2) hKm
    have hmul := mul_lt_mul_of_pos_right hlt hM_pos
    have heq : (δ / 2) / M_pair * M_pair = δ / 2 := by field_simp [hM_pos.ne']
    linarith [hmul, heq]
  filter_upwards [hpair, hout, eventually_rpow_saving_small C_out (δ / 2) (half_pos hδ)] with X hX_pair hX_out hX_save
  set l := Goldbach.Linnik.ell (Goldbach.Y X)
  set gInt : ℝ → ℝ := fun α => ‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ (2 * K)
  have hcont_g : Continuous gInt :=
    (((continuous_F X).norm.pow 2).mul ((Goldbach.LinnikAssembly.continuous_zMean l).norm.pow (2 * K)))
  have hint_g : Integrable gInt Goldbach.Linnik.haar :=
    Goldbach.LinnikAssembly.integrable_haar_real hcont_g
  have hmeas_bad : MeasurableSet (Goldbach.Linnik.bad (Goldbach.Y X)) :=
    Goldbach.LinnikAssembly.measurableSet_bad (Goldbach.Y X)
  have hsplit := (MeasureTheory.integral_add_compl hmeas_bad hint_g).symm
  -- Bound on `bad (Y X)`
  have hcont_F2 : Continuous (fun α => ‖Goldbach.F X α‖ ^ 2) := (continuous_F X).norm.pow 2
  have hint_F2 : Integrable (fun α => ‖Goldbach.F X α‖ ^ 2) Goldbach.Linnik.haar :=
    Goldbach.LinnikAssembly.integrable_haar_real hcont_F2
  have hbad_le : (∫ α in Goldbach.Linnik.bad (Goldbach.Y X), gInt α ∂Goldbach.Linnik.haar) ≤
      Goldbach.Linnik.mass (Goldbach.Linnik.bad (Goldbach.Y X)) (Goldbach.F X) := by
    unfold Goldbach.Linnik.mass
    refine MeasureTheory.setIntegral_mono_on hint_g.integrableOn hint_F2.integrableOn hmeas_bad ?_
    intro α _
    dsimp only [gInt]
    have hz1 : ‖Goldbach.Linnik.zMean l α‖ ≤ 1 := Goldbach.LinnikAssembly.norm_zMean_le l α
    have hpow1 : ‖Goldbach.Linnik.zMean l α‖ ^ (2 * K) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
    calc ‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ (2 * K)
        ≤ ‖Goldbach.F X α‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow1 (sq_nonneg _)
      _ = ‖Goldbach.F X α‖ ^ 2 := mul_one _
  -- Bound on `(bad (Y X))ᶜ`
  have hcont_pe : Continuous (fun α => ‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ 2) :=
    ((continuous_F X).norm.pow 2).mul ((Goldbach.LinnikAssembly.continuous_zMean l).norm.pow 2)
  have hint_pe : Integrable (fun α => ‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ 2) Goldbach.Linnik.haar :=
    Goldbach.LinnikAssembly.integrable_haar_real hcont_pe
  have hcompl_le : (∫ α in (Goldbach.Linnik.bad (Goldbach.Y X))ᶜ, gInt α ∂Goldbach.Linnik.haar) ≤
      Goldbach.Linnik.lam ^ (2 * K - 2) * Goldbach.Linnik.pairEnergy X := by
    have hsub : (∫ α in (Goldbach.Linnik.bad (Goldbach.Y X))ᶜ, gInt α ∂Goldbach.Linnik.haar) ≤
        ∫ α in (Goldbach.Linnik.bad (Goldbach.Y X))ᶜ,
          Goldbach.Linnik.lam ^ (2 * K - 2) * (‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ 2)
          ∂Goldbach.Linnik.haar := by
      refine MeasureTheory.setIntegral_mono_ae_restrict hint_g.integrableOn
        (hint_pe.const_mul _).integrableOn ?_
      have hae_circ : ∀ᵐ α ∂(Goldbach.Linnik.haar.restrict (Goldbach.Linnik.bad (Goldbach.Y X))ᶜ),
          α ∈ Goldbach.Linnik.circle := by
        rw [Goldbach.Linnik.haar, MeasureTheory.Measure.restrict_restrict hmeas_bad.compl]
        exact MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right
          (MeasureTheory.ae_restrict_mem measurableSet_Ico)
      have hae_nbad : ∀ᵐ α ∂(Goldbach.Linnik.haar.restrict (Goldbach.Linnik.bad (Goldbach.Y X))ᶜ),
          α ∉ Goldbach.Linnik.bad (Goldbach.Y X) :=
        MeasureTheory.ae_restrict_mem hmeas_bad.compl
      filter_upwards [hae_circ, hae_nbad] with α hαc hαnb
      have hreg : Goldbach.Linnik.zMean l α ∈ Goldbach.Linnik.region Goldbach.Linnik.lam := by
        by_contra hnot
        exact hαnb ⟨hαc, hnot⟩
      have hz_le : ‖Goldbach.Linnik.zMean l α‖ ≤ Goldbach.Linnik.lam :=
        Goldbach.Linnik.Deviation.norm_le_of_mem_region hlam0 hreg
      have hexp : 2 * K = (2 * K - 2) + 2 := by omega
      dsimp only [gInt]
      rw [hexp, pow_add]
      have hpow_le : ‖Goldbach.Linnik.zMean l α‖ ^ (2 * K - 2) ≤ Goldbach.Linnik.lam ^ (2 * K - 2) :=
        pow_le_pow_left₀ (norm_nonneg _) hz_le (2 * K - 2)
      calc ‖Goldbach.F X α‖ ^ 2 * (‖Goldbach.Linnik.zMean l α‖ ^ (2 * K - 2) * ‖Goldbach.Linnik.zMean l α‖ ^ 2)
          = ‖Goldbach.Linnik.zMean l α‖ ^ (2 * K - 2) * (‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ 2) := by ring
        _ ≤ Goldbach.Linnik.lam ^ (2 * K - 2) * (‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [MeasureTheory.integral_const_mul] at hsub
    have hmono : (∫ α in (Goldbach.Linnik.bad (Goldbach.Y X))ᶜ,
          ‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ 2 ∂Goldbach.Linnik.haar) ≤
        Goldbach.Linnik.pairEnergy X := by
      unfold Goldbach.Linnik.pairEnergy
      exact MeasureTheory.setIntegral_le_integral hint_pe
        (Filter.Eventually.of_forall fun α => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    exact hsub.trans (mul_le_mul_of_nonneg_left hmono (pow_nonneg hlam0 _))
  have hpair_le : Goldbach.Linnik.pairEnergy X ≤ M_pair * (Goldbach.Y X : ℝ) := by
    have hpc : Goldbach.Linnik5.pairConstant5 + 1 ≤ M_pair := by
      dsimp [M_pair]; linarith [le_abs_self Goldbach.Linnik5.pairConstant5]
    exact hX_pair.trans (mul_le_mul_of_nonneg_right hpc (Nat.cast_nonneg _))
  have hpart2 : Goldbach.Linnik.lam ^ (2 * K - 2) * Goldbach.Linnik.pairEnergy X ≤ (δ / 2) * (Goldbach.Y X : ℝ) := by
    calc Goldbach.Linnik.lam ^ (2 * K - 2) * Goldbach.Linnik.pairEnergy X
        ≤ Goldbach.Linnik.lam ^ (2 * K - 2) * (M_pair * (Goldbach.Y X : ℝ)) :=
          mul_le_mul_of_nonneg_left hpair_le (pow_nonneg hlam0 _)
      _ = (Goldbach.Linnik.lam ^ (2 * K - 2) * M_pair) * (Goldbach.Y X : ℝ) := by ring
      _ ≤ (δ / 2) * (Goldbach.Y X : ℝ) := mul_le_mul_of_nonneg_right hlam_bound (Nat.cast_nonneg _)
  have hpart1 : (∫ α in Goldbach.Linnik.bad (Goldbach.Y X), gInt α ∂Goldbach.Linnik.haar) ≤ (δ / 2) * (Goldbach.Y X : ℝ) :=
    (hbad_le.trans hX_out).trans hX_save
  linarith [hsplit, hpart1, hpart2, hcompl_le]

private lemma parseval_finset_nat (S : Finset ℕ) (c : ℕ → ℂ) :
    (∫ α, ‖∑ n ∈ S, c n * Goldbach.e ((n : ℝ) * α)‖ ^ 2 ∂Goldbach.Linnik.haar) =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hint_eq : ∀ α : ℝ,
      ((‖∑ n ∈ S, c n * Goldbach.e ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ S, ∑ m ∈ S, (c n * starRingEnd ℂ (c m)) * Goldbach.e (((((n : ℤ) - (m : ℤ) : ℤ) : ℝ)) * α) := by
    intro α
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, Goldbach.Fourier.conj_e]
    have he : Goldbach.e ((n : ℝ) * α) * Goldbach.e (-((m : ℝ) * α)) =
        Goldbach.e (((((n : ℤ) - (m : ℤ) : ℤ) : ℝ)) * α) := by
      rw [← Goldbach.Fourier.e_add]
      congr 1; push_cast; ring
    calc (c n * Goldbach.e ((n : ℝ) * α)) * (starRingEnd ℂ (c m) * Goldbach.e (-((m : ℝ) * α)))
        = (c n * starRingEnd ℂ (c m)) * (Goldbach.e ((n : ℝ) * α) * Goldbach.e (-((m : ℝ) * α))) := by ring
      _ = _ := by rw [he]
  have hI := Goldbach.LinnikAssembly.integral_sum_sum_e S S
    (fun n m => c n * starRingEnd ℂ (c m)) (fun n m => (n : ℤ) - (m : ℤ))
  have hL : (∫ α, ((‖∑ n ∈ S, c n * Goldbach.e ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) ∂Goldbach.Linnik.haar) =
      ((∫ α, ‖∑ n ∈ S, c n * Goldbach.e ((n : ℝ) * α)‖ ^ 2 ∂Goldbach.Linnik.haar : ℝ) : ℂ) :=
    integral_ofReal
  have hR : (∑ n ∈ S, ∑ m ∈ S, if (n : ℤ) - (m : ℤ) = 0 then c n * starRingEnd ℂ (c m) else 0) =
      ((∑ n ∈ S, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hinner : (∑ m ∈ S, if (n : ℤ) - (m : ℤ) = 0 then c n * starRingEnd ℂ (c m) else 0) =
        c n * starRingEnd ℂ (c n) := by
      rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hmn
        rw [if_neg (by omega)]
      · intro h; exact absurd hn h
    rw [hinner, Complex.mul_conj', ← Complex.ofReal_pow]
  apply Complex.ofReal_injective
  rw [← hL, ← hR, ← hI]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hint_eq)

theorem sum_diffAvg_sq_le_integral (X K : ℕ) (hl : 0 < Goldbach.Linnik.ell (Goldbach.Y X))
    (hK2l : K * 2 ^ Goldbach.Linnik.ell (Goldbach.Y X) < Goldbach.Y X) :
    ∑ n ∈ Finset.Icc (K * 2 ^ Goldbach.Linnik.ell (Goldbach.Y X) + 1) (Goldbach.Y X),
      (diffAvg X K n) ^ 2 ≤
      ∫ α, ‖Goldbach.F X α‖ ^ 2 *
        ‖Goldbach.Linnik.zMean (Goldbach.Linnik.ell (Goldbach.Y X)) α‖ ^ (2 * K)
        ∂Goldbach.Linnik.haar := by
  set l := Goldbach.Linnik.ell (Goldbach.Y X)
  set N := Goldbach.Y X
  set M := N + K * 2 ^ l
  set P : Finset (ℕ × (Fin K → Fin l)) := (Finset.Icc 1 N) ×ˢ (Finset.univ : Finset (Fin K → Fin l))
  let c : ℕ → ℂ := fun n =>
    ∑ p ∈ P.filter (fun p => p.1 + Goldbach.Linnik.powSum p.2 = n), Goldbach.f X p.1
  have hpoly : ∀ α : ℝ,
      Goldbach.F X α * Goldbach.Linnik.G l α ^ K =
        ∑ n ∈ Finset.Icc 1 M, c n * Goldbach.e ((n : ℝ) * α) := by
    intro α
    rw [Goldbach.F, Goldbach.expSum, Goldbach.LinnikAssembly.G_pow, Finset.sum_mul_sum]
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ P, p.1 + Goldbach.Linnik.powSum p.2 ∈ Finset.Icc 1 M := by
      intro p hp
      obtain ⟨hm, _⟩ := Finset.mem_product.mp hp
      have hm1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hm).1
      have hmN : p.1 ≤ N := (Finset.mem_Icc.mp hm).2
      have hp_le : Goldbach.Linnik.powSum p.2 ≤ K * 2 ^ l := Goldbach.LinnikAssembly.powSum_le p.2
      exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [M]; omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [c]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpeq : p.1 + Goldbach.Linnik.powSum p.2 = n := (Finset.mem_filter.mp hp).2
    rw [mul_assoc, ← Goldbach.Fourier.e_add]
    congr 2
    have : ((p.1 : ℝ) + (Goldbach.Linnik.powSum p.2 : ℝ)) = (n : ℝ) := by exact_mod_cast hpeq
    rw [← add_mul, this]
  have hparseval : (∫ α, ‖Goldbach.F X α * Goldbach.Linnik.G l α ^ K‖ ^ 2 ∂Goldbach.Linnik.haar) =
      ∑ n ∈ Finset.Icc 1 M, ‖c n‖ ^ 2 := by
    rw [← parseval_finset_nat (Finset.Icc 1 M) c]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α => by dsimp only; rw [hpoly α])
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hlk_pos : (0 : ℝ) < (l : ℝ) ^ (2 * K) := pow_pos hlpos (2 * K)
  have hscale : (∫ α, ‖Goldbach.F X α‖ ^ 2 * ‖Goldbach.Linnik.zMean l α‖ ^ (2 * K) ∂Goldbach.Linnik.haar) =
      (∑ n ∈ Finset.Icc 1 M, ‖c n‖ ^ 2) / (l : ℝ) ^ (2 * K) := by
    rw [← hparseval, ← MeasureTheory.integral_div]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α => ?_)
    dsimp only
    rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm K 2]
    unfold Goldbach.Linnik.zMean
    rw [norm_div, Complex.norm_natCast, div_pow, mul_div_assoc]
  rw [hscale, Finset.sum_div]
  have hsub : Finset.Icc (K * 2 ^ l + 1) N ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [M]; omega⟩
  have hsum_eq : ∑ n ∈ Finset.Icc (K * 2 ^ l + 1) N, (diffAvg X K n) ^ 2 =
      ∑ n ∈ Finset.Icc (K * 2 ^ l + 1) N, ‖c n‖ ^ 2 / (l : ℝ) ^ (2 * K) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hc_eq : c n = ((∑ t : Fin K → Fin l,
        ((ArithmeticFunction.vonMangoldt (n - Goldbach.Linnik.powSum t) : ℝ) -
          Goldbach.modelR (Goldbach.Q₀ X) (n - Goldbach.Linnik.powSum t)) : ℝ) : ℂ) := by
      dsimp only [c]
      rw [Complex.ofReal_sum]
      refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 hp1 p2 hp2 h2
        have e1 := (Finset.mem_filter.mp hp1).2
        have e2 := (Finset.mem_filter.mp hp2).2
        rw [h2] at e1
        exact Prod.ext (by omega) h2
      · intro t _
        have ht_le : Goldbach.Linnik.powSum t ≤ K * 2 ^ l := Goldbach.LinnikAssembly.powSum_le t
        refine ⟨(n - Goldbach.Linnik.powSum t, t), ?_, rfl⟩
        dsimp only [P]
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      · intro p hp
        have e1 := (Finset.mem_filter.mp hp).2
        have hp1 : p.1 = n - Goldbach.Linnik.powSum p.2 := by omega
        rw [hp1]
        unfold Goldbach.f Goldbach.g Goldbach.vM Goldbach.model
        push_cast; rfl
    rw [hc_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold diffAvg
    rw [div_pow, ← pow_mul, mul_comm K 2]
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg (sq_nonneg _) hlk_pos.le

end

end Gallagher1975
