import Conjectures.Tfc.Tf052.Prior45MorseScale
import Conjectures.Tfc.Tf052.Prior45MorseBase

namespace TF45
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

variable {N : ℕ} {p α c t : ℝ} {g ρ : Profile N}

private theorem pullQuotientCongr (p α : ℝ) (h : ρ =ᵐ[lebesgue N] g) :
    densityRestoringQuotient p ρ α = densityRestoringQuotient p g α := by
  unfold densityRestoringQuotient
  rw [localLq_congr_ae h, massL2_congr_ae h]
  exact congrArg (fun a => a / _) (rieszDensityEnergy_congr_ae h α)

private theorem pullMorseQ (hN : 1 ≤ N) (hp : 1 < p)
    (h : (AlphaZero.zeroParameters N p (2*p) α).IsAdmissible)
    (hc : 0 < c) (ht : 0 < t) (dg : DensityClass N (2/p) g) (hq : LocalQ p α g)
    (hn : NonnegativeAE ρ) (hm : MemLp ρ (ENNReal.ofReal (2/p)) (lebesgue N))
    (h2 : MemLp ρ 2 (lebesgue N))
    (hρ : P2Mass.amplitude (c^p) (dilate t ρ) =ᵐ[lebesgue N] g) : MorseQ p α ρ := by
  let F : Profile N → Profile N := fun v => P2Mass.amplitude (c^p) (dilate t v)
  let a := (c^p)^(2/p) * t^N
  let b := (c^p)^2 * t^N
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hA (v : Profile N) : localLq (2/p) (F v) = a * localLq (2/p) v := by
    unfold F a
    rw [P2Mass.localLq_amplitude _ _ (Real.rpow_pos_of_pos hc p).le, localLq_dilate _ _ ht, mul_assoc]
  have hB (v : Profile N) : massL2 (F v) = b * massL2 v := by
    unfold F b
    rw [P2Mass.massL2_amplitude, massL2_dilate _ ht, mul_assoc]
  have h1 : a * localLq (2/p) ρ = 1 :=
    (hA ρ).symm.trans ((localLq_congr_ae hρ _).trans dg.moment_m)
  have hq' := (scaleDensityData hN hp h hc ht hn hm h2).2.2.2
  have hbase : densityRestoringQuotient p g α = densityRestoringQuotient p ρ α :=
    (pullQuotientCongr p α hρ).symm.trans hq'
  obtain ⟨δ,hδ,hlocal⟩ := hq
  refine ⟨min (δ/b) (δ/a), lt_min (div_pos hδ hb) (div_pos hδ ha), ?_⟩
  intro v nv mv tv hv hv'
  obtain ⟨wn,wm,w2,wq⟩ := scaleDensityData hN hp h hc ht nv mv tv
  rw [← wq, ← hbase]
  apply hlocal (F v) wn wm w2
  · have he : F (v-ρ) = F v - F ρ := by
      funext x
      simp only [F, P2Mass.amplitude, dilate, Pi.sub_apply, mul_sub]
    have hs : F (v-ρ) =ᵐ[lebesgue N] F v - g := by
      rw [he]
      exact (EventuallyEq.rfl : F v =ᵐ[lebesgue N] F v).sub hρ
    rw [← massL2_congr_ae hs, hB, mul_comm]
    exact (lt_div_iff₀ hb).mp (lt_of_lt_of_le hv (min_le_left _ _))
  · rw [hA, ← h1, ← mul_sub, abs_mul, abs_of_pos ha, mul_comm]
    exact (lt_div_iff₀ ha).mp (lt_of_lt_of_le hv' (min_le_right _ _))

theorem scaledMorseQ (hN : 1 ≤ N) (hp : 1 < p)
    (h : (AlphaZero.zeroParameters N p (2*p) α).IsAdmissible)
    (hc : 0 < c) (ht : 0 < t) (dg : DensityClass N (2/p) g) (hq : LocalQ p α g)
    (he : ρ =ᵐ[lebesgue N] P2Mass.amplitude (c^p) (dilate t g)) : MorseQ p α ρ := by
  obtain ⟨nn,mm,tt,_⟩ := scaleDensityData hN hp h hc ht dg.nonnegative dg.memLp_m dg.memLp_two
  have hn : NonnegativeAE ρ := by
    filter_upwards [he,nn] with x hx hx'
    exact hx.symm ▸ hx'
  apply pullMorseQ hN hp h (inv_pos.mpr hc) (inv_pos.mpr ht) dg hq hn
    ((memLp_congr_ae he).mpr mm) ((memLp_congr_ae he).mpr tt)
  have he' : ∀ᵐ x ∂(volume : Measure (Space N)), ρ x = P2Mass.amplitude (c^p) (dilate t g) x := he
  filter_upwards [(quasiMeasurePreserving_smul (volume : Measure (Space N)) ht.ne').ae he'] with x hx
  change ρ (t • x) = c^p * g (t⁻¹ • t • x) at hx
  change (c⁻¹)^p * ρ ((t⁻¹)⁻¹ • x) = g x
  rw [inv_inv, hx, inv_smul_smul₀ ht.ne', Real.inv_rpow hc.le, inv_mul_cancel_left₀
    (Real.rpow_pos_of_pos hc p).ne']

end TF45
