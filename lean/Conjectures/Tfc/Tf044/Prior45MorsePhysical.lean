import Conjectures.Tfc.Tf044.Prior45LocalEL
import Conjectures.Tfc.Tf044.Prior45BaseCore
import Conjectures.Tfc.Tf044.Prior45MorseWave
import Conjectures.Tfc.Tf044.Prior45LocalRegular

-- Adapted from Goldbach Proofs Tf045.MorseScale (Apache-2.0).
section Prior45MorseScale
namespace TF45
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {N : ℕ} {p α c t : ℝ} {g : Profile N}

private theorem scaleRootQuotient (hN : 1 ≤ N) (hp : 1 < p)
    (h : (AlphaZero.zeroParameters N p (2*p) α).IsAdmissible)
    (hn : NonnegativeAE g) (hm : MemLp g (ENNReal.ofReal (2/p)) (lebesgue N))
    (h2 : MemLp g 2 (lebesgue N)) :
    densityRestoringQuotient p g α =
      AlphaZero.quotient (AlphaZero.zeroParameters N p (2*p) α) (densityRoot p g) := by
  have hp0 := zero_lt_one.trans hp
  change _ = interaction (AlphaZero.zeroParameters N p (2*p) α) (densityRoot p g) /
    (massL2 (densityRoot p g) ^ AlphaZero.massExponent (AlphaZero.zeroParameters N p (2*p) α) *
    localLq (2*p) (densityRoot p g) ^ AlphaZero.localExponent (AlphaZero.zeroParameters N p (2*p) α))
  rw [partial_root_interaction_eq_pair h hn hm h2, partial_root_massL2 hp0 hn,
    partial_root_localLq hp0 hn, AlphaZero.critical_massExponent hN hp α,
    AlphaZero.critical_localExponent hN hp α]
  rfl

theorem scaleDensityData (hN : 1 ≤ N) (hp : 1 < p)
    (h : (AlphaZero.zeroParameters N p (2*p) α).IsAdmissible)
    (hc : 0 < c) (ht : 0 < t)
    (hn : NonnegativeAE g) (hm : MemLp g (ENNReal.ofReal (2/p)) (lebesgue N))
    (h2 : MemLp g 2 (lebesgue N)) :
    let w := P2Mass.amplitude (c^p) (dilate t g)
    NonnegativeAE w ∧ MemLp w (ENNReal.ofReal (2/p)) (lebesgue N) ∧
      MemLp w 2 (lebesgue N) ∧ densityRestoringQuotient p w α = densityRestoringQuotient p g α := by
  let w := P2Mass.amplitude (c^p) (dilate t g)
  have cp := Real.rpow_pos_of_pos hc p
  have wn : NonnegativeAE w := by
    have he := (quasiMeasurePreserving_smul (volume : Measure (Space N)) (inv_ne_zero ht.ne')).ae hn
    filter_upwards [he] with x hx
    exact mul_nonneg cp.le hx
  have wm : MemLp w (ENNReal.ofReal (2/p)) (lebesgue N) := (memLp_dilate hm ht).const_mul _
  have w2 : MemLp w 2 (lebesgue N) := (memLp_dilate h2 ht).const_mul _
  refine ⟨wn,wm,w2,?_⟩
  have hroot : densityRoot p w = P2Mass.amplitude c (dilate t (densityRoot p g)) := by
    funext x
    simp only [w, densityRoot, P2Mass.amplitude, dilate, absPow, abs_mul, abs_of_pos cp,
      Real.mul_rpow cp.le (abs_nonneg _), one_div]
    rw [← Real.rpow_mul hc.le, mul_inv_cancel₀ (zero_lt_one.trans hp).ne', Real.rpow_one]
  change densityRestoringQuotient p w α = _
  rw [scaleRootQuotient hN hp h wn wm w2, scaleRootQuotient hN hp h hn hm h2]
  let P := AlphaZero.zeroParameters N p (2*p) α
  refine (congrArg (AlphaZero.quotient P) hroot).trans ?_
  let v : Profile P.N := densityRoot p g
  change AlphaZero.quotient P (P2Mass.amplitude c (dilate t v)) = AlphaZero.quotient P v
  have hf : 0 < c ^ (2 * P.p) * t ^ ((P.N : ℝ) + P.alpha) :=
    mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos ht _)
  unfold AlphaZero.quotient
  erw [AlphaZero.interaction_amplitude P (dilate t v) hc, interaction_dilate P v ht,
    AlphaZero.momentProduct_amplitude_dilate h v hc ht, ← mul_assoc, mul_div_mul_left _ _ hf.ne']

end TF45
end Prior45MorseScale

-- Adapted from Goldbach Proofs Tf045.MorsePull (Apache-2.0).
section Prior45MorsePull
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
end Prior45MorsePull

-- Adapted from Goldbach Proofs Tf045.MorsePhysical (Apache-2.0).
section Prior45MorsePhysical
namespace TF45
open TfcTf000 TfcTf000.CriticalProfile MeasureTheory MeasureTheory.Measure Filter Topology
variable {N : ℕ} {p α : ℝ} {g : Profile N}

theorem physicalMorseQ (d : TF45Base.Domain N α p (2*p))
    (dg : DensityClass N (2/p) g) (hg : LocalQ p α g)
    {w : Profile N} (he : w =ᵐ[volume] phys p α g) :
    MorseQ p α (absPow p w) := by
  obtain ⟨hc,ht,_⟩ := physData d dg
  have hp : 1 < p := d.adm.p_gt_one
  refine scaledMorseQ (N := N) d.adm.1 hp d.adm hc ht dg hg ?_
  let t := physScale p α g
  let c := criticalPhysicalAmplitude N p α
  have hr : ∀ᵐ x ∂(volume : Measure (Space N)), absPow p (densityRoot p g) x = g x :=
    densityRoot_density_ae (zero_lt_one.trans hp) dg.nonnegative
  filter_upwards [he, (quasiMeasurePreserving_smul (volume : Measure (Space N))
    (inv_ne_zero ht.ne')).ae hr] with x hx hx'
  change absPow p w x = c^p * g (t⁻¹ • x)
  change absPow p (densityRoot p g) (t⁻¹ • x) = g (t⁻¹ • x) at hx'
  change w x = c * densityRoot p g (t⁻¹ • x) at hx
  rw [← hx']
  change |w x| ^ p = _
  rw [hx]
  exact P2Mass.absPow_amplitude p (densityRoot p g) hc.le (t⁻¹ • x)

theorem liftDomain (hN : 1 ≤ N) (hp : 1 < p) (hp2 : p < 2) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, TF45Base.Domain N a p (2*p) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  filter_upwards [eventually_mem_nhdsWithin,
    (gt_mem_nhds (lt_min two_pos hn)).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds (mul_pos hn (sub_pos.mpr hp))).filter_mono nhdsWithin_le_nhds]
    with a ha hlow hac
  exact ⟨criticalParameters_isAdmissible hN hp ha (lt_min_iff.mp hlow).2 hac,
    hlow, hp2, le_rfl⟩

end TF45
end Prior45MorsePhysical
