import Conjectures.Tfc.Tf052.Prior45BoundFar
import Conjectures.Tfc.Tf052.Prior45BoundScalar
import Conjectures.Tfc.Tf039.AlphaZeroCriticalFatou

/- Use the signed pair identity and its Gamma coefficient limits from Tf039. -/
namespace TF45
open MeasureTheory Filter Topology Set TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile

theorem slopeBound {N : ℕ} (hN : 1 ≤ N) {γ c : ℝ} (hg : 0<γ) (hc : 0<c) (C : ℝ) :
    ∃ B ε : ℝ, 0<B ∧ 0<ε ∧ ∀ a : ℝ, 0≤a → a<ε → ∀ h : Profile N, MemLp h 2 volume →
      massL2 h = 1 → Integrable (fun x => (1+‖x‖)^γ*h x^2) volume →
      (a=0 → FiniteNearForm h ∧ c*(∫ x,(1+‖x‖)^γ*h x^2)-C ≤ criticalForm h) →
      (0<a → Integrable (pairIntegrand (rieszKernel N a) h h) (volume.prod volume) ∧
        1+a*(c*(∫ x,(1+‖x‖)^γ*h x^2)-C) ≤ pairEnergy (rieszKernel N a) h h) →
      (∫ x,(1+‖x‖)^γ*h x^2) ≤ B ∧ extendedNearTranslationIntegral a h ≤ ENNReal.ofReal B := by
  let k := 1 / sphereCoefficient N
  have hk : 0<k := one_div_pos.mpr (sphereCoefficient_pos hN)
  let A := firstCoefficient N + 1
  have hA : firstCoefficient N < A := lt_add_one _
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have ev : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), a < (N:ℝ) ∧ a ≤ γ/4 ∧ (kernelMassFactor N a-1)/a ≤ A ∧
      k/2 ≤ rieszConstant N a/a ∧ rieszConstant N a/a ≤ 2*k := by
    have hl := rieszConstant_div_alpha_tendsto hN
    filter_upwards [(eventually_lt_nhds hn).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds (show 0<γ/4 by positivity)).filter_mono nhdsWithin_le_nhds,
      (kernelMassFactor_first_order hN).eventually (gt_mem_nhds hA),
      hl.eventually (lt_mem_nhds (half_lt_self hk)),hl.eventually (gt_mem_nhds (show k<2*k by linarith))]
      with a h1 h2 h3 h4 h5
    exact ⟨h1,h2.le,h3.le,h4.le,h5.le⟩
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ev
  obtain ⟨B,hB,hb⟩ := absorb hc hk (integral_nonneg (env_pos (N:=N) (γ:=γ)) (μ:=volume)) A C
  refine ⟨B,ε,hB,hε,?_⟩
  intro a ha ha' h hf hm hi h0 h1
  let M := ∫ x,(1+‖x‖)^γ*h x^2
  have hm' : 0 ≤ M := cost_nonneg γ h
  have hn' := nearTranslationIntegral_nonneg a h
  rcases ha.eq_or_lt with e|hp
  · subst a
    obtain ⟨hfin,hcrit⟩ := h0 rfl
    have hu : c*M-C ≤ A-k/2*nearTranslationIntegral 0 h+k*farCorrelationIntegral 0 h := by
      unfold criticalForm at hcrit
      rw [hm,mul_one] at hcrit
      refine hcrit.trans ?_
      unfold k
      rw [show nearTranslationIntegral 0 h/(2*sphereCoefficient N) =
        1/sphereCoefficient N/2*nearTranslationIntegral 0 h by ring,
        show farCorrelationIntegral 0 h/sphereCoefficient N = 1/sphereCoefficient N*farCorrelationIntegral 0 h by ring]
      exact add_le_add_left (sub_le_sub_right hA.le _) _
    obtain ⟨hmb,hnb⟩ := hb M _ _ k hm' hn' (half_le_self hk.le) (by linarith) hu
      (fun _ ht => farEst hg h hf hm hi ht (by positivity))
    have hz : ENNReal.ofReal (nearTranslationIntegral 0 h) = extendedNearTranslationIntegral 0 h :=
      ofReal_integral_eq_lintegral_ofReal hfin
        (Eventually.of_forall fun z => criticalNearIntegrand_nonneg 0 h z)
    exact ⟨hmb,hz ▸ ENNReal.ofReal_le_ofReal hnb⟩
  · obtain ⟨han,hag,hf1,hr,hr'⟩ := he (show a ∈ Ioo 0 ε from ⟨hp,ha'⟩)
    obtain ⟨hint,hlo⟩ := h1 hp
    have hu : c*M-C ≤ (pairEnergy (rieszKernel N a) h h - massL2 h)/a := by
      rw [hm,le_div_iff₀ hp,mul_comm]
      exact le_sub_iff_add_le'.mpr hlo
    rw [(pairEnergy_first_order_identity hN hp han hf hint).2,hm,mul_one,
      show rieszConstant N a/(2*a) = rieszConstant N a/a/2 by ring] at hu
    obtain ⟨hmb,hnb⟩ := hb M _ _ _ hm' hn' hr hr'
      (hu.trans (add_le_add_left (sub_le_sub_right hf1 _) _))
      (fun _ ht => farEst hg h hf hm hi ht hag)
    rw [← nearTranslationIntegral_ofReal_eq hN hp han hf]
    exact ⟨hmb,ENNReal.ofReal_le_ofReal hnb⟩
end TF45
