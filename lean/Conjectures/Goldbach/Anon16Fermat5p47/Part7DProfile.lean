import Conjectures.Goldbach.Anon16Fermat5p47.Part2Class
import Conjectures.Goldbach.Anon16Fermat5p47.Part7Support
import Conjectures.Goldbach.Anon16Fermat5p47.Part7DUnits
import Conjectures.Goldbach.Anon16Fermat5p47.Part5RamifiedCharts

noncomputable section
namespace Fermat547.D47
open NumberField IsDedekindDomain NumberField.InfinitePlace
open Fermat547.UnitCert (cover)

theorem rank_eq : NumberField.Units.rank K = 23 := by
  classical
  let pb := AdjoinRoot.powerBasis monic_f.ne_zero
  have hone : nrRealPlaces K ≤ 1 := by
    rw [←card_real_embeddings,Fintype.card_le_one_iff_subsingleton]
    constructor
    intro g h
    apply Subtype.ext
    have he : g.2.embedding θ = h.2.embedding θ := by
      apply (Odd.strictMono_pow (R := ℝ) (by decide : Odd (47:ℕ))).injective
      change g.2.embedding θ ^ 47 = h.2.embedding θ ^ 47
      rw [← map_pow,← map_pow,theta_eq]
      simp only [map_neg,map_div₀,map_pow,map_ofNat]
    have hc : g.val.toRatAlgHom = h.val.toRatAlgHom := by
      apply pb.algHom_ext
      change g.val pb.gen = h.val pb.gen
      have hgen : pb.gen = θ := AdjoinRoot.powerBasis_gen monic_f.ne_zero
      rw [hgen,←g.2.coe_embedding_apply,←h.2.coe_embedding_apply,he]
    exact congrArg AlgHom.toRingHom hc
  have hs := card_add_two_mul_card_eq_rank K
  rw [field_degree] at hs
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem global_bad {a₃ a₁ : ℕ} (huRows : Rows a₃ a₁ 0 24) (hodd : NoTwo) {z : K} (hz : z ≠ 0) (hn : ¬ IsSquare z)
    (hv : ∀ v : HeightOneSpectrum (𝓞 K), IsSquare (v.valuation K z))
    (v : HeightOneSpectrum (𝓞 K))
    (hv2 : (2:𝓞 K) ∈ v.asIdeal) :
    let D := Localization.AtPrime v.asIdeal
    ∃ (c : 𝓞 K) (r : ℕ), Gap (algebraMap (𝓞 K) D lambda) r (algebraMap (𝓞 K) D c) ∧
      c ∉ v.asIdeal ∧ (r < 46 ∧ r ≠ a₃ ∧ r ≠ a₁) ∧ ∃ x : K, z = (c:K)*x^2 := by
  let D := Localization.AtPrime v.asIdeal
  let φ := algebraMap (𝓞 K) D
  have hp : Prime (φ lambda) := local_prime v hv2
  have h5 : IsUnit (5:D) := five_unit v hv2
  have he : (φ lambda)^47 ∣ 2 := by
    rw [←map_pow,lambda_pow,map_mul,map_pow,map_ofNat,map_ofNat]
    obtain ⟨d,hd⟩ := (h5.pow 26).exists_right_inv
    exact ⟨d,by rw [mul_assoc,hd,mul_one]⟩
  obtain ⟨hc,g,⟨i0,h0⟩,hs⟩ := assemble hp h5 huRows
  have hi : ∀ i j, i ≠ j → ∀ w : (𝓞 K)ˣ, g i * g j ≠ w^2 := by
    intro i j hij w hw
    obtain ⟨n,_,hn',hg⟩ := hs i j hij
    apply hg.no_square hp he (by omega) (φ w.val)
    rw [←map_mul,←Units.val_mul,hw,Units.val_pow_eq_pow_val,map_pow]
  obtain ⟨u,x,hu⟩ := unit_square hodd hz hv
  obtain ⟨i,w,hw⟩ := cover field_degree rank_eq hc g hi u
  have heq : z = ((g i).val:K)*((w.val:K)*x)^2 := by
    rw [hu,hw,Units.val_mul,Units.val_pow_eq_pow_val]
    simp only [RingOfIntegers.coe_eq_algebraMap,map_mul,map_pow]
    ring
  have hne : i ≠ i0 := by
    rintro rfl
    apply hn
    rw [heq,h0,Units.val_one,RingOfIntegers.coe_eq_algebraMap,map_one,one_mul]
    exact IsSquare.sq _
  obtain ⟨n,_,hr,hg⟩ := hs i i0 hne
  rw [h0,Units.val_one,map_one,mul_one] at hg
  exact ⟨(g i).val,n,hg,fun h => v.isPrime.ne_top
    (v.asIdeal.eq_top_of_isUnit_mem h (g i).isUnit),hr,_,heq⟩

end Fermat547.D47
end
