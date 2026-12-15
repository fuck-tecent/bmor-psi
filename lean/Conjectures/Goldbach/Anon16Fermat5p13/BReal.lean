import Conjectures.Goldbach.Anon16Fermat5p13.BRam

noncomputable section
namespace F513Real
open NumberField
open scoped ComplexConjugate

private theorem real_root (t : ℂ)
    (ht : t^6-13*t^5+65*t^4-156*t^3+182*t^2-91*t+13=0) : conj t = t := by
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((2-t)^2-4) (by decide : 0 < 2)
  let u := (2-t+v)/2
  have hu : u^2+(t-2)*u+1=0 := by
    unfold u
    linear_combination hv/4
  have h0 : u ≠ 0 := by intro he; rw [he] at hu; norm_num at hu
  have htu : t=2-u-u⁻¹ := by
    field_simp
    linear_combination hu
  have hpow : u^13=1 := by
    have he : u^13-1=(u-1)*u^6*
        (t^6-13*t^5+65*t^4-156*t^3+182*t^2-91*t+13) := by
      rw [htu]
      field_simp
      ring
    rw [ht,mul_zero] at he
    exact sub_eq_zero.mp he
  have hn := Complex.norm_eq_one_of_pow_eq_one hpow (by decide)
  have hc : conj u=u⁻¹ := by
    apply mul_left_cancel₀ h0
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ h0]
    norm_num
  rw [htu,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  apply real_root (φ L)
  simpa only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] using congrArg φ L_eq

instance realK : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

end F513Real
