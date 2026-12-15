import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Mellin

noncomputable section
namespace DeltaRankin
open MeasureTheory Set Complex
open scoped Real

lemma mellinPi {ι : Type} [Countable ι] {a : ι → ℂ} {p : ι → ℝ} {F : ℝ → ℂ} {s : ℂ}
    (hp : ∀ i, a i = 0 ∨ 0 < p i) (hs : 0 < s.re)
    (hF : ∀ t ∈ Ioi 0, HasSum (fun i ↦ a i * Real.exp (-π * p i * t)) (F t))
    (h_sum : Summable fun i ↦ ‖a i‖ / (p i) ^ s.re) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * F t) (Ioi 0) ∧
    mellin F s = (π:ℂ)^(-s) * Gamma s * ∑' i, a i / (p i:ℂ)^s := by
  refine ⟨mellinInt (a := a) (p := fun i => π*p i) (fun i => (hp i).imp_right
    (mul_pos Real.pi_pos)) hs (by simpa only [neg_mul] using hF) ?_, ?_⟩
  · refine (h_sum.mul_left ((π^s.re)⁻¹)).congr fun i => ?_
    rcases hp i with h|h
    · simp [h]
    rw [Real.mul_rpow Real.pi_pos.le h.le]
    ring
  · rw [← (hasSum_mellin_pi_mul hp hs hF h_sum).tsum_eq, ← tsum_mul_left]
    exact tsum_congr fun i => mul_div_assoc .. 

lemma splitM (F : ℝ → ℂ) {s : ℂ} (hs : 1 < s.re)
    (hf : IntegrableOn (fun t : ℝ => (t:ℂ)^(s-1) * F t) (Ioi 0))
    (he : ∀ u : ℝ, 0 < u → 1 + F u⁻¹ = (u:ℂ)*(1 + F u)) :
    1 + s*(s-1)*(∫ u : ℝ in Ioi 1, F u * ((u:ℂ)^(s-1) + (u:ℂ)^(-s))) =
      s*(s-1)*mellin F s := by
  let g (u : ℝ) := (u:ℂ)^(s-1) * F u
  let j (u : ℝ) := |-(u^2)⁻¹| • g u⁻¹
  have him : (fun x : ℝ => x⁻¹) '' Ioi 1 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨inv_pos.mpr (zero_lt_one.trans hx), inv_lt_one_of_one_lt₀ hx⟩
    · intro h
      exact ⟨t⁻¹,one_lt_inv₀ h.1 |>.mpr h.2, inv_inv _⟩
  have hd : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt (fun x : ℝ => x⁻¹) (-(x^2)⁻¹) (Ioi 1) x :=
    fun x hx => (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt
  have hin : InjOn (fun x : ℝ => x⁻¹) (Ioi 1) := inv_injective.injOn
  have hj : IntegrableOn j (Ioi 1) := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hin g).mp
    rw [him]
    exact hf.mono_set Ioo_subset_Ioi_self
  have hg : IntegrableOn g (Ioi 1) := hf.mono_set (Ioi_subset_Ioi zero_le_one)
  have hm : mellin F s = (∫ t in Ioi (1:ℝ), j t) + ∫ t in Ioi (1:ℝ), g t := by
    change (∫ t in Ioi (0:ℝ), g t) = _
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hf.mono_set Ioc_subset_Ioi_self) hg, integral_Ioc_eq_integral_Ioo,
      ← him,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hin]
  have h1 : (-s).re < -1 := by simp; linarith
  have h2 : (-s-1).re < -1 := by simp; linarith
  have ha := integrableOn_Ioi_cpow_of_lt h1 (c := 1) one_pos
  have hb := integrableOn_Ioi_cpow_of_lt h2 (c := 1) one_pos
  have heq : EqOn (fun u : ℝ => F u * ((u:ℂ)^(s-1) + (u:ℂ)^(-s)))
      (fun u => j u + g u - ((u:ℂ)^(-s) - (u:ℂ)^(-s-1))) (Ioi 1) := by
    intro u hu
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
    dsimp only [j,g]
    rw [abs_neg,abs_of_pos (by positivity : 0 < (u^2)⁻¹), Complex.real_smul, ofReal_inv,
      ofReal_pow, ofReal_inv,inv_cpow_ofReal_nonneg hu0.le,cpow_neg,
      cpow_sub _ _ hu',cpow_sub _ _ hu',cpow_one, show F u⁻¹ = (u:ℂ)*(1+F u)-1 by
        linear_combination he u hu0]
    rw [inv_div,cpow_neg]
    have : (u:ℂ)^s ≠ 0 := cpow_ne_zero_iff.mpr (.inl hu')
    field_simp
    ring
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have hs1 : s-1 ≠ 0 := sub_ne_zero.mpr (by intro h; norm_num [h] at hs)
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_sub (f := fun u => j u + g u) (g := fun u : ℝ => (u:ℂ)^(-s) - (u:ℂ)^(-s-1)) (hj.integrable.add hg.integrable) (ha.integrable.sub hb.integrable),
    integral_add hj hg, integral_sub ha hb, integral_Ioi_cpow_of_lt h1 one_pos,
    integral_Ioi_cpow_of_lt h2 one_pos, hm]
  simp only [ofReal_one,one_cpow,sub_add_cancel, show -s+1 = -(s-1) by ring]
  field_simp
  ring
