import Conjectures.Tfc.Tf052.Prior45WeightGrowth
import Conjectures.Tfc.Tf042.Variation
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
namespace TF45
variable {N : ℕ} {m γ c C : ℝ}

theorem secLower (hn : 1 ≤ N) (hm : 1 < m) (hu : m < 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f g : Profile N,
    (∃ F : ℝ → ℝ, AntitoneOn F (Ici 0) ∧ ∀ᵐ x ∂volume, f x = F ‖x‖) →
    (∃ G : ℝ → ℝ, AntitoneOn G (Ici 0) ∧ ∀ᵐ x ∂volume, g x = G ‖x‖) →
    (∫ x, |f x|^m) = 1 → (∫ x, |g x|^m) = 1 →
    (∀ᵐ x ∂volume, 0 < f x) → (∀ᵐ x ∂volume, 0 < g x) →
    ∀ᵐ x ∂volume, c*(1+‖x‖)^((N:ℝ)*(2-m)/m)-C ≤ Dot042.secPower (m-1) (f x) (g x) := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨c,C,hc,hC,h⟩ := uniformGrowth (N:=N) hm hu 0 (m-1) (sub_pos.mpr hm)
  refine ⟨c,C,hc,hC,?_⟩
  rintro f g ⟨F,hF,he⟩ ⟨G,hG,hg⟩ hf1 hg1 hp hq
  have h₁ := h hF he hf1 (radialPos hF he hp)
  have h₂ := h hG hg hg1 (radialPos hG hg hq)
  filter_upwards [he,hg,hp,hq] with x ex gx px qx
  obtain ⟨v,hv,ev⟩ := Dot042.power_between (m-1) px qx
  rw [ev,show m-1-1 = m-2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos ((lt_min px qx).trans_le hv.1) hv.2 (by linarith : m-2 ≤ 0))
    (sub_pos.mpr hm).le)
  rcases le_total (f x) (g x) with hl|hl
  · rw [max_eq_right hl,gx]
    simpa only [zero_add] using h₂ _ (norm_nonneg x)
  · rw [max_eq_left hl,ex]
    simpa only [zero_add] using h₁ _ (norm_nonneg x)

theorem secLim (m : ℝ) {a b : ℕ → ℝ} {z : ℝ} (hz : 0 < z)
    (ha : Tendsto a atTop (𝓝 z)) (hb : Tendsto b atTop (𝓝 z)) :
    Tendsto (fun i => Dot042.secPower (m-1) (a i) (b i)) atTop (𝓝 ((m-1)*z^(m-2))) := by
  let v (i : ℕ) := if h : 0 < a i ∧ 0 < b i then
    (Dot042.power_between (m-1) h.1 h.2).choose else z
  have hv : ∀ᶠ i in atTop, v i ∈ Icc (min (a i) (b i)) (max (a i) (b i)) ∧
      Dot042.secPower (m-1) (a i) (b i) = (m-1)*(v i)^(m-2) := by
    filter_upwards [ha.eventually (lt_mem_nhds hz),hb.eventually (lt_mem_nhds hz)] with i hi hj
    unfold v
    rw [show m-2=m-1-1 by ring,dite_eq_left (And.intro hi hj)]
    exact (Dot042.power_between (m-1) hi hj).choose_spec
  have hv' : Tendsto v atTop (𝓝 z) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ha.min hb) (by simpa using ha.max hb)
      (hv.mono fun _ h => h.1.1) (hv.mono fun _ h => h.1.2)
  exact (tendsto_const_nhds.mul (hv'.rpow_const (Or.inl hz.ne'))).congr'
    (hv.mono fun _ h => h.2.symm)

theorem secInt {f g : Profile N} (hm : 1 < m)
    (hf : MemLp f (ENNReal.ofReal m) volume) (hg : MemLp g (ENNReal.ofReal m) volume)
    (hp : ∀ᵐ x ∂volume, 0 < f x) (hq : ∀ᵐ x ∂volume, 0 < g x) :
    Integrable (fun x => Dot042.secPower (m-1) (f x) (g x)*(f x-g x)^2) volume := by
  have hm0 := zero_lt_one.trans hm
  have hi {F : Profile N} (h : MemLp F (ENNReal.ofReal m) volume) :
      Integrable (fun x => |F x|^m) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hm0.le] using
      (integrable_norm_rpow_iff h.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hm0)
        ENNReal.ofReal_ne_top).mpr h
  have he (x : Space N) : Dot042.secPower (m-1) (f x) (g x)*(f x-g x)^2 =
      ((f x)^(m-1)-(g x)^(m-1))*(f x-g x) := by
    rw [sq,← mul_assoc,Dot042.secPower_mul]
  simp_rw [he]
  refine ((hi hf).add (hi hg)).mono' ?_ ?_
  · have ha := hf.aestronglyMeasurable.aemeasurable
    have hb := hg.aestronglyMeasurable.aemeasurable
    exact (((ha.pow_const (m-1)).sub (hb.pow_const (m-1))).mul (ha.sub hb)).aestronglyMeasurable
  filter_upwards [hp,hq] with x ha hb
  simp only [Real.norm_eq_abs, Pi.add_apply, abs_of_pos ha, abs_of_pos hb]
  have hn : 0 ≤ ((f x)^(m-1)-(g x)^(m-1))*(f x-g x) := by
    rcases le_total (g x) (f x) with h|h
    · exact mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb.le h (by linarith))) (sub_nonneg.mpr h)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr
      (Real.rpow_le_rpow ha.le h (by linarith))) (sub_nonpos.mpr h)
  rw [abs_of_nonneg hn]
  have heq (z : ℝ) (hz : 0 < z) : z^(m-1)*z = z^m := by
    rw [←Real.rpow_add_one hz.ne', sub_add_cancel]
  nlinarith [heq _ ha, heq _ hb, mul_pos (Real.rpow_pos_of_pos ha (m-1)) hb,
    mul_pos (Real.rpow_pos_of_pos hb (m-1)) ha]
end TF45
