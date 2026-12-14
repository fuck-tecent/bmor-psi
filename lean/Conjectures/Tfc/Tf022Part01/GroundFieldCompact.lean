import Conjectures.Tfc.Tf022Part01.GroundFieldRows
import Conjectures.Tfc.Tf022Part01.FieldAscoli
open MeasureTheory TfcTf000 SmallSetInteraction PotentialRegularity Filter HardCap
namespace CriticalScale
theorem ground_field_compact {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 2<p) (hr : r=2*N*p/((N:ℝ)+α)) (q : ℕ → ℝ) (v : ℕ → Profile N)
    (hqr : ∀ i, r<q i) (hg : ∀ i, IsGroundState ⟨N,α,p,q i⟩ (v i))
    (hR : ∀ i, ∃ R : ℝ, 0<R ∧ ∀ x, R≤‖x‖ → v i x=0)
    (hcap : ∀ i, 1≤essSup (v i) (lebesgue N)) :
    let V := fun i => densityPotential N α (scaledSource α p (q i) (v i))
    ∃ (W : C(Space N,ℝ)) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoLocallyUniformly (V ∘ φ) W atTop := by
  intro V
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hn0 ha
  have hm := sub_pos.mpr han
  have hp0 : 0<p := by linarith
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  let s := 2*(N:ℝ)/((N:ℝ)-α)
  have ht1 : 1<t := by dsimp [t]; rw [lt_div_iff₀ hs]; linarith
  have hs1 : 1<s := by dsimp [s]; rw [lt_div_iff₀ hm]; linarith
  have ht0 := zero_lt_one.trans ht1
  have hs0 := zero_lt_one.trans hs1
  have hconj : s.HolderConjugate t := Real.holderConjugate_iff.mpr ⟨hs1,by dsimp [s,t]; field_simp [hn0.ne',hs.ne',hm.ne']; ring⟩
  have hfar : (N:ℝ)<((N:ℝ)-α)*s := by dsimp [s]; rw [mul_comm, div_mul_cancel₀ _ hm.ne']; linarith
  let f := fun i => scaledSource α p (q i) (v i)
  let B := (momentBound N α p)^(1/t)
  have H (i : ℕ) : Integrable (f i) (lebesgue N) ∧ MemLp (f i) (ENNReal.ofReal t) (lebesgue N) ∧
      (∀ᵐ x ∂lebesgue N, ‖f i x‖≤1) ∧ (eLpNorm (f i) (ENNReal.ofReal t) (lebesgue N)).toReal≤B := by
    let M := essSup (v i) (lebesgue N)
    have hM : 1≤M := hcap i
    obtain ⟨R,hR,htail⟩ := hR i
    let l := M^((q i-2*p)/α)
    let w := fun x => v i (l • x)/M
    let ρ := absPow p w
    have hMp := zero_lt_one.trans_le hM
    have hl : 0<l := Real.rpow_pos_of_pos hMp _
    obtain ⟨hI,hb,_⟩ := density_inputs (a:=⟨N,α,p,q i⟩) (hg i) hR htail hl (peak_ae_bound (hg i)).1 hMp
    have hI' : Integrable ρ (lebesgue N) := hI
    have hLp : MemLp ρ (ENNReal.ofReal t) (lebesgue N) := by
      apply (integrable_norm_rpow_iff hI'.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top).1
      rw [ENNReal.toReal_ofReal ht0.le]
      apply hI'.mono' (hI'.aestronglyMeasurable.norm.aemeasurable.pow_const t).aestronglyMeasurable
      filter_upwards [hb] with x hx
      change ‖‖ρ x‖^t‖≤ρ x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg hx.1]
      simpa using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one ht1.le
    have hpt : p*t=r := by dsimp [t]; rw [hr]; ring
    have he x : (ρ x)^t=|w x|^r := by
      change (|w x|^p)^t=|w x|^r
      rw [←Real.rpow_mul (abs_nonneg _),hpt]
    change Integrable ρ _ ∧ MemLp ρ _ _ ∧ (∀ᵐ x ∂lebesgue N, ‖ρ x‖≤1) ∧ (eLpNorm ρ _ _).toReal≤B
    refine ⟨hI',hLp,hb.mono (fun x h => by rw [Real.norm_of_nonneg (show 0≤ρ x from h.1)]; exact h.2),?_⟩
    have hpr : p<r := by rw [hr,lt_div_iff₀ hs]; nlinarith [mul_pos hp0 hm]
    have hmom := critical_moment_bound hn ha hr (hp.trans hpr) (hqr i) hp (hg i) hM
    change localLq r w ≤ momentBound N α p at hmom
    have hpos x : 0≤ρ x := Real.rpow_nonneg (abs_nonneg _) _
    rw [hLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht0.le]
    simp_rw [Real.norm_of_nonneg (hpos _),he]
    change (ENNReal.ofReal ((localLq r w)^t⁻¹)).toReal ≤ B
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (localLq_nonneg r w) _)]
    simpa only [B,one_div] using Real.rpow_le_rpow (localLq_nonneg r w) hmom (inv_nonneg.mpr ht0.le)

  apply field_subsequence V
  · intro x₀
    apply Metric.equicontinuousAt_iff.mpr
    intro ε he
    obtain ⟨δ,hδ,h⟩ := ground_field_rows hn ha han hp hr q v hqr hg hR hcap x₀ he
    exact ⟨δ,hδ,fun x hx i => (dist_comm (V i x₀) (V i x)).trans_lt (h x hx i)⟩
  · intro x
    let K := (∫ y, (clippedKernel N α 1 y)^s ∂lebesgue N)^(1/s)
    have hK : 0≤K := Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (clippedKernel_nonneg ha han zero_lt_one y) _) _
    refine ⟨K*B+kernelMassOne N α,?_⟩
    intro i
    have hnni (y : Space N) : 0≤f i y := Real.rpow_nonneg (abs_nonneg _) _
    have hV : 0≤V i x := integral_nonneg fun y => mul_nonneg (rieszKernel_nonneg ha han _) (hnni y)
    rw [abs_of_nonneg hV]
    have hlocal : ∀ᵐ y ∂lebesgue N, y∈Metric.ball x 2 → ‖f i y‖≤1 := (H i).2.2.1.mono fun y h _ => h
    have hd := (densityPotential_clipped_error hn ha han (H i).1 (by norm_num : (0:ℝ)<2) zero_le_one
      hlocal (δ:=1) zero_lt_one (by norm_num) (x:=x) (by simp)).2
    simp only [Real.norm_eq_abs,Real.one_rpow,one_mul] at hd
    have hc := clipped_holder hn ha han zero_lt_one hs0 hfar hconj (H i).2.1 (ae_of_all _ hnni) x
    have hL := (H i).2.2.2
    rw [(H i).2.1.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal ht0.le] at hL
    simp_rw [Real.norm_of_nonneg (hnni _)] at hL
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (hnni y) _) _)] at hL
    change clippedPotential N α 1 (f i) x ≤ K*(∫ y, (f i y)^t ∂lebesgue N)^(1/t) at hc
    rw [one_div] at hc
    have hu := hc.trans (mul_le_mul_of_nonneg_left hL hK)
    change |V i x-clippedPotential N α 1 (f i) x| ≤ kernelMassOne N α at hd
    linarith [(abs_le.mp hd).2]
end CriticalScale
