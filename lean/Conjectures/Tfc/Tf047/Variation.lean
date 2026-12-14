import Conjectures.Tfc.Tf047.VariBound
import Conjectures.Tfc.Tf047.VariAverage
import Conjectures.Tfc.Tf047.BallSelf
import Conjectures.Tfc.Tf047.BallSharp

/- Local comparison at a flat scale, with the exact full quotient from TF050.
The constant perturbation on the ball is finite, retaining the entire scalar
remainder rather than only its Hessian. -/
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set Metric
noncomputable section
namespace TF47
variable {N : ℕ} {q₀ : ℝ} {s : Family N (4/3) q₀} {C : ℕ → ℝ}

private theorem weight_limits (hq : ∀ i, s.q i = 4) :
    Tendsto (fun i => massExponent (s.par i)) atTop (𝓝 (2/3)) ∧
    Tendsto (fun i => localExponent (s.par i)) atTop (𝓝 (1/3)) ∧
    Tendsto s.θ atTop (𝓝 (1/2)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0<N by have := s.hN; omega)
  have hm : Tendsto (fun i => massExponent (s.par i)) atTop (𝓝 (2/3)) := by
    simp only [Family.par,massExponent,hq]
    convert ((((s.ta.const_add (N:ℝ)).const_mul 4).sub_const (2*(N:ℝ)*(4/3))).div_const
      ((N:ℝ)*(4-2))) using 2
    field_simp
    ring
  refine ⟨hm,?_,?_⟩
  · simp only [Family.par,localExponent,hq]
    convert (((s.ta.const_sub ((N:ℝ)*(4/3-1))).const_mul 2).div_const ((N:ℝ)*(4-2))) using 2
    field_simp
    ring
  · convert hm.div_const (4/3) using 2
    · rfl
    norm_num

private theorem variationPos (a : State s C) (hq : ∀ i, s.q i=4) (x : ℕ → Space N) (r : ℕ → ℝ)
    (hr : ∀ i, 0<r i) (tr : Tendsto r atTop (𝓝 0)) {A y : ℝ}
    (ta : Tendsto (fun i => r i^s.α i) atTop (𝓝 A))
    (flat : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z ∈ ball (x i) (r i), |a.ρ i z-y|≤ε)
    (v : ℝ) (hv : 0<v) :
    v^(3/2:ℝ)/3+v^3/6-(y^(3/2:ℝ)/3+y^3/6)-(Real.sqrt y+y^2)/2*(v-y) ≥ A*(v-y)^2/2 := by
  let d := v-y
  have he : 2/((4:ℝ)/3) = 3/2 := by norm_num
  have hn (i) : s.n i = 3 := by unfold Family.n; rw [hq]; norm_num
  obtain ⟨hm,hb,hθ⟩ := weight_limits hq
  have hj (t : ℝ) (ht : 0<t) := variAverage a x r hr flat tendsto_const_nhds
    (b := (0:ℝ)) (fun w => jump d t w.2)
    (((continuous_snd.add continuous_const).rpow_const (fun _ => Or.inr ht.le)).sub
      (continuous_snd.rpow_const (fun _ => Or.inr ht.le)))
  have hg := variAverage a x r hr flat hθ (fun w => g (3/2) 3 w.1 w.2)
    ((continuous_fst.mul (continuous_snd.rpow_const (fun _ => Or.inr (by norm_num)))).add
      ((continuous_const.sub continuous_fst).mul
        (continuous_snd.rpow_const (fun _ => Or.inr (by norm_num)))))
  have hz := (hm.mul (hj (3/2) (by norm_num))).add (hb.mul (hj 3 (by norm_num)))
  have tc := a.sharpLimit
  have hh := ball_self s.hN s.ha s.ta hr ta x
  have hl := ((tc.mul hg).const_mul (2*d)).add (hh.const_mul (d^2))
  have hu := tc.mul (hz.add ((variVol s.hN x r hr tr).mul (hz.pow 2)))
  have h := le_of_tendsto_of_tendsto hl hu (by
    filter_upwards [flat (v/2) (half_pos hv),tc.eventually (lt_mem_nhds zero_lt_one)]
      with i hi hc
    have hd (z) (hz : z ∈ ball (x i) (r i)) : 0 ≤ a.ρ i z + d := by
      unfold d
      linarith [(abs_le.mp (hi z hz)).1]
    simpa only [he,hn,epair] using a.variAt i hc (x i) (r i) (hr i) d hd)
  simp only [g,jump,d,show y+(v-y)=v by ring,show (3:ℝ)/2-1=1/2 by norm_num,
    show (3:ℝ)-1=2 by norm_num,← Real.sqrt_eq_rpow,Real.rpow_two,
    show ∀ z : ℝ,z^(3:ℝ)=z^3 from fun _ => by simp] at h
  linarith only [h]

theorem variation (a : State s C) (hq : ∀ i, s.q i=4) (x : ℕ → Space N) (r : ℕ → ℝ)
    (hr : ∀ i, 0<r i) (tr : Tendsto r atTop (𝓝 0)) {A y : ℝ}
    (ta : Tendsto (fun i => r i^s.α i) atTop (𝓝 A)) (_hy : 0≤y)
    (flat : ∀ ε : ℝ, 0<ε → ∀ᶠ i in atTop, ∀ z ∈ ball (x i) (r i), |a.ρ i z-y|≤ε)
    (v : ℝ) (hv : 0≤v) :
    v^(3/2:ℝ)/3+v^3/6-(y^(3/2:ℝ)/3+y^3/6)-(Real.sqrt y+y^2)/2*(v-y) ≥ A*(v-y)^2/2 := by
  have tv : Tendsto (fun z : ℝ => z) (𝓝[>] v) (𝓝 v) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu := (((tv.rpow_const (p:=3/2) (Or.inr (by norm_num))).div_const 3).add
    ((tv.pow 3).div_const 6)).sub_const (y^(3/2:ℝ)/3+y^3/6)
  have hm := (tv.sub_const y).const_mul ((Real.sqrt y+y^2)/2)
  have hd := (((tv.sub_const y).pow 2).const_mul A).div_const 2
  exact le_of_tendsto_of_tendsto hd (hu.sub hm) (by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact variationPos a hq x r hr tr ta flat z (hv.trans_lt hz))

end TF47
