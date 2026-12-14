import Conjectures.Tfc.Tf047.VariQuad
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set Metric
noncomputable section
namespace TF47
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

def jump (d r x : ℝ) : ℝ := (x+d)^r-x^r

private theorem jump_moment {f : Profile N} (hf : Continuous f) {B : Set (Space N)}
    (hB : IsCompact (closure B)) (h : MeasurableSet B) (d r : ℝ) (hr : 0 < r)
    (hi : (∫ x,f x^r) = 1) :
    let u := B.indicator (fun _ => (1:ℝ))
    let F := fun x => f x + d * u x
    Integrable (fun x => F x^r) volume ∧ (∫ x, F x^r)-1 = ∫ x in B,jump d r (f x) := by
  intro u F
  have ii := Integrable.of_integral_ne_zero (hi.trans_ne one_ne_zero)
  have hj : Continuous (fun x => jump d r (f x)) :=
    ((hf.add continuous_const).rpow_const (fun _ => Or.inr hr.le)).sub
      (hf.rpow_const (fun _ => Or.inr hr.le))
  have ij := (hj.continuousOn.integrableOn_compact hB (μ:=volume)).mono_set subset_closure
  have eq : (fun x => F x^r) = fun x => f x^r+B.indicator (fun z => jump d r (f z)) x := by
    funext x
    by_cases hx : x ∈ B <;> simp [F,u,hx,jump]
  rw [eq]
  refine ⟨ii.add (ij.integrable_indicator h),?_⟩
  rw [integral_add ii (ij.integrable_indicator h),hi,integral_indicator h]
  ring

private theorem div_price {c d v j x m n a b : ℝ} (hv : 0 < v)
    (h : c+2*d*(c*j)+d^2*x ≤ c*(1+(a*m+b*n)+(a*m+b*n)^2)) :
    2*d*(c*(j/v))+d^2*(x/v) ≤ c*((a*(m/v)+b*(n/v))+v*(a*(m/v)+b*(n/v))^2) := by
  field_simp
  linarith only [h]

theorem State.variAt (a : State s C) (i : ℕ) (hc : 0<C i)
    (x : Space N) (r : ℝ) (hr : 0<r) (d : ℝ)
    (hd : ∀ z ∈ ball x r, 0 ≤ a.ρ i z + d) :
    let B := ball x r
    let V := volume.real B
    let u := B.indicator (fun _ => (1:ℝ))
    let J := fun t => (∫ z in B, jump d t (a.ρ i z))/V
    let Z := massExponent (s.par i)*J (2/p)+localExponent (s.par i)*J (s.n i)
    2*d*(C i*((∫ z in B,g (2/p) (s.n i) (s.θ i) (a.ρ i z))/V))+
      d^2*((∫ z,epair (s.α i) u u z ∂volume.prod volume)/V) ≤ C i*(Z+V*Z^2) := by
  intro B V u J Z
  have hB : IsCompact (closure B) := (isCompact_closedBall x r).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall
  have h : MeasurableSet B := measurableSet_ball
  let f := fun z => a.ρ i z + d*u z
  have hf : Measurable f := (a.cont i).measurable.add
    (measurable_const.mul (measurable_const.indicator h))
  have fp (z) : 0 ≤ f z := by
    by_cases hz : z ∈ B
    · simpa only [f,u,indicator_of_mem hz,mul_one] using hd z hz
    · simpa only [f,u,indicator_of_notMem hz,mul_zero,add_zero] using (a.pos i z).le
  have adm : (s.par i).IsAdmissible := s.adm i
  have hp := zero_lt_one.trans s.hp
  obtain ⟨hm,em⟩ := jump_moment (a.cont i) hB h d _ (div_pos two_pos hp) (a.mone i)
  obtain ⟨hn,en⟩ := jump_moment (a.cont i) hB h d (s.n i) (div_pos adm.q_pos hp) (a.none i)
  have he := (a.competeMeas i f hf fp hm hn).2
  have hq := a.quad i B hB h d
  dsimp only at hq
  change (∫ z,epair (s.α i) f f z ∂volume.prod volume) ≤ _ at he
  have hh := exponents_dilation adm
  have hmin : 1 ≤ massExponent (s.par i)+localExponent (s.par i) := by
    apply le_of_mul_le_mul_left _ adm.N_pos_real
    rw [hh,mul_one]
    exact le_add_of_nonneg_right adm.alpha_pos.le
  have hmax : massExponent (s.par i)+localExponent (s.par i) ≤ 2 := by
    apply le_of_mul_le_mul_left _ adm.N_pos_real
    rw [hh]
    linarith [adm.alpha_lt_N]
  have hv := vari_price (massExponent_pos adm).le (localExponent_pos adm).le hmin hmax
    (integral_nonneg (μ:=volume) fun z => Real.rpow_nonneg (fp z) (2/p))
    (integral_nonneg (μ:=volume) fun z => Real.rpow_nonneg (fp z) (s.n i))
  unfold f u at hv
  rw [em,en] at hv
  rw [mul_assoc] at he
  have H := (hq.symm.trans_le he).trans (mul_le_mul_of_nonneg_left hv hc.le)
  exact div_price (show 0<V from ENNReal.toReal_pos
    (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne) H

end TF47
