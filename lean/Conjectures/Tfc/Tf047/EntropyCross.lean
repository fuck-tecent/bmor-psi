import Conjectures.Tfc.Tf047.EntropySlope

open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology
noncomputable section
namespace TF47

variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

def epair (α : ℝ) (f g : Profile N) (z : Space N × Space N) :=
  rieszKernel N α (z.1-z.2)*f z.1*g z.2

def epos (a b : Profile N) (x : Space N) := max (a x-b x) 0

theorem epair_self (a : State s C) (i : ℕ)
    (hi : Integrable (epair (s.α i) (a.ρ i) (a.ρ i)) (volume.prod volume)) :
    (∫ z, epair (s.α i) (a.ρ i) (a.ρ i) z ∂volume.prod volume) = C i := by
  have hm := a.mone i
  have hn := a.none i
  have im := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have jn := Integrable.of_integral_ne_zero (hn.trans_ne one_ne_zero)
  rw [integral_prod _ hi]
  calc
    _ = ∫ x, C i * (s.θ i * (a.ρ i x)^(2/p)+(1-s.θ i)*(a.ρ i x)^(s.n i)) := by
      apply integral_congr_ae
      filter_upwards with x
      have e := congrArg (fun r : ℝ => r*a.ρ i x) (a.eq i x)
      rw [←integral_mul_const] at e
      unfold epair
      dsimp only
      convert e using 1
      · apply integral_congr_ae
        filter_upwards with y
        ring
      · unfold g
        rw [mul_assoc (C i),add_mul,mul_assoc (s.θ i),mul_assoc (1-s.θ i),
          ←Real.rpow_add_one (a.pos i x).ne',←Real.rpow_add_one (a.pos i x).ne',
          sub_add_cancel,sub_add_cancel]
    _ = _ := by
      rw [integral_const_mul,integral_add (im.const_mul _) (jn.const_mul _),
        integral_const_mul,integral_const_mul,hm,hn]
      ring

private theorem epos_int (a b : State s C) (i : ℕ)
    (hf : Integrable (epair (s.α i) (a.ρ i ⊔ b.ρ i) (a.ρ i ⊔ b.ρ i)) (volume.prod volume)) :
    Integrable (epair (s.α i) (epos (a.ρ i) (b.ρ i)) (epos (b.ρ i) (a.ρ i))) (volume.prod volume) := by
  have hm : Measurable (epos (a.ρ i) (b.ρ i)) :=
    (((a.cont i).sub (b.cont i)).max continuous_const).measurable
  have hn : Measurable (epos (b.ρ i) (a.ρ i)) :=
    (((b.cont i).sub (a.cont i)).max continuous_const).measurable
  have hk : Measurable (fun z : Space N × Space N => rieszKernel N (s.α i) (z.1-z.2)) :=
    (rieszKernel_measurable N (s.α i)).comp (measurable_fst.sub measurable_snd)
  refine hf.mono' ((hk.mul (hm.comp measurable_fst)).mul (hn.comp measurable_snd)).aestronglyMeasurable ?_
  filter_upwards with z
  have hk0 := rieszKernel_nonneg (s.ha i) (show s.α i < N from (s.adm i).alpha_lt_N) (z.1-z.2)
  have h1 := a.pos i z.1
  have h2 := b.pos i z.2
  simp only [epair,epos,Pi.sup_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (max_le (by linarith [b.pos i z.1,le_max_left (a.ρ i z.1) (b.ρ i z.1)])
      (h1.le.trans (le_max_left _ _))) hk0)
    (max_le (by linarith [a.pos i z.2,le_max_right (a.ρ i z.2) (b.ρ i z.2)])
      (h2.le.trans (le_max_right _ _))) (le_max_right _ _) (by positivity)

theorem entropy_cross (a b : State s C) (i : ℕ)
    (hi : Integrable (epair (s.α i) (a.ρ i) (a.ρ i)) (volume.prod volume))
    (hj : Integrable (epair (s.α i) (b.ρ i) (b.ρ i)) (volume.prod volume))
    (hf : Integrable (epair (s.α i) (a.ρ i ⊔ b.ρ i) (a.ρ i ⊔ b.ρ i)) (volume.prod volume))
    (hg : Integrable (epair (s.α i) (a.ρ i ⊓ b.ρ i) (a.ρ i ⊓ b.ρ i)) (volume.prod volume)) :
    let f := a.ρ i ⊔ b.ρ i
    let u := a.ρ i ⊓ b.ρ i
    let X := epair (s.α i) (epos (a.ρ i) (b.ρ i)) (epos (b.ρ i) (a.ρ i))
    Integrable X (volume.prod volume) ∧ 2*C i + 2*(∫ z,X z ∂volume.prod volume) =
      (∫ z,epair (s.α i) f f z ∂volume.prod volume) + (∫ z,epair (s.α i) u u z ∂volume.prod volume) := by
  intro f u X
  have ix : Integrable X (volume.prod volume) := epos_int a b i hf
  refine ⟨ix,?_⟩
  have iz : Integrable (fun z : Space N × Space N => X z.swap) (volume.prod volume) := ix.swap
  rw [show 2*C i = (∫ z,epair (s.α i) (a.ρ i) (a.ρ i) z ∂volume.prod volume) +
      (∫ z,epair (s.α i) (b.ρ i) (b.ρ i) z ∂volume.prod volume) by
        rw [epair_self a i hi,epair_self b i hj,two_mul],
    two_mul,←integral_add hi hj,←integral_add hf hg]
  conv_lhs => rhs; rhs; rw [← integral_prod_swap X]
  rw [←integral_add ix iz]
  have h1 : Integrable (fun z => epair (s.α i) (a.ρ i) (a.ρ i) z +
    epair (s.α i) (b.ρ i) (b.ρ i) z) (volume.prod volume) := hi.add hj
  have h2 : Integrable (fun z => X z + X z.swap) (volume.prod volume) := ix.add iz
  rw [←integral_add h1 h2]
  apply integral_congr_ae
  filter_upwards with z
  have he : rieszKernel N (s.α i) (z.2-z.1) = rieszKernel N (s.α i) (z.1-z.2) := by
    rw [←neg_sub]
    simp only [rieszKernel,rieszKernelWithOrigin,neg_eq_zero,norm_neg]
  simp only [X,epair,epos,Pi.sup_apply,Pi.inf_apply,Prod.fst_swap,
    Prod.snd_swap,he]
  rcases le_total (a.ρ i z.1) (b.ρ i z.1) with h|h <;>
    rcases le_total (a.ρ i z.2) (b.ρ i z.2) with k|k <;>
    simp only [max_eq_right h,min_eq_left h,max_eq_left h,min_eq_right h,
      max_eq_right k,min_eq_left k,max_eq_left k,min_eq_right k,
      max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),
      max_eq_left (sub_nonneg.mpr k),max_eq_right (sub_nonpos.mpr k)] <;> ring
end TF47
