import Mathlib
import Conjectures.Tfc.Tf039.CriticalProfileAttainment
import Conjectures.Tfc.Tf039.P2MassPotentialOrder
import Conjectures.Tfc.V2K3

namespace Tf031Proof

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031

abbrev Segment := Icc (0:ℝ) 1
abbrev E := C(Segment,ℝ)
def edge : Segment := ⟨1,zero_le_one,le_rfl⟩
def coord {N : ℕ} (x : Space N) : Segment :=
  ⟨min ‖x‖ 1,le_min (norm_nonneg x) zero_le_one,min_le_right _ _⟩
def Samples (N : ℕ) (α : ℝ) (e : Space N) (T : E →L[ℝ] E) : Prop :=
  ∀ f r, T f r = ∫ y in Metric.ball (0 : Space N) 1,
    rieszKernel N α (((r:ℝ) • e)-y) * f (coord y)
def ν (p q : ℝ) := p/(q-p)
def ρ (p q : ℝ) := (q*(p-2)/(2*(q-p)))^(p/(q-2))
def H (p q t : ℝ) := t^(2/p-1)+t^(q/p-1)
def θ (p q : ℝ) := H p q (ρ p q)

structure State (T : E →L[ℝ] E) (p q C c : ℝ) (y : E) : Prop where
  lo : 1/C ≤ c
  hi : c ≤ C
  bound : ‖y‖ ≤ C
  min : ∀ r, ρ p q ≤ y r
  anti : Antitone y
  tip : y edge = ρ p q
  eq : ∀ r, H p q (y r) = c^(ν p q-1) * T y r

def Occupied (N : ℕ) (α q : ℝ) : Prop :=
  ∃ (e : Space N) (T : E →L[ℝ] E) (η C : ℝ),
    ‖e‖ = 1 ∧ Samples N α e T ∧ IsCompactOperator T ∧ 0 < η ∧ 1 ≤ C ∧
    ∀ p : ℝ, 2 < p → p < 2+η → ∀ u v : Profile N,
      IsGroundState ⟨N,α,p,q⟩ u → IsGroundState ⟨N,α,p,q⟩ v →
      (¬ ∃ a : Space N, ∀ᵐ x ∂volume, u x = v (x-a)) →
      ∃ (c d : ℝ) (y z : E), State T p q C c y ∧ State T p q C d z ∧ ¬ (c=d ∧ y=z)

structure ProfileLimit (T : E →L[ℝ] E) (n c : ℝ) (u f : E) : Prop where
  pos : 0 < c
  anti : Antitone u
  nn : ∀ r, 0 ≤ u r
  tip : u edge = 0
  pow : ∀ r, f r = (u r)^n
  eq : ∀ r, u r = T f r - c

def profiles_unique (T : E →L[ℝ] E) (n : ℝ) : Prop :=
  ∀ {c d : ℝ} {u v f g : E}, ProfileLimit T n c u f →
    ProfileLimit T n d v g → u=v ∧ c=d
def jacobi_unique (T : E →L[ℝ] E) (n : ℝ) : Prop :=
  ∀ {c : ℝ} {u f : E}, ProfileLimit T n c u f →
    ∀ {h : ℝ} {z w : E}, z edge = 0 →
      (∀ r, w r = n*(u r)^(n-1)*z r) → (∀ r, z r = T w r - h) → z=0 ∧ h=0

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
namespace Scalar
variable {p q x y t C : ℝ}

def excess (p q : ℝ) := q/p-1
def width (p : ℝ) := 1-2/p
def pivot (p q : ℝ) := q*(p-2)/(2*(q-p))
def slope (p q x : ℝ) := excess p q - width p / x^((q-2)/p)
def recip (p q x : ℝ) := x^(1-excess p q) / slope p q x

theorem r_pos (hp : 2 < p) (hq : p < q) : 0 < ρ p q := by
  have hq0 := (two_pos.trans hp).trans hq
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr hq
  unfold ρ
  positivity

theorem a_pos (hp : 0 < p) (hq : p < q) : 0 < excess p q :=
  sub_pos.mpr ((one_lt_div hp).mpr hq)

theorem a_lt (hp : 2 ≤ p) (hq : q < 4) : excess p q < 1 := by
  have hp0 := two_pos.trans_le hp
  rw [excess,sub_lt_iff_lt_add,div_lt_iff₀ hp0]
  linarith

theorem n_inv (hp : 0 < p) : ν p q = (excess p q)⁻¹ := by
  rw [ν,excess,show q/p-1 = (q-p)/p by rw [sub_div,div_self hp.ne'],inv_div]

theorem n_gt (hp : 2 ≤ p) (hq : p < q) (hq' : q < 4) : 1 < ν p q := by
  rw [ν,lt_div_iff₀ (sub_pos.mpr hq)]
  linarith

theorem r_pow (hp : 2 < p) (hq : p < q) :
    (ρ p q)^((q-2)/p) = pivot p q := by
  have hp0 := two_pos.trans hp
  have hq0 := hp0.trans hq
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr hq
  have h₃ := sub_pos.mpr (hp.trans hq)
  have hx : 0 < pivot p q := by unfold pivot; positivity
  change (pivot p q ^ (p/(q-2)))^((q-2)/p) = _
  rw [← Real.rpow_mul hx.le,show p/(q-2)*((q-2)/p)=1 by field_simp, Real.rpow_one]

theorem slope_ge (hp : 2 < p) (hq : p < q) (hx : ρ p q ≤ x) :
    excess p q * (1-2/q) ≤ slope p q x := by
  have hp0 := two_pos.trans hp
  have hq0 := hp0.trans hq
  have hr := r_pos hp hq
  have h₁ := sub_pos.mpr hp
  have h₂ := sub_pos.mpr hq
  have h₃ := sub_pos.mpr (hp.trans hq)
  have h := Real.rpow_le_rpow hr.le hx (div_pos h₃ hp0).le
  rw [r_pow hp hq] at h
  have hw : 0 ≤ width p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  have ht : 0 < pivot p q := by unfold pivot;positivity
  have he : width p / pivot p q = excess p q * (2/q) := by
    rw [width,pivot,excess]
    field_simp
  have hle := div_le_div_of_nonneg_left hw ht h
  rw [he] at hle
  unfold slope
  linarith only [hle]

theorem slope_pos (hp : 2 < p) (hq : p < q) (hx : ρ p q ≤ x) :
    0 < slope p q x :=
  (mul_pos (a_pos (two_pos.trans hp) hq)
    (sub_pos.mpr ((div_lt_one ((two_pos.trans hp).trans hq)).mpr (hp.trans hq)))).trans_le
      (slope_ge hp hq hx)

theorem H_deriv (p q : ℝ) (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (H p q) (slope p q x / x^(1-excess p q)) x := by
  have h₁ := (hasDerivAt_id' x).rpow_const (p:=2/p-1) (Or.inl hx.ne')
  have h₂ := (hasDerivAt_id' x).rpow_const (p:=q/p-1) (Or.inl hx.ne')
  convert h₁.add h₂ using 1
  · rfl
  have he : x^(2/p-1-1) = x^(q/p-1-1) / x^((q-2)/p) := by
    rw [← Real.rpow_sub hx]
    congr 1
    field_simp
    ring
  have hh : x^(1-excess p q) = (x^(q/p-1-1))⁻¹ := by
    rw [← Real.rpow_neg hx.le,excess]
    congr 1
    ring
  rw [he,hh,slope,width,excess]
  field_simp
  ring

theorem secant_left (hp : 2 < p) (hq : p < q) (hx : ρ p q ≤ x) (hxy : x < y) :
    ∃ t ∈ Icc x y, y-x = recip p q t * (H p q y-H p q x) := by
  have hp0 := two_pos.trans hp
  have hr := r_pos hp hq
  obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (H p q)
    (fun s => slope p q s / s^(1-excess p q)) hxy
    (fun z hz => (H_deriv p q hp0 (hr.trans_le (hx.trans hz.1))).continuousAt.continuousWithinAt)
    (fun z hz => H_deriv p q hp0 (hr.trans_le (hx.trans hz.1.le)))
  have ht0 := hr.trans_le (hx.trans ht.1.le)
  have hs := slope_pos hp hq (hx.trans ht.1.le)
  have hδ := sub_pos.mpr hxy
  refine ⟨t,⟨ht.1.le,ht.2.le⟩,?_⟩
  rw [recip,← inv_div,hd]
  field_simp
  have hh := div_pos hs (Real.rpow_pos_of_pos ht0 (1-excess p q))
  rw [hd] at hh
  exact (div_self ((div_pos_iff_of_pos_right hδ).mp hh).ne').symm

theorem secant (hp : 2 < p) (hq : p < q) (hx : ρ p q ≤ x) (hy : ρ p q ≤ y) :
    ∃ t ∈ Icc (min x y) (max x y), x-y = recip p q t * (H p q x-H p q y) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨t,ht,he⟩ := secant_left hp hq hx h
    rw [min_eq_left h.le,max_eq_right h.le]
    exact ⟨t,ht,by linarith only [he]⟩
  · subst y
    exact ⟨x,by simp,by simp⟩
  · rw [min_eq_right h.le,max_eq_left h.le]
    exact secant_left hp hq hy h

end Scalar
end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
namespace Scalar
variable {p q x y t C : ℝ}

variable {P X Y : ℕ → ℝ} {v : ℝ}

structure Regime (q : ℝ) (P : ℕ → ℝ) : Prop where
  two : 2 < q
  four : q < 4
  gt : ∀ i, 2 < P i
  lt : ∀ i, P i < q
  lim : Tendsto P atTop (𝓝 2)

namespace Regime
variable (h : Regime q P)
include h

theorem positive (i : ℕ) : 0 < P i := two_pos.trans (h.gt i)
theorem qpos : 0 < q := two_pos.trans h.two
theorem apos : 0 < excess 2 q := a_pos two_pos h.two
theorem alt : excess 2 q < 1 := a_lt le_rfl h.four
theorem ngt : 1 < ν 2 q := n_gt le_rfl h.two h.four
theorem npos : 0 < ν 2 q := zero_lt_one.trans h.ngt
theorem a_lim : Tendsto (fun i => excess (P i) q) atTop (𝓝 (excess 2 q)) :=
  (tendsto_const_nhds.div h.lim two_ne_zero).sub_const 1
theorem n_lim : Tendsto (fun i => ν (P i) q) atTop (𝓝 (ν 2 q)) :=
  h.lim.div (tendsto_const_nhds.sub h.lim) (sub_pos.mpr h.two).ne'
theorem neg_lim : Tendsto (fun i => 2/P i-1) atTop (𝓝 0) := by
  simpa only [div_self (two_ne_zero : (2:ℝ) ≠ 0),sub_self] using!
    ((tendsto_const_nhds (x:=(2:ℝ))).div h.lim two_ne_zero).sub_const 1
theorem shift_lim : Tendsto (fun i => (q-2)/P i) atTop (𝓝 ((q-2)/2)) :=
  tendsto_const_nhds.div h.lim two_ne_zero
theorem pivot_lim : Tendsto (fun i => pivot (P i) q) atTop (𝓝 0) := by
  have hD := mul_pos two_pos (sub_pos.mpr h.two)
  simpa only [sub_self,mul_zero,zero_div] using!
    (((h.lim.sub_const 2).const_mul q).div ((tendsto_const_nhds.sub h.lim).const_mul 2) hD.ne')
theorem rho_lim : Tendsto (fun i => ρ (P i) q) atTop (𝓝 0) := by
  have hD := sub_pos.mpr h.two
  have hd := div_pos two_pos hD
  simpa only [Real.zero_rpow hd.ne'] using! h.pivot_lim.rpow (h.lim.div_const (q-2)) (Or.inr hd)
theorem rho_neg_lim : Tendsto (fun i => (ρ (P i) q)^(2/P i-1)) atTop (𝓝 1) := by
  have ht := Real.continuous_mul_log.continuousAt.tendsto.comp h.pivot_lim
  have ht' : Tendsto (fun i => pivot (P i) q * Real.log (pivot (P i) q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_mul] using ht
  have he := (ht'.mul (((tendsto_const_nhds (x:=q)).sub h.lim).const_mul (-2))).div_const (q*(q-2))
  have he' := he.rexp
  rw [zero_mul,zero_div,Real.exp_zero] at he'
  apply he'.congr'
  filter_upwards with i
  have hp := h.positive i
  have hq := h.qpos
  have hq' := sub_pos.mpr (h.lt i)
  have hq2 := sub_pos.mpr h.two
  have hp2 := sub_pos.mpr (h.gt i)
  have hz : 0 < pivot (P i) q := by unfold pivot; positivity
  change _ = (pivot (P i) q ^ (P i/(q-2)))^(2/P i-1)
  rw [← Real.rpow_mul hz.le,Real.rpow_def_of_pos hz]
  congr 1
  unfold pivot
  field_simp
  ring

theorem low_lim (hC : 1 ≤ C) (hx : ∀ i, ρ (P i) q ≤ X i) (hxc : ∀ i, X i ≤ C) :
    Tendsto (fun i => X i ^ (2/P i-1)) atTop (𝓝 1) := by
  have hcp := zero_lt_one.trans_le hC
  have hl := (tendsto_const_nhds (x:=C)).rpow h.neg_lim (Or.inl hcp.ne')
  rw [Real.rpow_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl h.rho_neg_lim
  · intro i
    exact Real.rpow_le_rpow_of_nonpos ((r_pos (h.gt i) (h.lt i)).trans_le (hx i))
      (hxc i) (sub_nonpos.mpr ((div_le_one (h.positive i)).mpr (h.gt i).le))
  · intro i
    exact Real.rpow_le_rpow_of_nonpos (r_pos (h.gt i) (h.lt i))
      (hx i) (sub_nonpos.mpr ((div_le_one (h.positive i)).mpr (h.gt i).le))

theorem occupied_lim (hC : 1 ≤ C) (hx : ∀ i, ρ (P i) q ≤ X i) (hxc : ∀ i, X i ≤ C)
    (hV : Tendsto (fun i => H (P i) q (X i)-1) atTop (𝓝 v)) :
    0 ≤ v ∧ Tendsto X atTop (𝓝 (v^(ν 2 q))) := by
  have hp := hV.add_const 1
  have hl := h.low_lim hC hx hxc
  have he : Tendsto (fun i => (X i)^(excess (P i) q)) atTop (𝓝 v) := by
    simpa only [H,excess,sub_add_cancel,add_sub_cancel_left,add_sub_cancel_right] using hp.sub hl
  refine ⟨ge_of_tendsto' he (fun i => Real.rpow_nonneg
    ((r_pos (h.gt i) (h.lt i)).trans_le (hx i)).le _),?_⟩
  apply (he.rpow h.n_lim (Or.inr h.npos)).congr'
  filter_upwards with i
  rw [n_inv (h.positive i),Real.rpow_rpow_inv
    ((r_pos (h.gt i) (h.lt i)).trans_le (hx i)).le (a_pos (h.positive i) (h.lt i)).ne']

theorem recip_lim (hx : ∀ i, ρ (P i) q ≤ X i) (ht : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun i => recip (P i) q (X i)) atTop (𝓝 ((ν 2 q) * x^(1-excess 2 q))) := by
  have hxp (i : ℕ) := (r_pos (h.gt i) (h.lt i)).trans_le (hx i)
  have h0 := ge_of_tendsto' ht (fun i => (hxp i).le)
  have hs := sub_pos.mpr h.alt
  have hnum := ht.rpow (tendsto_const_nhds.sub h.a_lim) (Or.inr hs)
  rcases eq_or_lt_of_le h0 with hz|hz
  · subst x
    rw [Real.zero_rpow hs.ne',mul_zero]
    rw [Real.zero_rpow hs.ne'] at hnum
    have hD := mul_pos h.apos (sub_pos.mpr ((div_lt_one h.qpos).mpr h.two))
    have hup := hnum.div (h.a_lim.mul_const (1-2/q)) hD.ne'
    rw [zero_div] at hup
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    · intro i
      exact div_nonneg (Real.rpow_nonneg (hxp i).le _) (slope_pos (h.gt i) (h.lt i) (hx i)).le
    · intro i
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (hxp i).le _)
        (mul_pos (a_pos (h.positive i) (h.lt i)) (sub_pos.mpr ((div_lt_one h.qpos).mpr h.two)))
        (slope_ge (h.gt i) (h.lt i) (hx i))
  · have hw : Tendsto (fun i => width (P i)) atTop (𝓝 0) := by
      simpa only [width,neg_sub,neg_zero] using h.neg_lim.neg
    have hk := hw.div (ht.rpow h.shift_lim (Or.inl hz.ne')) (Real.rpow_pos_of_pos hz _).ne'
    rw [zero_div] at hk
    have hden := h.a_lim.sub hk
    rw [sub_zero] at hden
    rw [n_inv two_pos,inv_mul_eq_div]
    exact hnum.div hden h.apos.ne'

theorem sub {j : ℕ → ℕ} (hj : StrictMono j) : Regime q (P ∘ j) :=
  ⟨h.two,h.four,fun i => h.gt (j i),fun i => h.lt (j i),h.lim.comp hj.tendsto_atTop⟩

end Regime
end Scalar
end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
open Scalar
variable {T : E →L[ℝ] E} {C c d q : ℝ} {P A B : ℕ → ℝ} {X Y Z : ℕ → E}
  {x y u v : E} {r : Segment} {R : ℕ → Segment}

theorem uniform_test (h : ∀ {j : ℕ → ℕ}, StrictMono j →
    ∀ {R : ℕ → Segment} {r : Segment}, Tendsto R atTop (𝓝 r) →
      Tendsto (fun i => X (j i) (R i)) atTop (𝓝 (x r))) :
    Tendsto X atTop (𝓝 x) := by
  apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hn
  have hf : ∃ᶠ i in atTop, ¬ ∀ r : Segment, dist (x r) (X i r) < ε := by
    exact not_eventually.mp hn
  obtain ⟨j,hj,hf'⟩ := extraction_of_frequently_atTop hf
  choose R hR using fun i => not_forall.mp (hf' i)
  obtain ⟨r,_,k,hk,ht⟩ := isCompact_univ.tendsto_subseq (x:=R) (fun i => mem_univ _)
  have ht' := ((x.continuous.continuousAt.tendsto.comp ht).dist (h (hj.comp hk) ht))
  rw [dist_self] at ht'
  obtain ⟨i,hi⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
  exact hR (k i) hi

theorem eval_moving (hx : Tendsto X atTop (𝓝 x)) (hr : Tendsto R atTop (𝓝 r)) :
    Tendsto (fun i => X i (R i)) atTop (𝓝 (x r)) :=
  (ContinuousMap.tendsto_iff_tendstoUniformly.mp hx).tendsto_comp x.continuous.continuousAt hr

theorem eval_fix (hx : Tendsto X atTop (𝓝 x)) (r : Segment) :
    Tendsto (fun i => X i r) atTop (𝓝 (x r)) :=
  (ContinuousMap.tendsto_iff_tendstoUniformly.mp hx).tendsto_at r

theorem extract_input (hT : IsCompactOperator T) (hC : 0 < C) (hX : ∀ i, ‖X i‖ ≤ C) :
    ∃ (j : ℕ → ℕ) (u : E), StrictMono j ∧ Tendsto (fun i => T (X (j i))) atTop (𝓝 u) := by
  have hc := (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap hC).mp hT
  obtain ⟨u,_,j,hj,ht⟩ := hc.tendsto_subseq (x:=fun i => T (X i))
    (fun i => subset_closure ⟨X i,by simpa only [Metric.mem_closedBall,dist_zero_right] using hX i,rfl⟩)
  exact ⟨j,u,hj,ht⟩

theorem compact_scalar (hs : ∀ i, A i ∈ Icc c d) :
    ∃ (j : ℕ → ℕ) (t : ℝ), StrictMono j ∧ t ∈ Icc c d ∧ Tendsto (A ∘ j) atTop (𝓝 t) := by
  obtain ⟨t,ht,j,hj,h⟩ := isCompact_Icc.tendsto_subseq hs
  exact ⟨j,t,hj,ht,h⟩

def amp (q p c : ℝ) := c^(ν p q-1)

theorem amp_lim (hp : Regime q P) (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c)) :
    Tendsto (fun i => amp q (P i) (A i)) atTop (𝓝 (amp q 2 c)) :=
  hA.rpow (hp.n_lim.sub_const 1) (Or.inl hc.ne')

def curvePow (n : ℝ) (hn : 0 < n) (v : E) : E :=
  ⟨fun r => (v r)^n,v.continuous.rpow_const (fun _ => Or.inr hn.le)⟩

def residual (q p c : ℝ) (u : E) : E := amp q p c • u - 1

theorem residual_lim (hp : Regime q P) (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c))
    (hY : Tendsto Y atTop (𝓝 u)) :
    Tendsto (fun i => residual q (P i) (A i) (Y i)) atTop (𝓝 (residual q 2 c u)) :=
  ((amp_lim hp hc hA).smul hY).sub_const 1

theorem State.bound' {p : ℝ} (h : State T p q C c y) (r : Segment) : y r ≤ C :=
  (le_abs_self _).trans ((y.norm_coe_le_norm r).trans h.bound)

theorem State.res {p : ℝ} (h : State T p q C c y) (r : Segment) :
    H p q (y r)-1 = residual q p c (T y) r := by
  rw [h.eq]
  rfl

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
open Scalar
variable {T : E →L[ℝ] E} {C c d q : ℝ} {P A B : ℕ → ℝ} {X Y Z : ℕ → E}
  {x y u v : E} {r : Segment} {R : ℕ → Segment}

def base (T : E →L[ℝ] E) (q c : ℝ) (x : E) : E := residual q 2 c (T x)
structure RawLimit (T : E →L[ℝ] E) (q c : ℝ) (x : E) : Prop where
  pos : 0 < c
  anti : Antitone x
  tip : x edge = 0
  nn : ∀ r, 0 ≤ base T q c x r
  pow : ∀ r, x r = (base T q c x r)^(ν 2 q)

theorem from_field (hp : Regime q P) (hC : 1 ≤ C)
    (hs : ∀ i, State T (P i) q C (A i) (X i))
    (hV : Tendsto (fun i => residual q (P i) (A i) (T (X i))) atTop (𝓝 v)) :
    (∀ r, 0 ≤ v r) ∧ Tendsto X atTop (𝓝 (curvePow (ν 2 q) hp.npos v)) := by
  have hv (i : ℕ) (r : Segment) := (hs i).res r
  constructor
  · intro r
    have ht : Tendsto (fun i => H (P i) q (X i r) - 1) atTop (𝓝 (v r)) := by
      simp_rw [hv]
      exact eval_fix hV r
    exact (hp.occupied_lim hC (fun i => (hs i).min r) (fun i => (hs i).bound' r) ht).1
  · apply uniform_test
    intro j hj R r hr
    have ht : Tendsto (fun i => H (P (j i)) q (X (j i) (R i)) - 1) atTop (𝓝 (v r)) := by
      simp_rw [hv]
      exact eval_moving (hV.comp hj.tendsto_atTop) hr
    exact ((hp.sub hj).occupied_lim hC (fun i => (hs (j i)).min (R i))
      (fun i => (hs (j i)).bound' (R i)) ht).2

theorem raw_of_limits (hp : Regime q P) (hC : 1 ≤ C)
    (hs : ∀ i, State T (P i) q C (A i) (X i))
    (ha : Tendsto A atTop (𝓝 c)) (hx : Tendsto X atTop (𝓝 x)) : RawLimit T q c x := by
  have hc := (one_div_pos.mpr (zero_lt_one.trans_le hC)).trans_le
    (ge_of_tendsto' ha (fun i => (hs i).lo))
  have hv := residual_lim hp hc ha (T.continuous.continuousAt.tendsto.comp hx)
  obtain ⟨hn,he⟩ := from_field hp hC hs hv
  refine ⟨hc,?_,?_,hn,?_⟩
  · intro r s hrs
    exact le_of_tendsto_of_tendsto' (eval_fix hx s) (eval_fix hx r) (fun i => (hs i).anti hrs)
  · exact tendsto_nhds_unique (eval_fix hx edge)
      (hp.rho_lim.congr' (Eventually.of_forall fun i => (hs i).tip.symm))
  · intro r
    exact congrArg (fun z : E => z r) (tendsto_nhds_unique hx he)

theorem extract_raw (hp : Regime q P) (hC : 1 ≤ C) (hT : IsCompactOperator T)
    (hs : ∀ i, State T (P i) q C (A i) (X i)) :
    ∃ (j : ℕ → ℕ) (c : ℝ) (x : E), StrictMono j ∧ Tendsto (A ∘ j) atTop (𝓝 c) ∧
      Tendsto (X ∘ j) atTop (𝓝 x) ∧ RawLimit T q c x := by
  obtain ⟨j,c,hj,hc,ha⟩ := compact_scalar (A:=A)
    (fun i => ⟨(hs i).lo,(hs i).hi⟩)
  have hc' := (one_div_pos.mpr (zero_lt_one.trans_le hC)).trans_le hc.1
  obtain ⟨k,u,hk,hu⟩ := extract_input (X:=X ∘ j) hT (zero_lt_one.trans_le hC)
    (fun i => (hs (j i)).bound)
  have hp' := hp.sub (hj.comp hk)
  have ha' : Tendsto (A ∘ (j ∘ k)) atTop (𝓝 c) := ha.comp hk.tendsto_atTop
  have hs' : ∀ i, State T ((P ∘ (j ∘ k)) i) q C ((A ∘ (j ∘ k)) i) ((X ∘ (j ∘ k)) i) :=
    fun i => hs (j (k i))
  have hv := residual_lim hp' hc' ha' hu
  have hx := (from_field hp' hC hs' hv).2
  exact ⟨_,_,_,hj.comp hk,ha',hx,raw_of_limits hp' hC hs' ha' hx⟩

theorem RawLimit.tip_base (h : RawLimit T q c x) :
    base T q c x edge = 0 := by
  have ht := h.pow edge
  rw [h.tip] at ht
  exact (h.nn edge).eq_or_lt.elim Eq.symm fun hpos =>
    False.elim ((Real.rpow_pos_of_pos hpos (ν 2 q)).ne ht)

theorem RawLimit.profile (h : RawLimit T q c x) (hn : 0 < ν 2 q) :
    ProfileLimit T (ν 2 q) c (c • base T q c x) (c^(ν 2 q) • x) := by
  refine ⟨h.pos,?_,fun r => mul_nonneg h.pos.le (h.nn r),?_,?_,?_⟩
  · intro r s hrs
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_iff (h.nn s) (h.nn r) hn).mp
      (by rw [← h.pow,← h.pow]; exact h.anti hrs)) h.pos.le
  · change c*base T q c x edge = 0
    rw [h.tip_base,mul_zero]
  · intro r
    change c^(ν 2 q) * x r = (c * base T q c x r)^(ν 2 q)
    rw [Real.mul_rpow h.pos.le (h.nn r),← h.pow]
  · intro r
    rw [map_smul]
    change c * (c^(ν 2 q-1) * T x r - 1) = c^(ν 2 q)*T x r-c
    rw [Real.rpow_sub_one h.pos.ne']
    have hc := h.pos
    field_simp

theorem raw_unique (hpr : profiles_unique T (ν 2 q)) (hn : 0 < ν 2 q)
    (hx : RawLimit T q c x) (hy : RawLimit T q d y) : c=d ∧ x=y := by
  obtain ⟨hu,hcd⟩ := hpr (hx.profile hn) (hy.profile hn)
  subst d
  refine ⟨rfl,?_⟩
  have he := smul_right_injective E hx.pos.ne' hu
  ext r
  rw [hx.pow,hy.pow,he]

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
open Scalar
variable {T : E →L[ℝ] E} {C c d q : ℝ} {P A B : ℕ → ℝ} {X Y Z : ℕ → E}
  {x y u v : E} {r : Segment} {R : ℕ → Segment}

def lin (q p c h : ℝ) (u v : E) : E := amp q p c • u + h • v

structure Delta (T : E →L[ℝ] E) (p q c h : ℝ) (x y z : E) : Prop where
  norm : ‖z‖ + |h| = 1
  tip : lin q p c h (T z) (T y) edge = 0
  eq : ∀ r, ∃ t ∈ Icc (min (x r) (y r)) (max (x r) (y r)),
    z r = recip p q t * lin q p c h (T z) (T y) r

theorem delta_build {p : ℝ} (hp : 2 < p) (hq : p < q) (hq' : q < 4) (hC : 1 ≤ C)
    (hx : State T p q C c x) (hy : State T p q C d y) (hne : ¬ (c=d ∧ x=y)) :
    ∃ (h : ℝ) (z : E), Delta T p q c h x y z := by
  let s := ‖x-y‖ + |amp q p c - amp q p d|
  have hs : 0 < s := by
    by_contra! h
    have he := norm_nonneg (x-y)
    have hh := abs_nonneg (amp q p c - amp q p d)
    unfold s at h
    have hf := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith only [h,hh]) he))
    have hg := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith only [h,he]) hh))
    have hn := sub_pos.mpr (n_gt hp.le hq hq')
    have h0 := one_div_pos.mpr (zero_lt_one.trans_le hC)
    have hc := (h0.trans_le hx.lo).le
    have hd := (h0.trans_le hy.lo).le
    exact hne ⟨le_antisymm ((Real.rpow_le_rpow_iff hc hd hn).mp hg.le)
      ((Real.rpow_le_rpow_iff hd hc hn).mp hg.ge),hf⟩
  let z : E := s⁻¹ • (x-y)
  let h := s⁻¹ * (amp q p c - amp q p d)
  have he (r : Segment) :
      lin q p c h (T z) (T y) r = s⁻¹ * (H p q (x r)-H p q (y r)) := by
    rw [hx.eq,hy.eq,lin]
    unfold z h amp
    rw [map_smul,map_sub]
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul]
    ring
  refine ⟨h,z,?_,?_,?_⟩
  · rw [show z = s⁻¹ • (x-y) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),
      show h = s⁻¹ * (amp q p c - amp q p d) from rfl,abs_mul,abs_of_pos (inv_pos.mpr hs),
      ← mul_add]
    exact inv_mul_cancel₀ hs.ne'
  · rw [he,hx.tip,hy.tip,sub_self,mul_zero]
  · intro r
    obtain ⟨t,ht,hh⟩ := secant hp hq (hx.min r) (hy.min r)
    refine ⟨t,ht,?_⟩
    rw [he]
    change s⁻¹ * (x r-y r) = _
    rw [hh,mul_left_comm]

variable {L : ℕ → ℝ} {l : ℝ}

theorem lin_lim (hp : Regime q P) (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c))
    (hL : Tendsto L atTop (𝓝 l)) (hZ : Tendsto (fun i => T (Z i)) atTop (𝓝 u))
    (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun i => lin q (P i) (A i) (L i) (T (Z i)) (T (Y i))) atTop
      (𝓝 (lin q 2 c l u (T y))) :=
  ((amp_lim hp hc hA).smul hZ).add (hL.smul (T.continuous.continuousAt.tendsto.comp hY))

def second (q : ℝ) (ha : excess 2 q < 1) (x v : E) : E :=
  (ν 2 q • curvePow (1-excess 2 q) (sub_pos.mpr ha) x) * v

theorem linearized (hp : Regime q P) (hX : Tendsto X atTop (𝓝 x))
    (hY : Tendsto Y atTop (𝓝 x)) (hmin : ∀ i r, ρ (P i) q ≤ X i r ∧ ρ (P i) q ≤ Y i r)
    (hD : ∀ i, Delta T (P i) q (A i) (L i) (X i) (Y i) (Z i))
    (hV : Tendsto (fun i => lin q (P i) (A i) (L i) (T (Z i)) (T (Y i))) atTop (𝓝 v)) :
    Tendsto Z atTop (𝓝 (second q hp.alt x v)) := by
  apply uniform_test
  intro j hj R r hr
  choose t ht he using fun i => (hD (j i)).eq (R i)
  have hmin' (i : ℕ) := (le_min (hmin (j i) (R i)).1 (hmin (j i) (R i)).2).trans (ht i).1
  have hx := eval_moving (hX.comp hj.tendsto_atTop) hr
  have hy := eval_moving (hY.comp hj.tendsto_atTop) hr
  have hl := hx.min hy
  have hu := hx.max hy
  rw [min_self] at hl
  rw [max_self] at hu
  have htt : Tendsto t atTop (𝓝 (x r)) := tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun i => (ht i).1) (fun i => (ht i).2)
  have hcoef := (hp.sub hj).recip_lim hmin' htt
  exact (hcoef.mul (eval_moving (hV.comp hj.tendsto_atTop) hr)).congr'
    (Eventually.of_forall fun i => (he i).symm)

structure Tangent (T : E →L[ℝ] E) (q c h : ℝ) (x z : E) : Prop where
  norm : ‖z‖ + |h| = 1
  tip : lin q 2 c h (T z) (T x) edge = 0
  eq : ∀ r, z r = ν 2 q * (x r)^(1-excess 2 q) * lin q 2 c h (T z) (T x) r

theorem tangent_limit (hp : Regime q P) (hX : Tendsto X atTop (𝓝 x))
    (hY : Tendsto Y atTop (𝓝 x)) (hmin : ∀ i r, ρ (P i) q ≤ X i r ∧ ρ (P i) q ≤ Y i r)
    (hD : ∀ i, Delta T (P i) q (A i) (L i) (X i) (Y i) (Z i))
    (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c))
    (hL : Tendsto L atTop (𝓝 l)) (hZ : Tendsto Z atTop (𝓝 u)) :
    Tangent T q c l x u := by
  have hV := lin_lim hp hc hA hL (T.continuous.continuousAt.tendsto.comp hZ) hY
  have hlim := linearized hp hX hY hmin hD hV
  constructor
  · exact tendsto_nhds_unique (hZ.norm.add hL.abs)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hD i).norm.symm))
  · exact tendsto_nhds_unique (eval_fix hV edge)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hD i).tip.symm))
  · intro r
    exact congrArg (fun z : E => z r) (tendsto_nhds_unique hZ hlim)

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
open Scalar
variable {T : E →L[ℝ] E} {C c d q : ℝ} {P A B : ℕ → ℝ} {X Y Z : ℕ → E}
  {x y u v : E} {r : Segment} {R : ℕ → Segment}

variable {z : E} {h : ℝ}

theorem Tangent.forbid (hp : 1 < ν 2 q) (hjac : jacobi_unique T (ν 2 q))
    (hx : RawLimit T q c x) (ht : Tangent T q c h x z) : False := by
  let n := ν 2 q
  let m := amp q 2 c
  let v := base T q c x
  let w := lin q 2 c h (T z) (T x)
  have hc := hx.pos
  have hn : 0 < n-1 := sub_pos.mpr hp
  have hm : 0 < m := Real.rpow_pos_of_pos hc _
  let k := h / ((n-1)*m)
  have hk : h = k*((n-1)*m) := (div_mul_cancel₀ h (mul_pos hn hm).ne').symm
  have hpow : c^n = m*c := by
    change c^n = c^(n-1)*c
    rw [← Real.rpow_add_one hc.ne',sub_add_cancel]
  have hex : n*(1-excess 2 q) = n-1 := by
    rw [mul_sub,mul_one]
    have he : n * excess 2 q = 1 := by
      have hn0 : 0 < n := zero_lt_one.trans hp
      have hh : excess 2 q = n⁻¹ := by
        change excess 2 q = (ν 2 q)⁻¹
        rw [n_inv two_pos,inv_inv]
      rw [hh,mul_inv_cancel₀ hn0.ne']
    rw [he]
  let J := c • (w + k • v)
  let D := c^n • (z + (n*k) • x)
  have htip : J edge = 0 := by
    change c * (w edge + k * v edge) = 0
    have he : w edge = 0 := ht.tip
    have hv : v edge = 0 := hx.tip_base
    rw [he,hv,mul_zero,add_zero,mul_zero]
  have hcoef (r : Segment) : D r = n * (c*v r)^(n-1)*J r := by
    have hv : 0 ≤ v r := hx.nn r
    have hv' : x r = (v r)^(n-1)*v r := by
      have he := Real.rpow_add_of_nonneg hv hn.le zero_le_one
      rw [sub_add_cancel,Real.rpow_one] at he
      exact (hx.pow r).trans he
    have he : z r = n * (v r)^(n-1) * w r := by
      rw [ht.eq,hx.pow,← Real.rpow_mul hv]
      change n * (v r)^(n*(1-excess 2 q))*w r = _
      rw [hex]
    change c^n*(z r + n*k*x r) = n*(c*v r)^(n-1)*(c*(w r+k*v r))
    rw [he,hv',hpow,Real.mul_rpow hc.le hv]
    change _ = n*(m * (v r)^(n-1))*(c*(w r+k*v r))
    ring
  have heq (r : Segment) : J r = T D r - c*k := by
    unfold D
    rw [map_smul,map_add,map_smul]
    change c * (m * T z r + h*T x r + k*(m*T x r-1)) =
      c^n*(T z r + (n*k)*T x r) - c*k
    rw [hpow,hk]
    ring
  obtain ⟨hz,hh⟩ := hjac (hx.profile (zero_lt_one.trans hp)) htip hcoef heq
  have hk0 := (mul_eq_zero.mp hh).resolve_left hc.ne'
  have hh0 : h = 0 := by rw [hk,hk0,zero_mul]
  have he : z = 0 := by
    ext r
    have hD : D r = 0 := by rw [hcoef,hz,ContinuousMap.zero_apply,mul_zero]
    change c^n*(z r+n*k*x r) = 0 at hD
    rw [hk0,mul_zero,zero_mul,add_zero] at hD
    exact (mul_eq_zero.mp hD).resolve_left (Real.rpow_pos_of_pos hc _).ne'
  have hnorm := ht.norm
  simp only [he,norm_zero,hh0,abs_zero,add_zero,zero_ne_one] at hnorm

theorem extract_tangent {L : ℕ → ℝ} (hT : IsCompactOperator T) (hp : Regime q P)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 x))
    (hmin : ∀ i r, ρ (P i) q ≤ X i r ∧ ρ (P i) q ≤ Y i r)
    (hD : ∀ i, Delta T (P i) q (A i) (L i) (X i) (Y i) (Z i))
    (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c)) :
    ∃ l u, Tangent T q c l x u := by
  have hbound (i : ℕ) : ‖Z i‖ ≤ 1 := by
    linarith only [(hD i).norm,abs_nonneg (L i)]
  have hl (i : ℕ) : L i ∈ Icc (-1:ℝ) 1 :=
    abs_le.mp (by linarith only [(hD i).norm,norm_nonneg (Z i)])
  obtain ⟨j,l,hj,_,hl'⟩ := compact_scalar hl
  obtain ⟨k,u,hk,hu⟩ := extract_input (X:=Z ∘ j) hT zero_lt_one (fun i => hbound (j i))
  let s := j ∘ k
  have hs : StrictMono s := hj.comp hk
  have hp' := hp.sub hs
  have ha' := hA.comp hs.tendsto_atTop
  have hl'' : Tendsto (L ∘ s) atTop (𝓝 l) := hl'.comp hk.tendsto_atTop
  have hx' := hX.comp hs.tendsto_atTop
  have hy' := hY.comp hs.tendsto_atTop
  have hv := lin_lim (Z:=Z ∘ s) hp' hc ha' hl'' hu hy'
  have hz := linearized hp' hx' hy' (fun i => hmin (s i)) (fun i => hD (s i)) hv
  exact ⟨l,_,tangent_limit hp' hx' hy' (fun i => hmin (s i))
    (fun i => hD (s i)) hc ha' hl'' hz⟩

end Transfer031
end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
noncomputable section
namespace Transfer031
open Scalar
variable {T : E →L[ℝ] E} {C c d q : ℝ} {P A B : ℕ → ℝ} {X Y Z : ℕ → E}
  {x y u v : E} {r : Segment} {R : ℕ → Segment}

theorem no_regime (hp : Regime q P) (hC : 1 ≤ C) (hT : IsCompactOperator T)
    (hpr : profiles_unique T (ν 2 q)) (hjac : jacobi_unique T (ν 2 q))
    (hx : ∀ i, State T (P i) q C (A i) (X i))
    (hy : ∀ i, State T (P i) q C (B i) (Y i))
    (hne : ∀ i, ¬ (A i=B i ∧ X i=Y i)) : False := by
  obtain ⟨j,c,x,hj,hA,hX,hX'⟩ := extract_raw hp hC hT hx
  obtain ⟨k,d,y,hk,_,hY,hY'⟩ := extract_raw (A:=B ∘ j) (X:=Y ∘ j)
    (hp.sub hj) hC hT (fun i => hy (j i))
  obtain ⟨rfl,rfl⟩ := raw_unique hpr hp.npos hX' hY'
  let s := j ∘ k
  have hs : StrictMono s := hj.comp hk
  have hp' := hp.sub hs
  choose L Z hD using fun i => delta_build (hp.gt (s i)) (hp.lt (s i))
    hp.four hC (hx (s i)) (hy (s i)) (hne (s i))
  obtain ⟨_,_,ht⟩ := extract_tangent (A:=A ∘ s) hT hp' (hX.comp hk.tendsto_atTop) hY
    (fun i r => ⟨(hx (s i)).min r,(hy (s i)).min r⟩) hD hX'.pos (hA.comp hk.tendsto_atTop)
  exact ht.forbid hp.ngt hjac hX'

theorem state_unique (hq : 2 < q) (hq' : q < 4) (hC : 1 ≤ C) (hT : IsCompactOperator T)
    (hpr : profiles_unique T (ν 2 q)) (hjac : jacobi_unique T (ν 2 q)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p : ℝ, 2 < p → p < 2+η →
      ∀ (c d : ℝ) (x y : E), State T p q C c x → State T p q C d y → c=d ∧ x=y := by
  by_contra hn
  have h (i : ℕ) :
      ∃ p : ℝ, 2 < p ∧ p < q ∧ p < 2 + 1/((i:ℝ)+1) ∧
        ∃ (c d : ℝ) (x y : E), State T p q C c x ∧ State T p q C d y ∧ ¬ (c=d ∧ x=y) := by
    by_contra hno
    apply hn
    refine ⟨min (q-2) (1/((i:ℝ)+1)),lt_min (sub_pos.mpr hq) (by positivity),?_⟩
    intro p hp hp' c d x y hx hy
    by_contra hne
    have hsmall := lt_min_iff.mp (show p-2 < min (q-2) (1/((i:ℝ)+1)) by linarith only [hp'])
    exact hno ⟨p,hp,by linarith only [hsmall.1],by linarith only [hsmall.2],c,d,x,y,hx,hy,hne⟩
  choose P hP hqP hR A B X Y hx hy hne using h
  have hlim : Tendsto P atTop (𝓝 2) := by
    have hr := tendsto_one_div_add_atTop_nhds_zero_nat.const_add (2:ℝ)
    rw [add_zero] at hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun i => (hP i).le) (fun i => (hR i).le)
  exact no_regime ⟨hq,hq',hP,hqP,hlim⟩ hC hT hpr hjac hx hy hne


end Transfer031
end
end

section
section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}
variable {a : Parameters}

def coreMeasure (N : ℕ) (R : ℝ) : Measure (Space N) :=
  volume.restrict (ball 0 R)

theorem core_pos {R : ℝ} (hR : 0 < R) : coreMeasure N R ≠ 0 := by
  intro h
  have hc := congrArg (fun ν : Measure (Space N) => ν Set.univ) h
  simp [coreMeasure] at hc
  exact (measure_ball_pos volume (0 : Space N) hR).ne' hc

instance core_finite (N : ℕ) (R : ℝ) : IsFiniteMeasure (coreMeasure N R) := by
  constructor
  rw [coreMeasure, Measure.restrict_apply_univ]
  exact measure_ball_lt_top

theorem scale_int {r : ℝ} (hr : 0 < r) (f : Space N → ℝ) :
    (∫ x : Space N, f (r⁻¹ • x)) = r^(N:ℝ) * ∫ x, f x := by
  simpa only [Real.rpow_natCast, Space, finrank_euclideanSpace_fin,smul_eq_mul] using
    (volume : Measure (Space N)).integral_comp_inv_smul_of_nonneg f hr.le

theorem riesz_scale {r : ℝ} (hr : 0 < r) (α c : ℝ) :
    let K := fun x : Space N => if x = 0 then 0 else c * ‖x‖^(α-(N:ℝ))
    ∀ x : Space N, K (r • x) = r^(α-(N:ℝ))*K x := by
  intro K x
  by_cases hx : x = 0
  · simp [hx,K]
  · have hne := smul_ne_zero hr.ne' hx
    simp only [K,ite_eq_right hne,ite_eq_right hx,norm_smul,Real.norm_of_nonneg hr.le,
      Real.mul_rpow hr.le (norm_nonneg _)]
    ring

abbrev Segment := Icc (0:ℝ) 1
abbrev E := C(Segment,ℝ)

def expo (p : ℝ) (w : E) : E := NormedSpace.exp (p • w)

theorem expo_apply (p : ℝ) (w : E) (x : Segment) :
    expo p w x = Real.exp (p*w x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (by change Continuous (fun f : E => f x); fun_prop) (p • w)

theorem expo_analytic (p : ℝ) (w : E) : AnalyticAt ℝ (expo p) w :=
  (NormedSpace.exp_analytic (𝕂:=ℝ) (p • w)).comp
    (f:=fun u : E => p • u) (analyticAt_id.const_smul (c:=p))

theorem expo_deriv (p : ℝ) (w : E) :
    HasFDerivAt (expo p) (ContinuousLinearMap.mul ℝ E (p • expo p w)) w := by
  have h := (hasFDerivAt_exp (𝕂:=ℝ) (x:=p • w)).comp w
    ((hasFDerivAt_id (𝕜:=ℝ) w).const_smul p)
  have he : (NormedSpace.exp (p • w) • (1 : E →L[ℝ] E)).comp
      (p • ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.mul ℝ E (p • expo p w) := by
    ext v x
    change expo p w x * (p * v x) = p * expo p w x * v x
    ring
  rw [he] at h
  exact h


def coord (x : Space N) : Segment :=
  ⟨min ‖x‖ 1,le_min (norm_nonneg x) zero_le_one,min_le_right _ _⟩

theorem coord_cont : Continuous (coord (N:=N)) :=
  (continuous_norm.min continuous_const).subtype_mk _

def ray (e : Space N) (r : Segment) := (r:ℝ) • e

theorem ray_cont (e : Space N) : Continuous (ray e) :=
  continuous_subtype_val.smul continuous_const

theorem ray_norm {e : Space N} (he : ‖e‖ = 1) (r : Segment) :
    ‖ray e r‖ = (r:ℝ) := by
  rw [ray,norm_smul,Real.norm_of_nonneg r.property.1,he,mul_one]

theorem coord_ray {e : Space N} (he : ‖e‖ = 1) (r : Segment) :
    coord (ray e r) = r := by
  apply Subtype.ext
  change min ‖ray e r‖ 1 = (r:ℝ)
  rw [ray_norm he,min_eq_left r.property.2]

theorem ray_closed {e : Space N} (he : ‖e‖ = 1) (r : Segment) :
    ray e r ∈ closedBall (0:Space N) 1 := by
  rw [mem_closedBall,dist_zero_right,ray_norm he]
  exact r.property.2

theorem core_closed (hN : 1 ≤ N) :
    coreMeasure N 1 = volume.restrict (closedBall (0:Space N) 1) := by
  let : NeZero N := ⟨by omega⟩
  apply Measure.restrict_congr_set
  have hs : ∀ᵐ x : Space N ∂volume, x ∉ sphere (0:Space N) 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using Measure.addHaar_sphere volume (0:Space N) 1
  filter_upwards [hs] with x hx
  rw [← closedBall_sdiff_ball] at hx
  exact ⟨fun h => ball_subset_closedBall h,fun h => not_not.mp fun h' => hx ⟨h,h'⟩⟩

def V (a : Parameters) (f : E) (x : Space a.N) :=
  ∫ y, rieszKernel a.N a.alpha (x-y) * f (coord y) ∂coreMeasure a.N 1

theorem Vcompact (ha : a.IsAdmissible) (f : ℕ → E) {B : ℝ} (hb : 0 < B)
    (hf : ∀ n, ‖f n‖ ≤ B) :
    ∃ (σ : ℕ → ℕ) (v : Space a.N → ℝ), StrictMono σ ∧
      ContinuousOn v (closedBall 0 1) ∧
      TendstoUniformlyOn (fun n => V a (f (σ n))) v atTop (closedBall 0 1) := by
  have hm (n : ℕ) : Measurable (fun y : Space a.N => f n (coord y)) ∧
      ∀ x ∈ closedBall (0:Space a.N) 1, |f n (coord x)| ≤ B :=
    ⟨((f n).continuous.comp coord_cont).measurable,fun x _ =>
      (Real.norm_eq_abs _ ▸ (f n).norm_coe_le_norm (coord x)).trans (hf n)⟩
  unfold V
  rw [core_closed ha.1]
  exact (Conjectures.Tfc.V2K3 a.N a.alpha ha.1 ha.alpha_pos ha.alpha_lt_N
    (fun n y => f n (coord y)) B hb hm).1

theorem Vcont (ha : a.IsAdmissible) (f : E) :
    ContinuousOn (V a f) (closedBall 0 1) := by
  obtain ⟨σ,v,_,hv,ht⟩ := Vcompact ha (fun _ => f) (show 0 < ‖f‖ + 1 by positivity)
    (fun _ => le_add_of_nonneg_right zero_le_one)
  apply hv.congr
  intro x hx
  exact tendsto_nhds_unique tendsto_const_nhds (ht.tendsto_at hx)

theorem Vrow (ha : a.IsAdmissible) (x : Space a.N) :
    Integrable (fun y => rieszKernel a.N a.alpha (x-y)) (coreMeasure a.N 1) := by
  let D := ball (0:Space a.N) (‖x‖+1)
  let e := fun y => x-y
  have hsub : ball (0:Space a.N) 1 ⊆ e ⁻¹' D := by
    intro y hy
    exact mem_ball_zero_iff.mpr ((norm_sub_le x y).trans_lt
      (add_lt_add_right (mem_ball_zero_iff.mp hy) _))
  have hm : MeasurePreserving e (volume.restrict (e ⁻¹' D)) (volume.restrict D) :=
    (Measure.measurePreserving_sub_left volume x).restrict_preimage measurableSet_ball
  have hi : IntegrableOn (fun y => rieszKernel a.N a.alpha (x-y)) (e ⁻¹' D) volume :=
    hm.integrable_comp_of_integrable
      (rieszKernel_integrableOn_ball ha.1 ha.alpha_pos ha.alpha_lt_N (‖x‖+1))
  exact hi.mono_set hsub

theorem Vint (ha : a.IsAdmissible) (x : Space a.N) (f : E) :
    Integrable (fun y => rieszKernel a.N a.alpha (x-y) * f (coord y)) (coreMeasure a.N 1) :=
  (Vrow ha x).mul_bdd (f.continuous.comp coord_cont).aestronglyMeasurable
    (Eventually.of_forall fun y => f.norm_coe_le_norm (coord y))

theorem Vbound (ha : a.IsAdmissible) (x : Space a.N) (f : E) :
    ‖V a f x‖ ≤ V a 1 x * ‖f‖ := by
  have hn := rieszKernel_nonneg ha.alpha_pos ha.alpha_lt_N
  have hi := Vrow ha x
  unfold V
  simp only [ContinuousMap.one_apply,mul_one]
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (Vint ha x f).norm (hi.mul_const _) ?_)
  filter_upwards with y
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hn _)]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hn _)

def Samples (a : Parameters) (e : Space a.N) (T : E →L[ℝ] E) : Prop :=
  ∀ f r, T f r = V a f (ray e r)

theorem exists_T (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1) :
    ∃ T : E →L[ℝ] E, Samples a e T := by
  let B : E →ₗ[ℝ] E := {
    toFun := fun f => ⟨fun r => V a f (ray e r),
      (Vcont ha f).comp_continuous (ray_cont e) (ray_closed he)⟩
    map_add' := by
      intro f g
      ext r
      change V a (f+g) (ray e r) = V a f (ray e r) + V a g (ray e r)
      unfold V
      simp only [ContinuousMap.add_apply,mul_add]
      rw [integral_add (Vint ha _ f) (Vint ha _ g)]
    map_smul' := by
      intro c f
      ext r
      change V a (c • f) (ray e r) = c * V a f (ray e r)
      unfold V
      simp only [ContinuousMap.smul_apply,smul_eq_mul, mul_left_comm _ c,integral_const_mul] }
  have hnorm : ∀ f, ‖B f‖ ≤ ‖B 1‖ * ‖f‖ := by
    intro f
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro r
    exact (Vbound ha (ray e r) f).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((B 1).norm_coe_le_norm r)) (norm_nonneg _))
  exact ⟨B.mkContinuous ‖B 1‖ hnorm,fun _ _ => rfl⟩

theorem compact_T (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} (hT : Samples a e T) : IsCompactOperator T := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr
  apply IsSeqCompact.isCompact
  intro z hz
  have happ (n : ℕ) : ∃ f : E, ‖f‖ ≤ 1 ∧ dist (z n) (T f) < 1 / ((n:ℝ)+1) := by
    obtain ⟨y,⟨f,hf,rfl⟩,hd⟩ := mem_closure_iff.mp (hz n) (1 / ((n:ℝ)+1)) (by positivity)
    exact ⟨f,by simpa only [mem_closedBall,dist_zero_right] using hf,hd⟩
  choose f hf hd using happ
  obtain ⟨σ,v,hσ,hv,ht⟩ := Vcompact ha f zero_lt_one hf
  let g : E := ⟨fun r => v (ray e r),hv.comp_continuous (ray_cont e) (ray_closed he)⟩
  have hlim : Tendsto (fun n => T (f (σ n))) atTop (𝓝 g) := by
    apply ContinuousMap.tendsto_iff_tendstoUniformly.mpr
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
    intro r
    rw [hT]
    exact hn _ (ray_closed he r)
  refine ⟨g,?_,σ,hσ,?_⟩
  · exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n =>
      subset_closure ⟨f (σ n),by simpa only [mem_closedBall,dist_zero_right] using hf (σ n),rfl⟩)
  · have hdist : Tendsto (fun n => dist (z n) (T (f n))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun n => (hd n).le)
    rw [tendsto_iff_dist_tendsto_zero]
    have hs := (hdist.comp hσ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hlim)
    rw [zero_add] at hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => dist_nonneg) (fun n => dist_triangle _ _ _)


variable {R : ℝ}
def index (R : ℝ) (x : Space N) : Segment := coord (R⁻¹ • x)

theorem index_cont (R : ℝ) : Continuous (index (N:=N) R) :=
  coord_cont.comp (show Continuous (fun x : Space N => R⁻¹ • x) by fun_prop)

theorem unit_mem (hr : 0 < R) (x : Space N) :
    R⁻¹ • x ∈ ball (0:Space N) 1 ↔ x ∈ ball 0 R := by
  rw [mem_ball_zero_iff,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hr).le,
    inv_mul_lt_iff₀ hr,mul_one]

theorem index_norm (hr : 0 < R) {x : Space N} (hx : x ∈ ball (0:Space N) R) :
    (index R x : ℝ) = ‖R⁻¹ • x‖ :=
  min_eq_left (mem_ball_zero_iff.mp ((unit_mem hr x).mpr hx)).le

theorem forall_of_ae (hN : 1 ≤ N) (hr : 0 < R) {P : Segment → Prop}
    (hc : IsClosed {r | P r}) (h : ∀ᵐ x ∂coreMeasure N R, P (index R x)) :
    ∀ r, P r := by
  let : NeZero N := ⟨by omega⟩
  have hh : IsClosed {x : Space N | P (index R x)} := hc.preimage (index_cont R)
  have hb : ball (0:Space N) R ⊆ {x | P (index R x)} := by
    intro x hx
    by_contra hbad
    let U := ball (0:Space N) R ∩ {x | P (index R x)}ᶜ
    have ho : IsOpen U := isOpen_ball.inter hh.isOpen_compl
    obtain ⟨y,⟨hy,hn⟩,hh'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (ho.measure_pos volume ⟨x,hx,hbad⟩).ne' (ae_restrict_of_ae
        ((ae_restrict_iff' measurableSet_ball).mp h))
    exact hn (hh' hy)
  have hcl := closure_minimal hb hh
  rw [closure_ball _ hr.ne'] at hcl
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  intro r
  have hray : R • ray e r ∈ closedBall (0:Space N) R := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.le,ray_norm he]
    exact mul_le_of_le_one_right hr.le r.property.2
  have hp : P (index R (R • ray e r)) := hcl hray
  rwa [index, inv_smul_smul₀ hr.ne',coord_ray he] at hp

theorem set_scale (hr : 0 < R) (f : Space N → ℝ) :
    (∫ x, f (R⁻¹ • x) ∂coreMeasure N R) = R^(N:ℝ) * ∫ x, f x ∂coreMeasure N 1 := by
  unfold coreMeasure
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
    ← scale_int hr]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ ball (0:Space N) R
  · rw [indicator_of_mem hx,indicator_of_mem ((unit_mem hr x).mpr hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt (unit_mem hr x).mp hx)]

theorem conv_scale (hr : 0 < R) (f : E) (x : Space a.N) :
    (∫ y, rieszKernel a.N a.alpha (x-y) * f (index R y) ∂coreMeasure a.N R) =
      R^a.alpha * V a f (R⁻¹ • x) := by
  let K := rieszKernel a.N a.alpha
  have hk (y : Space a.N) : K (R • y) = R^(a.alpha-(a.N:ℝ))*K y :=
    riesz_scale hr a.alpha (rieszConstant a.N a.alpha) y
  have he (y : Space a.N) : K (x-y) * f (index R y) =
      R^(a.alpha-(a.N:ℝ))*(K (R⁻¹ • x-R⁻¹ • y)*f (coord (R⁻¹ • y))) := by
    rw [← mul_assoc,← hk,← smul_sub,smul_inv_smul₀ hr.ne']
    rfl
  change (∫ y, K (x-y) * f (index R y) ∂coreMeasure a.N R) = _
  simp_rw [he]
  rw [integral_const_mul,set_scale hr (fun y => K (R⁻¹ • x-y)*f (coord y)),
    ← mul_assoc,← Real.rpow_add hr,sub_add_cancel]
  rfl


theorem law_iff {p q u W : ℝ} (hu : 0 < u) :
    u + u^(q-1) = W*u^(p-1) ↔ boundaryNonlinearity p q u = W := by
  have he : boundaryNonlinearity p q u * u^(p-1) = u + u^(q-1) := by
    unfold boundaryNonlinearity
    rw [add_mul,← Real.rpow_add hu,← Real.rpow_add hu,
        show 2-p+(p-1) = 1 by ring,show q-p+(p-1) = q-1 by ring,Real.rpow_one]
  rw [← he,mul_left_inj' (Real.rpow_pos_of_pos hu _).ne']


open OriginalPositiveInverse
theorem upper_inverse (ha : a.IsAdmissible) (hp : 2 < a.p) :
    ∃ G : C(ℝ,ℝ), ∀ s : ℝ, jumpValue a.p a.q ≤ s →
      G (boundaryNonlinearity a.p a.q s) = Real.log s := by
  let L := jumpValue a.p a.q
  let b := boundaryNonlinearity a.p a.q
  let k := fun t : ℝ => max (b L) t
  let F := branchInverse a.p a.q L
  have hpq := ha.q_gt_p
  have hL := Endpoint.jumpValue_pos hp hpq
  have hm := Endpoint.boundary_strictMonoOn_jump_branch hp hpq
  have hc : Continuous (F ∘ k) :=
    (jump_branch_continuousOn hp hpq).comp_continuous
      (continuous_const.max continuous_id) (fun t => mem_Ici.mpr (le_max_left (b L) t))
  have hbc : ContinuousOn b (Ici L) := fun s hs =>
    (hasDerivAt_boundaryNonlinearity (hL.trans_le hs)).continuousAt.continuousWithinAt
  have hn (t : ℝ) : 0 < F (k t) := hL.trans_le
    (branchInverse_mem_and_right hm hbc hpq (le_max_left (b L) t)).1
  refine ⟨⟨fun t => Real.log (F (k t)),hc.log (fun t => (hn t).ne')⟩,?_⟩
  intro s hs
  change Real.log (F (max (b L) (b s))) = Real.log s
  rw [max_eq_right (hm.monotoneOn self_mem_Ici (mem_Ici.mpr hs) hs)]
  exact congrArg Real.log (branchInverse_left hm hs)

theorem gain (ha : a.IsAdmissible) :
    ∃ d t : ℝ, 0 < d ∧ d < a.p ∧ a.p-d < a.q-a.p ∧
      t.HolderConjugate (a.q/d) ∧ ((a.N:ℝ)-a.alpha)*t < (a.N:ℝ) := by
  have hN := ha.N_pos_real
  have hq := ha.q_pos
  have hpq := ha.q_gt_p
  have hplus := ha.N_add_alpha_pos
  have hs : 2*a.p-a.q < a.alpha*a.q/(a.N:ℝ) := by
    rw [lt_div_iff₀ hN]
    nlinarith [(div_lt_iff₀ hplus).mp ha.2.2.2.2]
  have hα := ha.alpha_pos
  have hgap : max 0 (2*a.p-a.q) < min a.p (a.alpha*a.q/(a.N:ℝ)) :=
    max_lt (lt_min ha.p_pos (by positivity)) (lt_min (by linarith) hs)
  obtain ⟨d,hd1,hd2⟩ := exists_between hgap
  obtain ⟨hd0,hdgap⟩ := max_lt_iff.mp hd1
  obtain ⟨hdp,hdα⟩ := lt_min_iff.mp hd2
  have hdq := sub_pos.mpr (hdp.trans hpq)
  refine ⟨d,a.q/(a.q-d),hd0,hdp,by linarith,?_,?_⟩
  · apply Real.holderConjugate_iff.mpr
    refine ⟨(one_lt_div hdq).mpr (by linarith),?_⟩
    rw [inv_div,inv_div,← add_div,sub_add_cancel,div_self hq.ne']
  · rw [← mul_div_assoc, div_lt_iff₀ hdq]
    nlinarith [(lt_div_iff₀ hN).mp hdα]

theorem young_gain {p q d t M k z : ℝ} (_hq : 0 < q) (hd : 0 < d) (hdp : d < p)
    (hc : t.HolderConjugate (q/d)) (hk : 0 ≤ k) (hz : 0 ≤ z) (hm : z ≤ M) :
    k * z^p ≤ M^(p-d) * (k^t + z^q) := by
  have ht := (Real.holderConjugate_iff.mp hc).1
  have htd := (Real.holderConjugate_iff.mp hc.symm).1
  have hy : k*z^d ≤ k^t + z^q := by
    have hy' := Real.young_inequality_of_nonneg hk (Real.rpow_nonneg hz d) hc
    rw [← Real.rpow_mul hz,mul_div_cancel₀ _ hd.ne'] at hy'
    exact hy'.trans (add_le_add
      (div_le_self (Real.rpow_nonneg hk _) ht.le)
      (div_le_self (Real.rpow_nonneg hz _) htd.le))
  calc
    k*z^p = z^(p-d) * (k*z^d) := by
      rw [← mul_assoc, mul_comm _ k,mul_assoc, ← Real.rpow_add_of_nonneg hz (sub_nonneg.mpr hdp.le) hd.le,
        sub_add_cancel]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hz hm (sub_nonneg.mpr hdp.le)) hy
      (mul_nonneg hk (Real.rpow_nonneg hz _)) (Real.rpow_nonneg (hz.trans hm) _)


end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

def target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground

theorem ground_from_target {m : Parameters} (hm : m.IsAdmissible) {v : Profile m.N}
    (hu : target m.N m.alpha m.p m.q v) : IsGroundState m v := by
  obtain ⟨⟨h₂,hq,hn,hp⟩,hp₀,he,hl⟩ := hu
  refine ⟨hm,⟨⟨h₂,hq⟩,hp₀,hn,he⟩,⟨⟨h₂,hq⟩,hn,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]
    exact hp
  · rintro w ⟨⟨hw,hw'⟩,hn',hp'⟩
    rw [pohozaev_eq_localEnergy] at hp'
    exact hl w ⟨hw,hw',hn',hp'⟩

theorem target_of_ground {m : Parameters} {v : Profile m.N} (hv : IsGroundState m v) :
    target m.N m.alpha m.p m.q v := by
  obtain ⟨_,⟨⟨h2,hq⟩,hpos,hn,he⟩,⟨_,_,hP⟩,hmin⟩ := hv
  rw [pohozaev_eq_localEnergy] at hP
  refine ⟨⟨h2,hq,hn,hP⟩,hpos,he,?_⟩
  rintro w ⟨hw2,hwq,hwn,hwP⟩
  apply hmin w
  exact ⟨⟨hw2,hwq⟩,hwn,(pohozaev_eq_localEnergy m w).trans hwP⟩


abbrev P := ℝ × ℝ
abbrev Y := E × ℝ

def atI (t : ℝ) : Segment := ⟨max 0 (min t 1), by constructor <;> simp⟩
def D (N : ℕ) (α : ℝ) : Set P :=
  {v | 0<v.1 ∧ v.1<1 ∧ 2/(1+α/(N:ℝ)) < v.2}
def p (v : P) := 2/v.1
def q (v : P) := 2*v.2/v.1
abbrev par (N : ℕ) (α : ℝ) (v : P) : Parameters := ⟨N,α,p v,q v⟩
def ρ (v : P) := (v.2*(1-v.1)/(v.1*(v.2-1)))^(1/(v.2-v.1))
def b (v : P) := (ρ v)^(v.1-1)+(ρ v)^(v.2-1)
def rad (α : ℝ) (v : P) (s : Y) := (s.2*b v/ρ v)^(1/α)
def phys (N : ℕ) (α : ℝ) (v : P) (s : Y) (x : Space N) : ℝ :=
  if ‖x‖ < rad α v s then (ρ v*s.1 (atI (‖x‖/rad α v s)))^(1/p v) else 0
def actual (N : ℕ) (α : ℝ) (v : P) (s : Y) : Prop :=
  v ∈ D N α ∧ 0<s.2 ∧ (∀ r : Segment, 1 ≤ s.1 r) ∧
    s.1 (atI 1)=1 ∧ Antitone s.1 ∧ target N α (p v) (q v) (phys N α v s)
def en (α : ℝ) (v : P) (f : Profile N) :=
  (∫ x : Space N, (f x)^2)/2+(∫ x : Space N, |f x|^(q v))/(q v) -
  (∫ x : Space N, (∫ y : Space N, rieszKernel N α (x-y)*|f y|^(p v))*|f x|^(p v))/(2*p v)
def minEnergy (N : ℕ) (α : ℝ) (v : P) :=
  sInf {r : ℝ | ∃ s, actual N α v s ∧ en α v (phys N α v s)=r}
def mix (v : P) := v.1*(v.2-1)/(v.2-v.1)
def F (v : P) (w : ℝ) := mix v*w^(v.1-1)+(1-mix v)*w^(v.2-1)
def stat (T : E →L[ℝ] E) (v : P) (s : Y) : Prop :=
  0<s.2 ∧ (∀ r : Segment, 0<s.1 r ∧ F v (s.1 r)=s.2*T s.1 r) ∧ s.1 (atI 1)=1
def eqB (T : E →L[ℝ] E) (v : P) (s d out : Y) : Prop :=
  (∀ r : Segment, out.1 r=deriv (F v) (s.1 r)*d.1 r-s.2*T d.1 r-d.2*T s.1 r) ∧
    out.2=d.1 (atI 1)
def iso (T : E →L[ℝ] E) (v : P) (s : Y) : Prop :=
  ∃ L : Y ≃L[ℝ] Y, ∀ d, eqB T v s d (L d)
def branch (N : ℕ) (α : ℝ) (T : E →L[ℝ] E) (v : P) (s : Y) (U : Set P) (f : P → Y) : Prop :=
  IsOpen U ∧ v ∈ U ∧ U ⊆ D N α ∧ ContDiffOn ℝ 1 f U ∧ f v=s ∧
  ∃ V : Set Y, IsOpen V ∧ s ∈ V ∧ ∀ w ∈ U, f w ∈ V ∧ ∀ h ∈ V, stat T w h ↔ h=f w
def good (N : ℕ) (α : ℝ) (T : E →L[ℝ] E) : Set P :=
  {v | v ∈ D N α ∧ ∃ s, actual N α v s ∧ iso T v s ∧ ∀ h, actual N α v h → h=s}

structure Range (N : ℕ) (α : ℝ) : Prop where
  dim : 1 ≤ N
  pos : 0 < α
  lt : α < (N : ℝ)

def Valid (v : P) : Prop := 0 < v.1 ∧ v.1 < 1 ∧ 1 < v.2

variable {v : P} {s : Y}

theorem D_open (N : ℕ) (α : ℝ) : IsOpen (D N α) :=
  by
  change IsOpen ({v : P | 0 < v.1} ∩ ({v : P | v.1 < 1} ∩ {v : P | 2/(1+α/(N:ℝ)) < v.2}))
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const continuous_snd))

theorem Range.npos (h : Range N α) : 0 < (N:ℝ) := h.pos.trans h.lt

theorem Range.valid (h : Range N α) (hv : v ∈ D N α) : Valid v := by
  have hlt : α / (N:ℝ) < 1 := (div_lt_iff₀ h.npos).mpr (by simpa using h.lt)
  have hpos := div_pos h.pos h.npos
  exact ⟨hv.1,hv.2.1,lt_trans ((one_lt_div (by positivity)).mpr (by linarith)) hv.2.2⟩

theorem Range.par_adm (h : Range N α) (hv : v ∈ D N α) : (par N α v).IsAdmissible := by
  have h0 := h.npos
  have ha := h.pos
  have hp := hv.1
  have hq : 2*(N:ℝ)/((N:ℝ)+α) < v.2 := by
    have heq : 2*(N:ℝ)/((N:ℝ)+α) = 2/(1+α/(N:ℝ)) := by field_simp
    rw [heq]
    exact hv.2.2
  refine ⟨h.dim,ha,h.lt,?_,?_⟩
  · change ((N:ℝ)+α)/(N:ℝ) < 2 / v.1
    exact ((div_lt_iff₀ h0).mpr (show (N:ℝ)+α < 2*N by linarith only [h.lt])).trans
      ((lt_div_iff₀ hp).mpr (by linarith only [hv.2.1]))
  · change 2*(N:ℝ)*(2 / v.1)/((N:ℝ)+α) < 2*v.2/v.1
    field_simp
    nlinarith only [(div_lt_iff₀ (by positivity : 0 < (N:ℝ)+α)).mp hq]

theorem Valid.p_gt (hv : Valid v) : 2 < p v :=
  (lt_div_iff₀ hv.1).mpr (by linarith only [hv.2.1])

theorem Valid.p_pos (hv : Valid v) : 0 < p v := two_pos.trans hv.p_gt

theorem Valid.q_gt (hv : Valid v) : p v < q v :=
  (div_lt_div_iff_of_pos_right hv.1).mpr (by linarith only [hv.2.2])

theorem Valid.q_pos (hv : Valid v) : 0 < q v := hv.p_pos.trans hv.q_gt

theorem Valid.ρ_pos (hv : Valid v) : 0 < ρ v :=
  Real.rpow_pos_of_pos (div_pos
    (mul_pos (zero_lt_one.trans hv.2.2) (sub_pos.mpr hv.2.1))
    (mul_pos hv.1 (sub_pos.mpr hv.2.2))) _

theorem Valid.b_pos (hv : Valid v) : 0 < b v := add_pos (Real.rpow_pos_of_pos hv.ρ_pos _) (Real.rpow_pos_of_pos hv.ρ_pos _)

theorem Valid.rad_pos (hv : Valid v) (hs : 0 < s.2) : 0 < rad α v s :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hs hv.b_pos) hv.ρ_pos) _

theorem Valid.rad_power (hv : Valid v) (ha : 0 < α) (hs : 0 < s.2) :
    rad α v s ^ α = s.2*b v/ρ v := by
  rw [rad,one_div]
  exact Real.rpow_inv_rpow (div_pos (mul_pos hs hv.b_pos) hv.ρ_pos).le ha.ne'

theorem Valid.p_cont (hv : Valid v) : ContinuousAt p v :=
  continuousAt_const.div continuousAt_fst hv.1.ne'

theorem Valid.q_cont (hv : Valid v) : ContinuousAt q v :=
  (continuousAt_const.mul continuousAt_snd).div continuousAt_fst hv.1.ne'

theorem Valid.ρ_cont (hv : Valid v) : ContinuousAt ρ v := by
  have h1 := hv.1
  have h2 := sub_pos.mpr hv.2.1
  have h3 := sub_pos.mpr hv.2.2
  have h4 := sub_pos.mpr (hv.2.1.trans hv.2.2)
  have h5 := zero_lt_one.trans hv.2.2
  unfold ρ
  exact ((continuousAt_snd.mul (continuousAt_const.sub continuousAt_fst)).div
    (continuousAt_fst.mul (continuousAt_snd.sub continuousAt_const)) (mul_pos h1 h3).ne').rpow
    (continuousAt_const.div (continuousAt_snd.sub continuousAt_fst) h4.ne')
    (Or.inl (div_pos (mul_pos h5 h2) (mul_pos h1 h3)).ne')

theorem Valid.b_cont (hv : Valid v) : ContinuousAt b v :=
  (hv.ρ_cont.rpow (continuousAt_fst.sub continuousAt_const)
    (Or.inl hv.ρ_pos.ne')).add
    (hv.ρ_cont.rpow (continuousAt_snd.sub continuousAt_const) (Or.inl hv.ρ_pos.ne'))

theorem Valid.mix_cont (hv : Valid v) : ContinuousAt mix v :=
  (continuousAt_fst.mul (continuousAt_snd.sub continuousAt_const)).div
    (continuousAt_snd.sub continuousAt_fst) (sub_pos.mpr (hv.2.1.trans hv.2.2)).ne'

theorem actual.ground (hs : actual N α v s) (h : Range N α) :
    IsGroundState (par N α v) (phys N α v s) :=
  ground_from_target (h.par_adm hs.1) hs.2.2.2.2.2

theorem actual.rad_pos (hs : actual N α v s) (h : Range N α) : 0 < rad α v s :=
  (h.valid hs.1).rad_pos hs.2.1

theorem en_eq (α : ℝ) (v : P) (f : Profile N) :
    en α v f = energy (par N α v) f := by
  simp only [en,energy,localEnergy,massL2,localLq,absPow,lebesgue,sq_abs,par]
  rfl

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

def amp (v : P) (t : ℝ) := (ρ v*t)^(1/p v)

theorem Valid.amp_pos (hv : Valid v) (ht : 0 < t) : 0 < amp v t :=
  Real.rpow_pos_of_pos (mul_pos hv.ρ_pos ht) _

theorem Valid.amp_p (hv : Valid v) (ht : 0 ≤ t) : (amp v t)^(p v) = ρ v*t := by
  rw [amp,one_div,Real.rpow_inv_rpow (mul_nonneg hv.ρ_pos.le ht) hv.p_pos.ne']

theorem Valid.amp_mono (hv : Valid v) : MonotoneOn (amp v) (Ici 0) := by
  intro t ht u _ h
  exact Real.rpow_le_rpow (mul_nonneg hv.ρ_pos.le ht) (mul_le_mul_of_nonneg_left h hv.ρ_pos.le)
    (div_nonneg zero_le_one hv.p_pos.le)

theorem Valid.amp_jump (hv : Valid v) : amp v 1 = jumpValue (p v) (q v) := by
  have h1 := hv.1
  have h2 := hv.2.1
  have h3 := hv.2.2
  have h4 := sub_pos.mpr (h2.trans h3)
  have h5 := sub_pos.mpr h3
  have h6 := sub_pos.mpr hv.q_gt
  have h7 := sub_pos.mpr (hv.p_gt.trans hv.q_gt)
  have h8 := div_pos (mul_pos (zero_lt_one.trans h3) (sub_pos.mpr h2)) (mul_pos h1 h5)
  have he : q v*(p v-2)/(2*(q v-p v)) = v.2*(1-v.1)/(v.1*(v.2-1)) := by
    apply (div_eq_div_iff (mul_pos two_pos h6).ne' (mul_pos h1 h5).ne').mpr
    unfold p q
    field_simp
  have hex : 1/(v.2-v.1)*(1/p v) = 1/(q v-2) := by
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_pos h4 hv.p_pos).ne' h7.ne').mpr
    unfold p q
    field_simp
  rw [amp,mul_one,ρ,← Real.rpow_mul h8.le,hex,jumpValue,he]

theorem Valid.ρ_split (hv : Valid v) :
    ρ v^(v.2-1) = ρ v^(v.1-1)*(v.2*(1-v.1)/(v.1*(v.2-1))) := by
  have h4 := sub_pos.mpr (hv.2.1.trans hv.2.2)
  have h8 := div_pos (mul_pos (zero_lt_one.trans hv.2.2) (sub_pos.mpr hv.2.1))
    (mul_pos hv.1 (sub_pos.mpr hv.2.2))
  have hx : ρ v^(v.2-v.1) = v.2*(1-v.1)/(v.1*(v.2-1)) := by
    rw [ρ,one_div,Real.rpow_inv_rpow h8.le h4.ne']
  rw [← hx,← Real.rpow_add hv.ρ_pos]
  congr 1
  ring

theorem Valid.mix_left (hv : Valid v) : b v * mix v = ρ v^(v.1-1) := by
  have h1 := hv.1
  have h3 := sub_pos.mpr hv.2.2
  have h4 := sub_pos.mpr (hv.2.1.trans hv.2.2)
  rw [b,hv.ρ_split,mix]
  field_simp
  ring

theorem Valid.mix_right (hv : Valid v) : b v * (1-mix v) = ρ v^(v.2-1) := by
  rw [mul_sub,mul_one,hv.mix_left,b]
  ring

theorem Valid.boundary (hv : Valid v) (ht : 0 < t) :
    boundaryNonlinearity (p v) (q v) (amp v t) = b v * F v t := by
  have h1 := hv.1
  have he : 1/p v*(2-p v) = v.1-1 := by unfold p; field_simp
  have hf : 1/p v*(q v-p v) = v.2-1 := by unfold p q; field_simp
  rw [boundaryNonlinearity,amp,← Real.rpow_mul (mul_pos hv.ρ_pos ht).le,
    ← Real.rpow_mul (mul_pos hv.ρ_pos ht).le,he,hf,
    Real.mul_rpow hv.ρ_pos.le ht.le, Real.mul_rpow hv.ρ_pos.le ht.le,
    F,mul_add,← mul_assoc,← mul_assoc (b v) (1-mix v),hv.mix_left,hv.mix_right]

theorem F_one (v : P) : F v 1 = 1 := by simp [F]

theorem F_deriv (v : P) (ht : 0 < t) : deriv (F v) t =
    mix v*(v.1-1)*t^(v.1-2)+(1-mix v)*(v.2-1)*t^(v.2-2) := by
  have h := ((((hasDerivAt_id' t).rpow_const (p:=v.1-1) (Or.inl ht.ne')).const_mul (mix v)).add
    (((hasDerivAt_id' t).rpow_const (p:=v.2-1) (Or.inl ht.ne')).const_mul (1-mix v))).deriv
  simp only [one_mul,show v.1-1-1=v.1-2 by ring,show v.2-1-1=v.2-2 by ring,← mul_assoc] at h
  exact h

theorem Valid.deriv_pos (hv : Valid v) (ht : 1 ≤ t) : 0 < deriv (F v) t := by
  have h0 := zero_lt_one.trans_le ht
  have hn := sub_pos.mpr hv.2.2
  have hm := sub_pos.mpr hv.2.1
  have h4 := sub_pos.mpr (hv.2.1.trans hv.2.2)
  have he : mix v*(v.1-1)+(1-mix v)*(v.2-1)=(1-v.1)*(v.2-1) := by
    unfold mix
    field_simp
    ring
  have hp : 0 < 1-mix v := pos_of_mul_pos_right
    (by rw [hv.mix_right]; exact Real.rpow_pos_of_pos hv.ρ_pos _) hv.b_pos.le
  rw [F_deriv v h0]
  calc
    0 < ((1-v.1)*(v.2-1))*t^(v.1-2) := mul_pos (mul_pos hm hn) (Real.rpow_pos_of_pos h0 _)
    _ ≤ _ := by
      rw [← he,add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith only [h4])) (mul_pos hp hn).le)

theorem Valid.F_strict (hv : Valid v) : StrictMonoOn (F v) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · intro x hx
    have hx0 := zero_lt_one.trans_le (mem_Ici.mp hx)
    exact ((continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hx0.ne'))).add
      (continuousAt_const.mul (continuousAt_id.rpow continuousAt_const
        (Or.inl hx0.ne')))).continuousWithinAt
  · exact fun _ hx => hv.deriv_pos (interior_subset hx)

theorem Valid.cont_F (hv : Valid v) (ht : 0 < t) :
    ContinuousAt (fun z : P × ℝ => F z.1 z.2) (v,t) := by
  have a : ContinuousAt (fun z : P × ℝ => mix z.1) (v,t) :=
    hv.mix_cont.comp' (f:=Prod.fst) (x:=(v,t)) continuousAt_fst
  exact (a.mul (continuousAt_snd.rpow (continuousAt_fst.fst.sub continuousAt_const)
      (Or.inl ht.ne'))).add
    ((continuousAt_const.sub a).mul
      (continuousAt_snd.rpow (continuousAt_fst.snd.sub continuousAt_const) (Or.inl ht.ne')))

theorem Valid.cont_amp (hv : Valid v) (ht : 0 < t) :
    ContinuousAt (fun z : P × ℝ => amp z.1 z.2) (v,t) := by
  have a : ContinuousAt (fun z : P × ℝ => ρ z.1) (v,t) :=
    hv.ρ_cont.comp' (f:=Prod.fst) (x:=(v,t)) continuousAt_fst
  have c : ContinuousAt (fun z : P × ℝ => p z.1) (v,t) :=
    hv.p_cont.comp' (f:=Prod.fst) (x:=(v,t)) continuousAt_fst
  exact (a.mul continuousAt_snd).rpow (continuousAt_const.div c hv.p_pos.ne')
    (Or.inl (mul_pos hv.ρ_pos ht).ne')

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

open TfcTf000.RadialBoundary
open scoped RealInnerProductSpace

variable {a : Parameters} {R : ℝ} {u : Profile a.N}

theorem atI_norm (x : Space N) : atI ‖x‖ = coord x := by
  apply Subtype.ext
  exact max_eq_right (le_min (norm_nonneg _) zero_le_one)

theorem atI_zero : (atI 0 : ℝ) = 0 := by simp [atI]

theorem atI_one : (atI 1 : ℝ) = 1 := by simp [atI]

theorem atI_cont : Continuous atI :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem atI_index (h : 0 < R) (x : Space N) : atI (‖x‖/R) = index R x := by
  rw [div_eq_inv_mul,← Real.norm_of_nonneg (inv_pos.mpr h).le,← norm_smul,atI_norm]
  rfl

theorem index_val (h : 0 < R) {x : Space N} (hx : x ∈ ball (0:Space N) R) :
    (index R x : ℝ) = ‖x‖/R := by
  rw [index_norm h hx,norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,div_eq_inv_mul]

theorem potential_round (ha : a.IsAdmissible) (w : WeakRadialWitness u)
    {x z : Space a.N} (hxz : ‖x‖ = ‖z‖) : potential a u x = potential a u z := by
  let e : Space a.N ≃ₗᵢ[ℝ] Space a.N := (ℝ ∙ (x-z))ᗮ.reflection
  have he : e x = z := Submodule.reflection_sub hxz
  have hw : ∀ᵐ y ∂volume, u y = w.radial ‖y‖ := w.ae_eq
  change (∫ y, rieszKernel a.N a.alpha (x-y) * |u y|^a.p) =
    (∫ y, rieszKernel a.N a.alpha (z-y) * |u y|^a.p)
  rw [← e.measurePreserving.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel a.N a.alpha (z-y) * |u y|^a.p)]
  apply integral_congr_ae
  filter_upwards [hw,e.measurePreserving.quasiMeasurePreserving.ae hw] with y hy hey
  rw [hey,e.norm_map,hy,← he,← map_sub,rieszKernel_eq_norm_rpow ha.alpha_lt_N]
  simp only [e.norm_map]

theorem V_round (ha : a.IsAdmissible) (f : E)
    {x z : Space a.N} (hxz : ‖x‖ = ‖z‖) : V a f x = V a f z := by
  let e : Space a.N ≃ₗᵢ[ℝ] Space a.N := (ℝ ∙ (x-z))ᗮ.reflection
  have he : e x = z := Submodule.reflection_sub hxz
  have hpre : e ⁻¹' ball (0:Space a.N) 1 = ball 0 1 := by
    ext y
    simp only [mem_preimage,mem_ball_zero_iff,e.norm_map]
  have hm : MeasurePreserving e (coreMeasure a.N 1) (coreMeasure a.N 1) := by
    have h := e.measurePreserving.restrict_preimage
      (measurableSet_ball (x:=(0:Space a.N)) (ε:=1))
    rw [hpre] at h
    exact h
  unfold V
  rw [← hm.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel a.N a.alpha (z-y)*f (coord y))]
  apply integral_congr_ae
  filter_upwards with y
  rw [← he,← map_sub,rieszKernel_eq_norm_rpow ha.alpha_lt_N,
    ← atI_norm,← atI_norm]
  simp only [e.norm_map]

theorem conv_eval (ha : a.IsAdmissible) {e : Space a.N} (he : ‖e‖ = 1)
    {T : E →L[ℝ] E} (ht : Samples a e T) (hr : 0 < R) (f : E)
    {x : Space a.N} (hx : x ∈ ball (0:Space a.N) R) :
    (∫ y, rieszKernel a.N a.alpha (x-y) * f (index R y) ∂coreMeasure a.N R) =
      R^a.alpha * T f (index R x) := by
  rw [conv_scale hr,ht]
  exact congrArg (R^a.alpha * ·) (V_round ha f
    ((index_norm hr hx).symm.trans (ray_norm he _).symm))

def Kernel (N : ℕ) (α : ℝ) (e : Space N) (T : E →L[ℝ] E) :=
  ∀ (f : E) (r : Segment), T f r =
    ∫ y in ball (0:Space N) 1, rieszKernel N α ((r:ℝ) • e-y)*f (atI ‖y‖)

theorem Kernel.toSamples {e : Space a.N} {T : E →L[ℝ] E}
    (ht : Kernel a.N a.alpha e T) : Samples a e T := by
  intro f r
  rw [ht]
  simp_rw [atI_norm]
  rfl

theorem Range.kernel (h : Range N α) {e : Space N} (he : ‖e‖ = 1) :
    ∃ T : E →L[ℝ] E, Kernel N α e T ∧ IsCompactOperator T := by
  let w : P := (1/2,2)
  have hw : w ∈ D N α := by
    refine ⟨by norm_num [w],by norm_num [w],?_⟩
    have ha := div_pos h.pos h.npos
    change 2/(1+α/(N:ℝ)) < 2
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have ha := h.par_adm hw
  obtain ⟨T,ht⟩ := exists_T ha he
  refine ⟨T,?_,compact_T ha he ht⟩
  intro f r
  rw [ht]
  simp_rw [atI_norm]
  rfl

theorem ae_norm_pos (hN : 1 ≤ N) : ∀ᵐ x ∂(volume : Measure (Space N)), 0 < ‖x‖ := by
  let : NeZero N := ⟨by omega⟩
  have h : ∀ᵐ x ∂(volume : Measure (Space N)), x ≠ 0 := by
    rw [ae_iff]
    simp
  exact h.mono (fun _ hx => norm_pos_iff.mpr hx)

theorem index_antitone (hN : 1 ≤ N) (hr : 0 < R) {A : ℝ → ℝ} (ha : AntitoneOn A (Ioi 0))
    (f : E) (hf : ∀ᵐ x ∂coreMeasure N R, f (index R x) = A ‖x‖) : Antitone f := by
  have aux : ∀ x y : Segment, y ≤ x ∨ f y ≤ f x := by
    refine forall_of_ae hN hr (P:=fun x => ∀ y, y ≤ x ∨ f y ≤ f x) ?_ ?_
    · rw [ofPred_forall]
      apply isClosed_iInter
      intro y
      exact (isClosed_le continuous_const continuous_id).union
        (isClosed_le continuous_const f.continuous)
    filter_upwards [hf,ae_restrict_of_ae (ae_norm_pos hN),ae_restrict_mem measurableSet_ball]
      with x hx hxp hxb
    refine forall_of_ae hN hr (P:=fun y => y ≤ index R x ∨ f y ≤ f (index R x)) ?_ ?_
    · exact (isClosed_le continuous_id continuous_const).union
        (isClosed_le f.continuous continuous_const)
    filter_upwards [hf,ae_restrict_of_ae (ae_norm_pos hN),ae_restrict_mem measurableSet_ball]
      with y hy hyp hyb
    rcases le_total (index R y) (index R x) with h|h
    · exact Or.inl h
    right
    rw [hx,hy]
    apply ha hxp hyp
    change (index R x : ℝ) ≤ (index R y : ℝ) at h
    rwa [index_val hr hxb,index_val hr hyb,div_le_div_iff_of_pos_right hr] at h
  intro x y hxy
  exact (aux x y).elim (fun h => (congrArg f (le_antisymm h hxy)).le) id

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

structure Shape (s : Y) : Prop where
  pos : 0 < s.2
  floor : ∀ r, 1 ≤ s.1 r
  edge : s.1 (atI 1) = 1
  anti : Antitone s.1

theorem actual.shape (hs : actual N α v s) : Shape s :=
  ⟨hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1⟩

theorem Shape.positive (hs : Shape s) (r : Segment) : 0 < s.1 r :=
  zero_lt_one.trans_le (hs.floor r)

theorem Shape.max (hs : Shape s) (r : Segment) : s.1 r ≤ s.1 (atI 0) := by
  apply hs.anti
  change (atI 0 : ℝ) ≤ (r:ℝ)
  rw [atI_zero]
  exact r.property.1

theorem phys_inside (hv : Valid v) (hs : Shape s)
    {x : Space N} (hx : x ∈ ball (0:Space N) (rad α v s)) :
    phys N α v s x = amp v (s.1 (index (rad α v s) x)) := by
  rw [phys,ite_eq_left (mem_ball_zero_iff.mp hx),atI_index (hv.rad_pos hs.pos)]
  rfl

theorem phys_outside {x : Space N} (hx : rad α v s ≤ ‖x‖) : phys N α v s x = 0 :=
  ite_eq_right (not_lt.mpr hx)

theorem phys_pos (hv : Valid v) (hs : Shape s)
    {x : Space N} (hx : x ∈ ball (0:Space N) (rad α v s)) :
    0 < phys N α v s x := by
  rw [phys_inside hv hs hx]
  exact hv.amp_pos (hs.positive _)

theorem phys_bounds (hv : Valid v) (hs : Shape s) (x : Space N) :
    0 ≤ phys N α v s x ∧ phys N α v s x ≤ amp v (s.1 (atI 0)) := by
  rcases lt_or_ge ‖x‖ (rad α v s) with hx|hx
  · rw [phys_inside hv hs (mem_ball_zero_iff.mpr hx)]
    exact ⟨(hv.amp_pos (hs.positive _)).le,hv.amp_mono
      (hs.positive _).le (hs.positive _).le (hs.max _)⟩
  · rw [phys_outside hx]
    exact ⟨le_rfl,(hv.amp_pos (hs.positive _)).le⟩

theorem phys_meas (N : ℕ) (α : ℝ) (v : P) (s : Y) : Measurable (phys N α v s) := by
  apply Measurable.ite (measurableSet_lt measurable_norm measurable_const) _ measurable_const
  exact (measurable_const.mul
    (s.1.continuous.measurable.comp (atI_cont.measurable.comp
      (measurable_norm.div_const (rad α v s))))).pow_const _

theorem phys_nonzero (hv : Valid v) (hs : Shape s) : NonzeroAE (phys N α v s) := by
  intro h
  obtain ⟨x,hx,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((isOpen_ball (x:=(0:Space N)) (ε:=rad α v s)).measure_pos volume
      ⟨0,mem_ball_self (hv.rad_pos hs.pos)⟩).ne'
    (ae_restrict_of_ae (show ∀ᵐ x ∂volume, phys N α v s x = 0 from h))
  exact (phys_pos hv hs hx).ne hz.symm

variable {e : Space N} {T : E →L[ℝ] E}

theorem phys_potential (h : Range N α) (hd : v ∈ D N α) (hs : Shape s)
    (he : ‖e‖ = 1) (ht : Kernel N α e T)
    {x : Space N} (hx : x ∈ ball (0:Space N) (rad α v s)) :
    potential (par N α v) (phys N α v s) x =
      b v * (s.2 * T s.1 (index (rad α v s) x)) := by
  have hv := h.valid hd
  have hr := hv.rad_pos (α:=α) hs.pos
  have hconv := conv_eval (h.par_adm hd) he (Kernel.toSamples ht) hr s.1 hx
  let K := rieszKernel N α
  let R := rad α v s
  calc
    _ = ∫ y, ρ v * (K (x-y)*s.1 (index R y)) ∂coreMeasure N R := by
      unfold coreMeasure
      rw [← integral_indicator measurableSet_ball]
      apply integral_congr_ae
      filter_upwards with y
      change K (x-y)*|phys N α v s y|^(p v) = _
      by_cases hy : y ∈ ball (0:Space N) R
      · rw [indicator_of_mem hy,abs_of_pos (phys_pos hv hs hy),phys_inside hv hs hy,
          hv.amp_p (hs.positive _).le]
        ring
      · rw [indicator_of_notMem hy,phys_outside (not_lt.mp (mt mem_ball_zero_iff.mpr hy)),
          abs_zero,Real.zero_rpow hv.p_pos.ne',mul_zero]
    _ = _ := by
      rw [integral_const_mul]
      change ρ v * (∫ y, rieszKernel N α (x-y)*s.1 (index (rad α v s) y)
        ∂coreMeasure N (rad α v s)) = _
      change (∫ y, rieszKernel N α (x-y)*s.1 (index (rad α v s) y)
        ∂coreMeasure N (rad α v s)) = rad α v s ^ α * T s.1 (index (rad α v s) x) at hconv
      rw [hconv,hv.rad_power h.pos hs.pos]
      have hp := hv.ρ_pos
      field_simp

theorem phys_equation_at (h : Range N α) (hd : v ∈ D N α) (hs : Shape s)
    (he : ‖e‖ = 1) (ht : Kernel N α e T)
    {x : Space N} (hx : x ∈ ball (0:Space N) (rad α v s)) :
    phys N α v s x + (phys N α v s x)^(q v-1) =
      potential (par N α v) (phys N α v s) x * (phys N α v s x)^(p v-1) ↔
    F v (s.1 (index (rad α v s) x)) = s.2 * T s.1 (index (rad α v s) x) := by
  have hv := h.valid hd
  rw [law_iff (phys_pos hv hs hx),phys_potential h hd hs he ht hx,phys_inside hv hs hx,
    hv.boundary (hs.positive _),mul_right_inj' hv.b_pos.ne']

theorem actual.stat (ha : actual N α v s) (h : Range N α)
    (he : ‖e‖ = 1) (ht : Kernel N α e T) : Control057.stat T v s := by
  have hv := h.valid ha.1
  have hs := ha.shape
  refine ⟨hs.pos,fun r => ⟨hs.positive r,?_⟩,hs.edge⟩
  have hc : Continuous (fun t => F v (s.1 t)) :=
    continuous_iff_continuousAt.mpr fun t => (hv.cont_F (hs.positive t)).comp'
      (f:=fun t => (v,s.1 t)) (x:=t) (continuousAt_const.prodMk s.1.continuous.continuousAt)
  refine forall_of_ae h.dim (ha.rad_pos h) (P:=fun r => F v (s.1 r) = s.2 * T s.1 r)
    (isClosed_eq hc (continuous_const.mul (T s.1).continuous)) ?_ r
  have heq : ∀ᵐ x ∂volume, phys N α v s x + (phys N α v s x)^(q v-1) =
      potential (par N α v) (phys N α v s) x * (phys N α v s x)^(p v-1) :=
    (ha.ground h).isSolution.2.2.2
  filter_upwards [ae_restrict_of_ae heq,ae_restrict_mem measurableSet_ball] with x hxe hx
  exact (phys_equation_at h ha.1 hs he ht hx).mp hxe

theorem stat.equation (hz : stat T v s) (h : Range N α) (hd : v ∈ D N α) (hs : Shape s)
    (he : ‖e‖ = 1) (ht : Kernel N α e T) :
    SatisfiesEquation (par N α v) (phys N α v s) := by
  have hv := h.valid hd
  filter_upwards with x
  rcases lt_or_ge ‖x‖ (rad α v s) with hx|hx
  · exact (phys_equation_at h hd hs he ht (mem_ball_zero_iff.mpr hx)).mpr (hz.2.1 _).2
  · have hp : 0 < p v - 1 := by linarith only [hv.p_gt]
    have hq : 0 < q v - 1 := by linarith only [hv.p_gt,hv.q_gt]
    rw [phys_outside hx,Real.zero_rpow hp.ne',Real.zero_rpow hq.ne',add_zero,mul_zero]

theorem stat.edge (hz : stat T v s) : 1 = s.2 * T s.1 (atI 1) := by
  have h := (hz.2.1 (atI 1)).2
  rwa [hz.2.2,F_one] at h

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

open TfcTf000.RadialBoundary

set_option maxHeartbeats 800000 in
theorem continuous_witness {a : Parameters} {u : Profile a.N}
    (hu : IsGroundState a u) (hp : 2 < a.p) (w : WeakRadialWitness u) :
    ∃ (R : ℝ) (A : E), 0 < R ∧ Antitone A ∧ A (atI 1) = jumpValue a.p a.q ∧
      ∀ᵐ x ∂volume, u x = if ‖x‖ < R then A (index R x) else 0 := by
  have ha := hu.isAdmissible
  have hs := hu.isSolution
  let : NeZero a.N := ⟨Nat.ne_of_gt ha.1⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space a.N) zero_le_one
  obtain ⟨G,hG⟩ := upper_inverse ha hp
  let R := w.supportRadius
  have hr : 0 < R := w.supportRadius_pos ha hs hp
  have hj : w.innerTrace R = jumpValue a.p a.q := (w.jump_law_of_groundState hu hp).2.1
  have hpos := Endpoint.jumpValue_pos hp ha.q_gt_p
  let A : E := ⟨fun r => Real.exp (G (potential a u (R • ray e r))),
    by
      have hc : Continuous (fun r => R • ray e r) := (continuous_const (y:=R)).smul (ray_cont e)
      exact (G.continuous.comp ((hs.potential_continuous ha).comp hc)).rexp⟩
  have heq : ∀ᵐ x ∂volume, u x = if ‖x‖ < R then A (index R x) else 0 := by
    have hw : ∀ᵐ x ∂volume, u x = w.radial ‖x‖ := w.ae_eq
    have ho : ∀ᵐ x ∂volume, R ≤ ‖x‖ → u x = 0 := w.ae_zero_outside_ball ha hs hp
    have hsol : ∀ᵐ x ∂volume, u x + u x^(a.q-1) = potential a u x * u x^(a.p-1) := hs.2.2.2
    filter_upwards [ae_norm_pos ha.1,hw,ho,hsol] with x hx hxw hxo hxs
    split
    next h =>
      have hl : jumpValue a.p a.q ≤ u x := by
        rw [hxw,← hj]
        exact w.innerTrace_le_radial hr hx h
      have hp0 := hpos.trans_le hl
      have hh : ‖R • ray e (index R x)‖ = ‖x‖ := by
        rw [norm_smul,Real.norm_of_nonneg hr.le,ray_norm he,
          index_val hr (mem_ball_zero_iff.mpr h),mul_div_cancel₀ _ hr.ne']
      change u x = Real.exp (G (potential a u (R • ray e (index R x))))
      rw [potential_round ha w hh,← (law_iff (p:=a.p) (q:=a.q) (W:=potential a u x) hp0).mp hxs,hG _ hl,Real.exp_log hp0]
    next h => exact hxo (le_of_not_gt h)
  refine ⟨R,A,hr,?_,?_,heq⟩
  · refine index_antitone ha.1 hr w.antitone A ?_
    have hw : ∀ᵐ x ∂volume, u x = w.radial ‖x‖ := w.ae_eq
    filter_upwards [ae_restrict_of_ae hw,ae_restrict_of_ae heq,ae_restrict_mem measurableSet_ball]
      with x hx he' hb
    rw [he',ite_eq_left (mem_ball_zero_iff.mp hb)] at hx
    exact hx
  · have hb : ‖R • ray e (atI 1)‖ = R := by
      rw [norm_smul,Real.norm_of_nonneg hr.le,ray_norm he,atI_one,mul_one]
    change Real.exp (G (potential a u (R • ray e (atI 1)))) = _
    rw [w.potential_eq_on_support_sphere ha hs hp _ hb, (w.jump_law_of_groundState hu hp).2.1,hG _ le_rfl,Real.exp_log hpos]

theorem Range.make_actual (h : Range N α) (hd : v ∈ D N α) {u : Profile N}
    (hu : IsGroundState (par N α v) u) {R : ℝ} {A : E} (hr : 0 < R)
    (hm : Antitone A) (hj : A (atI 1) = jumpValue (p v) (q v))
    (heq : ∀ᵐ x ∂volume, u x = if ‖x‖ < R then A (index R x) else 0) :
    ∃ s : Y, actual N α v s ∧ u =ᵐ[volume] phys N α v s := by
  have hv := h.valid hd
  have hjp : A (atI 1)^(p v) = ρ v := by
    rw [hj,← hv.amp_jump,hv.amp_p zero_le_one,mul_one]
  have hA (r : Segment) : A (atI 1) ≤ A r := by
    apply hm
    change (r:ℝ) ≤ (atI 1 : ℝ)
    rw [atI_one]
    exact r.property.2
  have hA0 (r : Segment) : 0 < A r := by
    apply lt_of_lt_of_le _ (hA r)
    rw [hj]
    exact Endpoint.jumpValue_pos hv.p_gt hv.q_gt
  let f : E := ⟨fun r => A r^(p v)/ρ v, (A.continuous.rpow_const
    (fun r => Or.inl (hA0 r).ne')).div_const _⟩
  let s : Y := (f, R^α*ρ v/b v)
  have hlam : 0 < s.2 :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hr _) hv.ρ_pos) hv.b_pos
  have hrad : rad α v s = R := by
    change (R^α*ρ v/b v*b v/ρ v)^(1/α) = R
    rw [div_mul_cancel₀ _ hv.b_pos.ne',mul_div_cancel_right₀ _ hv.ρ_pos.ne',one_div,
      Real.rpow_rpow_inv hr.le h.pos.ne']
  have ha : u =ᵐ[volume] phys N α v s := by
    filter_upwards [heq] with x hx
    rw [hx,phys,hrad,atI_index hr]
    split
    · change _ = (ρ v*(A (index R x) ^ p v / ρ v))^(1/p v)
      rw [mul_div_cancel₀ _ hv.ρ_pos.ne',one_div,Real.rpow_rpow_inv (hA0 _).le hv.p_pos.ne']
    · rfl
  have hf : Antitone f := fun r t hrt => div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (hA0 t).le (hm hrt) hv.p_pos.le) hv.ρ_pos.le
  have hf1 : f (atI 1) = 1 := by
    change A (atI 1)^(p v)/ρ v = 1
    rw [hjp,div_self hv.ρ_pos.ne']
  refine ⟨s,⟨hd,hlam,?_,hf1,hf,?_⟩,ha⟩
  · intro r
    rw [← hf1]
    apply hf
    change (r:ℝ) ≤ (atI 1 : ℝ)
    rw [atI_one]
    exact r.property.2
  · exact target_of_ground ((isGroundState_congr_ae (params:=par N α v) ha).mp hu)

theorem Range.represent (h : Range N α) (hd : v ∈ D N α) (u : Profile N)
    (hu : target N α (p v) (q v) u) :
    ∃ (z : Space N) (s : Y), actual N α v s ∧ (∀ᵐ x ∂volume, u (x+z)=phys N α v s x) := by
  have hg := ground_from_target (h.par_adm hd) (v:=u) hu
  obtain ⟨w,hw,⟨z,hz⟩,⟨w'⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hg
  obtain ⟨_,_,hr,hm,hj,he⟩ := continuous_witness hw (h.valid hd).p_gt w'
  obtain ⟨s,hs,heq⟩ := h.make_actual hd hw hr hm hj he
  refine ⟨z,s,hs,?_⟩
  have ht : ∀ᵐ x ∂volume, u x = w (x-z) := hz
  filter_upwards [(measurePreserving_add_right volume z).quasiMeasurePreserving.ae ht,heq]
    with x hx hy
  change u (x+z) = w (x+z-z) at hx
  rw [hx,add_sub_cancel_right,hy]

end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ}

variable {v : P} {s : Y} {t : ℝ}

variable {R : ℝ}

def K0 (N : ℕ) (α : ℝ) (x : Space N) : ℝ := rieszKernel N α (0-x)

theorem Range.K0_nonneg (h : Range N α) (x : Space N) : 0 ≤ K0 N α x :=
  rieszKernel_nonneg h.pos h.lt _

theorem Range.K0_int (h : Range N α) (ht : ((N:ℝ)-α)*t < (N:ℝ)) (R : ℝ) :
    Integrable (fun y => (K0 N α y)^t) (coreMeasure N R) := by
  have hm : Measurable (K0 N α) :=
    (rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using h.dim
  have hs : ((N:ℝ)-α)*t < (Module.finrank ℝ (Space N):ℝ) := by simpa [Space] using ht
  apply integrableOn_ball_of_norm_le_rpow hdim hs (C:=(rieszConstant N α)^t)
    ?_ ((hm.pow measurable_const).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (h.K0_nonneg x) _)]
  rw [show K0 N α x = ‖K0 N α x‖ by rw [Real.norm_eq_abs,abs_of_nonneg (h.K0_nonneg x)]]
  rw [K0,norm_rieszKernel_rpow h.pos h.lt,zero_sub,norm_neg,
    show (α-(N:ℝ))*t = -(((N:ℝ)-α)*t) by ring]

def peak (v : P) (s : Y) : ℝ := amp v (s.1 (atI 0))

theorem Shape.peak_pos (hs : Shape s) (hv : Valid v) : 0 < peak v s :=
  hv.amp_pos (hs.positive _)

theorem actual.center (hs : actual N α v s) (h : Range N α) :
    potential (par N α v) (phys N α v s) 0 = boundaryNonlinearity (p v) (q v) (peak v s) := by
  let : NeZero N := ⟨Nat.ne_of_gt h.dim⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  obtain ⟨T,ht,_⟩ := h.kernel he
  have hz : index (rad α v s) (0:Space N) = atI 0 := by
    rw [← atI_index (hs.rad_pos h),norm_zero,zero_div]
  rw [phys_potential h hs.1 hs.shape he ht (mem_ball_self (hs.rad_pos h)),hz,
    ← ((hs.stat h he ht).2.1 (atI 0)).2,peak,
    (h.valid hs.1).boundary (hs.shape.positive _)]

theorem actual.peak_power (hs : actual N α v s) (h : Range N α) {d : ℝ}
    (hd : 0 < d) (hdp : d < p v) (hc : t.HolderConjugate (q v/d))
    (ht : ((N:ℝ)-α)*t < (N:ℝ)) (hr : rad α v s ≤ R) :
    (peak v s)^(q v - p v - (p v - d)) ≤
      (∫ y, (K0 N α y)^t ∂coreMeasure N R) + localLq (q v) (phys N α v s) := by
  have hv := h.valid hs.1
  have hp := hs.shape.peak_pos hv
  let M := peak v s
  let u := phys N α v s
  have hI : Integrable (absPow (q v) u) volume :=
    (hs.ground h).isSolution.1.localLq_integrable hv.q_pos
  have hK := h.K0_int ht R
  have hQ : Integrable (absPow (q v) u) (coreMeasure N R) := hI.restrict
  have hu : ∫ y, absPow (q v) u y ∂coreMeasure N R ≤ localLq (q v) u :=
    setIntegral_le_integral hI (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.rpow_sub hp,div_le_iff₀' (Real.rpow_pos_of_pos hp (p v-d))]
  calc
    M^(q v-p v) ≤ potential (par N α v) u 0 := by
      rw [hs.center h,boundaryNonlinearity]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hp.le _)
    _ = ∫ y, K0 N α y * |u y|^(p v) ∂coreMeasure N R := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hy' := hr.trans (not_lt.mp (mt mem_ball_zero_iff.mpr hy))
      unfold u
      rw [phys_outside hy',abs_zero,Real.zero_rpow hv.p_pos.ne',mul_zero]
    _ ≤ ∫ y, M^(p v-d) * ((K0 N α y)^t + absPow (q v) u y) ∂coreMeasure N R := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
        mul_nonneg (h.K0_nonneg y) (Real.rpow_nonneg (abs_nonneg _) _))
        ((hK.add hQ).const_mul _) ?_
      filter_upwards with y
      have hb := phys_bounds (α:=α) hv hs.shape y
      exact young_gain hv.q_pos hd hdp hc (h.K0_nonneg y) (abs_nonneg _)
        (by rw [abs_of_nonneg hb.1]; exact hb.2)
    _ ≤ _ := by
      rw [integral_const_mul,integral_add hK hQ]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (Real.rpow_nonneg hp.le _)

end Control057
end
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ} {v : P} {s : Y} {x z : ℝ} {a : Parameters}
def density (v : P) (s : Y) : E := ρ v • s.1

theorem dens_eval (v : P) (s : Y) (r : Segment) : density v s r = ρ v * s.1 r := rfl

theorem Shape.density_anti (hs : Shape s) (hv : Valid v) : Antitone (density v s) :=
  fun _ _ ht => mul_le_mul_of_nonneg_left (hs.anti ht) hv.ρ_pos.le

theorem Shape.density_floor (hs : Shape s) (hv : Valid v) (r : Segment) :
    ρ v ≤ density v s r := le_mul_of_one_le_right hv.ρ_pos.le (hs.floor r)

theorem Shape.density_tip (hs : Shape s) (v : P) :
    density v s Transfer031.edge = ρ v := by
  have he : Transfer031.edge = atI 1 := Subtype.ext atI_one.symm
  rw [he,dens_eval,hs.edge,mul_one]

theorem Shape.density_max (hs : Shape s) (hv : Valid v) :
    ‖density v s‖ ≤ peak v s ^ (p v) := by
  rw [peak,hv.amp_p (hs.positive _).le]
  refine (ContinuousMap.norm_le _ (mul_nonneg hv.ρ_pos.le (hs.positive _).le)).mpr ?_
  intro r
  rw [Real.norm_eq_abs,abs_of_nonneg (hv.ρ_pos.le.trans (hs.density_floor hv r))]
  exact mul_le_mul_of_nonneg_left (hs.max r) hv.ρ_pos.le

theorem Valid.rho_id (hv : Valid v) : Transfer031.ρ (p v) (q v) = ρ v := by
  have he := hv.amp_p (t:=1) zero_le_one
  rw [hv.amp_jump,jumpValue,mul_one] at he
  have hb := div_pos (mul_pos hv.q_pos (sub_pos.mpr hv.p_gt))
    (mul_pos two_pos (sub_pos.mpr hv.q_gt))
  rw [← Real.rpow_mul hb.le,one_div,inv_mul_eq_div] at he
  exact he

theorem Valid.H_id (hv : Valid v) {r : ℝ} (hr : 0 < r) :
    Transfer031.H (p v) (q v) (ρ v*r) = b v * F v r := by
  have he1 : 2 / p v = v.1 := by rw [p,div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)]
  have he2 : q v / p v = v.2 := by
    have h1 := hv.1
    unfold p q
    field_simp
  rw [Transfer031.H,he1,he2,F,mul_add,← mul_assoc,← mul_assoc,hv.mix_left,hv.mix_right,
    Real.mul_rpow hv.ρ_pos.le hr.le,Real.mul_rpow hv.ρ_pos.le hr.le]

theorem Valid.b_one (hv : Valid v) : 1 ≤ b v := by
  unfold b
  rcases le_total (ρ v) 1 with h|h
  · have h0 : 1 ≤ ρ v ^ (v.1 - 1) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hv.ρ_pos h (sub_nonpos.mpr hv.2.1.le)
    exact h0.trans (le_add_of_nonneg_right (Real.rpow_nonneg hv.ρ_pos.le _))
  · have h0 := Real.one_le_rpow h (sub_nonneg.mpr hv.2.2.le)
    exact h0.trans (le_add_of_nonneg_left (Real.rpow_nonneg hv.ρ_pos.le _))

variable {e : Space N} {T : E →L[ℝ] E}

theorem actual.density_eq (hs : actual N α v s) (h : Range N α) (he : ‖e‖ = 1)
    (ht : Kernel N α e T) (r : Segment) :
    Transfer031.H (p v) (q v) (density v s r) = rad α v s ^ α * T (density v s) r := by
  have hv := h.valid hs.1
  have hf := ((hs.stat h he ht).2.1 r).2
  rw [dens_eval,hv.H_id (hs.shape.positive _),hf,hv.rad_power h.pos hs.shape.pos,
    density,map_smul,ContinuousMap.smul_apply,smul_eq_mul]
  have hr := hv.ρ_pos
  field_simp

theorem actual.density_edge (hs : actual N α v s) (h : Range N α) (he : ‖e‖ = 1)
    (ht : Kernel N α e T) :
    1 ≤ rad α v s ^ α * T (density v s) (atI 1) := by
  have hv := h.valid hs.1
  rw [← hs.density_eq h he ht,dens_eval,hv.H_id (hs.shape.positive _),hs.shape.edge,F_one,mul_one]
  exact hv.b_one

theorem physical_power (hv : Valid v) (hs : Shape s)
    {y : Space N} (hy : y ∈ ball (0:Space N) (rad α v s)) :
    absPow (p v) (phys N α v s) y = density v s (index (rad α v s) y) := by
  rw [absPow,abs_of_nonneg (phys_pos hv hs hy).le,phys_inside hv hs hy,hv.amp_p
    (hs.positive _).le,dens_eval]

def shapePar (x z : ℝ) : P := (2/x,z/x)

theorem shape_p (hx : 0 < x) (z : ℝ) : p (shapePar x z) = x := by
  change 2/(2/x) = x
  field_simp

theorem shape_q (hx : 0 < x) (z : ℝ) : q (shapePar x z) = z := by
  change 2*(z/x)/(2/x) = z
  field_simp

theorem shape_D (h : Range N α) (hx : 2 < x)
    (hz : 2*(N:ℝ)*x/((N:ℝ)+α) < z) : shapePar x z ∈ D N α := by
  have hp := two_pos.trans hx
  have hn := h.npos
  have ha := h.pos
  have he : 2/(1+α/(N:ℝ)) = 2*(N:ℝ)/((N:ℝ)+α) := by field_simp
  refine ⟨div_pos two_pos hp,(div_lt_one hp).mpr hx,?_⟩
  change 2/(1+α/(N:ℝ)) < z/x
  rwa [he,lt_div_iff₀ hp,div_mul_eq_mul_div]
end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ} {v : P} {s : Y} {x z : ℝ} {a : Parameters}
theorem Range.base_adm (h : Range N α) (hz : 4*(N:ℝ)/((N:ℝ)+α) < z) :
    Parameters.IsAdmissible ⟨N,α,2,z⟩ := by
  refine ⟨h.dim,h.pos,h.lt,?_,?_⟩
  · change ((N:ℝ)+α)/(N:ℝ) < 2
    exact (div_lt_iff₀ h.npos).mpr (by linarith [h.lt])
  · change 2*(N:ℝ)*2/((N:ℝ)+α) < z
    rwa [show 2*(N:ℝ)*2=4*(N:ℝ) by ring]

theorem Range.band (h : Range N α) (hz : 4*(N:ℝ)/((N:ℝ)+α) < z) :
    ∃ m d t : ℝ, 2 < m ∧ Parameters.IsAdmissible ⟨N,α,m,z⟩ ∧
      0 < d ∧ d < 2 ∧ m-d < z-m ∧ t.HolderConjugate (z/d) ∧
      ((N:ℝ)-α)*t < (N:ℝ) := by
  have h0 := h.base_adm hz
  obtain ⟨d,t,hd,hd2,hgap,hc,ht⟩ := gain h0
  change 2-d < z-2 at hgap
  have hn := h.npos
  have hm := add_pos h.npos h.pos
  have hu : 2 < z*((N:ℝ)+α)/(2*(N:ℝ)) :=
    (lt_div_iff₀ (mul_pos two_pos hn)).mpr (by linarith only [(div_lt_iff₀ hm).mp hz])
  obtain ⟨m,h2,hu'⟩ := exists_between (lt_min hu (show (2:ℝ) < (z+d)/2 by linarith))
  obtain ⟨hl,hg⟩ := lt_min_iff.mp hu'
  refine ⟨m,d,t,h2,⟨h.dim,h.pos,h.lt,lt_trans h0.2.2.2.1 h2,?_⟩,hd,hd2,by linarith,hc,ht⟩
  change 2*(N:ℝ)*m/((N:ℝ)+α) < z
  exact (div_lt_iff₀ hm).mpr (by linarith only [(lt_div_iff₀ (mul_pos two_pos hn)).mp hl])

theorem oneBall_nz (N : ℕ) : NonzeroAE (ballIndicator N 1) := by
  intro hz
  have hp : 0 < (lebesgue N) (ball 0 1) := by
    unfold lebesgue
    exact isOpen_ball.measure_pos _ (nonempty_ball.mpr one_pos)
  apply hp.ne'
  refine measure_mono_null ?_ (ae_iff.mp hz)
  intro y hy
  change ballIndicator N 1 y ≠ (0 : Profile N) y
  simp [ballIndicator,hy]

theorem indicator_power (N : ℕ) (hx : 0 < x) :
    absPow x (ballIndicator N 1) = ballIndicator N 1 := by
  funext y
  by_cases hy : y ∈ ball (0 : Space N) 1 <;>
    simp [absPow,ballIndicator,hy,Real.zero_rpow hx.ne']

theorem indicator_interaction {m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    interaction ⟨N,α,x,z⟩ (ballIndicator N 1) =
      interaction ⟨N,α,m,z⟩ (ballIndicator N 1) := by
  simp only [interaction,potential,indicator_power N hx,indicator_power N hm]

theorem indicator_scale {m : ℝ} (ha : Parameters.IsAdmissible ⟨N,α,x,z⟩)
    (hb : Parameters.IsAdmissible ⟨N,α,m,z⟩) (hx : x ≤ m) :
    originalRestoringScale ⟨N,α,x,z⟩ (ballIndicator N 1) ≤
      originalRestoringScale ⟨N,α,m,z⟩ (ballIndicator N 1) := by
  let w := ballIndicator N 1
  have hw : AdmissibleFunction ⟨N,α,m,z⟩ w := ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
  have hC := hw.localEnergy_pos hb (oneBall_nz N)
  have hD := hw.interaction_pos hb (oneBall_nz N)
  have hn := hb.N_pos_real
  have hden := mul_pos hb.N_add_alpha_pos hD
  let C := localEnergy ⟨N,α,m,z⟩ w
  let J := interaction ⟨N,α,m,z⟩ w
  change (2*x*(N:ℝ)*C/(((N:ℝ)+α)*interaction ⟨N,α,x,z⟩ (ballIndicator N 1)))^α⁻¹ ≤
    (2*m*(N:ℝ)*C/(((N:ℝ)+α)*J))^α⁻¹
  rw [indicator_interaction (m:=m) ha.p_pos hb.p_pos]
  exact Real.rpow_le_rpow
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le ha.p_pos.le) hn.le) hC.le) hden.le)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx two_pos.le) hn.le) hC.le) hden.le) (inv_nonneg.mpr hb.alpha_pos.le)

def budget (N : ℕ) (α m z : ℝ) : ℝ :=
  (originalRestoringScale ⟨N,α,m,z⟩ (ballIndicator N 1))^N *
    localEnergy ⟨N,α,m,z⟩ (ballIndicator N 1)

theorem budget_pos {m : ℝ} (hb : Parameters.IsAdmissible ⟨N,α,m,z⟩) :
    0 < budget N α m z := by
  have hw : AdmissibleFunction ⟨N,α,m,z⟩ (ballIndicator N 1) :=
    ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
  have hC := hw.localEnergy_pos hb (oneBall_nz N)
  have hD := hw.interaction_pos hb (oneBall_nz N)
  exact mul_pos (pow_pos (originalRestoringScale_pos hb _ hC hD) _) hC

theorem ground_budget {m : ℝ} (hb : Parameters.IsAdmissible ⟨N,α,m,z⟩) (hx : x ≤ m)
    {u : Profile N} (hu : IsGroundState ⟨N,α,x,z⟩ u) :
    localEnergy ⟨N,α,x,z⟩ u ≤ budget N α m z := by
  have ha := hu.isAdmissible
  have hw : AdmissibleFunction ⟨N,α,x,z⟩ (ballIndicator N 1) :=
    ⟨ballIndicator_memLp _ _ _,ballIndicator_memLp _ _ _⟩
  have hC := hw.localEnergy_pos ha (oneBall_nz N)
  have hD := hw.interaction_pos ha (oneBall_nz N)
  have hs := originalRestoringScale_pos ha _ hC hD
  have hp := original_restoration_competitor ha _ hw (oneBall_nz N) hC hD
  have he := hu.minimizes _ hp
  rw [hu.isPohozaevCompetitor.energy_eq_local ha,hp.energy_eq_local ha,localEnergy_dilate _ _ hs] at he
  exact ((mul_le_mul_iff_right₀ (div_pos ha.alpha_pos ha.N_add_alpha_pos)).mp he).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le (indicator_scale ha hb hx) N) hC.le)

theorem mass_bound_of_cost {u : Profile a.N} {L : ℝ} (hu : IsGroundState a u)
    (hc : localEnergy a u ≤ L) : massL2 u + localLq a.q u ≤ (2+a.q)*L := by
  have hq := hu.isAdmissible.q_pos
  unfold localEnergy at hc
  have h1 : massL2 u / 2 ≤ L :=
    (le_add_of_nonneg_right (div_nonneg (localLq_nonneg a.q u) hq.le)).trans hc
  have h2 : localLq a.q u / a.q ≤ L :=
    (le_add_of_nonneg_left (div_nonneg (massL2_nonneg u) two_pos.le)).trans hc
  linarith only [h1,(div_le_iff₀ hq).mp h2]

theorem massLp_le {u : Profile a.N} (hu : IsGroundState a u) (hp : 2 ≤ a.p) :
    localLq a.p u ≤ massL2 u + localLq a.q u := by
  have ha := hu.isAdmissible
  have h := hu.isSolution.1
  rw [massL2,localLq,localLq,← integral_add h.massL2_integrable (h.localLq_integrable ha.q_pos)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _)
    (h.massL2_integrable.add (h.localLq_integrable ha.q_pos)) ?_
  filter_upwards with y
  simp only [absPow]
  rcases le_total |u y| 1 with hy|hy
  · have hle : |u y| ^ a.p ≤ |u y| ^ (2:ℝ) := by
      rcases (abs_nonneg (u y)).eq_or_lt with hz|hz
      · rw [← hz,Real.zero_rpow ha.p_pos.ne',Real.zero_rpow two_ne_zero]
      exact Real.rpow_le_rpow_of_exponent_ge hz hy hp
    rw [Real.rpow_two] at hle
    exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
  · exact (Real.rpow_le_rpow_of_exponent_le hy ha.q_gt_p.le).trans
      (le_add_of_nonneg_left (sq_nonneg _))
end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ} {v : P} {s : Y} {x z : ℝ} {a : Parameters}
def halfVol (N : ℕ) : ℝ := (coreMeasure N (1/2)).real univ

theorem halfVol_pos (N : ℕ) : 0 < halfVol N := by
  apply ENNReal.toReal_pos _ (IsFiniteMeasure.measure_univ_lt_top (μ:=coreMeasure N (1/2))).ne
  rw [coreMeasure,Measure.restrict_apply_univ]
  exact (isOpen_ball.measure_pos volume ⟨0,mem_ball_self (by norm_num : (0:ℝ) < 1/2)⟩).ne'

def unitMass (N : ℕ) (f : E) : ℝ := ∫ y, f (coord y) ∂coreMeasure N 1

theorem body_int (N : ℕ) (f : E) :
    Integrable (fun y => f (coord y)) (coreMeasure N 1) :=
  Integrable.of_bound (f.continuous.comp coord_cont).aestronglyMeasurable ‖f‖
    (Eventually.of_forall fun y => f.norm_coe_le_norm (coord y))

theorem half_volume_bound {f : E} (hf : Antitone f) (hn : ∀ r, 0 ≤ f r)
    {y : Space N} (hy : 1/2 ≤ ‖y‖) :
    f (coord y) ≤ unitMass N f / halfVol N := by
  have hs : ball (0:Space N) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hi := body_int N f
  have hj : Integrable (fun z => f (coord z)) (coreMeasure N (1/2)) :=
    hi.mono_measure (Measure.restrict_mono hs le_rfl)
  rw [le_div_iff₀' (halfVol_pos N)]
  calc
    halfVol N * f (coord y) = ∫ _z, f (coord y) ∂coreMeasure N (1/2) := by
      rw [integral_const,smul_eq_mul,halfVol]
    _ ≤ ∫ z, f (coord z) ∂coreMeasure N (1/2) := by
      apply integral_mono_ae (integrable_const _) hj
      filter_upwards [ae_restrict_mem (measurableSet_ball (x:=(0:Space N)) (ε:=1/2))] with z hz
      exact hf (show min ‖z‖ 1 ≤ min ‖y‖ 1 from
        min_le_min ((mem_ball_zero_iff.mp hz).le.trans hy) le_rfl)
    _ ≤ unitMass N f := setIntegral_mono_set hi
      (Eventually.of_forall fun _ => hn _) (Eventually.of_forall fun _ hz => hs hz)

def edgeRow (N : ℕ) (α : ℝ) (e y : Space N) := rieszKernel N α (e-y)
def nearK (N : ℕ) (α : ℝ) := rieszConstant N α * (1/2:ℝ)^(α-(N:ℝ))
def edgeCoeff (N : ℕ) (α : ℝ) (e : Space N) :=
  nearK N α + (∫ y, edgeRow N α e y ∂coreMeasure N 1) / halfVol N

variable {e : Space N} {T : E →L[ℝ] E}

theorem Range.nearK_pos (h : Range N α) : 0 < nearK N α :=
  mul_pos (rieszConstant_pos h.pos h.lt) (Real.rpow_pos_of_pos (by norm_num) _)

theorem Range.edgeCoeff_pos (h : Range N α) (e : Space N) : 0 < edgeCoeff N α e := by
  exact add_pos_of_pos_of_nonneg h.nearK_pos (div_nonneg
    (integral_nonneg fun _ => rieszKernel_nonneg h.pos h.lt _) (halfVol_pos N).le)

theorem Range.edgeRow_bound (h : Range N α) (he : ‖e‖ = 1)
    {f : E} (hf : Antitone f) (hn : ∀ r, 0 ≤ f r) (y : Space N) :
    edgeRow N α e y * f (coord y) ≤
      nearK N α * f (coord y) + edgeRow N α e y * (unitMass N f / halfVol N) := by
  have hk : 0 ≤ edgeRow N α e y := rieszKernel_nonneg h.pos h.lt _
  rcases le_total (1/2) ‖y‖ with hy|hy
  · exact (mul_le_mul_of_nonneg_left (half_volume_bound hf hn hy) hk).trans
      (le_add_of_nonneg_left (mul_nonneg h.nearK_pos.le (hn _)))
  have hdist : 1/2 ≤ ‖e-y‖ := by
    have h' := norm_sub_norm_le e y
    rw [he] at h'
    linarith
  have hb : edgeRow N α e y ≤ nearK N α := by
    rw [← abs_of_nonneg hk,← Real.norm_eq_abs,edgeRow,norm_rieszKernel h.pos h.lt]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by norm_num) hdist
      (sub_nonpos.mpr h.lt.le)) (rieszConstant_pos h.pos h.lt).le
  have hm : 0 ≤ unitMass N f := integral_nonneg fun _ => hn _
  exact (mul_le_mul_of_nonneg_right hb (hn _)).trans
    (le_add_of_nonneg_right (mul_nonneg hk (div_nonneg hm (halfVol_pos N).le)))

theorem Range.edge_bound (h : Range N α) (he : ‖e‖ = 1) (ht : Kernel N α e T)
    {f : E} (hf : Antitone f) (hn : ∀ r, 0 ≤ f r) :
    T f (atI 1) ≤ edgeCoeff N α e * unitMass N f := by
  have ha : Parameters.IsAdmissible ⟨N,α,2,4*(N:ℝ)/((N:ℝ)+α)+1⟩ :=
    h.base_adm (lt_add_one _)
  have hi : Integrable (edgeRow N α e) (coreMeasure N 1) := Vrow ha e
  have hj := (body_int N f).const_mul (nearK N α)
  have hk := hi.mul_const (unitMass N f / halfVol N)
  have heq : T f (atI 1) =
      ∫ y, edgeRow N α e y * f (coord y) ∂coreMeasure N 1 := by
    rw [ht,atI_one,one_smul]
    simp_rw [atI_norm]
    rfl
  rw [heq]
  calc
    _ ≤ ∫ y, nearK N α * f (coord y) + edgeRow N α e y * (unitMass N f / halfVol N)
        ∂coreMeasure N 1 :=
      integral_mono_of_nonneg (Eventually.of_forall fun y =>
        mul_nonneg (rieszKernel_nonneg h.pos h.lt _) (hn _)) (hj.add hk)
          (Eventually.of_forall (h.edgeRow_bound he hf hn))
    _ = _ := by
      rw [integral_add hj hk,integral_const_mul,integral_mul_const,edgeCoeff,unitMass]
      ring

theorem actual.density_mass (hs : actual N α v s) (h : Range N α) :
    rad α v s ^ (N:ℝ) * unitMass N (density v s) =
      localLq (p v) (phys N α v s) := by
  have hv := h.valid hs.1
  rw [unitMass,← set_scale (hs.rad_pos h) (fun y : Space N => density v s (coord y)),localLq]
  have he : (∫ y, absPow (p v) (phys N α v s) y ∂coreMeasure N (rad α v s)) =
      ∫ y, absPow (p v) (phys N α v s) y ∂lebesgue N := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hy' := not_lt.mp (mt mem_ball_zero_iff.mpr hy)
    rw [absPow,phys_outside hy',abs_zero,Real.zero_rpow hv.p_pos.ne']
  rw [← he]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_ball (x:=(0:Space N)) (ε:=rad α v s))] with y hy
  exact (physical_power hv hs.shape hy).symm

theorem actual.radius_power (hs : actual N α v s) (h : Range N α) (he : ‖e‖ = 1)
    (ht : Kernel N α e T) :
    rad α v s ^ ((N:ℝ)-α) ≤ edgeCoeff N α e * localLq (p v) (phys N α v s) := by
  have hv := h.valid hs.1
  have hm := h.edge_bound he ht (hs.shape.density_anti hv)
    (fun r => hv.ρ_pos.le.trans (hs.shape.density_floor hv r))
  have hr := hs.rad_pos h
  have hp := Real.rpow_pos_of_pos hr ((N:ℝ)-α)
  have hle := (hs.density_edge h he ht).trans (mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hr.le _))
  rw [← hs.density_mass h]
  calc
    _ ≤ rad α v s ^ ((N:ℝ)-α) * (rad α v s ^ α *
        (edgeCoeff N α e * unitMass N (density v s))) := le_mul_of_one_le_right hp.le hle
    _ = _ := by rw [← mul_assoc,← Real.rpow_add hr,sub_add_cancel]; ring
end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ} {v : P} {s : Y} {x z : ℝ} {a : Parameters}
def capPower (g A : ℝ) : ℝ := (max 1 A) ^ g⁻¹

theorem capPower_one {g : ℝ} (hg : 0 < g) (A : ℝ) : 1 ≤ capPower g A :=
  Real.one_le_rpow (le_max_left _ _) (inv_nonneg.mpr hg.le)

theorem capPower_bound {g a y A : ℝ} (hg : 0 < g) (hga : g ≤ a) (hy : 0 ≤ y)
    (hb : y ^ a ≤ A) : y ≤ capPower g A := by
  rcases le_total y 1 with h|h
  · exact h.trans (capPower_one hg A)
  have hp : 0 ≤ max 1 A := zero_le_one.trans (le_max_left _ _)
  exact (Real.le_rpow_inv_iff_of_pos hy hp hg).mpr
    ((Real.rpow_le_rpow_of_exponent_le h hga).trans (hb.trans (le_max_right _ _)))

variable {e : Space N} {T : E →L[ℝ] E}

set_option maxHeartbeats 500000 in
theorem actual.cost_bound {m : ℝ} (hs : actual N α v s) (h : Range N α)
    (hb : Parameters.IsAdmissible ⟨N,α,m,z⟩) (hp : p v ≤ m) (hq : q v = z) :
    massL2 (phys N α v s) + localLq (q v) (phys N α v s) ≤
      (2+z) * budget N α m z := by
  subst z
  have hu : IsGroundState ⟨N,α,p v,q v⟩ (phys N α v s) := hs.ground h
  have hco := ground_budget (u:=phys N α v s) hb hp hu
  exact mass_bound_of_cost (a:=⟨N,α,p v,q v⟩) hu hco

set_option maxHeartbeats 500000 in
theorem Range.uniform_density (h : Range N α) (he : ‖e‖ = 1)
    (ht : Kernel N α e T) (hz : 4*(N:ℝ)/((N:ℝ)+α) < z) :
    ∃ m R B : ℝ, 2 < m ∧ Parameters.IsAdmissible ⟨N,α,m,z⟩ ∧ 1 ≤ R ∧ 1 ≤ B ∧
      ∀ {v s}, actual N α v s → p v ≤ m → q v = z →
        rad α v s ≤ R ∧ ‖density v s‖ ≤ B := by
  obtain ⟨m,d,t,h2,hb,hd,hd2,hg,hc,htK⟩ := h.band hz
  let A := (2+z)*budget N α m z
  let R := capPower ((N:ℝ)-α) (edgeCoeff N α e * A)
  let S := (∫ y, (K0 N α y)^t ∂coreMeasure N R) + A
  let g := z-m-(m-d)
  let L := capPower g S
  have hg0 : 0 < g := sub_pos.mpr hg
  have hR : 1 ≤ R := capPower_one (sub_pos.mpr h.lt) _
  have hL : 1 ≤ L := capPower_one hg0 _
  have hmz : m < z := hb.q_gt_p
  have hz0 : 0 < z := hb.q_pos
  refine ⟨m,R,L^z,h2,hb,hR,Real.one_le_rpow hL hz0.le,?_⟩
  intro v s hs hp hq
  have hv := h.valid hs.1
  have hk := hs.cost_bound h hb hp hq
  have hM : localLq (p v) (phys N α v s) ≤ A :=
    (massLp_le (hs.ground h) hv.p_gt.le).trans hk
  have hr : rad α v s ≤ R :=
    capPower_bound (sub_pos.mpr h.lt) le_rfl (hs.rad_pos h).le
      ((hs.radius_power h he ht).trans (mul_le_mul_of_nonneg_left hM (h.edgeCoeff_pos e).le))
  have hh : localLq (q v) (phys N α v s) ≤ A :=
    (le_add_of_nonneg_left (massL2_nonneg _)).trans hk
  have hgain : g ≤ q v - p v - (p v - d) := by rw [hq]; unfold g; linarith
  have hp0 := hs.shape.peak_pos hv
  have hpL : peak v s ≤ L :=
    capPower_bound hg0 hgain hp0.le
      ((hs.peak_power h hd (hd2.trans hv.p_gt) (by rwa [hq]) htK hr).trans
        (add_le_add le_rfl hh))
  exact ⟨hr,(hs.shape.density_max hv).trans
    ((Real.rpow_le_rpow hp0.le hpL hv.p_pos.le).trans
      (Real.rpow_le_rpow_of_exponent_le hL (hp.trans hmz.le)))⟩

def stretch (α : ℝ) (v : P) (s : Y) :=
  (rad α v s ^ α) ^ (Transfer031.ν (p v) (q v) - 1)⁻¹

theorem Valid.exp_lower (hv : Valid v) (hq : q v < 4) :
    (4-q v)/(q v) ≤ Transfer031.ν (p v) (q v) - 1 := by
  have hp := sub_pos.mpr hv.q_gt
  have he : Transfer031.ν (p v) (q v) - 1 = (2*p v - q v)/(q v-p v) := by
    unfold Transfer031.ν
    field_simp
    ring
  rw [he]
  exact (div_le_div_of_nonneg_left (sub_nonneg.mpr hq.le) hp
    (sub_le_self _ hv.p_pos.le)).trans
      (div_le_div_of_nonneg_right (by linarith [hv.p_gt]) hp.le)

theorem actual.stretch_pos (hs : actual N α v s) (h : Range N α) :
    0 < stretch α v s :=
  Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hs.rad_pos h) _) _

theorem actual.stretch_eq (hs : actual N α v s) (h : Range N α) (hq : q v < 4) :
    stretch α v s ^ (Transfer031.ν (p v) (q v) - 1) = rad α v s ^ α := by
  have hv := h.valid hs.1
  have hp := (div_pos (sub_pos.mpr hq) hv.q_pos).trans_le (hv.exp_lower hq)
  exact Real.rpow_inv_rpow (Real.rpow_nonneg (hs.rad_pos h).le _) hp.ne'

theorem actual.inv_power (hs : actual N α v s) (h : Range N α) (he : ‖e‖ = 1)
    (ht : Kernel N α e T) (hq : q v < 4) {B : ℝ} (hb : ‖density v s‖ ≤ B) :
    (stretch α v s)⁻¹ ^ (Transfer031.ν (p v) (q v) - 1) ≤ ‖T‖ * B := by
  rw [Real.inv_rpow (hs.stretch_pos h).le, hs.stretch_eq h hq,← one_div,
    div_le_iff₀' (Real.rpow_pos_of_pos (hs.rad_pos h) _)]
  refine (hs.density_edge h he ht).trans (mul_le_mul_of_nonneg_left ?_
    (Real.rpow_nonneg (hs.rad_pos h).le _))
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸
    (T (density v s)).norm_coe_le_norm (atI 1)).trans
      ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))))

theorem Range.uniform_states (h : Range N α) (he : ‖e‖ = 1)
    (ht : Kernel N α e T) (hz : 4*(N:ℝ)/((N:ℝ)+α) < z) (hz4 : z < 4) :
    ∃ m C : ℝ, 2 < m ∧ Parameters.IsAdmissible ⟨N,α,m,z⟩ ∧ 1 ≤ C ∧
      ∀ {v s}, actual N α v s → p v ≤ m → q v = z →
        Transfer031.State T (p v) (q v) C (stretch α v s) (density v s) := by
  obtain ⟨m,R,B,h2,hb,_,hB,hbound⟩ := h.uniform_density he ht hz
  let δ := (4-z)/z
  let J := capPower δ (‖T‖*B)
  let K := capPower δ (R^α)
  let C := max B (max J K)
  have hC : 1 ≤ C := hB.trans (le_max_left _ _)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hz4) hb.q_pos
  refine ⟨m,C,h2,hb,hC,?_⟩
  intro v s hs hp hq
  obtain ⟨hr,hy⟩ := hbound hs hp hq
  have hv := h.valid hs.1
  have hq4 : q v < 4 := hq.symm ▸ hz4
  have hg : δ ≤ Transfer031.ν (p v) (q v)-1 := by
    unfold δ
    rw [← hq]
    exact hv.exp_lower hq4
  have hc := hs.stretch_pos h
  have hi : (stretch α v s)⁻¹ ≤ J :=
    capPower_bound hδ hg (inv_nonneg.mpr hc.le) (hs.inv_power h he ht hq4 hy)
  have hu : stretch α v s ≤ K := capPower_bound hδ hg hc.le
    ((hs.stretch_eq h hq4).le.trans (Real.rpow_le_rpow (hs.rad_pos h).le hr h.pos.le))
  refine ⟨?_,hu.trans ((le_max_right J K).trans (le_max_right B _)),
    hy.trans (le_max_left _ _),?_,hs.shape.density_anti hv,?_,?_⟩
  · rw [one_div]
    exact inv_le_of_inv_le₀ hc (hi.trans ((le_max_left J K).trans (le_max_right B _)))
  · rw [hv.rho_id]
    exact hs.shape.density_floor hv
  · rw [hv.rho_id]
    exact hs.shape.density_tip v
  · intro r
    rw [hs.stretch_eq h hq4]
    exact hs.density_eq h he ht r
end Control057
end
end

section
open MeasureTheory Filter Topology Set Metric TfcTf000
open TfcTf000.BoundaryScalar
open scoped ENNReal
noncomputable section
namespace Control057

variable {N : ℕ} {α : ℝ} {v : P} {s : Y} {x z : ℝ} {a : Parameters}

theorem actual.state_injective {t : Y} (hs : actual N α v s) (ht : actual N α v t)
    (h : Range N α) (hq : q v < 4)
    (hc : stretch α v s = stretch α v t) (hd : density v s = density v t) :
    s = t := by
  have hv := h.valid hs.1
  refine Prod.ext ?_ ?_
  · ext r
    exact mul_left_cancel₀ hv.ρ_pos.ne' (congrArg (fun f : E => f r) hd)
  · have hr : rad α v s ^ α = rad α v t ^ α := by
      rw [← hs.stretch_eq h hq,← ht.stretch_eq h hq,hc]
    rw [hv.rad_power h.pos hs.shape.pos,hv.rad_power h.pos ht.shape.pos,
      div_left_inj₀ hv.ρ_pos.ne'] at hr
    exact mul_right_cancel₀ hv.b_pos.ne' hr

theorem Range.actual_pair (h : Range N α) (hd : v ∈ D N α) {u w : Profile N}
    (hu : IsGroundState (par N α v) u) (hw : IsGroundState (par N α v) w)
    (hne : ¬ ∃ a : Space N, ∀ᵐ y ∂volume, u y = w (y-a)) :
    ∃ s t : Y, actual N α v s ∧ actual N α v t ∧ s ≠ t := by
  obtain ⟨b,s,hs,he⟩ := h.represent hd u (target_of_ground hu)
  obtain ⟨c,t,ht,hf⟩ := h.represent hd w (target_of_ground hw)
  refine ⟨s,t,hs,ht,?_⟩
  rintro rfl
  apply hne
  refine ⟨b-c,?_⟩
  have ht' := (measurePreserving_sub_right volume b).quasiMeasurePreserving
  filter_upwards [ht'.ae he,ht'.ae hf] with y hy hz
  change u (y-b+b) = phys N α v s (y-b) at hy
  change w (y-b+c) = phys N α v s (y-b) at hz
  rw [sub_add_cancel] at hy
  rw [show y-(b-c)=y-b+c by abel,hy,hz]

theorem Range.make_states (h : Range N α) {e : Space N} {T : E →L[ℝ] E}
    (he : ‖e‖ = 1) (ht : Kernel N α e T) (hk : IsCompactOperator T)
    (hz : 4*(N:ℝ)/((N:ℝ)+α) < z) (hz4 : z < 4) :
    Transfer031.Occupied N α z := by
  obtain ⟨m,C,h2,_,hC,hstate⟩ := h.uniform_states he ht hz hz4
  refine ⟨e,T,m-2,C,he,?_,hk,sub_pos.mpr h2,hC,?_⟩
  · intro f r
    rw [ht]
    simp_rw [atI_norm]
    rfl
  intro x hx hxm u w hu hw hne
  have hx0 := two_pos.trans hx
  have hq : 2*(N:ℝ)*x/((N:ℝ)+α) < z := hu.isAdmissible.2.2.2.2
  have hd := shape_D h hx hq
  let v := shapePar x z
  have hpx : p v = x := shape_p hx0 z
  have hqz : q v = z := shape_q hx0 z
  have hp : p v ≤ m := by rw [hpx]; linarith
  have hu' : IsGroundState (par N α v) u := by
    change IsGroundState ⟨N,α,p v,q v⟩ u
    rw [hpx,hqz]
    exact hu
  have hw' : IsGroundState (par N α v) w := by
    change IsGroundState ⟨N,α,p v,q v⟩ w
    rw [hpx,hqz]
    exact hw
  obtain ⟨s,t,hs,ht',hne'⟩ := h.actual_pair hd hu' hw' hne
  have hs' := hstate hs hp hqz
  have ht'' := hstate ht' hp hqz
  refine ⟨stretch α v s,stretch α v t,density v s,density v t,?_,?_,?_⟩
  · rw [← hpx,← hqz]
    exact hs'
  · rw [← hpx,← hqz]
    exact ht''
  · exact fun hst => hne' (hs.state_injective ht' h (hqz.trans_lt hz4) hst.1 hst.2)

end Control057

namespace Transfer031

theorem occupied_data {N : ℕ} {α q : ℝ} (hN : 2 ≤ N) (hα : 0 < α)
    (ha : α < min 2 (N:ℝ)) (hq : 4*(N:ℝ)/((N:ℝ)+α) < q) (hq' : q < 4) :
    Occupied N α q := by
  have h : Control057.Range N α := ⟨by omega,hα,(lt_min_iff.mp ha).2⟩
  let : NeZero N := ⟨by omega⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  obtain ⟨T,ht,hk⟩ := h.kernel he
  exact h.make_states he ht hk hq hq'
end Transfer031
end
end

end Tf031Proof
