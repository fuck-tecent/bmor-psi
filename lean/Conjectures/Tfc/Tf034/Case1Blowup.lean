import Conjectures.Tfc.Tf031.Rigidity

namespace Tf034Case1

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
open Tf031Proof.Transfer031 Tf031Proof.Transfer031.Scalar
noncomputable section

variable {q₀ C x v : ℝ} {P Q X : ℕ → ℝ}

structure JointRegime (q₀ : ℝ) (P Q : ℕ → ℝ) : Prop where
  low : 2 < q₀
  high : q₀ < 4
  gt : ∀ i, 2 < P i
  lt : ∀ i, P i < Q i
  qlt : ∀ i, Q i < 4
  limP : Tendsto P atTop (𝓝 2)
  limQ : Tendsto Q atTop (𝓝 q₀)

namespace JointRegime
variable (h : JointRegime q₀ P Q)
include h

theorem positive (i : ℕ) : 0 < P i := two_pos.trans (h.gt i)
theorem qpos (i : ℕ) : 0 < Q i := (h.positive i).trans (h.lt i)
theorem qgt (i : ℕ) : 2 < Q i := (h.gt i).trans (h.lt i)
theorem q0pos : 0 < q₀ := two_pos.trans h.low
theorem apos : 0 < excess 2 q₀ := a_pos two_pos h.low
theorem alt : excess 2 q₀ < 1 := a_lt le_rfl h.high
theorem ngt : 1 < ν 2 q₀ := n_gt le_rfl h.low h.high
theorem npos : 0 < ν 2 q₀ := zero_lt_one.trans h.ngt

theorem a_lim : Tendsto (fun i => excess (P i) (Q i)) atTop (𝓝 (excess 2 q₀)) :=
  (h.limQ.div h.limP two_ne_zero).sub_const 1

theorem n_lim : Tendsto (fun i => ν (P i) (Q i)) atTop (𝓝 (ν 2 q₀)) :=
  h.limP.div (h.limQ.sub h.limP) (sub_pos.mpr h.low).ne'

theorem neg_lim : Tendsto (fun i => 2 / P i - 1) atTop (𝓝 0) := by
  simpa only [div_self (two_ne_zero : (2 : ℝ) ≠ 0), sub_self] using!
    ((tendsto_const_nhds (x := (2 : ℝ))).div h.limP two_ne_zero).sub_const 1

theorem shift_lim : Tendsto (fun i => (Q i - 2) / P i) atTop (𝓝 ((q₀ - 2) / 2)) :=
  (h.limQ.sub_const 2).div h.limP two_ne_zero

theorem pivot_lim : Tendsto (fun i => pivot (P i) (Q i)) atTop (𝓝 0) := by
  have hD := mul_pos two_pos (sub_pos.mpr h.low)
  simpa only [sub_self, mul_zero, zero_div] using!
    ((h.limQ.mul (h.limP.sub_const 2)).div ((h.limQ.sub h.limP).const_mul 2) hD.ne')

theorem rho_lim : Tendsto (fun i => ρ (P i) (Q i)) atTop (𝓝 0) := by
  have hD := sub_pos.mpr h.low
  have hd := div_pos two_pos hD
  simpa only [Real.zero_rpow hd.ne'] using!
    h.pivot_lim.rpow (h.limP.div (h.limQ.sub_const 2) hD.ne') (Or.inr hd)

theorem rho_neg_lim : Tendsto (fun i => (ρ (P i) (Q i)) ^ (2 / P i - 1)) atTop (𝓝 1) := by
  have ht := Real.continuous_mul_log.continuousAt.tendsto.comp h.pivot_lim
  have ht' : Tendsto (fun i => pivot (P i) (Q i) * Real.log (pivot (P i) (Q i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using ht
  have hden := h.limQ.mul (h.limQ.sub_const 2)
  have hden0 : 0 < q₀ * (q₀ - 2) := mul_pos h.q0pos (sub_pos.mpr h.low)
  have he := (ht'.mul ((h.limQ.sub h.limP).const_mul (-2))).div hden hden0.ne'
  have he' := he.rexp
  rw [zero_mul, zero_div, Real.exp_zero] at he'
  apply he'.congr'
  filter_upwards with i
  have hp := h.positive i
  have hq := h.qpos i
  have hq' := sub_pos.mpr (h.lt i)
  have hq2 := sub_pos.mpr (h.qgt i)
  have hp2 := sub_pos.mpr (h.gt i)
  have hz : 0 < pivot (P i) (Q i) := by unfold pivot; positivity
  change _ = (pivot (P i) (Q i) ^ (P i / (Q i - 2))) ^ (2 / P i - 1)
  rw [← Real.rpow_mul hz.le, Real.rpow_def_of_pos hz]
  congr 1
  simp only [Pi.div_apply]
  unfold pivot
  field_simp
  ring

theorem low_lim (hC : 1 ≤ C) (hx : ∀ i, ρ (P i) (Q i) ≤ X i) (hxc : ∀ i, X i ≤ C) :
    Tendsto (fun i => X i ^ (2 / P i - 1)) atTop (𝓝 1) := by
  have hcp := zero_lt_one.trans_le hC
  have hl := (tendsto_const_nhds (x := C)).rpow h.neg_lim (Or.inl hcp.ne')
  rw [Real.rpow_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl h.rho_neg_lim
  · intro i
    exact Real.rpow_le_rpow_of_nonpos ((r_pos (h.gt i) (h.lt i)).trans_le (hx i))
      (hxc i) (sub_nonpos.mpr ((div_le_one (h.positive i)).mpr (h.gt i).le))
  · intro i
    exact Real.rpow_le_rpow_of_nonpos (r_pos (h.gt i) (h.lt i))
      (hx i) (sub_nonpos.mpr ((div_le_one (h.positive i)).mpr (h.gt i).le))

theorem occupied_lim (hC : 1 ≤ C) (hx : ∀ i, ρ (P i) (Q i) ≤ X i) (hxc : ∀ i, X i ≤ C)
    (hV : Tendsto (fun i => H (P i) (Q i) (X i) - 1) atTop (𝓝 v)) :
    0 ≤ v ∧ Tendsto X atTop (𝓝 (v ^ (ν 2 q₀))) := by
  have hp := hV.add_const 1
  have hl := h.low_lim hC hx hxc
  have he : Tendsto (fun i => (X i) ^ (excess (P i) (Q i))) atTop (𝓝 v) := by
    simpa only [H, excess, sub_add_cancel, add_sub_cancel_left, add_sub_cancel_right] using hp.sub hl
  refine ⟨ge_of_tendsto' he (fun i => Real.rpow_nonneg
    ((r_pos (h.gt i) (h.lt i)).trans_le (hx i)).le _), ?_⟩
  apply (he.rpow h.n_lim (Or.inr h.npos)).congr'
  filter_upwards with i
  rw [n_inv (h.positive i), Real.rpow_rpow_inv
    ((r_pos (h.gt i) (h.lt i)).trans_le (hx i)).le (a_pos (h.positive i) (h.lt i)).ne']

theorem recip_lim (hx : ∀ i, ρ (P i) (Q i) ≤ X i) (ht : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun i => recip (P i) (Q i) (X i)) atTop (𝓝 ((ν 2 q₀) * x ^ (1 - excess 2 q₀))) := by
  have hxp (i : ℕ) := (r_pos (h.gt i) (h.lt i)).trans_le (hx i)
  have h0 := ge_of_tendsto' ht (fun i => (hxp i).le)
  have hs := sub_pos.mpr h.alt
  have hnum := ht.rpow (tendsto_const_nhds.sub h.a_lim) (Or.inr hs)
  rcases eq_or_lt_of_le h0 with hz | hz
  · subst x
    rw [Real.zero_rpow hs.ne', mul_zero]
    rw [Real.zero_rpow hs.ne'] at hnum
    have hD := mul_pos h.apos (sub_pos.mpr ((div_lt_one h.q0pos).mpr h.low))
    have hden := h.a_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div h.limQ h.q0pos.ne'))
    have hup := hnum.div hden hD.ne'
    rw [zero_div] at hup
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    · intro i
      exact div_nonneg (Real.rpow_nonneg (hxp i).le _) (slope_pos (h.gt i) (h.lt i) (hx i)).le
    · intro i
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (hxp i).le _)
        (mul_pos (a_pos (h.positive i) (h.lt i))
          (sub_pos.mpr ((div_lt_one (h.qpos i)).mpr (h.qgt i))))
        (slope_ge (h.gt i) (h.lt i) (hx i))
  · have hw : Tendsto (fun i => width (P i)) atTop (𝓝 0) := by
      simpa only [width, neg_sub, neg_zero] using h.neg_lim.neg
    have hk := hw.div (ht.rpow h.shift_lim (Or.inl hz.ne')) (Real.rpow_pos_of_pos hz _).ne'
    rw [zero_div] at hk
    have hden := h.a_lim.sub hk
    rw [sub_zero] at hden
    rw [n_inv two_pos, inv_mul_eq_div]
    exact hnum.div hden h.apos.ne'

theorem sub {j : ℕ → ℕ} (hj : StrictMono j) : JointRegime q₀ (P ∘ j) (Q ∘ j) :=
  ⟨h.low, h.high, fun i => h.gt (j i), fun i => h.lt (j i), fun i => h.qlt (j i),
    h.limP.comp hj.tendsto_atTop, h.limQ.comp hj.tendsto_atTop⟩

end JointRegime

end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
open Tf031Proof.Transfer031 Tf031Proof.Transfer031.Scalar
noncomputable section

variable {T : E →L[ℝ] E} {C c d q₀ l : ℝ} {P Q A B L : ℕ → ℝ} {X Y Z : ℕ → E}
  {x y u v : E}

theorem joint_amp_lim (hp : JointRegime q₀ P Q) (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c)) :
    Tendsto (fun i => amp (Q i) (P i) (A i)) atTop (𝓝 (amp q₀ 2 c)) :=
  hA.rpow (hp.n_lim.sub_const 1) (Or.inl hc.ne')

theorem joint_residual_lim (hp : JointRegime q₀ P Q) (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c))
    (hY : Tendsto Y atTop (𝓝 u)) :
    Tendsto (fun i => residual (Q i) (P i) (A i) (Y i)) atTop (𝓝 (residual q₀ 2 c u)) :=
  ((joint_amp_lim hp hc hA).smul hY).sub_const 1

theorem joint_from_field (hp : JointRegime q₀ P Q) (hC : 1 ≤ C)
    (hs : ∀ i, State T (P i) (Q i) C (A i) (X i))
    (hV : Tendsto (fun i => residual (Q i) (P i) (A i) (T (X i))) atTop (𝓝 v)) :
    (∀ r, 0 ≤ v r) ∧ Tendsto X atTop (𝓝 (curvePow (ν 2 q₀) hp.npos v)) := by
  have hv (i : ℕ) (r : Segment) := (hs i).res r
  constructor
  · intro r
    have ht : Tendsto (fun i => H (P i) (Q i) (X i r) - 1) atTop (𝓝 (v r)) := by
      simp_rw [hv]
      exact eval_fix hV r
    exact (hp.occupied_lim hC (fun i => (hs i).min r) (fun i => (hs i).bound' r) ht).1
  · apply uniform_test
    intro j hj R r hr
    have ht : Tendsto (fun i => H (P (j i)) (Q (j i)) (X (j i) (R i)) - 1) atTop (𝓝 (v r)) := by
      simp_rw [hv]
      exact eval_moving (hV.comp hj.tendsto_atTop) hr
    exact ((hp.sub hj).occupied_lim hC (fun i => (hs (j i)).min (R i))
      (fun i => (hs (j i)).bound' (R i)) ht).2

theorem joint_raw_of_limits (hp : JointRegime q₀ P Q) (hC : 1 ≤ C)
    (hs : ∀ i, State T (P i) (Q i) C (A i) (X i))
    (ha : Tendsto A atTop (𝓝 c)) (hx : Tendsto X atTop (𝓝 x)) : RawLimit T q₀ c x := by
  have hc := (one_div_pos.mpr (zero_lt_one.trans_le hC)).trans_le
    (ge_of_tendsto' ha (fun i => (hs i).lo))
  have hv := joint_residual_lim hp hc ha (T.continuous.continuousAt.tendsto.comp hx)
  obtain ⟨hn, he⟩ := joint_from_field hp hC hs hv
  refine ⟨hc, ?_, ?_, hn, ?_⟩
  · intro r s hrs
    exact le_of_tendsto_of_tendsto' (eval_fix hx s) (eval_fix hx r) (fun i => (hs i).anti hrs)
  · exact tendsto_nhds_unique (eval_fix hx edge)
      (hp.rho_lim.congr' (Eventually.of_forall fun i => (hs i).tip.symm))
  · intro r
    exact congrArg (fun z : E => z r) (tendsto_nhds_unique hx he)

theorem joint_extract_raw (hp : JointRegime q₀ P Q) (hC : 1 ≤ C) (hT : IsCompactOperator T)
    (hs : ∀ i, State T (P i) (Q i) C (A i) (X i)) :
    ∃ (j : ℕ → ℕ) (c : ℝ) (x : E), StrictMono j ∧ Tendsto (A ∘ j) atTop (𝓝 c) ∧
      Tendsto (X ∘ j) atTop (𝓝 x) ∧ RawLimit T q₀ c x := by
  obtain ⟨j, c, hj, hc, ha⟩ := compact_scalar (A := A)
    (fun i => ⟨(hs i).lo, (hs i).hi⟩)
  have hc' := (one_div_pos.mpr (zero_lt_one.trans_le hC)).trans_le hc.1
  obtain ⟨k, u, hk, hu⟩ := extract_input (X := X ∘ j) hT (zero_lt_one.trans_le hC)
    (fun i => (hs (j i)).bound)
  have hp' := hp.sub (hj.comp hk)
  have ha' : Tendsto (A ∘ (j ∘ k)) atTop (𝓝 c) := ha.comp hk.tendsto_atTop
  have hs' : ∀ i, State T ((P ∘ (j ∘ k)) i) ((Q ∘ (j ∘ k)) i) C
      ((A ∘ (j ∘ k)) i) ((X ∘ (j ∘ k)) i) :=
    fun i => hs (j (k i))
  have hv := joint_residual_lim hp' hc' ha' hu
  have hx := (joint_from_field hp' hC hs' hv).2
  exact ⟨_, _, _, hj.comp hk, ha', hx, joint_raw_of_limits hp' hC hs' ha' hx⟩

theorem joint_lin_lim (hp : JointRegime q₀ P Q) (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c))
    (hL : Tendsto L atTop (𝓝 l)) (hZ : Tendsto (fun i => T (Z i)) atTop (𝓝 u))
    (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun i => lin (Q i) (P i) (A i) (L i) (T (Z i)) (T (Y i))) atTop
      (𝓝 (lin q₀ 2 c l u (T y))) :=
  ((joint_amp_lim hp hc hA).smul hZ).add (hL.smul (T.continuous.continuousAt.tendsto.comp hY))

theorem joint_linearized (hp : JointRegime q₀ P Q) (hX : Tendsto X atTop (𝓝 x))
    (hY : Tendsto Y atTop (𝓝 x)) (hmin : ∀ i r, ρ (P i) (Q i) ≤ X i r ∧ ρ (P i) (Q i) ≤ Y i r)
    (hD : ∀ i, Delta T (P i) (Q i) (A i) (L i) (X i) (Y i) (Z i))
    (hV : Tendsto (fun i => lin (Q i) (P i) (A i) (L i) (T (Z i)) (T (Y i))) atTop (𝓝 v)) :
    Tendsto Z atTop (𝓝 (second q₀ hp.alt x v)) := by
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

theorem joint_tangent_limit (hp : JointRegime q₀ P Q) (hX : Tendsto X atTop (𝓝 x))
    (hY : Tendsto Y atTop (𝓝 x)) (hmin : ∀ i r, ρ (P i) (Q i) ≤ X i r ∧ ρ (P i) (Q i) ≤ Y i r)
    (hD : ∀ i, Delta T (P i) (Q i) (A i) (L i) (X i) (Y i) (Z i))
    (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c))
    (hL : Tendsto L atTop (𝓝 l)) (hZ : Tendsto Z atTop (𝓝 u)) :
    Tangent T q₀ c l x u := by
  have hV := joint_lin_lim hp hc hA hL (T.continuous.continuousAt.tendsto.comp hZ) hY
  have hlim := joint_linearized hp hX hY hmin hD hV
  constructor
  · exact tendsto_nhds_unique (hZ.norm.add hL.abs)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hD i).norm.symm))
  · exact tendsto_nhds_unique (eval_fix hV edge)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hD i).tip.symm))
  · intro r
    exact congrArg (fun z : E => z r) (tendsto_nhds_unique hZ hlim)

theorem joint_extract_tangent (hT : IsCompactOperator T) (hp : JointRegime q₀ P Q)
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 x))
    (hmin : ∀ i r, ρ (P i) (Q i) ≤ X i r ∧ ρ (P i) (Q i) ≤ Y i r)
    (hD : ∀ i, Delta T (P i) (Q i) (A i) (L i) (X i) (Y i) (Z i))
    (hc : 0 < c) (hA : Tendsto A atTop (𝓝 c)) :
    ∃ l u, Tangent T q₀ c l x u := by
  have hbound (i : ℕ) : ‖Z i‖ ≤ 1 := by
    linarith only [(hD i).norm, abs_nonneg (L i)]
  have hl (i : ℕ) : L i ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp (by linarith only [(hD i).norm, norm_nonneg (Z i)])
  obtain ⟨j, l, hj, _, hl'⟩ := compact_scalar hl
  obtain ⟨k, u, hk, hu⟩ := extract_input (X := Z ∘ j) hT zero_lt_one (fun i => hbound (j i))
  let s := j ∘ k
  have hs : StrictMono s := hj.comp hk
  have hp' := hp.sub hs
  have ha' := hA.comp hs.tendsto_atTop
  have hl'' : Tendsto (L ∘ s) atTop (𝓝 l) := hl'.comp hk.tendsto_atTop
  have hx' := hX.comp hs.tendsto_atTop
  have hy' := hY.comp hs.tendsto_atTop
  have hv := joint_lin_lim (Z := Z ∘ s) hp' hc ha' hl'' hu hy'
  have hz := joint_linearized hp' hx' hy' (fun i => hmin (s i)) (fun i => hD (s i)) hv
  exact ⟨l, _, joint_tangent_limit hp' hx' hy' (fun i => hmin (s i))
    (fun i => hD (s i)) hc ha' hl'' hz⟩

theorem no_joint_regime (hp : JointRegime q₀ P Q) (hC : 1 ≤ C) (hT : IsCompactOperator T)
    (hpr : profiles_unique T (ν 2 q₀)) (hjac : jacobi_unique T (ν 2 q₀))
    (hx : ∀ i, State T (P i) (Q i) C (A i) (X i))
    (hy : ∀ i, State T (P i) (Q i) C (B i) (Y i))
    (hne : ∀ i, ¬ (A i = B i ∧ X i = Y i)) : False := by
  obtain ⟨j, c, x, hj, hA, hX, hX'⟩ := joint_extract_raw hp hC hT hx
  obtain ⟨k, d, y, hk, _, hY, hY'⟩ := joint_extract_raw (A := B ∘ j) (X := Y ∘ j)
    (hp.sub hj) hC hT (fun i => hy (j i))
  obtain ⟨rfl, rfl⟩ := raw_unique hpr hp.npos hX' hY'
  let s := j ∘ k
  have hs : StrictMono s := hj.comp hk
  have hp' := hp.sub hs
  choose L Z hD using fun i => delta_build (hp.gt (s i)) (hp.lt (s i))
    (hp.qlt (s i)) hC (hx (s i)) (hy (s i)) (hne (s i))
  obtain ⟨_, _, ht⟩ := joint_extract_tangent (A := A ∘ s) hT hp' (hX.comp hk.tendsto_atTop) hY
    (fun i r => ⟨(hx (s i)).min r, (hy (s i)).min r⟩) hD hX'.pos (hA.comp hk.tendsto_atTop)
  exact ht.forbid hp.ngt hjac hX'

end
end

section
open MeasureTheory Set Filter Function Topology Real TfcTf000
open Tf031Proof.Transfer031 Tf031Proof.Transfer031.Scalar
noncomputable section

theorem joint_state_unique
    {T : Tf031Proof.Transfer031.E →L[ℝ] Tf031Proof.Transfer031.E} {q₀ C : ℝ}
    (hq : 2 < q₀) (hq' : q₀ < 4) (hC : 1 ≤ C) (hk : IsCompactOperator T)
    (hpr : Tf031Proof.Transfer031.profiles_unique T (Tf031Proof.Transfer031.ν 2 q₀))
    (hjac : Tf031Proof.Transfer031.jacobi_unique T (Tf031Proof.Transfer031.ν 2 q₀)) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ p q : ℝ, 2 < p → p < 2 + τ → |q - q₀| < τ →
      ∀ (c d : ℝ) (x y : Tf031Proof.Transfer031.E),
        Tf031Proof.Transfer031.State T p q C c x →
        Tf031Proof.Transfer031.State T p q C d y → c = d ∧ x = y := by
  by_contra hn
  let δ := min ((q₀ - 2) / 2) ((4 - q₀) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ (q₀ - 2) / 2 := min_le_left _ _
  have hδ2 : δ ≤ (4 - q₀) / 2 := min_le_right _ _
  have h (i : ℕ) :
      ∃ p q : ℝ, 2 < p ∧ p < 2 + δ / ((i : ℝ) + 1) ∧ |q - q₀| < δ / ((i : ℝ) + 1) ∧
        ∃ (c d : ℝ) (x y : E), State T p q C c x ∧ State T p q C d y ∧ ¬ (c = d ∧ x = y) := by
    by_contra hno
    apply hn
    refine ⟨δ / ((i : ℝ) + 1), by positivity, ?_⟩
    intro p q hp hp' hqq c d x y hx hy
    by_contra hne
    exact hno ⟨p, q, hp, hp', hqq, c, d, x, y, hx, hy, hne⟩
  choose P Q hP hPr hQr A B X Y hx hy hne using h
  have hstep (i : ℕ) : δ / ((i : ℝ) + 1) ≤ δ :=
    div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hPQ (i : ℕ) : P i < Q i := by
    have h1 := hPr i
    have h2 := (abs_lt.mp (hQr i)).1
    have h3 := hstep i
    linarith
  have hQ4 (i : ℕ) : Q i < 4 := by
    have h2 := (abs_lt.mp (hQr i)).2
    have h3 := hstep i
    linarith
  have hzero : Tendsto (fun i : ℕ => δ / ((i : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  have hlimP : Tendsto P atTop (𝓝 2) := by
    have hr := hzero.const_add (2 : ℝ)
    rw [add_zero] at hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun i => (hP i).le) (fun i => (hPr i).le)
  have hlimQ : Tendsto Q atTop (𝓝 q₀) := by
    have hlo := (tendsto_const_nhds (x := q₀)).sub hzero
    have hhi := hzero.const_add q₀
    rw [sub_zero] at hlo
    rw [add_zero] at hhi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
      (fun i => by linarith [(abs_lt.mp (hQr i)).1])
      (fun i => by linarith [(abs_lt.mp (hQr i)).2])
  exact no_joint_regime ⟨hq, hq', hP, hPQ, hQ4, hlimP, hlimQ⟩ hC hk hpr hjac hx hy hne

end
end

end Tf034Case1
