import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part062ModCyc
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part068ProBetti
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part075Rect
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part076Words
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part085Lyndon
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part086FormalHeight
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part088Spanning
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part095Systems
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Curves.Integrals.Affine
section

/-!
# Affine covariance

Apply `z ↦ c z + d` in tandem with forgetting some punctures.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Tangent Analytic Series

def poleAffine {k : Type*} [Field k] (c : kˣ) (d : k) (x : Endpoint k) : Endpoint k :=
  (c * x.1 + d, c * x.2)

namespace Tangent

variable {α β : Type} {p : α ↪ ℂ} {q : β ↪ ℂ} {j : β → α} {c : ℂˣ} {d : ℂ}
  (h : ∀ i, q i = c * p (j i) + d)

include h

theorem affine_mem {z} (hz : z ∈ poleDomain p) :
    (c : ℂ) * z + d ∈ poleDomain q := by
  rw [mem_poleDomain] at hz ⊢
  intro i
  rw [h]
  exact fun he => hz _ (mul_left_cancel₀ c.ne_zero (add_right_cancel he))

def affineMap (h : ∀ i, q i = c * p (j i) + d) :
    C(poleDomain p, poleDomain q) where
  toFun z := ⟨c * (z:ℂ) + d, affine_mem h z.prop⟩
  continuous_toFun := by fun_prop

theorem hol_affineMap (z) : HolAt (affineMap h) z :=
  regAt_subtype.mpr ((regAt_const.mul regAt_subtype_val).add regAt_const)

theorem poleForm_affine (i) :
    OneForm.pull _ (hol_affineMap h) (poleForm q i) = poleForm p (j i) := by
  apply OneForm.ext; intro f z hf
  rw [OneForm.pull_eval _ _ _ hf, poleForm_eval _ _ hf,
    poleForm_eval _ _ ((hol_affineMap h _).comp hf)]
  let g (z) := (f z : ℂ)
  change deriv (fun z => c * g z + d) z / (c * g z + d - q i) = _
  have dg : DifferentiableAt ℂ g z :=
    (regAt_subtype_val.comp hf).analyticAt.differentiableAt
  rw [h, add_sub_add_right_eq_sub, ← mul_sub, deriv_add_const, deriv_const_mul _ dg,
    mul_div_mul_left _ _ c.ne_zero]

theorem affine_slit {x z} (hz : z ∈ slit p x) :
    (c : ℂ) * z + d ∈ slit q (c * x + d) := by
  intro i hi
  have hi' : x ≠ p (j i) := fun he => hi (by rw [he, h])
  rw [h, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ c.ne_zero]
  exact hz _ hi'

theorem affine_scaled (x z) :
    scaled q (c * x + d) (c * z + d) = relabel j (scaled p x z) := by
  rw [scaled, scaled, relabel_letters]
  congr 1
  funext i
  simp [h, c.ne_zero, ← mul_sub, mul_div_mul_left _ _ c.ne_zero]

theorem affine_residue (x) :
    residue q (c * x + d) = relabel j (residue p x) := affine_scaled h x x

variable [Finite α] [Finite β]

theorem affine_poleHolonomy {x y : poleDomain p} (γ : πpath x y) (b : Bound) :
    poleHolonomy q b (γ.map (affineMap h)) = relabel j (poleHolonomy p b γ) := by
  unfold poleHolonomy
  rw [holonomy_map _ _ _ _ (hol_affineMap h)]
  simp_rw [poleForm_affine h]
  refine Series.ext fun l hl => ?_
  rw [holonomy_apply _ _ hl, relabel_apply, holonomy_apply _ _ (by simpa),
    List.map_map]
  rfl

theorem affine_gauge {x z} (hz : z ∈ slit p x) :
    gauge q (c * x + d) (c * z + d) = relabel j (gauge p x z) := by
  let A z := relabel j (scaled p x z)
  have h₁ : IsLogGauge (slit p x) x A (fun z => relabel j (gauge p x z)) :=
    { analytic l := by simp_rw [relabel_apply]; exact analytic_gauge p x _
      center := by simp
      eqn z hz hn := by
        simpa [A] using ((gauge_spec p x).eqn z hz hn).relabel j }
  have h₂ : IsLogGauge (slit p x) x A
      (fun z => gauge q (c * x + d) (c * z + d)) := by
    constructor
    · exact fun l z hz =>
        (analytic_gauge q _ l _ (affine_slit h hz)).comp
          (f := fun z => c * z + d)
          ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    · simp
    · intro z hz hn
      have he : (c : ℂ) * z + d ≠ c * x + d := by simp [c.ne_zero, hn]
      have ds : HasDerivAt (fun z => c * z + d) (c : ℂ) z := by
        simpa using ((hasDerivAt_id' z).const_mul (c:ℂ)).add_const d
      have g := ((gauge_spec q _).eqn _ (affine_slit h hz) he).comp
        (a := fun z => c * z + d) ds
      rw [add_sub_add_right_eq_sub, ← mul_sub, mul_inv, smul_smul, mul_inv_cancel_left₀ c.ne_zero,
        affine_scaled h, affine_scaled h] at g
      exact g
  exact h₂.unique (isOpen_slit p x) (connected_slit p x).isConnected.isPreconnected
    (mem_slit p x) (fun _ _ => by simp [A]) h₁ hz

theorem affine_frame {x z} (hz : z ∈ slit p x) (w) :
    frame q (c * x + d) (c * z + d) w = relabel j (frame p x z w) := by
  simp [frame, affine_gauge h hz, affine_residue h]

end Tangent

section
variable {α β : Type} [Finite α] [Finite β] {p : α ↪ ℂ} {q : β ↪ ℂ}
  {x y : Endpoint ℂ}

theorem IsTraverse.affine {V} (hv : IsTraverse p x y V)
    (j : β → α) (c : ℂˣ) (d : ℂ) (h : ∀ i, q i = c * p (j i) + d) :
    IsTraverse q (poleAffine c d x) (poleAffine c d y) (relabel j V) := by
  let f {x} (a : Anchor p x) : Anchor q (poleAffine c d x) :=
    ⟨affineMap h a.z, a.w, affine_slit h a.slit_mem, by
      rcases a.log_eq with hx|he
      · left; exact affine_mem h hx
      · right
        change c * (a.z:ℂ) + d - (c * x.1 + d) = Complex.exp a.w * ((c:ℂ) * x.2)
        rw [add_sub_add_right_eq_sub, ← mul_sub, he]
        ring⟩
  have hf {x} (a : Anchor p x) : (f a).hol = relabel j a.hol :=
    affine_frame h a.slit_mem _
  obtain ⟨a, b, γ, e⟩ := hv
  refine ⟨f a, f b, γ.map (affineMap h), ?_⟩
  rw [hf, hf, affine_poleHolonomy, ← map_mul, ← map_mul, e]

theorem PathRat.affine_mem {n v} (hv : v ∈ PathRat p x y n)
    (j : β → α) (c : ℂˣ) (d : ℂ) (h : ∀ i, q i = c * p (j i) + d) :
    relabel j v ∈ PathRat q (poleAffine c d x) (poleAffine c d y) n := by
  refine PathRat.induction (P := fun v => relabel j v ∈ PathRat q (poleAffine c d x) (poleAffine c d y) n) ?_ ?_ ?_ ?_ hv
  · intro V hV
    rw [← trunc_relabel]
    exact (hV.affine j c d h).mem _
  · simp
  · intro _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro r _ ha; rw [map_rat_smul]; exact Submodule.smul_mem _ _ ha

theorem PathRat.relabel_mem {n v} (hv : v ∈ PathRat p x y n)
    (j : β → α) (h : ∀ i, q i = p (j i)) :
    relabel j v ∈ PathRat q x y n := by
  simpa [poleAffine] using PathRat.affine_mem (q := q) hv j 1 0 (by simp [h])

end

end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.Curves.Integrals.Straight
section

/-!
# The straight path

Assume no pole on the open segment from 0 to 1. The two frames (`forward`
and `backward`) are solutions normalized at the respective ends 0 and 1;
their transition `straight` is computed in the middle. We give the
log-poly expansion to order zero, in particular the regularized
coefficients and limits when defined.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Tangent

open Set Series Topology Filter

variable {α : Type} (p : α ↪ ℂ)

/-- The interior of the straight path is clear of poles. -/
def Clear : Prop := ∀ t : ℝ, t ∈ Ioo 0 1 → (t : ℂ) ∈ poleDomain p

section

variable {p} (hp : Clear p) {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht

theorem Clear.slit (x : ℝ) (hx : x ∈ Icc 0 1) :
    (t : ℂ) ∈ Tangent.slit p x := by
  apply slit_of_segment
  intro i hi
  rw [segment_eq_image]
  rintro ⟨u, hu, e⟩
  have hu' : 0 < u := hu.1.lt_of_ne (by rintro rfl; exact hi (by simpa using e))
  have hs : (1-u)*x+u*t ∈ Ioo 0 1 :=
    ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2) hx.1) (mul_pos hu' ht.1), by
      nlinarith [hx.2, hu.2, mul_pos hu' (sub_pos.mpr ht.2)]⟩
  exact hp _ hs ⟨i, by simpa [Complex.real_smul] using e.symm⟩

theorem Clear.slit_zero : (t : ℂ) ∈ Tangent.slit p 0 := by
  simpa using hp.slit ht 0 (by simp)
theorem Clear.slit_one : (t : ℂ) ∈ Tangent.slit p 1 := by
  simpa using hp.slit ht 1 (by simp)

end

variable [Finite α]

def forward (t : ℝ) : Words ℂ α :=
  frame p 0 t (Real.log t)

def backward (t : ℝ) : Words ℂ α :=
  frame p 1 t (Real.log (1-t))

def straight : Words ℂ α :=
  Ring.inverse (backward p (1/2)) * forward p (1/2)

variable {p} (hp : Clear p)

section
variable {t : ℝ} (ht : t ∈ Ioo 0 1)
include hp ht

theorem traverse_forward :
    IsTraverse p (0, 1) (t, 1) (forward p t) :=
  IsTraverse.anchor (.ofLog p (0, 1) _ (Real.log t) (hp.slit_zero ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log ht.1])) rfl

theorem traverse_backward :
    IsTraverse p (1, -1) (t, 1) (backward p t) :=
  IsTraverse.anchor (.ofLog p (1, -1) _ (Real.log (1-t)) (hp.slit_one ht) (by
    simp [← Complex.ofReal_exp, Real.exp_log (sub_pos.mpr ht.2)])) rfl

theorem forward_deriv :
    HasCoeffDerivAt (forward p) (Tangent.coeff p t * forward p t) t := by
  have h0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  unfold forward
  simpa using deriv_frame p 0 (z := Complex.ofReal) (w := fun t => Real.log t)
    (hp.slit_zero ht) h0 ((hasDerivAt_id' t).ofReal_comp)
    (by simpa using (Real.hasDerivAt_log ht.1.ne').ofReal_comp)

theorem backward_deriv :
    HasCoeffDerivAt (backward p) (Tangent.coeff p t * backward p t) t := by
  have h1 : (t : ℂ) ≠ 1 := by exact_mod_cast ht.2.ne
  have hl := ((hasDerivAt_id' t).const_sub 1).log (sub_ne_zero.mpr ht.2.ne')
  unfold backward
  simpa using deriv_frame p 1 (z := Complex.ofReal) (w := fun t => Real.log (1-t))
    (hp.slit_one ht) h1 ((hasDerivAt_id' t).ofReal_comp)
    (by convert hl.ofReal_comp using 1; push_cast; rw [neg_div, ← div_neg, neg_sub])

theorem forward_deriv_cons (i l) :
    HasDerivAt (fun t => forward p t (i::l)) (forward p t l / (t - p i : ℂ)) t := by
  have h := forward_deriv hp ht (i::l)
  rw [Tangent.coeff, letters_mul _ _ _ _ (by simp)] at h
  simpa [div_eq_inv_mul] using h

theorem forward_letter (i) (h : p i = 0) :
    forward p t [i] = Real.log t := by
  rw [forward, frame_letter p 0 (hp.slit_zero ht), ite_eq_left h.symm]

end

private theorem half_mem : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num

include hp

theorem traverse_straight :
    IsTraverse p (0, 1) (1, -1) (straight p) :=
  (traverse_backward hp half_mem).inverse.mul (traverse_forward hp half_mem)

theorem shuffle_straight : IsShuffle (straight p) :=
  (traverse_straight hp).shuffle

theorem connection {t : ℝ} (ht : t ∈ Ioo 0 1) :
    forward p t = backward p t * straight p := by
  refine ode_unique (g := fun t => backward p t * straight p)
    isOpen_Ioo isPreconnected_Ioo half_mem ?_ (fun t => Tangent.coeff p t)
    (fun _ _ => by simp) (fun t ht => forward_deriv hp ht) ?_ ht
  · rw [straight, ← mul_assoc, Ring.mul_inverse_cancel _ (traverse_backward hp half_mem).unit, one_mul]
  · intro t ht
    rw [← mul_assoc]
    exact (backward_deriv hp ht).mul_const _

theorem straight_letter (i) (hi : p i = 0 ∨ p i = 1) :
    straight p [i] = 0 := by
  have eq := congrArg (fun v : Words ℂ α => v [i]) (connection hp half_mem)
  simp only [Series.mul_singleton, (traverse_straight hp).aug,
    (traverse_backward hp half_mem).aug, mul_one, one_mul] at eq
  have he : forward p (1/2) [i] = backward p (1/2) [i] := by
    rw [forward, backward, frame_letter p 0 (hp.slit_zero half_mem),
      frame_letter p 1 (hp.slit_one half_mem)]
    rw [show (1 - 1/2 : ℝ) = 1/2 by norm_num,
      Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 1/2)]
    rcases hi with h|h <;> rw [h] <;> norm_num
  rw [he] at eq
  exact (add_eq_right.mp eq.symm)

theorem half_symm (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    relabel j (forward p (1/2)) = backward p (1/2) ∧
    relabel j (backward p (1/2)) = forward p (1/2) := by
  have ha : ∀ i, p i = ((-1 : ℂˣ) : ℂ) * p (j i) + 1 := by
    intro i; rw [h i]; simp [sub_eq_add_neg, add_comm]
  constructor
  · rw [forward, backward, ← affine_frame ha (hp.slit_zero half_mem)]
    norm_num
  · rw [forward, backward, ← affine_frame ha (hp.slit_one half_mem)]
    norm_num

theorem straight_dual (j : α → α) (h : ∀ i, p i = 1 - p (j i)) :
    straight p = antipode (relabel j (straight p)) := by
  obtain ⟨e, f⟩ := half_symm hp j h
  rw [straight, (traverse_backward hp half_mem).shuffle.inverse_eq_antipode,
    map_mul, relabel_antipode, e, f, antipode_mul, antipode_antipode]

omit hp

theorem tendsto_poly_log (P : Polynomial ℂ) :
    Tendsto (fun t : ℝ => P.eval (Real.log t : ℂ) * t) (𝓝[>] 0) (𝓝 0) := by
  have hn (n : ℕ) : Tendsto (fun t : ℝ => (Real.log t : ℂ)^n * t) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h' := (Complex.continuous_ofReal.tendsto _).comp (h.const_mul ((-1)^n))
    rw [mul_zero, Complex.ofReal_zero] at h'
    apply h'.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [Real.exp_log (show 0 < t from ht), ← mul_assoc, ← mul_pow]
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  simpa using tendsto_finsetSum (Finset.range (P.natDegree+1))
    (fun n _ => (hn n).const_mul (P.coeff n))

theorem frame_asymptotic (p : α ↪ ℂ) {x : ℂ} {r : ℝ → ℂ}
    (hr : r 0 = x) (hd : DifferentiableAt ℝ r 0) :
    Tendsto (fun t => frame p x (r t) (Real.log t) -
      exp ((Real.log t : ℂ) • residue p x)) (𝓝[>] 0) (𝓝 0) := by
  let g t := gauge p x (r t)
  let e t := exp ((Real.log t : ℂ) • residue p x)
  let d : Words ℂ α := of (fun l => deriv (fun t => g t l) 0)
  have g0 : g 0 = 1 := by simp [g, hr]
  have hg : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ • (g t - 1)) (𝓝[>] 0) (𝓝 d) := by
    rw [← g0]
    refine Series.tendsto_iff.mpr ?_
    intro l
    have df : DifferentiableAt ℝ (fun t => g t l) 0 :=
      (((analytic_gauge p x l) _ (show r 0 ∈ slit p x by
          rw [hr]; exact mem_slit p x)).differentiableAt.restrictScalars ℝ).comp _ hd
    simpa [Complex.real_smul, d] using df.hasDerivAt.tendsto_slope_zero_right
  have he : Tendsto (fun t : ℝ => (t : ℂ) • e t) (𝓝[>] 0) (𝓝 0) := by
    refine Series.tendsto_iff.mpr (fun l => ?_)
    simpa [e, eval_expPoly_apply, mul_comm] using tendsto_poly_log (expPoly (residue p x) l)
  have hm := hg.mul he
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast (show 0 < t from ht).ne'
  rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ h, sub_mul, one_mul]
  rfl

theorem forward_asymptotic_zero (p : α ↪ ℂ) :
    Tendsto (fun t => forward p t - exp ((Real.log t : ℂ) • residue p 0))
      (𝓝[>] 0) (𝓝 0) :=
  frame_asymptotic p Complex.ofReal_zero (by fun_prop)

include hp

theorem forward_asymptotic_one :
    Tendsto (fun t => forward p t -
      exp ((Real.log (1-t) : ℂ) • residue p 1) * straight p)
      (𝓝[<] 1) (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((show Continuous (fun t : ℝ => 1-t) by fun_prop).tendsto 1
        |>.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr (show t < 1 from ht)

  have h := ((frame_asymptotic (x := 1) (r := fun t => ((1-t:ℝ) : ℂ))
    p (by simp) (by fun_prop)).comp h₁).mul_const (straight p)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  rw [Function.comp_apply, sub_sub_cancel, sub_mul, connection hp ht]
  rfl

theorem forward_reg (l) :
    ∃ P : Polynomial ℂ, P.eval 0 = straight p l ∧
      Tendsto (fun t => forward p t l - P.eval (Real.log (1-t) : ℂ))
        (𝓝[<] 1) (𝓝 0) := by
  let Q := expPoly (residue p 1) * Series.map Polynomial.C (straight p)
  have he (w : ℂ) : (Q l).eval w = (exp (w • residue p 1) * straight p) l := by
    change (Polynomial.evalRingHom w) (Q l) = _
    unfold Q
    rw [← map_apply, map_mul, eval_expPoly, eval_map_C]
  refine ⟨Q l, by simp [he], ?_⟩
  simpa [he] using Series.tendsto_iff.mp (forward_asymptotic_one hp) l

omit hp

omit [Finite α] in
theorem exp_residue_vanish (p : α ↪ ℂ) (x w : ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ x) :
    exp (w • residue p x) l = 0 := by
  classical
  by_cases h : x ∈ poleDomain p
  · rw [residue_eq_zero p x h, smul_zero, exp_zero, Series.one_apply, ite_eq_right]
    rintro rfl
    simp at hi
  · obtain ⟨j, hj⟩ := (not_not.mp h : x ∈ Set.range p)
    rw [residue_eq_X p x j hj.symm, exp, univariate_smul_X_apply, ite_eq_right]
    rintro ⟨he, _⟩
    rw [← he] at hi
    exact hne ((List.mem_replicate.mp hi).2 ▸ hj)

theorem forward_tendsto_zero (p : α ↪ ℂ) (l) (i) (hi : i ∈ l) (hne : p i ≠ 0) :
    Tendsto (fun t => forward p t l) (𝓝[>] 0) (𝓝 0) := by
  simpa only [Series.sub_apply, Series.zero_apply, sub_zero, fun w => exp_residue_vanish p _ w l i hi hne] using
    Series.tendsto_iff.mp (forward_asymptotic_zero p) l

include hp

theorem forward_tendsto_one (i l) (hne : p i ≠ 1) :
    Tendsto (fun t => forward p t (i::l)) (𝓝[<] 1) (𝓝 (straight p (i::l))) := by
  have he (w : ℂ) : (exp (w • residue p 1) * straight p) (i::l) = straight p (i::l) := by
    rw [Series.mul_apply _ _ (by simp), sum_splits_cons]
    rw [Finset.sum_eq_zero (fun _ _ => ?_)]
    · simp [← aug_apply]
    · rw [exp_residue_vanish _ _ _ _ i (by simp) hne, zero_mul]
  have h := Series.tendsto_iff.mp (forward_asymptotic_one hp) (i::l)
  simp only [Series.sub_apply, Series.zero_apply, he] at h
  simpa using h.add_const (straight p (i::l))

end OAI.NumberTheory.Transcendence.Curves.Tangent

namespace OAI.NumberTheory.Transcendence.Curves

variable {k : Type} [Field k]

/-- The letters for the polylogarithms `Li_n ξ`.
In the MZV case `ξ=1`, giving poles zero and one. -/
def liPole (ξ : kˣ) : Bool ↪ k where
  toFun b := if b then (ξ : k)⁻¹ else 0
  inj' := by
    intro a b
    cases a <;> cases b <;> simp
    exact ξ.ne_zero.symm

@[simp] theorem liPole_false (ξ : kˣ) : liPole ξ false = 0 := rfl

@[simp] theorem liPole_true (ξ : kˣ) : liPole ξ true = (ξ : k)⁻¹ := rfl

namespace Tangent

theorem liPole_clear (ξ : ℂˣ) (h : ‖(ξ : ℂ)‖ ≤ 1) : Clear (liPole ξ) := by
  intro t ht
  rw [mem_poleDomain]
  intro b
  cases b
  · rw [liPole_false]
    exact_mod_cast ht.1.ne'
  · rw [liPole_true]
    intro he
    have ht' : ‖(t : ℂ)‖ < 1 := by simpa [abs_of_pos ht.1] using ht.2
    rw [he, norm_inv] at ht'
    have := one_le_inv₀ (norm_pos_iff.mpr ξ.ne_zero)
    exact ht'.not_ge (this.mpr h)

end Tangent
end OAI.NumberTheory.Transcendence.Curves

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Hoffman.KZPath
section

/-!
# The straight path in the thrice punctured line
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open Curves Curves.Tangent

def associator : Words ℂ Bool :=
  straight (liPole 1)

theorem clear_one : Clear (liPole 1) := liPole_clear _ (by simp)

theorem associator_traverse : IsTraverse (liPole 1) (0, 1) (1, -1) associator :=
  traverse_straight clear_one

theorem associator_kz : IsKZ associator := by
  let p := liPole (1 : ℂˣ)
  refine ⟨associator_traverse.shuffle,
    fun b => straight_letter clear_one b (by cases b <;> simp), ?_,
    ?_⟩
  · intro w
    change straight p w = (-1)^_ * straight p _
    have h : ∀ i, p i = 1 - p (!i) := by intro i; cases i <;> simp [p]
    calc
      _ = (Series.antipode (Series.relabel Bool.not (straight p))) w := by rw [← straight_dual clear_one _ h]
      _ = _ := by simp [dual]
  · refine ⟨fun w t => forward p t w,
      (fun ht => (traverse_forward clear_one ht).aug), ?_, ?_, forward_reg clear_one⟩
    · intro b w t ht
      have : p b = if b then 1 else 0 := by cases b <;> simp [p]
      rw [← this]
      exact forward_deriv_cons clear_one ht b w
    · intro w hw
      exact forward_tendsto_zero p w true (by grind) (by simp [p])

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
end

-- OAI.NumberTheory.Transcendence.Shared.DenseNF
section

/-! Can always take dense extensions (e.g., adjoining i). -/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

theorem dense_of_I_mem {K : IntermediateField ℚ ℂ} (h : I ∈ K) : Dense (K : Set ℂ) := by
  have hxy (x y : ℝ) : (x : ℂ) + y * I ∈ closure (K : Set ℂ) := by
    induction x using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp => exact isClosed_closure.preimage (by fun_prop)
    | ih x =>
      induction y using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
      | hp => exact isClosed_closure.preimage (by fun_prop)
      | ih y =>
        simp only [ofReal_ratCast]
        apply subset_closure
        exact K.add_mem (K.algebraMap_mem x) (K.mul_mem (K.algebraMap_mem y) h)
  intro z
  simpa using hxy z.re z.im

open IntermediateField

theorem exists_dense_nf (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Dense (L : Set ℂ) := by
  have : FiniteDimensional ℚ ℚ⟮I⟯ := adjoin.finiteDimensional (by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [I_sq]
    exact isIntegral_one.neg)
  refine ⟨K ⊔ ℚ⟮I⟯, NumberField.of_module_finite ℚ _, le_sup_left, dense_of_I_mem ?_⟩
  exact (le_sup_right (a := K) (b := ℚ⟮I⟯)) (mem_adjoin_simple_self _ _)

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Actor.Series
section

/-!
# Magnus-coordinate operations for the arithmetic Hoffman argument

We work mostly in principal units of the noncommutative series ring on
two letters. This file collects some substitution calculus, and proves
uniqueness and recovery of normalized conjugators.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

open Curves Series Function

abbrev PowS (R : Type) [CommRing R] := Words R Bool
abbrev U (R : Type) [CommRing R] := ↥(principal R Bool .top)

variable {R S : Type} [CommRing R] [CommRing S]

/-- The candidate generators in Betti coordinates. -/
def x (i : Bool) : U R := ⟨1 + X i, by simp⟩

theorem x_val (i : Bool) : (x i : U R).val = 1 + X i := rfl

@[simp] theorem x_letter (i j : Bool) :
    (x i : U R).val [j] = if i = j then 1 else 0 := by
  simp [x_val, Series.one_apply, X_apply, eq_comm]

/-- Substitute series for `x`. -/
def send (a : Bool → U R) : PowS R →ₐ[R] PowS R :=
  subst (fun i => (a i).val - 1) (by simp)

@[simp] theorem aug_send (a : Bool → U R) (f : PowS R) : aug (send a f) = aug f :=
  aug_subst ..

def runU (a : Bool → U R) : U R →* U R :=
  ((send a).toMonoidHom.comp (principal R Bool .top).subtype).codRestrict _ (fun f => by
    change aug (send a f.val) = 1
    simp)

theorem val_runU (a : Bool → U R) (f : U R) :
    (runU a f).val = send a f.val := rfl

@[simp] theorem send_X (a : Bool → U R) (i : Bool) :
    send a (X i) = (a i).val - 1 :=
  subst_X ..

@[simp] theorem runU_x (a : Bool → U R) (i : Bool) : runU a (x i) = a i :=
  Subtype.ext (by simp [val_runU, x_val])

theorem runU_runU (a b : Bool → U R) (f : U R) :
    runU a (runU b f) = runU (fun i => runU a (b i)) f := by
  apply Subtype.ext
  rw [val_runU, val_runU, val_runU, ← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  exact alg_ext_aug (by simp [val_runU]) (by simp)

@[simp] theorem runU_id (f : U R) : runU x f = f :=
  Subtype.ext (DFunLike.congr_fun (f := send x) (g := AlgHom.id R _)
    (alg_ext_aug (by simp [x_val]) (by simp)) f.val)

/-- Map coefficients. -/
def carry (φ : R →+* S) : U R →* U S :=
  ((map φ).toMonoidHom.comp (principal R Bool .top).subtype).codRestrict _ (fun f => by
    change aug (map φ f.val) = 1
    simp)

theorem val_carry (φ : R →+* S) (f : U R) :
    (carry φ f).val = map φ f.val := rfl

theorem carry_inj {φ : R →+* S} (hφ : Injective φ) : Injective (carry φ) :=
  fun _ _ h => Subtype.ext (map_injective hφ (congrArg Subtype.val h))

theorem exists_carry (φ : R →+* S) (hφ : Injective φ) (f : U S)
    (h : ∀ w, f.val w ∈ Set.range φ) :
    ∃ g, carry φ g = f := by
  obtain ⟨g, hg⟩ := (exists_map_iff φ f.val).mpr h
  refine ⟨⟨g, show aug g = 1 from hφ ?_⟩, Subtype.ext hg⟩
  rw [← aug_map, hg, map_one]
  exact f.property

theorem carry_runU (φ : R →+* S) (a : Bool → U R) (f : U R) :
    carry φ (runU a f) = runU (fun i => carry φ (a i)) (carry φ f) := by
  apply Subtype.ext
  simp [val_carry, val_runU, send, map_subst]

@[simp] theorem carry_x (φ : R →+* S) (i : Bool) : carry φ (x i) = x i :=
  Subtype.ext (by simp [val_carry, x_val])

/-- Leading coefficient criterion also at infinite level. -/
theorem bijective_subst_words {R α β : Type*} [CommRing R] [Fintype α] [Finite β]
    (g : α → Words R β) (hg : ∀ i, aug (g i) = 0)
    (h : Bijective (Matrix.of fun j i => g i [j]).mulVec) :
    Bijective (subst g hg) := by
  have hb (n : ℕ) : Bijective (subst (fun i => cut n (g i)) (by simp [cut, hg])) := by
    apply bijective_subst
    intro hn
    have ht (j i) : cut n (g i) [j] = g i [j] := trunc_apply _ _ hn
    simpa only [ht]
  constructor
  · intro f f' he
    refine trunc_ext fun n hn => (hb n).1 ?_
    simpa only [cut, trunc_subst] using congrArg (trunc hn) he
  · intro f
    choose k hk using fun n => (hb n).2 (cut n f)
    have hc (m n : ℕ) (h : Bound.fin m ≤ Bound.fin n) (_ : Bound.fin n ≤ .top) :
        trunc h (k n) = k m := by
      apply (hb m).1
      rw [hk]
      simpa only [cut, trunc_subst, trunc_trunc] using congrArg (trunc h) (hk n)
    refine ⟨ofTrunc (fun n _ => k n), trunc_ext fun n hn => ?_⟩
    rw [trunc_subst, trunc_ofTrunc _ hc]
    exact hk n

def Leading (a : Bool → U R) (t : R) : Prop :=
  ∀ i j, (a i).val [j] = if i = j then t else 0

namespace Leading

variable {a : Bool → U R} {t : R} (h : Leading a t)
include h

theorem run (f : U R) (j : Bool) :
    (runU a f).val [j] = t * f.val [j] := by
  rw [val_runU, send, subst_single]
  simp [h _, Series.one_apply]

theorem bijective (ht : IsUnit t) : Bijective (runU a) := by
  have hb : Bijective (send a) := by
    apply bijective_subst_words
    convert (ht.smul_bijective (β := Bool → R)) using 1
    ext v j
    simp [Matrix.mulVec, dotProduct, h _, Series.one_apply]
  constructor
  · intro f g he
    exact Subtype.ext (hb.1 (congrArg Subtype.val he))
  · intro f
    obtain ⟨g, hg⟩ := hb.2 f.val
    refine ⟨⟨g, show aug g = 1 from ?_⟩, Subtype.ext hg⟩
    rw [←aug_send a, hg]
    exact f.property

end Leading

/-! ## Coordinate projections -/

def mask (i j : Bool) : U R := if j = i then x j else 1

def axis (i : Bool) : U R →* U R := runU (mask i)

@[simp] theorem axis_x (i j : Bool) :
    axis i (x j : U R) = if j = i then x j else 1 :=
  runU_x _ _

theorem carry_axis (φ : R →+* S) (i : Bool) (f : U R) :
    carry φ (axis i f) = axis i (carry φ f) := by
  simp [axis, carry_runU, mask, apply_ite]
  rfl

theorem axis_val (i : Bool) (f : U R) (w : List Bool) :
    (axis i f).val w = if ∀ j ∈ w, j = i then f.val w else 0 := by
  have hm (v : List Bool) :
      (v.map (fun j => (mask i j : U R).val - 1)).prod =
        if ∀ j ∈ v, j = i then W v else 0 := by
    induction v with
    | nil => simp
    | cons j v ih =>
      rw [List.map_cons, List.prod_cons, ih]
      by_cases e : j = i
      · simp [mask, e, x_val, W_cons, mul_ite]
      · simp [mask, e]
  rw [axis, val_runU, send, subst_apply, Finset.sum_eq_single (⟨w, le_rfl⟩ : Word Bool w.length)]
  · rw [hm]
    dsimp only
    split <;> simp [W_apply]
  · intro v _ h
    have : v.val ≠ w := fun e => h (by exact BWord.ext e)
    rw [hm]
    split <;> simp [W_apply, this]
  · simp

@[simp] theorem axis_replicate (i : Bool) (f : U R) (n : ℕ) :
    (axis i f).val (List.replicate n i) = f.val (List.replicate n i) := by
  simp [axis_val]

theorem axis_eq (i : Bool) (f g : U R)
    (h : ∀ n, f.val (List.replicate n i) = g.val (List.replicate n i)) :
    axis i f = axis i g := by
  refine Subtype.ext (Series.ext fun w _ => ?_)
  rw [axis_val, axis_val]
  split
  · rename_i e; rw [List.eq_replicate_of_mem e, h]
  · rfl

@[simp] theorem axis_twice (i : Bool) (f : U R) :
    axis i (axis i f) = axis i f :=
  axis_eq _ _ _ (by simp)

theorem axis_other {i j : Bool} (h : i ≠ j) (f : U R) :
    axis i (axis j f) = 1 := by
  rw [← map_one (axis i)]
  refine axis_eq _ _ _ ?_
  rintro (_|n)
  · exact (aug_principal (axis j f)).trans (aug_principal (1 : U R)).symm
  · rw [axis_val, ite_eq_right (fun e => h (e i (by simp)))]
    simp [List.replicate_succ, Series.one_apply]

/-- Algebra conjugation. -/
def ad (d : U R) : PowS R →ₐ[R] PowS R :=
  (MulSemiringAction.toAlgEquiv R (PowS R) (ConjAct.toConjAct
    ((principal R Bool .top).subtype.toHomUnits d))).toAlgHom

theorem ad_apply (d : U R) (a : PowS R) :
    ad d a = d.val * a * (d⁻¹).val :=
  rfl

@[simp] theorem aug_ad (d : U R) (a : PowS R) :
    aug (ad d a) = aug a := by
  rw [ad_apply, map_mul, map_mul, aug_principal, aug_principal]
  simp

theorem runU_conj (d : U R) (a : Bool → U R) (f : U R) :
    runU (fun i => d * a i * d⁻¹) f = d * runU a f * d⁻¹ := by
  apply Subtype.ext
  rw [val_runU]
  change send _ _ = ((ad d).comp (send a)) f.val
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · intro i
    rw [send_X, AlgHom.comp_apply, send_X, map_sub, map_one, ad_apply]
    rfl
  · simp

/-- An intertwiner of two substitutions on `x i` works on the whole axis. -/
theorem intertwine_axis (a b : Bool → U R) (i : Bool) (d : U R)
    (h : d * a i = b i * d)
    (f : U R) (hf : axis i f = f) :
    d * runU a f = runU b f * d := by
  rw [← mul_inv_eq_iff_eq_mul, ← runU_conj, ←hf, axis, runU_runU, runU_runU]
  congr 2
  funext j
  unfold mask
  split
  · subst j; simp [h]
  · simp

theorem commute_axis (i : Bool) (f g : U R)
    (hf : axis i f = f) (hg : axis i g = g) : f * g = g * f := by
  have e : x i * f = f * x i := by
    simpa using intertwine_axis x x i (x i) rfl f hf
  simpa using intertwine_axis x x i f e.symm g hg

/-- Diagonal substitution = substitute the diagonal projection of each series. -/
def dia (a : Bool → U R) : Bool → U R :=
  fun i => axis i (a i)

theorem Leading.dia {a : Bool → U R} {t : R} (h : Leading a t) : Leading (dia a) t := by
  intro i j
  rw [Arithmetic.dia, axis_val, h]
  by_cases e : i = j <;> simp [e]

/-- A normalized pair of conjugators putting both series into single-letter form.
Normalization: the pure-letter coefficients of one conjugator are those of
the other, and both have augmentation 1 (already enforced by the type). -/
structure Solution (b a : Bool → U R) : Prop where
  inter (i : Bool) : b i * dia a i = a i * b i
  norm (i j k : Bool) : axis i (b j) = axis i (b k)

namespace Solution

variable {b a : Bool → U R}

theorem of_inter (e : Bool → U R)
    (hint : ∀ i, b i * e i = a i * b i)
    (he : ∀ i, axis i (e i) = e i) (i : Bool) :
    dia a i = e i := by
  have h := congrArg (axis i) (hint i)
  rw [map_mul, map_mul, he,
    commute_axis i _ _ (axis_twice ..) (he i)] at h
  exact (mul_right_cancel h).symm

variable (h : Solution b a)
include h

theorem proj_other {i j : Bool} (hne : i ≠ j) : axis i (a j) = 1 := by
  have e := congrArg (axis i) (h.inter j)
  rw [map_mul, map_mul, dia, axis_other hne, mul_one] at e
  exact (mul_eq_right.mp e.symm)

theorem axis_run (i : Bool) (f : U R) :
    axis i (runU a f) = runU (dia a) (axis i f) := by
  rw [axis, runU_runU, runU_runU]
  congr 2
  funext j
  change axis i (a j) = runU _ (mask i j)
  by_cases e : i = j
  · simp [mask, e, dia]
  · simp [h.proj_other e, mask, Ne.symm e]

theorem axis_inter (i : Bool) (f : U R) (hf : axis i f = f) :
    b i * runU (dia a) f = runU a f * b i :=
  intertwine_axis _ _ _ _ (h.inter i) _ hf

theorem dia_comp (z : Bool → U R) (i : Bool) :
    dia (fun j => runU a (z j)) i = runU (dia a) (dia z i) :=
  h.axis_run i _

theorem comp {b' a' : Bool → U R} (h' : Solution b' a') :
    Solution (fun i => runU a (b' i) * b i) (fun i => runU a (a' i)) where
  norm i j k := by
    rw [map_mul, map_mul, h.norm i j k, h.axis_run, h.axis_run, h'.norm i j k]
  inter i := by
    rw [mul_assoc, h.dia_comp, h.axis_inter i (dia a' i) (axis_twice ..),
      ← mul_assoc, ← map_mul, h'.inter, map_mul, mul_assoc]

theorem of_carry {φ : S →+* R} (hφ : Injective φ)
    {b' a' : Bool → U S}
    (hb : ∀ i, carry φ (b' i) = b i)
    (ha : ∀ i, carry φ (a' i) = a i) :
    Solution b' a' where
  norm i j k := carry_inj hφ (by rw [carry_axis, carry_axis, hb, hb, h.norm i j k])
  inter i := carry_inj hφ (by rw [map_mul, map_mul, dia, carry_axis, hb, ha]; exact h.inter i)

omit h in
theorem one : Solution (fun _ => 1) (x (R := R)) where
  norm _ _ _ := rfl
  inter i := by simp [dia]

private def reduced (b : Bool → U R) (i : Bool) : U R :=
  b i * (axis i (b i))⁻¹

omit h in
private theorem reduced_rep (i : Bool) (n : ℕ) :
    (reduced b i).val (List.replicate n i) = (1 : PowS R) (List.replicate n i) := by
  rw [←axis_replicate, reduced, map_mul, map_inv, axis_twice, mul_inv_cancel]
  rfl

private theorem reduced_inter (i : Bool) :
    (reduced b i).val * (dia a i).val = (a i).val * (reduced b i).val := by
  have hcomm := commute_axis i (axis i (b i))⁻¹ (dia a i) (by simp) (axis_twice ..)
  exact congrArg Subtype.val (show reduced b i * dia a i = _ by
    rw [reduced, mul_assoc, hcomm, ←mul_assoc, h.inter, mul_assoc])

private theorem restore (i : Bool) :
    reduced b i * axis i (reduced b (!i)) = b i := by
  simp [reduced, axis_other (show i ≠ (!i) by simp), h.norm i (!i) i]

theorem unique {b' : Bool → U R} (h' : Solution b' a)
    (hu : ∀ i, IsUnit ((dia a i).val [i])) : b = b' := by
  have e (i : Bool) : reduced b i = reduced b' i :=
    Subtype.ext (Series.ext fun w _ =>
      intertwine_unique (h.reduced_inter i) (h'.reduced_inter i)
        (by simp) (hu i) w (by simp) (by intros; rw [reduced_rep, reduced_rep]))
  funext i
  rw [← h.restore i, ← h'.restore i, e, e]

theorem recover {T : Type*} [SetLike T R] [SubringClass T R] (M : T)
    (ha : ∀ i w, (a i).val w ∈ M)
    (hu : ∀ i, ∃ z ∈ M, (dia a i).val [i] * z = 1)
    (i : Bool) (w) : (b i).val w ∈ M := by
  have ax (j : Bool) (f : U R) (hf : ∀ l, f.val l ∈ M) (l) : (axis j f).val l ∈ M := by
    rw [axis_val]
    split
    · exact hf _
    · exact zero_mem _
  have hred (j l) : (reduced b j).val l ∈ M :=
    recover_ring M (h.reduced_inter j) (by simp) (ha j) (ax j _ (ha j)) (hu j)
      l (by simp) (by
        intros; rw [reduced_rep, Series.one_apply]; split
        · exact one_mem _
        · exact zero_mem _)
  rw [←h.restore i]
  exact mul_mem_coeff M (hred i) (ax _ _ (hred (!i))) w

theorem descend {φ : S →+* R} (hφ : Injective φ)
    {a' : Bool → U S}
    (ha : ∀ i, carry φ (a' i) = a i)
    (hu : ∀ i, IsUnit ((dia a' i).val [i])) :
    ∃ b', Solution b' a' ∧ ∀ i, carry φ (b' i) = b i := by
  have hb (j : Bool) : ∃ g, carry φ g = b j := by
    apply exists_carry φ hφ
    refine h.recover φ.range ?_ ?_ j
    · intro i w
      rw [←ha, val_carry, map_apply]
      exact ⟨_, rfl⟩
    · intro i
      obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (hu i)
      refine ⟨φ z, ⟨_, rfl⟩, ?_⟩
      rw [dia, ←ha, ←carry_axis, val_carry, map_apply, ←map_mul]
      rw [dia] at hz
      rw [hz, map_one]
  choose b' hb' using hb
  exact ⟨_, h.of_carry hφ hb' ha, hb'⟩

end Solution

section

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_runU (a : Bool → U R) : Continuous (runU a) := by
  apply continuous_induced_rng.mpr
  exact continuous_subst continuous_subtype_val continuous_const (by simp)

theorem continuous_axis (i : Bool) : Continuous (axis i (R := R)) :=
  continuous_runU _

variable [T2Space R] [CompactSpace R]

/-- Normalized solutions over compact rings vary continuously. -/
theorem solution_continuous {X : Type*} [TopologicalSpace X]
    {a b : X → Bool → U R} (h : ∀ s, Solution (b s) (a s))
    (hu : ∀ s i, IsUnit ((dia (a s) i).val [i]))
    (hc : Continuous a) : Continuous b := by
  let G : Set (X × (Bool → U R)) := {p | Solution p.2 (a p.1)}
  have hd : IsClosed G := by
    have e : G =
        (⋂ i, {p | p.2 i * dia (a p.1) i = a p.1 i * p.2 i}) ∩
        (⋂ i, ⋂ j, ⋂ k, {p | axis i (p.2 j) = axis i (p.2 k)}) := by
      ext p
      simp only [G, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun w => ⟨w.inter, w.norm⟩, fun w => ⟨w.1, w.2⟩⟩
    rw [e]
    unfold dia
    exact IsClosed.inter
      (isClosed_iInter fun i => isClosed_eq (((continuous_apply i).comp continuous_snd).mul
        ((continuous_axis i).comp ((continuous_apply i).comp (hc.comp continuous_fst)))) (by fun_prop))
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_eq ((continuous_axis i).comp ((continuous_apply j).comp continuous_snd))
          ((continuous_axis i).comp ((continuous_apply k).comp continuous_snd)))
  rw [continuous_iff_isClosed]
  intro s hs
  have e : b ⁻¹' s = Prod.fst '' (G ∩ Prod.snd ⁻¹' s) := by
    ext t
    refine ⟨fun ht => ⟨(t, b t), ⟨h t, ht⟩, rfl⟩, ?_⟩
    rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    change b t ∈ s
    rw [(h t).unique ht (hu t)]
    exact hy
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (hd.inter (hs.preimage continuous_snd))

end

theorem Solution.uncomp {b a b' z : Bool → U R} {t : R} (h : Solution b a)
    (h' : Solution b' (fun i => runU a (z i)))
    (hl : Leading a t) (ht : IsUnit t) :
    ∃ d, Solution d z ∧ ∀ i, b' i = runU a (d i) * b i := by
  choose d hd using fun i => (hl.bijective ht).2 (b' i * (b i)⁻¹)
  have e (i) : b' i = runU a (d i) * b i := by rw [hd, inv_mul_cancel_right]
  refine ⟨d, ⟨?_, ?_⟩, e⟩
  · intro i
    apply (hl.bijective ht).1
    apply mul_right_cancel (b := b i)
    rw [map_mul, map_mul, mul_assoc, ← h.axis_inter i (dia z i) (axis_twice ..),
      ← mul_assoc, ←e, mul_assoc (runU a (z i)), ←e, ← h.dia_comp]
    exact h'.inter i
  · intro i j k
    apply (hl.dia.bijective ht).1
    rw [← h.axis_run, ← h.axis_run, hd, hd]
    rw [map_mul, map_mul, map_inv, map_inv, h'.norm i j k, h.norm i j k]

theorem letter_mul (f g : U R) (j : Bool) :
    (f*g).val [j] = f.val [j] + g.val [j] := by
  rw [Submonoid.coe_mul, mul_single_letter]
  simp [add_comm]

theorem letter_inter {b y z : U R} (h : b * z = y * b) (j : Bool) :
    y.val [j] = z.val [j] := by
  have e := congrArg (fun v : U R => v.val [j]) h
  rw [letter_mul, letter_mul, add_comm] at e
  exact add_right_cancel e.symm

theorem carry_dia (φ : R →+* S) (a : Bool → U R) (i : Bool) :
    carry φ (dia a i) = dia (fun j => carry φ (a j)) i :=
  carry_axis ..

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Actor.Transfer
section

/-!
# Specializing the loop periods

We work with a incomplete specialization of complex numbers (via its graph).
Under a specialization of all the loop periods coming from a Betti
substitution, we show the torsor calculations are themselves integral
(over the Betti coefficient ring).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

open Curves Series Function

/-- Graph of a incomplete specialization. -/
structure Graph where
  edge : ℂ → ℂ → Prop
  rat (q : ℚ) : edge q q
  add {a a' b b'} : edge a a' → edge b b' → edge (a+b) (a'+b')
  mul {a a' b b'} : edge a a' → edge b b' → edge (a*b) (a'*b')
  eq_zero {b} : edge 0 b → b = 0

namespace Graph

variable (g : Graph) {a a' b b' : ℂ}

theorem zero : g.edge 0 0 := by simpa using g.rat 0
theorem one : g.edge 1 1 := by simpa using g.rat 1

theorem int (z : ℤ) : g.edge z z := by simpa using g.rat z

theorem neg (h : g.edge a a') : g.edge (-a) (-a') := by
  simpa using g.mul (g.rat (-1)) h

theorem uniq (h : g.edge a a') (k : g.edge a b') : a' = b' :=
  sub_eq_zero.mp (g.eq_zero (by
    rw [sub_eq_add_neg]; simpa using g.add h (g.neg k)))

theorem sum {ι : Type*} (s : Finset ι) {v w : ι → ℂ}
    (h : ∀ i, g.edge (v i) (w i)) : g.edge (∑ i ∈ s, v i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using g.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact g.add (h i) ih

theorem pow (h : g.edge a a') (n : ℕ) : g.edge (a^n) (a'^n) := by
  induction n with
  | zero => simpa using g.one
  | succ n ih => rw [pow_succ, pow_succ]; exact g.mul ih h

open MvPolynomial in
theorem mv {ι : Type*} {v w : ι → ℂ}
    (h : ∀ i, g.edge (v i) (w i)) (p : MvPolynomial ι ℚ) :
    g.edge (aeval v p) (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C q => simpa using g.rat q
  | add _ _ ih jh => simpa using g.add ih jh
  | mul_X _ i ih => simpa using g.mul ih (h i)

open MvPolynomial in
theorem exists_of_rel {ι : Type*} {v w : ι → ℂ}
    (h : ∀ p : MvPolynomial ι ℚ, aeval v p = 0 → aeval w p = 0) :
    ∃ g : Graph, ∀ i, g.edge (v i) (w i) := by
  refine ⟨⟨fun a b => ∃ p : MvPolynomial ι ℚ, aeval v p = a ∧ aeval w p = b,
    ?_, ?_, ?_, ?_⟩, fun i => ⟨MvPolynomial.X i, by simp⟩⟩
  · exact fun q => ⟨MvPolynomial.C q, by simp⟩
  · rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p+q, by simp⟩
  · rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩
    exact ⟨p*q, by simp⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h p hp

/-- Close under fractions with nonzero specialized denominator. -/
def frac : Graph where
  edge x y := ∃ a b, g.edge a b ∧ b ≠ 0 ∧ g.edge (a*x) (b*y)
  rat q := ⟨1, 1, g.one, one_ne_zero, by simpa using g.rat q⟩
  eq_zero := by
    rintro y ⟨a, b, _, hb, h⟩
    rw [mul_zero] at h
    exact (mul_eq_zero.mp (g.eq_zero h)).resolve_left hb
  mul := by
    rintro x y z w ⟨a, b, h, hb, h'⟩ ⟨c, d, k, hd, k'⟩
    refine ⟨_, _, g.mul h k, mul_ne_zero hb hd, ?_⟩
    convert g.mul h' k' using 1 <;> ring
  add := by
    rintro x y z w ⟨a, b, h, hb, h'⟩ ⟨c, d, k, hd, k'⟩
    refine ⟨_, _, g.mul h k, mul_ne_zero hb hd, ?_⟩
    convert g.add (g.mul h' k) (g.mul h k') using 1 <;> ring

theorem to_frac (h : g.edge a b) : g.frac.edge a b :=
  ⟨1, 1, g.one, one_ne_zero, by simpa⟩

theorem inv_frac (h : g.edge a b) (ha : a ≠ 0) (hb : b ≠ 0) :
    g.frac.edge a⁻¹ b⁻¹ :=
  ⟨a, b, h, hb, by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]; exact g.one⟩

open scoped ComplexConjugate

def starGraph : Graph where
  edge x y := conj x = y
  rat _ := by simp
  add h k := by simp [h, k]
  mul h k := by simp [h, k]
  eq_zero h := by simpa using h.symm

/-- Conjugate then specialize. -/
def preStar : Graph where
  edge x y := g.edge (conj x) y
  rat q := by simpa using g.rat q
  add h k := by simpa using g.add h k
  mul h k := by simpa using g.mul h k
  eq_zero h := g.eq_zero (by simpa using h)

def Conjugates : Prop := ∀ a, g.edge a (conj a)

open Filter in
/-- Eventual part of a sequence of graphs. -/
def eventual (G : ℕ → Graph) : Graph where
  edge x y := ∀ᶠ n in atTop, (G n).edge x y
  rat q := Eventually.of_forall fun n => (G n).rat q
  add h k := (h.and k).mono fun n e => (G n).add e.1 e.2
  mul h k := (h.and k).mono fun n e => (G n).mul e.1 e.2
  eq_zero h := let ⟨n, e⟩ := h.exists; (G n).eq_zero e

/-- Two series specializing one to the other. -/
def Twin (F H : U ℂ) : Prop := ∀ w, g.edge (F.val w) (H.val w)

namespace Twin

variable {g} {F F' H H' : U ℂ}

theorem uniq (h : g.Twin F F') (k : g.Twin F H') : F' = H' :=
  Subtype.ext (Series.ext fun w _ => g.uniq (h w) (k w))

theorem mul (h : g.Twin F F') (k : g.Twin H H') : g.Twin (F*H) (F'*H') := by
  intro w
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Series.mul_apply _ _ (by simp), Series.mul_apply _ _ (by simp)]
  exact g.sum _ fun _ => g.mul (h _) (k _)

theorem proj (h : g.Twin F F') (i : Bool) : g.Twin (axis i F) (axis i F') := by
  intro w
  rw [axis_val, axis_val]
  split
  · exact h _
  · exact g.zero

end Twin

/-- Subring of pairs. -/
def pairs : Subring (ℂ × ℂ) := {
  carrier := {p | g.edge p.1 p.2}
  zero_mem' := g.zero
  one_mem' := g.one
  , add_mem' := g.add
  mul_mem' := g.mul
  neg_mem' := g.neg }

def first : g.pairs →+* ℂ :=
  (RingHom.fst ℂ ℂ).comp g.pairs.subtype

def second : g.pairs →+* ℂ :=
  (RingHom.snd ℂ ℂ).comp g.pairs.subtype

theorem first_injective : Injective g.first := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨x, y⟩, h⟩ (e : x = 0)
  subst x
  exact Subtype.ext (Prod.ext rfl (g.eq_zero h))

theorem mem_first (h : g.edge a b) : a ∈ g.first.range :=
  ⟨⟨(a, b), h⟩, rfl⟩

theorem twin_of_carry (f : U g.pairs) :
    g.Twin (carry g.first f) (carry g.second f) := by
  intro w
  rw [val_carry, val_carry, map_apply, map_apply]
  exact (f.val w).property

theorem Twin.inv {g : Graph} {F F' : U ℂ} (h : g.Twin F F') : g.Twin F⁻¹ F'⁻¹ := by
  obtain ⟨f, rfl⟩ := exists_carry g.first g.first_injective F (fun w => g.mem_first (h w))
  rw [h.uniq (g.twin_of_carry f), ← map_inv, ← map_inv]
  exact g.twin_of_carry _

/-- A normalized solution also specializes under a specialization of
the original series (assuming leading terms invertible in the graph). -/
theorem specialize {z y y' : Bool → U ℂ} (h : Solution z y)
    (hy : ∀ i, g.Twin (y i) (y' i))
    (hu : ∀ i, ∃ w w', g.edge w w' ∧ (dia y i).val [i] * w = 1) :
    ∃ z', Solution z' y' ∧ ∀ i, g.Twin (z i) (z' i) := by
  have ex (j) : ∃ f, g.Twin (z j) f := by
    obtain ⟨f, e⟩ := exists_carry g.first g.first_injective (z j) (h.recover g.first.range
      (fun i w => g.mem_first (hy i w))
      (fun i => let ⟨_, _, a, b⟩ := hu i; ⟨_, g.mem_first a, b⟩) j)
    rw [← e]
    exact ⟨_, g.twin_of_carry f⟩
  choose z' hz using ex
  refine ⟨z', ⟨?_, ?_⟩, hz⟩
  · intro i
    have e : g.Twin (z i * dia y i) (z' i * dia y' i) :=
      (hz i).mul ((hy i).proj i)
    rw [h.inter] at e
    exact e.uniq ((hy i).mul (hz i))
  · intro i j k
    have e := (hz j).proj i
    rw [h.norm i j k] at e
    exact e.uniq ((hz k).proj i)

end Graph

/-! ## Transfer calculation -/

/-- Exponential of a period times an individual letter. -/
def circ (t : ℂ) (i : Bool) : U ℂ := ⟨Series.exp (t • X i), by simp⟩

theorem circ_leading (t : ℂ) : Leading (circ t) t := by
  intro i j
  simp [circ, exp_apply_singleton, X_apply]

theorem circ_add (t v : ℂ) (i : Bool) :
    circ (t+v) i = circ t i * circ v i := by
  apply Subtype.ext
  simp only [circ, add_smul]
  exact exp_add (((Commute.refl _).smul_left t).smul_right v)

theorem circ_axis (t : ℂ) (i : Bool) : axis i (circ t i) = circ t i := by
  apply Subtype.ext
  simp [axis, val_runU, send, circ, subst_exp, mask, x_val]

@[simp] theorem circ_zero (i : Bool) : circ 0 i = 1 := Subtype.ext (by simp [circ])

theorem circ_int (n : ℤ) (t : ℂ) (i : Bool) :
    circ (n*t) i = circ t i ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, circ_add, ih, zpow_add_one]
  | pred n ih =>
    rw [zpow_sub_one, ←ih, eq_mul_inv_iff_mul_eq, ←circ_add]; congr 2
    push_cast
    ring

theorem Graph.circ_twin (g : Graph) {t u : ℂ} (h : g.edge t u) (i : Bool) :
    g.Twin (circ t i) (circ u i) := by
  intro w
  simp only [circ, Series.exp, univariate_smul_X_apply]
  split
  · exact g.mul (g.rat _) (g.pow h _)
  · exact g.zero

/-- Complex loop comparison in coordinates. -/
structure LoopModel where
  t : ℂ
  nz : t ≠ 0
  /-- The two positive loop periods -/
  L : Bool → U ℂ
  /-- Two transports *to* the basepoint, relating the tamely normalized
  exponentials to the loops via conjugation -/
  B : Bool → U ℂ
  inter (i) : B i * circ t i = L i * B i
  norm (i j k) : axis i (B j) = axis i (B k)

namespace LoopModel

variable (m : LoopModel)

theorem diag (i : Bool) : dia m.L i = circ m.t i :=
  Solution.of_inter _ m.inter (circ_axis _) i

theorem solution : Solution m.B m.L where
  inter i := by rw [diag, m.inter]
  norm := m.norm

theorem leading : Leading m.L m.t := by
  intro i j
  rw [letter_inter (m.inter i), circ_leading _ i]

theorem bijective : Bijective (runU m.L) :=
  m.leading.bijective (isUnit_iff_ne_zero.mpr m.nz)

def A : U ℂ := (m.B true)⁻¹ * m.B false

def psi : PowS ℂ →ₐ[ℂ] PowS ℂ :=
  (ad (m.B false)⁻¹).comp (send m.L)

@[simp] theorem aug_psi (f) : aug (m.psi f) = aug f := by simp [psi]

def psiU (f : U ℂ) : U ℂ :=
  (m.B false)⁻¹ * runU m.L f * m.B false

theorem val_psiU (f : U ℂ) : (m.psiU f).val = m.psi f.val := by
  rw [psi, AlgHom.comp_apply, ad_apply, inv_inv]
  rfl

theorem psiU_eq_one (f : U ℂ) (h : m.psiU f = 1) : f = 1 := by
  rw [psiU, mul_assoc, inv_mul_eq_one] at h
  apply m.bijective.1
  rw [map_one]
  exact mul_eq_right.mp h.symm

theorem psiU_false : m.psiU (x false) = circ m.t false := by
  rw [psiU, runU_x, mul_assoc, ←m.inter, inv_mul_cancel_left]

theorem psiU_true :
    m.A * m.psiU (x true) = circ m.t true * m.A := by
  rw [A, psiU, runU_x]
  apply mul_left_cancel (a := m.B true)
  simp only [←mul_assoc, mul_inv_cancel, one_mul]
  rw [m.inter, mul_inv_cancel_right]

variable {R : Type} [CommRing R]

/-- The specialization input for one Galois element. -/
structure Switch (e : R →+* ℂ) (g : Graph) (c : R) (z : Bool → U R) : Prop where
  inj : Injective e
  unit : IsUnit c
  t : g.edge m.t (e c * m.t)
  ti : g.edge m.t⁻¹ (e c * m.t)⁻¹
  loop (i) : g.Twin (m.L i) (runU m.L (carry e (z i)))

namespace Switch

variable {m} {e : R →+* ℂ} {g : Graph} {c : R} {z : Bool → U R}
variable (s : m.Switch e g c z)
include s

theorem diag_shift (i : Bool) :
    runU (dia m.L) (carry e (dia z i)) = circ (e c * m.t) i := by
  change runU _ (carry e (axis i (z i))) = _
  rw [carry_axis, ← m.solution.axis_run]
  have h := (s.loop i).proj i
  change g.Twin (dia m.L i) _ at h
  rw [m.diag] at h
  exact h.uniq (g.circ_twin s.t i)

theorem diag_letter (i : Bool) :
    (dia z i).val [i] = c := by
  have h := congrArg (fun f : U ℂ => f.val [i]) (s.diag_shift i)
  rw [m.leading.dia.run, val_carry, map_apply, circ_leading _ i, ite_eq_left rfl,
    mul_comm (e c)] at h
  exact s.inj (mul_left_cancel₀ m.nz h)

theorem diag_unit (i : Bool) : IsUnit ((dia z i).val [i]) := by
  rw [s.diag_letter]
  exact s.unit

/-- If the cyclotomic value is an ordinary integer, the diagonal
projection is the corresponding power. -/
theorem diag_int (n : ℤ) (hn : c = n) (i : Bool) :
    dia z i = x i ^ n := by
  apply carry_inj s.inj
  apply (m.leading.dia.bijective (isUnit_iff_ne_zero.mpr m.nz)).1
  rw [s.diag_shift, map_zpow, carry_x, map_zpow, runU_x, m.diag, hn, map_intCast, circ_int]

/-- Solve for the two Betti displacement series integral over the
specified coefficient ring. -/
theorem displacement :
    ∃ d : Bool → U R, Solution d z ∧
      g.Twin m.A (m.A * m.psiU (carry e ((d true)⁻¹ * d false))) := by
  obtain ⟨b', hb', ht⟩ := g.specialize m.solution s.loop (fun i =>
    ⟨_, _, s.ti, by rw [m.diag, circ_leading _ i, ite_eq_left rfl, mul_inv_cancel₀ m.nz]⟩)
  obtain ⟨d', hd', hb⟩ := m.solution.uncomp (z := fun i => carry e (z i))
    hb' m.leading (isUnit_iff_ne_zero.mpr m.nz)
  obtain ⟨d, hd, hdd⟩ := hd'.descend (a' := z) s.inj (fun i => rfl) s.diag_unit
  refine ⟨d, hd, ?_⟩
  have h := (ht true).inv.mul (ht false)
  rw [hb, hb] at h
  rw [psiU, map_mul, map_inv, hdd, hdd, map_mul, map_inv, A]
  simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at h ⊢
  exact h

end Switch

open scoped ComplexConjugate

/-- Produce the arithmetic Hoffman input from transfer on loops. -/
theorem actor
    (period_m : m.t = period) (kz : IsKZ m.A.val)
    (real : ∀ w, conj (m.A.val w) = m.A.val w)
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    (e : ℤ_[2] →+* ℂ) (χ : Γ →* ℤ_[2]) (hχ : Continuous χ)
    (c g : Γ) (hc : χ c = -1) (hg : χ g = 5)
    (z : Γ → Bool → U ℤ_[2]) (cont : Continuous z)
    (zone : z 1 = x)
    (zmul : ∀ s t, z (s*t) = fun i => runU (z s) (z t i))
    (hswitch : ∀ s, ∃ G : Graph,
      m.Switch e G (χ s) (z s) ∧ (s = c → G.Conjugates)) :
    ActorAssembly := by
  choose G hs hconj using hswitch
  choose d hd ht using fun s => (hs s).displacement
  have hu s := (hs s).diag_unit
  have cont_d : Continuous d := solution_continuous hd hu cont
  have done : d 1 = fun _ => 1 := (hd 1).unique (by rw [zone]; exact .one) (hu 1)
  have dmul (s t) : d (s*t) = fun i => runU (z s) (d t i) * d s i :=
    (hd _).unique (by rw [zmul]; exact (hd s).comp (hd t)) (hu (s*t))
  let h (s) := (d s true)⁻¹ * d s false
  have hc' : h c = 1 := by
    have eq : (G c).Twin m.A m.A := by
      intro w
      simpa [real] using hconj c rfl (m.A.val w)
    apply carry_inj (hs c).inj
    rw [map_one]
    exact m.psiU_eq_one _ (mul_eq_left.mp ((ht c).uniq eq))
  let φ (s) := (ad (d s false)⁻¹).comp (send (z s))
  let f (s) (u) := (d s false)⁻¹ * runU (z s) u * d s false
  have fval s u : φ s u.val = (f s u).val := by
    unfold φ
    rw [AlgHom.comp_apply, ad_apply, inv_inv]
    rfl
  have ff s : f s (x false) = dia (z s) false := by
    unfold f
    rw [runU_x, mul_assoc, ←(hd s).inter, inv_mul_cancel_left]
  have ft s : h s * f s (x true) = dia (z s) true * h s := by
    unfold h f
    rw [runU_x]
    apply mul_left_cancel (a := d s true)
    rw [←mul_assoc (d s true) (dia _ _), (hd s).inter]
    simp [mul_assoc]
  have fc i : f c (x i) = (x i)⁻¹ := by
    have fdiag : f c (x i) = dia (z c) i := by
      cases i
      · exact ff c
      · simpa [hc'] using ft c
    rw [fdiag, (hs c).diag_int (-1) (by simpa), zpow_neg, zpow_one]
  have p s (n : ℕ) (hn : χ s = n) :
      φ s (1 + X false) = (1 + X false)^n ∧
        (h s).val * φ s (1 + X true) = (1 + X true)^n * (h s).val := by
    have e' (i) : dia (z s) i = x i ^ n := by
      simpa using (hs s).diag_int n (by simpa) i
    constructor
    · rw [← x_val, fval, ff, e']
      rfl
    · rw [← x_val, fval]
      exact congrArg Subtype.val ((ft s).trans (by rw [e']))
  refine ⟨m.A.val, Γ, inferInstance, inferInstance, ⟨{
    kz := kz
    compact := inferInstance
    ι := e
    injective := (hs c).inj
    χ := χ
    c := c
    g := g
    χ_c := hc
    χ_g := hg
    continuous_χ := hχ
    h := fun s => (h s).val
    φ := φ
    aug_h := fun s => aug_principal _
    h_one := by simp [h, done]
    h_c := by rw [hc']; rfl
    aug_φ := by simp [φ]
    ψ := m.psi
    aug_ψ := m.aug_psi
    ψ_X := by
      rw [← x_val, ← val_psiU, psiU_false, ← period_m]
      rfl
    ψ_Y := by
      rw [← x_val, ← val_psiU, ← period_m]
      exact congrArg Subtype.val m.psiU_true
    φ_ker := fun {s} ks => by simpa using p s 1 (by simpa)
    φ_g := p g 5 (by simpa)
    φ_c := fun i => by
      rw [← x_val, fval, fc]
      exact congrArg Subtype.val (mul_inv_cancel (x i))
    continuous_h := ?_
    h_mul := ?_
    transfer := ?_
  }⟩⟩
  · intro w
    have : Continuous h := by unfold h; fun_prop
    exact (continuous_get w).comp this.subtype_val
  · intro s t
    rw [fval]
    have e' : h (s*t) = h s * f s (h t) := by
      simp [h, dmul, f, mul_assoc]
    exact congrArg Subtype.val e'
  · intro s p
    rw [←period_m, ←val_carry, ←val_psiU]
    intro hp
    apply (G s).eq_zero
    rw [←hp]
    apply (G s).mv
    rintro (_|w)
    · exact (hs s).t
    · exact ht s w

end LoopModel

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Arithmetic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Actor.Reflection
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open scoped ComplexConjugate

namespace Curves

abbrev barGal : Gal(ℂ/ℚ) := Complex.conjAe.restrictScalars ℚ

theorem bar_apply (z : ℂ) : barGal z = conj z := rfl

section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {ι κ : k →+* ℂ} (e : ∀ a, conj (ι a) = κ a)

def reflectSol (e : ∀ a, conj (ι a) = κ a) : C(Sol ι A, Sol κ A) :=
  ⟨Sol.conj barGal e, (Sol.continuous_iff _).mpr fun a =>
    Complex.continuous_conj.comp (Sol.continuous_apply a)⟩

@[simp] theorem reflectSol_apply (x : Sol ι A) (a) :
    reflectSol e x a = conj (x a) := rfl

variable {x y : Sol ι A}

theorem ProPath.GalRel.reflect (p : ProPath x y) :
    ProPath.GalRel barGal p (p.map (reflectSol e)) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun B u u' h => ?_⟩
  let v : B.Fiber (reflectSol e y) :=
    Sol.conj barGal (fun _ => rfl) (B.tr p u)
  suffices k : B.tr (p.map (reflectSol e)) u' = v from k.symm ▸ fun _ => rfl
  obtain ⟨q, hq⟩ := (B.tr_eq_iff p u _).mp rfl
  refine (B.tr_eq_iff ..).mpr ⟨(q.map (reflectSol e)).cast (Sol.ext fun a => (h a).symm)
    (Sol.ext fun _ => rfl), ?_⟩
  erw [ProPath.map_cast, ← ProPath.map_comp, ProPath.map_congr q
    (f := (B.proj κ).comp (reflectSol e))
    (g := (reflectSol e).comp (B.proj ι)) (fun z => Sol.ext fun _ => rfl),
    ProPath.map_comp, hq, ProPath.map_cast, ProPath.cast_cast, ProPath.cast_cast]

open Analytic KaehlerDifferential

variable {p : ℂ → Sol ι A} {z : ℂ}

open Filter Topology in
theorem reflect_hol (hp : HolAt p z) :
    HolAt (fun w => reflectSol e (p (conj w))) (conj z) := by
  apply Sol.regAt_iff.mpr
  have h : ∀ᶠ y in 𝓝 (conj z), HolAt p (conj y) :=
    (show Tendsto conj (𝓝 (conj z)) (𝓝 z) by
      simpa using Complex.continuous_conj.tendsto (conj z)).eventually hp.eventually
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy a
  apply holAt_of_analyticAt
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hy] with w hw
  simpa only [starRingEnd_self_apply] using! (analytic_eval hw a).differentiableAt.conj_conj

theorem reflect_eval (hp : HolAt p z) (ω : Ω[A⁄k]) :
    (oneForm κ ω).eval (fun w => reflectSol e (p (conj w))) (conj z) =
    conj ((oneForm ι ω).eval p z) := by
  induction ω using differential_induction with
  | d a =>
    rw [oneForm_eval_D _ (reflect_hol e hp), oneForm_eval_D _ hp]
    exact (analytic_eval hp a).differentiableAt.hasDerivAt.conj_conj.deriv
  | add _ _ ih jh => simp [ih, jh]
  | smul a _ ih => simp [oneForm_eval_smul, ih]

variable [IsAnalyticCurve (Sol ι A)] [IsAnalyticCurve (Sol κ A)]

theorem reflect_integral (l : List Ω[A⁄k]) (γ : πpath x y) :
    conj (iteratedIntegral (γ.map (reflectSol e)) (l.map (oneForm κ))) =
    iteratedIntegral γ (l.map (oneForm ι)) := by
  induction l generalizing y with
  | nil => simp
  | cons ω l ih =>
    rw [List.map_cons, List.map_cons]
    refine PathFn.unique
      (fun _ δ => conj (iteratedIntegral (δ.map (reflectSol e))
        (oneForm κ ω :: l.map (oneForm κ))))
      (fun _ δ => iteratedIntegral δ (oneForm ι ω :: l.map (oneForm ι)))
      (by simp) ?_ γ
    intro y δ
    refine ⟨_, ?_, iteratedIntegral_deriv_cons ..⟩
    obtain ⟨g, ⟨U, hU, h⟩, hd⟩ :=
      iteratedIntegral_deriv_cons (δ.map (reflectSol e)) (oneForm κ ω) (l.map (oneForm κ))
    refine ⟨fun z => conj (g (reflectSol e z)), ⟨_, (reflectSol e).continuous.continuousAt.preimage_mem_nhds hU, ?_⟩, ?_⟩
    · intro z p hp
      beta_reduce
      rw [πpath.map_trans]
      exact congrArg conj (h (p.map (reflectSol e).continuous) hp)
    · intro p z hy hp
      have h' := (hd (by simp [hy]) (reflect_hol e hp)).conj_conj
      simpa [Function.comp_def, reflect_eval e hp, ih] using h'

end

open KaehlerDifferential Matrix Series

local instance fieldb231p0 : OAI.projectionType (@analyticCurve) := @analyticCurve

/-- Betti matrix for complex conjugation is integral and realizes
the period comparison reflection, also when moving embeddings. -/
theorem reflect_matrix
    [CurveTopo] [Perfect] [ProGalois]
    {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    {ι κ : k →+* ℂ}
    {α : Type} [Finite α] [DecidableEq α]
    (b : PathBasis (Sol ι A) α) (b' : PathBasis (Sol κ A) α)
    {ω : α → Ω[A⁄k]} (h : IsFormBasis ω)
    {x y : Sol ι A} {x' y' : Sol κ A}
    (hx : Sol.Conj barGal x x') (hy : Sol.Conj barGal y y') (n : ℕ) :
    ∃ Z : Matrix (Word α n) (Word α n) ℤ,
      (b.galMatrix n b' x y x' y' barGal).val = Z.map (Int.castRingHom _) ∧
      (b.compGL ω n x y).val.map conj = (b'.compGL ω n x' y').val * Z.map (Int.castRingHom _) := by
  have e : ∀ a, conj (ι a) = κ a := hx.base
  have ex : reflectSol e x = x' := Sol.ext hx
  have ey : reflectSol e y = y' := Sol.ext hy
  subst x' y'
  let Z := toMatrix (b.push ℤ n b' (reflectSol e) x y)
  have mapZ (R : Type) [CommRing R] :
      Z.map (Int.castRingHom R) = toMatrix (b.push R n b' (reflectSol e) x y) :=
    (toMatrix_map_iff ..).mpr (fun _ => b.map_push ..)
  refine ⟨Z, ?_, ?_⟩ <;> rw [mapZ] <;> apply b.matrix_ext x y
  · intro p
    rw [toMatrix_mulVec, b.push_betti]
    simpa using b.galMatrix_proBetti n b' (.reflect e (ProPath.of p))
  · intro p
    have he : conj ∘ (b.betti ℂ n p).coeff = (b.betti ℂ n p).coeff :=
      by rw [show conj ∘ _ = (Series.map conj (b.betti ℂ n p)).coeff from
          funext (fun i => by simp only [Function.comp_apply, coeff_eq, Series.map_apply]), b.map_betti]
    funext w
    rw [←mulVec_mulVec, toMatrix_mulVec, b.push_betti, b'.compGL_betti h,
      ←he, ←RingHom.map_mulVec, b.compGL_betti h,
      regularHolonomy_coeff, regularHolonomy_coeff,
      regularWord, regularWord, ←reflect_integral e _ p, starRingEnd_self_apply]

end Curves

namespace MixedTate.Hoffman.Arithmetic

open Curves Drive Matrix

abbrev Q : IntermediateField ℚ ℂ := ⊥

open Arith.Local

abbrev Gamma := ↥(GK Q)

def gamma (s : GQ) : Gamma := ⟨s, by simp [Q, GK_bot]⟩

def bar : Gamma := gamma (galRes barGal)

def two : Nat.Primes := ⟨2, Nat.prime_two⟩

def emb : ℤ_[2] →+* ℂ := stdEmbInt two

variable {K : IntermediateField ℚ ℂ}
variable {ι ι' : Type} [DecidableEq ι] [Fintype ι] [DecidableEq ι'] [Fintype ι']

/-- All joint periods specialize by right Galois action. -/
def Arrows (V : Vertex K ι) (s : GK K) (G : Graph) : Prop :=
  ∀ i j, G.edge (V.P.val i j) ((V.P * V.galC two s).val i j)

theorem arrows_joint [NumberField K] [Drive.Closure]
    (V : Vertex K ι) (V' : Vertex K ι')
    (h : V.Ready False) (h' : V'.Ready False)
    (hc : Continuous V.gal) (hc' : Continuous V'.gal)
    (d : LoopD.DQual) (s : GK K) :
    ∃ G, Arrows V s G ∧ Arrows V' s G := by
  obtain ⟨G, hG⟩ := Graph.exists_of_rel (fun p hp => d.rat (V.sum V') (h.sum h')
    (Vertex.continuous_gal_sum hc hc') p hp two emb s)
  have ha : Arrows (V.sum V') s G := fun i j => hG (i, j)
  unfold Arrows at ha
  rw [Vertex.sum_P, Vertex.sum_galC, ←map_mul] at ha
  exact ⟨G, fun i j => ha (.inl i) (.inl j), fun i j => ha (.inr i) (.inr j)⟩

def Reflects (V : Vertex Q ι) : Prop :=
  Arrows V bar Graph.starGraph ∧
    ∀ i j, ∃ z : ℤ, (V.galC two bar).val i j = z

theorem Reflects.bar_right {V : Vertex Q ι} (r : Reflects V)
    {s : Gamma} {G : Graph} (h : Arrows V s G) :
    Arrows V (s * bar) G.preStar := by
  intro i j
  rw [map_mul, ←mul_assoc]
  change G.edge (conj _) _
  rw [show conj _ = _ from r.1 i j]
  rw [Units.val_mul, Units.val_mul]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine G.sum _ fun k => G.mul (h i k) ?_
  obtain ⟨z, hz⟩ := r.2 k j
  rw [hz]
  exact G.int z

theorem reflects_frame [CurveTopo] [Perfect] [ProGalois]
    {A : Type} [CommRing A] [Algebra Q A] [SmoothCurve Q A]
    {α : Type} [Finite α] [DecidableEq α] (F : PathFrame Q A α) (n : ℕ) :
    Reflects (F.vertex n) := by
  obtain ⟨Z, hg, hp⟩ := reflect_matrix F.b F.b F.basis
    (F.x.conj_extend_fixed bar.property) (F.y.conj_extend_fixed bar.property) n
  have h : ((F.vertex n).galC two bar).val = Z.map (Int.castRingHom _) := by
    ext
    rw [Vertex.galC_apply, GeneralLinearGroup.map_apply, PathFrame.vertex_gal,
      PathBasis.gal_apply (σ := barGal) _ _ _ _ _ rfl, hg]
    simp
  refine ⟨fun i j => ?_, fun i j => ⟨Z i j, by rw [h]; rfl⟩⟩
  rw [Units.val_mul, h]
  exact congrFun (congrFun hp i) j

/-- Rational specialization input. Allow acquiring readiness only
after complexification of the rational base. -/
structure Primed (V : Vertex Q ι) : Prop where
  reflection : Reflects V
  cont : Continuous V.gal
  dense_ready (K : IntermediateField ℚ ℂ) [NumberField K] (hK : Dense (K : Set ℂ)) :
    (V.baseChange (show Q ≤ K from bot_le)).Ready False

theorem primed_cover [CurveTopo] [Perfect] [ProGalois] [CoverReady False]
    {L : Line Q} (A : Cover L) {α : Type} [Finite α] [DecidableEq α]
    (F : PathFrame Q A α) (n : ℕ) :
    Primed (F.vertex n) where
  reflection := reflects_frame F n
  cont := F.continuous_gal n
  dense_ready K _ hK := by
    have h : Q ≤ K := bot_le
    let := (IntermediateField.inclusion h).toRingHom.toAlgebra
    rw [←PathFrame.vertex_baseChange]
    exact CoverReady.ready hK (A.tensor K) (F.baseChange h) n

private theorem primed_dense [Drive.Closure] [NumberField K] (hK : Dense (K : Set ℂ))
    {V : Vertex Q ι} {V' : Vertex Q ι'} (h : Primed V) (h' : Primed V')
    (d : LoopD.DQual) {s : Gamma} (hs : s.val ∈ GK K) :
    ∃ G, Arrows V s G ∧ Arrows V' s G :=
  arrows_joint _ _ (h.dense_ready K hK) (h'.dense_ready K hK)
    (Vertex.continuous_gal_baseChange h.cont _) (Vertex.continuous_gal_baseChange h'.cont _)
    d ⟨s.val, hs⟩

open IntermediateField Complex in
theorem primed_transfer [Drive.Closure]
    {V : Vertex Q ι} {V' : Vertex Q ι'} (h : Primed V) (h' : Primed V')
    (d : LoopD.DQual) (s : Gamma) :
    ∃ G, Arrows V s G ∧ Arrows V' s G ∧ (s = bar → G.Conjugates) := by
  by_cases e : s = bar
  · subst s
    exact ⟨_, h.reflection.1, h'.reflection.1, fun _ _ => rfl⟩
  suffices ∃ G, Arrows V s G ∧ Arrows V' s G by simpa [e]
  obtain ⟨u, hu⟩ := galRes_surjective s.val
  let L := ℚ⟮I⟯
  have : NumberField L := by
    have : FiniteDimensional ℚ L := adjoin.finiteDimensional (by
      apply IsIntegral.of_pow (n := 2) (by decide)
      rw [I_sq]
      exact isIntegral_one.neg)
    exact NumberField.of_module_finite ℚ _
  have hd : Dense (L : Set ℂ) := dense_of_I_mem (mem_adjoin_simple_self _ _)
  have mem (v : Gal(ℂ/ℚ)) (hv : v I = I) : galRes v ∈ GK L := by
    have ev : v.toAlgHom.comp L.val = L.val := by
      apply adjoin_algHom_ext
      simpa using hv
    rw [galRes_mem_GK]
    exact fun x hx => DFunLike.congr_fun ev ⟨x, hx⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u I ^ 2 = I ^ 2 by rw [←map_pow, I_sq]; simp)
    with eu|eu
  · exact primed_dense hd h h' d (hu ▸ mem u eu)
  · have he : (s*bar⁻¹ : Gamma).val ∈ GK L := by
      change s.val * (galRes barGal)⁻¹ ∈ _
      rw [← hu, ← map_inv, ← map_mul]
      apply mem
      have ei : barGal⁻¹ I = -I := by
        apply barGal.injective
        rw [show barGal (barGal⁻¹ I) = I from barGal.apply_symm_apply _, bar_apply, map_neg, conj_I, neg_neg]
      change u (barGal⁻¹ I) = I
      rw [ei, map_neg, eu, neg_neg]
    obtain ⟨G, hG, hG'⟩ := primed_dense hd h h' d he
    rw [← inv_mul_cancel_right s bar]
    exact ⟨_, h.reflection.bar_right hG, h'.reflection.bar_right hG'⟩

/-- Cyclotomic and graph data available uniformly for transfer. -/
structure Scaling where
  char : Gamma →* ℤ_[2]
  cont : Continuous char
  neg : char bar = -1
  five : ∃ s, char s = 5
  transfer {ι : Type} [DecidableEq ι] [Fintype ι] (V : Vertex Q ι)
      (h : Primed V) (s : Gamma) :
      ∃ G, Arrows V s G ∧ G.edge period (emb (char s) * period) ∧
        (s = bar → G.Conjugates)

private def cyclo : Gamma →* ℤ_[2] :=
  (Units.coeHom _).comp ((cycQ 2).comp (GK Q).subtype)

variable [CurveTopo] [Perfect] [ProGalois] [FreeLine] [Drive.Closure] [CoverReady False]

omit [Drive.Closure] in
private theorem tate_vertex :
    ∃ V : Vertex Q (Word Unit 1), Primed V ∧
      ∀ (s : Gamma) (G : Graph), Arrows V s G →
        G.edge period (emb (cyclo s) * period) := by
  let L : PadicLogarithms.LogData Q Unit := {
    alpha := fun _ => 1
    mem := fun _ => Q.one_mem
    ell := fun _ => 0
    exp_ell := by simp
  }
  obtain ⟨F, -, -, -, hp, hg⟩ := GM.exists_frame L () (by intro; rfl)
  refine ⟨F.vertex 1, primed_cover (Cover.unit (GM.line Q)) F 1, ?_⟩
  intro s G h
  have cyc : ZHat.proj two (((F.vertex 1).gal s).val GM.letter GM.letter) = cyclo s := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change _ = PadicInt.toZModPow n (cycQ 2 s.val).val
    erw [← RingHom.comp_apply, ZHat.eq_mod (2^n) ((PadicInt.toZModPow n).comp (ZHat.proj two)), cycQ_toZModPow]
    erw [← GeneralLinearGroup.map_apply, hg]
    simp
  have edge := h GM.letter GM.letter
  rw [hp, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single GM.letter] at edge
  · rw [GM.matrix_apply, Vertex.galC_apply, GeneralLinearGroup.map_apply, RingHom.comp_apply, cyc,
      mul_comm] at edge
    exact edge
  · intro i _ hi
    cases i using GM.casesWord
    · exact absurd rfl hi
    · simp [GM.matrix_apply, L]
  · simp

omit [CurveTopo] [Perfect] [ProGalois] [FreeLine] [Drive.Closure] [CoverReady False] in
theorem emb_injective : Function.Injective emb := stdEmbInt_injective _

theorem scaling (d : LoopD.DQual) : Nonempty Scaling := by
  obtain ⟨T, p, tate⟩ := tate_vertex
  refine ⟨⟨cyclo, ?_, ?_, ?_, ?_⟩⟩
  · exact Units.continuous_val.comp ((continuous_cycQ 2).comp continuous_subtype_val)
  · have e : conj period = emb (cyclo bar) * period :=
      tate bar Graph.starGraph p.reflection.1
    apply emb_injective
    apply mul_right_cancel₀ (show period ≠ 0 from tatePeriod_ne_zero)
    rw [← e]
    simp [period, map_ofNat]
  · -- as in Arith.Local.KW
    have h : IsUnit ((5 : ℕ) : ℤ_[2]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
    obtain ⟨s, hs⟩ := cycQ_surjective 2 h.unit
    refine ⟨gamma s, ?_⟩
    change (cycQ 2 s).val = 5
    rw [hs, h.unit_spec]
    norm_num
  · intro ι _ _ V h s
    obtain ⟨G, hv, ht, hc⟩ := primed_transfer h p d s
    exact ⟨G, hv, tate s G ht, hc⟩

end MixedTate.Hoffman.Arithmetic

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Actor.Proof
section

/-!
# Construction of a Hoffman actor

Use the *ordinary* loop vertex at 1/2 on the projective line minus 0, 1, ∞.
Its loop magnus coordinates can be normalized on two analytic inertia loops.
The leading-term comparison guarantees this coordinate change is integral.
Apply joint specialization with cyclotomic character over the whole Galois
group, and the two-conjugator recovery.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Arithmetic

open Curves Series Function Matrix
local instance fieldb232p0 : OAI.projectionType (@analyticCurve) := @analyticCurve

abbrev inc := algebraMap Q ℂ

structure Chart (A : Type) [CommRing A] [Algebra Q A] where
  point : Sol (RingHom.id Q) A
  b : PathBasis (Sol inc A) Bool
  ω : Bool → KaehlerDifferential Q A
  basis : IsFormBasis ω

namespace Chart

variable {A : Type} [CommRing A] [Algebra Q A] (F : Chart A)

abbrev o := F.point.extend inc

def frame : PathFrame Q A Bool := ⟨F.point, F.point, F.b, F.ω, F.basis⟩

abbrev Ω := ProPath F.o F.o

theorem bound {n : ℕ} : Bound.fin n ≤ Bound.top := by simp

def series (p : F.Ω) : PowS (ℤ_[2]) := ofTrunc fun n _ => F.b.proBetti (ℤ_[2]) n p

theorem trunc_series (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.series p) = F.b.proBetti (ℤ_[2]) n p :=
  trunc_ofTrunc _ (fun _ _ _ _ => F.b.trunc_proBetti ..) _ _

def mag : F.Ω →* U (ℤ_[2]) :=
  MonoidHom.mk' (fun p => ⟨F.series p, by
    change aug _ = 1
    rw [← aug_trunc (bound (n := 0)), trunc_series, PathBasis.aug_proBetti]⟩) fun p q =>
  Subtype.ext (show F.series (q.trans p) = _ * _ from trunc_ext fun n _ => by
    rw [map_mul, trunc_series, trunc_series, trunc_series, PathBasis.proBetti_trans])

theorem trunc_mag (n) (p : F.Ω) :
    trunc (bound (n := n)) (F.mag p).val = F.b.proBetti (ℤ_[2]) n p :=
  F.trunc_series n p

theorem continuous_mag : Continuous F.mag := by
  apply continuous_induced_rng.mpr
  refine continuous_iff_trunc.mpr fun n h => ?_
  simp only [Function.comp_apply, trunc_mag]
  exact F.b.continuous_proBetti

theorem mag_gen (i) : F.mag (.of (F.b.gen F.o i)) = x i :=
  Subtype.ext (trunc_ext fun n _ => by rw [trunc_mag]; simp [x_val])

theorem mag_universal (f : F.Ω →* U (ℤ_[2])) (hf : Continuous f) :
    ∃ a, ∀ p, runU a (F.mag p) = f p := by
  let a := fun i => f (.of (F.b.gen F.o i))
  refine ⟨a, fun p => ?_⟩
  induction p using ProPath.induction with
  | closed => exact isClosed_eq ((continuous_runU _).comp F.continuous_mag) hf
  | of p =>
    suffices e : ((runU a).comp F.mag).comp (ProPath.ofLoop _) = f.comp (ProPath.ofLoop _)
      from DFunLike.congr_fun e p
    apply F.b.hom_ext
    intro i
    change runU _ (F.mag (.of _)) = a i
    rw [mag_gen, runU_x]

/-! ## Normalization on two loops -/

theorem normalize (ell : Bool → F.Ω)
    (bij : Bijective (runU (F.mag ∘ ell))) :
    ∃ n : F.Ω →* U (ℤ_[2]), Continuous n ∧
      (∀ p, runU (F.mag ∘ ell) (n p) = F.mag p) ∧
      (∀ i, n (ell i) = x i) ∧
      (∀ f : F.Ω →* U (ℤ_[2]), Continuous f → ∀ p, runU (f ∘ ell) (n p) = f p) := by
  let e := MulEquiv.ofBijective _ bij
  refine ⟨e.symm.toMonoidHom.comp F.mag, ?_, fun _ => e.apply_symm_apply _,
    fun i => e.injective (Eq.trans (e.apply_symm_apply _) (runU_x (F.mag ∘ ell) i).symm), ?_⟩
  · have he : Continuous e.symm :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) (continuous_runU _)).symm.continuous
    exact he.comp F.continuous_mag
  intro f hf p
  obtain ⟨a, ha⟩ := F.mag_universal f hf
  rw [show f ∘ ell = fun i => runU a ((F.mag ∘ ell) i) from funext fun i => (ha _).symm,
    ← runU_runU]
  change runU a (e (e.symm _)) = _
  rw [e.apply_symm_apply, ha]

variable [SmoothCurve Q A] [CurveTopo]

def hol (p : πpath F.o F.o) : U ℂ :=
  ⟨regularHolonomy F.ω .top p, by simp⟩

def C : Bool → U ℂ := fun i => F.hol (F.b.gen F.o i)

theorem trunc_compare (f : U ℂ) (n) :
    trunc (bound (n := n)) (runU F.C f).val =
    F.b.comparison n (oneForm inc ∘ F.ω) F.o F.o (trunc bound f.val) := by
  rw [val_runU, send, trunc_subst, PathBasis.comparison, PathBasis.lift_self]
  simp [C, hol, regularHolonomy, PathBasis.liftLoop]

def realize (p : F.Ω) : U ℂ := runU F.C (carry emb (F.mag p))

theorem realize_of (p : πpath F.o F.o) :
    F.realize (.of p) = F.hol p :=
  Subtype.ext (trunc_ext fun n _ => by
    rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag,
      PathBasis.proBetti_of, PathBasis.map_betti, PathBasis.comparison_betti]
    simp [hol, regularHolonomy])

theorem change_bijective (m : LoopModel) (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t) :
    Bijective (runU (F.mag ∘ (fun i => .of (ell i)))) := by
  apply Leading.bijective _ isUnit_one
  intro i j
  have h := m.leading i j
  rw [← he, ← realize_of, realize, hl.run, val_carry, Series.map_apply] at h
  apply emb_injective
  apply mul_left_cancel₀ m.nz
  rw [Function.comp_apply, h]
  split <;> simp

/-! ## Specialization arrows and loop period vectors -/

variable [Curves.Perfect]

theorem realize_coeff (n : ℕ) (p : F.Ω) :
    (trunc bound (F.realize p).val).coeff =
      (F.frame.vertex n).P.val *ᵥ (Series.map emb (F.b.proBetti (ℤ_[2]) n p)).coeff := by
  rw [realize, trunc_compare, val_carry, trunc_map, trunc_mag, PathFrame.vertex_P]
  change _ = (F.b.compGL F.ω n F.o F.o).val *ᵥ _
  rw [F.b.compGL_val F.basis, toMatrix_mulVec]

variable [ProGalois]

abbrev gal (s : Gamma) : F.Ω ≃ₜ F.Ω :=
  ProPath.galK F.point F.point s

omit [Curves.Perfect] [CurveTopo] in
theorem gal_vector (n : ℕ) (p : πpath F.o F.o) (s : Gamma) :
    (Series.map emb (F.b.proBetti (ℤ_[2]) n (F.gal s (.of p)))).coeff =
      ((F.frame.vertex n).galC two s).val *ᵥ (F.b.betti ℂ n p).coeff := by
  have h := F.b.map_gal_proBetti n F.point F.point (ZHat.continuous_proj two) s (.of p)
  rw [PathBasis.proBetti_of] at h
  rw [← F.b.map_betti emb]
  funext w
  have coeff_map (u : TWords (ℤ_[2]) Bool n) :
      (Series.map emb u).coeff = emb ∘ u.coeff := by ext; simp
  simp only [coeff_map]
  rw [Function.comp_apply, gal]
  erw [← h, RingHom.map_mulVec]
  rfl

theorem arrows_loop (n : ℕ) (p : πpath F.o F.o) (s : Gamma)
    (G : Graph) (h : Arrows (F.frame.vertex n) s G)
    (w : List Bool) (hw : w.length ≤ n) :
    G.edge ((F.hol p).val w) ((F.realize (F.gal s (.of p))).val w) := by
  let v : Word Bool n := ⟨w, hw⟩
  have e (q : F.Ω) :
      (F.realize q).val w =
        (trunc bound (F.realize q).val).coeff v :=
    by rw [coeff_eq, trunc_apply _ _ v.isLe]
  rw [← realize_of, e, e, realize_coeff, realize_coeff, PathBasis.proBetti_of,
    PathBasis.map_betti, gal_vector, mulVec_mulVec]
  refine G.sum _ fun j => G.mul (h _ _) ?_
  rw [← F.b.map_betti (Int.castRingHom ℂ)]
  simpa only [coeff_eq, Series.map_apply, Int.coe_castRingHom] using G.int ((F.b.betti ℤ n p).coeff j)

open scoped ComplexConjugate
open Filter

theorem actor (m : LoopModel) (period_m : m.t = period)
    (kz : IsKZ m.A.val)
    (real : ∀ w, conj (m.A.val w) = m.A.val w)
    (ell : Bool → πpath F.o F.o)
    (he : ∀ i, F.hol (ell i) = m.L i)
    (hl : Leading F.C m.t)
    (T : Scaling)
    (hp : ∀ n, Primed (F.frame.vertex n)) :
    ActorAssembly := by
  let p : Bool → F.Ω := fun i => .of (ell i)
  obtain ⟨u, cont, norm, xu, univ⟩ :=
    F.normalize p (F.change_bijective m ell he hl)
  have eq (q : F.Ω) : runU m.L (carry emb (u q)) = F.realize q := by
    rw [realize, ← norm, carry_runU, runU_runU]
    congr 2
    funext i
    rw [← he, ← realize_of]; rfl
  obtain ⟨g, hg⟩ := T.five
  refine m.actor period_m kz real emb T.char T.cont bar g T.neg hg
    (fun s i => u (F.gal s (p i))) ?_ ?_ ?_ ?_
  · exact continuous_pi fun i => cont.comp
      (ProPath.continuous_galK _ _ continuous_id continuous_const)
  · simpa [gal] using funext xu
  · intro s t
    let f : F.Ω →* U (ℤ_[2]) := u.comp (MonoidHom.mk' (F.gal s)
      fun a b => ProPath.galK_trans _ _ _ _ b a)
    funext i
    conv => lhs; rw [gal, ProPath.galK_mul]
    exact (univ f (cont.comp (F.gal s).continuous) (F.gal t (p i))).symm
  intro s
  choose G arrows t barG using fun n => T.transfer _ (hp n) s
  let H := Graph.eventual G
  have ht : H.edge m.t (emb (T.char s) * m.t) := period_m.symm ▸ Eventually.of_forall t
  have unit : IsUnit (T.char s) := (Group.isUnit s).map T.char
  refine ⟨H.frac, ⟨emb_injective, unit, H.to_frac ht,
    H.inv_frac ht m.nz (mul_ne_zero (unit.map emb).ne_zero m.nz), ?_⟩,
    fun hs z => H.to_frac (Eventually.of_forall fun n => barG n hs z)⟩
  intro i
  rw [eq, ← he]
  exact fun w => H.to_frac <| (eventually_ge_atTop w.length).mono fun n hw =>
    F.arrows_loop n (ell i) s _ (arrows n) w hw

end Chart

open Curves.Tangent

namespace Middle

open scoped ComplexConjugate

theorem real (w) : conj (associator w) = associator w := by
  have h : associator w ∈ hoffSpan ℝ w.length := by
    rw [← associator_kz.spanning ℝ]; exact coeff_mem rfl
  unfold hoffSpan at h
  generalize associator w = z at *
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨_, rfl⟩ := hx; simp [hoffman]
  | zero => simp
  | add => simp_all
  | smul => simp_all

abbrev half : ℝ := 1/2

theorem hhalf : half ∈ Set.Ioo 0 1 := by norm_num [half, Set.mem_Ioo]

abbrev mid : poleDomain (liPole 1) := ⟨half, clear_one half hhalf⟩

theorem slit_mid (i) : (mid : ℂ) ∈ slit (liPole 1) (liPole 1 i) := by
  cases i
  · simpa [mid] using clear_one.slit_zero hhalf
  · simpa [mid] using clear_one.slit_one hhalf

def B (i : Bool) : U ℂ :=
  ⟨frame (liPole 1) (liPole 1 i) mid (Real.log half), aug_frame _ _ (slit_mid i) _⟩

theorem B_A : ((B true)⁻¹ * B false).val = associator := by
  rw [associator, straight, backward, show 1 - (1:ℝ)/2 = 1/2 by norm_num]
  simp [forward, B, half]

def model : LoopModel where
  t := period
  nz := tatePeriod_ne_zero
  L i := B i * circ period i * (B i)⁻¹
  B := B
  inter i := by rw [inv_mul_cancel_right]
  norm i j k := by
    have h : axis i ((B true)⁻¹ * B false) = axis i 1 := by
      apply axis_eq
      intro n
      cases n with
      | zero =>
        have nil (u : U ℂ) : u.val [] = 1 := u.property
        exact (nil _).trans (nil _).symm
      | succ n => rw [B_A, associator_kz.replicate i (by omega)]; simp [List.replicate_succ]
    rw [map_one, map_mul, map_inv, inv_mul_eq_one] at h
    cases j <;> cases k <;> simp [h]

theorem mid_loop (p : Bool ↪ ℂ) (hp : p = liPole 1)
    (z : poleDomain p) (hz : (z : ℂ) = half) (i) :
    ∃ γ : πpath z z, poleHolonomy p .top γ = (model.L i).val := by
  subst p
  obtain rfl : z = mid := Subtype.ext hz
  let p := liPole (1 : ℂˣ)
  let t : Endpoint ℂ := (p i, if i then -1 else 1)
  let w : ℂ := Real.log half
  have he : (mid:ℂ) - t.1 = Complex.exp w * t.2 := by
    rw [show Complex.exp w = half by rw [← Complex.ofReal_exp, Real.exp_log hhalf.1]]
    cases i <;> norm_num [mid, t, p, half]
  let a : Anchor p t := ⟨mid, w, slit_mid i, .inr he⟩
  let b : Anchor p t := ⟨mid, w + period, slit_mid i,
    .inr (by rwa [Complex.exp_add, period, Complex.exp_two_pi_mul_I, mul_one])⟩
  obtain ⟨γ, hγ⟩ := a.transport b
  refine ⟨γ, a.unit.mul_right_cancel ?_⟩
  erw [← hγ]
  change frame p (p i) mid (w + period) = (model.L i * model.B i).val
  rw [frame_add, residue_eq_X _ _ i rfl, ← model.inter]
  rfl

def poles : Bool ↪ Q :=
  ⟨fun i => if i then 1 else 0, by intro i j; cases i <;> cases j <;> simp⟩

abbrev line := poleLine poles

theorem poles_ok : poleMap poles inc = liPole 1 := by
  ext i
  cases i
  · change inc (0 : Q) = 0
    exact map_zero inc
  · change inc (1 : Q) = ((1 : ℂˣ) : ℂ)⁻¹
    simp

variable [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois]
    [Drive.Closure] [CoverReady False]

theorem build (d : LoopD.DQual) : ActorAssembly := by
  obtain ⟨T⟩ := scaling d
  obtain ⟨b, hb⟩ := poleLine_normal poles inc
  let z : poleDomain (poleMap poles inc) := ⟨half, poles_ok.symm ▸ mid.property⟩
  obtain ⟨point, hpoint⟩ := exists_polePt poles (z := z)
    ⟨1/2, by rw [map_div₀, map_one, map_ofNat]; simp [z, half]⟩
  let F : Chart line.R := ⟨point, b, poleDlog poles, poleDlog_basis poles inc⟩
  have hmid : ((poleEquiv poles inc F.o) : ℂ) = half :=
    congrArg Subtype.val hpoint
  have loop (i) : ∃ p : πpath F.o F.o, F.hol p = model.L i := by
    obtain ⟨γ, hγ⟩ := mid_loop _ poles_ok _ hmid i
    obtain ⟨p, rfl⟩ := (PathBasis.viaHomeo (poleEquiv poles inc) F.o F.o).surjective γ
    exact ⟨p, Subtype.ext ((poleHolonomy_map poles p .top).symm.trans hγ)⟩
  choose ell hell using loop
  have hA : model.A.val = associator := B_A
  refine F.actor model rfl (hA.symm ▸ associator_kz) (hA.symm ▸ real) ell hell ?_ T
    (primed_cover (Cover.unit line) F.frame)
  intro i j
  change regularHolonomy (poleDlog poles) .top (b.gen F.o i) [j] = _
  rw [regularHolonomy_apply _ _ (by trivial)]
  simp only [@eq_comm _ i j]
  exact hb F.o j i

end Middle
end Arithmetic

open Curves

theorem ActorAssembly.assemblyStep
    [CurveTopo] [Curves.Perfect] [FreeLine] [ProGalois]
    [Drive.Closure] (h : CoverReadyQual)
    (d : LoopD.DQual) :
    ActorAssembly := by
  let : CoverReady False := h
  exact Arithmetic.Middle.build d

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman

end
end
