import Mathlib
import Conjectures.TriangleLogSaving.SI10V3.Model

open Real Set TriangleLogSavingSI10V3
namespace SineWindow
noncomputable section

def amp (v a q : ℝ → ℝ) (ω x : ℝ) := v x * q (ω*a x) / ω^2

private lemma diff2 {v : ℝ → ℝ} (h : ∀ n : ℕ, ContDiff ℝ n v) (x : ℝ) :
    HasDerivAt (deriv v) (deriv (deriv v) x) x := by
  simpa only [iteratedDeriv_one] using (((h 2).differentiable_iteratedDeriv' 1) x).hasDerivAt

private lemma per {q : ℝ → ℝ} (h : Function.Periodic q (2*π)) :
    Function.Periodic (deriv q) (2*π) := by
  intro x
  rw [← deriv_comp_add_const q (2*π) x,show (fun t => q (t+2*π)) = q from funext h]

private def terms (v a : ℝ → ℝ) (x r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v x * p.1 * r^2,
    deriv v x * p.1 * r^2 + v x * p.2.1 * deriv a x * r,
    deriv (deriv v) x * p.1 * r^2 + 2 * deriv v x * p.2.1 * deriv a x * r +
      v x * (p.2.2 * (deriv a x)^2 + p.2.1 * deriv (deriv a) x * r))

private def triple (q : ℝ → ℝ) (y : ℝ) := (q y, deriv q y, deriv (deriv q) y)

private lemma triple_cont {q : ℝ → ℝ} (h : ∀ n : ℕ, ContDiff ℝ n q) :
    Continuous (triple q) := by
  have c := (h 0).continuous
  have d := (h 2).continuous_deriv (by norm_num)
  have d' : Continuous (deriv (deriv q)) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (h 2).continuous_iteratedDeriv' 2
  unfold triple
  fun_prop

private lemma formula {v a q : ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (ha : ∀ n : ℕ, ContDiff ℝ n a) (hq : ∀ n : ℕ, ContDiff ℝ n q)
    {ω : ℝ} (hω : 1 ≤ ω) (x : ℝ) :
    triple (amp v a q ω) x = terms v a x ω⁻¹ (triple q (ω*a x)) := by
  have hp : 0 < ω := by linarith
  let t := fun s => ω*a s
  have dt (s : ℝ) : HasDerivAt t (ω * deriv a s) s :=
    (((ha 1).differentiable (by norm_num) s).hasDerivAt.const_mul ω)
  have dv (s : ℝ) := ((hv 1).differentiable (by norm_num) s).hasDerivAt
  have dq (s : ℝ) : HasDerivAt (fun u => q (t u)) (deriv q (t s)*(ω*deriv a s)) s :=
    (((hq 1).differentiable (by norm_num) (t s)).hasDerivAt.comp s (dt s))
  have e : deriv (amp v a q ω) = fun s =>
      (deriv v s * q (t s) + v s * (deriv q (t s) * (ω * deriv a s))) / ω^2 :=
    funext fun s => (((dv s).fun_mul (dq s)).div_const (ω^2)).deriv
  have ddq : HasDerivAt (fun s => deriv q (t s)) _ x :=
    (diff2 hq (t x)).comp x (dt x)
  have e2 := ((((diff2 hv x).fun_mul (dq x)).fun_add
      ((dv x).fun_mul (ddq.fun_mul ((diff2 ha x).const_mul ω)))).div_const (ω^2)).deriv
  unfold triple
  rw [e,e2]
  unfold terms amp t
  simp only [Prod.mk.injEq]
  constructor
  · ring
  constructor
  · field_simp
  field_simp
  ring

lemma amplitude {v a q : ℝ → ℝ} (hv : ∀ n : ℕ, ContDiff ℝ n v)
    (ha : ∀ n : ℕ, ContDiff ℝ n a) (hq : ∀ n : ℕ, ContDiff ℝ n q)
    (hp : Function.Periodic q (2*π)) (hs : ∀ x : ℝ, x ∉ Ioo (0:ℝ) 1 → v x = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ ω : ℝ, 1 ≤ ω →
    let f := amp v a q ω
    (∀ n : ℕ, ContDiff ℝ n f) ∧ (∀ x, x ∉ Ioo (0:ℝ) 1 → f x = 0) ∧
    (∀ x, |f x| ≤ M) ∧ (∀ x, |iteratedDeriv 1 f x| ≤ M) ∧
    (∀ x, |iteratedDeriv 2 f x| ≤ M) := by
  have htr : Function.Periodic (triple q) (2*π) := by
    intro y
    unfold triple
    rw [hp y,per hp y,per (per hp) y]
  have hcomp := htr.compact_of_continuous (by positivity) (triple_cont hq)
  let S := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ range (triple q))
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod hcomp)
  let cost := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
    let b := terms v a p.1 p.2.1 p.2.2
    |b.1| + |b.2.1| + |b.2.2|
  have hc : Continuous cost := by
    have cv := (hv 0).continuous
    have dv := (hv 2).continuous_deriv (by norm_num)
    have da := (ha 2).continuous_deriv (by norm_num)
    have ddv : Continuous (deriv (deriv v)) := (triple_cont hv).snd.snd
    have dda : Continuous (deriv (deriv a)) := (triple_cont ha).snd.snd
    unfold cost terms
    dsimp only
    fun_prop
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  intro ω hω f
  have hf (n : ℕ) : ContDiff ℝ n f := by
    have := hv n
    have := ha n
    have := hq n
    unfold f amp
    fun_prop
  have hout (x : ℝ) (hx : x ∉ Ioo (0:ℝ) 1) : f x = 0 := by
    unfold f amp
    rw [hs x hx,zero_mul,zero_div]
  have aux (x : ℝ) : |f x| + |iteratedDeriv 1 f x| + |iteratedDeriv 2 f x| ≤ |C|+1 := by
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · have hw : 0 < ω := by linarith
      have h : (x,ω⁻¹,triple q (ω*a x)) ∈ S :=
        ⟨⟨hx.1.le,hx.2.le⟩,⟨by positivity,inv_le_one_of_one_le₀ hω⟩,mem_range_self _⟩
      have he := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC _ h))
      unfold cost at he
      dsimp only at he
      rw [← formula hv ha hq hω x] at he
      simp only [triple] at he
      simp only [iteratedDeriv_succ,iteratedDeriv_zero,f]
      linarith [le_abs_self C]
    rw [hout x hx,w_iteratedDeriv_eq_zero_of_not_mem hf hout 1 x hx,
        w_iteratedDeriv_eq_zero_of_not_mem hf hout 2 x hx]
    simp only [abs_zero,add_zero]
    positivity
  refine ⟨hf,hout,?_,?_,?_⟩ <;> intro x <;>
    linarith [aux x,abs_nonneg (f x),abs_nonneg (iteratedDeriv 1 f x),abs_nonneg (iteratedDeriv 2 f x)]

end
end SineWindow
