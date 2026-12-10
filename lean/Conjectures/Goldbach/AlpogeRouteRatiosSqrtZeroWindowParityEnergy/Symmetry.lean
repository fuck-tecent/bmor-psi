import Mathlib

/- Conjugacy of the completed function and its order adapted from JiangZhexin,
linnik-69-slab at goldbach-proofs c8e0006fb3bf9a8247399be1bdbdf6deadd6b059,
GBLinnikMajorAnalyticActualRow.completed_conj_inv and GBLinnikMinorConjugate.order_conj. -/
open Complex Filter Finset MeasureTheory
open scoped ComplexConjugate Topology
namespace WindowSymmetry
noncomputable section
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
theorem LSeries_conj_inv (χ : DirichletCharacter ℂ q) (s : ℂ) :
    LSeries (fun n : ℕ => χ⁻¹ (n:ZMod q)) s =
      conj (LSeries (fun n : ℕ => χ (n:ZMod q)) (conj s)) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,map_div₀]
  have harg : (n:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
    exact Real.pi_ne_zero.symm
  have hc := Complex.conj_cpow (n:ℂ) s harg
  simp only [map_natCast] at hc
  rw [← hc]
  congr 1
  symm
  exact MulChar.star_apply' χ _

omit [NeZero q] in
theorem gamma_conj_inv (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (χ⁻¹).gammaFactor s = conj (χ.gammaFactor (conj s)) := by
  rcases χ.even_or_odd with hχ | hχ
  · have hi : (χ⁻¹).Even := by
      change χ⁻¹ (-1) = 1
      rw [← MulChar.star_apply', hχ]
      simp
    rw [hi.gammaFactor_def,hχ.gammaFactor_def,Complex.Gammaℝ_conj,Complex.conj_conj]
  · have hi : (χ⁻¹).Odd := by
      change χ⁻¹ (-1) = -1
      rw [← MulChar.star_apply', hχ]
      simp
    rw [hi.gammaFactor_def,hχ.gammaFactor_def]
    have hh : conj (conj s+1) = s+1 := by simp
    rw [← Complex.Gammaℝ_conj,hh]

theorem completed_conj_inv_right (χ : DirichletCharacter ℂ q) (s : ℂ) (hs : 1 < s.re) :
    (χ⁻¹).completedLFunction s = conj (χ.completedLFunction (conj s)) := by
  have hsc : 1 < (conj s).re := by simpa using hs
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hsc0 : conj s ≠ 0 := by rintro hz; rw [hz] at hsc; norm_num at hsc
  have hg (ψ : DirichletCharacter ℂ q) (z : ℂ) (hz : 0 < z.re) :
      ψ.gammaFactor z ≠ 0 := by
    rcases ψ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos hz
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hleft := (χ⁻¹).LFunction_eq_completed_div_gammaFactor s (Or.inl hs0)
  have hright := χ.LFunction_eq_completed_div_gammaFactor (conj s) (Or.inl hsc0)
  have hL := LSeries_conj_inv χ s
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs, ← DirichletCharacter.LFunction_eq_LSeries _ hsc] at hL
  rw [hleft,hright,map_div₀,← gamma_conj_inv] at hL
  have hG := hg χ⁻¹ s (by linarith)
  exact (div_left_inj₀ hG).mp hL

theorem completed_conj_inv (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    (χ⁻¹).completedLFunction s = conj (χ.completedLFunction (conj s)) := by
  have hi : χ⁻¹ ≠ 1 := by simpa using hχ
  have hχD := DirichletCharacter.differentiable_completedLFunction hχ
  have hRD : Differentiable ℂ (fun z => conj (χ.completedLFunction (conj z))) := by
    intro z
    have ht := (hχD (conj z)).hasDerivAt.conj_conj
    simpa only [Complex.conj_conj,Function.comp_def] using ht.differentiableAt
  have hL := (DirichletCharacter.differentiable_completedLFunction hi).differentiableOn.analyticOnNhd isOpen_univ
  have hR := hRD.differentiableOn.analyticOnNhd isOpen_univ
  apply congrFun (hL.eq_of_eventuallyEq hR (z₀ := (2:ℂ)) ?_) s
  have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with z hz
  exact completed_conj_inv_right χ z hz


private theorem iterated_conj {f : ℂ → ℂ} (hf : ∀ x, AnalyticAt ℂ f x)
    (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun x => conj (f (conj x))) z = conj (iteratedDeriv n f (conj z)) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    rw [show iteratedDeriv n (fun x => conj (f (conj x))) =
      (fun x => conj (iteratedDeriv n f (conj x))) from funext ih]
    have ha : ∀ k x, AnalyticAt ℂ (iteratedDeriv k f) x := by
      intro k x
      induction k with
      | zero => simpa using hf x
      | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
    have hh := ((ha n (conj z)).differentiableAt.hasDerivAt).conj_conj
    simpa [Function.comp_def] using hh.deriv

theorem order_conj {f g : ℂ → ℂ} (hf : ∀ x, AnalyticAt ℂ f x)
    (hg : ∀ x, AnalyticAt ℂ g x) (h : ∀ x, g x = conj (f (conj x))) (z : ℂ) :
    analyticOrderAt g (conj z) = analyticOrderAt f z := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf z),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg (conj z))]
  rw [show g = _ from funext h]
  simp only [iterated_conj hf, Complex.conj_conj]
  constructor
  · intro hh i hi
    exact (map_eq_zero_iff _ Complex.conjCLE.injective).mp (hh i hi)
  · intro hh i hi
    rw [hh i hi, map_zero]


def point (γ : ℝ) : ℂ := (1/2:ℂ)+(γ:ℂ)*I
def mult (χ : DirichletCharacter ℂ q) (γ : ℝ) :=
  (analyticOrderAt χ.completedLFunction (point γ)).toNat
def m (χ : DirichletCharacter ℂ q) (R γ : ℝ) :=
  if χ.completedLFunction (point γ) = 0 ∧ |γ| ≤ R then mult χ γ else 0
lemma conj_point (γ : ℝ) : conj (point γ) = point (-γ) := by simp [point,map_ofNat]
lemma reflected_mult (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (γ : ℝ) :
    mult (star χ) (-γ) = mult χ γ := by
  rw [MulChar.star_eq_inv]
  change (analyticOrderAt (χ⁻¹).completedLFunction (point (-γ))).toNat = _
  rw [← conj_point]
  have hi : χ⁻¹ ≠ 1 := by simpa using hχ
  exact congrArg ENat.toNat (order_conj
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt
    (DirichletCharacter.differentiable_completedLFunction hi).analyticAt
    (completed_conj_inv χ hχ) _)
lemma reflected_window (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R γ : ℝ) :
    m (star χ) R (-γ) = m χ R γ := by
  unfold m
  rw [reflected_mult χ hχ, MulChar.star_eq_inv]
  rw [completed_conj_inv χ hχ,conj_point,neg_neg,abs_neg]
  simp
def Z (χ : DirichletCharacter ℂ q) (R u : ℝ) :=
  ∑' γ : ℝ, (m χ R γ:ℂ)*Complex.exp (((γ*u:ℝ):ℂ)*I)
lemma reflected_density (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R u : ℝ) :
    Z (star χ) R u = conj (Z χ R u) := by
  unfold Z
  rw [Complex.conj_tsum, ← (Equiv.neg ℝ).tsum_eq (fun γ : ℝ =>
    (m (star χ) R γ:ℂ)*Complex.exp (((γ*u:ℝ):ℂ)*I))]
  apply tsum_congr; intro γ
  change (m (star χ) R (-γ):ℂ)*_ = _
  rw [reflected_window χ hχ]; simp [← Complex.exp_conj]

def P (χ : DirichletCharacter ℂ q) : ℝ := if χ (-1) = 1 then 0 else 1
def B (χ : DirichletCharacter ℂ q) (R η u : ℝ) :=
  let a := P χ
  let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
  let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
  (e:ℂ)*Z χ R u+(b:ℂ)
lemma reflected_B (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R η u : ℝ) :
    B (star χ) R η u = conj (B χ R η u) := by
  have hP : P (star χ) = P χ := by
    unfold P
    rw [MulChar.star_apply]
    have he : star (χ (-1)) = (1:ℂ) ↔ χ (-1) = 1 := by
      constructor
      · intro h; simpa using congrArg star h
      · intro h; simp [h]
    simp only [he]
  simp only [B,hP,reflected_density χ hχ,map_add,map_mul,Complex.conj_ofReal]
def J (N : ℕ) (χ : DirichletCharacter ℂ q) (R η θ : ℝ) :=
  ∫ u : ℝ in Set.Ioi 0,
    let x := Real.exp u/(N : ℝ)
    B χ R η u * ((x^(1+η):ℝ):ℂ) *
      Complex.exp ((-20+2*(Real.pi:ℂ)*(θ:ℂ)*I)*(x:ℂ))
lemma reflected_J (N : ℕ) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (R η θ : ℝ) :
    J N (star χ) R η θ = conj (J N χ R η (-θ)) := by
  unfold J
  rw [← integral_conj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  simp [reflected_B χ hχ,← Complex.exp_conj,map_ofNat]

end
end WindowSymmetry
