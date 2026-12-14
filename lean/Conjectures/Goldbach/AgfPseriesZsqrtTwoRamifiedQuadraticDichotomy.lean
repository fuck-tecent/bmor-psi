import Mathlib

open PowerSeries
private theorem coordTwo (a b : Zsqrtd 2) (ha : ¬IsUnit a) (hb : ¬IsUnit b)
    (e : a*b=2) : (a.re:ZMod 2) = 0 ∧ (a.im:ZMod 2) = 1 := by
  have he : a.norm.natAbs * b.norm.natAbs = 4 := by
    rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul,e]
    decide
  rw [← Zsqrtd.norm_eq_one_iff] at ha hb
  have hA : a.norm.natAbs = 2 := by
    have h : ∀ x y : ℕ, x*y=4 → x ≠ 1 → y ≠ 1 → x=2 := by
      intro x y h hx hy
      have hu : x ≤ 4 := Nat.le_of_dvd (by decide) ⟨y,h.symm⟩
      interval_cases x <;> simp_all <;> omega
    exact h _ _ he ha hb
  have hn : a.norm=2 ∨ a.norm= -2 := by omega
  have h4 : (a.re:ZMod 4)*a.re - 2*a.im*a.im = 2 := by
    have h := congrArg (fun t : ℤ => (t:ZMod 4)) (Zsqrtd.norm_def a)
    rcases hn with he'|he' <;> rw [he'] at h <;> push_cast at h <;> rw [← h] <;> decide
  let f : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _
  have hpar : ∀ x y : ZMod 4, x*x - 2*y*y = 2 → f x=0 ∧ f y=1 := by
    unfold f
    decide
  simpa using hpar _ _ h4

theorem Conjectures.Goldbach.AgfPseriesZsqrtTwoRamifiedQuadraticDichotomy : (by
  classical
  exact
    let w : Zsqrtd 2 := ⟨0, 1⟩
    let h₁ : PowerSeries (Zsqrtd 2) :=
      (PowerSeries.C 2 : PowerSeries (Zsqrtd 2)) + (PowerSeries.C w : PowerSeries (Zsqrtd 2)) * PowerSeries.X
    let h₂ : PowerSeries (Zsqrtd 2) :=
      (PowerSeries.C 2 : PowerSeries (Zsqrtd 2)) + (PowerSeries.C w : PowerSeries (Zsqrtd 2)) * PowerSeries.X +
      PowerSeries.X ^ 2
    ¬ Irreducible h₁ ∧ Irreducible h₂) := by
  intro w h₁ h₂
  have hw : w^2 = 2 := by norm_num [w,pow_two,Zsqrtd.ext_iff]
  have hnu : ¬ IsUnit w := by rw [← Zsqrtd.norm_eq_one_iff]; unfold w; decide
  constructor
  · intro hi
    have he : h₁ = C w * (C w + X) := by
      dsimp only [h₁]
      rw [mul_add,← map_mul,← pow_two,hw]
    rcases hi.isUnit_or_isUnit he with h|h
    · exact hnu (by simpa using isUnit_iff_constantCoeff.mp h)
    · exact hnu (by simpa using isUnit_iff_constantCoeff.mp h)
  · have h0 : constantCoeff h₂ = 2 := by simp [h₂]
    have h1 : coeff 1 h₂ = w := by
      simp only [h₂, map_add, coeff_C, coeff_X_pow, coeff_C_mul]
      simp
    have h2 : coeff 2 h₂ = 1 := by
      simp only [h₂, map_add, coeff_C, coeff_X_pow, coeff_C_mul]
      simp [PowerSeries.coeff_X]
    constructor
    · rw [isUnit_iff_constantCoeff,h0,← Zsqrtd.norm_eq_one_iff]
      decide
    intro a b e
    by_contra! hn
    rw [isUnit_iff_constantCoeff,isUnit_iff_constantCoeff] at hn
    rw [e,map_mul] at h0
    have ha := coordTwo _ _ hn.1 hn.2 h0
    have hb := coordTwo _ _ hn.2 hn.1 ((mul_comm _ _).trans h0)
    rw [e,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i a * coeff j b)] at h1 h2
    norm_num [Finset.sum_range_succ,coeff_zero_eq_constantCoeff] at h1 h2
    have hu := congrArg (fun t : Zsqrtd 2 => (t.im:ZMod 2)) h1
    have hv := congrArg (fun t : Zsqrtd 2 => (t.re:ZMod 2)) h2
    dsimp only [w,Zsqrtd.im_add,Zsqrtd.re_add,Zsqrtd.im_mul,Zsqrtd.re_mul,Zsqrtd.re_one] at hu hv
    push_cast at hu hv
    simp [ha.1,ha.2,hb.1,hb.2,show (2:ZMod 2) = 0 by decide] at hu hv
    rw [hv.1,hv.2] at hu
    exact (by decide : (1:ZMod 2)+1 ≠ 1) hu
