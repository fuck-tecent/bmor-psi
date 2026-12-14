import Mathlib

open PowerSeries

private theorem splitPower {p a b : GaussianInt} (hp : Prime p)
    (ha : ¬IsUnit a) (n : ℕ) (e : a*b = p^n) : p ∣ a := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero] at e
    exact (ha (isUnit_of_dvd_one ⟨b,e.symm⟩)).elim
  | succ n ih =>
    rw [pow_succ'] at e
    rcases hp.dvd_or_dvd (show p ∣ a*b from ⟨p^n,e⟩) with u|⟨b',rfl⟩
    · exact u
    · rw [mul_left_comm] at e
      exact ih (mul_left_cancel₀ hp.ne_zero e)

private theorem obstruction {p : GaussianInt} (hp : Prime p) :
    Irreducible (C (p^3) + (X : PowerSeries GaussianInt)^2) := by
  constructor
  · intro e
    have hu := isUnit_iff_constantCoeff.mp e
    simp at hu
    exact hp.not_isUnit hu
  · intro a b e
    by_contra! h
    have h₀ := congrArg (coeff 0) e.symm
    have h₁ := congrArg (coeff 1) e.symm
    have h₂ := congrArg (coeff 2) e.symm
    have a1 : Finset.HasAntidiagonal.antidiagonal 1 = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) := by decide
    have a2 : Finset.HasAntidiagonal.antidiagonal 2 = ({(0,2),(1,1),(2,0)} : Finset (ℕ × ℕ)) := by decide
    simp [coeff_zero_eq_constantCoeff] at h₀
    simp only [map_add,coeff_C,coeff_X_pow] at h₁ h₂
    simp [coeff_mul,a1,coeff_zero_eq_constantCoeff] at h₁
    simp [coeff_mul,a2,coeff_zero_eq_constantCoeff] at h₂
    obtain ⟨u,hu⟩ := splitPower hp (mt isUnit_iff_constantCoeff.mpr h.1) 3 h₀
    obtain ⟨v,hv⟩ := splitPower hp (mt isUnit_iff_constantCoeff.mpr h.2) 3 ((mul_comm _ _).trans h₀)
    rw [hu,hv] at h₀ h₁ h₂
    have uv : p = u*v := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      calc
        p^2*p = p^3 := by ring
        _ = (p*u)*(p*v) := h₀.symm
        _ = p^2*(u*v) := by ring
    have eq : u * coeff 1 b + coeff 1 a * v = 0 := by
      apply mul_left_cancel₀ hp.ne_zero
      rw [mul_zero]
      convert h₁ using 1
      ring
    have mid : p ∣ coeff 1 a * coeff 1 b := by
      rcases hp.irreducible.isUnit_or_isUnit uv with au|bv
      · have vd : p ∣ v := au.dvd_mul_left.mp (show p ∣ u*v from ⟨1,by rw [mul_one,uv]⟩)
        have hmul : p ∣ u * coeff 1 b := by
          rw [eq_neg_of_add_eq_zero_left eq]
          exact dvd_neg.mpr (vd.mul_left _)
        exact (au.dvd_mul_left.mp hmul).mul_left _
      · have ud : p ∣ u := bv.dvd_mul_right.mp (show p ∣ u*v from ⟨1,by rw [mul_one,uv]⟩)
        have hmul : p ∣ coeff 1 a * v := by
          rw [eq_neg_of_add_eq_zero_right eq]
          exact dvd_neg.mpr (ud.mul_right _)
        exact (bv.dvd_mul_right.mp hmul).mul_right _
    apply hp.not_dvd_one
    rw [← h₂]
    exact dvd_add ((dvd_mul_right p u).mul_right _) (dvd_add mid ((dvd_mul_right p v).mul_left _))

theorem Conjectures.Cuts.Refuteb2e93f24d98c3581f1578514 : ¬ (by
  classical
  exact ∀ g : PowerSeries GaussianInt,
    Irreducible g ↔
      ((PowerSeries.coeff 0 g = 0 ∧ IsUnit (PowerSeries.coeff 1 g)) ∨
        Prime (PowerSeries.coeff 0 g) ∨
        (∃ (π u : GaussianInt) (k : ℕ),
          2 ≤ k ∧ Prime π ∧ IsUnit u ∧
          PowerSeries.coeff 0 g = u * π ^ k ∧ ¬ (π ∣ PowerSeries.coeff 1 g)))) := by
  classical
  intro h
  let p : GaussianInt := ↑(3 : ℕ)
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : Prime p := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime 3).mpr rfl
  have ht := (h (C (p^3) + (X : PowerSeries GaussianInt)^2)).mp (obstruction hp)
  simp only [map_add,coeff_C,coeff_X_pow] at ht
  norm_num [hp.ne_zero] at ht
  exact hp.not_isUnit (ht.irreducible.squarefree p ⟨p,by ring⟩)
