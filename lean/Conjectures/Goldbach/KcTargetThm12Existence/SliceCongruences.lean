import Mathlib

namespace KcChangedInterval

open Polynomial

noncomputable section

/-- A slice in Appendix C.7. The slopes are the integer quotients
`q / κ` and `(c * s) / κ`, recorded using their defining identities. -/
structure Slice where
  b : ℤ
  b' : ℤ
  e : ℤ
  s : ℤ
  q : ℤ
  c : ℤ
  ξ : ℤ
  κ : ℤ
  eBase : ℤ
  xBase : ℤ
  eStep : ℤ
  xStep : ℤ
  eStep_spec : κ * eStep = q
  xStep_spec : κ * xStep = c * s
  base_spec : q * xBase - c * s * eBase = ξ - c * b

namespace Slice

def ofBase (b b' e s q c ξ κ eBase xBase : ℤ)
    (hq : κ ∣ q) (hcs : κ ∣ c * s)
    (hbase : q * xBase - c * s * eBase = ξ - c * b) : Slice where
  b := b
  b' := b'
  e := e
  s := s
  q := q
  c := c
  ξ := ξ
  κ := κ
  eBase := eBase
  xBase := xBase
  eStep := q / κ
  xStep := c * s / κ
  eStep_spec := by rw [mul_comm, Int.ediv_mul_cancel hq]
  xStep_spec := by rw [mul_comm, Int.ediv_mul_cancel hcs]
  base_spec := hbase

variable (T : Slice)

def ePrime (n : ℤ) : ℤ := T.eBase + T.eStep * n

def x (n : ℤ) : ℤ := T.xBase + T.xStep * n

def vertical (j u : ℤ) : ℤ := T.q * T.e * j + T.c * u

/-- The identity defining the slice holds at every integer parameter. -/
theorem affine_identity (n : ℤ) :
    T.q * T.x n - T.c * T.s * T.ePrime n = T.ξ - T.c * T.b := by
  unfold x ePrime
  linear_combination T.base_spec - T.xStep * n * T.eStep_spec +
    T.eStep * n * T.xStep_spec

def ePolynomial (p : ℕ) : (ZMod p)[X] :=
  C (T.eStep : ZMod p) * X + C (T.eBase : ZMod p)

def xPolynomial (p : ℕ) : (ZMod p)[X] :=
  C (T.xStep : ZMod p) * X + C (T.xBase : ZMod p)

@[simp] theorem eval_ePolynomial (p : ℕ) (n : ℤ) :
    (T.ePolynomial p).eval (n : ZMod p) = (T.ePrime n : ZMod p) := by
  simp [ePolynomial, ePrime, add_comm]

@[simp] theorem eval_xPolynomial (p : ℕ) (n : ℤ) :
    (T.xPolynomial p).eval (n : ZMod p) = (T.x n : ZMod p) := by
  simp [xPolynomial, x, add_comm]

theorem affine_identity_mod (p : ℕ) (z : ZMod p) :
    (T.q : ZMod p) * (T.xPolynomial p).eval z -
      (T.c : ZMod p) * (T.s : ZMod p) * (T.ePolynomial p).eval z =
      (T.ξ : ZMod p) - (T.c : ZMod p) * (T.b : ZMod p) := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  simpa using congrArg (fun a : ℤ => (a : ZMod p)) (T.affine_identity n)

def eRight (p : ℕ) : (ZMod p)[X] :=
  C (-(T.c : ZMod p) * (T.b' : ZMod p) * (T.eStep : ZMod p)) * X +
    C (-(T.c : ZMod p) * (T.b' : ZMod p) * (T.eBase : ZMod p))

theorem eval_eRight (p : ℕ) (z : ZMod p) :
    (T.eRight p).eval z = -(T.c : ZMod p) * (T.b' : ZMod p) * (T.ePolynomial p).eval z := by
  simp [eRight, ePolynomial]
  ring

theorem xPolynomial_natDegree_le (p : ℕ) : (T.xPolynomial p).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

theorem eRight_natDegree_le (p : ℕ) : (T.eRight p).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

/-- Recover (C.19) over the integers from (C.32) and the affine slice identity.
This allows reduction at a prime dividing `e` even when that prime divides `q`. -/
theorem determinant_original (n j u : ℤ) (hq : T.q ≠ 0)
    (hdet : T.vertical j u * (T.b - T.ePrime n * T.s) - T.ξ * u =
      T.q * T.ePrime n * (T.b' - T.e * T.s)) :
    j * T.e * (T.b - T.ePrime n * T.s) - u * T.x n =
      T.ePrime n * (T.b' - T.e * T.s) := by
  apply mul_left_cancel₀ hq
  unfold vertical at hdet
  linear_combination hdet - u * T.affine_identity n

/-- The congruence (C.35) at a prime factor of `e`. -/
theorem congruence_e (p : ℕ) (n j u : ℤ) (hq : T.q ≠ 0) (hp : (p : ℤ) ∣ T.e)
    (hdet : T.vertical j u * (T.b - T.ePrime n * T.s) - T.ξ * u =
      T.q * T.ePrime n * (T.b' - T.e * T.s)) :
    (T.xPolynomial p).eval (n : ZMod p) * (T.vertical j u : ZMod p) =
      (T.eRight p).eval (n : ZMod p) := by
  have he : (T.e : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd T.e p).mpr hp
  have hm := congrArg (fun a : ℤ => (a : ZMod p)) (T.determinant_original n j u hq hdet)
  push_cast at hm
  simp only [he, mul_zero, zero_mul, zero_sub, sub_zero] at hm
  rw [eval_eRight, eval_xPolynomial, eval_ePolynomial]
  simp only [vertical, Int.cast_add, Int.cast_mul, he, mul_zero, zero_mul, zero_add]
  linear_combination -(T.c : ZMod p) * hm

/-- One primitive point on the slice ensures the left polynomial in (C.35)
is nonzero, even if it is constant modulo this prime. -/
theorem xPolynomial_ne_zero_of_coprime {p : ℕ} [Fact p.Prime] (n : ℤ)
    (hp : (p : ℤ) ∣ T.e) (hc : IsCoprime (T.x n) (T.e * (T.b - T.ePrime n * T.s))) :
    T.xPolynomial p ≠ 0 := by
  have he : (T.e : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd T.e p).mpr hp
  intro hpoly
  have hx : (T.x n : ZMod p) = 0 := by
    rw [← eval_xPolynomial, hpoly, Polynomial.eval_zero]
  have hcop := hc.map (Int.castRingHom (ZMod p))
  change IsCoprime (T.x n : ZMod p) ((T.e * (T.b - T.ePrime n * T.s) : ℤ) : ZMod p) at hcop
  rw [Int.cast_mul, hx, he, zero_mul, isCoprime_zero_left] at hcop
  exact not_isUnit_zero hcop

/-- At the distinguished prime, the left polynomial of (C.35) has a single
root, at which the right polynomial is nonzero, as in (C.36). -/
theorem distinguished_e {p : ℕ} [Fact p.Prime]
    (hc : ¬(p : ℤ) ∣ T.c) (hs : ¬(p : ℤ) ∣ T.s)
    (hb' : ¬(p : ℤ) ∣ T.b') (hξ : ¬(p : ℤ) ∣ T.ξ - T.c * T.b) :
    (T.xPolynomial p).natDegree = 1 ∧
      ∃ root : ZMod p, (T.xPolynomial p).eval root = 0 ∧ (T.eRight p).eval root ≠ 0 := by
  have hc' : (T.c : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd T.c p).mp hc
  have hs' : (T.s : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd T.s p).mp hs
  have hb'' : (T.b' : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd T.b' p).mp hb'
  have hξ' : (T.ξ : ZMod p) - (T.c : ZMod p) * (T.b : ZMod p) ≠ 0 := by
    simpa using
      (mt (ZMod.intCast_zmod_eq_zero_iff_dvd (T.ξ - T.c * T.b) p).mp hξ)
  have hstep : (T.xStep : ZMod p) ≠ 0 := by
    have h := congrArg (fun a : ℤ => (a : ZMod p)) T.xStep_spec
    push_cast at h
    exact right_ne_zero_of_mul (h ▸ mul_ne_zero hc' hs')
  let root : ZMod p := -(T.xBase : ZMod p) / (T.xStep : ZMod p)
  have hr : (T.xPolynomial p).eval root = 0 := by
    simp only [xPolynomial, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, root]
    rw [mul_comm, div_mul_cancel₀ _ hstep, neg_add_cancel]
  refine ⟨Polynomial.natDegree_linear hstep, root, hr, ?_⟩
  have heval : (T.ePolynomial p).eval root ≠ 0 := by
    intro he
    have h := T.affine_identity_mod p root
    rw [hr, he, mul_zero, mul_zero, sub_self] at h
    exact hξ' h.symm
  rw [eval_eRight]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc') hb'') heval

def frameThird (p : ℕ) (γ₁ γ₂ : ZMod p) : ZMod p :=
  (T.q : ZMod p) * (T.e : ZMod p) * γ₂ - (T.c : ZMod p) * γ₁

def frameLeft (p : ℕ) (γ₁ γ₂ : ZMod p) : (ZMod p)[X] :=
  C (-T.frameThird p γ₁ γ₂ * (T.s : ZMod p) * (T.eStep : ZMod p)) * X +
    C (γ₁ * (T.ξ : ZMod p) + T.frameThird p γ₁ γ₂ *
      ((T.b : ZMod p) - (T.s : ZMod p) * (T.eBase : ZMod p)))

def frameRight (p : ℕ) (γ₁ γ₂ : ZMod p) : (ZMod p)[X] :=
  C (-T.frameThird p γ₁ γ₂ * (T.q : ZMod p) * (T.e : ZMod p) * (T.s : ZMod p) *
      (T.eStep : ZMod p)) * X +
    C (-T.frameThird p γ₁ γ₂ * (T.q : ZMod p) * (T.e : ZMod p) * (T.s : ZMod p) *
      (T.eBase : ZMod p))

theorem frameLeft_natDegree_le (p : ℕ) (γ₁ γ₂ : ZMod p) :
    (T.frameLeft p γ₁ γ₂).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

theorem frameRight_natDegree_le (p : ℕ) (γ₁ γ₂ : ZMod p) :
    (T.frameRight p γ₁ γ₂).natDegree ≤ 1 :=
  Polynomial.natDegree_linear_le

theorem eval_frameLeft (p : ℕ) (γ₁ γ₂ z : ZMod p) :
    (T.frameLeft p γ₁ γ₂).eval z =
      γ₁ * (T.ξ : ZMod p) + T.frameThird p γ₁ γ₂ *
        ((T.b : ZMod p) - (T.s : ZMod p) * (T.ePolynomial p).eval z) := by
  simp [frameLeft, ePolynomial]
  ring

theorem eval_frameRight (p : ℕ) (γ₁ γ₂ z : ZMod p) :
    (T.frameRight p γ₁ γ₂).eval z =
      -T.frameThird p γ₁ γ₂ * (T.q : ZMod p) * (T.e : ZMod p) * (T.s : ZMod p) *
        (T.ePolynomial p).eval z := by
  simp [frameRight, ePolynomial]
  ring

/-- The congruence (C.37) at the prescribed line prime `p'`. -/
theorem congruence_frame (p : ℕ) (γ₁ γ₂ : ZMod p) (n j u : ℤ)
    (hp : (p : ℤ) ∣ T.b') (hframe : γ₁ * (j : ZMod p) + γ₂ * (u : ZMod p) = 0)
    (hdet : T.vertical j u * (T.b - T.ePrime n * T.s) - T.ξ * u =
      T.q * T.ePrime n * (T.b' - T.e * T.s)) :
    (T.frameLeft p γ₁ γ₂).eval (n : ZMod p) * (T.vertical j u : ZMod p) =
      (T.frameRight p γ₁ γ₂).eval (n : ZMod p) := by
  have hb : (T.b' : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd T.b' p).mpr hp
  have hm := congrArg (fun a : ℤ => (a : ZMod p)) hdet
  push_cast at hm
  rw [hb] at hm
  have hu :
      γ₁ * (T.vertical j u : ZMod p) + T.frameThird p γ₁ γ₂ * (u : ZMod p) = 0 := by
    simp only [vertical, Int.cast_add, Int.cast_mul, frameThird]
    linear_combination (T.q : ZMod p) * (T.e : ZMod p) * hframe
  rw [eval_frameLeft, eval_frameRight, eval_ePolynomial]
  linear_combination T.frameThird p γ₁ γ₂ * hm + (T.ξ : ZMod p) * hu

/-- The two affine polynomials of (C.37) are nontrivial on a
nonexceptional slice. -/
theorem frame_nonzero {p : ℕ} [Fact p.Prime] (γ₁ γ₂ : ZMod p)
    (hγ : γ₁ ≠ 0 ∨ γ₂ ≠ 0) (hq : ¬ (p : ℤ) ∣ T.q) (he : ¬ (p : ℤ) ∣ T.e)
    (hs : ¬ (p : ℤ) ∣ T.s) (hξ : ¬ (p : ℤ) ∣ T.ξ) :
    T.frameLeft p γ₁ γ₂ ≠ 0 ∨ T.frameRight p γ₁ γ₂ ≠ 0 := by
  have hq' : (T.q : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd T.q p).mp hq
  have he' : (T.e : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd T.e p).mp he
  have hs' : (T.s : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd T.s p).mp hs
  have hξ' : (T.ξ : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd T.ξ p).mp hξ
  by_cases h₃ : T.frameThird p γ₁ γ₂ = 0
  · left
    have h₁ : γ₁ ≠ 0 := by
      intro hz
      have h₂ := hγ.resolve_left (not_not_intro hz)
      have h := mul_ne_zero (mul_ne_zero hq' he') h₂
      exact h (by simpa [frameThird, hz] using h₃)
    simpa only [frameLeft, h₃, neg_zero, zero_mul, map_zero, zero_add, add_zero] using
      (fun hz => mul_ne_zero h₁ hξ' (Polynomial.C_eq_zero.mp hz) :
        C (γ₁ * (T.ξ : ZMod p)) ≠ 0)
  · right
    have hsₑ : (T.eStep : ZMod p) ≠ 0 := by
      have hd := congrArg (fun a : ℤ => (a : ZMod p)) T.eStep_spec
      push_cast at hd
      exact right_ne_zero_of_mul (hd ▸ hq')
    have hdeg : (T.frameRight p γ₁ γ₂).natDegree = 1 :=
      Polynomial.natDegree_linear
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₃) hq') he') hs') hsₑ)
    exact fun hz => by simp [hz] at hdeg

end Slice

/-- A prescribed nonzero direction in an invertible frame gives a nonzero
linear form on the frame coordinates. -/
theorem exists_line_form {F : Type*} [CommRing F] [IsDomain F]
    (a₁ a₂ b₁ b₂ d₁ d₂ : F) (hdet : a₁ * b₂ - a₂ * b₁ ≠ 0)
    (hd : d₁ ≠ 0 ∨ d₂ ≠ 0) :
    ∃ γ₁ γ₂ : F, (γ₁ ≠ 0 ∨ γ₂ ≠ 0) ∧
      ∀ j u : F, d₁ * (j * a₂ + u * b₂) - d₂ * (j * a₁ + u * b₁) = 0 →
        γ₁ * j + γ₂ * u = 0 := by
  refine ⟨d₁ * a₂ - d₂ * a₁, d₁ * b₂ - d₂ * b₁, ?_, ?_⟩
  · by_contra! h
    have h₁ : d₁ * (a₁ * b₂ - a₂ * b₁) = 0 := by
      linear_combination -b₁ * h.1 + a₁ * h.2
    have h₂ : d₂ * (a₁ * b₂ - a₂ * b₁) = 0 := by
      linear_combination -b₂ * h.1 + a₂ * h.2
    exact hd.elim (fun hz => (mul_ne_zero hz hdet) h₁) (fun hz => (mul_ne_zero hz hdet) h₂)
  · intro j u hz
    linear_combination hz


end

end KcChangedInterval
