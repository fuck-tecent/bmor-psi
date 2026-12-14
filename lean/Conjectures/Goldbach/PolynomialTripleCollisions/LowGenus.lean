import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.BLFourModels
import Conjectures.Goldbach.PolynomialTripleCollisions.CurveTools
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationFields
import Conjectures.Goldbach.PolynomialTripleCollisions.Surface

-- BLZeroBezout
section
namespace BLZero

open Polynomial
open scoped Classical
noncomputable section

variable {H : Type*} [Field H] [Algebra ℚ H]

theorem alg_value {x : H} (hx : IsAlgebraic ℚ x) (P : ℚ[X]) :
    IsAlgebraic ℚ (aeval x P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [aeval_monomial]
    exact (isAlgebraic_algebraMap a).mul (hx.pow n)

omit [Algebra ℚ H] in
theorem triple_bezout (A B C : H[X])
    (h : ∀ y : AlgebraicClosure H, aeval y A = 0 → aeval y B = 0 → aeval y C = 0 → False) :
    ∃ a b c : H[X], a * A + b * B + c * C = 1 := by
  let g := EuclideanDomain.gcd A B
  have hco : IsCoprime g C := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed H (AlgebraicClosure H) g C).mpr
    intro y
    by_cases hy : aeval y g = 0
    · right
      obtain ⟨s,hs⟩ : g ∣ A := EuclideanDomain.gcd_dvd_left A B
      obtain ⟨t,ht⟩ : g ∣ B := EuclideanDomain.gcd_dvd_right A B
      exact h y (by rw [hs,map_mul,hy,zero_mul]) (by rw [ht,map_mul,hy,zero_mul])
    · exact Or.inl hy
  obtain ⟨u,v,he⟩ := hco
  refine ⟨u * EuclideanDomain.gcdA A B, u * EuclideanDomain.gcdB A B, v, ?_⟩
  rw [← he]
  unfold g
  rw [EuclideanDomain.gcd_eq_gcd_ab]
  ring

theorem gradient (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    {n : H} (hn : Transcendental ℚ n) (x y z : H[X])
    (he : aeval x P + aeval y P - aeval z P = C n) :
    ∃ a b c : H[X], a * aeval x (derivative P) + b * aeval y (derivative P) +
      c * (-aeval z (derivative P)) = 1 := by
  let L := AlgebraicClosure H
  apply triple_bezout
  intro t h₁ h₂ h₃
  rw [map_neg, neg_eq_zero] at h₃
  let φ := (aeval t : H[X] →ₐ[H] L).restrictScalars ℚ
  have hc (u : H[X]) (hu : aeval t (aeval u (derivative P)) = 0) :
      IsAlgebraic ℚ (φ u) :=
    ⟨derivative P, derivative_ne_zero.mpr (by omega), by rw [aeval_algHom_apply]; exact hu⟩
  have hN := ((alg_value (hc x h₁) P).add (alg_value (hc y h₂) P)).sub (alg_value (hc z h₃) P)
  rw [aeval_algHom_apply, aeval_algHom_apply, aeval_algHom_apply, ← map_add, ← map_sub, he] at hN
  change IsAlgebraic ℚ (aeval t (C n)) at hN
  rw [aeval_C] at hN
  exact hn ((isAlgebraic_algebraMap_iff (algebraMap H L).injective).mp hN)

theorem factors {R : Type*} [CommRing R] {A B C x y z u v w : R}
    (hb : ∃ a b c, a * A + b * B + c * C = 1)
    (h : A*x + B*y + C*z = 0) (h' : A*u + B*v + C*w = 0) :
    ∃ s, y*w - z*v = A*s ∧ z*u - x*w = B*s ∧ x*v - y*u = C*s := by
  obtain ⟨a,b,c,he⟩ := hb
  refine ⟨a*(y*w-z*v) + b*(z*u-x*w) + c*(x*v-y*u), ?_, ?_, ?_⟩
  · linear_combination (z*v-y*w)*he + (b*w-c*v)*h + (c*y-b*z)*h'
  · linear_combination (x*w-z*u)*he + (c*u-a*w)*h + (a*z-c*x)*h'
  · linear_combination (y*u-x*v)*he + (a*v-b*u)*h + (b*x-a*y)*h'

end
end BLZero
end

-- BLZeroMinors
section
namespace BLZero

open Polynomial
noncomputable section
variable {H : Type*} [Field H] [Algebra ℚ H]

def coeffD (d : Derivation ℚ H H) : Derivation ℚ H[X] H[X] :=
  PolynomialModule.equivPolynomialSelf.toLinearMap.compDer d.mapCoeffs

theorem coeffD_coeff (d : Derivation ℚ H H) (x : H[X]) (i : ℕ) :
    (coeffD d x).coeff i = d (x.coeff i) := rfl

theorem coeffD_natDegree (d : Derivation ℚ H H) (x : H[X]) :
    (coeffD d x).natDegree ≤ x.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeffD_coeff, coeff_eq_zero_of_natDegree_lt hi, map_zero]

theorem coeffD_C (d : Derivation ℚ H H) (n : H) : coeffD d (C n) = C (d n) := by
  ext i
  rw [coeffD_coeff, coeff_C, coeff_C]
  split <;> simp

theorem eval_coeffD (d : Derivation ℚ H H) (x : H[X]) (u : H) :
    d (x.eval u) = (coeffD d x).eval u + (derivative x).eval u * d u := by
  rw [d.apply_eval_eq, smul_eq_mul]
  congr 1
  change _ = (PolynomialModule.equivPolynomial (d.mapCoeffs x)).eval u
  have hm := PolynomialModule.aeval_equivPolynomial (d.mapCoeffs x) u
  rw [Polynomial.coe_aeval_eq_eval] at hm
  rw [hm]
  congr 1
  ext i
  rfl

theorem guard (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (x y z : H[X]) (d : Derivation ℚ H H) (hp : 0 < x.natDegree)
    (hy : y.natDegree ≤ x.natDegree) (hz : z.natDegree ≤ x.natDegree)
    (s : H[X]) (he : derivative y * coeffD d z - derivative z * coeffD d y =
      aeval x (derivative P) * s) : s = 0 := by
  have hA : 2*x.natDegree ≤ (aeval x (derivative P)).natDegree := by
    rw [← aeval_map_algebraMap H x (derivative P), ← comp_eq_aeval, natDegree_comp,
      natDegree_map, natDegree_derivative]
    exact Nat.mul_le_mul_right _ (by omega)
  by_contra hs
  have hne : aeval x (derivative P) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hA
    omega
  have hb := natDegree_sub_le (derivative y * coeffD d z) (derivative z * coeffD d y)
  have hb' := hb.trans (max_le_max
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_derivative_le y) (coeffD_natDegree d z)))
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_derivative_le z) (coeffD_natDegree d y))))
  rw [he, natDegree_mul hne hs] at hb'
  omega

theorem zero_minor (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    {n : H} (hn : Transcendental ℚ n) (x y z : H[X])
    (he : aeval x P + aeval y P - aeval z P = C n)
    (d : Derivation ℚ H H) (hdn : d n = 0) :
    derivative x * coeffD d y - derivative y * coeffD d x = 0 := by
  have hder (D : Derivation ℚ H[X] H[X]) (h : D (C n) = 0) :
      aeval x (derivative P) * D x + aeval y (derivative P) * D y +
      (-aeval z (derivative P)) * D z = 0 := by
    have hh := (congrArg D he).trans h
    simp only [map_neg, map_add, Derivation.map_aeval, smul_eq_mul, sub_eq_add_neg] at hh
    rw [neg_mul]
    exact hh
  have h₀ := hder (derivative'.restrictScalars ℚ) derivative_C
  have h₁ := hder (coeffD d) (by rw [coeffD_C, hdn, map_zero])
  obtain ⟨s,hs,hs',hs''⟩ := factors (gradient P hd hn x y z he) h₀ h₁
  change derivative y * coeffD d z - derivative z * coeffD d y =
    aeval x (derivative P) * s at hs
  change derivative z * coeffD d x - derivative x * coeffD d z =
    aeval y (derivative P) * s at hs'
  change derivative x * coeffD d y - derivative y * coeffD d x =
    (-aeval z (derivative P)) * s at hs''
  by_cases h : x.natDegree = 0 ∧ y.natDegree = 0
  · rw [derivative_of_natDegree_zero h.1,
      derivative_of_natDegree_zero h.2, zero_mul, zero_mul, sub_zero]
  have hzero : s = 0 := by
    by_cases mx : y.natDegree ≤ x.natDegree ∧ z.natDegree ≤ x.natDegree
    · exact guard P hd x y z d (by omega) mx.1 mx.2 s hs
    by_cases my : z.natDegree ≤ y.natDegree ∧ x.natDegree ≤ y.natDegree
    · exact guard P hd y z x d (by omega) my.1 my.2 s hs'
    have hneg : -s = 0 := by
      apply guard P hd z x y d (by omega) (by omega) (by omega)
      rw [hs'', neg_mul, mul_neg]
    exact neg_eq_zero.mp hneg
  rw [hs'', hzero, mul_zero]

end
end BLZero
end

-- BLZeroArc
section
namespace BLZero
open Polynomial OAI.NumberTheory.Transcendence.Fields
noncomputable section

variable {F H : Type} [Field F] [Field H] [CharZero F] [CharZero H]
    [Algebra ℚ F] [Algebra ℚ H] [Algebra F H] [IsScalarTower ℚ F H]

omit [CharZero H] in
theorem eval_minor (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    {n : H} (hn : Transcendental ℚ n) (x y z : H[X])
    (he : aeval x P + aeval y P - aeval z P = C n)
    (d : Derivation ℚ H H) (hdn : d n = 0) (u : H) :
    (derivative x).eval u * d (y.eval u) - (derivative y).eval u * d (x.eval u) = 0 := by
  have h := congrArg (Polynomial.eval u) (zero_minor P hd hn x y z he d hdn)
  rw [eval_sub, eval_mul, eval_mul, eval_zero] at h
  rw [eval_coeffD d y, eval_coeffD d x]
  linear_combination h

theorem arc (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    {n : F} (hn : Transcendental ℚ n) (u : H) (hu : Transcendental F u)
    (x : Fin 3 → H) (hi : AlgebraicIndependent ℚ x)
    (he : aeval (x 0) P + aeval (x 1) P - aeval (x 2) P = algebraMap F H n)
    (p : Fin 3 → F[X]) (hp : ∀ i, aeval u (p i) = x i) :
    ∀ i, ∃ a : F, algebraMap F H a = x i := by
  have heF : aeval (p 0) P + aeval (p 1) P - aeval (p 2) P = C n := by
    apply (transcendental_iff_injective.mp hu)
    let φ := (aeval u : F[X] →ₐ[F] H).restrictScalars ℚ
    change φ _ = φ _
    rw [map_sub, map_add, ← aeval_algHom_apply, ← aeval_algHom_apply, ← aeval_algHom_apply]
    change aeval (aeval u (p 0)) P + aeval (aeval u (p 1)) P -
      aeval (aeval u (p 2)) P = aeval u (C n)
    rw [hp, hp, hp, aeval_C]
    exact he
  let ψ := Polynomial.mapAlgHom (IsScalarTower.toAlgHom ℚ F H)
  have heH : aeval (ψ (p 0)) P + aeval (ψ (p 1)) P -
      aeval (ψ (p 2)) P = C (algebraMap F H n) := by
    rw [aeval_algHom_apply, aeval_algHom_apply, aeval_algHom_apply, ← map_add,
      ← map_sub, heF]
    change (C n).map (algebraMap F H) = _
    rw [map_C]
  have hnH : Transcendental ℚ (algebraMap F H n) :=
    (transcendental_algebraMap_iff (algebraMap F H).injective).mpr hn
  let b (i : Fin 3) := aeval (x i) (derivative P)
  have hb : b 2 ≠ 0 := fun h => hi.transcendental 2
    ⟨derivative P, derivative_ne_zero.mpr (by omega), h⟩
  have hminor (v : Fin 3 → H) (hv : b 0 * v 0 + b 1 * v 1 - b 2 * v 2 = 0) :
      aeval u (derivative (p 0)) * v 1 - aeval u (derivative (p 1)) * v 0 = 0 := by
    obtain ⟨d, hd'⟩ := exists_derivation hi v
    have hz : d (algebraMap F H n) = 0 := by
      rw [← he]
      simp only [map_sub, map_add, Derivation.map_aeval, smul_eq_mul, hd']
      exact hv
    have h := eval_minor P hd hnH _ _ _ heH d hz u
    change (derivative ((p 0).map (algebraMap F H))).eval u *
      d (((p 1).map (algebraMap F H)).eval u) -
      (derivative ((p 1).map (algebraMap F H))).eval u *
      d (((p 0).map (algebraMap F H)).eval u) = 0 at h
    simp only [derivative_map, eval_map_algebraMap, hp, hd'] at h
    exact h
  have h0 : derivative (p 0) = 0 := by
    have h := hminor ![0,b 2,b 1] (by simp [mul_comm])
    change _ * b 2 - _ * (0:H) = 0 at h
    rw [mul_zero, sub_zero] at h
    apply (transcendental_iff_injective.mp hu)
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_right hb
  have h1 : derivative (p 1) = 0 := by
    have h := hminor ![b 2,0,b 0] (by simp [mul_comm])
    change _ * (0:H) - _ * b 2 = 0 at h
    rw [mul_zero, zero_sub, neg_eq_zero] at h
    apply (transcendental_iff_injective.mp hu)
    rw [map_zero]
    exact (mul_eq_zero.mp h).resolve_right hb
  have h2 : derivative (p 2) = 0 := by
    let D : Derivation ℚ F[X] F[X] := derivative'.restrictScalars ℚ
    have h := congrArg D heF
    simp only [map_sub, map_add, Derivation.map_aeval, smul_eq_mul] at h
    change aeval (p 0) (derivative P) * derivative (p 0) +
      aeval (p 1) (derivative P) * derivative (p 1) -
      aeval (p 2) (derivative P) * derivative (p 2) = derivative (C n) at h
    rw [h0, h1, mul_zero, mul_zero, add_zero, derivative_C, zero_sub, neg_eq_zero] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    intro h'
    apply hb
    let φ := (aeval u : F[X] →ₐ[F] H).restrictScalars ℚ
    change aeval (x 2) (derivative P) = 0
    rw [← hp 2]
    change aeval (φ (p 2)) (derivative P) = 0
    rw [aeval_algHom_apply, h', map_zero]
  intro i
  have h : derivative (p i) = 0 := by fin_cases i <;> assumption
  exact ⟨(p i).coeff 0, by rw [← hp, eq_C_of_derivative_eq_zero h, aeval_C, coeff_C]; simp⟩

end
end BLZero
end

-- BLZeroParameter
section
namespace BLZero
open BLFour Polynomial
noncomputable section

variable {F H : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Field H] [Algebra F H] [IsCurve F H] [FunctionFieldTheory F]

theorem parameter (hg : genus F H = 0) (P : Place F H) :
    ∃ u : H, poles F u = Finsupp.single P 1 := by
  apply P.exists_poles_single_of_jump zero_le_one
  have h0 := ell_genus_zero hg (D := Finsupp.single P (1 - 1))
    (by rw [deg_single]; decide)
  have h1 := ell_genus_zero hg (D := Finsupp.single P 1)
    (by rw [deg_single]; decide)
  rw [deg_single] at h0 h1
  omega

theorem ord_param {P : Place F H} {u : H} (hu : poles F u = Finsupp.single P 1) :
    P.ord u = -1 := by
  have h : poles F u P = 1 := by rw [hu, Finsupp.single_eq_same]
  rw [poles_apply] at h
  omega

theorem reg_param {P Q : Place F H} {u : H} (hu : poles F u = Finsupp.single P 1)
    (hne : Q ≠ P) : Q.Reg u := by
  rw [← poles_apply_eq_zero, hu, Finsupp.single_eq_of_ne hne]

theorem polynomial_at {P : Place F H} {u : H} (hu : poles F u = Finsupp.single P 1)
    (y : H) (hy : ∀ Q : Place F H, Q ≠ P → Q.Reg y)
    (n : ℕ) (hn : -(n : ℤ) ≤ P.ord y) : ∃ p : F[X], aeval u p = y := by
  induction n generalizing y with
  | zero =>
    obtain ⟨a, ha⟩ := constant_of_reg (K := F) (x := y) (by
      intro Q
      by_cases e : Q = P
      · subst Q
        simpa [Place.Reg] using hn
      exact hy Q e)
    exact ⟨C a, by rw [aeval_C, ha]⟩
  | succ n ih =>
    by_cases hzero : y = 0
    · exact ⟨0, by rw [map_zero,hzero]⟩
    have hou := ord_param hu
    have hnu := P.ne_zero_of_ord_ne (x := u) (by omega)
    let r := u^(n+1)
    have hr : P.ord r = -((n+1 : ℕ) : ℤ) := by
      rw [show r = _ from rfl, P.ord_pow, hou, mul_neg_one]
    have hr0 : r ≠ 0 := pow_ne_zero _ hnu
    have hreg : P.Reg (y/r) := by
      rw [Place.Reg, P.ord_div hzero hr0, hr]
      omega
    let a := P.res (y/r)
    let t := y - algebraMap F H a * r
    have ht (Q : Place F H) (h : Q ≠ P) : Q.Reg t :=
      Q.reg_sub (hy Q h) (Q.reg_mul (Q.reg_algebraMap a) (Q.reg_pow (reg_param hu h) _))
    have hm : -(n : ℤ) ≤ P.ord t := by
      have hv : P.Van (t/r) := by
        dsimp only [t]
        rw [sub_div, mul_div_cancel_right₀ _ hr0]
        exact P.van_sub_res hreg
      by_cases ht0 : t = 0
      · rw [ht0, P.ord_zero]
        omega
      have hpos := (P.van_iff (div_ne_zero ht0 hr0)).mp hv
      rw [P.ord_div ht0 hr0, hr] at hpos
      omega
    obtain ⟨p, hp⟩ := ih t ht hm
    exact ⟨p + C a * X^(n+1), by
      rw [map_add, map_mul, hp, aeval_C, map_pow, aeval_X]
      exact sub_add_cancel _ _⟩

theorem two_poles (hg : genus F H = 0) (P Q : Place F H) (hne : Q ≠ P) :
    ∃ t : H, poles F t = Finsupp.single P 1 ∧ poles F t⁻¹ = Finsupp.single Q 1 := by
  obtain ⟨u, hu⟩ := parameter hg P
  have hnc := P.nonconstant_of_ord_ne (x := u) (by rw [ord_param hu]; decide)
  have hd : (fdeg F u : ℤ) = 1 := by rw [← deg_poles, hu, deg_single]
  let a := Q.res u
  refine ⟨u - algebraMap F H a, by rw [poles_sub_C, hu], ?_⟩
  change fiberDiv u (some a) = _
  symm
  apply eq_of_le_of_deg_eq
  · apply (single_le_divisor (fiberDiv_nonneg _ _)).mpr
    exact Int.add_one_le_iff.mpr (hnc.fiberDiv_pos.mpr (Q.value_eq_some (reg_param hu hne)))
  · rw [deg_single, deg_fiberDiv, hd]

end
end BLZero
end

-- BLZero
section
namespace BLZero
open BLFour BLRowDeriv BLRowCert Polynomial IntermediateField
noncomputable section

variable {F H J : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Field H] [CharZero H] [Algebra F H] [IsCurve F H]

theorem pole_bound [FunctionFieldTheory F] {P : Place F H} {t x : H}
    (hp : poles F t = Finsupp.single P 1) (hx : P.ord x < 0)
    (v : AbsoluteValue H ℝ) (hv : IsNonarchimedean v)
    (ht : ∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1) (hb : v x ≤ 1) :
    v t ≤ 1 := by
  let : Nonempty (Place F H) := ⟨P⟩
  obtain ⟨Q,hQ⟩ := BLPlaceAbs.center v hv ht
  by_cases e : Q = P
  · subst Q
    have ho := ord_param hp
    have hn := P.ne_zero_of_ord_ne (x := t) (by omega)
    have hx' := P.ne_zero_of_ord_ne hx.ne
    have h := hQ (t/x) ((P.reg_div_iff hn hx').mpr (by omega))
    rw [map_div₀, div_le_one (v.pos hx')] at h
    exact h.trans hb
  · exact hQ t (reg_param hp e)

theorem derivative_nonzero (D : Derivation F H H) (y : H) (hy : D y = 1)
    {t : H} (ht : F⟮t⟯ = ⊤) : D t ≠ 0 := by
  intro h
  have hz (x : H) (hx : x ∈ F⟮t⟯) : D x = 0 := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      have : x = t := hx
      rwa [this]
    | algebraMap x => exact D.map_algebraMap x
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
    | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
  exact zero_ne_one ((hz y (by rw [ht]; exact IntermediateField.mem_top)).symm.trans hy)

variable [Algebra ℚ F] [Algebra ℚ H] [IsScalarTower ℚ F H]

theorem second_pole [FunctionFieldTheory F] {x : Fin 3 → H} (k : Fin 3)
    (hk : Nonconstant F (x k)) (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (hi : AlgebraicIndependent ℚ x) (n : F) (hn : Transcendental ℚ n)
    (he : BLJacSurface.level P (x 0) (x 1) (x 2) = algebraMap F H n)
    (hg : genus F H = 0) (A : Place F H) :
    ∃ B : Place F H, B ≠ A ∧ ∃ b, B.ord (x b) < 0 := by
  by_contra! h
  obtain ⟨u, hu⟩ := parameter hg A
  have ht := A.nonconstant_of_ord_ne (x := u) (by rw [ord_param hu]; decide)
  have hp (i : Fin 3) : ∃ p : F[X], aeval u p = x i :=
    polynomial_at hu (x i) (fun B hB => h B hB i) (-A.ord (x i)).toNat (by omega)
  choose p hp using hp
  exact hk (arc P hd hn u ht.transcendental x hi he p hp k)

theorem available [Fintype J] [DecidableEq J] {x : Fin 3 → H} {j : J → Fin 3}
    (hz : IsTranscendenceBasis F (x ∘ j)) (hc : Fintype.card J = 1)
    (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (hi : AlgebraicIndependent ℚ x) (n : F) (hn : Transcendental ℚ n)
    (he : BLJacSurface.level P (x 0) (x 1) (x 2) = algebraMap F H n)
    (hg : genus F H = 0) : Available x j hz := by
  have := functionFieldTheory F
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  have h0 : Nonconstant F (x (j i)) := nonconstant_iff_transcendental.mpr (hz.1.transcendental i)
  obtain ⟨A,hA⟩ := h0.exists_pole
  obtain ⟨B,hBA,b,hB⟩ := second_pole (j i) h0 P hd hi n hn he hg A
  obtain ⟨t,ht,ht'⟩ := two_poles hg A B hBA
  have hnc := A.nonconstant_of_ord_ne (x := t) (by rw [ord_param ht]; decide)
  have hgen : F⟮t⟯ = ⊤ := by
    apply (fdeg_eq_one_iff hnc).mp
    apply Int.ofNat_inj.mp
    rw [← deg_poles, ht, deg_single, Nat.cast_one]
  have hd' : partialD hz i t ≠ 0 := derivative_nonzero (partialD hz i) ((x ∘ j) i)
    (by rw [partial_apply, ite_eq_left rfl]) hgen
  refine ⟨0, Fin.elim0, fun ε hε => ⟨1, 0, by decide, by simpa using hε,
    partialD hz i t / t, div_ne_zero hd' hnc.ne_zero, ?_⟩⟩
  intro v hv _ u hu hb R _ hd
  have hu' : u → v t = 1 := by
    intro h
    have h1 := pole_bound ht hA v hv (hu h) (hb h (j i))
    have h2 := pole_bound ht' hB v hv (hu h) (hb h b)
    rw [map_inv₀, inv_le_one₀ (v.pos hnc.ne_zero)] at h2
    exact le_antisymm h1 h2
  have h := hd (fun _ => t) (fun h _ => hu' h)
  rw [Matrix.det_eq_elem_of_card_eq_one hc i, Matrix.of_apply] at h
  simpa only [pow_one, charge, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one] using h

end
end BLZero
end

-- BLGenusOne
section
namespace BLGenusOne
open BLFour BLRowCert BLRowDeriv BLJacElliptic
open scoped IntermediateField
noncomputable section

variable {F H J σ : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Field H] [CharZero H] [Algebra F H] [Algebra ℚ H] [IsCurve F H]

omit [IsCurve F H] [IsAlgClosed F] [CharZero F] in
theorem active (D : Derivation ℚ H H) (z : H)
    (hc : ∀ a : F, D (algebraMap F H a) = 0) (hz : D z = 1)
    {x y : H} {a b : F} (hy : y ≠ 0)
    (he : y^2 = x^3 + algebraMap F H a * x + algebraMap F H b)
    (hg : F⟮x,y⟯ = ⊤) : D x ≠ 0 := by
  intro hx
  have hh := dCurve D _ _ x y (hc a) (hc b) he
  rw [hx, mul_zero] at hh
  have hdy := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) hy)
  have hu : z ∈ F⟮x,y⟯ := by rw [hg]; trivial
  have h : D z = 0 := by
    clear hz
    induction hu using IntermediateField.adjoin_induction with
    | mem w hw =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> assumption
    | algebraMap c => exact hc c
    | add u v _ _ h₁ h₂ => rw [map_add,h₁,h₂,add_zero]
    | inv u _ h => rw [D.leibniz_inv,h,smul_zero]
    | mul u v _ _ h₁ h₂ => rw [D.leibniz,h₁,h₂,smul_zero,smul_zero,add_zero]
  exact one_ne_zero (hz.symm.trans h)

theorem certificate (D : Derivation ℚ H H) (z : H)
    (hc : ∀ a : F, D (algebraMap F H a) = 0) (hz : D z = 1)
    (hg : genus F H = 1) :
    ∃ f : H, f ≠ 0 ∧ ∀ v : AbsoluteValue H ℝ, IsNonarchimedean v →
      (∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1) →
      ∀ R : ℝ, 0 ≤ R →
      ((∀ y, v (D y) ≤ R * v y) → v f ≤ R^12) ∧
      ((∀ a : F, a ≠ 0 → v (algebraMap F H a) = 1) →
       (∀ y, v y = 1 → v (D y) ≤ R) → v f ≤ R^12) := by
  obtain ⟨x,y,a,b,hx,hy,hd,he,hm,_,_⟩ := cubic_model hg
  let φ := algebraMap F H
  have hx' := active D z hc hz hy.ne_zero he hm
  have hs : slope (φ a) x ≠ 0 := by
    intro h
    have hh := dSlope D (φ a) x (hc a)
    rw [h,map_zero] at hh
    exact mul_ne_zero (mul_ne_zero (by norm_num : (6:H) ≠ 0) hx.ne_zero) hx' hh.symm
  have hid : discr (φ a) (φ b) = φ (4*a^3+27*b^2) := by
    have h4 : φ 4 = 4 := by simpa using map_natCast φ 4
    have h27 : φ 27 = 27 := by simpa using map_natCast φ 27
    simp [discr,h4,h27]
  have hd' : discr (φ a) (φ b) ≠ 0 := by
    rw [hid]
    exact (map_ne_zero_iff _ φ.injective).mpr hd
  refine ⟨cert D (φ a) (φ b) x y,cert_ne_zero D _ _ _ _ hd' hy.ne_zero hx',?_⟩
  intro v hv ht R hR
  refine ⟨global_bound v hv ht D _ _ _ _ (hc a) (hc b) he hy.ne_zero hs R hR,?_⟩
  intro htF hu
  have h₁ (u : F) : v (φ u) ≤ 1 := by
    by_cases h : u = 0
    · simp [h]
    exact (htF _ h).le
  exact unit_bound v hv ht D _ _ _ _ (hc a) (hc b) he hy.ne_zero
    (h₁ a) (h₁ b) (by rw [hid]; exact htF _ hd) R hu

theorem available [Fintype J] [DecidableEq J] (x : σ → H) (j : J → σ)
    (hz : IsTranscendenceBasis F (x ∘ j)) (hj : Fintype.card J = 1)
    (hg : genus F H = 1) : Available x j hz := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let D := (partialD hz i).restrictScalars ℚ
  have h₁ : ∀ b : F, D (algebraMap F H b) = 0 :=
    fun b => (partialD hz i).map_algebraMap b
  have h₂ : D ((x ∘ j) i) = 1 := by
    change partialD hz i ((x ∘ j) i) = 1
    rw [partial_apply,ite_eq_left rfl]
  obtain ⟨f,hf,hu⟩ := certificate D _ h₁ h₂ hg
  refine ⟨0,Fin.elim0,fun ε hε => ⟨12,0,by decide,by simpa, f,hf,?_⟩⟩
  intro v hv ht u hb _ R hR hD
  simp only [charge, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
  obtain ⟨hfull,hunit⟩ := hu v hv ht R hR
  by_cases h : u
  · apply hunit (hb h)
    intro y hy
    have he := BLHighCert.test_one (hz := hz) hj i v u R hD y (fun _ => hy)
    rw [hy,mul_one] at he
    exact he
  · exact hfull (fun y => BLHighCert.test_one (hz := hz) hj i v u R hD y
      (fun hu => (h hu).elim))

end
end BLGenusOne
end
