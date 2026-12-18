import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

open Polynomial
namespace FTriangleTwin.Cartier

abbrev K := ZMod 3
noncomputable def G : Polynomial K := X^3+X*(2:Polynomial K)^3+X^2*(2:Polynomial K)^3

theorem g_monic : G.Monic := by
  unfold G
  monicity!

theorem g_degree : G.natDegree=3 := by
  unfold G
  compute_degree!

theorem derivative_lc : (derivative G).leadingCoeff = 1 := by
  have he : derivative G = X+2 := by
    unfold G
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_X,
      derivative_ofNat, mul_zero, zero_add, add_zero, mul_one]
    have h8 : (2:Polynomial K)^3=2 := by
      simpa only [map_pow, map_ofNat] using
        congrArg (C : K → Polynomial K) (show (2:K)^3=2 by decide)
    change C (3:K)*X^2 + 1*2^3 + C (2:K)*X^1*2^3 = X+2
    rw [show (3:K)=0 by decide, map_zero, zero_mul, zero_add, h8]
    simp only [pow_one, one_mul]
    rw [map_ofNat]
    have h4 : (4:Polynomial K)=1 := by
      simpa only [map_ofNat, map_one] using
        congrArg (C : K → Polynomial K) (show (4:K)=1 by decide)
    linear_combination X*h4
  rw [he]
  exact (by monicity! : (X+(2:Polynomial K)).Monic).leadingCoeff

theorem bad_lc :
    (derivative G).leadingCoeff ≠
      -(X * ((2:Polynomial K)/EuclideanDomain.gcd 2 2)^3 -
        ((2:Polynomial K)/EuclideanDomain.gcd 2 2)^3).leadingCoeff := by
  rw [EuclideanDomain.gcd_self]
  have h2 : (2:Polynomial K) ≠ 0 := by
    intro h
    have hc := congrArg (fun P : Polynomial K => P.coeff 0) h
    norm_num [K] at hc
    exact (by decide : (2:K) ≠ 0) hc
  rw [EuclideanDomain.div_self h2, one_pow, mul_one, derivative_lc]
  have hl : (X-(1:Polynomial K)).leadingCoeff=1 :=
    (by monicity! : (X-(1:Polynomial K)).Monic).leadingCoeff
  rw [hl]
  decide

end FTriangleTwin.Cartier

theorem Conjectures.Cuts.Refute9c40c3525400de00d16b46dc : ¬ (by
  classical
  exact (
  let poly3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monic3 : ∀ (k : ℕ), (Fin k → ZMod 3) → Polynomial (ZMod 3) :=
    fun k c => Polynomial.X ^ k + poly3 k c;
  let monicSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (monic3 d) Finset.univ;
  let vecSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.image (Fin d → ZMod 3) (Polynomial (ZMod 3)) (Classical.decEq _) (poly3 d) Finset.univ;
  let primeSet3 : ℕ → Finset (Polynomial (ZMod 3)) := fun d =>
    @Finset.filter (Polynomial (ZMod 3)) (fun P => Irreducible P) (Classical.decPred _) (monicSet3 d);
  let mu3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if ¬Squarefree F then 0
    else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let lam3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic then 0 else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
  let vonM3 : Polynomial (ZMod 3) → ℝ := fun F =>
    if ¬F.Monic ∨ F.natDegree = 0 then 0 else
      let fac := (UniqueFactorizationMonoid.normalizedFactors F).toFinset;
      if fac.card = 1 then ((∑ p ∈ fac, p.natDegree : ℕ) : ℝ) else 0;
  let chi3 : ZMod 3 → ℤ := fun x => if x = 0 then 0 else if x = 1 then 1 else -1;
  let jacobi3 : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℤ := fun A B =>
    if B = 0 then 0 else
      let Bm : Polynomial (ZMod 3) := Polynomial.C B.leadingCoeff⁻¹ * B;
      if Bm.natDegree = 0 then 1
      else if ¬IsCoprime A Bm then 0
      else ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors Bm).toFinset,
        let e := (UniqueFactorizationMonoid.normalizedFactors Bm).count p;
        let s := chi3 (Polynomial.resultant p (A % p));
        s ^ e;
  let rho3 : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℤ := fun A B =>
    ((-1 : ℤ) ^ (A.natDegree * B.natDegree)) *
      (chi3 A.leadingCoeff ^ B.natDegree) * (chi3 B.leadingCoeff ^ A.natDegree);
  (∀ (n : ℕ) (x y z : Polynomial (ZMod 3)),
    1 ≤ n →
    let G : Polynomial (ZMod 3) := x ^ 3 + Polynomial.X * y ^ 3 + Polynomial.X ^ 2 * z ^ 3;
    G.Monic → G.natDegree = n →
    let cn : ℕ := n * (n + 1) / 2;
    let epsFD : Polynomial (ZMod 3) → ℤ := fun D =>
      ((-1 : ℤ) ^ (cn + n * D.natDegree)) * (chi3 D.leadingCoeff ^ n);
    let muInt : Polynomial (ZMod 3) → ℤ := fun F =>
      if ¬F.Monic ∨ ¬Squarefree F then 0
      else if (UniqueFactorizationMonoid.normalizedFactors F).card % 2 = 0 then 1 else -1;
    ((z = 0 ∧ y = 0) → muInt G = 0) ∧
    ((z = 0 ∧ y ≠ 0) → muInt G = ((-1 : ℤ) ^ (cn + n * y.natDegree)) * (chi3 y.leadingCoeff ^ n) * jacobi3 x y) ∧
    ((z ≠ 0 ∧ y = 0) → muInt G = ((-1 : ℤ) ^ (cn + n * (1 + 3 * z.natDegree))) * (chi3 (-z.leadingCoeff) ^ n) * chi3 (x.coeff 0) * jacobi3 x z) ∧
    (z ≠ 0 →
      let g := EuclideanDomain.gcd y z;
      let r := y / g;
      let s := z / g;
      let w := EuclideanDomain.gcd g s;
      let C := g / w;
      let S := s / w;
      let H₁ := Polynomial.X * s ^ 3 - r ^ 3;
      let E := x * S - C * r ^ 2;
      let U := Polynomial.X * g * s ^ 2 - x * r;
      let D := Polynomial.derivative G;
      D.natDegree = 3 * g.natDegree + H₁.natDegree ∧ D.leadingCoeff = -H₁.leadingCoeff ∧
      muInt G = epsFD D * jacobi3 x g * jacobi3 E H₁ * jacobi3 S H₁ ∧
      ((¬IsCoprime x g ∨ E = 0) → muInt G = 0) ∧
      ((IsCoprime x g ∧ E ≠ 0) → IsCoprime C E ∧ IsCoprime S E ∧ C * H₁ = S * U + r * E ∧
        muInt G = epsFD D * jacobi3 x g * rho3 E H₁ * jacobi3 C E * jacobi3 S E * jacobi3 U E * jacobi3 S H₁))) ∧
  (∀ (k : ℕ) (c : ZMod 3) (X : Polynomial (ZMod 3)),
    1 ≤ k → X.Monic → X.natDegree = 4 * k →
    let Tc : Polynomial (ZMod 3) := Polynomial.X + Polynomial.C c;
    let hc : Polynomial (ZMod 3) := 2 * Tc ^ (12 * k) + Tc ^ 2 + Tc;
    let h₀ := ∑ i ∈ Finset.range (4 * k + 1), Polynomial.C (hc.coeff (3 * i)) * Polynomial.X ^ i;
    let h₁ := ∑ i ∈ Finset.range (4 * k + 1), Polynomial.C (hc.coeff (3 * i + 1)) * Polynomial.X ^ i;
    let Grefl := (h₀ - X) ^ 3 + Polynomial.X * h₁ ^ 3;
    Squarefree Grefl → (UniqueFactorizationMonoid.normalizedFactors Grefl).card % 2 = 0) ∧
  (∀ (F : Polynomial (ZMod 3)) (c : ZMod 3), F.Monic → 1 ≤ F.natDegree →
    let Lc : Polynomial (ZMod 3) := 2 * F - (Polynomial.X - Polynomial.C c) * Polynomial.derivative F;
    Polynomial.resultant F Lc = F.eval c * Polynomial.resultant F (Polynomial.derivative F))
)) := by
  classical
  intro h
  dsimp only at h
  have hz : (2:Polynomial (ZMod 3)) ≠ 0 := by
    intro he
    have hc := congrArg (fun P : Polynomial (ZMod 3) => P.coeff 0) he
    norm_num at hc
    exact (by decide : (2:ZMod 3) ≠ 0) hc
  have hs := h.1 3 Polynomial.X 2 2 (by omega)
    FTriangleTwin.Cartier.g_monic FTriangleTwin.Cartier.g_degree
  have hc := (hs.2.2.2 hz).2.1
  exact FTriangleTwin.Cartier.bad_lc hc
