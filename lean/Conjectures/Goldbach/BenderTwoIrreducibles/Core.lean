import Mathlib

open scoped BigOperators

namespace BenderCore

/-- Total degree of a bivariate polynomial `F ∈ R[X][Y]`. -/
noncomputable def totalDeg {R : Type*} [Semiring R] (F : Polynomial (Polynomial R)) : ℕ :=
  F.support.sup (fun j => j + (F.coeff j).natDegree)

/-- Evaluation of `F ∈ R[X][Y]` at `(x, y) : R × R`. -/
noncomputable def evalBiv {R : Type*} [CommRing R] (F : Polynomial (Polynomial R)) (x y : R) : R :=
  (F.map (Polynomial.evalRingHom x)).eval y

/-- Base change of `F ∈ k[X][Y]` to `(AlgebraicClosure k)[X][Y]`. -/
noncomputable def liftBiv {k : Type*} [Field k] (F : Polynomial (Polynomial k)) :
    Polynomial (Polynomial (AlgebraicClosure k)) :=
  F.map (Polynomial.mapRingHom (algebraMap k (AlgebraicClosure k)))

/-- Polynomial `P(Y) - T` in `(RatFunc K)[Y]` where `P ∈ k[Y]` and `K = AlgebraicClosure k`. -/
noncomputable def pencilSubT {k : Type*} [Field k] (P : Polynomial k) :
    Polynomial (RatFunc (AlgebraicClosure k)) :=
  (P.map (algebraMap k (AlgebraicClosure k))).map RatFunc.C - Polynomial.C RatFunc.X

/-- Polynomial `P(Y) + T` in `(RatFunc K)[Y]` where `P ∈ k[Y]` and `K = AlgebraicClosure k`. -/
noncomputable def pencilAddT {k : Type*} [Field k] (P : Polynomial k) :
    Polynomial (RatFunc (AlgebraicClosure k)) :=
  (P.map (algebraMap k (AlgebraicClosure k))).map RatFunc.C + Polynomial.C RatFunc.X

/-- Geometric Galois group transitivity on all `n! * (n-1)!` ordered root-pairs
of `(G(Y) - T, H(Y) + T)` in `L = AlgebraicClosure (RatFunc (AlgebraicClosure (ZMod q)))`. -/
def TransitiveRootTuple (n q : ℕ) [Fact q.Prime] (G H : Polynomial (ZMod q)) : Prop :=
  let K := AlgebraicClosure (ZMod q)
  let L := AlgebraicClosure (RatFunc K)
  ∃ (rG : Fin n → L) (rH : Fin (n - 1) → L),
    Function.Injective rG ∧
    Function.Injective rH ∧
    (pencilSubT G).map (algebraMap (RatFunc K) L) =
      Finset.prod Finset.univ (fun i : Fin n => Polynomial.X - Polynomial.C (rG i)) ∧
    (pencilAddT H).map (algebraMap (RatFunc K) L) =
      Finset.prod Finset.univ (fun j : Fin (n - 1) => Polynomial.X - Polynomial.C (rH j)) ∧
    ∀ (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))),
      ∃ φ : L ≃ₐ[RatFunc K] L,
        (∀ i : Fin n, φ (rG i) = rG (σ i)) ∧
        (∀ j : Fin (n - 1), φ (rH j) = rH (τ j))

/-- A pair of ordered root tuples `(ρG, ρH)` of `(G - t, H + t)` in `K = AlgebraicClosure (ZMod q)`
realizes the Frobenius pattern `γ = (σ, τ)`. -/
def IsFrobPattern {n q : ℕ} [Fact q.Prime] (G H : Polynomial (ZMod q)) (t : ZMod q)
    (γ : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1)))
    (ρG : Fin n → AlgebraicClosure (ZMod q))
    (ρH : Fin (n - 1) → AlgebraicClosure (ZMod q)) : Prop :=
  let K := AlgebraicClosure (ZMod q)
  Function.Injective ρG ∧
  Function.Injective ρH ∧
  ((G - Polynomial.C t).map (algebraMap (ZMod q) K)) =
    Finset.prod Finset.univ (fun i : Fin n => Polynomial.X - Polynomial.C (ρG i)) ∧
  ((H + Polynomial.C t).map (algebraMap (ZMod q) K)) =
    Finset.prod Finset.univ (fun j : Fin (n - 1) => Polynomial.X - Polynomial.C (ρH j)) ∧
  (∀ i : Fin n, (ρG i) ^ q = ρG (γ.1 i)) ∧
  (∀ j : Fin (n - 1), (ρH j) ^ q = ρH (γ.2 j))

/-- Number of ordered root-tuple realizations of Frobenius pattern `γ` at parameter `t`. -/
noncomputable def frobPatternCount (n q : ℕ) [Fact q.Prime]
    (G H : Polynomial (ZMod q)) (t : ZMod q)
    (γ : Equiv.Perm (Fin n) × Equiv.Perm (Fin (n - 1))) : ℕ :=
  letI := Classical.dec
  let K := AlgebraicClosure (ZMod q)
  Nat.card {p : (Fin n → K) × (Fin (n - 1) → K) // IsFrobPattern G H t γ p.1 p.2}

end BenderCore
