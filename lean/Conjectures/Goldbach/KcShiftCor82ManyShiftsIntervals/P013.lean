import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P010

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs.
Source SHA256 3b19d7c1a5dd8796fb9e4725b3917c4527ac30ae342d2a6ae8ab8796f590bdb2; Git blob 4df92bfcdcc144ecb83a3b4bd09aabb7570b711a.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Main assembly of KcShiftProp71WeightedCount: interface (KSH)

Karalis--Cleveland, fixed-shift paper v4, Proposition 7.1 (p. 36) and its proof (p. 37 to 38),
which follows Section I.8 of the target paper (Vaughan's identity on rough integers (I.8.1),
Proposition I.8.3 for the Type I part).

The objects `markSet71`, `Aset71`, `Vmass71`, `Ser`, `Sa`, `lhs71`, `main71` are those of the
frozen statement, written as definitions.  The rough parameter of the proof is a number
`ζ'` chosen inside the proof (see scratch/KSH/plan.md, section 8), so the roughness cut `z` is a
free real parameter here.
-/

namespace KcShiftP71

open Finset

section Defs

open Classical

/-! ## The objects of the frozen statement -/

/-- The mark sets `P i` of the frozen statement (up to `⌈exp (2 λ_k)⌉`). -/
noncomputable def markSet71 (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧
    Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))

def InA71 (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71 k lam i)).card = 1)

/-- The set `A` of the frozen statement. -/
noncomputable def Aset71 (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter (InA71 k lam)

/-- `V = ∏ V_i`. -/
noncomputable def Vmass71 (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ)

/-- The number of scales `S ≤ Σ λ_i / log 2 + 3`. -/
noncomputable def Scl71 (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3

noncomputable def Ser (N : ℤ) : ℝ :=
  2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

noncomputable def Sa (N : ℤ) (a : ℕ) : ℝ :=
  Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

/-- The range of `p` and `q` in the frozen statement. -/
noncomputable def rng (x : ℝ) (N : ℤ) : Finset ℕ := Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1)

/-- The left side of Proposition 7.1. -/
noncomputable def lhs71 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset71 k lam, ∑ p ∈ rng x N, ∑ q ∈ rng x N,
    if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
    then Real.log (p : ℝ) * W (q : ℝ) else 0

/-- The main term of Proposition 7.1. -/
noncomputable def main71 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset71 k lam, Sa N a * ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-! ## Rough integers and the sums of Vaughan's identity (I.8.1) -/

/-- `R_z(v)`: the indicator of the integers all of whose prime factors exceed `z`. -/
noncomputable def Rz (z : ℝ) (v : ℕ) : ℝ := if v = 1 ∨ z < (v.minFac : ℝ) then 1 else 0

/-- `ν(d) = μ(d) R_z(d)`. -/
noncomputable def nuz (z : ℝ) (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ) * Rz z d

/-- `c_V(r) = Σ_(ℓ ∣ r, ℓ > V) Λ(ℓ)`. -/
noncomputable def cV (V : ℝ) (r : ℕ) : ℝ :=
  ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => V < (ℓ : ℝ)), ArithmeticFunction.vonMangoldt ℓ

/-- `T₁(F)` of (I.8.1), for `F` supported on `[1, X]`. -/
noncomputable def T1 (X : ℕ) (z U : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (Nat.floor U), nuz z d *
    ∑ g ∈ Finset.Icc 1 X, Rz z g * Real.log (g : ℝ) * F (d * g)

/-- `T₂(F)` of (I.8.1). -/
noncomputable def T2 (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (Nat.floor U), ∑ ℓ ∈ Finset.Icc 1 (Nat.floor V),
    (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) *
      ∑ g ∈ Finset.Icc 1 X, Rz z g * F (d * ℓ * g)

/-- `T₃(F)` of (I.8.1). -/
noncomputable def T3 (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => U < (d : ℝ)),
    ∑ r ∈ (Finset.Icc 1 X).filter (fun r : ℕ => V < (r : ℝ)),
      nuz z d * cV V r * Rz z r * F (d * r)

/-- The function `F` of the proof of Proposition 7.1 (p. 37):
`F(v) = V⁻¹ Σ_(a ∈ A, q prime, a q = v - N) W(q) 1_(J_a)(v)`. -/
noncomputable def F71 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-! ## Parameters of the frozen statement -/

noncomputable def B071 (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ) : ℝ :=
  let F := E + 4 * C - 2 * ζ
  let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F))
  let A₀ := t + 1
  let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2
  max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3))
    (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3)

/-- The hypotheses of the frozen statement on the parameters. -/
def Hyp71 (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧ 0 < C ∧ 0 < E ∧
    0 < E + 4 * C - 2 * ζ ∧ 1 ≤ k ∧ ι * (k : ℝ) > 2 * (E + 4 * C - 2 * ζ) + ϱ

/-- The family conditions of the frozen statement. -/
def Fam71 (x : ℝ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ : ℝ) : Prop :=
  B₀ * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ Real.log x ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))

/-- The conditions on `W` and the intervals in the frozen statement. -/
def WJ71 (x : ℝ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) ∧ (∀ s t : ℝ, s ≤ t → W s ≤ W t) ∧
    (∀ a ∈ Aset71 k lam, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x)

end Defs

/-! ## Block statements -/

/-- (I.8.1): Vaughan's identity on rough integers with cutoffs `U, V ≥ 1`, for every `F`
supported on the integers `v` with `V < v ≤ X`.  This is `VaughanCutoffIdentity` multiplied by
`R_z(v)`, using that `R_z` is completely multiplicative on positive integers. -/
def VaughanRoughStmt : Prop :=
  ∀ (X : ℕ) (z U V : ℝ), 1 ≤ U → 1 ≤ V → ∀ F : ℕ → ℝ,
    (∀ n, F n ≠ 0 → V < (n : ℝ) ∧ 1 ≤ n ∧ n ≤ X) →
    ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * Rz z n * F n =
      T1 X z U F - T2 X z U V F + T3 X z U V F

/-- The left side of (I.8.1) is `V⁻¹` times the left side of Proposition 7.1 up to `O(x^(2/3))`:
the prime powers and the primes `p ≤ z` contribute little (p. 37). -/
def LhsStmt : Prop :=
  ∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < ζ' → ζ' < 1 → 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |Vmass71 k lam * (∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ArithmeticFunction.vonMangoldt n * Rz (Real.exp (Real.log x ^ ζ')) n *
          F71 x N k lam W u v n) - lhs71 x N k lam W u v| ≤ x ^ (2 / 3 : ℝ)

/-- The Type II part (p. 37): `T₃(F) ≪ S x L^(3/2 - C - E/2) log L`, with `U₀ = V₀ = x^(1/10)`
and the rough parameter `ζ' > 1/2`, from Corollary 6.2 (blockII) with `ζβ = ζ'`, `δ = 1/11`. -/
def TypeIIPartStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζ' : ℝ) (k : ℕ), Hyp71 θ₂ ζ ι ϱ C E k →
    max (1 / 2) (max θ₂ ζ) < ζ' → ζ' < 1 → 0 < E + 4 * C - 2 * ζ' →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam (B071 θ₂ ζ ι ϱ C E k) θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (F71 x N k lam W u v)| ≤
      C₀ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)

/-- The Type I part (7.2) (p. 37 to 38; Proposition I.8.3 at the shift): for every fixed `A`,
`T₁(F) - T₂(F) = V⁻¹ Σ_a S_a(N) Σ_(q prime, a q + N ∈ J_a) W(q) + O(x L^(-A))`. -/
def TypeIPartStmt : Prop :=
  ∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 2 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T1 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (F71 x N k lam W u v) -
        T2 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (F71 x N k lam W u v) -
        (1 / Vmass71 k lam) * main71 x N k lam W u v| ≤ C₀ * x * Real.log x ^ (-A)

/-- The trivial case `E + 4C ≤ 1` (plan.md section 8): both sides are `O(x L)` and the error term
is at least `S x L log L`. -/
def TrivialCaseStmt : Prop :=
  ∀ (θ₂ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ C₀ * x * Real.log x

end KcShiftP71

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Reindex.
Source SHA256 7f2f8f5f11712e1a2c3438410a8d9252cf3c86c0ebb7054a7bd269d46903a717; Git blob a732d720da39b1f7dda9ff5669c8b29513e8d983.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-!
# Reindexing double sums by the product (KSH)

`Σ_(d ≤ A) Σ_(g ≤ B) f d g G(d g) = Σ_(n ≤ X) G n Σ_((d, g) ∈ divisorsAntidiagonal n) [d ≤ A, g ≤ B] f d g`
for `G` supported on `[1, X]`.
-/

namespace KcShiftP71

open Finset

theorem sum_sum_mul_eq_sum_antidiag (A B X : ℕ) (f : ℕ → ℕ → ℝ) (G : ℕ → ℝ)
    (hG : ∀ n, G n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    ∑ d ∈ Finset.Icc 1 A, ∑ g ∈ Finset.Icc 1 B, f d g * G (d * g) =
      ∑ n ∈ Finset.Icc 1 X, G n *
        ∑ p ∈ n.divisorsAntidiagonal, (if p.1 ≤ A ∧ p.2 ≤ B then f p.1 p.2 else 0) := by
  classical
  rw [← Finset.sum_product']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => (⟨p.1 * p.2, p⟩ : Σ _ : ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro p hp hne
    have hG0 : G (p.1 * p.2) ≠ 0 := by
      intro h; apply hne; rw [h, mul_zero]
    obtain ⟨h1, h2⟩ := hG _ hG0
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨h1, h2⟩, ?_⟩
    try simp only [true_and]
    omega
  · intro p _ _ q _ _ h
    simp only [Sigma.mk.inj_iff] at h
    exact eq_of_heq h.2
  · intro s hs hne
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hs
    obtain ⟨⟨hn1, hnX⟩, hprod, hn0⟩ := hs
    have hcond : s.2.1 ≤ A ∧ s.2.2 ≤ B := by
      by_contra hc
      apply hne
      rw [if_neg hc, mul_zero]
    have hp1 : 1 ≤ s.2.1 := by
      rcases Nat.eq_zero_or_pos s.2.1 with h | h
      · rw [h, zero_mul] at hprod; omega
      · exact h
    have hp2 : 1 ≤ s.2.2 := by
      rcases Nat.eq_zero_or_pos s.2.2 with h | h
      · rw [h, mul_zero] at hprod; omega
      · exact h
    refine ⟨s.2, ?_, ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hp1, hcond.1⟩, ⟨hp2, hcond.2⟩⟩
    · intro h
      apply hne
      rw [if_pos hcond, ← hprod, mul_comm]
      exact h
    · obtain ⟨n, q⟩ := s
      simp only at hprod
      subst hprod
      rfl
  · intro p hp _
    simp only [Finset.mem_product, Finset.mem_Icc] at hp
    rw [if_pos ⟨hp.1.2, hp.2.2⟩, mul_comm]

end KcShiftP71

end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.SigmaPrimes.
Source SHA256 e1071249ed6c3224115788419ba4026a8dbe889d72dcfa90363c9385dfa5872d; Git blob a4ec544209de50ee8aff3124a61c07ac05644e43.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! The factor `ς(c)` for the primes: for `c = W 1_primes` with `0 ≤ W ≤ 1` and every
`Q ≥ x^(1/2)`, `Σ_(q ≤ Q) |c(q)|² ≤ π(Q) ≤ 2 Q / log Q ≤ 4 Q / log x`, by Chebyshev's upper
bound `π(Q) ≤ (log 4 + 3/5) Q / log Q` for large `Q` (Mathlib, Chebyshev.eventually_primeCounting_le);
so `ς(c) ≤ 2 (log x)^(-1/2)`. -/

namespace KcShiftP71

open Real

theorem sum_sq_le_primeCounting (W : ℝ → ℝ) (hW : ∀ y, 0 ≤ W y ∧ W y ≤ 1) (n : ℕ) :
    ∑ q ∈ Finset.Icc 1 n, ‖(if Nat.Prime q then ((W q : ℝ) : ℂ) else 0)‖ ^ 2 ≤
      (Nat.primeCounting n : ℝ) := by
  classical
  have h1 : ∀ q ∈ Finset.Icc 1 n, ‖(if Nat.Prime q then ((W q : ℝ) : ℂ) else 0)‖ ^ 2 ≤
      (if Nat.Prime q then (1 : ℝ) else 0) := by
    intro q _
    by_cases hq : Nat.Prime q
    · rw [if_pos hq, if_pos hq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hW _).1]
      have := hW (q : ℝ)
      nlinarith
    · rw [if_neg hq, if_neg hq]; simp
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Nat.primesLE_card_eq_primeCounting]
  have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆ Nat.primesLE n := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  exact_mod_cast Finset.card_le_card hsub

theorem sigma_primes : ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ W : ℝ → ℝ, (∀ y, 0 ≤ W y ∧ W y ≤ 1) →
    ∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q →
      ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖(if Nat.Prime q then ((W q : ℝ) : ℂ) else 0)‖ ^ 2 ≤
        (2 * Real.log x ^ (-(1 / 2 : ℝ))) ^ 2 * Q := by
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 3 / 5) (by norm_num))
  set Q₁ : ℝ := max Q₀ 1 with hQ₁
  refine ⟨max 3 (Q₁ ^ 2), le_max_left _ _, ?_⟩
  intro x hx W hW Q hQ
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hQ1 : (1 : ℝ) ≤ Q₁ := le_max_right _ _
  have hsq : Q₁ ≤ x ^ (1 / 2 : ℝ) := by
    have h1 : Q₁ ^ 2 ≤ x := (le_max_right _ _).trans hx
    have h2 : (Q₁ ^ 2) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by
      norm_num, Real.rpow_one] at h2
  have hQge : Q₀ ≤ Q := (le_max_left _ _).trans (hsq.trans hQ)
  have hQpos : 0 < Q := by linarith
  have hL : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    linarith [Real.exp_one_lt_d9]
  have hlogQ : Real.log x / 2 ≤ Real.log Q := by
    have h1 : Real.log (x ^ (1 / 2 : ℝ)) ≤ Real.log Q :=
      Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hQ
    rw [Real.log_rpow hx0] at h1
    linarith
  have hlogQpos : 0 < Real.log Q := by linarith
  have hπ := hQ₀ Q hQge
  have hlog4 : Real.log 4 + 3 / 5 ≤ 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [h4]
    linarith [Real.log_two_lt_d9]
  have hs := sum_sq_le_primeCounting W hW (Nat.floor Q)
  have hrhs : (2 * Real.log x ^ (-(1 / 2 : ℝ))) ^ 2 * Q = 4 * Q / Real.log x := by
    have e : (Real.log x ^ (-(1 / 2 : ℝ))) ^ 2 = (Real.log x)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
      exact Real.rpow_neg_one _
    rw [mul_pow, e]
    field_simp
    ring
  rw [hrhs]
  calc _ ≤ (Nat.primeCounting (Nat.floor Q) : ℝ) := hs
    _ ≤ (Real.log 4 + 3 / 5) * Q / Real.log Q := hπ
    _ ≤ 2 * Q / Real.log Q := by
        apply div_le_div_of_nonneg_right _ hlogQpos.le
        nlinarith
    _ ≤ 2 * Q / (Real.log x / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by linarith) hlogQ
    _ = 4 * Q / Real.log x := by field_simp; ring

end KcShiftP71

end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Abel.
Source SHA256 97c9243f76e6b21ae8c092c7b147d5ce198e39919fbd7f0621099db87e51ac85; Git blob ad5613149251de429fe6d71d4e0d48bfd5c54fb6.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-!
# Partial summation against a monotone weight (Step 3 of Proposition I.8.3)

If `0 ≤ w ≤ B` is non-decreasing on `(lo, hi]` and all the running sums `Σ_(lo < n ≤ m) c n`
(`lo ≤ m ≤ hi`) are at most `D` in absolute value, then `|Σ_(lo < n ≤ hi) c n w n| ≤ 2 B D`.
-/

namespace KcShiftP71.TypeI

open Finset

/-- Abel's identity on `(lo, hi]`. -/
theorem abel_Ioc (c w : ℕ → ℝ) (lo : ℕ) : ∀ k : ℕ,
    ∑ n ∈ Ioc lo (lo + k), c n * w n =
      (∑ n ∈ Ioc lo (lo + k), c n) * w (lo + k) -
        ∑ m ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m) := by
  intro k
  induction k with
  | zero => simp only [Nat.add_zero, Finset.Ioc_self, Finset.Ico_self,
      Finset.sum_empty, zero_mul, sub_zero]
  | succ k ih =>
    rw [show lo + (k + 1) = lo + k + 1 by ring]
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih]
    ring

theorem abel_bound (c w : ℕ → ℝ) (lo hi : ℕ) (hlh : lo ≤ hi) (B D : ℝ) (hB0 : 0 ≤ B)
    (hw0 : ∀ n, lo < n → n ≤ hi → 0 ≤ w n) (hwB : ∀ n, lo < n → n ≤ hi → w n ≤ B)
    (hmono : ∀ n, lo < n → n < hi → w n ≤ w (n + 1))
    (hD : ∀ m, lo ≤ m → m ≤ hi → |∑ n ∈ Ioc lo m, c n| ≤ D) :
    |∑ n ∈ Ioc lo hi, c n * w n| ≤ 2 * B * D := by
  obtain ⟨k, rfl⟩ : ∃ k, hi = lo + k := ⟨hi - lo, by omega⟩
  rw [abel_Ioc c w lo k]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [add_zero, Finset.Ioc_self, Finset.sum_empty, zero_mul, Finset.Ico_self, sub_zero,
      abs_zero]
    have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD lo le_rfl (by omega))
    positivity
  · have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD lo le_rfl (by omega))
    have hwtop0 := hw0 (lo + k) (by omega) le_rfl
    have hwtopB := hwB (lo + k) (by omega) le_rfl
    have hB : 0 ≤ B := le_trans hwtop0 hwtopB
    -- the boundary term
    have h1 : |(∑ n ∈ Ioc lo (lo + k), c n) * w (lo + k)| ≤ D * B := by
      rw [abs_mul, abs_of_nonneg hwtop0]
      exact mul_le_mul (hD _ (by omega) le_rfl) hwtopB hwtop0 hD0
    -- the variation term: the first summand (m = lo) vanishes, the rest telescope
    have h2 : |∑ m ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)| ≤
        D * (w (lo + k) - w (lo + 1)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [Finset.Ioc_self, Finset.sum_empty, zero_mul, zero_add]
      calc |∑ m ∈ Ico (lo + 1) (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)|
          ≤ ∑ m ∈ Ico (lo + 1) (lo + k), |(∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Ico (lo + 1) (lo + k), D * (w (m + 1) - w m) := by
            apply Finset.sum_le_sum
            intro m hm
            rw [Finset.mem_Ico] at hm
            have hmo := hmono m (by omega) (by omega)
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hmo)]
            exact mul_le_mul_of_nonneg_right (hD m (by omega) (by omega)) (sub_nonneg.mpr hmo)
        _ = D * (w (lo + k) - w (lo + 1)) := by
            rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun m => w m) (by omega)]
    have hw1 := hw0 (lo + 1) (by omega) (by omega)
    calc |(∑ n ∈ Ioc lo (lo + k), c n) * w (lo + k) -
          ∑ m ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)|
        ≤ |(∑ n ∈ Ioc lo (lo + k), c n) * w (lo + k)| +
          |∑ m ∈ Ico lo (lo + k), (∑ n ∈ Ioc lo m, c n) * (w (m + 1) - w m)| := abs_sub _ _
      _ ≤ D * B + D * (w (lo + k) - w (lo + 1)) := add_le_add h1 h2
      _ ≤ 2 * B * D := by nlinarith

end KcShiftP71.TypeI

end SourcePart004

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.Brun.
Source SHA256 1a9ac296cacf754450704ff6087ae978f5fe5c4a9c486c679c80b28369a41cd4; Git blob 08ce5d73c1a31dc1e46e3900d27ccf2f6c7ae556.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart005

/-!
# Brun's truncation (Step 2 of Proposition I.8.3, used in (7.2) of the fixed-shift paper)

For a squarefree `g` with `m` prime factors, the truncated Moebius sum
`Σ_(e ∣ g, ω(e) ≤ R) μ(e)` equals `Σ_(k ≤ R) (-1)^k C(m, k)`, which is `1` for `g = 1` and
`(-1)^R C(m - 1, R)` otherwise.  Hence it differs from the indicator of `g = 1` by at most
`C(m, R + 1) = #{e ∣ g : ω(e) = R + 1}` (Bonferroni).
-/

namespace KcShiftP71.TypeI

open Finset

/-- Sums over the divisors of a squarefree number as sums over the subsets of its prime
factors. -/
theorem sum_divisors_eq_sum_powerset {β : Type*} [AddCommMonoid β] {g : ℕ} (hg : Squarefree g)
    (F : ℕ → β) :
    ∑ e ∈ g.divisors, F e = ∑ s ∈ g.primeFactors.powerset, F (∏ p ∈ s, p) := by
  symm
  refine Finset.sum_nbij' (fun s => ∏ p ∈ s, p) (fun e => e.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hs' : s ⊆ g.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    refine Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨?_, hg.ne_zero⟩)
    calc ∏ p ∈ s, p ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs'
      _ = g := Nat.prod_primeFactors_of_squarefree hg
  · intro e he
    have he' := Nat.mem_divisors.mp (Finset.mem_coe.mp he)
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Nat.primeFactors_mono he'.1 he'.2))
  · intro s hs
    have hs' : s ⊆ g.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hs)
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
  · intro e he
    have he' := Nat.mem_divisors.mp (Finset.mem_coe.mp he)
    exact Nat.prod_primeFactors_of_squarefree (hg.squarefree_of_dvd he'.1)
  · intro s hs
    rfl

theorem moebius_prod_of_subset {g : ℕ} {s : Finset ℕ} (hs : s ⊆ g.primeFactors) :
    (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) = (-1) ^ s.card := by
  rw [ArithmeticFunction.IsMultiplicative.map_prod_of_subset_primeFactors
    ArithmeticFunction.isMultiplicative_moebius g s hs]
  rw [Finset.prod_congr rfl (fun p hp => ArithmeticFunction.moebius_apply_prime
    (Nat.prime_of_mem_primeFactors (hs hp)))]
  simp

theorem card_primeFactors_prod_of_subset {g : ℕ} {s : Finset ℕ} (hs : s ⊆ g.primeFactors) :
    (∏ p ∈ s, p).primeFactors.card = s.card := by
  rw [Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (hs hp)]

/-- The truncated Moebius sum over the divisors of a squarefree `g`. -/
theorem truncated_moebius_sum {g : ℕ} (hg : Squarefree g) (R : ℕ) :
    ∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℤ) =
      ∑ k ∈ range (g.primeFactors.card + 1),
        ((g.primeFactors.card).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0) := by
  rw [Finset.sum_filter, sum_divisors_eq_sum_powerset hg]
  have h : ∀ s ∈ g.primeFactors.powerset,
      (if (∏ p ∈ s, p).primeFactors.card ≤ R then
        (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) else 0) =
        (fun k : ℕ => if k ≤ R then ((-1 : ℤ)) ^ k else 0) s.card := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    simp only [card_primeFactors_prod_of_subset hs', moebius_prod_of_subset hs']
  rw [Finset.sum_congr rfl h]
  refine (Finset.sum_powerset_apply_card (fun k : ℕ => if k ≤ R then ((-1 : ℤ)) ^ k else 0)).trans ?_
  simp

/-- The number of divisors `e` of a squarefree `g` with `ω(e) = j` is `C(ω(g), j)`. -/
theorem card_divisors_omega_eq {g : ℕ} (hg : Squarefree g) (j : ℕ) :
    ((g.divisors.filter (fun e => e.primeFactors.card = j)).card : ℤ) =
      ((g.primeFactors.card).choose j : ℤ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, sum_divisors_eq_sum_powerset hg]
  have h : ∀ s ∈ g.primeFactors.powerset,
      (if (∏ p ∈ s, p).primeFactors.card = j then ((1 : ℕ) : ℤ) else 0) =
        (fun k : ℕ => if k = j then (1 : ℤ) else 0) s.card := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    simp only [card_primeFactors_prod_of_subset hs', Nat.cast_one]
  rw [Finset.sum_congr rfl h]
  refine (Finset.sum_powerset_apply_card (fun k : ℕ => if k = j then (1 : ℤ) else 0)).trans ?_
  simp only [nsmul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Partial alternating sums of binomial coefficients. -/
theorem partial_alt_choose (m R : ℕ) :
    ∑ k ∈ range (m + 2), (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
      (-1) ^ R * (m.choose R : ℤ) := by
  have hsplit : ∑ k ∈ range (m + 2), (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
      ∑ k ∈ range (R + 1), ((-1) ^ k * ((m + 1).choose k : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (m + 2)) (fun k => k ≤ R)]
    have h2 : ∑ k ∈ (range (m + 2)).filter (fun k => ¬ k ≤ R),
        (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      simp [hk.2]
    rw [h2, add_zero]
    have h1 : ∑ k ∈ (range (m + 2)).filter (fun k => k ≤ R),
        (((m + 1).choose k : ℤ) * (if k ≤ R then (-1) ^ k else 0)) =
        ∑ k ∈ (range (m + 2)).filter (fun k => k ≤ R), ((-1) ^ k * ((m + 1).choose k : ℤ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_filter] at hk
      simp [hk.2, mul_comm]
    rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not (range (R + 1)) (fun k => k < m + 2)]
    have h3 : ∑ k ∈ (range (R + 1)).filter (fun k => ¬ k < m + 2),
        ((-1) ^ k * ((m + 1).choose k : ℤ)) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [h3, add_zero]
    apply Finset.sum_congr
    · ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro k _
      rfl
  rw [hsplit, Int.alternating_sum_range_choose_eq_choose]

/-- Brun's truncation (Bonferroni): for squarefree `g`,
`|Σ_(e ∣ g, ω(e) ≤ R) μ(e) - 1_(g = 1)| ≤ #{e ∣ g : ω(e) = R + 1}`. -/
theorem brun_truncation {g : ℕ} (hg : Squarefree g) (R : ℕ) :
    |(∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℝ)) - (if g = 1 then 1 else 0)| ≤
      ((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℝ) := by
  have hcast : (∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
      (ArithmeticFunction.moebius e : ℝ)) =
      ((∑ e ∈ g.divisors.filter (fun e => e.primeFactors.card ≤ R),
        (ArithmeticFunction.moebius e : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  have hcard : ((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℝ) =
      (((g.divisors.filter (fun e => e.primeFactors.card = R + 1)).card : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, hcard, truncated_moebius_sum hg R, card_divisors_omega_eq hg (R + 1)]
  rcases Nat.eq_zero_or_pos g.primeFactors.card with h0 | hpos
  · have hg1 : g = 1 := by
      have := Finset.card_eq_zero.mp h0
      rcases Nat.primeFactors_eq_empty.mp this with h | h
      · exact absurd h hg.ne_zero
      · exact h
    subst hg1
    simp
  · obtain ⟨m, hm⟩ : ∃ m, g.primeFactors.card = m + 1 := ⟨g.primeFactors.card - 1, by omega⟩
    have hg1 : g ≠ 1 := by
      intro h
      subst h
      simp at hm
    rw [hm, partial_alt_choose m R, ite_eq_right_iff.mpr (fun h => absurd h hg1)]
    have hle : (m.choose R : ℤ) ≤ ((m + 1).choose (R + 1) : ℤ) := by
      rw [Nat.choose_succ_succ]
      push_cast
      have : (0 : ℤ) ≤ (m.choose (R + 1) : ℤ) := by positivity
      linarith
    push_cast
    rw [sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hle

end KcShiftP71.TypeI

end SourcePart005

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs.
Source SHA256 437d5f001e9c87f19fdb8504ba23dcde7a5ad2281365b9c788e0be561b839979; Git blob 2ff053f91db391d0e80727fc561161a7d13d9264.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart006

/-!
# Block II of KcShiftProp71WeightedCount: interface (draft by KSHa, to be frozen by KSH)

Karalis--Cleveland, fixed-shift paper v4 (Zenodo 24925514), Sections 2 to 6.
Safe form of the Type II estimate: only the bound for c with norm at most 1 is used, so the
quantity sup over Q of the mean of the square of c (paper p. 17) never enters, and the
quantifier pitfall of the refuted frozen statements (thm23 v1, thm112, thm144, prop61 v2)
is avoided.  Forked from KcTargetThm26BilinearV2/Defs.lean, with:
* the shift N is an integer, nonzero, of either sign; the equation is m n - N = a q;
* no Hypothesis P; condition (d*) of Definition 2.1 instead (CondMStar);
* every block carries a weight h on the multipliers, norm at most 1 (Proposition 6.1);
  the indicator of a subset U of A is the special case h = indicator of U;
* the marks are the primes in (exp lam_i, exp (2 lam_i)] up to floor (5x) + natAbs N, exactly as
  in the blockII statement of the skeleton (no primes are removed: they exceed natAbs N).
-/

namespace KcShiftTII

open Finset Complex

section Defs

open Classical

/-! ## Families, multipliers, weights -/

/-- The mark sets `P i` (paper p. 17, Section 2.1), as in the blockII statement. -/
noncomputable def markSet (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧
    Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))

/-- Membership in `A`: one mark from each `P i`. -/
def InA (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ markSet x N k lam i)).card = 1)

/-- `V = ∏ V_i`. -/
noncomputable def Vmass (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ)

/-- The set `A`, as `Aset` of the blockII statement. -/
noncomputable def Aset (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (InA x N k lam)

/-- The elements of `A` in `[Y, 4Y]`. -/
noncomputable def AY (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (4 * Y)).filter (InA x N k lam)

/-- The function `G^h_c` of Section 6 (paper p. 34), with `G^h_c(u) = 0` for `u ≤ 0`. -/
noncomputable def Gh (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 < u then
    (1 / (Vmass x N k lam : ℂ)) *
      ∑ a ∈ (Aset x N k lam).filter (fun a => a ∣ u.toNat), h a * c (u.toNat / a)
  else 0

/-- The bound `S ≤ Σ λ_i / log 2 + 3` for the number of scales. -/
noncomputable def Sbound (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3

/-! ## Parameters of Theorem 2.3 (paper p. 19) -/

noncomputable def Fpar (C E ζ ζβ : ℝ) : ℝ := E + 4 * C - ζ - ζβ

noncomputable def tpar (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  Fpar C E ζ ζβ + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ))

noncomputable def A0par (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ := tpar C E ζ ζβ ι ϱ k + 1

noncomputable def A1par (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  (E + 10 * A0par C E ζ ζβ ι ϱ k + 1 + 2 * C + 2) / 2

noncomputable def A2par (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  (E + 10 * A0par C E ζ ζβ ι ϱ k + 1 + A0par C E ζ ζβ ι ϱ k + 4 * C + 4) / 2

noncomputable def B0par (δ C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3))
      (10 * (2 * (k : ℝ) + 3 * A0par C E ζ ζβ ι ϱ k + 1 + tpar C E ζ ζβ ι ϱ k + 2)))
    (600 * (4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) + 3) / δ ^ 3)

/-- The parameter conditions: (I.2.2) with `1/2 < ζ`, `δ ∈ (0, 1/2]`, `C, E > 0`,
`ζβ ∈ {0, ζ}`, `F > 0`, `ι k > 2F + ϱ` (paper p. 19). -/
def ParamHyp (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 1 / 2 < ζ ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧
    0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧ 0 < E ∧ (ζβ = 0 ∨ ζβ = ζ) ∧ 0 < Fpar C E ζ ζβ ∧ 1 ≤ k ∧
    ι * (k : ℝ) > 2 * Fpar C E ζ ζβ + ϱ

/-! ## Data of Theorem 2.3 -/

/-- Admissible family at `x` with mark exponent `B₀` (paper p. 17). -/
def Family (x : ℝ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ : ℝ) : Prop :=
  B₀ * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ Real.log x ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))

/-- Ranges: `M₁, M₂ ≥ x^δ`, `x^(3/4) ≤ X = M₁ M₂ ≤ x`, `(a, b] ⊆ (M₁, 2M₁]`,
`(c₂, d₂] ⊆ (M₂, 2M₂]`. -/
def Ranges (x δ : ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) : Prop :=
  x ^ δ ≤ (M₁ : ℝ) ∧ x ^ δ ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    M₁ ≤ a ∧ b ≤ 2 * M₁ ∧ M₂ ≤ c₂ ∧ d₂ ≤ 2 * M₂

/-- Conditions (a) and (b) of Theorem 2.3 (paper p. 19). -/
def Coeffs (x : ℝ) (N : ℤ) (C ζ ζβ : ℝ) (a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  (∀ m, ‖α m‖ ≤ Real.log x ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log x ^ C) ∧
    (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))) →
      α m = 0) ∧
    (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0)

/-- All data of Theorem 2.3 except (d*). -/
def TIIData (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ δ C ζ ζβ : ℝ)
    (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  Family x k lam B₀ θ₂ ∧ Ranges x δ M₁ M₂ a b c₂ d₂ ∧ Coeffs x N C ζ ζβ a b c₂ d₂ α β

/-- Condition (d*) = `M*(α; A₀, A₁)` of Definition 2.1 (paper p. 17): moduli up to
`natAbs N * L^A₀`, twists up to `x^3`.  KcShiftLem22 gives it for the twisted Moebius
coefficients with a constant in front, which is absorbed by enlarging `A₁`. -/
def CondMStar (x : ℝ) (N : ℤ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q),
    (q : ℝ) ≤ (N.natAbs : ℝ) * Real.log x ^ A₀ →
    ∀ t : ℝ, |t| ≤ x ^ 3 → ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
      ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
        (M₁ : ℝ) * Real.log x ^ (-A₁)

/-! ## The square and the kernels (Section 3, paper p. 21 to 23) -/

/-- `S_Y(q)` of Section 3.1 with the weight `h`, without the factor `V⁻¹`. -/
noncomputable def SY (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ) : ℂ :=
  ∑ a ∈ AY x N k lam Y, ∑ m ∈ I₁,
    ∑ n ∈ I₂.filter (fun n => ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ)),
      ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n

/-- `Q_Y` of (3.1), without `V⁻²`; the cofactors satisfy `q ≤ 5X/Y ≤ 5x`. -/
noncomputable def QY (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)), ‖SY x N k lam η h I₁ I₂ α β Y q‖ ^ 2

/-- The major arcs `M` (Section I.3, unchanged at the shift, paper p. 22). -/
noncomputable def majorArcs (L A₀ : ℝ) (Y : ℕ) : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}

/-- The kernel `H^maj_N(t'; a, b)` of (3.4) (paper p. 22), `t' = b m n - a r s`. -/
noncomputable def Hmaj (x : ℝ) (N : ℤ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if N ∣ t then
    ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (majorArcs (Real.log x) A₀ Y))
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

/-- `Q^maj_Y` of (3.4) with the weight `h(a) conj(h(b))`, without `V⁻²`. -/
noncomputable def QmajY (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ AY x N k lam Y, ∑ b ∈ AY x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
      α m * star (α r) * β n * star (β s) *
      Hmaj x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

/-- The terms of `Q_Y` for one pair `a, b`, with absolute values on the coefficients:
the tuples with `(m n - N)/a = (r s - N)/b` a positive integer. -/
noncomputable def QpairAbs (N : ℤ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (a b : ℕ) : ℝ :=
  ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    if 0 < ((m * n : ℕ) : ℤ) - N ∧ (a : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
        (b : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
        (((m * n : ℕ) : ℤ) - N) / (a : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b : ℤ)
    then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0

/-- The terms of `Q^maj_Y` with absolute values on coefficients and kernel, restricted to the
tuples `(a, b, m, r, n, s)` satisfying `sel`. -/
noncomputable def QmajAbsSel (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) (sel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℝ :=
  ∑ a ∈ AY x N k lam Y, ∑ b ∈ AY x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    if sel a b m r n s then
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
    else 0

end Defs

/-! ## Bumps and cutoffs (copied from KcTargetThm26BilinearV2/Defs.lean) -/

/-- The smooth bump `ϕ`. -/
def IsBump (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) ∧ (∀ u, 0 ≤ η u ∧ η u ≤ 1)

/-- The cutoff `ψ₁`. -/
def IsCutoff (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ u, |u| ≤ 4 → ψ u = 1) ∧ (∀ u, 5 ≤ |u| → ψ u = 0) ∧
    (∀ u, ψ (-u) = ψ u) ∧ (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)

/-- The weight `ρ` of Section 4.1 (paper p. 24): smooth, values in `[0, 1]`, equal to 1 on
`[1, 16]`, supported in `[1/2, 32]`. -/
def IsRho (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ w, 0 ≤ ρ w ∧ ρ w ≤ 1) ∧ (∀ w, 1 ≤ w → w ≤ 16 → ρ w = 1) ∧
    (∀ w, w ≤ 1 / 2 ∨ 32 ≤ w → ρ w = 0)

/-- Smooth step. -/
noncomputable def rho (y : ℝ) : ℝ := Real.smoothTransition (y - 1)

/-- The bump `ϕ(y) = ρ(y) - ρ(y/2)`; its dilates by powers of 2 telescope to 1 on `[2, ∞)`. -/
noncomputable def bump0 (y : ℝ) : ℝ := rho y - rho (y / 2)

/-- `e(u) = exp(2 π i u)`. -/
noncomputable def ee (u : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))

/-! ## Block statements -/

/-- Theorem 2.3 with the weight `h` (paper p. 19, and Proposition 6.1 on p. 34), safe form:
`|Σ α_m β_n G^h_c(mn - N)| ≪ S X L^(-E/2)` for every `c` with norm at most 1. -/
def Thm23hStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2))

/-- Section 3.1, (3.1) and (3.2) (paper p. 21): Cauchy's inequality in `q` with
`Σ_{q ≤ 5X/Y} |c(q)|² ≤ 5X/Y` and the decomposition into the scales `Y = 2^j` with the bump
`bump0`; the number of scales with `A ∩ [Y, 4Y]` nonempty is at most `Sbound`. -/
def SquareStmt : Prop :=
  ∀ (θ₂ ζ δ C ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ))

/-- Lemma 3.2 (common marks, diagonal included; paper p. 21 to 22): if `B₀ ≥ E + 4C + 3`,
the pairs `a, b` with a common prime factor contribute `O(X Y L^(-E))` to `V⁻² Q_Y`. -/
def Lem32Stmt : Prop :=
  ∀ (θ₂ ζ δ C E ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → 2 ≤ B₀ → E + 4 * C + 3 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b'),
        QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b') ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Lemma 3.5 (fixed pair; paper p. 22 to 23): (i) if `b u - a l = t N` is solvable then
`gcd(a, b) ∣ t`; (ii) the tuples with `b m n - a r s = t N` contribute
`≪ gcd(a, b) (X/Y) L^(4C+3)`, the constant depending on `k` only (and on the fixed data). -/
def Lem35Stmt : Prop :=
  ∀ (θ₂ ζ δ C ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y, ∀ t : ℤ,
    ((∃ u l : ℤ, (b' : ℤ) * u - (a' : ℤ) * l = t * N) → ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t) ∧
    (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
        then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤
      C' * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3)

/-- Lemma 3.6 (exceptional endpoints; paper p. 23), with (3.5): for coprime `a, b` and `m, r`
rough, (i) `b m n - a r s = (b - a) N` forces `gcd(b, s) = gcd(a, n) = 1`; (iii) `b m n = a r s`
forces `b ∣ s` and `a ∣ n`; (ii) the terms with `gcd(b, s) > 1` or `gcd(a, n) > 1` contribute
`O(X Y L^(4C+3+3A₀-B₀))` to `Q^maj,abs_Y`. -/
def Lem36Stmt : Prop :=
  ∀ (θ₂ ζ δ C ζβ B₀ A₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < A₀ → 3 * A₀ + 2 ≤ B₀ → 1 ≤ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y →
    (∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y, Nat.Coprime a' b' →
      ∀ m ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, ∀ s ∈ Finset.Ioc c₂ d₂,
        α m ≠ 0 → α r ≠ 0 → β n ≠ 0 → β s ≠ 0 →
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N →
          Nat.gcd b' s = 1 ∧ Nat.gcd a' n = 1) ∧
        (b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n)) ∧
    QmajAbsSel x N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y
        (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (4 * C + 3 + 3 * A₀ - B₀)

/-- Lemma 4.1 (frequencies of the archimedean factor; paper p. 24 to 25):
`K_λ(w, w') = ψ₁(Ξ(w - w')) e(λ Ξ (w - w')) ρ(w) ρ(w')` is a Fourier integral in
`w^(iτ₁) w'^(iτ₂)` with density bounded by
`C_ρ/|Ξ| (1 + |τ₁+τ₂|/Λ)^(-4) (1 + |τ₁-τ₂|/(Λ|Ξ|))^(-4)`, `Λ = 1 + |λ|`. -/
def Lem41Stmt : Prop :=
  ∀ (ψ ρ : ℝ → ℝ), IsCutoff ψ → IsRho ρ →
  ∃ Cρ : ℝ, 0 < Cρ ∧ ∀ Ξ : ℝ, 10 ≤ |Ξ| → ∀ lamv : ℝ,
    ∃ F : ℝ × ℝ → ℂ, Continuous F ∧ MeasureTheory.Integrable F ∧
      (∀ w w' : ℝ, 0 < w → 0 < w' →
        ((ψ (Ξ * (w - w')) * ρ w * ρ w' : ℝ) : ℂ) * ee (lamv * Ξ * (w - w')) =
          ∫ p : ℝ × ℝ, F p * ((w : ℂ) ^ (Complex.I * (p.1 : ℂ))) *
            ((w' : ℂ) ^ (Complex.I * (p.2 : ℂ)))) ∧
      ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤
        Cρ / |Ξ| * ((1 + |τ₁ + τ₂| / (1 + |lamv|)) ^ 4)⁻¹ *
          ((1 + |τ₁ - τ₂| / ((1 + |lamv|) * |Ξ|)) ^ 4)⁻¹

/-- Proposition 3.3 with the weight `h` (major arcs; statement p. 22, proof Section 4,
p. 24 to 29, and Proposition 6.1 p. 34): under (d*), `|V⁻² Q^maj_Y| ≪ X Y L^(-E)`. -/
def Prop33hStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Proposition 3.4 with the weight `h` (minor arcs; statement p. 22, proof Section 5,
p. 29 to 34, and Proposition 6.1 p. 34 to 35): `|V⁻² (Q_Y - Q^maj_Y)| ≪ X Y L^(-E)`,
from (a) and (b) only.  Internal split to be fixed later by KSH. -/
def Prop34hStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-! ## Section 5 (minor arcs): objects of the split of Prop34h

Forked from KcTargetThm26BilinearV2/Minor/Interface.lean (namespace KcThm26) with:
the shift `N : ℤ`; `L = log x`; the marks `markSet x N`; the fibres `g` run over
`range (natAbs N)`; the target conditions `x₂ y₂ < N`, `N ≤ Y M₁ M₂` are replaced by the ranges
of Theorem 2.3; the position box of the model has the radius `Wbox` (paper: `2^18 R H`,
`H = D Y`) and the second position condition is the one of (5.4), with `+ N w₂ / x₁`. -/

section Minor

open Classical

/-- `J = ⌊L^ι⌋` (Section I.5.1). -/
noncomputable def Jpar (x ι : ℝ) : ℕ := ⌊Real.log x ^ ι⌋₊

/-- `R`, a power of 2 of size about `L^ϱ` (as in the target fork; the paper has `⌈L^ϱ/2⌉`). -/
noncomputable def Rpar (x ϱ : ℝ) : ℕ := 2 ^ ⌊(ϱ * Real.log (Real.log x) / Real.log 2)⌋₊

/-- The paper radius `2^18 R H` of the position box, `H = D Y` (Definition 5.3, p. 32). -/
def Wpar (R D Y : ℕ) : ℤ := 2 ^ 18 * (R : ℤ) * (D : ℤ) * (Y : ℤ)

/-- Products of `m` marks from each `P i`. -/
def isProdCard (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (m c : ℕ) : Prop :=
  ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSet x N k lam i).powersetCard m) ∧
    c = ∏ i, ∏ p ∈ S i, p

/-- Products of one mark from each `P i`, `i ∈ U`. -/
def isProdOn (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (U : Finset (Fin k)) (n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ markSet x N k lam i) ∧ n = ∏ i ∈ U, f i

/-- Distance to the nearest integer. -/
noncomputable def distInt (u : ℝ) : ℝ := |u - (round u : ℝ)|

/-- The minor arcs. -/
noncomputable def minorArcs (L A₀ : ℝ) (Y : ℕ) : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y

/-- The kernel `H^min_N`. -/
noncomputable def Hmin (x : ℝ) (N : ℤ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if N ∣ t then
    ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (minorArcs (Real.log x) A₀ Y))
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

/-- The kernel in relative coordinates (no shift). -/
noncomputable def HminRel (x : ℝ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (minorArcs (Real.log x) A₀ Y))
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))

/-- `κ_J = ((J+1)!)^k / V^(J+1)`. -/
noncomputable def kappaJ (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J : ℕ) : ℝ :=
  ((Nat.factorial (J + 1) : ℝ) ^ k) / (Vmass x N k lam ^ (J + 1))

/-- The box `B = [U, 16U] × [M₂, 2M₂]`, `U = H M₁`, `H = D Y` (Section 5.1, p. 30). -/
def boxD (D Y M₁ M₂ : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc (D * Y * M₁) (16 * D * Y * M₁) ×ˢ Finset.Icc M₂ (2 * M₂)

/-- The class of `v` modulo the shift: `y ≡ g x (mod N)` and the completion is primitive. -/
def inFiber (N : ℤ) (g : ℕ) (v : ℕ × ℕ) : Prop :=
  N ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
    Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / N) = 1

/-- The states of the fibre `g`: positions in the box with a product of `J+1` marks
dividing the first coordinate. -/
noncomputable def stateSet (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ g : ℕ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  ((boxD D Y M₁ M₂).filter (inFiber N g)).biUnion (fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c)).image
      (fun c => (v, c)))

/-- The phase of a position in the fibre `g`. -/
noncomputable def rFib (N : ℤ) (g : ℕ) (v : ℕ × ℕ) : ℝ :=
  (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)

/-- The good states, tests (G1) and (G2) of Section I.5.3. -/
def goodState (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (D Y : ℕ) (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ AY x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D),
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
    let i_star := I.max' hI
    let lam_star := lam ((i_star : ℕ) + 1)
    let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
      (isProdOn x N k lam (I.erase i_star))
    let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
      (isProdOn x N k lam (Finset.univ \ I))
    let V_out := ∏ i ∈ Finset.univ \ I, ∑ p ∈ markSet x N k lam i, (1 : ℝ) / (p : ℝ)
    let D_sub := (c.divisors.filter
      (fun b => b ∈ AY x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image (fun b => c / b)
    let badT := fun (Tf : ℕ) =>
      ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
        d₁ * Z₁ ≠ d₂ * Z₂ ∧
        distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
          100 * Real.exp (-lam_star)
    ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))

/-- The transition `T` of (I.5.7) with the weight `h(a) conj(h(b))` (Proposition 6.1). -/
noncomputable def KT (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ AY x N k lam Y ∧ a ∈ AY x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * Vmass x N k lam) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * h a * star (h b) *
      Hmin x N ψ A₀ Y (detv / (d : ℤ)) a b
  else 0

/-- The operator `A = G T G` (good-state projection). -/
noncomputable def KA (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if goodState x N k lam D Y u.2 (rFib N g u.1) ∧ goodState x N k lam D Y u'.2 (rFib N g u'.1)
  then KT x N k lam η ψ A₀ h J D Y u u' else 0

/-- The endpoint vector `f_D`. -/
noncomputable def fD (x ζ : ℝ) (a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) (u : (ℕ × ℕ) × ℕ) : ℂ :=
  if (u.1.1 / u.2) ∈ (Finset.Ioc a b).filter
        (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
      u.1.2 ∈ Finset.Ioc c₂ d₂
  then α (u.1.1 / u.2) * β u.1.2 else 0

/-- Powers of the operator `A` on the fibre `g`. -/
noncomputable def Apow (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y M₁ M₂ g : ℕ) : ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
      KA x N k lam η ψ A₀ h J D Y g u w * prev w u')
    m

/-- The moment `T_R` of (I.5.10). -/
noncomputable def TR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
    (kappaJ x N k lam J : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c),
        Apow x N k lam η ψ A₀ h J D Y M₁ M₂ g (2 * R) (v, c) (v, c')

/-- The relative phase of a relative vector `w`. -/
noncomputable def rRel (w : ℤ × ℤ) (r : ℝ) : ℝ :=
  (-(Int.gcdB w.1 w.2 : ℝ) + r * (Int.gcdA w.1 w.2 : ℝ)) / ((w.1 : ℝ) + r * (w.2 : ℝ))

/-- The relative states of the model `Z♯₀` (Definition 5.3, p. 32), box radius `Wbox`,
with the position conditions (5.4) in the variables `x₁ = U s`, `y₁ = M₂ t₀`, written in the
convention of `rFib` and `HminRel` (base of determinant `-N`, as in the target fork; v3),
so that the second coordinate is `y τ - N w₂ / x`. -/
noncomputable def relStates (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) : Finset ((ℤ × ℤ) × ℕ) :=
  (((Finset.Icc (-Wbox) Wbox ×ˢ Finset.Icc (-Wbox) Wbox).filter (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)) ×ˢ
    ((Finset.Icc 1 (8 * D * Y)).filter (isProdCard x N k lam (J + 1)))).filter
    (fun sc => goodState x N k lam D Y sc.2 (rRel sc.1 r))

/-- Closed relative paths of length `2R`. -/
def validLoop (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (R D Y : ℕ)
    (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
  (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
  (∀ j : Fin (2 * R),
    let u := γ j.castSucc
    let u' := γ j.succ
    let d := Nat.gcd u.2 u'.2
    (u.2 / d) ∈ AY x N k lam Y ∧ (u'.2 / d) ∈ AY x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
    (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
  (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
    ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
      (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))

/-- The model moment `M_R(x₁, y₁, r)` (Definition 5.3 and Definition I.7.1), with the weight
`h(a) conj(h(b))` on each edge. -/
noncomputable def MR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) =>
      relStates x N k lam J D Y M₁ M₂ Wbox s t₀ r)).filter (validLoop x N k lam R D Y),
    (kappaJ x N k lam J : ℂ) *
      (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
        (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
      (∏ j : Fin (2 * R),
        let u := γ j.castSucc
        let u' := γ j.succ
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * Vmass x N k lam) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * h a * star (h b) *
          HminRel x ψ A₀ Y ((-detw) / (d : ℤ)) a b)

/-- The scale data of Section 5: `M₁, M₂ ≥ x^δ`, `x^(3/4) ≤ M₁ M₂ ≤ x`, `A ∩ [Y, 4Y]`
nonempty, `exp(J λ₁)/2 ≤ D ≤ (4Y)^(2J)`. -/
def MinorRanges (x δ : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J M₁ M₂ Y D : ℕ) : Prop :=
  x ^ δ ≤ (M₁ : ℝ) ∧ x ^ δ ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    1 ≤ Y ∧ (AY x N k lam Y).Nonempty ∧
    1 ≤ D ∧ Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) ∧ D ≤ (4 * Y) ^ (2 * J)

/-- The parameter conditions (I.2.2) used in Section 5. -/
def MinorParamHyp (θ₂ ζ ι ϱ : ℝ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂

/-- The matrices `((x, c), (y, d))` of the fibre count, as in ChowlaFiber.region and
ChowlaFiber.primitiveLineRegion: `x ∈ [A a₁, A a₂]`, `y ∈ [B b₁, B b₂]`,
`c ∈ [c₁ x, c₂ x]`, determinant `x d - c y = D`, primitive top row, and the line conditions
`p ∣ ap p x + bp p c` for `p ∣ S`. -/
noncomputable def fiberRegion (Dt : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (S : ℕ) (ap bp : ℕ → ℤ)
    (Wd : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((Finset.Icc (⌈A * a₁⌉) (⌊A * a₂⌋) ×ˢ Finset.Icc (-Wd) Wd) ×ˢ
      (Finset.Icc (⌈B * b₁⌉) (⌊B * b₂⌋) ×ˢ Finset.Icc (-Wd) Wd)).filter (fun M =>
    M.1.1 ≠ 0 ∧ c₁ * (M.1.1 : ℝ) ≤ (M.1.2 : ℝ) ∧ (M.1.2 : ℝ) ≤ c₂ * (M.1.1 : ℝ) ∧
    M.1.1 * M.2.2 - M.1.2 * M.2.1 = Dt ∧ IsCoprime M.1.1 M.1.2 ∧
    ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * M.1.1 + bp p * M.1.2)

end Minor

/-! ### The split of Prop34h -/

/-- Proposition I.6.1 / Corollary I.6.3 at the shift (Section 5.3, p. 31), in the form of
ChowlaFiber.primitive_matrix_estimate, for a determinant of either sign.  The entry `d` is
determined by the other three entries, so the window `[-Wd, Wd]` with `Wd` large only
makes the set finite; the statement is for every `Wd ≥ 32 (A + 1) (B + 1)`. -/
def FiberEquiShiftStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Dt : ℤ) (S : ℕ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ap bp : ℕ → ℤ) (Wd : ℤ),
    Dt ≠ 0 → 0 < S → 0 < A → 0 < B → (Dt.natAbs : ℝ) ≤ A * B →
    Squarefree S → S.Coprime Dt.natAbs → (S : ℝ) ≤ min A B ^ (1 / 64 : ℝ) →
    (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
    1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 16 →
    0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 → 32 * (A + 1) * (B + 1) ≤ (Wd : ℝ) →
    |((fiberRegion Dt A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp Wd).card : ℝ) -
      A * B * ((6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
        (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)))| ≤
      C * (S : ℝ) ^ 4 * A * B * (Dt.natAbs.divisors.card : ℝ) ^ 3 * min A B ^ (-1 / 8 : ℝ)

/-- Lemma I.5.4 at the shift (removal of the bad states, Section 5.5, p. 33), forked from
KcThm26.MinBadStmt, with the weight `h`.  Stated with the parameters of Theorem 2.3
(`A₀ = A0par`, marks `B0par ≥ 12 (2kι + E + 4C + 3A₀ + 3)`), as used in the paper.
v3: the bound for each scale `D` carries `L^(-(E+1))`, so that the sum over the at most
`L^(θ₂ + ι) ≤ L` dyadic scales `D` gives the paper's `O(X Y L^(-E))`; the bad states have mass
at most `exp(-λ₁/4) ≤ L^(-B0par/4)`, which leaves room for the extra factor. -/
def MinBadShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let A₀ := A0par C E ζ ζβ ι ϱ k
  ∀ lam : ℕ → ℝ, Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
    M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
  ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let pairT : ℂ := ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
      ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ α β u) * KT x N k lam η ψ A₀ h J D Y u u' *
          fD x ζ a b c₂ d₂ α β u'
    let pairA : ℂ := ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
      ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ α β u) * KA x N k lam η ψ A₀ h J D Y g u u' *
          fD x ζ a b c₂ d₂ α β u'
    ‖pairT - pairA‖ ≤ C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

/-- Proposition 5.4 (averaging at a fixed shift, p. 31 to 33, including the faces with
`|∂F/∂r| ≤ 2^19 R H`), forked from KcThm26.MinTransferStmt, with the paper box
`Wpar R D Y = 2^18 R H` and the weight `h`.  Frozen in the upper-bound form used by the
reduction (paper p. 34: `T_R/(U M₂) ≤ 15 κ_N/ζ(2) sup |M_R| + O(L^(-2E'R))`); the paper's
asymptotic with main term `κ_N/ζ(2) ∫∫∫ M_R`, `κ_N = ∏_(ℓ ∣ N) (1 + 1/ℓ)⁻¹ ≤ 1`, implies it,
and the constant `C'` may depend on `N`, which absorbs the normalisation of the fibres. -/
def MinTransferShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let A₀ := A0par C E ζ ζβ ι ϱ k
  let Eacc := Fpar C E ζ ζβ
  ∀ lam : ℕ → ℝ, Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let R := Rpar x ϱ
    ∀ Msup : ℝ, 0 ≤ Msup →
      (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ r‖ ≤ Msup) →
      ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂ / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        C' * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc))

/-- Proposition 5.5 (model bound at a fixed shift, p. 33; Appendix I.A), forked from
KcThm26.MinContrStmt, with the explicit hypotheses of the paper: `F = E₀ > 0`, `t > F`,
`A₀ ≥ t + 1`, `ι k > 2t + ϱ`, marks `λ₁ ≥ B_m log L` with `B_m = 10 (c₀ + t + 2)`,
`c₀ = 2k + 3A₀ + 1`; uniform in the weight `h` and in every box radius `Wbox ≤ 2^18 R H + 20`
(the paper notes that the length bound of the positions is not used in Appendix I.A). -/
def MinContrShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), MinorParamHyp θ₂ ζ ι ϱ →
  ∀ (E₀ t A₀ : ℝ) (k : ℕ), 0 < E₀ → E₀ < t → t + 1 ≤ A₀ → 1 ≤ k → ι * (k : ℝ) > 2 * t + ϱ →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Wbox : ℤ, 0 ≤ Wbox → Wbox ≤ Wpar (Rpar x ϱ) D Y + 20 →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖MR x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * E₀)

/-- Lemma 5.1 (neighbours, p. 30 to 31), in relative coordinates: along a chain of primitive
vectors starting at `(1, 0)` with `τ(w) = w₁ + r w₂ ∈ [1/16, 16]` and consecutive
determinants of modulus `< 10 H`, one has `|w_{i,2}| ≤ 2^16 i H` and
`|w_{i,1}| ≤ 16 + |w_{i,2}|`; and there are at most `2^23 R H` primitive `w` with
`|w₂| ≤ 2^17 R H` and `τ(w) ∈ [1/16, 16]`. -/
def Lem51Stmt : Prop :=
  (∀ (H : ℕ) (r : ℝ), 1 ≤ H → 0 ≤ r → r < 1 →
    ∀ (j : ℕ) (w : ℕ → ℤ × ℤ), w 0 = (1, 0) →
      (∀ i, i ≤ j → 1 / 16 ≤ (w i).1 + r * (w i).2 ∧ (w i).1 + r * (w i).2 ≤ (16 : ℝ)) →
      (∀ i, i < j → |(w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1| < 10 * (H : ℤ)) →
      ∀ i, i ≤ j → |(w i).2| ≤ 2 ^ 16 * (i : ℤ) * (H : ℤ) ∧ |(w i).1| ≤ 16 + |(w i).2|) ∧
  (∀ (H R : ℕ) (r : ℝ), 1 ≤ H → 1 ≤ R → 0 ≤ r → r < 1 →
    (((Finset.Icc (-(2 ^ 18 * (R : ℤ) * (H : ℤ))) (2 ^ 18 * (R : ℤ) * (H : ℤ)) ×ˢ
        Finset.Icc (-(2 ^ 17 * (R : ℤ) * (H : ℤ))) (2 ^ 17 * (R : ℤ) * (H : ℤ))).filter
          (fun w : ℤ × ℤ => (1 : ℝ) / 16 ≤ ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ∧
            ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ≤ 16)).card : ℝ) ≤
      2 ^ 23 * (R : ℝ) * (H : ℝ))

/-- Lemma 5.2 (interpolation, p. 31), abstract form: for a Hermitian matrix `A` on the states,
a vector `f` supported on a set `Sset` of positions, and at most `K` positions `v'` in `Sset`
interacting with a given `v` (`⟨A^R e_v, A^R e_v'⟩ ≠ 0`),
`|⟨f, A f⟩| ≤ ‖f‖^(2 - 1/R) (K (sup |f|)² T_R)^(1/(2R))`, `T_R = Σ_{v ∈ Sset} ‖A^R e_v‖²`. -/
def Lem52Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), A.IsHermitian →
  ∀ (R : ℕ), 1 ≤ R → ∀ (Sset : Finset ι) (f : ι → ℂ), (∀ v, v ∉ Sset → f v = 0) →
  ∀ (K s : ℝ), 0 ≤ s → (∀ v, ‖f v‖ ≤ s) →
    (∀ v ∈ Sset, ((Sset.filter (fun v' =>
        dotProduct (star (Matrix.mulVec (A ^ R) (Pi.single v 1))) (Matrix.mulVec (A ^ R) (Pi.single v' 1)) ≠ 0)).card : ℝ) ≤ K) →
    ‖dotProduct (star f) (Matrix.mulVec A f)‖ ≤
      (∑ v, ‖f v‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (K * s ^ 2 * ∑ v ∈ Sset, ∑ w, ‖(Matrix.mulVec (A ^ R) (Pi.single v 1)) w‖ ^ 2) ^ (1 / (2 * (R : ℝ)))

/-- Corollary 6.2 (intervals depending on the multiplier; paper p. 35 to 36), safe form with
`ν(m) = μ(m) 1_(m rough)` on `(a, b]`, `β` on `(M₂, 2M₂]`, and the intervals `[u a', v a']`. -/
def Cor62Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ : ℕ, Ranges x δ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
  ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
    ‖∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
                u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * Real.log (Real.log x)

/-- The Perron step (proof of Corollaries 2.4 and 6.2, paper p. 19 to 20 and 35 to 36):
Theorem 2.3 with weights, applied to the twisted sequences (condition (d*) from
KcShiftLem22), gives Corollary 6.2.  To be forked from KcTargetCor28Bilinear/Perron. -/
def PerronStmt : Prop := Thm23hStmt → Cor62Stmt

/-- The blockII statement of the skeleton KcShiftProp71WeightedCount (verbatim). -/
def BlockIIStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 1 / 2 < ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E →
    ∀ ζβ : ℝ, (ζβ = 0 ∨ ζβ = ζ) →
      let F := E + 4 * C - ζ - ζβ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₁ := (E + 10 * A₀ + 1 + 2 * C + 2) / 2;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3);
        ∀ N : ℤ, N ≠ 0 →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
            let L := Real.log x;
            let z := Real.exp (L ^ ζ);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
              let Aset := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter inA;
              let uval := fun (m n : ℕ) => ((m * n : ℕ) : ℤ) - N;
              ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → x ^ δ ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
                  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
                    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
                      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
                        ‖∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                              ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
                                β n * (1 / (V : ℂ)) * ∑ a' ∈ Aset.filter (fun a' => 0 < uval m n ∧ a' ∣ (uval m n).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'), c ((uval m n).toNat / a')‖ ≤
                            C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L


/-! ## v4: the forms with the factor `ς(c)` (hypothesis on all initial-segment means, as in the paper) -/

/-- Theorem 2.3 with the weight `h` and the factor `ς(c)` (paper p. 19): if the initial-segment means
`Q⁻¹ Σ_(q ≤ Q) |c(q)|²` are at most `ς²` for every `Q ≥ x^(1/2)` (that is, `ς(c) ≤ ς`), then
`|Σ α_m β_n G^h_c(mn - N)| ≪ S X L^(-E/2) ς`.  With `ς = 1` this is `Thm23hStmt`. -/
def Thm23hSigmaStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

/-- Section 3.1 with the factor `ς(c)`: Cauchy's inequality uses
`Σ_(q ≤ 5X/Y) |c(q)|² ≤ ς² 5X/Y`, valid since `5X/Y ≥ x^(1/2)` for large `x` (paper p. 19). -/
def SquareSigmaStmt : Prop :=
  ∀ (θ₂ ζ δ C ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς

/-- Corollary 6.2 with the factor `ς(c) + L⁻¹` (paper p. 35 to 36), the hypothesis on `c` as in
`Thm23hSigmaStmt`. -/
def Cor62SigmaStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ : ℕ, Ranges x δ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
  ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
                u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
        (ς + 1 / Real.log x) * Real.log (Real.log x)

/-- The blockII statement with the factor `ς(c) + L⁻¹` (v4): used for the Type II part of
Proposition 7.1 with `c = W 1_primes`, `ς = 2 L^(-1/2)`. -/
def BlockIISigmaStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 1 / 2 < ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E →
    ∀ ζβ : ℝ, (ζβ = 0 ∨ ζβ = ζ) →
      let F := E + 4 * C - ζ - ζβ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₁ := (E + 10 * A₀ + 1 + 2 * C + 2) / 2;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3);
        ∀ N : ℤ, N ≠ 0 →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
            let L := Real.log x;
            let z := Real.exp (L ^ ζ);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
              let Aset := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter inA;
              let uval := fun (m n : ℕ) => ((m * n : ℕ) : ℤ) - N;
              ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → x ^ δ ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
                  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
                    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
                      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
                      ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
                        ‖∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                              ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
                                β n * (1 / (V : ℂ)) * ∑ a' ∈ Aset.filter (fun a' => 0 < uval m n ∧ a' ∣ (uval m n).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'), c ((uval m n).toNat / a')‖ ≤
                            C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (ς + 1 / L) * Real.log L

/-- The Perron step with the factor `ς(c)`. -/
def PerronSigmaStmt : Prop := Thm23hSigmaStmt → Cor62SigmaStmt

end KcShiftTII

end SourcePart006


/- Extra component Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.UniformInterface; source SHA256 595828123aaba1fd9e91d2c17f4c09ccf4bd7e0282119329fb48cef56ed686cc. -/
section ExtraPartUniformInterface

/- Uniform extension of the fixed-shift interface in the edafe375 source family.
   This file defines the requested statement; it contains no proof of it. -/
namespace KcCor82Uniform

open KcShiftP71

def Prop71UniformN : Prop :=
  ∀ (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ), Hyp71 θ₂ ζ ι ϱ C E k → 1 < E + 4 * C →
  ∀ H : ℝ, 0 ≤ H → ∀ A : ℝ, 0 < A →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ B071 θ₂ ζ ι ϱ C E k ≤ B₂ ∧
    ∀ B : ℝ, B₂ ≤ B →
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ N : ℤ, N ≠ 0 → Even N →
      (N.natAbs : ℝ) ≤ Real.log x ^ H →
    ∀ lam : ℕ → ℝ, Fam71 x k lam B θ₂ →
    ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
      |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤
        C₀ * (Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) *
          Real.log (Real.log x) + x * Real.log x ^ (-A))

end KcCor82Uniform

namespace KcCor82Uniform
open KcShiftTII

def Thm23SigmaUniform : Prop :=

  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ H : ℝ, 0 ≤ H →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ B0par δ C E ζ ζβ ι ϱ k ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ H →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k + 5 * H / 2) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

def Cor62SigmaUniform : Prop :=

  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ H : ℝ, 0 ≤ H →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ B0par δ C E ζ ζβ ι ϱ k ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ Real.log x ^ H →
  ∀ lam : ℕ → ℝ, Family x k lam B θ₂ →
  ∀ M₁ M₂ : ℕ, Ranges x δ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
  ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
                u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
        (ς + 1 / Real.log x) * Real.log (Real.log x)

end KcCor82Uniform

namespace KcCor82Uniform
open KcShiftP71

def TypeIIPartUniform : Prop :=

  ∀ (θ₂ ζ ι ϱ C E ζ' : ℝ) (k : ℕ), Hyp71 θ₂ ζ ι ϱ C E k →
    max (1 / 2) (max θ₂ ζ) < ζ' → ζ' < 1 → 0 < E + 4 * C - 2 * ζ' →
  ∀ H : ℝ, 0 ≤ H →
  ∃ B₂ : ℝ, 2 ≤ B₂ ∧ KcShiftP71.B071 θ₂ ζ ι ϱ C E k ≤ B₂ ∧ ∀ B : ℝ, B₂ ≤ B →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N → (N.natAbs : ℝ) ≤ Real.log x ^ H →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (F71 x N k lam W u v)| ≤
      C₀ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)

end KcCor82Uniform

end ExtraPartUniformInterface

/- Extra component Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.UniformMoebius; source SHA256 e4f9ff2a861863705eb2a85eb15537b2f9aa2f3c2ce07e0dcea8b0dfed09f9bd. -/
section ExtraPartUniformMoebius

/- The character estimate is used only at fixed shift1; the variable shift enters its modulus bound. -/
namespace KcCor82Uniform

open Finset KcShiftTII

theorem rough_condMStar_uniform (δ A₀ A₁ ζ H : ℝ)
    (hδ : 0 < δ) (hA₀ : 0 < A₀) (hA₁ : 0 < A₁)
    (hζ : 0 < ζ) (hζ1 : ζ < 1) (hH : 0 ≤ H) :
    ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
    ∀ N : ℤ, (N.natAbs : ℝ) ≤ Real.log x ^ H →
    ∀ M₁ : ℕ, x ^ δ ≤ (M₁ : ℝ) → (M₁ : ℝ) ≤ x →
    ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
    ∀ t : ℝ, |t| ≤ x ^ 3 →
      CondMStar x N A₀ A₁ M₁
        (fun m => if a < m ∧ m ≤ b then
          (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
            then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
              (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0) := by
  obtain ⟨C, hC, x₁, hx₁, h22⟩ :=
    Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter δ (A₀ + H) (A₁ + 1) ζ
      hδ (by linarith) (by linarith) hζ hζ1 1 (by norm_num)
  refine ⟨max x₁ (Real.exp (max C 2)), hx₁.trans (le_max_left _ _), ?_⟩
  intro x hx N hN M₁ hMδ hMx a b ha hb t ht
  have hxx₁ : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := hx₁.trans hxx₁
  have hxpos : 0 < x := by linarith
  let L := Real.log x
  have hLC : max C 2 ≤ L := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact (le_max_right _ _).trans hx
  have hL0 : 0 < L := by have := (le_max_right C 2).trans hLC; linarith
  have hCL : C ≤ L := (le_max_left _ _).trans hLC
  have hMpos : 0 < M₁ := Nat.cast_pos.mp ((Real.rpow_pos_of_pos hxpos δ).trans_le hMδ)
  let ν : ℕ → ℂ := fun m =>
    if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
      then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0
  intro q _ ξ hq t' ht' u' v' hu' hv'
  have hq' : (q : ℝ) ≤ L ^ (A₀ + H) := by
    calc
      _ ≤ (N.natAbs : ℝ) * L ^ A₀ := hq
      _ ≤ L ^ H * L ^ A₀ := mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hL0.le _)
      _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
  have key := h22 x hxx₁ M₁ hMδ hMx (max u' a) (min v' b)
    (le_max_of_le_left hu') (min_le_of_left_le hv') 0 le_rfl zero_le_one t ht q ξ
    (by simpa only [Int.natAbs_one, Nat.cast_one, one_mul, L] using hq') t' ht'
  have hset : Finset.Ioc (max u' a) (min v' b) =
      (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]
    omega
  have hsum :
      (∑ m ∈ Finset.Ioc u' v', (if a < m ∧ m ≤ b then ν m *
          (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0) * ξ (m : ZMod q) *
            (m : ℂ) ^ (Complex.I * (t' : ℂ))) =
      (∑ m ∈ Finset.Ioc (max u' a) (min v' b), ν m * ξ (m : ZMod q) *
          (m : ℂ) ^ (-((0 : ℝ) : ℂ) + Complex.I * ((t + t' : ℝ) : ℂ))) *
            (((M₁ : ℝ) ^ (0 : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_zero, Complex.ofReal_one, mul_one, hset, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases hab : a < m ∧ m ≤ b
    · rw [if_pos hab, if_pos hab]
      have hm0 : (m : ℂ) ≠ 0 := by
        exact_mod_cast (show m ≠ 0 by have := (Finset.mem_Ioc.mp hm).1; omega)
      have he : -((0 : ℝ) : ℂ) + Complex.I * ((t + t' : ℝ) : ℂ) =
          Complex.I * (t : ℂ) + Complex.I * (t' : ℂ) := by push_cast; ring
      rw [he, Complex.cpow_add _ _ hm0]
      ring
    · rw [if_neg hab, if_neg hab]
      ring
  refine (le_of_eq (congrArg norm hsum)).trans ?_
  have key' := key
  simp only [ν, L, Real.rpow_zero, Complex.ofReal_one, mul_one] at key' ⊢
  refine key'.trans ?_
  change C * (M₁ : ℝ) * L ^ (-(A₁ + 1)) ≤ (M₁ : ℝ) * L ^ (-A₁)
  rw [show -(A₁ + 1) = -A₁ + -1 by ring, Real.rpow_add hL0, Real.rpow_neg_one]
  have hc : C * L⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hL0]; exact hCL
  calc
    C * (M₁ : ℝ) * (L ^ (-A₁) * L⁻¹) =
        (C * L⁻¹) * ((M₁ : ℝ) * L ^ (-A₁)) := by ring
    _ ≤ 1 * ((M₁ : ℝ) * L ^ (-A₁)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := one_mul _

end KcCor82Uniform

end ExtraPartUniformMoebius
