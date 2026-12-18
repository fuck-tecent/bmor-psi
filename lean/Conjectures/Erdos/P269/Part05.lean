import Conjectures.Erdos.P269.Part04
noncomputable section
/- Inlined local module QuantLogUpstreamHilbert. -/
section



/- Public source module StrongSix.Thm1.MultEst -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The multiplicity estimate on `G_a^{d₀} × G_m^{d₁}`

This file only *states* `MultEst K`, as a `Prop`. `Thm1/Main.lean` proves
`MultEst Qb → WaldschmidtTheorem1` (`StrongSix.Thm1.theorem1_of_multEst`), and `M2/` proves
`MultEst K` for every algebraically closed `K` of characteristic `0`
(`StrongSix.M2.multEst_of_isAlgClosed`, in `StrongSix/M2/Final.lean`), hence `MultEst Qb`.

## Source

P. Philippon, *Lemmes de zéros dans les groupes algébriques commutatifs*, Bull. SMF 114 (1986)
355–383, Théorème 2.1 (errata: Bull. SMF 115 (1987) 397–398). It is specialized to
`G = G_a^{d₀} × G_m^{d₁} ⊂ ℙ^{d₀} × ℙ^{d₁}`, so `p = 2` and `n = dim G = d₀ + d₁`:

> Let `T ≥ 1`. Suppose a polynomial `P` of bidegree `(D₀, D₁)` vanishes to order `≥ nT + 1` along
> `A` at every point of `Σ(n) = {σ₁ + ⋯ + σₙ}`, where `0 ∈ Σ`. Then there is a connected algebraic
> subgroup `G'` of `G`, contained in a translate of `G ∩ Z(P)` (so `G' ≠ G`), with
> `binom(T + c, c) · card((Σ + G')/G') · H(G'; D₀, D₁) ≤ H(G; c₀D₀, c₁D₁)`,
> where `c = codim_A(A ∩ G')`.

Translation to the form below:
* `A` is the analytic subgroup with Lie algebra `W`. Vanishing to order `≥ k` along `A` at `g` means
  `D_{w₁} ⋯ D_{w_r} P (g) = 0` for all `r < k` and `wᵢ ∈ W`. Here `D_w` is the invariant derivation
  `Σ wᵢ ∂/∂Xᵢ + Σ w'ⱼ Yⱼ ∂/∂Yⱼ`.
* The connected algebraic subgroups of `G` are `H = h₀ × T_U`. Here `h₀ ⊂ K^{d₀}` is a subspace,
  `U ⊂ ℚ^{d₁}` is a subspace of characters, and `T_U = {y : y^φ = 1 for all φ ∈ U ∩ ℤ^{d₁}}`.
  See Waldschmidt's notes *Linear independence of logarithms of algebraic numbers*, Prop. 8.3 (by Roy).
  * `Lie H = h₀ × U^⊥` and `dim H = dim h₀ + d₁ − dim U`.
  * `H(H; D₀, D₁) ≥ D₀^{dim h₀} D₁^{d₁ − dim U}` up to a constant.
  * `H(G; c₀D₀, c₁D₁)` is a constant times `D₀^{d₀} D₁^{d₁}`.
* `binom(T + c, c) ≥ T^c / c!`, and `card((Σ + H)/H)` is at least the size of any subset `F ⊆ Σ` of
  pairwise inequivalent points.

All constants depend only on `(d₀, d₁)` and are absorbed in `C`.

Philippon states the theorem over `ℂ` and `ℂ_p`. The proof (§§3–5) is algebraic, and the
obstruction `G'` comes from components of algebraic sets defined over the field of definition of
`P`, `Σ` and `W`. So the statement holds over any algebraically closed field of characteristic 0.
We use it over `K = ℚ̄ = algebraicClosure ℚ ℂ`.
-/

open Module

namespace StrongSix.Thm1

/-- The variables: `Sum.inl i` is the additive coordinate `Xᵢ`, `Sum.inr j` the multiplicative
coordinate `Yⱼ`. -/
abbrev Var (d0 d1 : ℕ) := Fin d0 ⊕ Fin d1

/-- The Lie algebra `K^{d₀} × K^{d₁}` of `G_a^{d₀} × G_m^{d₁}`. -/
abbrev LieG (K : Type*) (d0 d1 : ℕ) := (Fin d0 → K) × (Fin d1 → K)

/-- `K`-points of `G = G_a^{d₀} × G_m^{d₁}`. -/
abbrev GPt (K : Type*) [Monoid K] (d0 d1 : ℕ) := (Fin d0 → K) × (Fin d1 → Kˣ)

variable {K : Type*} [Field K] {d0 d1 : ℕ}

/-- The coordinates of a point, as a valuation of the variables. -/
def GPt.coords (g : GPt K d0 d1) : Var d0 d1 → K := Sum.elim g.1 fun j => (g.2 j : K)

/-- The neutral element `(0, 1)` of `G`. -/
def GPt.zero : GPt K d0 d1 := (0, 1)

/-- The group law of `G`, iterated: `σ₁ + ⋯ + σₖ`. -/
def gsum {k : ℕ} (σ : Fin k → GPt K d0 d1) : GPt K d0 d1 := (∑ i, (σ i).1, ∏ i, (σ i).2)

/-- The invariant derivation `D_w = Σ wᵢ ∂/∂Xᵢ + Σ w'ⱼ Yⱼ ∂/∂Yⱼ` for `w = (w, w')` in the Lie
algebra. -/
noncomputable def invDer (w : LieG K d0 d1) (P : MvPolynomial (Var d0 d1) K) :
    MvPolynomial (Var d0 d1) K :=
  ∑ i, w.1 i • MvPolynomial.pderiv (Sum.inl i) P +
    ∑ j, w.2 j • (MvPolynomial.X (Sum.inr j) * MvPolynomial.pderiv (Sum.inr j) P)

/-- `D_{w₁} (D_{w₂} ( ⋯ (D_{w_r} P)))` for the list `[w₁, …, w_r]`. -/
noncomputable def invDers (l : List (LieG K d0 d1)) (P : MvPolynomial (Var d0 d1) K) :
    MvPolynomial (Var d0 d1) K :=
  l.foldr invDer P

/-- `P` vanishes to order `≥ k` along `W` at `g`: every derivative `D_{w₁} ⋯ D_{w_r} P` with
`r < k` and all `wᵢ ∈ W` vanishes at `g`. -/
def VanishesAlong (W : Submodule K (LieG K d0 d1)) (P : MvPolynomial (Var d0 d1) K) (k : ℕ)
    (g : GPt K d0 d1) : Prop :=
  ∀ l : List (LieG K d0 d1), (∀ w ∈ l, w ∈ W) → l.length < k →
    MvPolynomial.eval g.coords (invDers l P) = 0

/-- `P` has total degree `≤ D₀` in the `X`'s and `≤ D₁` in the `Y`'s. -/
def BidegLE (P : MvPolynomial (Var d0 d1) K) (D0 D1 : ℕ) : Prop :=
  ∀ m ∈ P.support, (∑ i, m (Sum.inl i)) ≤ D0 ∧ (∑ j, m (Sum.inr j)) ≤ D1

/-- The Lie algebra `U^⊥ = {v : Σ φⱼ vⱼ = 0 for all φ ∈ U}` of the torus `T_U`. -/
def torusLie (K : Type*) [Field K] (U : Submodule ℚ (Fin d1 → ℚ)) : Submodule K (Fin d1 → K) := {
  carrier := {v | ∀ φ ∈ U, ∑ j, (φ j : K) * v j = 0}, add_mem' {a b} ha hb φ hφ := by

    show ∑ j, (φ j : K) * (a j + b j) = 0
    rw [show (∑ j, (φ j : K) * (a j + b j)) =
        (∑ j, (φ j : K) * a j) + ∑ j, (φ j : K) * b j by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring,
      ha φ hφ, hb φ hφ, add_zero]
  zero_mem' φ _ := by simp
  smul_mem' c v hv φ hφ := by
    show ∑ j, (φ j : K) * (c * v j) = 0
    rw [show (∑ j, (φ j : K) * (c * v j)) = c * ∑ j, (φ j : K) * v j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hv φ hφ, mul_zero] }

/-- `g ≡ g' (mod H)` for `H = h₀ × T_U`: `g − g' ∈ h₀` and `(g/g')^φ = 1` for every integral
`φ ∈ U`. -/
def EquivMod (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ))
    (g g' : GPt K d0 d1) : Prop :=
  g.1 - g'.1 ∈ h0 ∧
    ∀ φ : Fin d1 → ℤ, (fun j => (φ j : ℚ)) ∈ U → ∏ j, (g.2 j / g'.2 j) ^ φ j = 1

/-- **The multiplicity estimate on `G_a^{d₀} × G_m^{d₁}` over `K`** (Philippon 1986, Thm. 2.1, with
the constants absorbed). The obstruction is `H = h₀ × T_U ≠ G`, and
`c = dim W − dim (W ∩ Lie H)`. -/
def MultEst (K : Type*) [Field K] : Prop :=
  ∀ d0 d1 : ℕ, ∃ C : ℝ, ∀ (W : Submodule K (LieG K d0 d1)) (S : Finset (GPt K d0 d1))
    (P : MvPolynomial (Var d0 d1) K) (T D0 D1 : ℕ),
    GPt.zero ∈ S → P ≠ 0 → BidegLE P D0 D1 → 1 ≤ T → 1 ≤ D0 → 1 ≤ D1 →
    (∀ σ : Fin (d0 + d1) → GPt K d0 d1, (∀ i, σ i ∈ S) →
      VanishesAlong W P ((d0 + d1) * T + 1) (gsum σ)) →
    ∃ (h0 : Submodule K (Fin d0 → K)) (U : Submodule ℚ (Fin d1 → ℚ)),
      (h0 ≠ ⊤ ∨ U ≠ ⊥) ∧
      ∀ F : Finset (GPt K d0 d1), F ⊆ S →
        (∀ g ∈ F, ∀ g' ∈ F, EquivMod h0 U g g' → g = g') →
        (T : ℝ) ^ (finrank K W - finrank K ↥(W ⊓ h0.prod (torusLie K U))) * F.card *
            (D0 : ℝ) ^ finrank K h0 * (D1 : ℝ) ^ (d1 - finrank ℚ U) ≤
          C * (D0 : ℝ) ^ d0 * (D1 : ℝ) ^ d1

end StrongSix.Thm1

end


/- Public source module StrongSix.M2.ExpPoly -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Exponential polynomials on `ℕ`

**`expPoly_indep`**: let `ρ` range over a finite set of distinct nonzero elements of a field of
characteristic `0`, and let `Q_ρ` be polynomials. If `Σ_ρ Q_ρ(n) ρⁿ = 0` for every `n ∈ ℕ`, then every
`Q_ρ = 0`.

The proof is by induction on `Σ (deg Q_ρ + 1)`, applying the operator `f(n) ↦ f(n+1) − ρ₀ f(n)`. It lowers
the degree of `Q_{ρ₀}` and keeps the other `Q_ρ ≠ 0`. This is the one-variable form of Roy's argument for
DALAG Prop. 5.6.
-/

open Polynomial

namespace StrongSix.M2

variable {K : Type*} [Field K]

/-- The weight `deg p + 1` (and `0` for `p = 0`). -/
noncomputable def pw (p : K[X]) : ℕ := by
  classical
  exact if p = 0 then 0 else p.natDegree + 1

theorem pw_zero : pw (0 : K[X]) = 0 := by simp [pw]

theorem pw_of_ne {p : K[X]} (hp : p ≠ 0) : pw p = p.natDegree + 1 := by simp [pw, hp]

theorem shift_natDegree (p : K[X]) : (p.comp (X + C 1)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

theorem shift_leadingCoeff (p : K[X]) : (p.comp (X + C 1)).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero), leadingCoeff_X_add_C,
    one_pow, mul_one]

theorem shift_ne_zero {p : K[X]} (hp : p ≠ 0) : p.comp (X + C 1) ≠ 0 := by
  intro h
  have := shift_leadingCoeff p
  rw [h, leadingCoeff_zero] at this
  exact hp (leadingCoeff_eq_zero.mp this.symm)

theorem pw_shift_sub_lt {p : K[X]} (hp : p ≠ 0) (a : K) :
    pw (C a * (p.comp (X + C 1) - p)) < pw p := by
  rw [pw_of_ne hp]
  by_cases h : C a * (p.comp (X + C 1) - p) = 0
  · rw [h, pw_zero]; omega
  rw [pw_of_ne h]
  have hd : p.comp (X + C 1) - p ≠ 0 := fun h' => h (by rw [h', mul_zero])
  have hcp := shift_ne_zero hp
  have hdeg : degree (p.comp (X + C 1)) = degree p := by
    rw [degree_eq_natDegree hcp, degree_eq_natDegree hp, shift_natDegree]
  have hlt := degree_sub_lt_left hdeg hcp (shift_leadingCoeff p)
  have hlt' : (p.comp (X + C 1) - p).natDegree < p.natDegree :=
    natDegree_lt_natDegree hd (hlt.trans_le hdeg.le)
  have := natDegree_C_mul_le a (p.comp (X + C 1) - p)
  omega

theorem pw_twist_le {p : K[X]} (hp : p ≠ 0) {ρ ρ₀ : K} (hne : ρ ≠ ρ₀) :
    C ρ * p.comp (X + C 1) - C ρ₀ * p ≠ 0 ∧ pw (C ρ * p.comp (X + C 1) - C ρ₀ * p) ≤ pw p := by
  set q := C ρ * p.comp (X + C 1) - C ρ₀ * p
  have hcoeff : q.coeff p.natDegree = (ρ - ρ₀) * p.leadingCoeff := by
    simp only [q, coeff_sub, coeff_C_mul]
    rw [← shift_natDegree p, coeff_natDegree, shift_leadingCoeff, shift_natDegree, coeff_natDegree]
    ring
  have hq : q ≠ 0 := fun h => by
    rw [h, coeff_zero] at hcoeff
    exact mul_ne_zero (sub_ne_zero.mpr hne) (leadingCoeff_ne_zero.mpr hp) hcoeff.symm
  refine ⟨hq, ?_⟩
  rw [pw_of_ne hq, pw_of_ne hp]
  have h1 : q.natDegree ≤ p.natDegree := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (shift_natDegree p).le
    · exact natDegree_C_mul_le _ _
  omega

variable [CharZero K]

theorem eq_zero_of_eval_nat {p : K[X]} (h : ∀ n : ℕ, p.eval (n : K) = 0) : p = 0 := by
  apply eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → K))
  · rintro _ ⟨n, rfl⟩; exact h n
  · exact Set.infinite_range_of_injective Nat.cast_injective

/-- **Independence of exponential polynomials on `ℕ`.** -/
theorem expPoly_indep (R : Finset K) (h0 : ∀ ρ ∈ R, ρ ≠ 0) :
    ∀ Q : K → K[X], (∀ n : ℕ, ∑ ρ ∈ R, (Q ρ).eval (n : K) * ρ ^ n = 0) → ∀ ρ ∈ R, Q ρ = 0 := by
  intro Q
  induction hμ : ∑ ρ ∈ R, pw (Q ρ) using Nat.strong_induction_on generalizing Q with
  | _ μ ih =>
  intro hsum
  by_contra hcon
  push Not at hcon
  obtain ⟨ρ₀, hρ₀R, hQ₀⟩ := hcon
  classical
  let Q' : K → K[X] := fun ρ => C ρ * (Q ρ).comp (X + C 1) - C ρ₀ * Q ρ
  have hsum' : ∀ n : ℕ, ∑ ρ ∈ R, (Q' ρ).eval (n : K) * ρ ^ n = 0 := by
    intro n
    have e : ∀ ρ, (Q' ρ).eval (n : K) * ρ ^ n =
        (Q ρ).eval ((n + 1 : ℕ) : K) * ρ ^ (n + 1) - ρ₀ * ((Q ρ).eval (n : K) * ρ ^ n) := by
      intro ρ
      simp only [Q', eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_succ]
      ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero, sub_zero]
  have hlt : ∑ ρ ∈ R, pw (Q' ρ) < μ := by
    rw [← hμ]
    apply Finset.sum_lt_sum
    · intro ρ _
      by_cases hρ : ρ = ρ₀
      · subst hρ
        have : Q' ρ = C ρ * ((Q ρ).comp (X + C 1) - Q ρ) := by simp only [Q']; ring
        rw [this]; exact (pw_shift_sub_lt hQ₀ ρ).le
      · by_cases hQ : Q ρ = 0
        · simp [Q', hQ, pw_zero]
        · exact (pw_twist_le hQ hρ).2
    · refine ⟨ρ₀, hρ₀R, ?_⟩
      have : Q' ρ₀ = C ρ₀ * ((Q ρ₀).comp (X + C 1) - Q ρ₀) := by simp only [Q']; ring
      rw [this]; exact pw_shift_sub_lt hQ₀ ρ₀
  have hzero := ih _ hlt Q' rfl hsum'
  by_cases hother : ∃ ρ₁ ∈ R, ρ₁ ≠ ρ₀ ∧ Q ρ₁ ≠ 0
  · obtain ⟨ρ₁, hρ₁R, hne, hQ₁⟩ := hother
    exact (pw_twist_le hQ₁ hne).1 (hzero ρ₁ hρ₁R)
  · push Not at hother
    apply hQ₀
    apply eq_zero_of_eval_nat
    intro n
    have := hsum n
    rw [Finset.sum_eq_single ρ₀ (fun ρ hρ hne => by rw [hother ρ hρ hne]; simp)
      (fun h => absurd hρ₀R h)] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ (h0 ρ₀ hρ₀R))


/-! ### Substitution helpers -/

theorem poly_eval_aeval {σ : Type*} (A : MvPolynomial σ K) (h : σ → K[X]) (x : K) :
    (MvPolynomial.aeval h A).eval x = MvPolynomial.eval (fun k => (h k).eval x) A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.polynomial_eval_eval₂]
  have : (Polynomial.evalRingHom x).comp (algebraMap K K[X]) = RingHom.id K := by
    ext; simp
  rw [this]; rfl

theorem mv_eval_aeval {σ τ : Type*} (A : MvPolynomial σ K) (h : σ → MvPolynomial τ K)
    (u : τ → K) :
    MvPolynomial.eval u (MvPolynomial.aeval h A) = MvPolynomial.eval (fun k => MvPolynomial.eval u (h k)) A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
  have : (MvPolynomial.eval u).comp (algebraMap K (MvPolynomial τ K)) = RingHom.id K := by
    ext; simp
  rw [this]; rfl

/-! ### Multivariate exponential polynomials on a subgroup -/

section Subgroup

variable {d0 d1 s : ℕ}

/-- The character `y ↦ y^γ` of `(K^×)^{d₁}`. -/
def chr (y : Fin d1 → Kˣ) (γ : Fin d1 → ℤ) : K := ∏ j, ((y j : Kˣ) : K) ^ (γ j)

theorem chr_mul (y y' : Fin d1 → Kˣ) (γ : Fin d1 → ℤ) : chr (y * y') γ = chr y γ * chr y' γ := by
  simp only [chr, Pi.mul_apply, Units.val_mul, mul_zpow, Finset.prod_mul_distrib]

theorem chr_pow (y : Fin d1 → Kˣ) (γ : Fin d1 → ℤ) (n : ℕ) : chr (y ^ n) γ = chr y γ ^ n := by
  induction n with
  | zero => simp [chr]
  | succ n ih => rw [pow_succ, chr_mul, ih, pow_succ]

theorem chr_ne_zero (y : Fin d1 → Kˣ) (γ : Fin d1 → ℤ) : chr y γ ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (Units.ne_zero _)

/-- A subset of `K^{d₀} × (K^×)^{d₁}` containing the identity and closed under the group law. -/
structure IsSubmonoidG (S : Set ((Fin d0 → K) × (Fin d1 → Kˣ))) : Prop where
  one_mem : ((0 : Fin d0 → K), (1 : Fin d1 → Kˣ)) ∈ S
  closed_add : ∀ g ∈ S, ∀ g' ∈ S, (g.1 + g'.1, g.2 * g'.2) ∈ S

theorem IsSubmonoidG.nsmul_mem {S : Set ((Fin d0 → K) × (Fin d1 → Kˣ))} (hS : IsSubmonoidG S)
    {g : (Fin d0 → K) × (Fin d1 → Kˣ)} (hg : g ∈ S) (n : ℕ) : (n • g.1, g.2 ^ n) ∈ S := by
  induction n with
  | zero => simpa using hS.one_mem
  | succ n ih =>
    have := hS.closed_add _ ih g hg
    rw [succ_nsmul, pow_succ]; exact this

/-- **Base case**: a polynomial vanishing on the image of a spanning additive submonoid is zero. -/
theorem eq_zero_of_vanish_on_span {S : Set ((Fin d0 → K) × (Fin d1 → Kˣ))} (hS : IsSubmonoidG S)
    (L : (Fin d0 → K) →ₗ[K] (Fin s → K))
    (hspan : Submodule.span K ((fun g : (Fin d0 → K) × (Fin d1 → Kˣ) => L g.1) '' S) = ⊤)
    {A : MvPolynomial (Fin s) K} (hA : ∀ g ∈ S, MvPolynomial.eval (L g.1) A = 0) : A = 0 := by
  classical
  set Cs := (fun g : (Fin d0 → K) × (Fin d1 → Kˣ) => L g.1) '' S
  -- closure of `C` under `ℕ`-combinations
  have hcomb : ∀ (t : Finset (Fin s → K)), (↑t ⊆ Cs) → ∀ n : (Fin s → K) → ℕ,
      ∃ g ∈ S, L g.1 = ∑ c ∈ t, n c • c := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _ n; exact ⟨_, hS.one_mem, by simp⟩
    | insert c t hc ih =>
      intro ht n
      obtain ⟨g, hg, hgL⟩ := ih (fun x hx => ht (Finset.mem_insert_of_mem hx)) n
      obtain ⟨g0, hg0, hg0L⟩ := ht (Finset.mem_insert_self c t)
      refine ⟨_, hS.closed_add _ (hS.nsmul_mem hg0 (n c)) g hg, ?_⟩
      simp only [map_add, map_nsmul, hg0L, hgL, Finset.sum_insert hc]
  -- a basis inside `C`
  obtain ⟨b, hbC, hbspan, hbli⟩ := exists_linearIndependent K Cs
  have hbfin : b.Finite := hbli.setFinite
  have : Fintype b := hbfin.fintype
  have hbtop : Submodule.span K b = ⊤ := hbspan.trans hspan
  let bas : Module.Basis b K (Fin s → K) := Module.Basis.mk hbli (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hbtop])
  -- the pulled-back polynomial
  let A' : MvPolynomial b K := MvPolynomial.aeval (fun k => ∑ i : b, MvPolynomial.C (i.1 k) * MvPolynomial.X i) A
  have hA' : ∀ u : b → K, MvPolynomial.eval u A' = MvPolynomial.eval (∑ i : b, u i • i.1) A := by
    intro u
    simp only [A', mv_eval_aeval, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    congr 2
    funext k
    simp [Finset.sum_apply, mul_comm]
  have hA'0 : A' = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
    intro u hu
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_range, forall_const] at hu
    choose n hn using hu
    rw [hA', map_zero]
    obtain ⟨g, hg, hgL⟩ := hcomb (Finset.univ.image (fun i : b => i.1)) (by
        intro x hx
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
        obtain ⟨i, rfl⟩ := hx
        exact hbC i.2)
      (fun c => if h : c ∈ b then n ⟨c, h⟩ else 0)
    have := hA g hg
    rw [hgL, Finset.sum_image (fun i _ j _ h => Subtype.ext h)] at this
    convert this using 3
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [← hn, dif_pos i.2, Nat.cast_smul_eq_nsmul]
  apply MvPolynomial.funext
  intro t
  rw [map_zero]
  have : t = ∑ i : b, bas.repr t i • i.1 := by
    conv_lhs => rw [← bas.sum_repr t]
    exact Finset.sum_congr rfl fun i _ => by rw [Module.Basis.mk_apply]
  rw [this, ← hA', hA'0, map_zero]

/-- **Independence of exponential polynomials on a subgroup** (the core of Roy, DALAG Prop. 5.6).
If `Σ_{i ∈ s₀} A_i(L x) y^{γ_i}` vanishes on `S`, the characters `y^{γ_i}` are pairwise distinct on `S`,
and `L(S_x)` spans `K^s`, then every `A_i = 0`. -/
theorem expPoly_indep_subgroup [CharZero K] {S : Set ((Fin d0 → K) × (Fin d1 → Kˣ))}
    (hS : IsSubmonoidG S) (L : (Fin d0 → K) →ₗ[K] (Fin s → K))
    (hspan : Submodule.span K ((fun g : (Fin d0 → K) × (Fin d1 → Kˣ) => L g.1) '' S) = ⊤)
    {ι : Type*} : ∀ (s0 : Finset ι) (A : ι → MvPolynomial (Fin s) K) (γ : ι → Fin d1 → ℤ),
      (∀ i ∈ s0, ∀ j ∈ s0, i ≠ j → ∃ g ∈ S, chr g.2 (γ i) ≠ chr g.2 (γ j)) →
      (∀ g ∈ S, ∑ i ∈ s0, MvPolynomial.eval (L g.1) (A i) * chr g.2 (γ i) = 0) →
      ∀ i ∈ s0, A i = 0 := by
  classical
  intro s0
  induction hcard : s0.card using Nat.strong_induction_on generalizing s0 with
  | _ N ih =>
  intro A γ hγ hf i1 hi1
  -- restriction to lines
  have line : ∀ g ∈ S, ∀ g' ∈ S, ∑ i ∈ s0.filter (fun i => chr g.2 (γ i) = chr g.2 (γ i1)),
      MvPolynomial.eval (L g'.1) (A i) * chr g'.2 (γ i) = 0 := by
    intro g hg g' hg'
    let P : ι → K[X] := fun i => C (chr g'.2 (γ i)) *
      MvPolynomial.aeval (fun k => C (L g'.1 k) + C (L g.1 k) * X) (A i)
    have hP : ∀ i (x : K), (P i).eval x =
        MvPolynomial.eval (fun k => L g'.1 k + x * L g.1 k) (A i) * chr g'.2 (γ i) := by
      intro i x
      rw [eval_mul, eval_C, poly_eval_aeval, mul_comm]
      congr 1
      apply congrArg (fun f => MvPolynomial.eval f (A i))
      funext k
      simp only [eval_add, eval_C, eval_mul, eval_X]
      ring
    have hn : ∀ n : ℕ, ∑ i ∈ s0, (P i).eval (n : K) * chr g.2 (γ i) ^ n = 0 := by
      intro n
      have hmem := hS.closed_add _ hg' _ (hS.nsmul_mem hg n)
      have := hf _ hmem
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      have harg : L (g'.1 + n • g.1) = fun k => L g'.1 k + (n : K) * L g.1 k := by
        funext k; rw [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      rw [hP, chr_mul, chr_pow, harg]
      ring
    let R := s0.image fun i => chr g.2 (γ i)
    let Q : K → K[X] := fun ρ => ∑ i ∈ s0.filter (fun i => chr g.2 (γ i) = ρ), P i
    have hQ : ∀ n : ℕ, ∑ ρ ∈ R, (Q ρ).eval (n : K) * ρ ^ n = 0 := by
      intro n
      rw [← hn n]
      simp only [Q, eval_finsetSum, Finset.sum_mul]
      rw [Finset.sum_image' (fun i => (P i).eval (n : K) * chr g.2 (γ i) ^ n)]
      intro ρ _
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hzero := expPoly_indep R (fun ρ hρ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hρ; exact chr_ne_zero _ _) Q hQ
      (chr g.2 (γ i1)) (Finset.mem_image_of_mem _ hi1)
    have := congrArg (fun q : K[X] => q.eval 0) hzero
    simp only [Q, eval_finsetSum, eval_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP]; simp
  by_cases hsep : ∃ g ∈ S, ∃ j ∈ s0, chr g.2 (γ j) ≠ chr g.2 (γ i1)
  · obtain ⟨g, hg, j, hj, hne⟩ := hsep
    set s1 := s0.filter (fun i => chr g.2 (γ i) = chr g.2 (γ i1))
    have hlt : s1.card < N := by
      rw [← hcard]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
      have : j ∈ s1 := h ▸ hj
      exact hne (Finset.mem_filter.mp this).2
    exact ih _ hlt s1 rfl A γ (fun i hi j hj hij => hγ i (Finset.mem_filter.mp hi).1 j
      (Finset.mem_filter.mp hj).1 hij) (fun g' hg' => line g hg g' hg') i1
      (Finset.mem_filter.mpr ⟨hi1, rfl⟩)
  · push Not at hsep
    have hsingle : ∀ j ∈ s0, j = i1 := by
      intro j hj
      by_contra hne
      obtain ⟨g, hg, hneq⟩ := hγ j hj i1 hi1 hne
      exact hneq (hsep g hg j hj)
    apply eq_zero_of_vanish_on_span hS L hspan
    intro g hg
    have := hf g hg
    rw [Finset.sum_eq_single i1 (fun j hj hne => absurd (hsingle j hj) hne)
      (fun h => absurd hi1 h)] at this
    exact (mul_eq_zero.mp this).resolve_right (chr_ne_zero _ _)

end Subgroup

end StrongSix.M2

end


/- Public source module StrongSix.M2.Geom -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The geometric layer for Roy's proof

`G = K^{d₀} × (K^×)^{d₁}` is embedded in `K^{d₀ + 2 d₁}` by `pt (x, y) = (x, y, y⁻¹)`. Polynomials live in
`B = K[X, Y, Z]` (`V3 d₀ d₁` variables).

* `pt`, `gmul`: the embedding and the group law.
* `vanish E`: the ideal of polynomials vanishing on `pt '' E`.
* `zeros 𝒫`: the points of `G` where every polynomial in `𝒫` vanishes.
* `IsSubgroupG`: a subgroup of `G`.
-/

open MvPolynomial

namespace StrongSix.M2

open StrongSix.Thm1

variable {K : Type*} [Field K] [CharZero K] {d0 d1 : ℕ}

/-- The variables `X₁..X_{d₀}, Y₁..Y_{d₁}, Z₁..Z_{d₁}`. -/
abbrev V3 (d0 d1 : ℕ) := Fin d0 ⊕ (Fin d1 ⊕ Fin d1)

/-- The embedding `(x, y) ↦ (x, y, y⁻¹)`. -/
def pt (g : GPt K d0 d1) : V3 d0 d1 → K :=
  Sum.elim g.1 (Sum.elim (fun j => (g.2 j : K)) fun j => ((g.2 j)⁻¹ : Kˣ))

/-- The group law of `G`. -/
def gmul (g h : GPt K d0 d1) : GPt K d0 d1 := (g.1 + h.1, g.2 * h.2)

/-- The inverse in `G`. -/
def ginv (g : GPt K d0 d1) : GPt K d0 d1 := (-g.1, g.2⁻¹)

/-- The ideal of polynomials vanishing on `E`. -/
def vanish (E : Set (GPt K d0 d1)) : Ideal (MvPolynomial (V3 d0 d1) K) := {
  carrier := {P | ∀ g ∈ E, eval (pt g) P = 0}, add_mem' ha hb g hg := by simp [ha g hg, hb g hg]

  zero_mem' g _ := by simp
  smul_mem' c P hP g hg := by simp [hP g hg] }

/-- The zero set in `G` of a family of polynomials. -/
def zeros (Ps : Set (MvPolynomial (V3 d0 d1) K)) : Set (GPt K d0 d1) :=
  {g | ∀ P ∈ Ps, eval (pt g) P = 0}

/-- A subgroup of `G`. -/
structure IsSubgroupG (E : Set (GPt K d0 d1)) : Prop where
  one_mem : GPt.zero ∈ E
  mul_mem : ∀ g ∈ E, ∀ h ∈ E, gmul g h ∈ E
  inv_mem : ∀ g ∈ E, ginv g ∈ E

theorem IsSubgroupG.toSubmonoidG {E : Set (GPt K d0 d1)} (h : IsSubgroupG E) : IsSubmonoidG E :=
  ⟨h.one_mem, h.mul_mem⟩

theorem chr_add (y : Fin d1 → Kˣ) (a b : Fin d1 → ℤ) : chr y (a + b) = chr y a * chr y b := by
  simp only [chr, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => zpow_add₀ (Units.ne_zero _) _ _

theorem chr_sub (y : Fin d1 → Kˣ) (a b : Fin d1 → ℤ) : chr y (a - b) = chr y a / chr y b := by
  rw [eq_div_iff (chr_ne_zero y b), ← chr_add, sub_add_cancel]

/-- The `Y, Z` part of a monomial evaluated at `pt (x, y)`. -/
theorem prod_pt (g : GPt K d0 d1) (m : V3 d0 d1 →₀ ℕ) :
    (∏ v, pt g v ^ m v) = (∏ k, g.1 k ^ m (Sum.inl k)) *
      chr g.2 (fun j => (m (Sum.inr (Sum.inl j)) : ℤ) - m (Sum.inr (Sum.inr j))) := by
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [pt, Sum.elim_inl, Sum.elim_inr, chr, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [zpow_sub₀ (Units.ne_zero _), zpow_natCast, zpow_natCast, Units.val_inv_eq_inv_val, inv_pow,
    div_eq_mul_inv]

theorem eval_pt (g : GPt K d0 d1) (P : MvPolynomial (V3 d0 d1) K) :
    eval (pt g) P = ∑ m ∈ P.support, P.coeff m * ((∏ k, g.1 k ^ m (Sum.inl k)) *
      chr g.2 (fun j => (m (Sum.inr (Sum.inl j)) : ℤ) - m (Sum.inr (Sum.inr j)))) := by
  rw [eval_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← prod_pt]
  congr 1
  exact Finsupp.prod_fintype m (fun i e => pt g i ^ e) (fun _ => pow_zero _)

end StrongSix.M2

end


/- Public source module StrongSix.M2.Hilbert -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Hilbert functions of homogeneous ideals

Let `A = K[z₁, …, z_m]` with the standard grading, `A_k` the homogeneous polynomials of degree `k`, and
`J` a homogeneous ideal. The **Hilbert function** is

  `hilb J k = dim A_k − dim (J ∩ A_k)`.

* `hilb_colon`: for a variable `z = X i`,
  `hilb J (k+1) = hilb (J + (z)) (k+1) + hilb (J : z) k`.
  This is the exact sequence `0 → (A/(J:z))(−1) →z→ A/J → A/(J+z) → 0`, read off in degree `k+1`.
* `hilb_evPoly` (**Hilbert–Serre**, qualitative form): some iterated forward difference of
  `k ↦ hilb J k` vanishes for all large `k`, so `hilb J` is eventually a polynomial. The proof is by
  Noetherian induction on `J` using `hilb_colon`.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

variable {K : Type*} [Field K] {m : ℕ}



/-- A homogeneous ideal: closed under taking homogeneous components. -/
def HomIdeal (J : Ideal (MvPolynomial (Fin m) K)) : Prop := ∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J

/-- `A_k`. -/
abbrev Adeg (K : Type*) [Field K] (m k : ℕ) : Submodule K (MvPolynomial (Fin m) K) :=
  homogeneousSubmodule (Fin m) K k

theorem finiteDimensional_Adeg (k : ℕ) : FiniteDimensional K (Adeg K m k) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (σ := Fin m) (R := K) k)

/-- `J ∩ A_k`, as a `K`-subspace. -/
noncomputable def Jdeg (J : Ideal (MvPolynomial (Fin m) K)) (k : ℕ) : Submodule K (MvPolynomial (Fin m) K) := J.restrictScalars K ⊓ Adeg K m k

theorem finiteDimensional_Jdeg (J : Ideal (MvPolynomial (Fin m) K)) (k : ℕ) : FiniteDimensional K (Jdeg J k) := by
  letI := finiteDimensional_Adeg (K := K) (m := m) k
  exact Submodule.finiteDimensional_of_le (inf_le_right : Jdeg J k ≤ Adeg K m k)

/-- **The Hilbert function** `dim A_k − dim J_k`. -/
noncomputable def hilb (J : Ideal (MvPolynomial (Fin m) K)) (k : ℕ) : ℕ :=
  finrank K (Adeg K m k) - finrank K (Jdeg J k)

theorem finrank_Jdeg_le (J : Ideal (MvPolynomial (Fin m) K)) (k : ℕ) : finrank K (Jdeg J k) ≤ finrank K (Adeg K m k) := by
  letI := finiteDimensional_Adeg (K := K) (m := m) k
  exact Submodule.finrank_mono (inf_le_right : Jdeg J k ≤ Adeg K m k)

/-- The colon ideal `(J : z) = {q | z q ∈ J}`. -/
noncomputable def colonX (J : Ideal (MvPolynomial (Fin m) K)) (z : (MvPolynomial (Fin m) K)) : Ideal (MvPolynomial (Fin m) K) := Submodule.comap (LinearMap.mulLeft (MvPolynomial (Fin m) K) z) J

theorem mem_colonX {J : Ideal (MvPolynomial (Fin m) K)} {z q : (MvPolynomial (Fin m) K)} : q ∈ colonX J z ↔ z * q ∈ J := Iff.rfl

theorem le_colonX (J : Ideal (MvPolynomial (Fin m) K)) (z : (MvPolynomial (Fin m) K)) : J ≤ colonX J z := fun _ hq => J.mul_mem_left z hq

/-! ### Homogeneous components of `X i * q` -/

theorem degree_sub_single {d : Fin m →₀ ℕ} {i : Fin m} (hi : i ∈ d.support) :
    (d - Finsupp.single i 1).degree + 1 = d.degree := by
  have hle : Finsupp.single i 1 ≤ d := by
    rw [Finsupp.single_le_iff]; exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single] at this
  exact this

theorem homogeneousComponent_X_mul (i : Fin m) (n : ℕ) (q : (MvPolynomial (Fin m) K)) :
    homogeneousComponent (n + 1) (X i * q) = X i * homogeneousComponent n q := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_X_mul', coeff_X_mul']
  by_cases hi : i ∈ d.support
  · simp only [hi, ↓reduceIte, coeff_homogeneousComponent]
    have h := degree_sub_single hi
    by_cases hd : d.degree = n + 1
    · simp only [hd, show (d - Finsupp.single i 1).degree = n by omega, ↓reduceIte]
    · simp only [hd, show (d - Finsupp.single i 1).degree ≠ n by omega, ↓reduceIte]
  · simp [hi]

theorem homogeneousComponent_zero_X_mul (i : Fin m) (q : (MvPolynomial (Fin m) K)) :
    homogeneousComponent 0 (X i * q) = 0 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_X_mul']
  by_cases hi : i ∈ d.support
  · have h := degree_sub_single hi
    simp [show d.degree ≠ 0 by omega]
  · simp [hi]

/-! ### Homogeneity is preserved -/

theorem HomIdeal.sup_X {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) (i : Fin m) :
    HomIdeal (J ⊔ Ideal.span {X i}) := by
  intro p hp n
  obtain ⟨j, hj, r, hr, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  rw [map_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (hJ j hj n)) (Submodule.mem_sup_right ?_)
  rw [mul_comm]
  cases n with
  | zero => rw [homogeneousComponent_zero_X_mul]; exact zero_mem _
  | succ n =>
    rw [homogeneousComponent_X_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨_, mul_comm _ _⟩

theorem HomIdeal.colonX {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) (i : Fin m) :
    HomIdeal (colonX J (X i)) := by
  intro q hq n
  rw [mem_colonX, ← homogeneousComponent_X_mul]
  exact hJ _ hq _

/-! ### The colon identity -/

/-- Multiplication by `z`, as a `K`-linear map. -/
noncomputable abbrev mz (z : (MvPolynomial (Fin m) K)) : (MvPolynomial (Fin m) K) →ₗ[K] (MvPolynomial (Fin m) K) := LinearMap.mulLeft K z

theorem mz_injective (i : Fin m) : Function.Injective (mz (K := K) (X i : (MvPolynomial (Fin m) K))) := fun a b h => by
  have : (X i : (MvPolynomial (Fin m) K)) * a = X i * b := h
  exact mul_left_cancel₀ (X_ne_zero i) this

theorem mem_Adeg_X_mul {i : Fin m} {k : ℕ} {a : (MvPolynomial (Fin m) K)} (ha : a ∈ Adeg K m k) :
    X i * a ∈ Adeg K m (k + 1) := by
  have := (isHomogeneous_X K i).mul ha
  rw [add_comm] at this
  exact this

/-- `(J + (z))_{k+1} = J_{k+1} + z A_k`. -/
theorem Jdeg_sup_X {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) (i : Fin m) (k : ℕ) :
    Jdeg (J ⊔ Ideal.span {X i}) (k + 1) = Jdeg J (k + 1) ⊔ (Adeg K m k).map (mz (X i)) := by
  apply le_antisymm
  · rintro p ⟨hp, hpk⟩
    obtain ⟨j, hj, r, hr, hsum⟩ := Submodule.mem_sup.mp hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    have hpe : p = homogeneousComponent (k + 1) p := (homogeneousComponent_of_mem hpk).trans (by simp) |>.symm
    rw [hpe, ← hsum, map_add, mul_comm q, homogeneousComponent_X_mul]
    refine Submodule.add_mem_sup ⟨hJ j hj (k + 1), homogeneousComponent_isHomogeneous _ _⟩ ?_
    exact ⟨_, homogeneousComponent_isHomogeneous _ _, rfl⟩
  · refine sup_le (inf_le_inf_right _ (Submodule.restrictScalars_mono _ le_sup_left)) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a, mul_comm _ _⟩), ?_⟩
    exact mem_Adeg_X_mul ha

/-- `J_{k+1} ∩ z A_k = z (J : z)_k`. -/
theorem Jdeg_inf_X {J : Ideal (MvPolynomial (Fin m) K)} (i : Fin m) (k : ℕ) :
    Jdeg J (k + 1) ⊓ (Adeg K m k).map (mz (X i)) = (Jdeg (colonX J (X i)) k).map (mz (X i)) := by
  apply le_antisymm
  · rintro p ⟨⟨hpJ, -⟩, a, ha, rfl⟩
    exact ⟨a, ⟨hpJ, ha⟩, rfl⟩
  · rintro _ ⟨a, ⟨haJ, ha⟩, rfl⟩
    exact ⟨⟨haJ, mem_Adeg_X_mul ha⟩, a, ha, rfl⟩

theorem finrank_map_mz (i : Fin m) (U : Submodule K (MvPolynomial (Fin m) K)) [FiniteDimensional K U] :
    finrank K (U.map (mz (X i))) = finrank K U :=
  LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (mz_injective i) U).symm

/-- **The colon identity.** -/
theorem hilb_colon {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) (i : Fin m) (k : ℕ) :
    hilb J (k + 1) = hilb (J ⊔ Ideal.span {X i}) (k + 1) + hilb (colonX J (X i)) k := by
  letI := finiteDimensional_Adeg (K := K) (m := m) k
  letI := finiteDimensional_Jdeg J (k + 1)
  letI := finiteDimensional_Jdeg (colonX J (X i)) k
  unfold hilb
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Jdeg J (k + 1)) ((Adeg K m k).map (mz (X i)))
  rw [← Jdeg_sup_X hJ i k, Jdeg_inf_X i k, finrank_map_mz, finrank_map_mz] at h1
  have h2 := finrank_Jdeg_le (J ⊔ Ideal.span {X i}) (k + 1)
  have h3 := finrank_Jdeg_le (colonX J (X i)) k
  have h4 := finrank_Jdeg_le J (k + 1)
  omega

/-! ### Eventually polynomial functions -/

/-- `Δ f (k) = f (k+1) − f k`. -/
abbrev Δ (f : ℕ → ℤ) : ℕ → ℤ := fwdDiff 1 f

/-- `f` is eventually polynomial: some iterated forward difference vanishes for large `k`. -/
def EvPoly (f : ℕ → ℤ) : Prop := ∃ n, ∀ᶠ k in Filter.atTop, (Δ^[n] f) k = 0

/-- The shift `k ↦ f (k+1)`. -/
abbrev shift (f : ℕ → ℤ) : ℕ → ℤ := fun k => f (k + 1)

theorem Δ_add (f g : ℕ → ℤ) : Δ (f + g) = Δ f + Δ g := by
  funext k; simp [fwdDiff]

theorem iter_Δ_add (n : ℕ) (f g : ℕ → ℤ) : Δ^[n] (f + g) = Δ^[n] f + Δ^[n] g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, Δ_add, ih]

theorem iter_Δ_shift (n : ℕ) (f : ℕ → ℤ) : Δ^[n] (shift f) = shift (Δ^[n] f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show Δ (shift f) = shift (Δ f) from rfl, ih]

theorem iter_Δ_eventually_zero {f : ℕ → ℤ} {n : ℕ} (h : ∀ᶠ k in Filter.atTop, (Δ^[n] f) k = 0) :
    ∀ᶠ k in Filter.atTop, (Δ^[n + 1] f) k = 0 := by
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp h
  refine Filter.eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
  rw [Function.iterate_succ_apply']
  show (Δ^[n] f) (k + 1) - (Δ^[n] f) k = 0
  rw [hk0 k hk, hk0 (k + 1) (by omega), sub_zero]

theorem iter_Δ_eventually_zero_le {f : ℕ → ℤ} {n n' : ℕ} (hn : n ≤ n')
    (h : ∀ᶠ k in Filter.atTop, (Δ^[n] f) k = 0) : ∀ᶠ k in Filter.atTop, (Δ^[n'] f) k = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => exact h
  | succ j ih => exact iter_Δ_eventually_zero (ih (by omega))

theorem EvPoly.add {f g : ℕ → ℤ} (hf : EvPoly f) (hg : EvPoly g) : EvPoly (f + g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b, ?_⟩
  filter_upwards [iter_Δ_eventually_zero_le (le_max_left a b) ha,
    iter_Δ_eventually_zero_le (le_max_right a b) hb] with k h1 h2
  rw [iter_Δ_add, Pi.add_apply, h1, h2, add_zero]

theorem EvPoly.of_shift {f : ℕ → ℤ} (h : EvPoly (shift f)) : EvPoly f := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [iter_Δ_shift] at hn
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hn
  exact Filter.eventually_atTop.mpr ⟨k0 + 1, fun k hk => by
    have := hk0 (k - 1) (by omega)
    simpa [shift, show k - 1 + 1 = k by omega] using this⟩

theorem EvPoly.shift {f : ℕ → ℤ} (h : EvPoly f) : EvPoly (shift f) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  rw [iter_Δ_shift]
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hn
  exact Filter.eventually_atTop.mpr ⟨k0, fun k hk => hk0 (k + 1) (by omega)⟩

theorem EvPoly.of_Δ {f : ℕ → ℤ} (h : EvPoly (Δ f)) : EvPoly f := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by rw [Function.iterate_succ_apply]; exact hn⟩

theorem EvPoly.of_eventually_zero {f : ℕ → ℤ} (h : ∀ᶠ k in Filter.atTop, f k = 0) : EvPoly f :=
  ⟨0, h⟩

/-! ### Hilbert–Serre -/

theorem monomial_eq_X_mul {d : Fin m →₀ ℕ} {i : Fin m} (hi : 1 ≤ d i) (c : K) :
    monomial d c = X i * monomial (d - Finsupp.single i 1) c := by
  rw [X, monomial_mul_monomial, one_mul, add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)]

/-- If `J` contains every variable, `A_k ⊆ J` for `k ≥ 1`. -/
theorem Adeg_le_of_all_X {J : Ideal (MvPolynomial (Fin m) K)} (hall : ∀ i, X i ∈ J) {k : ℕ} (hk : 1 ≤ k) :
    Adeg K m k ≤ J.restrictScalars K := by
  intro p hp
  show p ∈ J
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hdeg : d.degree = k := by
    by_contra h; exact (Finsupp.mem_support_iff.mp hd) (hp.coeff_eq_zero h)
  have : ∃ i, 1 ≤ d i := by
    by_contra h
    push Not at h
    have : d = 0 := Finsupp.ext fun i => by simpa using Nat.lt_one_iff.mp (h i)
    rw [this, map_zero] at hdeg; omega
  obtain ⟨i, hi⟩ := this
  rw [monomial_eq_X_mul hi]
  exact J.mul_mem_right _ (hall i)

theorem hilb_eq_zero_of_all_X {J : Ideal (MvPolynomial (Fin m) K)} (hall : ∀ i, X i ∈ J) {k : ℕ} (hk : 1 ≤ k) :
    hilb J k = 0 := by
  unfold hilb
  have : Jdeg J k = Adeg K m k := le_antisymm inf_le_right (le_inf (Adeg_le_of_all_X hall hk) le_rfl)
  rw [this, Nat.sub_self]

/-- **Hilbert–Serre** (qualitative): the Hilbert function of a homogeneous ideal is eventually a
polynomial. -/
theorem hilb_evPoly (J : Ideal (MvPolynomial (Fin m) K)) (hJ : HomIdeal J) : EvPoly fun k => (hilb J k : ℤ) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  by_cases hall : ∀ i, X i ∈ J
  · exact EvPoly.of_eventually_zero (Filter.eventually_atTop.mpr ⟨1, fun k hk => by
      simp [hilb_eq_zero_of_all_X hall hk]⟩)
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  have hsup : J < J ⊔ Ideal.span {X i} :=
    lt_of_le_of_ne le_sup_left fun h => hi (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))
  have hP1 := ih _ hsup (hJ.sup_X i)
  by_cases hc : colonX J (X i) = J
  · -- `z` is a non-zero-divisor: `Δ hilb J = shift (hilb (J + z))`
    refine EvPoly.of_Δ ?_
    have : Δ (fun k => (hilb J k : ℤ)) = shift fun k => (hilb (J ⊔ Ideal.span {X i}) k : ℤ) := by
      funext k
      have := hilb_colon hJ i k
      rw [hc] at this
      show (hilb J (k + 1) : ℤ) - hilb J k = hilb (J ⊔ Ideal.span {X i}) (k + 1)
      omega
    rw [this]
    exact hP1.shift
  · have hlt : J < colonX J (X i) := lt_of_le_of_ne (le_colonX J (X i)) (Ne.symm hc)
    have hP2 := ih _ hlt (hJ.colonX i)
    refine EvPoly.of_shift ?_
    have : shift (fun k => (hilb J k : ℤ)) =
        shift (fun k => (hilb (J ⊔ Ideal.span {X i}) k : ℤ)) + fun k => (hilb (colonX J (X i)) k : ℤ) := by
      funext k
      simp only [shift, Pi.add_apply]
      have := hilb_colon hJ i k
      omega
    rw [this]
    exact hP1.shift.add hP2

end StrongSix.M2

end


/- Public source module StrongSix.M2.HilbertPoly -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Hilbert polynomial

* `hilb_colon_hom`: for any homogeneous `f ≠ 0` of degree `e`,
  `hilb J (k+e) = hilb (J + (f)) (k+e) + hilb (J : f) k`.
* `evPoly_poly`: an eventually polynomial `ℕ → ℤ` (some `Δⁿ` eventually zero) agrees for large `k`
  with an honest polynomial `P ∈ ℚ[X]`. This is the Gregory–Newton formula.
* `hpoly J`: the Hilbert polynomial of a homogeneous ideal, unique by `poly_unique`.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

variable {K : Type*} [Field K] {m : ℕ}



/-! ### Products with a homogeneous element -/

theorem homogeneousComponent_mul_hom {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e) (n : ℕ) (q : (MvPolynomial (Fin m) K)) :
    homogeneousComponent (n + e) (f * q) = f * homogeneousComponent n q := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
  have hterm : ∀ j, homogeneousComponent (n + e) (f * homogeneousComponent j q) =
      if j = n then f * homogeneousComponent n q else 0 := by
    intro j
    rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous j q))]
    by_cases h : j = n
    · subst h; simp [add_comm]
    · simp only [h, show n + e ≠ e + j by omega, ↓reduceIte]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), mul_zero]

theorem homogeneousComponent_mul_hom_lt {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e) {N : ℕ}
    (hN : N < e) (q : (MvPolynomial (Fin m) K)) : homogeneousComponent N (f * q) = 0 := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous j q))]
  simp only [show N ≠ e + j by omega, ↓reduceIte]

theorem HomIdeal.sup_hom {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e) :
    HomIdeal (J ⊔ Ideal.span {f}) := by
  intro p hp n
  obtain ⟨j, hj, r, hr, rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hr
  rw [map_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (hJ j hj n)) (Submodule.mem_sup_right ?_)
  rw [mul_comm]
  by_cases hn : n < e
  · rw [homogeneousComponent_mul_hom_lt hf hn]; exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    rw [add_comm, homogeneousComponent_mul_hom hf]
    exact Ideal.mem_span_singleton'.mpr ⟨_, mul_comm _ _⟩

theorem HomIdeal.colon_hom {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e) :
    HomIdeal (M2.colonX J f) := by
  intro q hq n
  rw [mem_colonX, ← homogeneousComponent_mul_hom hf]
  exact hJ _ hq _

theorem mz_injective_of_ne {f : (MvPolynomial (Fin m) K)} (hf : f ≠ 0) : Function.Injective (mz (K := K) f) :=
  fun a b h => mul_left_cancel₀ hf (show f * a = f * b from h)

theorem mem_Adeg_mul {f : (MvPolynomial (Fin m) K)} {e k : ℕ} (hf : f.IsHomogeneous e) {a : (MvPolynomial (Fin m) K)} (ha : a ∈ Adeg K m k) :
    f * a ∈ Adeg K m (k + e) := by
  have := hf.mul ha
  rw [add_comm] at this
  exact this

theorem Jdeg_sup_hom {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e)
    (k : ℕ) :
    Jdeg (J ⊔ Ideal.span {f}) (k + e) = Jdeg J (k + e) ⊔ (Adeg K m k).map (mz f) := by
  apply le_antisymm
  · rintro p ⟨hp, hpk⟩
    obtain ⟨j, hj, r, hr, hsum⟩ := Submodule.mem_sup.mp hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.mp hr
    have hpe : homogeneousComponent (k + e) p = p := homogeneousComponent_eq_self hpk
    rw [← hpe, ← hsum, map_add, mul_comm q, homogeneousComponent_mul_hom hf]
    refine Submodule.add_mem_sup ⟨hJ j hj (k + e), homogeneousComponent_isHomogeneous _ _⟩ ?_
    exact ⟨_, homogeneousComponent_isHomogeneous _ _, rfl⟩
  · refine sup_le (inf_le_inf_right _ (Submodule.restrictScalars_mono _ le_sup_left)) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨a, mul_comm _ _⟩),
      mem_Adeg_mul hf ha⟩

theorem Jdeg_inf_hom {J : Ideal (MvPolynomial (Fin m) K)} {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e) (k : ℕ) :
    Jdeg J (k + e) ⊓ (Adeg K m k).map (mz f) = (Jdeg (colonX J f) k).map (mz f) := by
  apply le_antisymm
  · rintro p ⟨⟨hpJ, -⟩, a, ha, rfl⟩
    exact ⟨a, ⟨hpJ, ha⟩, rfl⟩
  · rintro _ ⟨a, ⟨haJ, ha⟩, rfl⟩
    exact ⟨⟨haJ, mem_Adeg_mul hf ha⟩, a, ha, rfl⟩

/-- **The colon identity for a homogeneous element of degree `e`.** -/
theorem hilb_colon_hom {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e)
    (hf0 : f ≠ 0) (k : ℕ) :
    hilb J (k + e) = hilb (J ⊔ Ideal.span {f}) (k + e) + hilb (colonX J f) k := by
  letI := finiteDimensional_Adeg (K := K) (m := m) k
  letI := finiteDimensional_Jdeg J (k + e)
  letI := finiteDimensional_Jdeg (colonX J f) k
  unfold hilb
  have hinj := mz_injective_of_ne (K := K) hf0
  have e1 : ∀ (U : Submodule K (MvPolynomial (Fin m) K)) [FiniteDimensional K U], finrank K (U.map (mz f)) = finrank K U :=
    fun U _ => LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U).symm
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Jdeg J (k + e)) ((Adeg K m k).map (mz f))
  rw [← Jdeg_sup_hom hJ hf k, Jdeg_inf_hom hf k, e1, e1] at h1
  have h2 := finrank_Jdeg_le (J ⊔ Ideal.span {f}) (k + e)
  have h3 := finrank_Jdeg_le (colonX J f) k
  have h4 := finrank_Jdeg_le J (k + e)
  omega

/-! ### From eventual polynomiality to a polynomial -/

theorem iter_Δ_zero_from {f : ℕ → ℤ} {N k0 : ℕ} (h : ∀ k ≥ k0, (Δ^[N] f) k = 0) :
    ∀ i, ∀ k ≥ k0, (Δ^[N + i] f) k = 0 := by
  intro i
  induction i with
  | zero => exact h
  | succ i ih =>
    intro k hk
    rw [← add_assoc, Function.iterate_succ_apply']
    show (Δ^[N + i] f) (k + 1) - (Δ^[N + i] f) k = 0
    rw [ih k hk, ih (k + 1) (by omega), sub_zero]

/-- **Gregory–Newton**: an eventually polynomial function is eventually a polynomial. -/
theorem evPoly_poly {f : ℕ → ℤ} (h : EvPoly f) :
    ∃ P : Polynomial ℚ, ∀ᶠ k in Filter.atTop, (f k : ℚ) = P.eval (k : ℚ) := by
  classical
  obtain ⟨N, hN⟩ := h
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hN
  have hzero : ∀ j, N ≤ j → (Δ^[j] f) k0 = 0 := fun j hj => by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact iter_Δ_zero_from hk0 i k0 le_rfl
  refine ⟨∑ j ∈ Finset.range N, Polynomial.C (((Δ^[j] f) k0 : ℚ) / j.factorial) *
      (descPochhammer ℚ j).comp (Polynomial.X - Polynomial.C (k0 : ℚ)), ?_⟩
  refine Filter.eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  -- Newton's formula
  have hnewton := shift_eq_sum_fwdDiff_iter (h := (1 : ℕ)) f n k0
  rw [smul_eq_mul, mul_one] at hnewton
  have hsum : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * (Δ^[j] f) k0 =
      ∑ j ∈ Finset.range N, (n.choose j : ℤ) * (Δ^[j] f) k0 := by
    have hA : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * (Δ^[j] f) k0 =
        ∑ j ∈ Finset.range (n + 1 + N), (n.choose j : ℤ) * (Δ^[j] f) k0 :=
      Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => by
        rw [Finset.mem_range] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have hB : ∑ j ∈ Finset.range N, (n.choose j : ℤ) * (Δ^[j] f) k0 =
        ∑ j ∈ Finset.range (n + 1 + N), (n.choose j : ℤ) * (Δ^[j] f) k0 :=
      Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j _ hj => by
        rw [Finset.mem_range] at hj
        rw [hzero j (by omega), mul_zero]
    rw [hA, hB]
  simp only [nsmul_eq_mul] at hnewton
  rw [hnewton, hsum]
  push_cast
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, show ((k0 : ℚ) + (n : ℚ) - k0) = ((n : ℕ) : ℚ) by ring,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  push_cast
  field_simp

/-- Two polynomials eventually equal on `ℕ` are equal. -/
theorem poly_unique {P Q : Polynomial ℚ} {f : ℕ → ℤ}
    (hP : ∀ᶠ k in Filter.atTop, (f k : ℚ) = P.eval (k : ℚ))
    (hQ : ∀ᶠ k in Filter.atTop, (f k : ℚ) = Q.eval (k : ℚ)) : P = Q := by
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp (hP.and hQ)
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((k0 + n : ℕ) : ℚ))
  · intro a b h; simpa using h
  · intro n
    have := hk0 (k0 + n) (by omega)
    show Polynomial.eval _ P = Polynomial.eval _ Q
    rw [← this.1, ← this.2]

/-- **The Hilbert polynomial** of a homogeneous ideal. -/
noncomputable def hpoly (J : Ideal (MvPolynomial (Fin m) K)) (hJ : HomIdeal J) : Polynomial ℚ :=
  Classical.choose (evPoly_poly (hilb_evPoly J hJ))

theorem hpoly_spec (J : Ideal (MvPolynomial (Fin m) K)) (hJ : HomIdeal J) :
    ∀ᶠ k in Filter.atTop, (hilb J k : ℚ) = (hpoly J hJ).eval (k : ℚ) := by
  filter_upwards [Classical.choose_spec (evPoly_poly (hilb_evPoly J hJ))] with k hk
  rw [hpoly, ← hk]
  simp

end StrongSix.M2

end


/- Public source module StrongSix.M2.HData -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Dimension and degree via forward differences

For an integer-valued `f : ℕ → ℤ`, say `f` **has data `(a, c)`** if `c ≠ 0` and `Δᵃ f` is
eventually the constant `c`. For a Hilbert function this means
`f(k) = c kᵃ/a! + O(k^{a−1})`: `a` is the (projective) dimension and `c` the degree. All proofs are
elementary manipulations of forward differences.

* `HasData.unique`: the data is unique.
* `HasData.exists`: an eventually polynomial `f` that is not eventually zero has data.
* `HasData.pos`: if `f ≥ 0` eventually, then `c > 0`.
* `HasData.compare`: if `0 ≤ f ≤ g` eventually, then `(a, c) ≤ (b, d)` lexicographically.
* `HasData.of_shift_sum`: if `g(k+e) = f(k+e) − f(k)` and `f` has data `(a+1, c)`, then `g` has data
  `(a, e c)`. This is the hyperplane section.
-/

namespace StrongSix.M2

/-- `f` has dimension `a` and degree `c`. -/
def HasData (f : ℕ → ℤ) (a : ℕ) (c : ℤ) : Prop := c ≠ 0 ∧ ∀ᶠ k in Filter.atTop, (Δ^[a] f) k = c

theorem iter_Δ_const {f : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : ∀ᶠ k in Filter.atTop, (Δ^[a] f) k = c) :
    ∀ j, 1 ≤ j → ∀ᶠ k in Filter.atTop, (Δ^[a + j] f) k = 0 := by
  intro j hj
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp h
  have h1 : ∀ k ≥ k0, (Δ^[a + 1] f) k = 0 := fun k hk => by
    rw [Function.iterate_succ_apply']
    show (Δ^[a] f) (k + 1) - (Δ^[a] f) k = 0
    rw [hk0 k hk, hk0 (k + 1) (by omega), sub_self]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have := iter_Δ_zero_from h1 i
  exact Filter.eventually_atTop.mpr ⟨k0, fun k hk => by
    rw [show a + (1 + i) = a + 1 + i by ring]; exact this k hk⟩

/-- **Uniqueness of the data.** -/
theorem HasData.unique {f : ℕ → ℤ} {a b : ℕ} {c d : ℤ} (h1 : HasData f a c) (h2 : HasData f b d) :
    a = b ∧ c = d := by
  have hab : a = b := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
      have := iter_Δ_const h1.2 (j + 1) (by omega)
      obtain ⟨k, hk1, hk2⟩ := (this.and h2.2).exists
      rw [show a + (j + 1) = a + j + 1 by ring] at hk1
      exact h2.1 (hk2 ▸ hk1)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
      have := iter_Δ_const h2.2 (j + 1) (by omega)
      obtain ⟨k, hk1, hk2⟩ := (this.and h1.2).exists
      rw [show b + (j + 1) = b + j + 1 by ring] at hk1
      exact h1.1 (hk2 ▸ hk1)
  subst hab
  obtain ⟨k, hk1, hk2⟩ := (h1.2.and h2.2).exists
  exact ⟨rfl, hk1 ▸ hk2⟩

/-- **Existence of the data.** -/
theorem HasData.exists {f : ℕ → ℤ} (hf : EvPoly f) (hnz : ¬ ∀ᶠ k in Filter.atTop, f k = 0) :
    ∃ a c, HasData f a c := by
  classical
  let n := Nat.find hf
  have hn : ∀ᶠ k in Filter.atTop, (Δ^[n] f) k = 0 := Nat.find_spec hf
  have hn0 : n ≠ 0 := fun h => hnz (by have := hn; rw [h] at this; exact this)
  obtain ⟨a, ha⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
  -- `Δᵃ f` is eventually constant
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hn
  have hconst : ∀ k ≥ k0, (Δ^[a] f) k = (Δ^[a] f) k0 := by
    intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction i with
    | zero => rfl
    | succ i ih =>
      have := hk0 (k0 + i) (by omega)
      rw [ha, Function.iterate_succ_apply'] at this
      have e : (Δ^[a] f) (k0 + i + 1) - (Δ^[a] f) (k0 + i) = 0 := this
      rw [← add_assoc]; linarith [ih (by omega)]
  refine ⟨a, (Δ^[a] f) k0, fun h0 => ?_, Filter.eventually_atTop.mpr ⟨k0, hconst⟩⟩
  -- otherwise `n` was not minimal
  have hmin := Nat.find_min hf (show a < n by omega)
  exact hmin (Filter.eventually_atTop.mpr ⟨k0, fun k hk => (hconst k hk).trans h0⟩)

/-- An integer function with eventually positive differences is eventually positive. -/
theorem eventually_pos_of_Δ_pos {f : ℕ → ℤ} (h : ∀ᶠ k in Filter.atTop, 0 < Δ f k) :
    ∀ᶠ k in Filter.atTop, 0 < f k := by
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp h
  have hgrow : ∀ i, f k0 + i ≤ f (k0 + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := hk0 (k0 + i) (by omega)
      have e : Δ f (k0 + i) = f (k0 + i + 1) - f (k0 + i) := rfl
      have e2 : f (k0 + (i + 1)) = f (k0 + i + 1) := rfl
      push_cast; linarith
  refine Filter.eventually_atTop.mpr ⟨k0 + (|f k0| + 1).toNat, fun k hk => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k0 ≤ k by omega)
  have := hgrow i
  have hi : ((|f k0| + 1).toNat : ℤ) ≤ i := by
    have : (|f k0| + 1).toNat ≤ i := by omega
    exact_mod_cast this
  rw [Int.toNat_of_nonneg (by positivity)] at hi
  linarith [neg_abs_le (f k0)]

/-- **Positive degree ⇒ eventually positive.** -/
theorem HasData.eventually_pos {f : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData f a c) (hc : 0 < c) :
    ∀ᶠ k in Filter.atTop, 0 < f k := by
  induction a generalizing f with
  | zero =>
    filter_upwards [h.2] with k hk
    simp only [Function.iterate_zero, id_eq] at hk
    rw [hk]; exact hc
  | succ a ih =>
    refine eventually_pos_of_Δ_pos (ih (f := Δ f) ⟨h.1, ?_⟩)
    have := h.2
    simpa [Function.iterate_succ_apply] using this

/-- **The degree of an eventually non-negative function is positive.** -/
theorem HasData.pos {f : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData f a c)
    (hnn : ∀ᶠ k in Filter.atTop, 0 ≤ f k) : 0 < c := by
  rcases lt_or_gt_of_ne h.1 with hc | hc
  · exfalso
    have h' : HasData (-f) a (-c) := ⟨neg_ne_zero.mpr h.1, by
      have hl : ∀ n (g : ℕ → ℤ), Δ^[n] (-g) = -(Δ^[n] g) := by
        intro n
        induction n with
        | zero => intro g; rfl
        | succ n ih => intro g; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            show Δ (-g) = -Δ g from by funext k; simp [fwdDiff]; ring, ih]
      filter_upwards [h.2] with k hk
      rw [hl, Pi.neg_apply, hk]⟩
    obtain ⟨k, hk1, hk2⟩ := ((h'.eventually_pos (by linarith)).and hnn).exists
    simp at hk1; linarith
  · exact hc

theorem iter_Δ_sub (n : ℕ) (f g : ℕ → ℤ) : Δ^[n] (g - f) = Δ^[n] g - Δ^[n] f := by
  have hneg : ∀ n (h : ℕ → ℤ), Δ^[n] (-h) = -(Δ^[n] h) := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih => intro h; rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show Δ (-h) = -Δ h from by funext k; simp [fwdDiff]; ring, ih]
  rw [sub_eq_add_neg, iter_Δ_add, hneg, ← sub_eq_add_neg]

/-- **Comparison.** If `0 ≤ f ≤ g` eventually, the data of `f` is lexicographically at most that of `g`. -/
theorem HasData.compare {f g : ℕ → ℤ} {a b : ℕ} {c d : ℤ} (hf : HasData f a c) (hg : HasData g b d)
    (hfg : ∀ᶠ k in Filter.atTop, f k ≤ g k) (hnn : ∀ᶠ k in Filter.atTop, 0 ≤ f k) :
    a < b ∨ (a = b ∧ c ≤ d) := by
  have hc := hf.pos hnn
  have hdiff_nn : ∀ᶠ k in Filter.atTop, 0 ≤ (g - f) k := by
    filter_upwards [hfg] with k hk; simp; linarith
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact Or.inl h
  · subst h
    refine Or.inr ⟨rfl, ?_⟩
    by_contra hlt
    push Not at hlt
    have hD : HasData (g - f) a (d - c) := ⟨by omega, by
      filter_upwards [hf.2, hg.2] with k h1 h2
      rw [iter_Δ_sub, Pi.sub_apply, h1, h2]⟩
    have := hD.pos hdiff_nn
    omega
  · exfalso
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
    have hD : HasData (g - f) (b + j + 1) (-c) := ⟨by omega, by
      have hz := iter_Δ_const hg.2 (j + 1) (by omega)
      filter_upwards [hf.2, hz] with k h1 h2
      rw [show b + (j + 1) = b + j + 1 by ring] at h2
      rw [iter_Δ_sub, Pi.sub_apply, h1, h2, zero_sub]⟩
    have := hD.pos hdiff_nn
    omega

/-- Shifting does not change the data. -/
theorem HasData.of_shift {f : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData (shift f) a c) : HasData f a c := by
  refine ⟨h.1, ?_⟩
  have := h.2
  rw [iter_Δ_shift] at this
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp this
  exact Filter.eventually_atTop.mpr ⟨k0 + 1, fun k hk => by
    have := hk0 (k - 1) (by omega)
    simpa [shift, show k - 1 + 1 = k by omega] using this⟩

theorem HasData.of_shiftN {f : ℕ → ℤ} {a e : ℕ} {c : ℤ} (h : HasData (fun k => f (k + e)) a c) :
    HasData f a c := by
  induction e generalizing f with
  | zero => simpa using h
  | succ e ih =>
    apply HasData.of_shift
    apply ih
    simpa [shift, add_assoc, add_comm 1 e] using h

/-- **Hyperplane section.** If `g (k + e) = f (k + e) − f k` for all `k` and `f` has data
`(a+1, c)`, then `g` has data `(a, e c)` (for `e ≥ 1`). -/
theorem HasData.of_sub_shift {f g : ℕ → ℤ} {a e : ℕ} {c : ℤ} (he : 1 ≤ e) (hf : HasData f (a + 1) c)
    (hg : ∀ k, g (k + e) = f (k + e) - f k) : HasData g a (e * c) := by
  apply HasData.of_shiftN (e := e)
  -- `g(k+e) = Σ_{i<e} Δ f (k+i)`
  have hsum : (fun k => g (k + e)) = ∑ i ∈ Finset.range e, fun k => Δ f (k + i) := by
    funext k
    rw [hg k, Finset.sum_apply]
    have : ∀ n, f (k + n) - f k = ∑ i ∈ Finset.range n, Δ f (k + i) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih]
        show f (k + (n + 1)) - f k = f (k + n) - f k + (f (k + n + 1) - f (k + n))
        rw [← add_assoc]; ring
    exact this e
  have hshiftN : ∀ (n i : ℕ) (h : ℕ → ℤ), Δ^[n] (fun k => h (k + i)) = fun k => (Δ^[n] h) (k + i) := by
    intro n i
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show Δ (fun k => h (k + i)) = fun k => Δ h (k + i) from by
          funext k; show h (k + 1 + i) - h (k + i) = h (k + i + 1) - h (k + i); ring_nf, ih]
  have hsumΔ : ∀ (n : ℕ) (s : Finset ℕ) (F : ℕ → ℕ → ℤ),
      Δ^[n] (∑ i ∈ s, F i) = ∑ i ∈ s, Δ^[n] (F i) := by
    intro n s F
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply, show Δ (0 : ℕ → ℤ) = 0 from by
          funext k; simp [fwdDiff], ih]
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, iter_Δ_add, ih]
  refine ⟨mul_ne_zero (by exact_mod_cast (show e ≠ 0 by omega)) hf.1, ?_⟩
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hf.2
  refine Filter.eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
  rw [hsum, hsumΔ, Finset.sum_apply]
  have : ∀ i ∈ Finset.range e, (Δ^[a] fun k => Δ f (k + i)) k = c := by
    intro i _
    rw [hshiftN]
    have := hk0 (k + i) (by omega)
    rwa [Function.iterate_succ_apply] at this
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end StrongSix.M2

end


/- Public source module StrongSix.M2.Degree -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Hyperplane sections and prime filtrations

* `hilb_top`: the unit ideal has Hilbert function `0`.
* `hilb_hasData_or_zero`: the Hilbert function of a homogeneous ideal is eventually zero or has data
  `(a, c)` with `c > 0`.
* `hilb_section`: **hyperplane section** (Philippon, Lemma 3.1). Let `f` be homogeneous of degree
  `e ≥ 1` and a non-zero-divisor mod `J`, i.e. `(J : f) = J`. If `hilb J` has data `(a+1, c)`, then
  `hilb (J + (f))` has data `(a, e c)`. If `hilb J` has data `(0, c)`, then `hilb (J + (f))` is
  eventually zero.
* `exists_assoc_prime`: a homogeneous `J ≠ (1)` has a homogeneous `g ∉ J` with `(J : g)` prime.
* `hilb_filtration`: **prime filtration**. For homogeneous `J` there are homogeneous primes
  `P₁, …, P_r ⊇ J` and shifts `a_i` with `hilb J k = Σ hilb P_i (k − a_i)` for large `k`.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

/-! ### More on data -/

theorem HasData.shiftR {f : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData f a c) (e : ℕ) :
    HasData (fun k => f (k - e)) a c :=
  HasData.of_shiftN (e := e) (by simpa using h)

theorem hasData_congr {f g : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData f a c)
    (hfg : ∀ᶠ k in Filter.atTop, f k = g k) : HasData g a c := by
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hfg
  have hsh : (fun k => g (k + k0)) = fun k => f (k + k0) := funext fun k => (hk0 _ (by omega)).symm
  apply HasData.of_shiftN (e := k0)
  rw [hsh]
  refine ⟨h.1, ?_⟩
  have hshiftN : ∀ (n : ℕ) (h : ℕ → ℤ), Δ^[n] (fun k => h (k + k0)) = fun k => (Δ^[n] h) (k + k0) := by
    intro n
    induction n with
    | zero => intro h; rfl
    | succ n ih =>
      intro h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show Δ (fun k => h (k + k0)) = fun k => Δ h (k + k0) from by
          funext k; show h (k + 1 + k0) - h (k + k0) = h (k + k0 + 1) - h (k + k0); ring_nf, ih]
  rw [hshiftN]
  obtain ⟨k1, hk1⟩ := Filter.eventually_atTop.mp h.2
  exact Filter.eventually_atTop.mpr ⟨k1, fun k hk => hk1 _ (by omega)⟩

theorem HasData.add_zero {f g : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData f a c)
    (hg : ∀ᶠ k in Filter.atTop, g k = 0) : HasData (f + g) a c :=
  hasData_congr h (by filter_upwards [hg] with k hk; simp [hk])

theorem HasData.add_lt {f g : ℕ → ℤ} {a b : ℕ} {c d : ℤ} (hf : HasData f a c) (hg : HasData g b d)
    (hab : a < b) : HasData (f + g) b d := by
  refine ⟨hg.1, ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hz := iter_Δ_const hf.2 (j + 1) (by omega)
  filter_upwards [hz, hg.2] with k h1 h2
  rw [show a + (j + 1) = a + j + 1 by ring] at h1
  rw [iter_Δ_add, Pi.add_apply, h1, h2, zero_add]

theorem HasData.add_eq {f g : ℕ → ℤ} {a : ℕ} {c d : ℤ} (hf : HasData f a c) (hg : HasData g a d)
    (hcd : c + d ≠ 0) : HasData (f + g) a (c + d) := by
  refine ⟨hcd, ?_⟩
  filter_upwards [hf.2, hg.2] with k h1 h2
  rw [iter_Δ_add, Pi.add_apply, h1, h2]

variable {K : Type*} [Field K] {m : ℕ}



/-! ### Basic facts on `hilb` -/

theorem Jdeg_top (k : ℕ) : Jdeg (⊤ : Ideal (MvPolynomial (Fin m) K)) k = Adeg K m k := by
  simp [Jdeg]

theorem hilb_top (k : ℕ) : hilb (⊤ : Ideal (MvPolynomial (Fin m) K)) k = 0 := by
  rw [hilb, Jdeg_top, Nat.sub_self]

/-- The Hilbert function of a homogeneous ideal is eventually zero or has positive degree. -/
theorem hilb_hasData_or_zero (J : Ideal (MvPolynomial (Fin m) K)) (hJ : HomIdeal J) :
    (∀ᶠ k in Filter.atTop, (hilb J k : ℤ) = 0) ∨
      ∃ a c, 0 < c ∧ HasData (fun k => (hilb J k : ℤ)) a c := by
  by_cases h : ∀ᶠ k in Filter.atTop, (hilb J k : ℤ) = 0
  · exact Or.inl h
  · obtain ⟨a, c, hd⟩ := HasData.exists (hilb_evPoly J hJ) h
    exact Or.inr ⟨a, c, hd.pos (Filter.Eventually.of_forall fun k => by positivity), hd⟩

/-! ### Hyperplane sections (Philippon, Lemma 3.1) -/

/-- **Hyperplane section.** If `f` (homogeneous of degree `e ≥ 1`) is a non-zero-divisor modulo `J`
and `hilb J` has dimension `a + 1` and degree `c`, then `hilb (J + (f))` has dimension `a` and degree
`e c`. -/
theorem hilb_section {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e)
    (hf0 : f ≠ 0) (he : 1 ≤ e) (hnzd : colonX J f = J) {a : ℕ} {c : ℤ}
    (hd : HasData (fun k => (hilb J k : ℤ)) (a + 1) c) :
    HasData (fun k => (hilb (J ⊔ Ideal.span {f}) k : ℤ)) a (e * c) := by
  refine HasData.of_sub_shift he hd fun k => ?_
  have := hilb_colon_hom hJ hf hf0 k
  rw [hnzd] at this
  show ((hilb (J ⊔ Ideal.span {f}) (k + e) : ℕ) : ℤ) = (hilb J (k + e) : ℤ) - (hilb J k : ℤ)
  omega

/-- A hyperplane section of a zero-dimensional ideal is eventually zero. -/
theorem hilb_section_zero {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) {f : (MvPolynomial (Fin m) K)} {e : ℕ} (hf : f.IsHomogeneous e)
    (hf0 : f ≠ 0) (hnzd : colonX J f = J) {c : ℤ}
    (hd : HasData (fun k => (hilb J k : ℤ)) 0 c) :
    ∀ᶠ k in Filter.atTop, (hilb (J ⊔ Ideal.span {f}) k : ℤ) = 0 := by
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hd.2
  refine Filter.eventually_atTop.mpr ⟨k0 + e, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ k by omega)
  have h := hilb_colon_hom hJ hf hf0 j
  rw [hnzd] at h
  have h1 : (hilb J (j + e) : ℤ) = c := hk0 _ (by omega)
  have h2 : (hilb J j : ℤ) = c := hk0 _ (by omega)
  rw [add_comm e j]
  omega

/-! ### Associated primes and prime filtrations -/

section Graded

theorem homIdeal_iff_isHomogeneous (J : Ideal (MvPolynomial (Fin m) K)) :
    letI : GradedAlgebra (homogeneousSubmodule (Fin m) K) := MvPolynomial.gradedAlgebra
    HomIdeal J ↔ J.IsHomogeneous (homogeneousSubmodule (Fin m) K) := by
  letI : GradedAlgebra (homogeneousSubmodule (Fin m) K) := MvPolynomial.gradedAlgebra
  constructor
  · intro h i x hx
    have e := decomposition.decompose'_apply (σ := Fin m) (R := K) x i
    show ((DirectSum.decompose (homogeneousSubmodule (Fin m) K) x) i : (MvPolynomial (Fin m) K)) ∈ J
    rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin m) K) x) i : (MvPolynomial (Fin m) K)) =
      homogeneousComponent i x from e]
    exact h x hx i
  · intro h p hp n
    exact homogeneousComponent_mem_of_mem h hp n

/-- A homogeneous ideal is prime as soon as it is prime on homogeneous elements. -/
theorem isPrime_of_hom {P : Ideal (MvPolynomial (Fin m) K)} (hP : HomIdeal P) (hne : P ≠ ⊤)
    (h : ∀ {x y : (MvPolynomial (Fin m) K)} {a b : ℕ}, x.IsHomogeneous a → y.IsHomogeneous b → x * y ∈ P → x ∈ P ∨ y ∈ P) :
    P.IsPrime :=
  letI : GradedAlgebra (homogeneousSubmodule (Fin m) K) := MvPolynomial.gradedAlgebra
  ((homIdeal_iff_isHomogeneous P).mp hP).isPrime_of_homogeneous_mem_or_mem hne
    fun ⟨_, ha⟩ ⟨_, hb⟩ hxy => h ((mem_homogeneousSubmodule _ _).mp ha)
      ((mem_homogeneousSubmodule _ _).mp hb) hxy

end Graded

theorem colonX_ne_top {J : Ideal (MvPolynomial (Fin m) K)} {g : (MvPolynomial (Fin m) K)} (hg : g ∉ J) : colonX J g ≠ ⊤ := fun h =>
  hg (by simpa [mem_colonX] using (Ideal.eq_top_iff_one _).mp h)

/-- **Associated primes.** A homogeneous `J ≠ (1)` has a homogeneous `g ∉ J` with `(J : g)` prime. -/
theorem exists_assoc_prime {J : Ideal (MvPolynomial (Fin m) K)} (hJ : HomIdeal J) (hne : J ≠ ⊤) :
    ∃ g : (MvPolynomial (Fin m) K), ∃ e, g.IsHomogeneous e ∧ g ∉ J ∧ (colonX J g).IsPrime := by
  let S : Set (Ideal (MvPolynomial (Fin m) K)) := {Q | ∃ g e, g.IsHomogeneous e ∧ g ∉ J ∧ Q = colonX J g}
  have hS : S.Nonempty := ⟨colonX J 1, 1, 0, isHomogeneous_one _ _,
    fun h => hne ((Ideal.eq_top_iff_one _).mpr h), rfl⟩
  obtain ⟨Q, ⟨g, e, hg, hgJ, rfl⟩, hmax⟩ := (wellFounded_gt (α := Ideal (MvPolynomial (Fin m) K))).has_min S hS
  refine ⟨g, e, hg, hgJ, isPrime_of_hom (hJ.colon_hom hg) (colonX_ne_top hgJ) ?_⟩
  intro x y a b hx _ hxy
  by_cases hxQ : x ∈ colonX J g
  · exact Or.inl hxQ
  right
  have hgx : g * x ∉ J := hxQ
  have hle : colonX J g ≤ colonX J (g * x) := fun q hq => by
    simp only [mem_colonX] at hq ⊢
    rw [mul_comm g x, mul_assoc]
    exact J.mul_mem_left x hq
  have heq : colonX J g = colonX J (g * x) :=
    eq_of_le_of_not_lt hle (hmax _ ⟨g * x, e + a, hg.mul hx, hgx, rfl⟩)
  rw [heq, mem_colonX, mul_assoc]
  exact hxy

/-- **Prime filtration** of the Hilbert function. -/
theorem hilb_filtration (J : Ideal (MvPolynomial (Fin m) K)) (hJ : HomIdeal J) :
    ∃ L : List (Ideal (MvPolynomial (Fin m) K) × ℕ), (∀ x ∈ L, HomIdeal x.1 ∧ x.1.IsPrime ∧ J ≤ x.1) ∧
      ∀ᶠ k in Filter.atTop, (hilb J k : ℤ) = (L.map fun x => (hilb x.1 (k - x.2) : ℤ)).sum := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  by_cases htop : J = ⊤
  · subst htop
    exact ⟨[], by simp, Filter.Eventually.of_forall fun k => by simp [hilb_top]⟩
  obtain ⟨g, e, hg, hgJ, hP⟩ := exists_assoc_prime hJ htop
  have hg0 : g ≠ 0 := fun h => hgJ (h ▸ J.zero_mem)
  have hlt : J < J ⊔ Ideal.span {g} :=
    lt_of_le_of_ne le_sup_left fun h => hgJ (h ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))
  obtain ⟨L, hL, hsum⟩ := ih _ hlt (hJ.sup_hom hg)
  refine ⟨(colonX J g, e) :: L, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hJ.colon_hom hg, hP, le_colonX J g⟩
    · obtain ⟨h1, h2, h3⟩ := hL x hx
      exact ⟨h1, h2, le_sup_left.trans h3⟩
  · obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hsum
    refine Filter.eventually_atTop.mpr ⟨k0 + e, fun k hk => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ k by omega)
    have h := hilb_colon_hom hJ hg hg0 j
    rw [List.map_cons, List.sum_cons, ← hk0 _ (by omega), add_comm e j, Nat.add_sub_cancel]
    push_cast [h]
    ring

end StrongSix.M2

end


/- Public source module StrongSix.M2.Filtered -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Filtered (affine) Hilbert functions with block degrees

Roy (DALAG Ch. 5, 8) works in a polynomial ring whose variables are split into blocks, and bounds the
total degree in each block. Here `β : σ → ι` assigns each variable to a block, and
* `bdeg β m i` is the degree of the monomial `m` in block `i`;
* `S β D` is the set of monomials with `bdeg β m i ≤ D i` for every `i`;
* `FLE β D = restrictSupport K (S β D)` is the space of polynomials of block degree `≤ D`. It is
  finite-dimensional.

Main facts:
* `S_add_le`: `S D + S D' ⊆ S (D + D')`;
* `S_succ`: `S ((t+1) • D) = S (t • D) + S D`. This is the splitting lemma, proved by adding one
  variable at a time with a pigeonhole step;
* `FLE_mul_le` and `FLE_succ`: the corresponding statements for the spaces.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

/-- The degree of a monomial in block `i`. -/
def bdeg (β : σ → ι) (m : σ →₀ ℕ) (i : ι) : ℕ := ∑ s, if β s = i then m s else 0

theorem bdeg_add (β : σ → ι) (m n : σ →₀ ℕ) (i : ι) :
    bdeg β (m + n) i = bdeg β m i + bdeg β n i := by
  simp only [bdeg, Finsupp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp

theorem bdeg_zero (β : σ → ι) (i : ι) : bdeg β 0 i = 0 := by simp [bdeg]

theorem bdeg_single (β : σ → ι) (s : σ) (i : ι) :
    bdeg β (Finsupp.single s 1) i = if β s = i then 1 else 0 := by
  simp only [bdeg, Finsupp.single_apply]
  rw [Finset.sum_eq_single s (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

theorem le_bdeg (β : σ → ι) (m : σ →₀ ℕ) (s : σ) : m s ≤ bdeg β m (β s) := by
  unfold bdeg
  rw [← Finset.sum_filter]
  exact Finset.single_le_sum (f := fun s => m s) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- Monomials of block degree `≤ D`. -/
def S (β : σ → ι) (D : ι → ℕ) : Set (σ →₀ ℕ) := {m | ∀ i, bdeg β m i ≤ D i}

theorem S_mono (β : σ → ι) {D D' : ι → ℕ} (h : D ≤ D') : S β D ⊆ S β D' :=
  fun _ hm i => (hm i).trans (h i)

open scoped Pointwise in
theorem S_add_le (β : σ → ι) (D D' : ι → ℕ) : S β D + S β D' ⊆ S β (D + D') := by
  rintro _ ⟨m, hm, n, hn, rfl⟩ i
  rw [bdeg_add]
  exact add_le_add (hm i) (hn i)

/-- **Splitting, one step.** A monomial of block degree `≤ D' + D` is a sum of one of block degree
`≤ D'` and one of block degree `≤ D`. -/
theorem exists_split (β : σ → ι) (D D' : ι → ℕ) :
    ∀ m : σ →₀ ℕ, m ∈ S β (D' + D) → ∃ a ∈ S β D', ∃ b ∈ S β D, a + b = m := by
  intro m
  induction h : m.degree using Nat.strong_induction_on generalizing m with
  | _ k ih =>
  intro hm
  by_cases hm0 : m = 0
  · exact ⟨0, fun i => by simp [bdeg_zero], 0, fun i => by simp [bdeg_zero], by simp [hm0]⟩
  obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hm0 (Finsupp.ext hcon)
  have hle : Finsupp.single s 1 ≤ m := by
    intro x
    rw [Finsupp.single_apply]
    split_ifs with hx
    · subst hx; omega
    · exact Nat.zero_le _
  set m' := m - Finsupp.single s 1 with hm'
  have hmm : m' + Finsupp.single s 1 = m := tsub_add_cancel_of_le hle
  have hdeg : m'.degree < k := by
    rw [← h, ← hmm, map_add]; simp
  have hm'S : m' ∈ S β (D' + D) := fun i => by
    have := hm i; rw [← hmm, bdeg_add] at this; omega
  obtain ⟨a, ha, b, hb, hab⟩ := ih _ hdeg m' rfl hm'S
  by_cases hbs : bdeg β b (β s) < D (β s)
  · refine ⟨a, ha, b + Finsupp.single s 1, fun i => ?_, by rw [← add_assoc, hab, hmm]⟩
    rw [bdeg_add, bdeg_single]
    split_ifs with hi
    · subst hi; omega
    · simpa using hb i
  · refine ⟨a + Finsupp.single s 1, fun i => ?_, b, hb, by
      rw [add_right_comm, hab, hmm]⟩
    rw [bdeg_add, bdeg_single]
    split_ifs with hi
    · subst hi
      have h1 := hm (β s)
      rw [← hmm, ← hab, bdeg_add, bdeg_add, bdeg_single, if_pos rfl] at h1
      have h2 := hb (β s)
      simp only [Pi.add_apply] at h1
      omega
    · simpa using ha i

open scoped Pointwise in
theorem S_add (β : σ → ι) (D D' : ι → ℕ) : S β (D' + D) = S β D' + S β D := by
  apply le_antisymm
  · intro m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_split β D D' m hm
    exact Set.add_mem_add ha hb
  · exact S_add_le β D' D

open scoped Pointwise in
theorem S_succ (β : σ → ι) (D : ι → ℕ) (t : ℕ) : S β ((t + 1) • D) = S β (t • D) + S β D := by
  rw [succ_nsmul, S_add]

theorem S_finite (β : σ → ι) (D : ι → ℕ) [Fintype ι] : (S β D).Finite := by
  let N := ∑ i, D i
  have hsub : S β D ⊆ (Finsupp.equivFunOnFinite.symm) '' (Set.pi Set.univ fun _ : σ => Set.Iic N) := by
    intro m hm
    refine ⟨m, fun s _ => ?_, by simp⟩
    exact (le_bdeg β m s).trans ((hm (β s)).trans
      (Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)))
  exact ((Set.Finite.pi fun _ => Set.finite_Iic N).image _).subset hsub

variable (K : Type*) [Field K]

/-- Polynomials of block degree `≤ D`. -/
noncomputable abbrev FLE (β : σ → ι) (D : ι → ℕ) : Submodule K (MvPolynomial σ K) := restrictSupport K (S β D)

theorem finiteDimensional_FLE [Fintype ι] (β : σ → ι) (D : ι → ℕ) : FiniteDimensional K (FLE K β D) := by
  have : Finite (S β D) := (S_finite β D).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K (S β D))

theorem FLE_mono (β : σ → ι) {D D' : ι → ℕ} (h : D ≤ D') : FLE K β D ≤ FLE K β D' :=
  restrictSupport_mono K (S_mono β h)

theorem FLE_mul_le (β : σ → ι) (D D' : ι → ℕ) : FLE K β D * FLE K β D' ≤ FLE K β (D + D') := by
  rw [← restrictSupport_add]
  exact restrictSupport_mono K (S_add_le β D D')

theorem FLE_succ (β : σ → ι) (D : ι → ℕ) (t : ℕ) :
    FLE K β ((t + 1) • D) = FLE K β (t • D) * FLE K β D := by
  rw [FLE, S_succ, restrictSupport_add]

theorem mul_mem_FLE {β : σ → ι} {D D' : ι → ℕ} {P Q : MvPolynomial σ K} (hP : P ∈ FLE K β D)
    (hQ : Q ∈ FLE K β D') : P * Q ∈ FLE K β (D + D') :=
  FLE_mul_le K β D D' (Submodule.mul_mem_mul hP hQ)

end StrongSix.M2

end


/- Public source module StrongSix.M2.Veronese -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# The Veronese bridge: filtered Hilbert functions are eventually polynomial

For an ideal `J` of `K[σ]`, and a block-degree bound `D`, set

  `hfun J t = dim FLE(tD) − dim (J ∩ FLE(tD))`,

which is Roy's `H(J; tD)`. The monomials `μ₁, …, μ_N` of block degree `≤ D` define
`vmap : K[z₁, …, z_N] → K[σ]`, `z_k ↦ μ_k`. It maps the degree-`t` part onto `FLE(tD)`, by the
splitting lemma `S_succ`. The graded ideal

  `Jsharp J = {p | vmap (homogeneous component t of p) ∈ J for all t}`

then satisfies `hilb (Jsharp J) t = hfun J t` (`hilb_Jsharp`). So `hfun J` is eventually polynomial by
Hilbert–Serre (`hfun_evPoly`), and the dimension/degree theory of `HData.lean` applies to it.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

section Mon

variable (β : σ → ι) (D : ι → ℕ)

/-- The number of monomials of block degree `≤ D`. -/
noncomputable def vN : ℕ := (S_finite β D).toFinset.card

/-- The `k`-th monomial of block degree `≤ D`. -/
noncomputable def vmon (k : Fin (vN β D)) : σ →₀ ℕ := ((S_finite β D).toFinset.equivFin.symm k).1

theorem vmon_mem (k : Fin (vN β D)) : vmon β D k ∈ S β D :=
  (Set.Finite.mem_toFinset _).mp ((S_finite β D).toFinset.equivFin.symm k).2

theorem exists_vmon {m : σ →₀ ℕ} (hm : m ∈ S β D) : ∃ k, vmon β D k = m :=
  ⟨(S_finite β D).toFinset.equivFin ⟨m, by simpa using hm⟩, by simp [vmon]⟩

/-- The exponent of `vmap (z^a)`. -/
noncomputable def vexp (a : Fin (vN β D) →₀ ℕ) : σ →₀ ℕ := a.sum fun k e => e • vmon β D k

theorem vexp_add (a b : Fin (vN β D) →₀ ℕ) : vexp β D (a + b) = vexp β D a + vexp β D b :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem vexp_zero : vexp β D 0 = 0 := by simp [vexp]

theorem vexp_single (k : Fin (vN β D)) : vexp β D (Finsupp.single k 1) = vmon β D k := by
  simp [vexp]

end Mon

theorem bdeg_sum {α : Type*} (β : σ → ι) (s : Finset α) (f : α → σ →₀ ℕ) (i : ι) :
    bdeg β (∑ x ∈ s, f x) i = ∑ x ∈ s, bdeg β (f x) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bdeg_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, bdeg_add, ih]

theorem bdeg_nsmul (β : σ → ι) (n : ℕ) (m : σ →₀ ℕ) (i : ι) : bdeg β (n • m) i = n * bdeg β m i := by
  induction n with
  | zero => simp [bdeg_zero]
  | succ n ih => rw [succ_nsmul, bdeg_add, ih]; ring

theorem eq_zero_of_mem_S_zero {β : σ → ι} {m : σ →₀ ℕ} (hm : m ∈ S β 0) : m = 0 := by
  ext s
  have := (le_bdeg β m s).trans (hm (β s))
  simp only [Pi.zero_apply] at this
  simpa using this

section Bridge

variable (β : σ → ι) (D : ι → ℕ)

theorem vexp_mem {a : Fin (vN β D) →₀ ℕ} {t : ℕ} (ha : a.degree = t) : vexp β D a ∈ S β (t • D) := by
  intro i
  simp only [vexp, Finsupp.sum, bdeg_sum, bdeg_nsmul, Pi.smul_apply, smul_eq_mul]
  calc ∑ k ∈ a.support, a k * bdeg β (vmon β D k) i ≤ ∑ k ∈ a.support, a k * D i :=
        Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (vmon_mem β D k i)
    _ = t * D i := by rw [← Finset.sum_mul, ← ha]; rfl

theorem exists_vexp (t : ℕ) : ∀ m ∈ S β (t • D), ∃ a : Fin (vN β D) →₀ ℕ, a.degree = t ∧ vexp β D a = m := by
  induction t with
  | zero =>
    intro m hm
    refine ⟨0, by simp, ?_⟩
    rw [zero_smul] at hm
    rw [eq_zero_of_mem_S_zero hm, vexp_zero]
  | succ t ih =>
    intro m hm
    rw [S_succ] at hm
    obtain ⟨m1, hm1, m2, hm2, rfl⟩ := hm
    obtain ⟨a1, ha1, rfl⟩ := ih m1 hm1
    obtain ⟨k, rfl⟩ := exists_vmon β D hm2
    exact ⟨a1 + Finsupp.single k 1, by rw [map_add, ha1, Finsupp.degree_single],
      by rw [vexp_add, vexp_single]⟩

variable (K : Type*) [Field K]

/-- `vmap : K[z_1, …, z_N] → K[σ]`, `z_k ↦ μ_k`. -/
noncomputable def vmap : MvPolynomial (Fin (vN β D)) K →ₐ[K] MvPolynomial σ K :=
  aeval fun k => monomial (vmon β D k) 1

theorem vmap_monomial (a : Fin (vN β D) →₀ ℕ) (c : K) :
    vmap β D K (monomial a c) = monomial (vexp β D a) c := by
  rw [vmap, aeval_monomial, Finsupp.prod]
  simp only [monomial_pow, one_pow]
  rw [← monomial_sum_one, algebraMap_eq, C_mul_monomial, mul_one]
  rfl

theorem vmap_mem_FLE {t : ℕ} {p : MvPolynomial (Fin (vN β D)) K} (hp : p ∈ Adeg K (vN β D) t) :
    vmap β D K p ∈ FLE K β (t • D) := by
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [vmap_monomial, monomial_mem_restrictSupport]
  left
  apply vexp_mem
  have := hp (mem_support_iff.mp ha)
  rw [Finsupp.degree_eq_weight_one]
  exact this

theorem FLE_le_map {t : ℕ} :
    FLE K β (t • D) ≤ (Adeg K (vN β D) t).map (vmap β D K).toLinearMap := by
  rw [FLE, restrictSupport_eq_span, span_le]
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨a, ha, rfl⟩ := exists_vexp β D t m hm
  exact ⟨monomial a 1, isHomogeneous_monomial 1 ha, vmap_monomial β D K a 1⟩

/-- The graded ideal attached to `J`. -/
noncomputable def Jsharp (J : Ideal (MvPolynomial σ K)) : Ideal (MvPolynomial (Fin (vN β D)) K) := {
  carrier := {p | ∀ t, vmap β D K (homogeneousComponent t p) ∈ J}, add_mem' {a b} ha hb t := by

    simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢
    exact J.add_mem (ha t) (hb t)
  zero_mem' t := by simp
  smul_mem' c p hp t := by
    simp only [Set.mem_setOf_eq, smul_eq_mul] at hp ⊢
    rw [c.as_sum, Finset.sum_mul, map_sum, map_sum]
    refine J.sum_mem fun a _ => ?_
    have hf : (monomial a (c.coeff a)).IsHomogeneous a.degree := isHomogeneous_monomial _ rfl
    by_cases ht : a.degree ≤ t
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [add_comm, homogeneousComponent_mul_hom hf, map_mul]
      exact J.mul_mem_left _ (hp n)
    · rw [homogeneousComponent_mul_hom_lt hf (by omega), map_zero]
      exact J.zero_mem }

theorem Jsharp_homIdeal (J : Ideal (MvPolynomial σ K)) : HomIdeal (Jsharp β D K J) := by
  intro p hp n t
  rw [homogeneousComponent_of_mem (homogeneousComponent_mem n p)]
  split_ifs
  · exact hp n
  · simp

theorem mem_Jsharp_of_mem_Adeg {J : Ideal (MvPolynomial σ K)} {t : ℕ}
    {p : MvPolynomial (Fin (vN β D)) K} (hp : p ∈ Adeg K (vN β D) t) :
    p ∈ Jsharp β D K J ↔ vmap β D K p ∈ J := by
  constructor
  · intro h
    have := h t
    rwa [homogeneousComponent_of_mem hp, if_pos rfl] at this
  · intro h t'
    rw [homogeneousComponent_of_mem hp]
    split_ifs
    · exact h
    · simp

/-- Roy's Hilbert function `H(J; tD)`. -/
noncomputable def hfun (J : Ideal (MvPolynomial σ K)) (t : ℕ) : ℕ :=
  finrank K (FLE K β (t • D)) - finrank K ↥(J.restrictScalars K ⊓ FLE K β (t • D))

theorem finrank_comap_subtype {V : Type*} [AddCommGroup V] [Module K V] (p N : Submodule K V) :
    finrank K (N.comap p.subtype) = finrank K ↥(p ⊓ N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

/-- **The bridge.** -/
theorem hilb_Jsharp (J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    hilb (Jsharp β D K J) t = hfun β D K J t := by
  set F := FLE K β (t • D)
  set A := Adeg K (vN β D) t
  letI : FiniteDimensional K F := finiteDimensional_FLE K β (t • D)
  letI : FiniteDimensional K A := finiteDimensional_Adeg (K := K) (m := vN β D) t
  let L : A →ₗ[K] F := (vmap β D K).toLinearMap.restrict fun p hp => vmap_mem_FLE β D K hp
  have hL : Function.Surjective L := by
    rintro ⟨y, hy⟩
    obtain ⟨p, hp, rfl⟩ := FLE_le_map β D K hy
    exact ⟨⟨p, hp⟩, rfl⟩
  let N : Submodule K F := (J.restrictScalars K).comap F.subtype
  let f : A →ₗ[K] F ⧸ N := N.mkQ ∘ₗ L
  have hf : Function.Surjective f := (Submodule.mkQ_surjective N).comp hL
  have hker : LinearMap.ker f = ((Jsharp β D K J).restrictScalars K).comap A.subtype := by
    ext ⟨p, hp⟩
    simp only [LinearMap.mem_ker, f, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.restrictScalars_mem, N, L, LinearMap.restrict_apply]
    exact (mem_Jsharp_of_mem_Adeg β D K hp).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, hker, finrank_comap_subtype] at h1
  have h2 := Submodule.finrank_quotient_add_finrank N
  have h3 : finrank K N = finrank K ↥(J.restrictScalars K ⊓ F) := by
    rw [finrank_comap_subtype, inf_comm]
  have e1 : hilb (Jsharp β D K J) t =
      finrank K A - finrank K ↥(A ⊓ (Jsharp β D K J).restrictScalars K) := by
    unfold hilb Jdeg; rw [inf_comm]
  have e2 : hfun β D K J t = finrank K F - finrank K ↥(J.restrictScalars K ⊓ F) := rfl
  have h4 : finrank K ↥(A ⊓ (Jsharp β D K J).restrictScalars K) ≤ finrank K A :=
    Submodule.finrank_mono inf_le_left
  rw [e1, e2]
  omega

theorem hfun_evPoly (J : Ideal (MvPolynomial σ K)) : EvPoly fun t => (hfun β D K J t : ℤ) := by
  have := hilb_evPoly (Jsharp β D K J) (Jsharp_homIdeal β D K J)
  simpa only [hilb_Jsharp] using this

end Bridge

end StrongSix.M2

end


/- Public source module StrongSix.M2.Section -/
section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.
-/

/-!
# Hyperplane sections for filtered Hilbert functions (Roy, Lemma 8.5)

* `hfun_mono`: `J ⊆ J'` implies `hfun J' ≤ hfun J`.
* `hfun_section`: if `P` has block degree `≤ D` and is a non-zero-divisor modulo `J`, then
  `hfun (J + (P)) (t+1) ≤ hfun J (t+1) − hfun J t`.
* `HasData.of_le_Δ`: from such an inequality, the data of `hfun (J + (P))` is lexicographically
  `≤ (a, c)` when `hfun J` has data `(a+1, c)`. If the dimension drops by exactly one, the degree does not
  increase.
-/

open MvPolynomial Module Submodule

namespace StrongSix.M2

/-! ### A pure lemma on data -/

theorem HasData.shift {f : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData f a c) : HasData (shift f) a c := by
  refine ⟨h.1, ?_⟩
  rw [iter_Δ_shift]
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp h.2
  exact Filter.eventually_atTop.mpr ⟨k0, fun k hk => hk0 (k + 1) (by omega)⟩

theorem HasData.fwd {f : ℕ → ℤ} {a : ℕ} {c : ℤ} (h : HasData f (a + 1) c) : HasData (Δ f) a c :=
  ⟨h.1, by simpa [Function.iterate_succ_apply] using h.2⟩

/-- If `0 ≤ g (t+1) ≤ f (t+1) − f t`, `g` is eventually polynomial and `f` has data `(a+1, c)`, then
`g` is eventually zero or has data `(b, d)` with `(b, d) ≤ (a, c)` lexicographically. -/
theorem HasData.of_le_Δ {f g : ℕ → ℤ} {a : ℕ} {c : ℤ} (hf : HasData f (a + 1) c) (hg : EvPoly g)
    (hg0 : ∀ k, 0 ≤ g k) (hle : ∀ t, g (t + 1) ≤ f (t + 1) - f t) :
    (∀ᶠ k in Filter.atTop, g k = 0) ∨ ∃ b d, HasData g b d ∧ (b < a ∨ (b = a ∧ d ≤ c)) := by
  by_cases hz : ∀ᶠ k in Filter.atTop, g k = 0
  · exact Or.inl hz
  obtain ⟨b, d, hgd⟩ := HasData.exists hg hz
  refine Or.inr ⟨b, d, hgd, ?_⟩
  exact hgd.shift.compare hf.fwd (Filter.Eventually.of_forall fun t => hle t)
    (Filter.Eventually.of_forall fun t => hg0 (t + 1))

/-- In dimension `0`, a section is eventually zero. -/
theorem eventually_zero_of_le_Δ {f g : ℕ → ℤ} {c : ℤ} (hf : HasData f 0 c)
    (hg0 : ∀ k, 0 ≤ g k) (hle : ∀ t, g (t + 1) ≤ f (t + 1) - f t) :
    ∀ᶠ k in Filter.atTop, g k = 0 := by
  obtain ⟨k0, hk0⟩ := Filter.eventually_atTop.mp hf.2
  refine Filter.eventually_atTop.mpr ⟨k0 + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
  have h1 := hle j
  have h2 : f (j + 1) = c := hk0 _ (by omega)
  have h3 : f j = c := hk0 _ (by omega)
  rw [add_comm 1 j]
  linarith [hg0 (j + 1)]

/-! ### The section inequality -/

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
variable (β : σ → ι) (D : ι → ℕ) (K : Type*) [Field K]

theorem hfun_mono {J J' : Ideal (MvPolynomial σ K)} (h : J ≤ J') (t : ℕ) :
    hfun β D K J' t ≤ hfun β D K J t := by
  letI := finiteDimensional_FLE K β (t • D)
  unfold hfun
  have := Submodule.finrank_mono (inf_le_inf_right (FLE K β (t • D))
    (Submodule.restrictScalars_mono K h))
  have := Submodule.finrank_mono (inf_le_right : J'.restrictScalars K ⊓ FLE K β (t • D) ≤ _)
  omega

theorem hfun_le (J : Ideal (MvPolynomial σ K)) (t : ℕ) : hfun β D K J t ≤ finrank K (FLE K β (t • D)) :=
  Nat.sub_le _ _

/-- **Roy, Lemma 8.5.** -/
theorem hfun_section {J : Ideal (MvPolynomial σ K)} {P : MvPolynomial σ K} (hP : P ∈ FLE K β D)
    (hnzd : ∀ Q, P * Q ∈ J → Q ∈ J) (t : ℕ) :
    (hfun β D K (J ⊔ Ideal.span {P}) (t + 1) : ℤ) ≤ hfun β D K J (t + 1) - hfun β D K J t := by
  by_cases hP0 : P = 0
  · -- then `J = ⊤`
    have htop : J = ⊤ := (Ideal.eq_top_iff_one _).mpr (hnzd 1 (by simp [hP0]))
    have h0 : ∀ t, hfun β D K (⊤ : Ideal (MvPolynomial σ K)) t = 0 := fun t => by
      unfold hfun; rw [Submodule.restrictScalars_top, top_inf_eq, Nat.sub_self]
    have : J ⊔ Ideal.span {P} = ⊤ := by rw [htop, top_sup_eq]
    simp [htop, h0]
  set F0 := FLE K β (t • D)
  set F1 := FLE K β ((t + 1) • D)
  letI : FiniteDimensional K F0 := finiteDimensional_FLE K β (t • D)
  letI : FiniteDimensional K F1 := finiteDimensional_FLE K β ((t + 1) • D)
  let mP : MvPolynomial σ K →ₗ[K] MvPolynomial σ K := LinearMap.mulLeft K P
  have hinj : Function.Injective mP := fun x y hxy => mul_left_cancel₀ hP0 hxy
  set M := F0.map mP
  have hM : M ≤ F1 := by
    rintro _ ⟨Q, hQ, rfl⟩
    have := mul_mem_FLE K hP hQ
    rwa [show D + t • D = (t + 1) • D by rw [succ_nsmul, add_comm]] at this
  set J1 := J.restrictScalars K ⊓ F1
  set J0 := J.restrictScalars K ⊓ F0
  set J2 := (J ⊔ Ideal.span {P}).restrictScalars K ⊓ F1
  haveI : FiniteDimensional K J1 := Submodule.finiteDimensional_of_le inf_le_right
  haveI : FiniteDimensional K M := Submodule.finiteDimensional_of_le hM
  haveI : FiniteDimensional K J2 := Submodule.finiteDimensional_of_le inf_le_right
  have hsup : J1 ⊔ M ≤ J2 := by
    apply sup_le (inf_le_inf_right _ (Submodule.restrictScalars_mono K le_sup_left))
    intro x hx
    refine ⟨?_, hM hx⟩
    obtain ⟨Q, -, rfl⟩ := hx
    exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self P))
  have hinf : J1 ⊓ M = J0.map mP := by
    apply le_antisymm
    · rintro x ⟨⟨hxJ, -⟩, Q, hQ, rfl⟩
      exact ⟨Q, ⟨hnzd Q hxJ, hQ⟩, rfl⟩
    · rintro _ ⟨Q, ⟨hQJ, hQ⟩, rfl⟩
      exact ⟨⟨J.mul_mem_left P hQJ, hM ⟨Q, hQ, rfl⟩⟩, Q, hQ, rfl⟩
  have e1 : ∀ (U : Submodule K (MvPolynomial σ K)) [FiniteDimensional K U],
      finrank K (U.map mP) = finrank K U :=
    fun U _ => LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U).symm
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq J1 M
  rw [hinf] at h1
  have eM : finrank K M = finrank K F0 := e1 F0
  have eJ0 : finrank K (J0.map mP) = finrank K J0 := e1 J0
  have h2 := Submodule.finrank_mono hsup
  have h3 : finrank K J2 ≤ finrank K F1 := Submodule.finrank_mono inf_le_right
  have h4 : finrank K J0 ≤ finrank K F0 := Submodule.finrank_mono inf_le_right
  have h5 : finrank K J1 ≤ finrank K F1 := Submodule.finrank_mono inf_le_right
  have f1 : hfun β D K (J ⊔ Ideal.span {P}) (t + 1) = finrank K F1 - finrank K J2 := rfl
  have f2 : hfun β D K J (t + 1) = finrank K F1 - finrank K J1 := rfl
  have f3 : hfun β D K J t = finrank K F0 - finrank K J0 := rfl
  rw [f1, f2, f3, Nat.cast_sub h3, Nat.cast_sub h4, Nat.cast_sub h5]
  omega

end StrongSix.M2

end

end
