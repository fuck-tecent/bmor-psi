import Mathlib

/-!
Definitions shared by the modules of the proof of the asymptotic formula (1.2) of
Karalis and Cleveland, in the conventions of the frozen statement and of the verified
bilinear corollary.
-/

namespace KcThm12

open Finset

/-- The zero-free half-plane hypothesis of the frozen statement. -/
def ZeroFree : Prop :=
  ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0

/-- The scale of the `j`-th range, `j ≥ 1`: `7 ^ (j - 1) * L ^ (ε / 2)`. -/
noncomputable def lam (ε : ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  (7 : ℝ) ^ (((j - 1 : ℕ) : ℝ)) * Real.log (N : ℝ) ^ (ε / 2)

/-- The roughness level `z = exp (L ^ (3 / 8))`. -/
noncomputable def zz (N : ℕ) : ℝ := Real.exp (Real.log (N : ℝ) ^ ((3 : ℝ) / 8))

/-- The `i`-th range of primes. -/
noncomputable def Pset (ε : ℝ) (N k : ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (lam ε N ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ε N ((i : ℕ) + 1)))

/-- Membership in the multiplier set. -/
def inA (ε : ℝ) (N k : ℕ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ Pset ε N k i)).card = 1)

noncomputable instance instDecInA (ε : ℝ) (N k : ℕ) : DecidablePred (inA ε N k) := fun a =>
  inferInstanceAs (Decidable (Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ Pset ε N k i)).card = 1)))

/-- The multiplier set `A_N`. -/
noncomputable def Aset (ε : ℝ) (N k : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter (inA ε N k)

/-- The normalisation `V` of the bilinear corollary. -/
noncomputable def Vn (ε : ℝ) (N k : ℕ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ Pset ε N k i, (1 : ℝ) / (ℓ : ℝ)

/-- The average over the multipliers of the bilinear corollary. -/
noncomputable def Gf (ε : ℝ) (N k : ℕ) (c : ℕ → ℂ) (u : ℕ) : ℂ :=
  (1 / ((Vn ε N k : ℝ) : ℂ)) *
    ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA ε N k a ∧ a ∣ u), c (u / a)

/-- Indicator of integers without prime factors up to `z`. -/
noncomputable def Rz (z : ℝ) (n : ℕ) : ℂ :=
  if ∀ p ∈ n.primeFactors, z < (p : ℝ) then (1 : ℂ) else 0

/-- The Moebius function on integers without prime factors up to `z`. -/
noncomputable def nu (z : ℝ) (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ) * Rz z n

/-- The truncated sum of the von Mangoldt function over the divisors. -/
noncomputable def cV (V₀ : ℝ) (r : ℕ) : ℂ :=
  ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => V₀ < (ℓ : ℝ)), ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ)

/-- The first cut-off `N ^ (3 / 50)` and its integer part. -/
noncomputable def U0 (N : ℕ) : ℝ := (N : ℝ) ^ ((3 : ℝ) / 50)

/-- The second cut-off `N ^ (2 / 5)`. -/
noncomputable def V0 (N : ℕ) : ℝ := (N : ℝ) ^ ((2 : ℝ) / 5)

noncomputable def D0 (N : ℕ) : ℕ := Nat.floor (U0 N)

noncomputable def R0 (N : ℕ) : ℕ := Nat.floor (V0 N)

/-- The sum over the primes (and prime powers) that is decomposed. -/
noncomputable def Phi (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ v ∈ Finset.Icc 1 N, ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * Rz (zz N) v * F v

/-- First Type I sum of the identity. -/
noncomputable def T1 (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 (D0 N), ∑ g ∈ Finset.Icc 1 N,
    nu (zz N) d * Rz (zz N) g * ((Real.log (g : ℝ)) : ℂ) * F (d * g)

/-- Second Type I sum of the identity. -/
noncomputable def T2 (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 (D0 N), ∑ ℓ ∈ Finset.Icc 1 (R0 N), ∑ g ∈ Finset.Icc 1 N,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt ℓ : ℝ) : ℂ) *
      Rz (zz N) (d * ℓ) * Rz (zz N) g * F (d * ℓ * g)

/-- The Type II sum of the identity. -/
noncomputable def T3 (N : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc (D0 N + 1) N, ∑ r ∈ Finset.Icc (R0 N + 1) N,
    nu (zz N) d * cV (V0 N) r * Rz (zz N) r * F (d * r)

/-- Lower end of the middle range of `p`. -/
noncomputable def u0 (η : ℝ) (N : ℕ) : ℕ := Nat.ceil (η * (N : ℝ))

/-- Upper end of the middle range of `p`. -/
noncomputable def v0 (η : ℝ) (N : ℕ) : ℕ := Nat.floor ((1 - η) * (N : ℝ))

/-- The function to which the identity is applied. -/
noncomputable def Fc (ε η : ℝ) (N k : ℕ) (c : ℕ → ℂ) (v : ℕ) : ℂ :=
  if u0 η N ≤ v ∧ v ≤ v0 η N then Gf ε N k c (N - v) else 0

/-- The weight of the primes: `log q / log N` on the primes `q ≤ N` not dividing `N`. -/
noncomputable def c1 (N : ℕ) (n : ℕ) : ℂ :=
  if n.Prime ∧ ¬ (n ∣ N) ∧ n ≤ N then ((Real.log (n : ℝ) / Real.log (N : ℝ) : ℝ) : ℂ) else 0

/-- The model weight: the integers `1 ≤ n ≤ N` prime to `N`. -/
noncomputable def c2 (N : ℕ) (n : ℕ) : ℂ :=
  if Nat.Coprime n N ∧ 1 ≤ n ∧ n ≤ N then (1 : ℂ) else 0

/-- The local factor of the twin prime constant. -/
noncomputable def tw (l : ℕ) : ℝ := 1 - 1 / ((l : ℝ) - 1) ^ 2

/-- The singular series of the frozen statement. -/
noncomputable def SN (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

/-- The primes up to `z` that do not divide `N`. -/
noncomputable def PN (N : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (zz N) + 1)).filter (fun l => l.Prime ∧ ¬ l ∣ N)

/-- The primes up to `z` that divide neither `a` nor `N`. -/
noncomputable def PA (N a : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (zz N) + 1)).filter (fun l => l.Prime ∧ ¬ l ∣ a ∧ ¬ l ∣ N)

/-- The ratio of the two local densities; it is close to the singular series. -/
noncomputable def kappa (N : ℕ) : ℝ :=
  (∏ l ∈ PN N, tw l) * ∏ l ∈ N.primeFactors, ((l : ℝ) / ((l : ℝ) - 1))

/-- Density of the integers `N - a q`, `q` prime, without prime factors in `PA N a`. -/
noncomputable def V1 (N a : ℕ) : ℝ := ∏ l ∈ PA N a, (1 - 1 / ((l : ℝ) - 1))

/-- Density of the integers `n` prime to `N` with `N - a n` free of prime factors in `PA N a`. -/
noncomputable def V2 (N a : ℕ) : ℝ :=
  (∏ l ∈ PA N a, (1 - 1 / (l : ℝ))) * ∏ l ∈ N.primeFactors, (1 - 1 / (l : ℝ))

/-- Lower end of the range of the cofactor `n` for the multiplier `a`. -/
noncomputable def nlo (η : ℝ) (N a : ℕ) : ℕ := (N - v0 η N + (a - 1)) / a

/-- Upper end of the range of the cofactor `n` for the multiplier `a`. -/
noncomputable def nhi (η : ℝ) (N a : ℕ) : ℕ := (N - u0 η N) / a

/-- Inner Type I sum with the logarithmic weight. -/
noncomputable def S1 (η : ℝ) (N a h : ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (nlo η N a) (nhi η N a),
    if h ∣ N - a * n then
      Rz (zz N) ((N - a * n) / h) * ((Real.log (((N - a * n) / h : ℕ) : ℝ) : ℝ) : ℂ) * c n
    else 0

/-- Inner Type I sum without weight. -/
noncomputable def S2 (η : ℝ) (N a h : ℕ) (c : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc (nlo η N a) (nhi η N a),
    if h ∣ N - a * n then Rz (zz N) ((N - a * n) / h) * c n else 0

/-- The weighted count of the frozen statement. -/
noncomputable def Tfull (ε : ℝ) (N k : ℕ) : ℝ :=
  ∑ a ∈ Aset ε N k, ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ 0 ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (N : ℝ) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

/-- The part of the weighted count with `p` in the middle range. -/
noncomputable def Tmid (ε η : ℝ) (N k : ℕ) : ℝ :=
  ∑ a ∈ Aset ε N k, ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
      (u0 η N ≤ p ∧ p ≤ v0 η N) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

/-- The part of the weighted count with `p` near one of the two ends. -/
noncomputable def Tedge (ε η : ℝ) (N k : ℕ) : ℝ :=
  ∑ a ∈ Aset ε N k, ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
      (p < u0 η N ∨ v0 η N < p) ∧ a ∣ (N - p) ∧ ((N - p) / a).Prime),
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

/-- The properties of the multiplier set that hold for all large even `N`. -/
structure AGood (ε : ℝ) (N k : ℕ) : Prop where
  cop : ∀ a ∈ Aset ε N k, Nat.Coprime a N
  small : ∀ a ∈ Aset ε N k, (a : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)
  pf_lo : ∀ a ∈ Aset ε N k, ∀ p ∈ a.primeFactors,
    Real.exp (Real.log (N : ℝ) ^ (ε / 2)) < (p : ℝ)
  pf_hi : ∀ a ∈ Aset ε N k, ∀ p ∈ a.primeFactors, (p : ℝ) ≤ zz N
  card_le : ((Aset ε N k).card : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 100)
  prod_formula : ∀ f : ℕ → ℝ,
    ∑ a ∈ Aset ε N k, ∏ p ∈ a.primeFactors, f p = ∏ i : Fin k, ∑ ℓ ∈ Pset ε N k i, f ℓ
  sum_inv : ∑ a ∈ Aset ε N k, (1 : ℝ) / (a : ℝ) = Vn ε N k
  V_lo : (1 / 2 : ℝ) ^ k ≤ Vn ε N k
  V_hi : Vn ε N k ≤ 1

theorem mem_Aset {ε : ℝ} {N k a : ℕ} :
    a ∈ Aset ε N k ↔ (1 ≤ a ∧ a ≤ N) ∧ inA ε N k a := by
  simp [Aset, Finset.mem_filter, Finset.mem_Icc]

theorem Aset_pos {ε : ℝ} {N k a : ℕ} (ha : a ∈ Aset ε N k) : 1 ≤ a := (mem_Aset.mp ha).1.1

theorem Aset_le {ε : ℝ} {N k a : ℕ} (ha : a ∈ Aset ε N k) : a ≤ N := (mem_Aset.mp ha).1.2

theorem Aset_squarefree {ε : ℝ} {N k a : ℕ} (ha : a ∈ Aset ε N k) : Squarefree a :=
  (mem_Aset.mp ha).2.1

theorem Aset_card_primeFactors {ε : ℝ} {N k a : ℕ} (ha : a ∈ Aset ε N k) :
    a.primeFactors.card = k := (mem_Aset.mp ha).2.2.1

/-- The inner sum of `Gf` runs over the multipliers dividing `u`. -/
theorem Gf_eq (ε : ℝ) (N k : ℕ) (c : ℕ → ℂ) (u : ℕ) :
    Gf ε N k c u = (1 / ((Vn ε N k : ℝ) : ℂ)) *
      ∑ a ∈ (Aset ε N k).filter (fun a => a ∣ u), c (u / a) := by
  unfold Gf Aset
  rw [Finset.filter_filter]

end KcThm12
