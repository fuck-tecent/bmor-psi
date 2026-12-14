import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus

/-!
# Shared Circle-Method Definitions and Box Siegel-Walfisz Interface for `Cyc5`

Minimal contract imported by all three parallel pillars:
* Major Arcs / Singular Series / 4D Singular Integral
* Vaughan Identity & 4D Minor Arcs
* Hecke L-Functions, Siegel's Theorem & 4D Box Siegel-Walfisz
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-- Distance to the nearest integer `‖x‖ = |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

/-- Totient of an integer modulus `q : ℕ` in `Cyc5`: number of units in `Cyc5 / (q)`
(equivalently `∏_{p ∣ q} (1 - 1/N(𝔭)) * q^4` over prime ideals `𝔭 ∣ (q)`). -/
noncomputable def cTotientNat (q : ℕ) : ℕ := by
  classical
  exact ((((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q) ×ˢ Finset.range q).filter
    fun p => IsCoprime (⟨(p.1.1.1 : ℤ), (p.1.1.2 : ℤ), (p.1.2 : ℤ), (p.2 : ℤ)⟩ : Cyc5)
      (q : Cyc5)).card

/-- Arbitrary 4D coordinate box in `Cyc5`. -/
def rectBox4 (a0 b0 a1 b1 a2 b2 a3 b3 : ℤ) : Finset Cyc5 :=
  (((Finset.Icc a0 b0 ×ˢ Finset.Icc a1 b1) ×ˢ Finset.Icc a2 b2) ×ˢ Finset.Icc a3 b3).image
    fun p => ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩

lemma mem_rectBox4 {a0 b0 a1 b1 a2 b2 a3 b3 : ℤ} {x : Cyc5} :
    x ∈ rectBox4 a0 b0 a1 b1 a2 b2 a3 b3 ↔
      a0 ≤ x.c0 ∧ x.c0 ≤ b0 ∧ a1 ≤ x.c1 ∧ x.c1 ≤ b1 ∧
      a2 ≤ x.c2 ∧ x.c2 ≤ b2 ∧ a3 ≤ x.c3 ∧ x.c3 ≤ b3 := by
  unfold rectBox4
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨x0, x1⟩, x2⟩, x3⟩, ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, rfl⟩
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · rintro ⟨h0l, h0u, h1l, h1u, h2l, h2u, h3l, h3u⟩
    exact ⟨(((x.c0, x.c1), x.c2), x.c3), ⟨⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, ⟨h2l, h2u⟩⟩, ⟨h3l, h3u⟩⟩, rfl⟩

/-- Single 4D major arc around `(a0/q, a1/q, a2/q, a3/q)` of radius `δ` on the 4-torus. -/
def majorArc (q a0 a1 a2 a3 : ℕ) (δ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {t | distToInt (t.1 - (a0 : ℝ) / (q : ℝ)) ≤ δ ∧
       distToInt (t.2.1 - (a1 : ℝ) / (q : ℝ)) ≤ δ ∧
       distToInt (t.2.2.1 - (a2 : ℝ) / (q : ℝ)) ≤ δ ∧
       distToInt (t.2.2.2 - (a3 : ℝ) / (q : ℝ)) ≤ δ}

/-- Reduced 4D rational centers modulo `q`: `gcd(a0, a1, a2, a3, q) = 1`. -/
def majorCenters (q : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (((Finset.range q ×ˢ Finset.range q) ×ˢ Finset.range q) ×ˢ Finset.range q).image
    (fun p => (p.1.1.1, p.1.1.2, p.1.2, p.2)) |>.filter
    (fun a => Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd a.1 a.2.1) a.2.2.1) a.2.2.2) q = 1)

/-- Union of all 4D major arcs of modulus `q ≤ Q` and half-width `δ`. -/
def majorUnion (Q : ℕ) (δ : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  ⋃ q ∈ Finset.Icc 1 Q, ⋃ a ∈ majorCenters q, majorArc q a.1 a.2.1 a.2.2.1 a.2.2.2 δ

/-- Polylogarithmic major-arc modulus cutoff `Q = ⌊(log N)^120⌋`.
With 1D threshold `Q1 = ⌊(log N)^30⌋`, `Q1^4 ≤ Q` guarantees every minor-arc point has
at least one coordinate lacking a 1D approximation of denominator `≤ Q1`. -/
noncomputable def circleQ (z : Cyc5) : ℕ :=
  ⌊(Real.log (cyc5Norm z : ℝ)) ^ 120⌋₊

/-- Major-arc radius `δ = Q / N^(1/4)`. -/
noncomputable def circleDelta (z : Cyc5) : ℝ :=
  (circleQ z : ℝ) / (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ)

/-- Analytic class number residue `ρ_K = Res_{s=1} ζ_{ℚ(ζ₅)}(s) = 4 π² log φ / (25 √5)`.
By Landau's Prime Ideal Theorem and Hecke equidistribution, the asymptotic density of
`cLambda x` per integer lattice point in a small box in the fundamental domain is `1 / cyc5Rho`. -/
noncomputable def cyc5Rho : ℝ :=
  4 * Real.pi ^ 2 * Real.log phi / (25 * Real.sqrt 5)

lemma cyc5Rho_pos : 0 < cyc5Rho := by
  unfold cyc5Rho
  have hlog : 0 < Real.log phi := Real.log_pos phi_gt_one
  positivity

lemma natCast_dvd_iff (q : ℕ) (y : Cyc5) :
    (q : Cyc5) ∣ y ↔
      (q : ℤ) ∣ y.c0 ∧ (q : ℤ) ∣ y.c1 ∧ (q : ℤ) ∣ y.c2 ∧ (q : ℤ) ∣ y.c3 := by
  constructor
  · rintro ⟨w, hw⟩
    rw [hw]
    refine ⟨⟨w.c0, ?_⟩, ⟨w.c1, ?_⟩, ⟨w.c2, ?_⟩, ⟨w.c3, ?_⟩⟩
    · simp [Cyc5.mul_c0]
    · simp [Cyc5.mul_c1]
    · simp [Cyc5.mul_c2]
    · simp [Cyc5.mul_c3]
  · rintro ⟨⟨d0, h0⟩, ⟨d1, h1⟩, ⟨d2, h2⟩, ⟨d3, h3⟩⟩
    refine ⟨⟨d0, d1, d2, d3⟩, ?_⟩
    apply Cyc5.ext
    · simp [Cyc5.mul_c0, h0]
    · simp [Cyc5.mul_c1, h1]
    · simp [Cyc5.mul_c2, h2]
    · simp [Cyc5.mul_c3, h3]

open scoped Classical in
/-- Exact shared 4D Box Siegel-Walfisz interface connecting the Hecke L-function pillar
to the Major Arcs pillar: for every `A, B > 0`, for primary `z` with sufficiently large
norm `N`, every sub-box of `primeBox z`, every modulus `1 ≤ q ≤ (log N)^B`, and every
residue `r` coprime to `(q)`,
  `∑_{x ∈ subbox, x ≡ r (mod q)} cLambda x = (card(subbox) / (cyc5Rho * cTotientNat q)) + O(N / (log N)^A)`. -/
def BoxSiegelWalfiszProp : Prop :=
  ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, 10 ^ 8 ≤ N0 ∧
    ∀ (z : Cyc5), IsPrimary z → N0 ≤ cyc5Norm z →
      ∀ (a0 b0 a1 b1 a2 b2 a3 b3 : ℤ),
        rectBox4 a0 b0 a1 b1 a2 b2 a3 b3 ⊆ primeBox z →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (cyc5Norm z : ℝ)) ^ B →
          ∀ (r : Cyc5), IsCoprime r (q : Cyc5) →
            |(∑ x ∈ (rectBox4 a0 b0 a1 b1 a2 b2 a3 b3).filter
                (fun x => (q : Cyc5) ∣ (x - r)), cLambda x) -
              ((rectBox4 a0 b0 a1 b1 a2 b2 a3 b3).card : ℝ) / (cyc5Rho * (cTotientNat q : ℝ))| ≤
              C * (cyc5Norm z : ℝ) / (Real.log (cyc5Norm z : ℝ)) ^ A

end Cyc5Mitsui
