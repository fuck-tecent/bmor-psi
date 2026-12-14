import Mathlib

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter ArithmeticFunction
noncomputable section

def form (a b u v : ℕ) : ℕ := a * u ^ 2 + b * v ^ 2

def normSq (a b : ℕ) (z : ℕ × ℤ) : ℕ := form a b z.1 z.2.natAbs

def roots (a b p : ℕ) : ℕ := ((range p).filter fun v => form a b 1 v % p = 0).card

def factor (a b p : ℕ) : ℝ := (1 - (roots a b p : ℝ) / p) / (1 - 1 / (p : ℝ))

def trunc (a b q N : ℕ) : ℝ :=
  ∏ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ q), factor a b p

def psi (a b q : ℕ) : ℝ := limUnder atTop (trunc a b q)

def conic (a b q c : ℕ) : ℕ :=
  ((range q ×ˢ range q).filter fun z =>
    z.1.Coprime q ∧ form a b z.1 z.2 % q = c % q).card

def density (a b q c : ℕ) : ℝ :=
  if c.Coprime q then psi a b q / (q.totient : ℝ) ^ 2 * conic a b q c else 0

def area (a b : ℕ) (y : ℝ) : ℝ := Real.pi * y / (2 * Real.sqrt ((a : ℝ) * b))

def mainTerm (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ := density a b q c * area a b y

def pairs (a b : ℕ) (y : ℝ) (q c : ℕ) : Finset (ℕ × ℤ) :=
  (Icc 1 ⌊y⌋₊ ×ˢ Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter fun z =>
    normSq a b z ≤ ⌊y⌋₊ ∧ normSq a b z % q = c % q

def weight (a b : ℕ) (z : ℕ × ℤ) : ℝ := vonMangoldt z.1 * vonMangoldt (normSq a b z)

def mass (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ := ∑ z ∈ pairs a b y q c, weight a b z

def err (a b : ℕ) (y : ℝ) (q c : ℕ) : ℝ := |mass a b y q c - mainTerm a b y q c|

def moduli (X θ : ℝ) : Finset ℕ := Icc 1 ⌊X ^ θ⌋₊

def tau (q : ℕ) : ℝ := q.divisors.card

def UnitEstimate (θ : ℝ) (E : ℝ → ℕ → ℕ → ℝ) : Prop :=
  ∀ J : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
    ∑ q ∈ moduli X θ, |E X q (c q)| ≤ X / Real.log X ^ J

lemma form_eq (a b u v : ℕ) : form a b u v = a * u ^ 2 + b * v ^ 2 := rfl

lemma normSq_eq (a b : ℕ) (z : ℕ × ℤ) : normSq a b z = a * z.1 ^ 2 + b * z.2.natAbs ^ 2 := rfl

lemma mem_pairs {a b : ℕ} {y : ℝ} {q c : ℕ} {z : ℕ × ℤ} :
    z ∈ pairs a b y q c ↔
      1 ≤ z.1 ∧ z.1 ≤ ⌊y⌋₊ ∧ -(⌊y⌋₊ : ℤ) ≤ z.2 ∧ z.2 ≤ ⌊y⌋₊ ∧
      normSq a b z ≤ ⌊y⌋₊ ∧ normSq a b z % q = c % q := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  tauto

lemma weight_nonneg (a b : ℕ) (z : ℕ × ℤ) : 0 ≤ weight a b z :=
  mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

lemma form_pos_of_pos_left {a b u v : ℕ} (ha : 0 < a) (hu : 0 < u) : 0 < form a b u v := by
  have : 0 < a * u ^ 2 := Nat.mul_pos ha (pow_pos hu 2)
  dsimp [form]
  omega

lemma normSq_pos {a b : ℕ} (ha : 0 < a) {y : ℝ} {q c : ℕ} {z : ℕ × ℤ}
    (hz : z ∈ pairs a b y q c) : 0 < normSq a b z :=
  form_pos_of_pos_left ha (mem_pairs.mp hz).1

lemma normSq_mem {a b : ℕ} (ha : 0 < a) {y : ℝ} {q c : ℕ} {z : ℕ × ℤ}
    (hz : z ∈ pairs a b y q c) : normSq a b z ∈ Icc 1 ⌊y⌋₊ :=
  mem_Icc.mpr ⟨normSq_pos ha hz, (mem_pairs.mp hz).2.2.2.2.1⟩

lemma area_nonneg {a b : ℕ} {y : ℝ} (hy : 0 ≤ y) : 0 ≤ area a b y := by
  unfold area
  positivity

lemma one_le_tau {n : ℕ} (hn : 0 < n) : (1 : ℝ) ≤ tau n := by
  unfold tau
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  exact_mod_cast Finset.card_pos.mpr ⟨1, h1⟩

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
