import Mathlib

/- Based on Theorem A of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin,
   c2efbcab55bc9a58e7d257318d7dfa0e8a12113e, Apache-2.0. -/

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset Filter ArithmeticFunction
noncomputable section

def form (u v : ℕ) := 1 * u ^ 2 + 1 * v ^ 2

def normSq (z : ℕ × ℤ) := form z.1 z.2.natAbs

def roots (p : ℕ) : ℕ := ((range p).filter fun v => form 1 v % p = 0).card

def factor (p : ℕ) : ℝ := (1 - (roots p : ℝ) / p) / (1 - 1 / (p : ℝ))

def trunc (q N : ℕ) : ℝ := ∏ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ q), factor p

def psi (q : ℕ) := limUnder atTop (trunc q)

def conic (q c : ℕ) := ((range q ×ˢ range q).filter fun z =>
  z.1.Coprime q ∧ form z.1 z.2 % q = c % q).card

def density (q c : ℕ) : ℝ := if c.Coprime q then psi q / (q.totient : ℝ) ^ 2 * conic q c else 0

def area (y : ℝ) : ℝ := Real.pi * y / (2 * Real.sqrt ((1 : ℕ) * ((1 : ℕ) : ℝ)))

def mainTerm (y : ℝ) (q c : ℕ) : ℝ := density q c * area y

def pairs (y : ℝ) (q c : ℕ) : Finset (ℕ × ℤ) :=
  (Icc 1 ⌊y⌋₊ ×ˢ Icc (-(⌊y⌋₊ : ℤ)) (⌊y⌋₊ : ℤ)).filter fun z =>
    normSq z ≤ ⌊y⌋₊ ∧ normSq z % q = c % q

def weight (z : ℕ × ℤ) : ℝ := vonMangoldt z.1 * vonMangoldt (normSq z)

def mass (y : ℝ) (q c : ℕ) := ∑ z ∈ pairs y q c, weight z

def err (y : ℝ) (q c : ℕ) := |mass y q c - mainTerm y q c|

def moduli (X θ : ℝ) := Icc 1 ⌊X ^ θ⌋₊

def tau (q : ℕ) : ℝ := q.divisors.card

lemma normSq_eq (z : ℕ × ℤ) : normSq z = z.1 ^ 2 + z.2.natAbs ^ 2 := by
  simp [normSq, form]

lemma area_eq (y : ℝ) : area y = Real.pi / 2 * y := by
  simp [area]; ring

lemma mainTerm_eq (y : ℝ) (q c : ℕ) : mainTerm y q c = density q c * (Real.pi / 2) * y := by
  rw [mainTerm, area_eq, mul_assoc]

lemma mem_pairs {y : ℝ} {q c : ℕ} {z : ℕ × ℤ} : z ∈ pairs y q c ↔
    1 ≤ z.1 ∧ normSq z ≤ ⌊y⌋₊ ∧ normSq z % q = c % q := by
  simp only [pairs, mem_filter, mem_product, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1.1, h.2⟩
  · rintro ⟨hu, hn, hc⟩
    have huv := hn
    rw [normSq_eq] at huv
    have h₁ : z.1 ≤ ⌊y⌋₊ := by nlinarith
    have h₂ : z.2.natAbs ≤ ⌊y⌋₊ := by nlinarith
    exact ⟨⟨⟨hu, h₁⟩, by omega⟩, hn, hc⟩

lemma norm_mem {y : ℝ} {q c : ℕ} {z : ℕ × ℤ} (hz : z ∈ pairs y q c) :
    normSq z ∈ Icc 1 ⌊y⌋₊ := by
  obtain ⟨hu, hn, _⟩ := mem_pairs.mp hz
  exact mem_Icc.mpr ⟨by rw [normSq_eq]; nlinarith, hn⟩

lemma weight_nonneg (z : ℕ × ℤ) : 0 ≤ weight z :=
  mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg

lemma mass_nonneg (y : ℝ) (q c : ℕ) : 0 ≤ mass y q c :=
  sum_nonneg fun z _ => weight_nonneg z

theorem mass_mono (q c : ℕ) : Monotone (fun y => mass y q c) := by
  intro s t hst
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => weight_nonneg z)
  intro z hz
  obtain ⟨hu, hn, hc⟩ := mem_pairs.mp hz
  exact mem_pairs.mpr ⟨hu, hn.trans (Nat.floor_mono hst), hc⟩

lemma one_le_tau {q : ℕ} (hq : 1 ≤ q) : 1 ≤ tau q := by
  exact Nat.one_le_cast.mpr (card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩)

lemma mem_moduli {X θ : ℝ} (hX : 1 ≤ X) {q : ℕ} :
    q ∈ moduli X θ ↔ 1 ≤ q ∧ (q : ℝ) ≤ X ^ θ := by
  have hX0 : 0 < X := by linarith
  rw [moduli, mem_Icc, Nat.le_floor_iff (by positivity)]

lemma moduli_le {X θ : ℝ} (hX : 1 ≤ X) (hθ : θ ≤ 1) {q : ℕ} (hq : q ∈ moduli X θ) :
    (q : ℝ) ≤ X := ((mem_moduli hX).mp hq).2.trans
      ((Real.rpow_le_rpow_of_exponent_le hX hθ).trans_eq (Real.rpow_one _))

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux
