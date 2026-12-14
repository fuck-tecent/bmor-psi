import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APRanges

/-! Finite product boxes for the order-four Heath–Brown identity. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

def ratio (x : ℕ) : ℝ := 1 + 1 / L x ^ 350

def bins (x : ℕ) : Finset ℕ := Icc 0 ⌊L x ^ 354⌋₊

def ceiling (x B k : ℕ) : ℕ := min B ⌊ratio x ^ k⌋₊

def floor (x B k : ℕ) : ℕ := if k = 0 then 0 else ceiling x B (k-1)

def cell (x B k : ℕ) : Finset ℕ := Ioc (floor x B k) (ceiling x B k)

def piece (D l u : ℕ) : Finset ℕ := (Ioc l u).filter fun n => n.Coprime D

def wt (w : Option Bool) (n : ℕ) : ℝ :=
  match w with
  | none => (ArithmeticFunction.moebius n : ℝ)
  | some false => 1
  | some true => Real.log n

variable {ι : Type} [Fintype ι]

def rect (D : ℕ) (l u : ι → ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun i => piece D (l i) (u i)

def prodWt (w : ι → Option Bool) (p : ι → ℕ) : ℝ := ∏ i, wt (w i) (p i)

def total (D : ℕ) (l u : ι → ℕ) (w : ι → Option Bool) (K : ℕ → ℝ) : ℝ :=
  ∑ p ∈ rect D l u, prodWt w p * K (∏ i, p i)

structure Good (x : ℕ) (l u : ι → ℕ) (w : ι → Option Bool) : Prop where
  size : Fintype.card ι ≤ 8
  lower : (x:ℝ) / L x ^ 5000 ≤ ((∏ i, u i : ℕ) : ℝ)
  upper : (∏ i, u i) ≤ x
  pos : ∀ i, 1 ≤ u i
  slim : ∀ i, ∀ n ∈ Ioc (l i) (u i), (u i : ℝ) ≤ ratio x * n
  mob : ∀ i, w i = none → (u i : ℝ) ≤ (x:ℝ) ^ (0.251:ℝ)

def Medium (x u : ℕ) : Prop :=
  (x:ℝ) ^ (0.001:ℝ) ≤ (u:ℝ) ∧ (u:ℝ) ≤ (x:ℝ) ^ (0.251:ℝ)

def RectPay (x D : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (l u : ι → ℕ) (w : ι → Option Bool),
    Good x l u w → |total D l u w K| ≤ (x:ℝ) / L x ^ 3800

def EdgePay (x : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ l u : ℕ, u ≤ x → (u:ℝ) ≤ l + (x:ℝ) / L x ^ 340 →
    (∑ t ∈ Ioc l u, |K t|) ≤ (x:ℝ) / L x ^ 315

def MangoldtPay (x D : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ y : ℕ, y ≤ x →
    |∑ t ∈ piece D y x, ArithmeticFunction.vonMangoldt t * K t| ≤ (x:ℝ) / L x ^ 250

end TDAP.Mesh
end
