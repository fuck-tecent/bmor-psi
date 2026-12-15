import Conjectures.Goldbach.PcSphericalMobiusParity.Tests
import Conjectures.Goldbach.PcSphericalMobiusParity.Config

open Finset PCDist Real
noncomputable section
namespace SpherePC

def eFn (x : ℝ) := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

def Flat (X : ℕ) (F : ℕ → ℝ) : Prop :=
  (∀ x < X, |F x| ≤ 1) ∧ (∀ j ∈ range X,
    ‖((X:ℂ)⁻¹) * ∑ x ∈ range X, (F x:ℂ) * eFn ((j:ℝ) * (x:ℝ) / (X:ℝ))‖ ≤
      (X:ℝ)^(-(243/1000:ℝ)))

def Fits (b d m : ℕ) :=
  (d = 1 ∧ (m = b-2 ∨ m = b-1 ∨ m = b)) ∨
    (d = 2 ∧ ((Odd b ∧ (m = b-2 ∨ m = b)) ∨
      (4001 ≤ b ∧ Odd b ∧ Odd m ∧ b - 2*(b/50) ≤ m ∧ m ≤ b)))

abbrev Two (h : ℕ) := (Fin h → ℕ) × (Fin h → ℕ)

def tag {h} (d : ℕ) (V : Finset (Fin h)) (x : Two h) (i : Fin h) : ℤ × ℕ × ℕ :=
  if i ∈ V then (0,0,0) else ((x.1 i:ℤ) - x.2 i,Nat.mod (x.1 i) d,Nat.mod (x.2 i) d)

def rect {h} (V : Finset (Fin h)) (x s m : Fin h → ℕ) :=
  grid fun i => if i ∈ V then {x i} else Ico (s i) (s i + m i)

def vals {h} (b : ℕ) (F : ℕ → ℝ) (x : Two h) := F (value b x.1) * F (value b x.2)

def DD (b d h : ℕ) (M : ℝ) :=
  ∀ (V : Finset (Fin h)) (x y s m : Fin h → ℕ) (F : ℕ → ℝ), V.card ≤ h/20000 →
    (∀ i ∈ V, x i < b ∧ y i < b) →
    (∀ i ∉ V, s i + m i ≤ b ∧ Fits b d (m i)) →
    Flat (b^h) F →
    let t := rect V x s m ×ˢ rect V y s m
    ∀ g : Two h → ℝ, (∀ u ∈ t, ∀ v ∈ t, tag d V u = tag d V v → g u = g v) →
      (∑ u ∈ t, (2 * vals b F u * g u - g u ^ 2)) ≤ (t.card:ℝ) * M

theorem flat_complex {X : ℕ} {F} (hx : 0 < X) (hf : Flat X F) :
    ((X:ℝ)⁻¹ * ∑ x ∈ range X, ‖(F x:ℂ)‖ ^ 2 ≤ 1 * (X:ℝ)^((1/50000:ℝ))) ∧
    (∀ x ∈ range X, ‖(F x:ℂ)‖ ≤ 1 * (X:ℝ)^((1/50000:ℝ))) := by
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  have hb : 1 ≤ 1 * (X:ℝ)^((1/50000:ℝ)) := by
    rw [one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hx) (by norm_num)
  have h (x) (hx : x ∈ range X) : ‖(F x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hf.1 x (mem_range.mp hx)
  refine ⟨le_trans ?_ hb,fun x hx => (h x hx).trans hb⟩
  rw [inv_mul_le_iff₀ hp,mul_one]
  exact (sum_le_sum (fun x h' => pow_le_one₀ (norm_nonneg _) (h x h'))).trans_eq (by simp)

end SpherePC
