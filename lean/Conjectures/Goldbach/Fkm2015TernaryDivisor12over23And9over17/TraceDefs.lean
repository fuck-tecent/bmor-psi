import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveDefs
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkFrobeniusTrace

/-!
Finite sums for the shifted trace. A point with a zero coordinate carries
weight minus the size of the multiplicative group in that coordinate.
This removes the constant coefficient in each of the six variables.
-/

noncomputable section
namespace Dwork.FKM.Tr
open Finset
open scoped Classical

variable {p m : ℕ} [Fact p.Prime]

def τ (x : Fin 6 → FqSubfield p 1 m) (j : Fin 6) : ℂ_[p] := teichLift p (x j).1

def weights (x : Fin 6 → FqSubfield p 1 m) : ℂ_[p] :=
  ∏ j : Fin 6, if x j = 0 then -((p^m-1:ℕ) : ℂ_[p]) else 1

def geom (q : ℕ) (u v : ℂ_[p]) : ℂ_[p] :=
  ∑ k ∈ range q, u^k * v^(q-1-k)

def factor (large : Bool) (a b l : ℂ_[p]) (x : Fin 6 → FqSubfield p 1 m) : ℂ_[p] :=
  (geom (p^m) (τ x 0 * τ x 3) a - 1) *
  (geom (p^m) (if large then τ x 1 * τ x 4 else τ x 4) b - 1) *
  (geom (p^m) (if large then τ x 2 * τ x 5 else τ x 1 * τ x 2 * τ x 5)
    (if large then l * (τ x 3 * τ x 4) else l * τ x 3) - 1)

theorem norm_τ_pow {ρ : ℝ} (x : Fin 6 → FqSubfield p 1 m) (i : ℕ) (hρ : 0 ≤ ρ)
    (j : Fin 6) : ‖τ x j ^ (p^i)‖ ≤ (p:ℝ) ^ ρ := by
  rw [norm_pow]
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  exact (pow_le_one₀ (norm_nonneg _) (norm_teichLift_le_one _)).trans
    (Real.one_le_rpow hp hρ)

def ev {ρ : ℝ} (x : Fin 6 → FqSubfield p 1 m) (i : ℕ)
    (f : DworkSpace p 6 ρ) (hρ : 0 ≤ ρ) : ℂ_[p] :=
  DworkSpace.eval (fun j => τ x j ^ (p^i)) (norm_τ_pow x i hρ) f

def orbit (T : ℕ → EndW p) : ℕ → EndW p
  | 0 => 1
  | i+1 => (T i).comp (orbit T i)

def tr (T : EndW p) : ℂ_[p] := nuclearTrace (dworkToWeightedOp T)

def nuc (T : EndW p) : Prop := IsNuclear (dworkToWeightedOp T)

end Dwork.FKM.Tr
