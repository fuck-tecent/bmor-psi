import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part30aGlobalWalshU2Fq

namespace LiouvillePaddedDensity
open Polynomial Finset Char2Chowla.Part27a1 Char2Chowla.Part27b2C
open Char2Chowla.Part29c1 Char2Chowla.Part29d Char2Chowla.Part30a
open scoped Classical

/-- Pad a nonempty family by cycling through its members; every original shift
remains represented, and every additional index repeats an original shift. -/
def pad {A : Type*} {L N : ℕ} (h : Fin L → A) (hL : 1 ≤ L) (_hLe : L ≤ N) : Fin N → A :=
  fun i => h ⟨i.val % L, Nat.mod_lt _ hL⟩

private theorem image_pad {A B : Type*} [DecidableEq B] {L N : ℕ}
    (h : Fin L → A) (hL : 1 ≤ L) (hLe : L ≤ N) (f : A → B) :
    univ.image (fun i => f (pad h hL hLe i)) = univ.image (fun i => f (h i)) := by
  ext z
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Nat.mod i.val L,Nat.mod_lt _ hL⟩,rfl⟩
  · rintro ⟨i,rfl⟩
    refine ⟨⟨i.val,lt_of_lt_of_le i.isLt hLe⟩,?_⟩
    simp [pad, Nat.mod_eq_of_lt i.isLt]

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance (m : ℕ) : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
noncomputable local instance (m : ℕ) : Fintype (MonicDegK K m) := fintypeMonicDegK K m

private theorem fibres {L N : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hLe : L ≤ N) :
    fibreShiftsK (pad h hL hLe) = fibreShiftsK h := image_pad h hL hLe split1K

private theorem evens {L N : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hLe : L ≤ N) :
    evenShiftsK (pad h hL hLe) = evenShiftsK h := image_pad h hL hLe split0K

/-- A parameter package for a generously padded family gives all four original
bad-set density estimates with a constant depending only on `K` and the padded arity. -/
theorem four {L N m : ℕ} (h : Fin L → K[X]) (hL : 1 ≤ L) (hLe : L ≤ N)
    (P : Exp2LargeMParams K (pad h hL hLe) m) :
    let δ := badDensityConstK_30 K N * Real.log (m:ℝ)/(m:ℝ)
    (((univ : Finset (degreeLT K m)).filter fun x => isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 x.1).card:ℝ)/(qK K:ℝ)^m ≤ δ ∧
    (((univ : Finset (MonicDegK K m)).filter fun x => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 x.1).card:ℝ)/(qK K:ℝ)^m ≤ δ ∧
    (((univ : Finset (MonicDegK K m)).filter fun x => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 x.1).card:ℝ)/(qK K:ℝ)^m ≤ δ ∧
    (((univ : Finset (degreeLT K (m+1))).filter fun x => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 x.1).card:ℝ)/(qK K:ℝ)^(m+1) ≤ δ := by
  have H := exp2_bad_densities_le_30 (hL.trans hLe) P
  dsimp only at H ⊢
  simp only [isBadRowEvenK,isBadColEvenK,isBadRowOddK,isBadColOddK,fibres,evens] at H ⊢
  convert! H using 14 <;> congr 1

end LiouvillePaddedDensity
