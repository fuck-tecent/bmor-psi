import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/- Complete difference averages on integer progressions. -/
namespace GBDiag

noncomputable section
open Finset
open scoped BigOperators

def Fejer (L M : ℕ) (g : ℤ → ℝ) : ℝ :=
  𝔼 x ∈ seg M, 𝔼 y ∈ seg M, g ((L : ℤ) * (y - x))

namespace Fejer

variable {L M : ℕ} {f g : ℤ → ℝ}

theorem seg_nonempty (hM : 0 < M) : (seg M).Nonempty :=
  ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩

theorem card_seg (M : ℕ) : (seg M).card = M := by
  rw [seg, Int.card_Icc]
  omega

theorem nonneg (h : ∀ z, 0 ≤ f z) : 0 ≤ Fejer L M f :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => h _

theorem le {a : ℝ} (hM : 0 < M) (h : ∀ z, f z ≤ a) : Fejer L M f ≤ a :=
  expect_le (seg_nonempty hM) fun _ _ => expect_le (seg_nonempty hM) fun _ _ => h _

theorem mono (h : ∀ z, f z ≤ g z) : Fejer L M f ≤ Fejer L M g :=
  expect_le_expect fun _ _ => expect_le_expect fun _ _ => h _

theorem congr (h : ∀ x ∈ seg M, ∀ y ∈ seg M,
    f ((L:ℤ)*(y-x)) = g ((L:ℤ)*(y-x))) : Fejer L M f = Fejer L M g :=
  expect_congr rfl fun x hx => expect_congr rfl (h x hx)

theorem mul (L M : ℕ) (a : ℝ) (f : ℤ → ℝ) :
    a * Fejer L M f = Fejer L M (fun z => a * f z) := by
  unfold Fejer
  simp_rw [mul_expect]

theorem add (L M : ℕ) (f g : ℤ → ℝ) :
    Fejer L M (fun z => f z + g z) = Fejer L M f + Fejer L M g := by
  unfold Fejer
  simp_rw [expect_add_distrib]

theorem const (L : ℕ) (hM : 0 < M) (a : ℝ) :
    Fejer L M (fun _ => a) = a := by
  unfold Fejer
  simp_rw [expect_const (seg_nonempty hM)]

theorem expect_commute {ι : Type*} (s : Finset ι) (L M : ℕ) (g : ℤ → ι → ℝ) :
    Fejer L M (fun z => 𝔼 i ∈ s, g z i) = 𝔼 i ∈ s, Fejer L M (fun z => g z i) := by
  unfold Fejer
  rw [expect_comm s]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem comm (L M L' M' : ℕ) (g : ℤ → ℤ → ℝ) :
    Fejer L M (fun u => Fejer L' M' (g u)) =
      Fejer L' M' (fun v => Fejer L M (fun u => g u v)) := by
  unfold Fejer
  conv_lhs =>
    enter [2, x]
    rw [expect_comm (seg M) (seg M')]
  rw [expect_comm (seg M) (seg M')]
  refine expect_congr rfl fun _ _ => ?_
  rw [expect_comm (seg M') (seg M)]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

end Fejer
end
end GBDiag
