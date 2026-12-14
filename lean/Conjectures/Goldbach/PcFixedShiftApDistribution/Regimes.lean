import Conjectures.Goldbach.PcFixedShiftApDistribution.Uniform

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

def Cases (b e K : ℕ) : Prop :=
  (100 ≤ b ∧ e = 1 ∧ K = 1) ∨
    (101 ≤ b ∧ Odd b ∧ e = 2 ∧ K = 1) ∨
    (4001 ≤ b ∧ Odd b ∧ e = 2 ∧ 2 ≤ K ∧ K ≤ b / 50)

def Caps (b e K l : ℕ) : Prop :=
  (e = 1 ∧ K = 1 → l ≤ 1) ∧
  (101 ≤ b ∧ Odd b ∧ e = 2 ∧ K = 1 → l = 0) ∧
  (4001 ≤ b ∧ e = 2 ∧ 2 ≤ K → l + K ≤ b / 50)

variable {b e K l r : ℕ}

theorem base_large (h : Cases b e K) : 100 ≤ b := by unfold Cases at h; omega

theorem permitted (h : Cases b e K) (hr : r ≤ K) (hl : Caps b e K l) :
    e * (l+r) < b ∧ Allowed b (b-e*(l+r)) := by
  rcases h with ⟨hb,rfl,rfl⟩|⟨hb,ho,rfl,rfl⟩|⟨hb,ho,rfl,hk,_⟩
  · have h1 := hl.1 ⟨rfl,rfl⟩
    exact ⟨by omega,Or.inl ⟨hb,by omega⟩⟩
  · have h1 := hl.2.1 ⟨hb,ho,rfl,rfl⟩
    exact ⟨by omega,Or.inl ⟨by omega,by omega⟩⟩
  · have h1 := hl.2.2 ⟨hb,rfl,hk⟩
    refine ⟨by omega,Or.inr ⟨hb,ho,?_,by omega,by omega⟩⟩
    obtain ⟨k,hk'⟩ := ho
    exact ⟨k-(l+r),by omega⟩

theorem bounds {z : ℤ} (hz : z = 1 ∨ z = -1)
    (h : Cases b e K) (hr : r ≤ K) (hl : Caps b e K l) :
    let a := (b:ℤ) - 1 + z * (↑(e*(l+r) : ℕ):ℤ)
    let lo := Int.toNat (max 0 (a - b + 1))
    let hi := Int.toNat (min ((b:ℤ) - 1) a)
    hi < b ∧ Allowed b (Icc lo hi).card := by
  obtain ⟨hd,ha⟩ := permitted h hr hl
  intro a lo hi
  have he : (Icc lo hi).card = b-e*(l+r) := by
    rw [Nat.card_Icc]
    dsimp only [lo,hi,a]
    rcases hz with rfl|rfl <;> simp only [neg_one_mul,one_mul] <;> omega
  rw [he]
  exact ⟨by dsimp only [hi]; omega,ha⟩

end PCDist
