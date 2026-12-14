import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.BooleanCells
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.TruncatedMinorant
import Mathlib.Data.Fintype.Powerset

namespace RadicalSieve.Mesh
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ}

def face (m k : ℕ) : Finset (Fin m) := univ.filter fun i => k.testBit i

theorem mem_face {i : Fin m} {k : ℕ} : i ∈ face m k ↔ k.testBit i = true := by
  simp [face]

theorem face_card (m k : ℕ) : nbits m k = (face m k).card := by
  rw [nbits,addN_spec,face,← sum_filter]
  simp

theorem face_zero (m : ℕ) : face m 0 = ∅ := by ext i;simp [mem_face]

theorem face_one (i : Fin m) : face m (2^i.val) = {i} := by
  ext j
  simp [mem_face,Nat.testBit_two_pow,eq_comm,Fin.val_inj]

theorem face_univ (m : ℕ) : face m (fullMask m) = univ := by
  ext i
  simp [mem_face,fullMask,i.isLt]

theorem face_compl (m k : ℕ) :
    face m (fullMask m ^^^ k) = univ \ face m k := by
  ext i
  simp [mem_face,Nat.testBit_xor,fullMask,i.isLt]

theorem face_sub {k j : ℕ} (hk : k<2^m) :
    (k &&& j = k) ↔ face m k ⊆ face m j := by
  constructor
  · intro h i hi
    have he := congrArg (fun u => Nat.testBit u i) h
    simp only [Nat.testBit_and,mem_face.mp hi,Bool.true_and] at he
    exact mem_face.mpr he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i<m
    · cases e : k.testBit i
      · rfl
      · have hj : j.testBit i = true :=
          mem_face.mp (h (mem_face.mpr (show k.testBit (⟨i,hi⟩:Fin m) = true from e)))
        simp [hj]
    · rw [Nat.testBit_eq_false_of_lt (hk.trans_le (Nat.pow_le_pow_right (by decide)
        (le_of_not_gt hi)))]
      rfl

def faceEquiv (m : ℕ) : Fin (2^m) ≃ Finset (Fin m) := by
  refine Equiv.ofBijective (fun k => face m k) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro i j e
  have a := (face_sub (j:=j.val) i.isLt).mpr (le_of_eq e)
  have b := (face_sub (j:=i.val) j.isLt).mpr (le_of_eq e.symm)
  exact Fin.ext (a.symm.trans ((Nat.and_comm ..).trans b))

theorem sum_faces (g : Finset (Fin m) → ℝ) :
    ∑ k : Fin (2^m), g (face m k) = ∑ T : Finset (Fin m), g T :=
  Equiv.sum_comp (faceEquiv m) g

theorem powerset_sum (A : Finset (Fin m)) (g : Finset (Fin m) → ℝ) :
    ∑ T ∈ A.powerset, g T = ∑ T : Finset (Fin m), if T ⊆ A then g T else 0 := by
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

end
end RadicalSieve.Mesh
