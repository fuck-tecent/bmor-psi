import Mathlib

namespace RectangleDyadic
open Finset

def layer {I : Type*} (S : Finset I) (w : I → ℕ) (j : ℕ) :=
  S.filter (fun i => 0 < w i ∧ Nat.log 2 (w i) = j)

theorem layer_bounds {I : Type*} {S : Finset I} {w : I → ℕ} {j : ℕ}
    {i : I} (hi : i ∈ layer S w j) :
    i∈S ∧ 2^j ≤ w i ∧ w i < 2*(2^j) := by
  obtain ⟨hm,hp,he⟩ := Finset.mem_filter.mp hi
  have hl := Nat.pow_log_le_self 2 hp.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (w i)
  rw [he] at hl hu
  exact ⟨hm,hl,by simpa [pow_succ,mul_comm] using hu⟩


theorem capture {I : Type*} (S : Finset I) (w f : I → ℕ) (R : ℕ)
    (hw : ∀ i∈S, w i≤R) (hf : ∀ i∈S, w i=0 → f i=0)
    (hpos : 0<∑ i∈S,f i) :
    ∃ j : ℕ, j≤Nat.log 2 R ∧ (layer S w j).Nonempty ∧
      (∑ i∈S,f i) ≤ (Nat.log 2 R+1)*(∑ i∈layer S w j,f i) := by
  let S' := S.filter (fun i => 0<w i)
  let Q := range (Nat.log 2 R+1)
  let g (j : ℕ) := ∑ i∈layer S w j,f i
  have hsub : (∑ i∈S',f i) = ∑ i∈S,f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    apply hf i hi
    by_contra h
    exact hn (Finset.mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero h⟩)
  have hm : ∀ i∈S',Nat.log 2 (w i)∈Q := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hw i (Finset.mem_filter.mp hi).1)))
  have he : (∑ j∈Q,g j) = ∑ i∈S,f i := by
    have hh := Finset.sum_fiberwise_of_maps_to hm f
    have eq (j : ℕ) : S'.filter (fun i => Nat.log 2 (w i)=j) = layer S w j := by
      ext i
      simp [S',layer,and_assoc]
    simpa only [eq,g,hsub] using hh
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Q g
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hsum : (∑ i∈S,f i) ≤ (Nat.log 2 R+1)*g j := by
    rw [←he]
    calc
      _ ≤ ∑ _i ∈ Q,g j := Finset.sum_le_sum hmax
      _ = _ := by simp [Q]
  refine ⟨j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),?_ ,hsum⟩
  by_contra hn
  have he' : layer S w j = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  dsimp [g] at hsum
  rw [he',Finset.sum_empty,mul_zero] at hsum
  exact (not_lt_of_ge hsum) hpos

end RectangleDyadic
