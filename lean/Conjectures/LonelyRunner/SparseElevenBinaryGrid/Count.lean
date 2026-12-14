import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Single
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Wide

open scoped Classical
open Finset

namespace SGrid

private lemma reindex {h : ℕ} [NeZero h] (f : ZMod h → ℝ) :
    ∑ l, f l = ∑ j ∈ range h, f (j : ZMod h) := by
  apply sum_bij (fun l _ => l.val)
  · intro l _
    exact mem_range.mpr (ZMod.val_lt _)
  · intro x _ y _ he
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun j : ℕ => (j : ZMod h)) he
  · intro j hj
    exact ⟨(j:ZMod h),mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩
  · intro l _
    rw [ZMod.natCast_zmod_val]

theorem countGood {h : ℕ} [NeZero h] (a : Fin 11 → ℕ) (φ : Fin 11 → ℚ)
    (hh : 0<h) (ha : ∀ i, 150000 < h/Nat.gcd h (a i)) (B : Fin 11 → ZMod h → ℝ)
    (hb : ∀ i l, B i l = if Int.fract (((φ i:ℝ)+(l.val:ℝ)*(a i)/h) - (-(50001:ℝ)/1000000))
      ≤ (100002:ℝ)/1000000 then 1 else 0)
    (hs : (401:ℝ)/4000*h ≤ (∑ i, ∑ l, B i l) -
      ∑ l, (if ∃ i ∈ Finset.univ, B i l=1 then (1:ℝ) else 0)) :
    let x : Fin 11 → ℕ → ℚ := fun i j =>
      Int.fract (φ i + (j : ℚ) * (a i : ℚ) / (h : ℚ))
    h < 125000 * ((Finset.range h).filter (fun j =>
      ∀ i : Fin 11, (50001 : ℚ) / 1000000 < x i j ∧
        x i j < (949999 : ℚ) / 1000000)).card := by
  intro x
  let U := ((100002:ℝ)/1000000 + 1/150000)*(h:ℝ)
  have bound (i : Fin 11) : ∑ l, B i l ≤ U := by
    rw [reindex]
    refine le_trans ?_ (generic hh (ha i) ((φ i:ℝ) - (-(50001:ℝ)/1000000))
      (100002/1000000) (by norm_num)).le
    apply sum_le_sum
    intro j hj
    rw [hb,ZMod.val_natCast_of_lt (mem_range.mp hj),add_sub_right_comm]
  have su : (∑ i, ∑ l, B i l) ≤ 11*U := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using
      (sum_le_sum (s := (univ:Finset (Fin 11))) (fun i _ => bound i))
  let C (l : ZMod h) := if ∃ i ∈ Finset.univ, B i l=1 then (1:ℝ) else 0
  let P (j : ℕ) := ∀ i : Fin 11, (50001:ℚ)/1000000 < x i j ∧ x i j < (949999:ℚ)/1000000
  have pt (j : ℕ) (hj : j ∈ range h) :
      (1:ℝ) ≤ C j + (if P j then (1:ℝ) else 0) := by
    unfold C
    split
    · split <;> norm_num
    · rename_i no
      have ok : P j := by
        intro i
        have hn : B i j ≠ 1 := fun e => no ⟨i,mem_univ _,e⟩
        rw [hb,ZMod.val_natCast_of_lt (mem_range.mp hj)] at hn
        have hg := good ((φ i:ℝ) + (j:ℝ)*(a i)/h)
          (fun he => hn (ite_eq_left he))
        have z : ((x i j):ℝ) = Int.fract ((φ i:ℝ) + (j:ℝ)*(a i)/h) := by
          unfold x
          rw [Rat.cast_fract]
          push_cast
          rfl
        rw [← z] at hg
        constructor
        · apply (Rat.cast_lt (K:=ℝ)).mp
          push_cast
          exact hg.1
        · apply (Rat.cast_lt (K:=ℝ)).mp
          push_cast
          exact hg.2
      rw [ite_eq_left ok,zero_add]
  have cs : (∑ j ∈ range h, if P j then (1:ℝ) else 0) =
      (((range h).filter P).card : ℝ) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have hsum := sum_le_sum pt
  rw [sum_add_distrib,← reindex C,cs,sum_const,card_range,nsmul_eq_mul,mul_one] at hsum
  change (401:ℝ)/4000*h ≤ (∑ i, ∑ l, B i l) - ∑ l, C l at hs
  change h < 125000 * ((range h).filter P).card
  have hp : (0:ℝ)<h := by exact_mod_cast hh
  have res : (h:ℝ) < 125000 * (((range h).filter P).card : ℝ) := by
    unfold U at su
    linarith only [hp,su,hs,hsum]
  exact_mod_cast res

end SGrid
