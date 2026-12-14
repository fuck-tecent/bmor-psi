import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Savings
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Moments
import Conjectures.LonelyRunner.SparseElevenBinaryGrid.Wide
import Conjectures.LonelyRunner.ThreeSupportRelationRanks
open Finset
open scoped Classical
noncomputable section
namespace SGrid
variable {p : ℕ} [NeZero p]

def mark (a : Idx → ℕ) (φ : Idx → ℚ) (i : Idx) (l : ZMod p) : ℝ :=
  if Int.fract (((φ i:ℝ)+(l.val:ℝ)*(a i)/p) - (-(50001:ℝ)/1000000)) ≤
      (100002:ℝ)/1000000 then 1 else 0

-- RankThree.contribution with the projected triple moment instead of exact independence.
theorem step (a : Idx → ℕ) (φ : Idx → ℚ)
    (v q : ℤ → ℂ) (hv : ∀ k, v (-k) = star (v k)) (hq : ∀ k, q (-k) = star (q k))
    (vz : v 0 = ((1/10:ℝ):ℂ)) (qz : q 0 = ((1/190:ℝ):ℂ))
    (vb : (∑ k ∈ Finset.Icc (-189 : ℤ) 189, ‖v k‖^3) ≤ 31/4000)
    (sand : ∀ t : ℝ, 0 ≤ poly v t ∧ poly v t ≤ 1 ∧
      |(if Int.fract (t - (-(1:ℝ)/20)) ≤ (19:ℝ)/190 then 1 else 0) - poly v t| ≤ poly q t)
    (color : Idx → Fin 3) (sep : ∀ i j, color i ≠ color j → Sep (a i : ZMod p) (a j))
    (i : Idx) (J : Finset Idx) (hi : i ∉ J) (ha : Set.InjOn color ↑(insert i J)) :
    rate J.card * p ≤ ∑ l : ZMod p, overlap (mark a φ) i J l := by
  let X (j : Idx) (l : ZMod p) := (φ j:ℝ)+(l.val:ℝ)*(a j)/p
  let B (j : Idx) (l : ZMod p) := if Int.fract (X j l - (-(1:ℝ)/20)) ≤ (19:ℝ)/190
    then (1:ℝ) else 0
  let V (j : Idx) (l : ZMod p) := poly v (X j l)
  let Q (j : Idx) (l : ZMod p) := poly q (X j l)
  have sub (j : Idx) (l : ZMod p) (h : B j l = 1) : mark a φ j l = 1 := by
    unfold B at h
    split at h
    · next ht => unfold mark; unfold X at ht; simp only [wide _ ht, ↓reduceIte]
    · exact (zero_ne_one h).elim
  have hm (j : Idx) (l : ZMod p) : B j l = 0 ∨ B j l = 1 := by unfold B; split <;> simp
  have hl (l : ZMod p) : (∑ j ∈ J, (V i l * V j l - Q i l * V j l - Q j l * V i l)) -
      (∑ j ∈ J, ∑ k ∈ J.filter (fun k => j < k), V i l * V j l * V k l) ≤
      overlap (mark a φ) i J l := by
    refine (RankThree.Sandwich.2 11 i J (fun j => B j l) (fun j => V j l)
      (fun j => Q j l) hi (fun j => ⟨hm j l, sand _⟩)).trans ?_
    unfold overlap
    split
    · next h =>
        obtain ⟨h,j,hj,hb⟩ := h
        simp only [sub _ _ h, true_and, show ∃ r ∈ J, mark a φ r l = 1 from ⟨j,hj,sub _ _ hb⟩, ↓reduceIte, le_refl]
    · split <;> norm_num
  have him : i ∈ insert i J := mem_insert_self ..
  have hjm : ∀ j ∈ J, j ∈ insert i J := fun j hj => mem_insert_of_mem hj
  have hd : ∀ j ∈ J, color i ≠ color j :=
    fun j hj e => hi ((ha him (hjm j hj) e).symm ▸ hj)
  refine le_trans ?_ (sum_le_sum (s := univ) (fun l _ => hl l))
  rw [sum_sub_distrib, sum_comm, sum_comm (s := univ) (t := J)]
  unfold rate
  rw [sub_mul]
  refine sub_le_sub (le_of_eq ?_) ?_
  · rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl (fun j hj => ?_)
    dsimp only [V,Q,X]
    rw [sum_sub_distrib, sum_sub_distrib,
      pairReal (sep i j (hd j hj)) _ _ hv hv vz vz,
      pairReal (sep i j (hd j hj)) _ _ hq hv qz vz,
      pairReal (sep j i (hd j hj).symm) _ _ hq hv qz vz]
    ring
  · rw [← RankThree.countPairs, Nat.cast_sum, sum_mul, sum_mul]
    refine sum_le_sum (fun j hj => ?_)
    rw [sum_comm,mul_assoc, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun k hkk => ?_)
    obtain ⟨hk, hjk⟩ := mem_filter.mp hkk
    exact tripleReal (sep i j (hd j hj)) (sep i k (hd k hk))
      (sep j k (fun e => hjk.ne (ha (hjm j hj) (hjm k hk) e))) _ _ _ hv vb
end SGrid
