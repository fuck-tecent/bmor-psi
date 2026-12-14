import Conjectures.Goldbach.PcSingleStepSpectralGap.Blocks

open Finset
noncomputable section
namespace CarryGap

variable {H K L A : ℕ} {x y : ℕ → ℝ}

lemma path_bound (hL : 1 ≤ L) (hK : 2*L ≤ K+1) {c : ℝ}
    (hbase : ∑ i ∈ range L, (L:ℝ)*(x i-c)^2 ≤ 4 * total H K x y) (t : ℕ) :
    ∑ i ∈ cap H L t, (L:ℝ)*(x i-c)^2 ≤ loss t * total H K x y := by
  induction t with
  | zero => simp [cap,loss]
  | succ t ih =>
    let s := (cap H L (t+1)).filter fun i => ¬ i < L
    have sprop (i) (hi : i ∈ s) : i ∈ range H ∧ i+L ≤ H ∧ L ≤ i ∧ i-L ∈ cap H L t := by
      simp only [s,cap,mem_filter,mem_range,Nat.add_mul,one_mul] at hi ⊢
      omega
    have inj : Set.InjOn (fun i => i-L) (s : Set ℕ) := by
      intro i hi j hj h
      have ai := sprop i hi
      have aj := sprop j hj
      dsimp at h
      omega
    have sub : s.image (fun i => i-L) ⊆ cap H L t := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (sprop i hi).2.2.2
    have a : ∑ i ∈ s, row H K x y i ≤ total H K x y :=
      subrows (fun i hi => (sprop i hi).1)
    have b : ∑ i ∈ s, row H K x y (i-L) ≤ total H K x y :=
      sum_le_sum_of_injOn (fun i => i-L) inj (sub.trans (filter_subset _ _))
        (fun _ _ => le_rfl) (fun _ _ _ => row_nn ..)
    have d : ∑ i ∈ s, (L:ℝ)*(x (i-L)-c)^2 ≤ loss t * total H K x y :=
      (sum_le_sum_of_injOn (g:=fun i => (L:ℝ)*(x i-c)^2) (fun i => i-L) inj sub
        (fun _ _ => le_rfl) (by intros; positivity)).trans ih
    have e : ∑ i ∈ (cap H L (t+1)).filter (fun i => i < L),
        (L:ℝ)*(x i-c)^2 ≤ 4 * total H K x y :=
      (sum_le_sum_of_subset_of_nonneg
        (fun _ h => mem_range.mpr (mem_filter.mp h).2) (by intros; positivity)).trans hbase
    rw [← sum_filter_add_sum_filter_not _ (fun i => i<L), loss]
    refine (add_le_add e (sum_le_sum (s:=s) (g:=fun i =>
      4*row H K x y i + 4*row H K x y (i-L) + 2*((L:ℝ)*(x (i-L)-c)^2)) ?_)).trans ?_
    · intro i hi
      have h := sprop i hi
      have m := local_rows (x:=x) (y:=y) (i:=i) (j:=i-L) hL hK h.2.1
        (by omega) (by omega) (by omega)
      linarith [mul_le_mul_of_nonneg_left (tri (x i) (x (i-L)) c) (Nat.cast_nonneg (α:=ℝ) L)]
    · simp only [sum_add_distrib,← mul_sum] at a b d ⊢
      linarith

def leftPart (H L : ℕ) := (range H).filter fun i => i+L ≤ H
def rightPart (H L : ℕ) := (range H).filter fun j => L ≤ j+1

lemma reach (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H) (hA : H ≤ A*L)
    (x y : ℕ → ℝ) :
    ∃ c : ℝ, (L:ℝ) * ∑ i ∈ leftPart H L, (x i-c)^2 ≤ loss A * total H K x y := by
  obtain ⟨c,hc⟩ := start hL hK hH x y
  refine ⟨c, ?_⟩
  have he : cap H L A = leftPart H L := by
    ext i
    simp only [cap,leftPart,mem_filter,mem_range]
    omega
  rw [mul_sum,← he]
  exact path_bound hL hK hc A

end CarryGap
