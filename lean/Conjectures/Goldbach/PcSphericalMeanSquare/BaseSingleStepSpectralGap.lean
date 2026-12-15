import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

-- We use two copies of a chain. In the second copy the order is reversed.
-- A row i meets precisely the columns j between i and i + K.
variable {H K L A : ℕ} {x y : ℕ → ℝ}

def cost (K : ℕ) (x y : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ j ∧ j ≤ i + K then (x i - y j)^2 else 0

def row (H K : ℕ) (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range H, cost K x y i j

def total (H K : ℕ) (x y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range H, row H K x y i

lemma cost_nn (K : ℕ) (x y : ℕ → ℝ) (i j : ℕ) : 0 ≤ cost K x y i j := by
  unfold cost
  split <;> positivity

lemma row_nn (H K : ℕ) (x y : ℕ → ℝ) (i : ℕ) : 0 ≤ row H K x y i :=
  sum_nonneg fun _ _ => cost_nn _ _ _ _ _

lemma total_nn (H K : ℕ) (x y : ℕ → ℝ) : 0 ≤ total H K x y :=
  sum_nonneg fun _ _ => row_nn _ _ _ _ _

lemma tri (x y z : ℝ) : (x-z)^2 ≤ 2*(x-y)^2 + 2*(y-z)^2 := by
  nlinarith [sq_nonneg (x-2*y+z)]

lemma subrows {s : Finset ℕ} (h : s ⊆ range H) :
    ∑ i ∈ s, row H K x y i ≤ total H K x y :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => row_nn _ _ _ _ _

lemma local_rows (hL : 1 ≤ L) (hK : 2*L ≤ K+1)
    {i j : ℕ} (hi : i+L ≤ H) (hj : j+L ≤ H) (hij : i ≤ j+L) (hji : j ≤ i+L) :
    (L:ℝ)*(x i-x j)^2 ≤ 2 * row H K x y i + 2 * row H K x y j := by
  let s := Ico (max i j) (max i j + L)
  have hs : s ⊆ range H := by
    intro a ha
    obtain ⟨_,hu⟩ := mem_Ico.mp ha
    exact mem_range.mpr (by omega)
  have hc : s.card = L := by simp [s]
  calc
    _ = ∑ _a ∈ s, (x i-x j)^2 := by rw [sum_const,hc,nsmul_eq_mul]
    _ ≤ ∑ a ∈ s, (2*cost K x y i a + 2*cost K x y j a) := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hl,hu⟩ := mem_Ico.mp ha
      rw [cost, cost, if_pos (by omega), if_pos (by omega), ← neg_sq (x j-y a), neg_sub]
      exact tri _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cost_nn ..)) (by norm_num))
        (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => cost_nn ..)) (by norm_num))

def cap (H L t : ℕ) := (range H).filter fun i => i+L ≤ H ∧ i < t*L

def loss : ℕ → ℝ
  | 0 => 0
  | t+1 => 12 + 2 * loss t

lemma loss_nn (t : ℕ) : 0 ≤ loss t := by
  induction t with
  | zero => simp [loss]
  | succ t ih => rw [loss]; positivity

lemma start (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H) (x y : ℕ → ℝ) :
    ∃ c : ℝ, ∑ i ∈ range L, (L:ℝ)*(x i-c)^2 ≤ 4 * total H K x y := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image (range L) (row H K x y)
    ⟨0,mem_range.mpr hL⟩
  have hj' := mem_range.mp hj
  refine ⟨x j, ?_⟩
  calc
    _ ≤ ∑ i ∈ range L, 4 * row H K x y i := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact (local_rows (x:=x) (y:=y) (i:=i) (j:=j) hL hK
        (show i+L ≤ H by omega) (by omega) (by omega) (by omega)).trans (by linarith [hmin i hi])
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (subrows (range_mono (by omega))) (by norm_num)

end CarryGap
end
end SphMS

namespace SphMS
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
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

variable {H K L A : ℕ} {x y : ℕ → ℝ}

def col (H K : ℕ) (x y : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range H, cost K x y i j

lemma single_col (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H)
    {j : ℕ} (hj : j ∈ rightPart H L) (x y : ℕ → ℝ) (c : ℝ) :
    (L:ℝ)*(y j-c)^2 ≤ 2*col H K x y j + 2*∑ i ∈ leftPart H L, (x i-c)^2 := by
  obtain ⟨hj1,hj2⟩ := mem_filter.mp hj
  have hj3 := mem_range.mp hj1
  let m := min (j+1) (H+1-L)
  let s := Ico (m-L) m
  have hc : s.card = L := by rw [Nat.card_Ico]; unfold m; omega
  have hs : s ⊆ leftPart H L := by
    intro i hi
    simp only [s,m,mem_Ico] at hi
    simp only [leftPart,mem_filter,mem_range]
    omega
  calc
    _ = ∑ _i ∈ s, (y j-c)^2 := by rw [sum_const,hc,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, (2*cost K x y i j + 2*(x i-c)^2) := by
      apply sum_le_sum
      intro i hi
      simp only [s,m,mem_Ico] at hi
      rw [cost,ite_eq_left (by omega),← neg_sq (x i-y j),neg_sub]
      exact tri _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (hs.trans (filter_subset _ _))
          (fun _ _ _ => cost_nn ..)) (by norm_num))
        (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)) (by norm_num))

def pathLoss (A : ℕ) : ℝ := loss A + (2 + 2*A*loss A)

lemma pathLoss_nn (A : ℕ) : 0 ≤ pathLoss A := by
  unfold pathLoss
  have := loss_nn A
  positivity

lemma cores (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H) (hA : H ≤ A*L)
    (x y : ℕ → ℝ) :
    ∃ c : ℝ, (L:ℝ) * ((∑ i ∈ leftPart H L, (x i-c)^2) +
      ∑ j ∈ rightPart H L, (y j-c)^2) ≤ pathLoss A * total H K x y := by
  obtain ⟨c,hc⟩ := reach hL hK hH hA x y
  refine ⟨c,?_⟩
  have ht : ∑ j ∈ rightPart H L, col H K x y j ≤ total H K x y := by
    unfold total row
    rw [sum_comm]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sum_nonneg (fun _ _ => cost_nn ..))
  have hsize : ((rightPart H L).card:ℝ) ≤ (A:ℝ)*L := by
    exact_mod_cast ((card_filter_le (range H) (fun j => L ≤ j+1)).trans
      ((card_range H).le.trans hA))
  have hs := sum_le_sum (s:=rightPart H L) (fun j hj => single_col hL hK hH hj x y c)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul] at hs
  have hv := mul_le_mul_of_nonneg_right hsize (show 0 ≤ 2*∑ i ∈ leftPart H L, (x i-c)^2 by
    positivity)
  unfold pathLoss
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) A)]

end CarryGap
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

variable {H K L A : ℕ} {x y w : ℕ → ℝ}

def draw (H K : ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range H, ∑ r ∈ range (K+1), if i+r < H then w r * f i (i+r) else 0

def coreSum (H L : ℕ) (x y : ℕ → ℝ) (c : ℝ) : ℝ :=
  (∑ i ∈ leftPart H L, (x i-c)^2) + ∑ j ∈ rightPart H L, (y j-c)^2

lemma shifted (hH : 2*L ≤ H) (r : ℕ) (x y : ℕ → ℝ) (c : ℝ) :
    ∑ i ∈ (range H).filter (fun i => i+r < H), (x i-c)^2 ≤
    2 * coreSum H L x y c +
    2 * ∑ i ∈ (range H).filter (fun i => i+r < H), (x i-y (i+r))^2 := by
  let s := (range H).filter fun i => i+r < H
  let a := s.filter fun i => i+L ≤ H
  let b := s.filter fun i => ¬ i+L ≤ H
  have ha : a ⊆ leftPart H L := by
    intro i hi
    simp only [a,s,mem_filter,leftPart] at hi ⊢
    exact ⟨hi.1.1, hi.2⟩
  have h₁ : ∑ i ∈ a, (x i-c)^2 ≤ ∑ i ∈ leftPart H L, (x i-c)^2 :=
    sum_le_sum_of_subset_of_nonneg ha (by intros;positivity)
  have h₂ : ∑ i ∈ b, (y (i+r)-c)^2 ≤ ∑ j ∈ rightPart H L, (y j-c)^2 := by
    apply sum_le_sum_of_injOn (fun i => i+r)
    · intro i _ j _ hij
      exact Nat.add_right_cancel hij
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      simp only [b,s,rightPart,mem_filter,mem_range] at hi ⊢
      omega
    · exact fun _ _ => le_rfl
    · intros;positivity
  have h₃ : ∑ i ∈ b, (x i-y (i+r))^2 ≤ ∑ i ∈ s, (x i-y (i+r))^2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;positivity)
  have ht := sum_le_sum (s:=b) (fun i _ => tri (x i) (y (i+r)) c)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  change ∑ i ∈ s, _ ≤ _
  rw [← sum_filter_add_sum_filter_not s (fun i => i+L ≤ H)]
  change (∑ i ∈ a, (x i-c)^2) + (∑ i ∈ b, (x i-c)^2) ≤
    2 * coreSum H L x y c + 2 * ∑ i ∈ s, (x i-y (i+r))^2
  unfold coreSum
  linarith [show 0 ≤ ∑ i ∈ leftPart H L, (x i-c)^2 by positivity]

lemma shift_weight (hH : 2*L ≤ H) (hw : ∀ r ≤ K, 0 ≤ w r)
    (x y : ℕ → ℝ) (c : ℝ) :
    draw H K w (fun i _ => (x i-c)^2) ≤
    2*(∑ r ∈ range (K+1), w r)*coreSum H L x y c +
    2*draw H K w (fun i j => (x i-y j)^2) := by
  unfold draw
  rw [sum_comm, sum_comm (s:=range H) (t:=range (K+1)),mul_sum,sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  have hr' := mem_range.mp hr
  rw [← sum_filter,← sum_filter,← mul_sum,← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (shifted hH r x y c) (hw r (by omega))]

lemma weighted_floor {a : ℝ} (hw : ∀ r ≤ K, a ≤ w r) (x y : ℕ → ℝ) (H : ℕ) :
    a * total H K x y ≤ draw H K w (fun i j => (x i-y j)^2) := by
  unfold total row cost draw
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,← sum_filter,mul_sum]
  let s := (range H).filter fun j => i ≤ j ∧ j ≤ i+K
  have he : ∑ j ∈ s, a*(x i-y j)^2 =
      ∑ r ∈ (range (K+1)).filter (fun r => i+r < H), a*(x i-y (i+r))^2 := by
    apply sum_bij' (fun j _ => j-i) (fun r _ => i+r)
    · intro j hj
      simp only [s,mem_filter,mem_range] at hj ⊢
      omega
    · intro r hr
      simp only [s,mem_filter,mem_range] at hr ⊢
      omega
    · intro j hj
      simp only [s,mem_filter,mem_range] at hj
      omega
    · intro r _; omega
    · intro j hj
      simp only [s,mem_filter,mem_range] at hj
      rw [show i+(j-i)=j by omega]
  refine he.le.trans (sum_le_sum ?_)
  intro r hr
  exact mul_le_mul_of_nonneg_right (hw r (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1)))
    (sq_nonneg _)

end CarryGap
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

variable {H K L A : ℕ} {x y w : ℕ → ℝ} {p a : ℝ}

def price (A : ℕ) : ℝ := 2*(16*A*pathLoss A) + 2

lemma price_pos (A : ℕ) : 0 < price A := by
  have := pathLoss_nn A
  unfold price
  positivity

lemma draw_nn (hw : ∀ r ≤ K, 0 ≤ w r) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, 0 ≤ f i j) (H : ℕ) : 0 ≤ draw H K w f := by
  unfold draw
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro r hr
  split
  · exact mul_nonneg (hw r (Nat.le_of_lt_succ (mem_range.mp hr))) (hf ..)
  · exact le_rfl

lemma center (hw : ∀ r ≤ K, 0 ≤ w r) (hz : draw H K w (fun i _ => x i) = 0) (c : ℝ) :
    draw H K w (fun i _ => x i ^ 2) ≤ draw H K w (fun i _ => (x i-c)^2) := by
  have h : draw H K w (fun i _ => x i ^ 2) - 2*c*draw H K w (fun i _ => x i) ≤
      draw H K w (fun i _ => (x i-c)^2) := by
    unfold draw
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro r hr
    split
    · linarith [mul_nonneg (hw r (Nat.le_of_lt_succ (mem_range.mp hr))) (sq_nonneg c)]
    · simp
  rwa [hz,mul_zero,sub_zero] at h

lemma variance (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 ≤ a) (hw : ∀ r ≤ K, a ≤ w r)
    (hW : p*(∑ r ∈ range (K+1), w r) ≤ 16*A*L*a)
    (hL : 1 ≤ L) (hK : 2*L ≤ K+1) (hH : 2*L ≤ H) (hA : H ≤ A*L)
    (hz : draw H K w (fun i _ => x i) = 0) (y : ℕ → ℝ) :
    p * draw H K w (fun i _ => x i ^ 2) ≤ price A *
      draw H K w (fun i j => (x i-y j)^2) := by
  have hw' (r) (hr : r ≤ K) := ha.trans (hw r hr)
  obtain ⟨c,hc⟩ := cores hL hK hH hA x y
  change (L:ℝ)*coreSum H L x y c ≤ _ at hc
  have hn : 0 ≤ coreSum H L x y c := by unfold coreSum; positivity
  let D := draw H K w (fun i j => (x i-y j)^2)
  have hd : 0 ≤ D := draw_nn hw' _ (fun _ _ => sq_nonneg _) H
  have hl := pathLoss_nn A
  have main : p*(∑ r ∈ range (K+1), w r)*coreSum H L x y c ≤ 16*A*pathLoss A*D := calc
    _ ≤ 16*A*L*a*coreSum H L x y c := mul_le_mul_of_nonneg_right hW hn
    _ = (16*A*a)*((L:ℝ)*coreSum H L x y c) := by ring
    _ ≤ (16*A*a)*(pathLoss A*total H K x y) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = (16*A*pathLoss A)*(a*total H K x y) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_floor hw x y H) (by positivity)
  refine (mul_le_mul_of_nonneg_left ((center hw' hz c).trans
    (shift_weight hH hw' x y c)) hp.le).trans ?_
  unfold price
  change p*(2*_ * coreSum H L x y c + 2*D) ≤ _*D
  linarith [mul_le_mul_of_nonneg_right hp' hd]

lemma singleton (hw : ∀ r ≤ K, 0 ≤ w r) (hz : draw H K w (fun i _ => x i) = 0)
    (hH : H ≤ 1) (p : ℝ) (A : ℕ) (y : ℕ → ℝ) :
    p * draw H K w (fun i _ => x i ^ 2) ≤ price A *
      draw H K w (fun i j => (x i-y j)^2) := by
  have he : draw H K w (fun i _ => (x i-x 0)^2) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    simp [show i=0 by omega]
  have hzero := le_antisymm ((center hw hz (x 0)).trans he.le)
    (draw_nn hw _ (fun _ _ => sq_nonneg _) H)
  rw [hzero,mul_zero]
  exact mul_nonneg (price_pos A).le (draw_nn hw _ (fun _ _ => sq_nonneg _) H)

end CarryGap
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

abbrev Pt := ℕ × ℕ

structure Params where
  cutoff : ℕ
  b : ℕ
  d : ℕ
  K : ℕ
  l : ℕ
  r₀ : ℕ
  p : ℝ
  hb : 100 ≤ b
  hd : d = 1 ∨ d = 2
  hk : 1 ≤ K
  hr : r₀ ≤ K
  hp : 0 < p
  hq : p ≤ 3 / 4
  small : 2 * (d * (l + K)) ≤ b

namespace Params
variable (s : Params)

def m (r : ℕ) := s.b - s.d * (s.l + r)
def prob (r : ℕ) : ℝ := if r = s.r₀ then 1-s.p else s.p / s.K
def w (r : ℕ) := s.prob r / ((s.m r : ℝ)^2)
def lo := s.p / (4 * (s.K:ℝ) * (s.b:ℝ)^2)
def sqr (r : ℕ) := range (s.m r) ×ˢ range (s.m r)
def ok (r : ℕ) (z : Pt) : Prop := z.1 < s.m r ∧ z.2 < s.m r
instance decOk (r : ℕ) (z : Pt) : Decidable (s.ok r z) :=
  inferInstanceAs (Decidable (_ < _ ∧ _ < _))
def flip (r : ℕ) (z : Pt) : Pt := (s.m r - 1 - z.1, s.m r - 1 - z.2)
def mass (z : Pt) : ℝ := ∑ r ∈ range (s.K+1), if s.ok r z then s.w r else 0
def trans (G : Pt → ℝ) (z : Pt) : ℝ :=
  if s.mass z = 0 then 0 else (s.mass z)⁻¹ * ∑ r ∈ range (s.K+1),
    if s.ok r z then s.w r * G (s.flip r z) else 0

lemma m_mono (r : ℕ) : s.m r ≤ s.m 0 :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left s.d (by omega : s.l+0 ≤ s.l+r)) _
lemma m_le (r : ℕ) : s.m r ≤ s.b := Nat.sub_le ..
lemma half {r : ℕ} (hr : r ≤ s.K) : s.b ≤ 2*s.m r := by
  have := Nat.mul_le_mul_left s.d (show s.l+r ≤ s.l+s.K by omega)
  have := s.small
  unfold m
  omega
lemma m_pos {r : ℕ} (hr : r ≤ s.K) : 0 < (s.m r:ℝ) := by
  have := s.half hr
  have := s.hb
  exact_mod_cast (show 0 < s.m r by omega)
lemma rel {r : ℕ} (hr : r ≤ s.K) : s.m r + s.d*r = s.m 0 := by
  have h := Nat.mul_le_mul_left s.d (show s.l+r ≤ s.l+s.K by omega)
  have ha := s.small
  unfold m
  rw [Nat.mul_add] at h
  rw [Nat.add_zero, Nat.mul_add]
  omega

lemma kpos : 0 < (s.K:ℝ) := by exact_mod_cast s.hk
lemma bpos : 0 < (s.b:ℝ) := by
  have := s.hb
  exact_mod_cast (show 0<s.b by omega)
lemma lo_pos : 0 < s.lo := by
  have := s.hp
  have := s.kpos
  have := s.bpos
  unfold lo
  positivity

lemma prob_floor (r : ℕ) : s.p / (4 * (s.K:ℝ)) ≤ s.prob r := by
  have hk : (1:ℝ) ≤ s.K := by exact_mod_cast s.hk
  have := s.kpos
  have := s.hp
  unfold prob
  split
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [s.hq,mul_nonneg (sub_nonneg.mpr (show s.p ≤ 1 by linarith [s.hq]))
      (sub_nonneg.mpr hk)]
  · exact div_le_div_of_nonneg_left s.hp.le s.kpos (by linarith)

lemma prob_nn (r : ℕ) : 0 ≤ s.prob r :=
  (div_nonneg s.hp.le (mul_nonneg (by norm_num) s.kpos.le)).trans (s.prob_floor r)

lemma w_floor (r : ℕ) (hr : r ≤ s.K) : s.lo ≤ s.w r := by
  unfold lo w
  rw [← div_div]
  have := s.m_pos hr
  exact div_le_div₀ (s.prob_nn r) (s.prob_floor r) (by positivity)
    (by gcongr;exact s.m_le _)

lemma w_nn (r : ℕ) : 0 ≤ s.w r := div_nonneg (s.prob_nn r) (sq_nonneg _)

lemma mem_sqr (z : Pt) (r : ℕ) : z ∈ s.sqr r ↔ s.ok r z := by
  simp only [sqr,mem_product,mem_range,ok]

end Params
end CarryGap
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

namespace Params
variable (s : Params)

lemma prob_sum : ∑ r ∈ range (s.K+1), s.prob r = 1 := by
  have hr : s.r₀ ∈ range (s.K+1) := mem_range.mpr (Nat.lt_succ_of_le s.hr)
  have h (r : ℕ) : s.prob r = s.p / s.K +
      (if r = s.r₀ then 1-s.p-s.p / s.K else 0) := by
    unfold prob
    split <;> ring
  simp only [h,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,sum_ite_eq',hr,
    ite_true,Nat.cast_add,Nat.cast_one]
  have := s.kpos
  field_simp
  ring

lemma w_sum : (∑ r ∈ range (s.K+1), s.w r) * (s.b:ℝ)^2 ≤ 4 := by
  calc
    _ ≤ ∑ r ∈ range (s.K+1), 4 * s.prob r := by
      rw [sum_mul]
      apply sum_le_sum
      intro r hr
      have h := Nat.le_of_lt_succ (mem_range.mp hr)
      have u : (s.b:ℝ) ≤ 2*(s.m r:ℝ) := by exact_mod_cast s.half h
      have g : (s.b:ℝ)^2 ≤ 4*(s.m r:ℝ)^2 := by
        nlinarith [s.bpos]
      unfold w
      rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos (s.m_pos h) 2)]
      linarith [mul_le_mul_of_nonneg_left g (s.prob_nn r)]
    _ = _ := by rw [← mul_sum,s.prob_sum,mul_one]

lemma w_scaled {A L : ℕ} (h : s.K ≤ A*L) :
    s.p*(∑ r ∈ range (s.K+1), s.w r) ≤ 16*A*L*s.lo := by
  have hb := s.bpos
  have hk := s.kpos
  have hp := s.hp
  unfold lo
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ht : (s.K:ℝ) ≤ (A:ℝ)*L := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_left s.w_sum (show 0 ≤ 4*s.p*s.K by positivity),
    mul_le_mul_of_nonneg_left ht hp.le]

lemma mass_nn (z : Pt) : 0 ≤ s.mass z := by
  apply sum_nonneg
  intro r _
  split
  · exact s.w_nn r
  · exact le_rfl

lemma mass_pos {z : Pt} (hz : z ∈ s.sqr 0) : 0 < s.mass z := by
  apply sum_pos'
  · intro r _
    split
    · exact s.w_nn r
    · exact le_rfl
  · refine ⟨0, mem_range.mpr (by omega),?_⟩
    rw [ite_eq_left ((s.mem_sqr z 0).mp hz)]
    exact s.lo_pos.trans_le (s.w_floor _ (Nat.zero_le _))

lemma mass_sum : ∑ z ∈ s.sqr 0, s.mass z = 1 := by
  unfold mass
  rw [sum_comm,← s.prob_sum]
  apply sum_congr rfl
  intro r hr
  have hs : (s.sqr 0).filter (s.ok r) = s.sqr r := by
    ext z
    simp only [mem_filter,s.mem_sqr,ok]
    have := s.m_mono r
    omega
  have hc : (s.sqr r).card = s.m r * s.m r := by simp [sqr]
  rw [← sum_filter,hs,sum_const,hc,nsmul_eq_mul,Nat.cast_mul,← sq,w]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (s.m_pos (Nat.le_of_lt_succ (mem_range.mp hr))).ne')

end Params
end CarryGap
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

namespace Params
variable (s : Params)

def idx (z : Pt) := min z.1 z.2 / s.d
def base (z : Pt) : Pt := (z.1 - s.d * s.idx z, z.2 - s.d * s.idx z)
def pt (z : Pt) (i : ℕ) : Pt := ((s.base z).1 + s.d*i, (s.base z).2 + s.d*i)
def len (z : Pt) := (s.m 0 - 1 - max (s.base z).1 (s.base z).2) / s.d + 1
def chain (z : Pt) : Finset Pt := (s.sqr 0).filter fun u =>
  (u.1:ℤ) - u.2 = (z.1:ℤ) - z.2 ∧ Nat.mod u.1 s.d = Nat.mod z.1 s.d

lemma idx_pt (z : Pt) (i : ℕ) : s.idx (s.pt z i) = i := by
  unfold pt base idx
  rcases s.hd with h|h <;> simp only [h,one_mul,Nat.div_one] <;> omega

lemma pt_idx (z : Pt) : s.pt z (s.idx z) = z := by
  unfold pt base idx
  apply Prod.ext <;> rcases s.hd with h|h <;> simp only [h,one_mul,Nat.div_one] <;> omega

lemma mem_chain (z u : Pt) : u ∈ s.chain z ↔ u ∈ s.sqr 0 ∧ s.base u = s.base z := by
  simp only [chain,mem_filter,base,idx,Prod.mk.injEq,
    show Nat.mod = (fun a b : ℕ => a % b) from rfl]
  apply and_congr_right
  intro _
  have hu := Nat.mod_add_div u.1 s.d
  have hz := Nat.mod_add_div z.1 s.d
  have hu' := Nat.mod_add_div u.2 s.d
  have hz' := Nat.mod_add_div z.2 s.d
  rcases s.hd with h|h <;> simp only [h,Nat.div_one,one_mul,Nat.mod_one] at * <;>
    rcases le_total u.1 u.2 with a|a <;> rcases le_total z.1 z.2 with b|b <;>
    simp only [min_eq_left a,min_eq_right a,min_eq_left b,min_eq_right b] <;> constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> omega

lemma base_pt (z : Pt) (i : ℕ) : s.base (s.pt z i) = s.base z := by
  rw [base,s.idx_pt]
  simp [pt]

lemma len_le {z : Pt} (hz : z ∈ s.sqr 0) : s.len z ≤ s.b := by
  have h := (s.mem_sqr z 0).mp hz
  have := s.m_le 0
  unfold ok at h
  unfold len
  exact (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans (by omega)

lemma pt_ok {z : Pt} (hz : z ∈ s.sqr 0) {r : ℕ} (hr : r ≤ s.K) (i : ℕ) :
    s.ok r (s.pt z i) ↔ i+r < s.len z := by
  have h := (s.mem_sqr z 0).mp hz
  have hb : max (s.base z).1 (s.base z).2 < s.m 0 := by
    unfold ok at h
    unfold base
    simp only
    omega
  have he := s.rel hr
  unfold ok pt len
  rcases s.hd with hd|hd <;> simp only [hd,one_mul,Nat.div_one] at he ⊢ <;> omega

lemma chain_sum {z : Pt} (hz : z ∈ s.sqr 0) (f : Pt → ℝ) :
    ∑ u ∈ s.chain z, f u = ∑ i ∈ range (s.len z), f (s.pt z i) := by
  symm
  apply sum_bij' (fun i _ => s.pt z i) (fun u _ => s.idx u)
  · intro i hi
    rw [s.mem_chain,s.mem_sqr,s.pt_ok hz (Nat.zero_le _)]
    exact ⟨mem_range.mp hi,s.base_pt z i⟩
  · intro u hu
    obtain ⟨h,he⟩ := (s.mem_chain z u).mp hu
    have eq : s.pt z (s.idx u) = u := by
      unfold pt
      rw [← he]
      exact s.pt_idx u
    rw [mem_range,← Nat.add_zero (s.idx u),← s.pt_ok hz (Nat.zero_le _),eq]
    exact (s.mem_sqr _ _).mp h
  · exact fun i _ => s.idx_pt z i
  · intro u hu
    have he := ((s.mem_chain z u).mp hu).2
    unfold pt
    rw [← he]
    exact s.pt_idx u
  · exact fun _ _ => rfl

lemma chain_card {z : Pt} (hz : z ∈ s.sqr 0) : (s.chain z).card = s.len z := by
  have h := s.chain_sum hz (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at h
  exact_mod_cast h

lemma flip_index (z : Pt) {r : ℕ} (hr : r ≤ s.K) (i : ℕ) :
    s.flip r (s.pt z i) = s.flip 0 (s.pt z (i+r)) := by
  have he := s.rel hr
  apply Prod.ext <;> simp only [flip,pt,Nat.mul_add] <;> omega

end Params
end CarryGap
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

namespace Params
variable (s : Params)

def err (G F : Pt → ℝ) (z : Pt) : ℝ :=
  ∑ r ∈ range (s.K+1), if s.ok r z then s.w r * (G z - F (s.flip r z))^2 else 0

lemma err_nn (G F : Pt → ℝ) (z : Pt) : 0 ≤ s.err G F z := by
  apply sum_nonneg
  intro r _
  split
  · exact mul_nonneg (s.w_nn _) (sq_nonneg _)
  · exact le_rfl

lemma draw_val {z : Pt} (hz : z ∈ s.sqr 0) (G : Pt → ℝ) :
    ∑ u ∈ s.chain z, s.mass u * G u =
      draw (s.len z) s.K s.w (fun i _ => G (s.pt z i)) := by
  rw [s.chain_sum hz]
  apply sum_congr rfl
  intro i _
  unfold mass
  rw [sum_mul]
  apply sum_congr rfl
  intro r hr
  simp only [s.pt_ok hz (Nat.le_of_lt_succ (mem_range.mp hr)),ite_mul,zero_mul]

lemma draw_err {z : Pt} (hz : z ∈ s.sqr 0) (G F : Pt → ℝ) :
    ∑ u ∈ s.chain z, s.err G F u =
      draw (s.len z) s.K s.w
        (fun i j => (G (s.pt z i) - F (s.flip 0 (s.pt z j)))^2) := by
  rw [s.chain_sum hz]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro r hr
  have h := Nat.le_of_lt_succ (mem_range.mp hr)
  simp only [s.pt_ok hz h, s.flip_index z h i]

lemma on_chain {z : Pt} (hz : z ∈ s.sqr 0) (G F : Pt → ℝ) {A : ℕ}
    (hzero : ∑ u ∈ s.chain z, s.mass u * G u = 0)
    (hs : (∀ u ∈ s.chain z, G u = 0) ∨
      (∃ L : ℕ, 1 ≤ L ∧ 2*L ≤ s.K+1 ∧ 2*L ≤ s.len z ∧ s.len z ≤ A*L ∧ s.K ≤ A*L) ∨
      s.len z ≤ 1) :
    s.p * (∑ u ∈ s.chain z, s.mass u * (G u)^2) ≤
      price A * ∑ u ∈ s.chain z, s.err G F u := by
  rcases hs with he|hs
  · rw [sum_eq_zero (fun i hi => show s.mass i * (G i)^2 = 0 by rw [he i hi];ring),mul_zero]
    exact mul_nonneg (price_pos A).le (sum_nonneg (fun _ _ => s.err_nn ..))
  rw [s.draw_val hz] at hzero
  rw [s.draw_val hz (fun u => (G u)^2),s.draw_err hz]
  let y := fun j => F (s.flip 0 (s.pt z j))
  rcases hs with ⟨L,hl,hk,hh,ha,hk'⟩|hh
  · exact variance s.hp (by linarith [s.hq]) s.lo_pos.le s.w_floor (s.w_scaled hk')
      hl hk hh ha hzero y
  · exact CarryGap.singleton (fun r _ => s.w_nn r) hzero hh s.p A y

lemma by_chain (f g : Pt → ℝ)
    (h : ∀ z ∈ s.sqr 0, ∑ u ∈ s.chain z, f u ≤ ∑ u ∈ s.chain z, g u) :
    ∑ u ∈ s.sqr 0, f u ≤ ∑ u ∈ s.sqr 0, g u := by
  let t := (s.sqr 0).image s.base
  have ht : ∀ u ∈ s.sqr 0, s.base u ∈ t := fun u hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to ht f,← sum_fiberwise_of_maps_to ht g]
  apply sum_le_sum
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  have he : (s.sqr 0).filter (fun u => s.base u = s.base z) = s.chain z := by
    ext u
    rw [mem_filter,s.mem_chain]
  rw [he]
  exact h z hz

end Params
end CarryGap
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

namespace Params
variable (s : Params)

lemma sqr_subset (r : ℕ) : s.sqr r ⊆ s.sqr 0 := by
  intro z hz
  rw [s.mem_sqr, ok] at hz ⊢
  have := s.m_mono r
  omega

lemma inside (r : ℕ) (f : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, (if s.ok r z then f z else 0) = ∑ z ∈ s.sqr r, f z := by
  have he : (s.sqr 0).filter (s.ok r) = s.sqr r := by
    ext z
    rw [mem_filter,← s.mem_sqr]
    exact and_iff_right_of_imp (fun h => s.sqr_subset r h)
  rw [← sum_filter,he]

lemma flip_sum (r : ℕ) (f : Pt → ℝ) :
    ∑ z ∈ s.sqr r, f z = ∑ z ∈ s.sqr r, f (s.flip r z) := by
  have h {z : Pt} (hz : z ∈ s.sqr r) : s.flip r z ∈ s.sqr r := by
    simp only [s.mem_sqr,ok,flip] at hz ⊢
    omega
  have h' {z : Pt} (hz : z ∈ s.sqr r) : s.flip r (s.flip r z) = z := by
    rw [s.mem_sqr,ok] at hz
    apply Prod.ext <;> simp only [flip] <;> omega
  symm
  exact sum_bij' (fun z _ => s.flip r z) (fun z _ => s.flip r z)
    (fun _ hz => h hz) (fun _ hz => h hz) (fun _ hz => h' hz)
    (fun _ hz => h' hz) (fun _ _ => rfl)

lemma mixed (G : Pt → ℝ) {z : Pt} (hz : z ∈ s.sqr 0) :
    ∑ r ∈ range (s.K+1), (if s.ok r z then s.w r * G (s.flip r z) else 0) =
      s.mass z * s.trans G z := by
  have hn := (s.mass_pos hz).ne'
  rw [trans,ite_eq_right hn,mul_inv_cancel_left₀ hn]

lemma cross (G : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, ∑ r ∈ range (s.K+1),
      (if s.ok r z then s.w r * G z * s.trans G (s.flip r z) else 0) =
    ∑ z ∈ s.sqr 0, s.mass z * (s.trans G z)^2 := by
  calc
    _ = ∑ z ∈ s.sqr 0, ∑ r ∈ range (s.K+1),
        (if s.ok r z then s.w r * G (s.flip r z) * s.trans G z else 0) := by
      rw [sum_comm,sum_comm (s:=s.sqr 0) (t:=range (s.K+1))]
      apply sum_congr rfl
      intro r _
      rw [s.inside,s.inside,s.flip_sum r (fun z => s.w r * G z * s.trans G (s.flip r z))]
      apply sum_congr rfl
      intro z hz
      have he : s.flip r (s.flip r z) = z := by
        rw [s.mem_sqr,ok] at hz
        apply Prod.ext <;> simp only [flip] <;> omega
      rw [he]
    _ = _ := by
      apply sum_congr rfl
      intro z hz
      rw [sq,← mul_assoc,← s.mixed G hz,sum_mul]
      simp only [ite_mul,zero_mul]

def norm2 (G : Pt → ℝ) := ∑ z ∈ s.sqr 0, s.mass z * (G z)^2

lemma norm2_nn (G : Pt → ℝ) : 0 ≤ s.norm2 G :=
  sum_nonneg fun z _ => mul_nonneg (s.mass_nn z) (sq_nonneg _)

lemma square_flip (G : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, ∑ r ∈ range (s.K+1), (if s.ok r z then
      s.w r * (G (s.flip r z))^2 else 0) = s.norm2 G := by
  unfold norm2 mass
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm,sum_comm (s:=s.sqr 0) (t:=range (s.K+1))]
  apply sum_congr rfl
  intro r _
  rw [s.inside,s.inside]
  exact (s.flip_sum r (fun z => s.w r * (G z)^2)).symm

lemma identity (G : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, s.err G (s.trans G) z = s.norm2 G - s.norm2 (s.trans G) := by
  have he (z : Pt) (r : ℕ) :
      (if s.ok r z then s.w r * (G z - s.trans G (s.flip r z))^2 else 0) =
      (if s.ok r z then s.w r else 0) * G z ^ 2 -
      2 * (if s.ok r z then s.w r * G z * s.trans G (s.flip r z) else 0) +
      (if s.ok r z then s.w r * (s.trans G (s.flip r z))^2 else 0) := by
    split <;> ring
  unfold err
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [s.square_flip,s.cross]
  simp only [← sum_mul]
  unfold norm2 mass
  ring

end Params
end CarryGap
end
end SphMS

namespace SphMS
open Finset
noncomputable section
namespace CarryGap

def rate (A : ℕ) : ℝ := 1/(2 * price A)

lemma rate_pos (A : ℕ) : 0 < rate A := by
  have := price_pos A
  unfold rate
  positivity

lemma decay {A : ℕ} {p U V : ℝ} (hu : 0 ≤ U) (h : p*U ≤ price A * (U-V)) :
    V ≤ Real.exp (-2 * rate A * p) * U := by
  have ht := price_pos A
  have he : -2 * rate A * p = -(p / price A) := by
    unfold rate
    field_simp
    <;> ring
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hu)
  have hm : p / price A * U ≤ U-V := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ht,mul_comm (U-V)]
    exact h
  linarith

namespace Params
variable (s : Params)

lemma k_le : s.K ≤ s.b := by
  have h := s.small
  rcases s.hd with hd|hd <;> rw [hd] at h <;> omega

def width (z : Pt) : ℕ := min (s.len z / 2) ((s.K+1)/2)

lemma contract (A : ℕ) (G : Pt → ℝ)
    (hz : ∀ z ∈ s.sqr 0, ∑ u ∈ s.chain z, s.mass u * G u = 0)
    (hc : ∀ z ∈ s.sqr 0, 2 ≤ s.len z →
      (∀ u ∈ s.chain z, G u = 0) ∨ s.b ≤ A * s.width z) :
    s.norm2 (s.trans G) ≤ Real.exp (-2 * rate A * s.p) * s.norm2 G := by
  apply decay (s.norm2_nn G)
  rw [← s.identity]
  unfold norm2
  rw [mul_sum,mul_sum]
  apply s.by_chain
  intro z h
  rw [← mul_sum,← mul_sum]
  apply s.on_chain h G (s.trans G) (hz z h)
  by_cases hh : 2 ≤ s.len z
  · rcases hc z h hh with he|he
    · exact Or.inl he
    right; left
    refine ⟨s.width z,?_,?_,?_,(s.len_le h).trans he,s.k_le.trans he⟩ <;>
      have := s.hk <;> unfold width <;> omega
  · exact Or.inr (Or.inr (by omega))

lemma fixed (G : Pt → ℝ)
    (hz : ∀ z ∈ s.sqr 0, ∑ u ∈ s.chain z, s.mass u * G u = 0) :
    s.norm2 (s.trans G) ≤ Real.exp (-2 * rate s.b * s.p) * s.norm2 G := by
  apply s.contract s.b G hz
  intro z _ h
  have := s.hk
  exact Or.inr (Nat.le_mul_of_pos_right _ (by unfold width;omega))

def short (ζ : ℝ) (z : Pt) : Prop := ((s.chain z).card:ℝ)-1 < ζ*(s.K:ℝ)

lemma short_mass {ζ : ℝ} (hζ : 0 < ζ) [DecidablePred (s.short ζ)] :
    ∑ z ∈ (s.sqr 0).filter (s.short ζ), s.mass z ≤ (1/ζ^2)*ζ^2 := by
  rw [div_mul_cancel₀ _ (by positivity),← s.mass_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => s.mass_nn z)

lemma chain_same {u z : Pt} (hu : u ∈ s.chain z) : s.chain u = s.chain z := by
  have he := ((s.mem_chain z u).mp hu).2
  ext v
  rw [s.mem_chain,s.mem_chain,he]

lemma long_width {ζ : ℝ} {T : ℕ} (ht : 1 ≤ T) (ht' : 1 ≤ (T:ℝ)*ζ)
    (hb : s.b / 100 ≤ s.K) {z : Pt} (hz : z ∈ s.sqr 0)
    (hh : 2 ≤ s.len z) (hl : ¬ s.short ζ z) :
    s.b ≤ (600*T) * s.width z := by
  unfold short at hl
  rw [s.chain_card hz] at hl
  have g : s.K ≤ T*s.len z := by
    have hg : (s.K:ℝ) ≤ (T:ℝ)*(s.len z:ℝ) := calc
      _ ≤ (T:ℝ)*ζ*s.K := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) s.K)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact_mod_cast hg
  have h : s.K ≤ T*(3*s.width z) := by
    unfold width
    rcases le_total (s.len z / 2) ((s.K+1)/2) with hu|hu
    · rw [min_eq_left hu]
      exact g.trans (Nat.mul_le_mul_left T (by omega))
    · rw [min_eq_right hu]
      exact le_trans (by omega : s.K ≤ 3*((s.K+1)/2)) (Nat.le_mul_of_pos_left _ ht)
  have hk := s.hk
  rw [show 600*T*s.width z = 200*(T*(3*s.width z)) by ring]
  omega

lemma uniform {ζ : ℝ} {T : ℕ} (ht : 1 ≤ T) (ht' : 1 ≤ (T:ℝ)*ζ)
    (hb : s.b / 100 ≤ s.K) (G : Pt → ℝ)
    (hz : ∀ z ∈ s.sqr 0, ∑ u ∈ s.chain z, s.mass u * G u = 0)
    (hs : ∀ z ∈ s.sqr 0, s.short ζ z → G z = 0) :
    s.norm2 (s.trans G) ≤ Real.exp (-2 * rate (600*T) * s.p) * s.norm2 G := by
  apply s.contract _ G hz
  intro z h hh
  by_cases hl : s.short ζ z
  · left
    intro u hu
    apply hs u ((s.mem_chain z u).mp hu).1
    unfold short
    rw [s.chain_same hu]
    exact hl
  · exact Or.inr (s.long_width ht ht' hb h hh hl)

end Params
end CarryGap
end
end SphMS

