import Conjectures.Erdos.P838.TreeAverage

/- Bound changes in the law of old records by crossing probabilities for
the threshold bits of those records. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree.Plan
open Poset

variable {X : State} {ι : Type} (P : Plan X) {c d : Cell} {W : Pt → Record}
    {J : Finset ι} {b : ι → Pt → ℝ}

def Covers (W : Pt → Record) (J : Finset ι) (b : ι → Pt → ℝ) : Prop :=
  ∀ i ∈ X.s, ∀ j ∈ X.s, linked (P.f i) (P.f j) → W i ≠ W j →
    1 ≤ ∑ t ∈ J, |b t i - b t j|

def bitCost (b : Pt → ℝ) := P.error (fun c => P.av c b)

lemma ind_sum (h : P.Covers W J b) {i j : Pt} (hi : i ∈ X.s) (hj : j ∈ X.s)
    (hl : linked (P.f i) (P.f j)) :
    (∑ w ∈ X.s.image W, |(if W i = w then (1:ℝ) else 0) - (if W j = w then 1 else 0)|)
      ≤ 2 * ∑ t ∈ J, |b t i - b t j| := by
  by_cases he : W i = W j
  · simp only [he,sub_self,abs_zero,sum_const_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
  let g := fun a w => if W a = w then (1:ℝ) else 0
  have hv (a : Pt) (ha : a ∈ X.s) : ∑ w ∈ X.s.image W, g a w = 1 := by
    simp [g,mem_image_of_mem W ha]
  calc
    _ ≤ ∑ w ∈ X.s.image W, (g i w + g j w) := by
      apply sum_le_sum
      intro w _
      dsimp [g]
      split_ifs <;> norm_num
    _ ≤ _ := by
      rw [sum_add_distrib,hv i hi,hv j hj]
      linarith only [h _ hi _ hj hl he]

lemma av_scale (c : Cell) (k : ℝ) (f : Pt → ℝ) :
    P.av c (fun i => k * f i) = k * P.av c f := by
  simp_rw [mul_comm k,P.av_mul]

lemma records_pair (h : P.Covers W J b) (hb : ∀ t ∈ J, P.polarized (b t))
    (hc : c ∈ P.cells) (hd : d ∈ P.cells) (hl : linked c d) :
    (∑ w ∈ X.s.image W,
      |P.fraction (fiber X.s W w) c - P.fraction (fiber X.s W w) d|) ≤
      2 * ∑ t ∈ J, |P.av c (b t) - P.av d (b t)| := by
  let F (w : Record) (i : Pt) := if W i = w then (1:ℝ) else 0
  calc
    _ ≤ ∑ w ∈ X.s.image W, P.av c (fun i => P.av d (fun j => |F w i - F w j|)) := by
      apply sum_le_sum
      intro w _
      rw [←P.av_fiber,←P.av_fiber]
      exact P.pair_ineq hc hd (F w)
    _ = P.av c (fun i => P.av d (fun j => ∑ w ∈ X.s.image W, |F w i - F w j|)) := by
      simp_rw [P.av_sum]
    _ ≤ P.av c (fun i => P.av d (fun j => 2 * ∑ t ∈ J, |b t i - b t j|)) := by
      apply P.av_mono hc
      intro i hi hi'
      apply P.av_mono hd
      intro j hj hj'
      exact P.ind_sum h hi hj (by rw [hi',hj']; exact hl)
    _ = _ := by
      simp_rw [P.av_scale,P.av_sum]
      exact congrArg (fun v : ℝ => 2 * v) (sum_congr rfl fun t ht => P.pair_eq hc hd hl (hb t ht))

lemma records_chain (h : P.Covers W J b) (hb : ∀ t ∈ J, P.polarized (b t))
    {C : Finset Cell} (hC : C ∈ P.paths) :
    (∑ w ∈ X.s.image W, P.variation (P.fraction (fiber X.s W w)) C) ≤
    2 * ∑ t ∈ J, P.variation (fun c => P.av c (b t)) C := by
  unfold variation
  rw [sum_comm,sum_comm (s := J),mul_sum]
  apply sum_le_sum
  intro c hc
  rw [sum_comm,sum_comm (s := J),mul_sum]
  apply sum_le_sum
  intro d hd
  rw [←mul_sum,←mul_sum,mul_left_comm 2]
  have hm : C ⊆ P.cells := (mem_chains.mp hC).1
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (P.positive (hm hc)).le (P.positive (hm hd)).le)
  by_cases he : c = d
  · simp [he]
  exact P.records_pair h hb (hm hc) (hm hd) ((mem_chains.mp hC).2 hc hd he)

lemma spread_le (h : P.Covers W J b) (hb : ∀ t ∈ J, P.polarized (b t)) :
    P.spread W ≤ 2 * ∑ t ∈ J, P.bitCost (b t) := by
  unfold spread bitCost error
  rw [sum_comm,sum_comm (s := J),mul_sum]
  apply sum_le_sum
  intro C hC
  rw [←mul_sum,←mul_sum,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (P.records_chain h hb hC) (P.opt.nonneg C hC)

end Erdos838.Tree.Plan
