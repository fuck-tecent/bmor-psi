import Conjectures.Erdos.P838.TreeWeights

noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

variable {X : State}

def State.avg (X : State) (f : Pt → ℝ) := ∑ i ∈ X.s, X.μ i * f i

namespace Plan

variable (P : Plan X) {c d : Cell}

def av (c : Cell) (f : Pt → ℝ) :=
  (∑ i ∈ fiber X.s P.f c, X.μ i * f i) / P.π c

lemma av_mono (hc : c ∈ P.cells) {f g : Pt → ℝ}
    (h : ∀ i ∈ X.s, P.f i = c → f i ≤ g i) : P.av c f ≤ P.av c g := by
  apply div_le_div_of_nonneg_right _ (P.posπ hc).le
  apply sum_le_sum
  intro i hi
  obtain ⟨hs,he⟩ := mem_fiber.mp hi
  exact mul_le_mul_of_nonneg_left (h _ hs he) (X.law.pos i hs).le

lemma av_eq {f g : Pt → ℝ} (h : ∀ i ∈ X.s, P.f i = c → f i = g i) :
    P.av c f = P.av c g := by
  unfold av
  congr 1
  exact sum_congr rfl fun _ hi => congrArg _ (h _ (mem_fiber.mp hi).1 (mem_fiber.mp hi).2)

lemma av_const (hc : c ∈ P.cells) (a : ℝ) : P.av c (fun _ => a) = a := by
  rw [av,←sum_mul,←mass,←P.π_eq,mul_comm,mul_div_cancel_right₀ _ (P.posπ hc).ne']

lemma av_add (c : Cell) (f g : Pt → ℝ) :
    P.av c (fun i => f i + g i) = P.av c f + P.av c g := by
  simp only [av,mul_add,sum_add_distrib,add_div]

lemma av_sub (c : Cell) (f g : Pt → ℝ) :
    P.av c (fun i => f i - g i) = P.av c f - P.av c g := by
  simp only [av,mul_sub,sum_sub_distrib,sub_div]

lemma av_mul (c : Cell) (f : Pt → ℝ) (a : ℝ) :
    P.av c (fun i => f i * a) = P.av c f * a := by
  simp only [av,←mul_assoc,←sum_mul,div_mul_eq_mul_div]

lemma av_sum {ι : Type} (c : Cell) (J : Finset ι) (f : ι → Pt → ℝ) :
    P.av c (fun i => ∑ j ∈ J, f j i) = ∑ j ∈ J, P.av c (f j) := by
  simp only [av,mul_sum]
  rw [sum_comm,sum_div]

lemma av_abs (hc : c ∈ P.cells) (f : Pt → ℝ) : |P.av c f| ≤ P.av c (fun i => |f i|) := by
  rw [av,abs_div,abs_of_pos (P.posπ hc)]
  apply div_le_div_of_nonneg_right _ (P.posπ hc).le
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i hi =>
    (show |X.μ i * f i| = X.μ i * |f i| by rw [abs_mul,abs_of_pos
      (X.law.pos _ (mem_fiber.mp hi).1)]).le

lemma av_fiber (W : Pt → Record) (w : Record) (c : Cell) :
    P.av c (fun i => if W i = w then (1:ℝ) else 0) =
      P.fraction (fiber X.s W w) c := by
  simp only [av,fraction,mass,mul_ite,mul_one,mul_zero,←sum_filter]
  congr 2
  ext i
  simp only [mem_filter,mem_fiber]
  tauto

lemma via_avg (f : Pt → ℝ) :
    (∑ c ∈ P.cells, P.π c * P.av c f) = X.avg f := by
  have he (c : Cell) (hc : c ∈ P.cells) : P.π c * P.av c f =
      mass (fun i => X.μ i * f i) (fiber X.s P.f c) := mul_div_cancel₀ _ (P.posπ hc).ne'
  rw [sum_congr rfl he]
  exact mass_fiber_sum _ _ _ (fun _ hi => P.mem hi)

lemma by_cells (f : Pt → ℝ) (g : Cell → ℝ) :
    (∑ c ∈ P.cells, P.π c * (P.av c f * g c)) = X.avg (fun i => f i * g (P.f i)) := by
  rw [←P.via_avg]
  apply sum_congr rfl
  intro c _
  rw [←P.av_mul]
  congr 1
  exact P.av_eq fun i _ he => by rw [he]

def linked (c d : Cell) := Poset.cellOrder c d ∨ Poset.cellOrder d c

def directed (b : Pt → ℝ) : Prop :=
  ∀ i ∈ X.s, ∀ j ∈ X.s, Poset.cellOrder (P.f i) (P.f j) → b i ≤ b j

def polarized (b : Pt → ℝ) := P.directed b ∨ P.directed (fun i => -b i)

lemma pair_sub (hc : c ∈ P.cells) (hd : d ∈ P.cells) (b : Pt → ℝ) :
    P.av c (fun i => P.av d (fun j => b i - b j)) = P.av c b - P.av d b := by
  simp_rw [P.av_sub,P.av_const hd]
  rw [P.av_const hc]

lemma pair_ineq (hc : c ∈ P.cells) (hd : d ∈ P.cells) (b : Pt → ℝ) :
    |P.av c b - P.av d b| ≤ P.av c (fun i => P.av d (fun j => |b i - b j|)) := by
  rw [←P.pair_sub hc hd]
  exact (P.av_abs hc _).trans (P.av_mono hc fun _ _ _ => P.av_abs hd _)

lemma pair_eq (hc : c ∈ P.cells) (hd : d ∈ P.cells) (h : linked c d) {b : Pt → ℝ}
    (hb : P.polarized b) :
    P.av c (fun i => P.av d (fun j => |b i - b j|)) = |P.av c b - P.av d b| := by
  have hs : (∀ i ∈ X.s, P.f i = c → ∀ j ∈ X.s, P.f j = d → b j ≤ b i) ∨
      (∀ i ∈ X.s, P.f i = c → ∀ j ∈ X.s, P.f j = d → b i ≤ b j) := by
    rcases h with h|h <;> rcases hb with hb|hb
    · right
      exact fun i hi hi' j hj hj' => hb i hi j hj (by rw [hi',hj']; exact h)
    · left
      exact fun i hi hi' j hj hj' => neg_le_neg_iff.mp (hb i hi j hj (by rw [hi',hj']; exact h))
    · left
      exact fun i hi hi' j hj hj' => hb j hj i hi (by rw [hi',hj']; exact h)
    · right
      exact fun i hi hi' j hj hj' => neg_le_neg_iff.mp (hb j hj i hi (by rw [hi',hj']; exact h))
  refine le_antisymm ?_ (P.pair_ineq hc hd b)
  rcases hs with hs|hs
  · refine le_trans ?_ (le_abs_self _)
    rw [←P.pair_sub hc hd]
    apply le_of_eq
    exact P.av_eq fun i hi hi' => P.av_eq fun j hj hj' =>
      abs_of_nonneg (sub_nonneg.mpr (hs i hi hi' j hj hj'))
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    have he : P.av c (fun i => P.av d (fun j => b j - b i)) = P.av d b - P.av c b := by
      simp_rw [P.av_sub,P.av_const hd,P.av_const hc]
    rw [←he]
    apply le_of_eq
    exact P.av_eq fun i hi hi' => P.av_eq fun j hj hj' => by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hs i hi hi' j hj hj'))]

end Plan
end Erdos838.Tree
