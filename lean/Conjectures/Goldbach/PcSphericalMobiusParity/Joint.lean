import Conjectures.Goldbach.PcSphericalMobiusParity.Walk

open Finset Function CarryGap
noncomputable section
namespace SpherePC

abbrev Plan (ι : Type) := ι → ℕ

def mean {α : Type} (s : Finset α) (f : α → ℝ) := (s.card:ℝ)⁻¹ * ∑ x ∈ s, f x

theorem mean_le {α : Type} {s : Finset α} {f g : α → ℝ} (h : ∀ x ∈ s, f x ≤ g x) :
    mean s f ≤ mean s g :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem mean_const {α : Type} {s : Finset α} (hs : s.Nonempty) (c : ℝ) :
    mean s (fun _ => c) = c := by
  rw [mean,sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hs.card_pos.ne')]

namespace Model
variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

def digits (r : Plan ι) (i : ι) := range ((m.s i).m (r i))
def pairs (r : Plan ι) (i : ι) := (m.s i).sqr (r i)
def dens (r : Plan ι) := ∏ i, m.prob i (r i) / ((m.s i).m (r i):ℝ)^2

def joint (f : Plan ι → Pair ι → ℝ) :=
  ∑ r ∈ grid m.plans, m.dens r * ∑ z ∈ grid (m.pairs r), f r z

def eW (z : Pair ι) (i : ι) (a : ℕ) := m.edge i a (z i)
def flip (r : Plan ι) (z : Pair ι) : Pair ι := fun i => (m.s i).flip (r i) (z i)
def turn (S : Finset ι) (r : Plan ι) (z : Pair ι) : Pair ι :=
  fun i => if i ∈ S then (m.s i).flip (r i) (z i) else z i

theorem pairs_sub (r) : grid (m.pairs r) ⊆ grid m.states :=
  fun _ hz => mem.mpr fun i => (m.s i).sqr_subset _ (mem.mp hz i)

theorem pairs_card (r) : (grid (m.pairs r)).card = (grid (m.digits r)).card ^ 2 := by
  simp only [grid,Fintype.card_piFinset,pairs,Params.sqr,card_product,card_range,
    digits,prod_mul_distrib,sq]

theorem pairs_ne {r} (hr : r ∈ grid m.plans) : (grid (m.pairs r)).Nonempty := by
  refine ⟨fun _ => (0,0),mem.mpr fun i => ?_⟩
  have hp := (m.s i).m_pos (Nat.le_of_lt_succ (mem_range.mp (mem.mp hr i)))
  simpa only [pairs,Params.sqr,mem_product,mem_range,and_self] using (Nat.cast_pos.mp hp)

theorem dens_nn (r) : 0 ≤ m.dens r :=
  prod_nonneg fun _ _ => div_nonneg (m.prob_nn ..) (sq_nonneg _)

theorem dens_eq (r) : m.dens r = wt m.prob r * ((grid (m.pairs r)).card:ℝ)⁻¹ := by
  rw [dens,prod_div_distrib,m.pairs_card,div_eq_mul_inv]
  simp only [wt,grid,sq,prod_mul_distrib,
    Fintype.card_piFinset,digits,card_range,Nat.cast_mul,Nat.cast_prod]

theorem probW_nn (r) (_ : r ∈ grid m.plans) : 0 ≤ wt m.prob r :=
  prod_nonneg fun _ _ => m.prob_nn ..

theorem probW_sum : (∑ r ∈ grid m.plans, wt m.prob r) = 1 := weight_one m.prob_one

theorem joint_mean (f) :
    m.joint f = av m.plans m.prob (fun r => mean (grid (m.pairs r)) (f r)) := by
  simp only [joint,m.dens_eq,av,mean,mul_assoc]

theorem joint_bound {f M}
    (h : ∀ r ∈ grid m.plans, mean (grid (m.pairs r)) (f r) ≤ M) : m.joint f ≤ M := by
  rw [m.joint_mean]
  exact (av_le m.probW_nn (g := fun _ => M) h).trans_eq (av_const m.probW_sum M)

theorem joint_le {f g} (h : ∀ r ∈ grid m.plans, ∀ z ∈ grid (m.pairs r), f r z ≤ g r z) :
    m.joint f ≤ m.joint g :=
  sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (sum_le_sum (h r hr)) (m.dens_nn r)

theorem joint_plus (f g) :
    m.joint (fun r z => f r z + g r z) = m.joint f + m.joint g := by
  simp only [joint,sum_add_distrib,mul_add]

theorem joint_scale (a : ℝ) (f) :
    m.joint (fun r z => a * f r z) = a * m.joint f := by
  simp only [joint,← mul_sum,mul_left_comm (m.dens _) a]

theorem joint_alt (f) :
    m.joint f = ∑ z ∈ grid m.states, av m.plans (m.eW z) (fun r => f r z) := by
  unfold joint av
  rw [sum_comm (s := grid m.states)]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_subset_zero_on_sdiff (m.pairs_sub r) ?_ ?_
  · intro z hz
    have hn := (mem_sdiff.mp hz).2
    rw [mem] at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have he : m.edge i (r i) (z i) = 0 := by
      rw [edge,ite_eq_right]
      exact fun ho => hi (((m.s i).mem_sqr _ _).mpr ho)
    rw [wt,prod_eq_zero (mem_univ i) (show m.eW z i (r i) = 0 from he),zero_mul]
  · intro z hz
    have he : wt (m.eW z) r = m.dens r := prod_congr rfl fun i _ =>
      ite_eq_left (((m.s i).mem_sqr _ _).mp (mem.mp hz i))
    rw [he]

theorem marginal (f : Pair ι → ℝ) :
    m.joint (fun _ z => f z) = av m.states m.mu f := by
  rw [m.joint_alt]
  unfold av
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul,weight_sum]
  rfl

theorem joint_one : m.joint (fun _ _ => 1) = 1 :=
  (m.marginal _).trans (av_const m.mass_sum 1)

theorem turn_mem (S r) {z} (hz : z ∈ grid (m.pairs r)) : m.turn S r z ∈ grid (m.pairs r) := by
  refine mem.mpr fun i => ?_
  unfold turn
  split
  · exact (m.s i).flip_mem (mem.mp hz i)
  · exact mem.mp hz i

theorem turn_turn (S r) {z} (hz : z ∈ grid (m.pairs r)) :
    m.turn S r (m.turn S r z) = z := by
  funext i
  simp only [turn]
  split
  · exact (m.s i).flip_twice (mem.mp hz i)
  · rfl

theorem flip_mem (r) {z} (hz : z ∈ grid (m.pairs r)) : m.flip r z ∈ grid (m.pairs r) :=
  mem.mpr fun i => (m.s i).flip_mem (mem.mp hz i)

theorem flip_flip (r) {z} (hz : z ∈ grid (m.pairs r)) : m.flip r (m.flip r z) = z :=
  funext fun i => (m.s i).flip_twice (mem.mp hz i)

theorem flip_turn (S r) {z} (hz : z ∈ grid (m.pairs r)) :
    m.flip r (m.turn S r z) = m.turn Sᶜ r z := by
  funext i
  simp only [flip,turn,mem_compl]
  by_cases h : i ∈ S
  · simpa only [h,ite_true,not_true_eq_false,ite_false] using (m.s i).flip_twice (mem.mp hz i)
  · simp [h]

theorem joint_turn (S f) : m.joint f = m.joint (fun r z => f r (m.turn S r z)) := by
  refine sum_congr rfl fun r _ => congrArg (m.dens r * ·) ?_
  symm
  exact sum_bij' (fun z _ => m.turn S r z) (fun z _ => m.turn S r z)
    (fun _ hz => m.turn_mem S _ hz) (fun _ hz => m.turn_mem S _ hz)
    (fun _ hz => m.turn_turn S _ hz) (fun _ hz => m.turn_turn S _ hz) (fun _ _ => rfl)

end Model
end SpherePC
