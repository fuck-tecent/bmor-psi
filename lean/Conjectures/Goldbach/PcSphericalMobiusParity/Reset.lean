import Conjectures.Goldbach.PcSphericalMobiusParity.MarkedEnergy

open Finset Real CarryGap
noncomputable section
namespace SpherePC

variable {h : ℕ} {a : Cfg h}

def marked (u : Mark h) (i : Fin h) := i = u.1 ∨ i = u.2
instance markedDec (u : Mark h) (i : Fin h) : Decidable (marked u i) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _))

namespace Cfg
variable (a)

def chosen (u : Mark h) (r : Fin h → ℕ) := ∀ i, marked u i → r i = alt (a.o i)
instance decChosen (u : Mark h) (r : Fin h → ℕ) : Decidable (a.chosen u r) :=
  inferInstanceAs (Decidable (∀ i, marked u i → r i = alt (a.o i)))

def reset (u : Mark h) (r : Fin h → ℕ) (i : Fin h) :=
  if marked u i then a.o i else r i

theorem reset_ok (u) {r} (hr : r ∈ grid a.mdl.plans) :
    a.reset u r ∈ grid a.mdl.plans := by
  refine a.valid_iff.mpr fun i => ?_
  unfold reset
  split
  · exact a.bound i
  · exact a.valid hr i

theorem trial_reset {u r} (hc : a.chosen u r) : trial (a.reset u r) u = r := by
  funext i
  by_cases hi : marked u i
  · exact (ite_eq_left hi).trans ((congrArg alt (ite_eq_left hi)).trans (hc i hi).symm)
  · exact (ite_eq_right hi).trans (ite_eq_right hi)

def unitWt (i : Fin h) (n : ℕ) : ℝ := a.mdl.prob i n / ((a.mdl.s i).m n:ℝ)^2

theorem unit_nn (i n) : 0 ≤ a.unitWt i n := div_nonneg (a.mdl.prob_nn ..) (sq_nonneg _)

theorem change_ratio (i) (hi : i ∈ a.J) :
    a.unitWt i (alt (a.o i)) ≤ (8*a.p) * a.unitWt i (a.o i) := by
  let l := a.mdl.s i
  have hp := a.hp
  have h1 : 0 < (l.m (alt (a.o i)):ℝ) := l.m_pos (alt_le (a.bound i) a.hk)
  have h2 : 0 < (l.m (a.o i):ℝ) := l.m_pos (a.bound i)
  have h3 : (l.m (a.o i):ℝ) ≤ 2 * (l.m (alt (a.o i)):ℝ) := by
    exact_mod_cast (l.m_le _).trans (l.half (alt_le (a.bound i) a.hk))
  have h4 : (l.m (a.o i):ℝ)^2 ≤ 4 * (l.m (alt (a.o i)):ℝ)^2 := by
    nlinarith [sq_nonneg ((l.m (a.o i):ℝ) - 2 * (l.m (alt (a.o i)):ℝ))]
  have h5 : a.mdl.prob i (alt (a.o i)) = a.p / (a.K:ℝ) := by
    simp [Model.prob,mdl,Params.prob,hi,alt_ne]
  have h6 : a.mdl.prob i (a.o i) = 1-a.p := by simp [Model.prob,mdl,Params.prob,hi]
  rw [unitWt,unitWt,h5,h6,← mul_div_assoc]
  rw [div_le_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos h2)]
  have h7 : a.p / (a.K:ℝ) ≤ a.p := div_le_self hp.le (Nat.one_le_cast.mpr a.hk)
  exact (mul_le_mul h7 h4 (sq_nonneg _) hp.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left a.hq hp.le])
      (sq_nonneg _))

end Cfg

namespace Blocks
variable (L : Blocks a)
include L

theorem member {u} (hu : u ∈ L.marks) {i} (hi : marked u i) : i ∈ L.A ∪ L.B := by
  rcases hi with rfl|rfl
  · exact mem_union_left _ (L.inside hu).1
  · exact mem_union_right _ (L.inside hu).2

theorem overlap {u} (hu : u ∈ L.marks) (r w) :
    a.mdl.turn L.C (a.reset u r) w = a.mdl.turn L.C r w := by
  funext i
  by_cases hi : marked u i
  · have hn : i ∉ L.C := fun h => (mem_sdiff.mp h).2 (L.member hu hi)
    simp [Model.turn,hn]
  · simp [Model.turn,Cfg.reset,hi]

theorem ratio {u} (hu : u ∈ L.marks) {r} (hc : a.chosen u r) :
    a.mdl.dens r ≤ (8*a.p)^2 * a.mdl.dens (a.reset u r) := by
  let cost := fun i => if marked u i then 8*a.p else 1
  have hcost : (∏ i, cost i) = (8*a.p)^2 := by
    have he : univ.filter (marked u) = {u.1,u.2} := by
      ext; simp [marked]
    dsimp only [cost]
    rw [← prod_filter,he,prod_insert (by simpa using L.distinct hu hu),prod_singleton,sq]
  rw [← hcost,Model.dens,Model.dens,← prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun _ _ => a.unit_nn ..
  intro i _
  change a.unitWt i (r i) ≤ cost i * a.unitWt i (a.reset u r i)
  by_cases hi : marked u i
  · have hJ : i ∈ a.J := (union_subset L.ha L.hb) (L.member hu hi)
    simpa only [cost,Cfg.reset,ite_eq_left hi,hc i hi] using a.change_ratio i hJ
  · simp [cost,Cfg.reset,hi]

end Blocks
end SpherePC
