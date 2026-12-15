import Conjectures.Goldbach.PcSphericalMeanSquare.Resampling
import Conjectures.Goldbach.PcSphericalMeanSquare.Decay

namespace SphMS.SpherePC
noncomputable section
open Finset Function UniformPC CarryGap
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem wt_ne {w : ι → α → ℝ} {r} (hr : wt w r ≠ 0) (i) : w i (r i) ≠ 0 :=
  fun he => hr (prod_eq_zero (mem_univ i) he)

theorem single_le_one {s : Finset α} {w : α → ℝ}
    (hw : ∀ u, 0 ≤ w u) (hs : ∑ u ∈ s, w u = 1) {u} (hu : u ∈ s) : w u ≤ 1 :=
  (single_le_sum (f := w) (fun a _ => hw a) hu).trans_eq hs

namespace Cfg
variable {h : ℕ} (a : Cfg h) {A : Finset (Fin h)}

def active (A : Finset (Fin h)) (r) := flips (A ∩ a.J) a.o r
def inside (A : Finset (Fin h)) (r x : Plan (Fin h)) :=
  (a.active A r).filter fun i => x i < a.len a.o i

def pass (A : Finset (Fin h)) (r x : Plan (Fin h)) : ℝ :=
  if 9 + (a.active A r).card ≤ 2 * (a.inside A r x).card then 1 else 0

theorem pass_bit (A r x) : a.pass A r x = 0 ∨ a.pass A r x = 1 := by
  unfold pass; split <;> simp

theorem pass_eq {r s x y}
    (hr : ∀ i ∈ A ∩ a.J, r i = s i) (hx : ∀ i ∈ A ∩ a.J, x i = y i) :
    a.pass A r x = a.pass A s y := by
  have he : a.active A r = a.active A s := by
    unfold active flips
    exact filter_congr fun i hi => by rw [hr i hi]
  have he' : a.inside A r x = a.inside A s y := by
    unfold inside
    rw [he]
    exact filter_congr fun i hi => by rw [hx i (mem_filter.mp hi).1]
  rw [pass,pass,he,he']

def check (A : Finset (Fin h)) : Gate A where
  val r z := a.pass A r (fun i => (z i).1) * a.pass A r (fun i => (z i).2)
  bit r z := by
    rcases a.pass_bit A r (fun i => (z i).1) with he|he <;>
      rcases a.pass_bit A r (fun i => (z i).2) with he'|he' <;> simp [he,he']
  localize r s z w hr hx := by
    exact congrArg₂ (· * ·)
      (a.pass_eq (fun i hi => hr i (mem_inter.mp hi).1)
        (fun i hi => congrArg Prod.fst (hx i (mem_inter.mp hi).1)))
      (a.pass_eq (fun i hi => hr i (mem_inter.mp hi).1)
        (fun i hi => congrArg Prod.snd (hx i (mem_inter.mp hi).1)))

def clear (z : Pair (Fin h)) (i : Fin h) := (a.mdl.s i).ok (a.o i) (z i)
instance decClear (z) : DecidablePred (a.clear z) := fun i =>
  inferInstanceAs (Decidable ((a.mdl.s i).ok (a.o i) (z i)))

theorem common {r z} (hk : (a.check A).val r z ≠ 0) :
    ∃ V : Finset (Fin h), V.card = 9 ∧
      ∀ i ∈ V, i ∈ A ∩ a.J ∧ a.clear z i ∧ r i ≠ a.o i := by
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  have hx : 9 + (a.active A r).card ≤ 2 * (a.inside A r x).card := by
    by_contra hn
    exact hk (by change a.pass A r x * _ = 0; rw [pass,ite_eq_right hn,zero_mul])
  have hy : 9 + (a.active A r).card ≤ 2 * (a.inside A r y).card := by
    by_contra hn
    exact hk (by change _ * a.pass A r y = 0; rw [mul_comm,pass,ite_eq_right hn,zero_mul])
  have hh : 9 ≤ (a.inside A r x ∩ a.inside A r y).card := by
    have h1 := card_union_add_card_inter (a.inside A r x) (a.inside A r y)
    have h2 : (a.inside A r x ∪ a.inside A r y).card ≤ (a.active A r).card :=
      card_le_card (union_subset (filter_subset ..) (filter_subset ..))
    omega
  obtain ⟨V,hv,hc⟩ := exists_subset_card_eq hh
  refine ⟨V,hc,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := mem_inter.mp (hv hi)
  obtain ⟨ha,he⟩ := mem_filter.mp (mem_filter.mp h1).1
  exact ⟨ha,⟨(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩,he⟩

theorem prob_other {i} (hi : i ∈ a.J) {u} (hu : u ≠ a.o i) :
    a.mdl.prob i u = a.p / a.K := by
  simp [Model.prob,mdl,hi,Params.prob,hu]

theorem prob_o {i} (hi : i ∈ a.J) : a.mdl.prob i (a.o i) = 1-a.p := by
  simp [Model.prob,mdl,hi,Params.prob]

theorem prob_fee {i} (hi : i ∈ a.J) {u} (hu : u ≠ a.o i) :
    a.mdl.prob i u ≤ 8*a.p/a.K * a.mdl.prob i (a.o i) := by
  rw [a.prob_o hi,a.prob_other hi hu,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  nlinarith [a.hq,a.hp]

theorem post_fee {z i} (hi : i ∈ A ∩ a.J) (hc : a.clear z i)
    (u) (hu : u ∈ a.mdl.plans i) (hne : u ≠ a.o i) :
    a.mdl.post A z i u ≤ 8*a.p/a.K * a.mdl.post A z i (a.o i) := by
  have hj := (mem_inter.mp hi).2
  have hp := a.hp
  have hk := a.hk
  by_cases hm : a.mdl.mu i (z i) = 0
  · simp only [Model.post,hm,ne_eq,not_true_eq_false,and_false,ite_false]
    exact a.prob_fee hj hne
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (a.mdl.mu_nn i (z i)) (Ne.symm hm))
  rw [a.mdl.post_mul z (mem_inter.mp hi).1 hu,mul_left_comm,
    a.mdl.post_mul (u := a.o i) z (mem_inter.mp hi).1 (a.mdl.center_mem i)]
  unfold Model.eW Model.edge
  rw [ite_eq_left (show (a.mdl.s i).ok (a.o i) (z i) from hc)]
  by_cases hx : (a.mdl.s i).ok u (z i)
  · rw [ite_eq_left hx,a.prob_o hj,a.prob_other hj hne,← mul_div_assoc]
    have hu' : u ≤ (a.mdl.s i).K := Nat.le_of_lt_succ (mem_range.mp hu)
    have hmu := (a.mdl.s i).m_pos hu'
    have hmo := (a.mdl.s i).m_pos (show a.o i ≤ _ from a.bound i)
    have hc' : ((a.mdl.s i).m (a.o i):ℝ)^2 ≤ 4 * ((a.mdl.s i).m u:ℝ)^2 := by
      have hh : ((a.mdl.s i).m (a.o i):ℝ) ≤ 2*((a.mdl.s i).m u:ℝ) := by
        exact_mod_cast ((a.mdl.s i).m_le (a.o i)).trans ((a.mdl.s i).half hu')
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity),div_mul_eq_mul_div,
      div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have he : 4*a.p ≤ 8*a.p*(1-a.p) := by nlinarith [a.hq]
    linarith only [mul_le_mul_of_nonneg_left hc' hp.le,
      mul_le_mul_of_nonneg_right he (sq_nonneg (((a.mdl.s i).m u):ℝ))]
  · rw [ite_eq_right hx]
    exact mul_nonneg (by positivity) (div_nonneg (a.mdl.prob_nn ..) (sq_nonneg _))

end Cfg
end
end SphMS.SpherePC
