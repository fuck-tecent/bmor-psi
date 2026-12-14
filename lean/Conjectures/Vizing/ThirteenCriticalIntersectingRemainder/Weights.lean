import Conjectures.Vizing.ThirteenCriticalIntersectingRemainder.Plan

open Finset
open scoped Classical
namespace Vizing13Inter

def quota (h : ℕ) := if h = 0 then 0 else if h < 14 then 1 else if h < 92 then 2 else 3

set_option maxHeartbeats 0 in
theorem quota_check : ((List.range 378).all fun h =>
    (atLeastBits fullStates 13 useAt (quota h)).testBit h) = true := by decide +kernel

theorem quota_le {h : ℕ} (hh : h < 378) : quota h ≤ (mark h).card := by
  have hf : fullStates.testBit h = true := ones_bit.mpr hh
  have ht := List.all_eq_true.mp quota_check h (List.mem_range.mpr hh)
  rw [atLeastBits_bit hf] at ht
  have he : (mark h).map Fin.valEmbedding =
      (range 13).filter (fun x => (useAt x).testBit h = true) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨mem_range.mpr v.isLt,marked.mp hv⟩
    · intro hx
      have h0 := mem_filter.mp hx
      exact mem_map.mpr ⟨⟨x,mem_range.mp h0.1⟩, marked.mpr h0.2,rfl⟩
  rw [← he,card_map] at ht
  exact ht

def total : List Plan → ℕ
  | [] => 0
  | p::ps => p.w + total ps

def bills (h : ℕ) : List Plan → ℕ
  | [] => 0
  | p::ps => p.w * charge p h + bills h ps

noncomputable def bounds (S : Finset V) : List Plan → ℕ
  | [] => 0
  | p::ps => p.w * budget p S + bounds S ps

def bundle (R : Code) (ps : List Plan) : Bool :=
  0 < total ps && ps.all (runPlan R) && (List.range 378).all fun h =>
    decide (bills h ps ≤ total ps * quota h)

theorem bounds_le (S : Finset V) (ps : List Plan)
    (h : ∀ i < 378, bills i ps ≤ total ps * quota i) :
    bounds S ps ≤ total ps * S.card := by
  by_cases hs : S.card < 4
  · have hq := quota_le (slot_spec hs).1
    rw [(slot_spec hs).2] at hq
    have he : bounds S ps = bills (slot S) ps := by
      clear h
      induction ps with
      | nil => rfl
      | cons p ps ih => simp [bounds,bills,budget,hs,ih]
    rw [he]
    exact (h _ (slot_spec hs).1).trans (Nat.mul_le_mul_left _ hq)
  · clear h
    induction ps with
    | nil => simp [total,bounds]
    | cons p ps ih =>
      rw [total,bounds,add_mul,budget,ite_eq_right hs]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_of_not_gt hs)) ih

theorem weighted_transfer {G : SimpleGraph V} {R : Code} {ps : List Plan}
    (hG : Matches G R) (h : bundle R ps = true) : Transfer G := by
  simp only [bundle,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  intro W _ H S hs k hdom
  have single (p : Plan) (hp : runPlan R p = true) : 4*k ≤ ∑ w, budget p (S w) := by
    obtain ⟨g,hg,kc⟩ := plan_options hG hp
    obtain ⟨P,hP,hcover⟩ := g.assign H S hs
    calc
      _ = ∑ _i ∈ g.K, k := by simp [hg,Colors,sum_const,smul_eq_mul]
      _ ≤ ∑ i ∈ g.K, ((univ.filter (fun w => i ∈ P w)).card) :=
        sum_le_sum fun i hi => hdom _ (hcover i hi)
      _ = ∑ w, (P w).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro w _
        exact (card_eq_sum_ite (g.within _ _ (hP w))).symm
      _ ≤ _ := sum_le_sum fun w _ => kc _ _ (hP w)
  have many : total ps * (4*k) ≤ ∑ w, bounds (S w) ps := by
    have hp := h.1.2
    clear h
    induction ps with
    | nil => simp [total,bounds]
    | cons p ps ih =>
      simp only [List.mem_cons] at hp
      simp only [total,add_mul,bounds,sum_add_distrib,← mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (single p (hp _ (Or.inl rfl))))
        (ih (fun q hq => hp q (Or.inr hq)))
  apply Nat.le_of_mul_le_mul_left _ h.1.1
  rw [mul_sum]
  exact many.trans (sum_le_sum fun w _ => bounds_le _ _ h.2)

end Vizing13Inter

namespace Vizing13Inter

def Won (R : Code) := ∀ (G : SimpleGraph V), Matches G R → Transfer G

def WonAll (rs : List Code) := ∀ R ∈ rs, Won R

theorem won_nil : WonAll [] := by simp [WonAll]
theorem WonAll.cons {R : Code} {rs : List Code} (a : Won R) (b : WonAll rs) : WonAll (R::rs) := by
  intro t ht
  rcases List.mem_cons.mp ht with h|h
  · exact h.symm ▸ a
  · exact b t h

theorem WonAll.join {r s : List Code} (a : WonAll r) (b : WonAll s) : WonAll (r ++ s) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (a t) (b t)

theorem Won.of_bundle {R : Code} {ps : List Plan} (h : bundle R ps = true) : Won R :=
  fun _ hg => weighted_transfer hg h
end Vizing13Inter
