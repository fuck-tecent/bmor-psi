import Conjectures.Goldbach.AlpogeResearchHeightPairTail.FamilyMatrix

noncomputable section
namespace Goldbach.SplitFamily
open Filter Real Goldbach.Splits OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open NumberField

variable {k N z : ℕ} {x t : Fin k → ℕ}

structure Family (N z : ℕ) (x t : Fin k → ℕ) : Prop where
  pos : 0 < z
  lt : z < N
  small : ∀ i, z < x i
  half : ∀ i, 2 * x i ≤ N
  prim : ∀ i, (x i).Coprime N
  tpos : ∀ i, 0 < t i
  thalf : ∀ i, 2 * t i ≤ N

def distVal (x t z : ℕ) := x - z + t

def chargeAt (N x t : ℕ) : ℝ :=
  log (x : ℝ) + log ((N-x : ℕ) : ℝ) - log (t : ℝ)

def basis (x : Fin k → ℕ) : Place ℚ → B k
  | .inf _ => .inl true
  | .fin v => .inr (fun i => decide (v.resPrime.val ∣ x i))

namespace Family
variable (h : Family N z x t)
include h

lemma x_pos (i : Fin k) : 0 < x i := h.pos.trans (h.small i)

lemma x_lt (i : Fin k) : x i < N := by
  have := h.x_pos i
  have := h.half i
  omega

lemma t_le (i : Fin k) : t i ≤ N := by
  have := h.thalf i
  omega

lemma val_pos (j : G k) : 0 < vals N z x t j := by
  have := h.pos
  have := h.lt
  rcases j with j|((i|i)|(i|i))
  · fin_cases j <;> simp [vals, listForms] <;> omega
  · exact h.x_pos i
  · exact Nat.sub_pos_of_lt (h.x_lt i)
  · exact h.tpos i
  · exact Nat.add_pos_right _ (h.tpos i)

lemma val_le (j : G k) : vals N z x t j ≤ N := by
  have := h.pos
  have := h.lt
  rcases j with j|((i|i)|(i|i))
  · fin_cases j <;> simp [vals, listForms] <;> omega
  · exact (h.x_lt i).le
  · exact Nat.sub_le ..
  · exact h.t_le i
  · change x i - z + t i ≤ N
    have := h.half i
    have := h.thalf i
    omega

lemma height : projectiveHeight (pts N z x t) = log (N : ℝ) :=
  height_nat h.val_le (.inl 0) (.inl 1) rfl rfl

lemma inf_lam (v : InfinitePlace ℚ) (j : G k) :
    lam (pts N z x t) (.inf v) j = log (N : ℝ) - log (vals N z x t j : ℝ) := by
  have mx : (Place.inf v).abvMax (pts N z x t) = N := by
    refine le_antisymm ((Place.inf v).abvMax_le (by positivity) ?_) ?_
    · intro i
      change v (vals N z x t i : ℚ) ≤ _
      rw [InfinitePlace.map_natCast]
      exact_mod_cast h.val_le i
    · have hv := (Place.inf v).le_abvMax (Set.finite_range (pts N z x t)) (.inl 0)
      change v (N : ℚ) ≤ _ at hv
      rwa [InfinitePlace.map_natCast] at hv
  unfold lam
  rw [mx]
  change _ - log (v (vals N z x t j : ℚ)) = _
  rw [InfinitePlace.map_natCast]

lemma fin_lam (v : FinPlace ℚ) {i : G k} (hi : ¬v.resPrime.val ∣ vals N z x t i) :
    lam (pts N z x t) v.place i = 0 := by
  have mx : v.place.abvMax (pts N z x t) = 1 := by
    refine le_antisymm (v.place.abvMax_le zero_le_one (fun _ => fin_le v _)) ?_
    have hv := v.place.le_abvMax (Set.finite_range (pts N z x t)) (.inl 1)
    change v.abv ((1 : ℕ) : ℚ) ≤ _ at hv
    rwa [Nat.cast_one, map_one] at hv
  unfold lam
  rw [mx]
  change log 1 - log (v.abv (vals N z x t i : ℚ)) = 0
  rw [fin_one v hi, sub_self]

lemma select_fin (v : FinPlace ℚ) :
    (∑ i, lam (pts N z x t) v.place i) -
      (∑ i : Fin k, lam (pts N z x t) v.place (.inr (.inr (.inl i)))) =
    ∑ i, lam (pts N z x t) v.place (select (basis x v.place) i) := by
  let l := lam (pts N z x t) v.place
  have pair (i : Fin k) :
      l (if decide (v.resPrime.val ∣ x i) then .inr (.inl (.inl i)) else .inr (.inl (.inr i))) =
      l (.inr (.inl (.inl i))) + l (.inr (.inl (.inr i))) := by
    by_cases hi : v.resPrime.val ∣ x i
    · have hh : ¬v.resPrime.val ∣ N - x i := fun hh =>
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨_, v.resPrime.property, hi, hh⟩
          ((Nat.coprime_sub_self_right (h.x_lt i).le).mpr (h.prim i))
      have hl : l (.inr (.inl (.inr i))) = 0 := h.fin_lam v hh
      rw [hl, add_zero, ite_eq_left (decide_eq_true hi)]
    · have hl : l (.inr (.inl (.inl i))) = 0 := h.fin_lam v hi
      rw [hl, zero_add, ite_eq_right (mt of_decide_eq_true hi)]
  change (∑ i, l i) - (∑ i : Fin k, l (.inr (.inr (.inl i)))) =
    ∑ i, l (select (.inr (fun i => decide (v.resPrime.val ∣ x i))) i)
  simp only [Fintype.sum_sum_type, select, coord, Sum.elim_inl, Sum.elim_inr,
    pair, Finset.sum_add_distrib]
  ring

lemma mean :
    (Fintype.card (A k) : ℝ) * log (N : ℝ) + ∑ i, chargeAt N (x i) (t i) ≤
    Gauge.mean (fun v => ∑ j, lam (pts N z x t) v (select (basis x v) j)) := by
  let a := pts N z x t
  let E := k * log (N : ℝ) - ∑ i, chargeAt N (x i) (t i)
  have hall := hasMean_sum_lam a
  have ht := Gauge.hasMean_sum (s := Finset.univ) fun i : Fin k => fun _ =>
    hasMean_lam a (.inr (.inr (.inl i)))
  have hb := (hall.sub ht).sub (Gauge.hasMean_arch E)
  convert hb.le (light_sum_lam a (fun v => select (basis x v))).hasMean ?_ using 1
  · simp [A, G, a, h.height, E, Fintype.card_sum]
    ring
  intro v
  cases v with
  | fin v =>
    rw [Gauge.arch_eq_zero (Place.not_isInf_fin v), sub_zero]
    exact (h.select_fin v).le
  | inf v =>
    rw [Gauge.arch_eq (Place.isInf_inf v)]
    simp only [a, h.inf_lam v, Fintype.sum_sum_type, select, basis, coord, vals, listForms,
      Sum.elim_inl, Sum.elim_inr, E, chargeAt, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [A, G, Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    exact le_of_eq (by ring)

end Family
end Goldbach.SplitFamily
