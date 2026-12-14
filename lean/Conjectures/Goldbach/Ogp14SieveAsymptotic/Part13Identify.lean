import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part12Truncation
import Conjectures.Goldbach.Ogp14SieveAsymptotic.Part11Limit

open scoped Classical
open Filter Topology FiniteLevel SieveBalance SieveIndex Finset
noncomputable section
namespace Cutoff

variable {W : WeierstrassCurve ℤ} {r : ℕ} (P : Fin r → (Curve W).Point)

-- At any fixed level the truncated sum eventually includes every subset.
lemma expand_density (h : HasLimits P) (A S : F) (pa : primes A) (ps : primes S) :
    dens P A S = ∑ B ∈ S.powerset, (-1:ℝ)^B.card * dens P (A ∪ B) ∅ := by
  induction S using Finset.induction_on generalizing A with
  | empty => simp
  | @insert p S hp ih =>
    have pp := ps p (mem_insert_self ..)
    have pt : primes S := fun i hi => ps i (mem_insert_of_mem hi)
    have pa' : primes (insert p A) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact pp
      exact pa i hi
    rw [dens_split P h A S p pa pt pp, ih A pa pt, ih (insert p A) pa' pt,
      sum_powerset_insert hp, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro B hb
    have he : p ∉ B := fun t => hp (mem_powerset.mp hb t)
    rw [card_insert_of_notMem he, pow_succ, union_insert, insert_union]
    ring

lemma coefficient_limit (h : HasLimits P) {d : ℕ → ℝ}
    (hd : ∀ m, Tendsto (ratio (pass P m)) atTop (𝓝 (d m))) (m : ℕ) :
    Tendsto (mainCoeff P m) atTop (𝓝 (d m)) := by
  have ps : primes (primesTo m) := fun _ hp => (mem_filter.mp hp).2
  have eq : d m = dens P ∅ (primesTo m) := by
    rw [dens, clear, (hd m).limUnder_eq]
  rw [eq, expand_density P h ∅ _ (by simp [primes]) ps]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ((modN (primesTo m) : ℕ) : ℝ)] with Z hZ
  have ht : limited m Z = (primesTo m).powerset := by
    apply filter_true_of_mem
    intro A hA
    have hdvd : modN A ∣ modN (primesTo m) :=
      prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hA)
    have hn : 0 < modN (primesTo m) := prod_pos fun i hi => (ps i hi).pos
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hn hdvd)).trans hZ
  simp only [mainCoeff, ht, empty_union]

-- For fixed X any failed reduction is detected by level 3 floor(X).
lemma count_limit (X : ℝ) :
    Tendsto (fun m => count (pass P m) X) atTop (𝓝 (count (gen P) X)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (3 * ⌊X⌋₊)] with m hm
  unfold count
  congr 2
  apply filter_congr
  intro p hp
  refine ⟨gen_pass P, ?_⟩
  rintro ⟨pp,hd,Q,hq,h⟩
  let : Fact p.Prime := ⟨pp⟩
  let := ptFinite W p
  refine ⟨pp,hd,Q,hq,?_⟩
  by_contra hn
  have hnle : (comb Q).range.index ≤ 3*p :=
    (Nat.le_mul_of_pos_right _ (show 0 < Nat.card (comb Q).range from Nat.card_pos)).trans
      ((comb Q).range.index_mul_card.le.trans (Tail.points_card W p))
  exact (large_index Q m h hn).not_ge (hnle.trans
    ((Nat.mul_le_mul_left 3 (mem_Icc.mp (mem_filter.mp hp).1).2).trans hm))

theorem asymptotic [(Artin.Rational W).IsElliptic] (hr : 7 ≤ r) (hi : Artin.Free P)
    (psi : IdealCount.DegreeInput) {d : ℕ → ℝ} {D : ℝ}
    (hd : ∀ m, Tendsto (ratio (pass P m)) atTop (𝓝 (d m))) (hD : Tendsto d atTop (𝓝 D)) :
    ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      |count (gen P) X - D * li X| ≤ C*X^(1-saving r+ε) := by
  intro ε hε
  have h := uniform_assemble (r := r) (G := fun m => count (pass P m)) (by exact_mod_cast hr)
    (coefficient_limit P (all_limits P (by omega) hi) hd) (approximate P hr hi psi)
  obtain ⟨C,X₀,hc,hb⟩ := h ε hε
  refine ⟨C,X₀,hc,fun X hx => ?_⟩
  exact le_of_tendsto ((count_limit P X).sub (hD.mul_const (li X))).abs
    (Eventually.of_forall (hb X hx))

end Cutoff
end
