import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArcPartition
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.WrapArc
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.PrimeWindowCore
import Mathlib.Tactic.Linarith

open MeasureTheory Finset AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval
namespace SignedArcs

theorem sum_clipped_equals_periodic (N : ℕ) (r : ℕ → ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) (hp : Function.Periodic f 1)
    (hr : ∀ q, 1≤q → q≤N → 0≤r q ∧ r q < 1/(q:ℝ)) :
    (∑ p ∈ arcPairs N, ∫ t in
      (max 0 ((p.2:ℝ)/p.1-r p.1))..(min 1 ((p.2:ℝ)/p.1+r p.1)), f t) =
    ∑ q∈Icc 1 N, ∑ a∈coprimeResidues q,
      ∫ t in ((a:ℝ)/q-r q)..((a:ℝ)/q+r q), f t := by
  classical
  unfold arcPairs
  rw [Finset.sum_filter,Finset.sum_product]
  apply sum_congr rfl
  intro q hq
  simp only [← Finset.sum_filter]
  have hq1 := (mem_Icc.mp hq).1
  have hqN := (mem_Icc.mp hq).2
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq1
  have hR := hr q hq1 hqN
  by_cases h1 : q=1
  · subst q
    have hF : ((Finset.range (N+1)).filter (fun a => a≤1 ∧ a.Coprime 1)) = {0,1} := by
      ext a
      simp [mem_filter,mem_range]
      omega
    have hC : coprimeResidues 1 = {0} := by simp [coprimeResidues]
    rw [hF,hC,Finset.sum_insert (by simp),Finset.sum_singleton,Finset.sum_singleton]
    have hw0 : 0≤r 1 := hR.1
    have hw1 : r 1<1 := by simpa using hR.2
    simp only [Nat.cast_zero,Nat.cast_one,zero_div,div_one,zero_sub,zero_add,one_div]
    rw [max_eq_left (by linarith : -r 1≤0),min_eq_right hw1.le,
      max_eq_right (by linarith : 0≤1-r 1),min_eq_left (by linarith : 1≤1+r 1)]
    rw [add_comm]
    exact (wrap_unit_arc f hf hp (r 1)).symm
  · have hF : ((Finset.range (N+1)).filter (fun a => a≤q ∧ a.Coprime q)) = coprimeResidues q := by
      ext a
      simp only [Finset.mem_filter,mem_range,coprimeResidues]
      constructor
      · rintro ⟨_,ha,hc⟩
        refine ⟨lt_of_le_of_ne ha (fun he => ?_),hc⟩
        subst a
        exact h1 (by simpa [Nat.Coprime] using hc)
      · rintro ⟨ha,hc⟩
        exact ⟨by omega,ha.le,hc⟩
    rw [hF]
    apply sum_congr rfl
    intro a ha
    obtain ⟨ha,hc⟩ := mem_filter.mp ha
    rw [mem_range] at ha
    have han : 1≤a := by
      by_contra! hn
      have hh : a=0 := by omega
      subst a
      exact h1 (by simpa using hc)
    have han' : (1:ℝ)≤a := by exact_mod_cast han
    have ha' : (a:ℝ)+1≤q := by exact_mod_cast (show a+1≤q by omega)
    have hlo := hR.2.trans_le (div_le_div_of_nonneg_right han' hq0.le)
    have hhi : (a:ℝ)/q+r q≤1 := by
      apply le_trans (add_le_add_right hR.2.le _)
      rw [← add_div]
      exact (div_le_iff₀ hq0).2 (by linarith)
    rw [max_eq_right (sub_nonneg.mpr hlo.le), min_eq_right hhi]

theorem integral_unit_periodic_arcs (N : ℕ) (r : ℕ → ℝ) (f : ℝ → ℂ)
    (hf : Continuous f) (hp : Function.Periodic f 1)
    (hr : ∀ q, 1≤q → q≤N → 0≤r q ∧ r q < 1/(q:ℝ))
    (hd : (↑(arcPairs N) : Set (ℕ×ℕ)).PairwiseDisjoint (closedRationalArc r)) :
    (∫ t in Set.Ioc (0:ℝ) 1 ∩ {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤N ∧ a≤q ∧ a.Coprime q ∧
      |t-(a:ℝ)/(q:ℝ)|≤r q}, f t) =
    ∑ q∈Icc 1 N, ∑ a∈coprimeResidues q,
      ∫ t in ((a:ℝ)/q-r q)..((a:ℝ)/q+r q), f t := by
  rw [integral_unit_arcPairs N r f hf (fun q hq hN => (hr q hq hN).1) hd]
  exact sum_clipped_equals_periodic N r f hf hp hr

end SignedArcs
