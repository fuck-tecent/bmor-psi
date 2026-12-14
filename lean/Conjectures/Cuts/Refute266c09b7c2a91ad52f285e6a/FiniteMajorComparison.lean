import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.PeriodicArcPartition
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ArcApproxIntegral
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAdditiveNumberTheoryGoldbach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Finset AnalyticNumberTheory.AdditiveNumberTheory
open scoped Interval
namespace SignedArcs

noncomputable def windowKernel (W : ℝ → ℂ) (X : ℝ) (n : ℤ) (h : ℝ) : ℂ :=
  ∫ v in (-h)..h, W v^2*e (-(n:ℝ)*(v/X))

noncomputable def principalCoefficient (m : ℕ → ℂ) (n : ℤ) (q : ℕ) : ℂ :=
  (m q)^2*ramanujanSum q (-n)

theorem finite_major_comparison (N : ℕ) (r : ℕ → ℝ) (S W : ℝ → ℂ)
    (hS : Continuous S) (hW : Continuous W) (hp : Function.Periodic S 1)
    (m : ℕ → ℂ) (n : ℤ) {X K E C : ℝ}
    (hX : 0<X) (hK : 0<K) (hN : (N:ℝ)≤K) (hwide : 4*K^2<X)
    (hE : 0≤E) (hC : 0≤C) (hc : ∀ v, ‖W v‖≤C)
    (hr : ∀ q, 1≤q → q≤N → 0≤r q ∧ r q < 1/(q:ℝ) ∧ r q ≤ 2*K/((q:ℝ)*X))
    (hm : ∀ q, 1≤q → q≤N → ‖m q‖≤1)
    (happrox : ∀ q∈Icc 1 N, ∀ a∈coprimeResidues q,
      ∀ t∈Set.Icc ((a:ℝ)/q-r q) ((a:ℝ)/q+r q),
      ‖S t-m q*((X:ℂ)*W (X*(t-(a:ℝ)/q)))‖≤E) :
    ‖(∫ t in Set.Ioc (0:ℝ) 1 ∩ {t : ℝ | ∃ q a : ℕ, 1≤q ∧ q≤N ∧ a≤q ∧ a.Coprime q ∧
      |t-(a:ℝ)/(q:ℝ)|≤r q}, S t^2*e (-(n:ℝ)*t)) -
      (X:ℂ)*(∑ q∈Icc 1 N, principalCoefficient m n q*windowKernel W X n (X*r q))‖ ≤
      E*(2*(X*C)+E)*(4*K^2/X) := by
  let f : ℝ → ℂ := fun t => S t^2*e (-(n:ℝ)*t)
  have hf : Continuous f := (hS.pow 2).mul
    (continuous_e.comp (continuous_const.mul continuous_id))
  have hfp : Function.Periodic f 1 := by
    have hphase : Function.Periodic (fun t : ℝ => e (-(n:ℝ)*t)) 1 := by
      simpa only [Int.cast_neg,mul_comm] using e_periodic_mul_int (-n)
    intro t
    unfold f
    have hpt := hphase t
    change e (-(n:ℝ)*(t+1)) = e (-(n:ℝ)*t) at hpt
    rw [hp t,hpt]
  have hdisj := arcPairs_pairwise_disjoint r hK hN hwide
    (fun q hq hqN => (hr q hq hqN).2.2)
  change ‖(∫ t in _, f t) - _‖ ≤ _
  rw [integral_unit_periodic_arcs N r f hf hfp
    (fun q hq hqN => ⟨(hr q hq hqN).1,(hr q hq hqN).2.1⟩) hdisj]
  let G : ℕ → ℕ → ℂ := fun q a =>
    (X:ℂ)*m q^2*e (-(n:ℝ)*((a:ℝ)/q)) * windowKernel W X n (X*r q)
  have hmain : (X:ℂ)*(∑ q∈Icc 1 N, principalCoefficient m n q*windowKernel W X n (X*r q)) =
      ∑ q∈Icc 1 N, ∑ a∈coprimeResidues q, G q a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    simp only [principalCoefficient,ramanujanSum,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro a _
    have he : e ((a:ℝ)*((-n:ℤ):ℝ)/(q:ℝ)) = e (-(n:ℝ)*((a:ℝ)/q)) := by
      congr 1
      push_cast
      ring
    rw [he]
    unfold G
    ring
  rw [hmain,← Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  let B := E*(2*(X*C)+E)
  have hB : 0≤B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ q∈Icc 1 N, B*(4*K/X) := by
      apply sum_le_sum
      intro q hq
      rw [← Finset.sum_sub_distrib]
      apply (norm_sum_le ..).trans
      have hq₁ := (mem_Icc.mp hq).1
      have hqN := (mem_Icc.mp hq).2
      have hqr : (0:ℝ)<q := by exact_mod_cast hq₁
      have hw := (hr q hq₁ hqN).1
      have hwin (a : ℕ) (ha : a∈coprimeResidues q) :
          ‖(∫ t in ((a:ℝ)/q-r q)..((a:ℝ)/q+r q), f t) - G q a‖ ≤ B*(2*r q) := by
        have hpos : 0≤X*r q := by positivity
        have hlo : -(X*r q)≤X*r q := by linarith
        have hl : (a:ℝ)/q+(-(X*r q))/X=(a:ℝ)/q-r q := by
          rw [neg_div,mul_div_cancel_left₀ _ hX.ne']; ring
        have hh : (a:ℝ)/q+(X*r q)/X=(a:ℝ)/q+r q := by
          rw [mul_div_cancel_left₀ _ hX.ne']
        have H := normalized_arc_approximation S W hS hW (m q) X ((a:ℝ)/q) (n:ℝ)
          (-(X*r q)) (X*r q) E C hX hlo hE hC (hm q hq₁ hqN) hc
          (by rw [hl,hh]; exact happrox q hq a ha)
        rw [hl,hh] at H
        have hnum : (X*r q - -(X*r q))/X = 2*r q := by
          field_simp [hX.ne']
          ring
        simpa only [f,G,windowKernel,B,hnum] using H
      have hcount : ((coprimeResidues q).card:ℝ)≤q := by
        have H := card_filter_le (s:=range q) (p:=fun a => a.Coprime q)
        have hh : (coprimeResidues q).card≤q := by simpa [coprimeResidues] using H
        exact_mod_cast hh
      calc
        _ ≤ ∑ _a∈coprimeResidues q, B*(2*r q) := sum_le_sum hwin
        _ = ((coprimeResidues q).card:ℝ)*(B*(2*r q)) := by simp
        _ ≤ (q:ℝ)*(B*(2*r q)) := mul_le_mul_of_nonneg_right hcount (by positivity)
        _ ≤ B*(4*K/X) := by
          have hR := (hr q hq₁ hqN).2.2
          have hh := (le_div_iff₀ (mul_pos hqr hX)).1 hR
          have hf : (q:ℝ)*(2*r q)≤4*K/X := by
            apply (le_div_iff₀ hX).2
            nlinarith only [hh]
          calc _ = B*((q:ℝ)*(2*r q)) := by ring
               _ ≤ _ := mul_le_mul_of_nonneg_left hf hB
    _ = (N:ℝ)*(B*(4*K/X)) := by simp
    _ ≤ K*(B*(4*K/X)) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by dsimp [B]; ring

end SignedArcs
