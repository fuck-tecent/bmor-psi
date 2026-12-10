import Conjectures.Goldbach.AlpogeRouteRatiosPrincipalPositiveDivisorBudget.Local
open Finset
namespace PositiveDivisors
noncomputable section

private def loc (p : ℕ) : ℝ := if Good p then (1/((p:ℝ)-2))/(p:ℝ) else 0

private theorem loc_bounds (p : ℕ) : 0 ≤ loc p ∧ loc p ≤ f p := by
  by_cases h : Good p
  · have hp : (2:ℝ)<p := by exact_mod_cast h.2
    simp only [loc,f,b,if_pos h]
    exact ⟨by positivity,div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) (by linarith)) (Nat.cast_nonneg _)⟩
  · simp [loc,f,b,h]

private abbrev Sets := {s : Finset ℕ // ∀ p ∈ s, Good p}
private def decode (s : Sets) := r s.val
private theorem factors (s : Sets) : (decode s).primeFactors=s.val :=
  Nat.primeFactors_prod fun p hp => (s.property p hp).1
private theorem inj : Function.Injective decode := by
  intro s t he
  apply Subtype.ext
  rw [← factors s,← factors t,he]

private theorem odd_r {s : Finset ℕ} (hs : ∀ p ∈ s, Good p) : Odd (r s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r]
  | insert p t hpt ih =>
    have hp := hs p (mem_insert_self _ _)
    rw [r,prod_insert hpt]
    exact (hp.1.odd_of_ne_two hp.2.ne').mul (ih fun q hq => hs q (mem_insert_of_mem hq))

private theorem decode_term (s : Sets) :
    a (decode s)/(decode s:ℝ) = ∏ p ∈ s.val, loc p := by
  have hsq := Nat.squarefree_prod_primeFactors (decode s)
  rw [factors] at hsq
  have ho : Odd (decode s) := odd_r s.property
  rw [a,if_pos ⟨ho,hsq⟩,factors]
  change (∏ p ∈ s.val, 1/((p:ℝ)-2)) / ((∏ p ∈ s.val, p : ℕ):ℝ) = _
  rw [Nat.cast_prod,←prod_div_distrib]
  exact prod_congr rfl fun p hp => (if_pos (s.property p hp)).symm

theorem euler :
    Summable (fun d : ℕ => a d/(d:ℝ)) ∧
      (∏' p : ℕ, if p.Prime ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1) *
        (∑' d : ℕ, a d/(d:ℝ)) = 1 := by
  classical
  have hl : Summable loc := summable_of_sum_le (c:=1) (fun p => (loc_bounds p).1)
    (fun s => (sum_le_sum fun p _ => (loc_bounds p).2).trans (sum_f s))
  let g := fun s : Finset ℕ => ∏ p ∈ s, loc p
  have hg : Summable g := summable_finsetProd_of_summable_nonneg (fun p => (loc_bounds p).1) hl
  let z := ∑' s, g s
  have hz : 0 < z := by
    have he : g ∅ = 1 := by simp [g]
    apply zero_lt_one.trans_le
    rw [← he]
    exact hg.le_tsum (∅ : Finset ℕ) (fun t _ => prod_nonneg fun p _ => (loc_bounds p).1)
  have hs : HasSum (fun s : Sets => g s.val) z := by
    refine (Subtype.val_injective.hasSum_iff (g:=fun s : Sets => s.val) (f:=g) ?_).mpr hg.hasSum
    intro s h
    have hh : ¬ ∀ p ∈ s, Good p := fun hs => h ⟨⟨s,hs⟩,rfl⟩
    push_neg at hh
    obtain ⟨p,hp,hb⟩ := hh
    exact prod_eq_zero hp (by simp [loc,hb])
  have ha : HasSum (fun d : ℕ => a d/(d:ℝ)) z := by
    apply (inj.hasSum_iff (f:=fun d : ℕ => a d/(d:ℝ)) ?_).mp
    · exact hs.congr_fun decode_term
    · intro d hd
      by_cases h : Odd d ∧ Squarefree d
      · exfalso
        apply hd
        exact ⟨⟨d.primeFactors,fun p hp => good_of_odd h.1 hp⟩,Nat.prod_primeFactors_of_squarefree h.2⟩
      · simp [a,h]
  have hprod : HasProd (fun p => 1+loc p) z := hasProd_one_add_of_hasSum_prod hg.hasSum
  have hc : HasProd (fun p : ℕ => if p.Prime ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1) z⁻¹ := by
    apply (hprod.inv₀ hz.ne').congr_fun
    intro p
    by_cases h : Good p
    · have hp : (2:ℝ)<p := by exact_mod_cast h.2
      rw [if_pos (show p.Prime ∧ 2<p from h),loc,if_pos h]
      have hpos : 0 < 1+(1/((p:ℝ)-2))/(p:ℝ) := by positivity
      field_simp [hpos.ne',show (p:ℝ)-1 ≠ 0 by linarith,show (p:ℝ)-2 ≠ 0 by linarith,
        show (p:ℝ)≠0 by linarith]
      <;> ring
    · simp only [if_neg (show ¬(p.Prime ∧ 2<p) from h),loc,if_neg h,add_zero,inv_one]
  exact ⟨ha.summable,by rw [hc.tprod_eq,ha.tsum_eq,inv_mul_cancel₀ hz.ne']⟩

end
end PositiveDivisors

