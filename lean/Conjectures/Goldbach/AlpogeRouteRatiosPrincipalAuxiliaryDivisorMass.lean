import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/- Reuses the finite-set reindexing and telescoping proof from our accepted
AlpogeRouteRatiosPrincipalPositiveDivisorBudget (submission ec21bbe9). -/
open Finset
namespace AuxDivisorMass
noncomputable section

def Good (p : ℕ) : Prop := p.Prime ∧ 2 < p
instance (p : ℕ) : Decidable (Good p) := inferInstanceAs (Decidable (_ ∧ _))
def b (p : ℕ) : ℝ := if Good p then 2/((p:ℝ)-2) else 0
def f (p : ℕ) : ℝ := b p / (p:ℝ)
def r (s : Finset ℕ) : ℕ := ∏ p ∈ s, p
def B (s : Finset ℕ) : ℝ := ∏ p ∈ s, b p
def coeff (d : ℕ) : ℝ := if Odd d ∧ Squarefree d then ∏ p ∈ d.primeFactors, (2:ℝ)/((p:ℝ)-2) else 0

theorem b_nonneg (p : ℕ) : 0 ≤ b p := by
  unfold b
  split_ifs with hp
  · have h : (2:ℝ)<p := by exact_mod_cast hp.2
    positivity
  · rfl

theorem f_nonneg (p : ℕ) : 0 ≤ f p := div_nonneg (b_nonneg p) (Nat.cast_nonneg p)
theorem B_nonneg (s : Finset ℕ) : 0 ≤ B s := prod_nonneg fun p _ => b_nonneg p

theorem good_of_odd {d p : ℕ} (ho : Odd d) (hp : p ∈ d.primeFactors) : Good p := by
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  refine ⟨hp',lt_of_le_of_ne hp'.two_le ?_⟩
  rintro rfl
  obtain ⟨k,hk⟩ := ho
  omega

theorem coeff_nonneg (d : ℕ) : 0 ≤ coeff d := by
  unfold coeff
  split_ifs with hd
  · apply prod_nonneg
    intro p hp
    have hr : (2:ℝ)<p := by exact_mod_cast (good_of_odd hd.1 hp).2
    positivity
  · rfl

theorem B_div (s : Finset ℕ) : B s/(r s:ℝ) = ∏ p ∈ s, f p := by
  simp only [B,r,Nat.cast_prod,f,prod_div_distrib]

private def level (n : ℕ) := 2*((n-2)/2)+1
private def cap (n : ℕ) : ℝ := 1/(level n:ℝ)
private theorem level_pos (n : ℕ) : 0 < level n := by unfold level; omega
private theorem cap_nonneg (n : ℕ) : 0 ≤ cap n := by unfold cap; positivity

private theorem step (p : ℕ) : f p ≤ cap p-cap (p+1) := by
  by_cases h : Good p
  · have ho := h.1.odd_of_ne_two (by have := h.2; omega)
    obtain ⟨k,hk⟩ := ho
    have hg := h.2
    have he : level (p+1)=p := by unfold level; omega
    have hb : level p+2=p := by unfold level; omega
    have hp : (2:ℝ)<p := by exact_mod_cast hg
    have hr : (level p:ℝ)=(p:ℝ)-2 := by
      have hh : (level p:ℝ)+2=p := by exact_mod_cast hb
      linarith
    rw [f,b,if_pos h,cap,cap,he,hr]
    apply le_of_eq
    field_simp [show (p:ℝ)-2 ≠ 0 by linarith, show (p:ℝ)≠0 by linarith]
    <;> ring
  · rw [f,b,if_neg h,zero_div]
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le
    · exact_mod_cast level_pos p
    · exact_mod_cast (show level p ≤ level (p+1) by unfold level; omega)

theorem sum_f (s : Finset ℕ) : ∑ p ∈ s, f p ≤ 1 := by
  have hh (n : ℕ) : ∑ p ∈ range n, f p ≤ 1-cap n := by
    induction n with
    | zero => norm_num [cap,level]
    | succ n ih =>
      rw [sum_range_succ]
      linarith only [ih,step n]
  let n := s.sup id + 1
  have hsub : s ⊆ range n := fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => f_nonneg p)).trans
    ((hh n).trans (by linarith only [cap_nonneg n]))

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
    coeff (decode s)/(decode s:ℝ) = ∏ p ∈ s.val, f p := by
  have hsq := Nat.squarefree_prod_primeFactors (decode s)
  rw [factors] at hsq
  have ho : Odd (decode s) := odd_r s.property
  rw [coeff,if_pos ⟨ho,hsq⟩,factors]
  change (∏ p ∈ s.val, 2/((p:ℝ)-2)) / ((∏ p ∈ s.val, p : ℕ):ℝ) = _
  rw [Nat.cast_prod,←prod_div_distrib]
  exact prod_congr rfl fun p hp => by simp [f,b,s.property p hp]


theorem bound : Summable (fun n : ℕ => coeff n/(n:ℝ)) ∧
    (∑' n : ℕ, coeff n/(n:ℝ)) ≤ Real.exp 1 := by
  classical
  let g := fun s : Finset ℕ => ∏ p ∈ s, f p
  have hn (s : Finset ℕ) : 0 ≤ g s := prod_nonneg fun p _ => f_nonneg p
  have hb (T : Finset (Finset ℕ)) : ∑ s ∈ T, g s ≤ Real.exp 1 := by
    let U := T.biUnion id
    have ht : T ⊆ U.powerset := fun s hs => mem_powerset.mpr (subset_biUnion_of_mem id hs)
    calc
      _ ≤ ∑ s ∈ U.powerset, g s := sum_le_sum_of_subset_of_nonneg ht (fun s _ _ => hn s)
      _ = ∏ p ∈ U, (1+f p) := (prod_one_add U).symm
      _ ≤ _ := (Real.prod_one_add_le_exp_sum U f_nonneg).trans (Real.exp_le_exp.mpr (sum_f U))
  have hg : Summable g := summable_of_sum_le hn hb
  let z := ∑' s, g s
  have hs : HasSum (fun s : Sets => g s.val) z := by
    refine (Subtype.val_injective.hasSum_iff (g:=fun s : Sets => s.val) (f:=g) ?_).mpr hg.hasSum
    intro s h
    have hh : ¬ ∀ p ∈ s, Good p := fun hs => h ⟨⟨s,hs⟩,rfl⟩
    push_neg at hh
    obtain ⟨p,hp,hb⟩ := hh
    exact prod_eq_zero hp (by simp [f,b,hb])
  have ha : HasSum (fun d : ℕ => coeff d/(d:ℝ)) z := by
    apply (inj.hasSum_iff (f:=fun d : ℕ => coeff d/(d:ℝ)) ?_).mp
    · exact hs.congr_fun decode_term
    · intro d hd
      by_cases h : Odd d ∧ Squarefree d
      · exfalso
        apply hd
        exact ⟨⟨d.primeFactors,fun p hp => good_of_odd h.1 hp⟩,Nat.prod_primeFactors_of_squarefree h.2⟩
      · simp [coeff,h]
  exact ⟨ha.summable,ha.tsum_eq.trans_le (hg.tsum_le_of_sum_le hb)⟩

end
end AuxDivisorMass

theorem Conjectures.Goldbach.AlpogeRouteRatiosPrincipalAuxiliaryDivisorMass : (by
  classical
  exact
    let b : ℕ → ℝ := fun n =>
      if Odd n ∧ Squarefree n then
        ∏ p ∈ n.primeFactors, (2 : ℝ)/((p : ℝ)-2)
      else 0
    Summable (fun n : ℕ => b n/(n : ℝ)) ∧
      (∑' n : ℕ, b n/(n : ℝ)) ≤ Real.exp 1) := by
  exact AuxDivisorMass.bound
