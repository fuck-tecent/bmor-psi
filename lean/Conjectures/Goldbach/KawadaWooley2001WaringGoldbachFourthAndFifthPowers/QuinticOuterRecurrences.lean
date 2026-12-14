import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticVaughanDissection
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticInnerRecurrences

noncomputable section
namespace KawadaWooley.QuinticDavenport
open Finset MeasureTheory Filter QuarticRanges KawadaQuinticMoments KawadaQuinticIntegral
open AnalyticNumberTheory.AdditiveNumberTheory
open KawadaWooley.QuinticPruning (integerRanges)
open QuinticVaughanShift (core shortKernel)
open scoped Classical

/-- The remaining central-arc contribution for each of the five outer
stages of Kawada–Wooley’s Lemma 6.1. -/
def coreMass (P : ℝ) (j : ℕ) :=
  let Q := rangeSize P j
  let W := 288*Q^(4+1/8:ℝ)
  ∫ α in core Q W, ‖shortKernel Q W α‖*‖box (paperTail P (j+1) (10-j)) α‖^2

private theorem tail_exponents {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 5) (i : Fin (10-j)) :
    0 ≤ KawadaQuinticIntegral.rangeExponent (min (j+1+i.val) 9) ∧
    5*KawadaQuinticIntegral.rangeExponent (min (j+1+i.val) 9) ≤
      KawadaQuinticIntegral.rangeExponent j*(4+1/8) := by
  interval_cases j <;> fin_cases i <;> norm_num [KawadaQuinticIntegral.rangeExponent]

/-- With all far arcs estimated unconditionally, the actual difference from
the expected mean is bounded by the explicitly defined central-arc mass. -/
theorem five_outer_recurrences {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ,0 < C ∧ ∀ (j : ℕ),1 ≤ j → j ≤ 5 → ∀ᶠ P : ℝ in atTop,
      tailMean P j (10-j+1) ≤ C*(rangeSize P j)^(1+ε)*tailMean P (j+1) (10-j)+coreMass P j := by
  obtain ⟨C,hC,hs⟩ := QuinticVaughanShift.outer_arc_step hε
  refine ⟨C,hC,?_⟩
  intro j hj hj'
  have he : 0 < KawadaQuinticIntegral.rangeExponent j := by
    interval_cases j <;> norm_num [KawadaQuinticIntegral.rangeExponent]
  filter_upwards [eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop he).eventually_ge_atTop 2] with P hP hQ
  let Q := rangeSize P j
  let W := 288*Q^(4+1/8:ℝ)
  let A := paperTail P (j+1) (10-j)
  let B := Fintype.piFinset A
  let φ (z : Fin (10-j) → ℕ) := ∑ i, (z i:ℤ)^5
  have hp : 0 < P := zero_lt_one.trans_le hP
  have hq : 0 < Q := by dsimp [Q,rangeSize];positivity
  have hg (z) (hz : z ∈ B) : 0 ≤ (φ z:ℝ) ∧ (φ z:ℝ) ≤ W := by
    dsimp only [φ]
    push_cast
    refine ⟨by positivity,?_⟩
    have hsingle (i : Fin (10-j)) : (z i:ℝ)^5 ≤ 32*Q^(4+1/8:ℝ) := by
      let e := KawadaQuinticIntegral.rangeExponent (min (j+1+i.val) 9)
      have hx : (z i:ℝ) ≤ 2*P^e := by
        have h := (mem_Ioc.mp (Fintype.mem_piFinset.mp hz i)).2
        exact (show (z i:ℝ) ≤ ((⌊2*P^e⌋₊:ℕ):ℝ) by exact_mod_cast h).trans
          (Nat.floor_le (by positivity))
      calc
        _ ≤ (2*P^e)^5 := pow_le_pow_left₀ (by positivity) hx _
        _ = 32*P^(e*5) := by rw [mul_pow,←Real.rpow_mul_natCast hp.le];norm_num
        _ ≤ 32*P^(KawadaQuinticIntegral.rangeExponent j*(4+1/8)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.rpow_le_rpow_of_exponent_le hP
          dsimp [e]
          linarith only [(tail_exponents hj hj' i).2]
        _ = _ := by rw [Real.rpow_mul hp.le];rfl
    calc
      _ ≤ ∑ _ : Fin (10-j), 32*Q^(4+1/8:ℝ) := sum_le_sum (fun i _ => hsingle i)
      _ = ((10-j:ℕ):ℝ)*32*Q^(4+1/8:ℝ) := by simp [mul_assoc]
      _ ≤ W := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hn : ((10-j:ℕ):ℝ) ≤ 9 := by exact_mod_cast (show 10-j ≤ 9 by omega)
        linarith
  have hspan : ∀ u ∈ B,∀ v ∈ B,|((φ u-φ v:ℤ):ℝ)| ≤ W := by
    intro u hu v hv
    obtain ⟨hu₁,hu₂⟩ := hg u hu
    obtain ⟨hv₁,hv₂⟩ := hg v hv
    rw [Int.cast_sub,abs_le];constructor <;> linarith
  have h := hs B (fun _ => 1) φ Q W hQ (by dsimp [W];positivity) le_rfl hspan
  have hquad x : genExpSum (fun _ => 1) φ B x=box A x := (box_fifth_phase ..).symm
  dsimp only at h
  simp_rw [hquad] at h
  rw [tail_successor,min_eq_left (by omega : j ≤ 9)]
  exact h

end KawadaWooley.QuinticDavenport
