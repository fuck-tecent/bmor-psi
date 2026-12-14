import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserUpperDensity

/- TwoRosserRate -/
section

/- A rational majorant for the second interval of the dimension-one upper sieve.
   The Suzuki factor and its normalization use the Jurkat–Richert source
   contract and Dyadic2k.RI.rosserSieveAmplitude_eq. -/

namespace Lin2.Rosser
noncomputable section

open Set MeasureTheory
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

def price (s : ℝ) : ℝ :=
  let x := s - 3
  1 + 9 * x ^ 2 / (36 + 24 * x + x ^ 2)

theorem price_pos {s : ℝ} (hl : 3 ≤ s) : 0 < price s := by
  have hx : 0 ≤ s - 3 := sub_nonneg.mpr hl
  dsimp [price]
  positivity

private def den (x : ℝ) := 36 + 24 * x + x ^ 2
private def prim (x : ℝ) := 9 * x ^ 2 / den x
private def slope (x : ℝ) := 216 * x * (x + 3) / den x ^ 2
private def gap (x : ℝ) :=
  216 * x * (x + 3) * (2 + x) / den x ^ 2 - Real.log (1 + x)
private def diffGap (x : ℝ) :=
  x ^ 3 * (3456 + 972 * x - 288 * x ^ 2 - x ^ 3) / ((1 + x) * den x ^ 3)

private theorem den_pos {x : ℝ} (hx : 0 ≤ x) : 0 < den x := by
  unfold den
  positivity

private theorem deriv_den (x : ℝ) : HasDerivAt den (24 + 2*x) x := by
  have h := hasDerivAt_id' x
  refine (((h.const_mul 24).const_add 36).add (h.pow 2)).congr_deriv ?_
  ring

private theorem deriv_prim {x : ℝ} (hx : 0 ≤ x) : HasDerivAt prim (slope x) x := by
  refine ((((hasDerivAt_id' x).pow 2).const_mul 9).div (deriv_den x)
    (den_pos hx).ne').congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold slope den
  ring

private theorem deriv_gap {x : ℝ} (hx : 0 ≤ x) : HasDerivAt gap (diffGap x) x := by
  have h := hasDerivAt_id' x
  have hn := ((h.const_mul 216).mul (h.add_const 3)).mul (h.const_add 2)
  have hd := den_pos hx
  have hp : 0 < 1+x := by positivity
  refine ((hn.div ((deriv_den x).pow 2) (pow_ne_zero 2 hd.ne')).sub
    ((h.const_add 1).log hp.ne')).congr_deriv ?_
  simp only [Pi.pow_apply, Pi.mul_apply]
  unfold diffGap
  field_simp
  unfold den
  ring

private theorem slope_le {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 2) :
    Real.log (1+x) / (2+x) ≤ slope x := by
  have hm : MonotoneOn gap (Icc 0 2) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := diffGap) (convex_Icc _ _) ?_ ?_ ?_
    · exact fun u h => (deriv_gap h.1).continuousAt.continuousWithinAt
    · exact fun u h => (deriv_gap (interior_subset h).1).hasDerivWithinAt
    · intro u h
      obtain ⟨hu₀, hu₂⟩ := mem_Icc.mp (interior_subset h)
      have hq : 0 ≤ 3456 + 972*u - 288*u^2 - u^3 := by
        have h2 : u ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr
        have h3 : u ^ 3 ≤ (2 : ℝ) ^ 3 := by gcongr
        linarith
      have hd := den_pos hu₀
      unfold diffGap
      positivity
  have hz := hm (left_mem_Icc.mpr (by norm_num)) ⟨hx,hu⟩ hx
  rw [show gap 0 = 0 by simp [gap]] at hz
  rw [div_le_iff₀ (by positivity : 0 < 2 + x)]
  unfold slope
  rw [div_mul_eq_mul_div]
  exact sub_nonneg.mp hz

private theorem primitive_upper {s : ℝ} (hl : 3 ≤ s) (hu : s ≤ 5) :
    (∫ t in (2:ℝ)..(s-1), Real.log (t-1) / t) ≤ prim (s-3) := by
  have h0 : 0 ≤ s - 3 := by linarith
  have ht := intervalIntegral.integral_comp_add_left (a := 0) (b := s - 3)
    (fun t : ℝ => Real.log (t - 1) / t) 2
  simp only [show ∀ x : ℝ, 2+x-1 = 1+x by intro x; ring, add_zero,
    show 2+(s-3) = s-1 by ring] at ht
  rw [← ht]
  have hi {x : ℝ} (hx : x ∈ uIcc 0 (s-3)) : 0 ≤ x := by
    rw [uIcc_of_le h0] at hx
    exact hx.1
  have hf : IntervalIntegrable (fun x : ℝ => Real.log (1+x) / (2+x)) volume 0 (s-3) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have h := hi hx
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := positivity)
  have hg : IntervalIntegrable slope volume 0 (s-3) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    have h := hi hx
    unfold slope den
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := positivity)
  refine (intervalIntegral.integral_mono_on h0 hf hg
    (fun x hx => slope_le hx.1 (by linarith only [hx.2, hu]))).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun _ hx => deriv_prim (hi hx)) hg]
  simp [prim]

theorem upper {s : ℝ} (hl : 3 ≤ s) (hu : s ≤ 4) :
    suzukiContinuousUpperFactor s ≤
      2 * Real.exp Real.eulerMascheroniConstant / s * price s := by
  have h5 : s ≤ 5 := by linarith
  rw [suzukiContinuousUpperFactor_eq_second_source_formula
    jr1965Section13HatSourceContract hl h5, Dyadic2k.RI.rosserSieveAmplitude_eq]
  have hs : 0 < s := by linarith
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (primitive_upper hl h5)) (by positivity)

end
end Lin2.Rosser

end

/- TwoRosserProdDefs -/
section

open Finset

namespace Lin2.Rosser

def allowed (B z : ℕ) : Finset ℕ :=
  (Icc 1 z).filter fun p => p.Prime ∧ ¬ p ∣ B

end Lin2.Rosser

end

/- TwoRosserWeight -/
section

/-! Rosser weights excluding the primes dividing the given even integer.
The pointwise inequality and support use Dyadic2k.RI.RosserPointwise and
Dyadic2k.RI.WholeRosser. -/

namespace Lin2.Rosser
noncomputable section

open Finset Dyadic2k.RI

def cost (α s : ℝ) : ℝ := max 4 (2 / (α * s)) * price s

def weight (B z D : ℕ) : ArithmeticFunction ℝ := rosserArithmeticWeight (allowed B z) D true

theorem abs_weight (B z D d : ℕ) : |weight B z D d| ≤ 1 :=
  rosserArithmeticWeight_abs_le_one _ _ _ _

theorem allowed_gt_two {B z : ℕ} (he : 2 ∣ B) (p : ℕ) (hp : p ∈ allowed B z) :
    p.Prime ∧ 2 < p := by
  have h := (mem_filter.mp hp).2
  exact ⟨h.1, h.1.two_le.lt_of_ne (fun e => h.2 (e ▸ he))⟩

theorem support {B z D d : ℕ} (he : 2 ∣ B) (h : weight B z D d ≠ 0) :
    0 < d ∧ Odd d ∧ d < D ∧ Squarefree d ∧ d.Coprime B ∧
      ∀ p ∈ d.primeFactors, p ≤ z := by
  have hp := allowed_gt_two (z := z) he
  obtain ⟨hd, ho, hD, hsub⟩ := rosserArithmeticWeight_support (allowed B z) D true
    (fun p h => ⟨(hp p h).1, (hp p h).1.odd_of_ne_two (hp p h).2.ne'⟩) h
  have hs : Squarefree (∏ p ∈ allowed B z, p) := by
    have hsf := Nat.squarefree_prod_primeFactors (∏ p ∈ allowed B z, p)
    rwa [Nat.primeFactors_prod (fun p h => (hp p h).1)] at hsf
  have hn : 0 < d := Nat.pos_of_mem_divisors hd
  refine ⟨hn, ho, hD, hs.squarefree_of_dvd (Nat.mem_divisors.mp hd).1, ?_, ?_⟩
  · exact Nat.coprime_of_dvd fun p hp' hd' =>
      (mem_filter.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp', hd', hn.ne'⟩))).2.2
  · exact fun p hp' => (mem_Icc.mp (mem_filter.mp (hsub hp')).1).2

theorem pointwise {B z D m : ℕ} (he : 2 ∣ B) (hz : z < D) (hD : 1 < D) (hm : 0 < m) :
    (if ∀ p ∈ allowed B z, ¬ p ∣ m then (1 : ℝ) else 0) ≤
      ∑ d ∈ oddModuli D, if d ∣ m then weight B z D d else 0 := by
  have h := (rosser_divisor_sum_sandwich (allowed B z) D hm.ne'
    (fun _ hp => (mem_filter.mp hp).2.1)
    (fun _ hp => ((mem_Icc.mp (mem_filter.mp hp).1).2).trans_lt hz) hD).2
  change _ ≤ ∑ d ∈ m.divisors, weight B z D d at h
  refine h.trans_eq ?_
  rw [← sum_filter]
  symm
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hm.ne'⟩) ?_
  intro d hd he'
  by_contra hn
  obtain ⟨hd₀, hodd, hdD, _⟩ := support he hn
  exact he' (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₀, hdD.le⟩, hodd⟩,
    (Nat.mem_divisors.mp hd).1⟩)

end
end Lin2.Rosser

end
