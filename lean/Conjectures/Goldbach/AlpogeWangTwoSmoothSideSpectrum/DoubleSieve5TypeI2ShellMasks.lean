import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSFourierDefs
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSBox
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

private alias wangPackAddPosOfPosOfNonneg := add_pos_of_pos_of_nonneg

/- DoubleSieve5TypeI2ShellMasks -/
section SourceDoubleSieve5TypeI2ShellMasks

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellMasks and ModelCountAux2 to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.ModelCount

open Finset

/-! ## Möbius sums -/

lemma sum_moebius_divisors (t : ℕ) :
    ∑ e ∈ t.divisors, ArithmeticFunction.moebius e = if t = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

lemma sum_moebius_divisors_real (t : ℕ) :
    ∑ e ∈ t.divisors, ((ArithmeticFunction.moebius e : ℤ) : ℝ) = if t = 1 then 1 else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (sum_moebius_divisors t)
  rw [Int.cast_sum] at h
  rw [h]
  split_ifs <;> simp

end WangDS.ModelCount

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

abbrev DivisorTriple := ℕ × ℕ × ℕ

def divisorTriples (q : ℕ) : Finset DivisorTriple :=
  q.divisors ×ˢ (q.divisors ×ˢ q.divisors)

def tripleProduct (d : DivisorTriple) : ℕ := d.1 * d.2.1 * d.2.2

def quotientMask (q : ℕ) (d : DivisorTriple) : DivisorTriple :=
  (q / d.1, q / d.2.1, q / d.2.2)

def exactBox (X : ℕ) (b : TwoSmoothBox) (q : ℕ) (d : DivisorTriple) : ℝ → ℂ :=
  maskedBox X b d (quotientMask q d)

theorem mem_divisorTriples {q : ℕ} [NeZero q] {d : DivisorTriple} :
    d ∈ divisorTriples q ↔ d.1 ∣ q ∧ d.2.1 ∣ q ∧ d.2.2 ∣ q := by
  simp [divisorTriples, NeZero.ne q]

theorem card_divisorTriples (q : ℕ) :
    (divisorTriples q).card = q.divisors.card ^ 3 := by
  simp only [divisorTriples, card_product]
  ring

theorem gcd_eq_iff_divided_coprime {q n d : ℕ} [NeZero q] (hdq : d ∣ q) :
    n.gcd q = d ↔ d ∣ n ∧ (n / d).Coprime (q / d) := by
  constructor
  · rintro rfl
    exact ⟨Nat.gcd_dvd_left _ _, Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ (NeZero.pos q))⟩
  · rintro ⟨hdn, hcop⟩
    calc
      n.gcd q = (d * (n / d)).gcd (d * (q / d)) := by
        rw [Nat.mul_div_cancel_left' hdn, Nat.mul_div_cancel_left' hdq]
      _ = d := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

theorem sum_exact_gcd {q : ℕ} [NeZero q] (n u v : ℕ) (z : ℂ) :
    (∑ d ∈ divisorTriples q,
      if n.gcd q = d.1 ∧ u.gcd q = d.2.1 ∧ v.gcd q = d.2.2 then z else 0) = z := by
  let d : DivisorTriple := (n.gcd q, u.gcd q, v.gcd q)
  have hd : d ∈ divisorTriples q :=
    mem_divisorTriples.mpr ⟨Nat.gcd_dvd_right .., Nat.gcd_dvd_right .., Nat.gcd_dvd_right ..⟩
  rw [sum_eq_single_of_mem d hd]
  · simp [d]
  · rintro ⟨i, j, k⟩ _ h
    apply ite_eq_right
    rintro ⟨rfl, rfl, rfl⟩
    exact h rfl

theorem boxSum_eq_sum_exact (X : ℕ) (b : TwoSmoothBox) (q : ℕ) [NeZero q] (α : ℝ) :
    boxSum X b α = ∑ d ∈ divisorTriples q, exactBox X b q d α := by
  unfold exactBox maskedBox boxSum boxSumWith
  simp only [quotientMask, and_true]
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.short)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.left)]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm (s := divisorTriples q) (t := dyad X b.right)]
  refine sum_congr rfl fun v _ => ?_
  let P₀ := (n : ℝ) ∈ b.nCut ∧ (u : ℝ) ∈ b.vCut ∧ (v : ℝ) ∈ b.wCut ∧
    ((n * u * v : ℕ) : ℝ) ∈ b.productCut ∧ n * u * v ≤ Y X
  let z := b.c n * smooth b.leftLog u * smooth b.rightLog v * e ((n * u * v : ℕ) * α)
  change (if P₀ then z else 0) = _
  by_cases h : P₀
  · rw [ite_eq_left h, ← sum_exact_gcd (q := q) n u v z]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨h₀, h₁, h₂⟩ := mem_divisorTriples.mp hd
    have hcut := h.2.2.2.1
    simp only [Nat.cast_mul] at hcut
    simp [P₀, z, and_assoc, h, hcut, gcd_eq_iff_divided_coprime h₀, gcd_eq_iff_divided_coprime h₁,
      gcd_eq_iff_divided_coprime h₂, and_left_comm]
  · rw [ite_eq_right h]
    symm
    apply sum_eq_zero
    intro d _
    exact ite_eq_right (fun hh => h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1⟩)

/-- Factor the divided variable after increasing its prescribed divisor. -/
theorem divided_factor {d f n : ℕ} (hd : 0 < d) (hdf : d ∣ f) (hfn : f ∣ n) :
    n / d = (f / d) * (n / f) := by
  calc
    _ = (f * (n / f)) / d := by rw [Nat.mul_div_cancel_left' hfn]
    _ = (d * (f / d) * (n / f)) / d := by rw [Nat.mul_div_cancel_left' hdf]
    _ = _ := by rw [mul_assoc, Nat.mul_div_cancel_left _ hd]

/-- Intersect a prescribed divisor and coprimality mask with an exact gcd stratum. -/
theorem refine_mask {q n d v t : ℕ} [NeZero q] (ht : t ∣ q) (hd : d ∣ q) :
    let f := d.lcm t
    (d ∣ n ∧ (n / d).Coprime v ∧ n.gcd q = t) ↔
      f ∣ n ∧ (f / d).Coprime v ∧ (f / t).Coprime (q / t) ∧
        (n / f).Coprime v ∧ (n / f).Coprime (q / t) := by
  let f := d.lcm t
  have hdf : d ∣ f := Nat.dvd_lcm_left _ _
  have htf : t ∣ f := Nat.dvd_lcm_right _ _
  have hdp := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have htp := Nat.pos_of_dvd_of_pos ht (NeZero.pos q)
  change (d ∣ n ∧ (n / d).Coprime v ∧ n.gcd q = t) ↔
    f ∣ n ∧ (f / d).Coprime v ∧ (f / t).Coprime (q / t) ∧
      (n / f).Coprime v ∧ (n / f).Coprime (q / t)
  rw [gcd_eq_iff_divided_coprime ht]
  constructor
  · rintro ⟨hdn, hdv, htn, htq⟩
    have hfn : f ∣ n := Nat.lcm_dvd hdn htn
    rw [divided_factor hdp hdf hfn, Nat.coprime_mul_iff_left] at hdv
    rw [divided_factor htp htf hfn, Nat.coprime_mul_iff_left] at htq
    exact ⟨hfn, hdv.1, htq.1, hdv.2, htq.2⟩
  · rintro ⟨hfn, hdv, htq, hdv', htq'⟩
    refine ⟨hdf.trans hfn, ?_, htf.trans hfn, ?_⟩
    · rw [divided_factor hdp hdf hfn]; exact hdv.mul_left hdv'
    · rw [divided_factor htp htf hfn]; exact htq.mul_left htq'

/-- Möbius expansion of the coprimality mask on one divided smooth coordinate. -/
theorem sum_smooth_mask {d n z : ℕ} (hd : d ∣ n) (hz : z ≠ 0) :
    (∑ t ∈ z.divisors, if d * t ∣ n then (srMu t : ℂ) else 0) =
      if (n / d).Coprime z then 1 else 0 := by
  have hg : (n / d).gcd z ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hz)).ne'
  have hset : z.divisors.filter (fun t => d * t ∣ n) = ((n / d).gcd z).divisors := by
    ext t
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors, ← Nat.dvd_div_iff_mul_dvd hd]
    simp [hz, hg, Nat.dvd_gcd_iff, and_comm]
  have hμ := congrArg (fun x : ℝ => (x : ℂ)) (ModelCount.sum_moebius_divisors_real ((n / d).gcd z))
  rw [← sum_filter, hset]
  rw [Complex.ofReal_sum] at hμ
  change _ = if (n / d).gcd z = 1 then 1 else 0
  simpa [srMu, apply_ite] using hμ

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellMasks

/- DSSmoothBudget -/
section SourceDSSmoothBudget

/- The logarithmic estimate is adapted from A. D. Droll et al., goldbach-frontier
   b9a1090c996159da138958e0939535a836e49d63, PowerSavingElementary, Apache-2.0.
   The divisor bound and Parseval use the elementary WangBoxBudget estimates. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset Filter MeasureTheory DS5Plan

noncomputable section

theorem taper_divisor_budget (ε : ℝ) (hε : 0 < ε) :
    sr2Eventually fun X => ∀ n : ℕ, 0 < n → n ≤ 2*X → (n.divisors.card:ℝ) ≤ x X ^ ε := by
  obtain ⟨C,hC,hd⟩ := WangBoxBudget.divisor_bound (show 0 < ε/2 by positivity)
  have hc := zero_lt_one.trans_le hC
  have he : ∀ᶠ X : ℕ in atTop, C*2^(ε/2) ≤ x X ^ (ε/2) :=
    tendsto_atTop.mp ((tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp
      tendsto_natCast_atTop_atTop) _
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp he
  refine ⟨max 3 X₀,le_max_left _ _,?_⟩
  intro X hX n hn hn'
  have hx₀ : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hnX : (n:ℝ) ≤ 2*x X := by unfold x; exact_mod_cast hn'
  calc
    _ ≤ C * (n:ℝ)^(ε/2) := hd _ hn.ne'
    _ ≤ C * (2*x X)^(ε/2) := by gcongr
    _ = C*2^(ε/2) * x X^(ε/2) := by rw [Real.mul_rpow (by norm_num) hx₀.le, mul_assoc]
    _ ≤ x X^(ε/2) * x X^(ε/2) :=
      mul_le_mul_of_nonneg_right (hX₀ _ ((le_max_right _ _).trans hX)) (by positivity)
    _ = x X^ε := by rw [← Real.rpow_add hx₀,add_halves]

theorem taper_log_budget : ∀ (C h : ℝ) (n : ℕ), 0 < h →
    sr2Eventually fun X => |C| * L X ^ n ≤ x X ^ h := by
  intro C h n hh
  have hsmall := ((isLittleO_log_rpow_rpow_atTop (n : ℝ) hh).const_mul_left
    (|C| * (3 : ℝ) ^ n)).bound (show (0 : ℝ) < 1 by norm_num)
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop 1
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hsmall.natCast_atTop.and hlog.natCast_atTop)
  refine ⟨max 3 X₀, le_max_left _ _, ?_⟩
  intro X hX
  obtain ⟨hsmallX, hlogX⟩ := hX₀ X ((le_max_right _ _).trans hX)
  change 1 ≤ Real.log (x X) at hlogX
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hx1 : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx1
  have hlog0 : 0 ≤ Real.log (x X) := zero_le_one.trans hlogX
  have hL0 : 0 ≤ L X := by
    unfold L
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith only [hx1]))
  have hL : L X ≤ 3 * Real.log (x X) := by
    rw [L, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx0.ne']
    linarith only [hlogX, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  change ‖(|C| * (3 : ℝ) ^ n) * Real.log (x X) ^ (n : ℝ)‖ ≤ 1 * ‖x X ^ h‖ at hsmallX
  rw [Real.rpow_natCast, Real.norm_of_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg C) (by positivity)) (pow_nonneg hlog0 n)),
    one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le h)] at hsmallX
  calc
    |C| * L X ^ n ≤ |C| * (3 * Real.log (x X)) ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL n) (abs_nonneg C)
    _ = (|C| * (3 : ℝ) ^ n) * Real.log (x X) ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ x X ^ h := hsmallX

theorem taper_circle_parseval (I : Finset ℕ) (c : ℕ → ℂ) :
    (∫ α in Set.Ico (0 : ℝ) 1, ‖∑ n ∈ I, c n * e ((n : ℝ) * α)‖ ^ 2) =
      ∑ n ∈ I, ‖c n‖ ^ 2 := by
  have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    simp
  have h := WangBoxBudget.parseval I c
  rw [← hv, ← UnitAddCircle.integral_preimage 0, zero_add, ← integral_Ico_eq_integral_Ioc] at h
  simpa only [WangBoxBudget.fourier_real, Int.cast_natCast] using h

end
end WangDS.DoubleSieve5TypeI2Shell

end SourceDSSmoothBudget

/- DoubleSieve5TypeI2ShellSpectrum -/
section SourceDoubleSieve5TypeI2ShellSpectrum

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellSpectrum and ExceptionalAuxArith to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS
namespace Exc
theorem e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  unfold e
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩
end Exc

namespace ModelMajor

theorem continuous_e : Continuous e := by
  unfold e
  fun_prop

end ModelMajor

namespace DoubleSieve5TypeI2Shell
open Finset Set MeasureTheory
open scoped Classical
noncomputable section

theorem circle_parseval (I : Finset ℕ) (c : ℕ → ℂ) :
    (∫ α in Set.Ico (0 : ℝ) 1, ‖∑ n ∈ I, c n * e ((n : ℝ) * α)‖ ^ 2) =
      ∑ n ∈ I, ‖c n‖ ^ 2 := taper_circle_parseval I c

theorem ahat_parseval (A : Finset ℕ) :
    (∫ α in Set.Ico (0 : ℝ) 1, ‖srAhat A α‖ ^ 2) = m A := by
  simpa [srAhat, m, nsmul_eq_mul] using circle_parseval A (fun _ => 1)

theorem ahat_add_int (A : Finset ℕ) (α : ℝ) (i : ℤ) :
    srAhat A (α + i) = srAhat A α := by
  unfold srAhat
  refine sum_congr rfl fun n _ => ?_
  rw [← Exc.e_add_int ((n : ℝ) * α) ((n : ℤ) * i)]
  congr 1
  push_cast
  ring

theorem boxSumWith_add_int (X : ℕ) (b : DS5Plan.TwoSmoothBox)
    (mask : ℕ → ℕ → ℕ → Prop) (α : ℝ) (i : ℤ) :
    DS5Plan.boxSumWith X b mask (α + i) = DS5Plan.boxSumWith X b mask α := by
  unfold DS5Plan.boxSumWith
  refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [← Exc.e_add_int ((n * v * w : ℕ) * α) ((n * v * w : ℕ) * i)]
    congr 2
    push_cast
    ring
  · rfl

/-- The fourth moment can be applied after selecting any measurable part of the spectrum. -/
theorem integral_sq_le_measure_fourth {S : Set ℝ} {T : ℝ → ℂ}
    (hT : IntegrableOn (fun α => ‖T α‖ ^ (4 : ℕ)) S) (hTm : AEStronglyMeasurable T (volume.restrict S))
    [IsFiniteMeasure (volume.restrict S)] :
    (∫ α in S, ‖T α‖ ^ (2 : ℕ)) ≤
      Real.sqrt (volume S).toReal * Real.sqrt (∫ α in S, ‖T α‖ ^ (4 : ℕ)) := by
  let μ := volume.restrict S
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) 2 μ := memLp_const 1
  have h2 : MemLp (fun α => ‖T α‖ ^ (2 : ℕ)) 2 μ := by
    refine (memLp_two_iff_integrable_sq ((hTm.norm).pow 2)).2 ?_
    simpa only [IntegrableOn, Pi.pow_apply, ← pow_mul, show (2 * 2 : ℕ) = 4 from rfl] using hT
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) Real.HolderConjugate.two_two
    (f := fun _ : ℝ => (1 : ℝ)) (g := fun α => ‖T α‖ ^ (2 : ℕ))
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun α => sq_nonneg ‖T α‖)
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  simpa only [μ, one_mul, one_pow, integral_const, Measure.real, smul_eq_mul, mul_one, Pi.pow_apply,
    Measure.restrict_apply_univ, Real.rpow_two, ← pow_mul, show (2 * 2 : ℕ) = 4 from rfl, Real.sqrt_eq_rpow] using hCS

end

end DoubleSieve5TypeI2Shell
end WangDS

namespace WangDS

open Finset Set MeasureTheory
open scoped Classical

theorem ds5_spectrum_measure : DS5Plan.spectrumMeasure := by
  intro X A level hX hA hl
  let J : Set ℝ := Set.Ico 0 1
  let t := level * srEta X * m A
  let S : Set ℝ := {α ∈ J | t ≤ ‖srAhat A α‖}
  have hm : 0 < m A := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hη := WangBoxBudget.srEta_pos (show 1 ≤ X by omega)
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : S ⊆ J := fun _ h => h.1
  have hSf : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr <|
    ne_of_lt ((measure_mono (μ := volume) hs).trans_lt (by simp [J, Real.volume_Ico]))
  have hc : Continuous (srAhat A) :=
    continuous_finsetSum _ fun n _ => (ModelMajor.continuous_e.comp (continuous_const.mul continuous_id))
  have hSm : MeasurableSet S :=
    measurableSet_Ico.inter (measurableSet_le measurable_const hc.norm.measurable)
  have hf : IntegrableOn (fun α => ‖srAhat A α‖ ^ (2 : ℕ)) J :=
    ((hc.norm.pow 2).integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  have hineq : (volume S).toReal * t ^ 2 ≤ m A := calc
    _ = ∫ _α in S, t ^ 2 := by rw [setIntegral_const, Measure.real, smul_eq_mul]
    _ ≤ ∫ α in S, ‖srAhat A α‖ ^ (2 : ℕ) :=
      setIntegral_mono_on (integrable_const _) (hf.mono_set hs) hSm fun _ h =>
        pow_le_pow_left₀ ht.le h.2 2
    _ ≤ ∫ α in J, ‖srAhat A α‖ ^ (2 : ℕ) :=
      setIntegral_mono_set hf (ae_of_all _ fun _ => sq_nonneg _) hs.eventuallySubset
    _ = _ := DoubleSieve5TypeI2Shell.ahat_parseval A
  have hbound := (le_div_iff₀ (pow_pos ht 2)).2 hineq
  calc
    _ ≤ m A / t ^ 2 := hbound
    _ = _ := by dsimp [t]; field_simp

end WangDS

end SourceDoubleSieve5TypeI2ShellSpectrum

/- DoubleSieve5TypeI2ShellIntegrals -/
section SourceDoubleSieve5TypeI2ShellIntegrals

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5TypeI2ShellIntegrals to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset Set MeasureTheory Function DS5Plan
open scoped Classical

noncomputable section

def chartHeight (X q : ℕ) (β : ℝ) : ℝ := (q : ℝ) * (1 + x X * |β|)

theorem wideCentre_bounds {X : ℕ} (i : wideCentres X) :
    1 ≤ i.val.1 ∧ i.val.1 ≤ Q X ∧ i.val.2.1 < i.val.1 ∧ i.val.2.1.Coprime i.val.1 ∧
      i.val.2.2 ∈ Finset.Icc (-1 : ℤ) 1 := by
  have hi := i.property
  simp only [wideCentres, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hi
  exact ⟨hi.1.1.1, hi.1.1.2, hi.2.1, hi.2.2, Finset.mem_Icc.mpr hi.1.2.2⟩

theorem wideCell_arc {X : ℕ} {R α : ℝ} (i : wideCentres X) (h : α ∈ wideCell X R i.val) :
    ArcWide X α ⟨i.val.1, i.val.2.1, α - centre i.val, i.val.2.2⟩ := by
  obtain ⟨hq, hQ, hn, hc, _⟩ := wideCentre_bounds i
  refine ⟨hq, hQ, hn, hc, h.1, ?_⟩
  dsimp [centre]
  ring

theorem arc_height_bounds {X : ℕ} {α : ℝ} {d : ArcData} (hx : 0 < x X) (h : ArcWide X α d) :
    1 ≤ B X d ∧ B X d ≤ 3 * Real.sqrt (x X) := by
  obtain ⟨hq, hQ, _, _, hβ, _⟩ := h
  have hq' : (0 : ℝ) < d.q := Nat.cast_pos.mpr hq
  have hs := Real.sqrt_pos.mpr hx
  have hqs : (d.q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hp : (d.q : ℝ) * (x X * |d.β|) ≤ 2 * Real.sqrt (x X) := calc
    _ ≤ (d.q : ℝ) * (x X * (2 / ((d.q : ℝ) * Real.sqrt (x X)))) := by gcongr
    _ = 2 * Real.sqrt (x X) := by
      field_simp
      nlinarith only [Real.sq_sqrt hx.le]
  rw [B, mul_add, mul_one]
  constructor
  · exact (Nat.one_le_cast.mpr hq).trans (le_add_of_nonneg_right (by positivity))
  · linarith only [hqs, hp]

def offsetSet (i : ℕ × ℕ × ℤ) (U : Set ℝ) : Set ℝ :=
  (fun β => β + centre i) ⁻¹' U

theorem setIntegral_offset (i : ℕ × ℕ × ℤ) (U : Set ℝ) (g : ℝ → ℝ) :
    (∫ α in U, g (α - centre i)) = ∫ β in offsetSet i U, g β := by
  let f : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (centre i)
  have h := (measurePreserving_add_right (volume : Measure ℝ) (centre i)).setIntegral_preimage_emb
    f.measurableEmbedding (fun α => g (α - centre i)) U
  simpa only [offsetSet, add_sub_cancel_right] using h.symm

theorem sum_wideCentres_le (X : ℕ) (f : ℕ → ℕ → ℤ → ℝ)
    (hf : ∀ q a j, 0 ≤ f q a j) :
    (∑ i : wideCentres X, f i.val.1 i.val.2.1 i.val.2.2) ≤
      ∑ q ∈ Finset.Icc 1 (Q X), ∑ a ∈ Finset.range q,
        ∑ j ∈ Finset.Icc (-1 : ℤ) 1, f q a j := by
  classical
  rw [show (Finset.univ : Finset (wideCentres X)) = (wideCentres X).attach by ext i; simp,
    Finset.sum_attach (wideCentres X) (fun i => f i.1 i.2.1 i.2.2)]
  unfold wideCentres
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.sum_product]
  have he (a : ℕ) :
      (∑ j ∈ Finset.Icc (-1 : ℤ) 1, if a < q ∧ a.Coprime q then f q a j else 0) =
        if a < q ∧ a.Coprime q then ∑ j ∈ Finset.Icc (-1 : ℤ) 1, f q a j else 0 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2.1)
    (fun a _ _ => Finset.sum_nonneg fun j _ => hf q a j)

/-- The reciprocal square of a linear height has an integrable envelope on the offset interval. -/
theorem integral_height_kernel_le {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∫ t in Set.Icc (-1 : ℝ) 1, (c + d * |t|)⁻¹ ^ 2) ≤ 2 / (d * c) := by
  let f := fun t : ℝ => (c + d * |t|)⁻¹ ^ (2 : ℕ)
  let g := fun t : ℝ => (c + d * t)⁻¹ ^ (2 : ℕ)
  have hfc : Continuous f := by
    apply Continuous.pow _ _
    exact (continuous_const.add (continuous_const.mul continuous_abs)).inv₀
      (fun t => (add_pos_of_pos_of_nonneg hc (mul_nonneg hd.le (abs_nonneg _))).ne')
  have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < c + d * t := fun t ht =>
    wangPackAddPosOfPosOfNonneg hc (mul_nonneg hd.le ht.1)
  have hfg : (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, g t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    simp [f, g, abs_of_nonneg ht.1]
  have hneg : (∫ t in (-1 : ℝ)..0, f t) = ∫ t in (0 : ℝ)..1, f t := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := f)
    simpa [f, abs_neg] using h.symm
  have hder (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun z : ℝ => -d⁻¹ * (c + d * z)⁻¹) (g t) t := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h := (((hasDerivAt_const t c).add ((hasDerivAt_id t).const_mul d)).inv
      (hpos t ht).ne').const_mul (-d⁻¹)
    change HasDerivAt (fun z : ℝ => -d⁻¹ * (c + d * z)⁻¹)
      (-d⁻¹ * (-(0 + d * 1) / (c + d * t) ^ 2)) t at h
    have he : -d⁻¹ * (-(0 + d * 1) / (c + d * t) ^ 2) = g t := by
      dsimp [g]
      field_simp [hd.ne', (hpos t ht).ne']
      ring
    rwa [he] at h
  have hgc : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun t ht => (hpos t ht).ne')).pow _
  have hg := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hgc
  change (∫ t in Set.Icc (-1 : ℝ) 1, f t) ≤ _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hfc.intervalIntegrable (-1) 0)
      (hfc.intervalIntegrable 0 1), hneg, hfg, hg]
  have hn : 0 ≤ d⁻¹ * (c + d)⁻¹ := by positivity
  rw [div_eq_mul_inv, mul_inv]
  simp only [mul_zero, add_zero, mul_one, neg_mul, sub_neg_eq_add]
  nlinarith only [hn]
  
end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellIntegrals
