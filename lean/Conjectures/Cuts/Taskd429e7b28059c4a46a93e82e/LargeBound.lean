import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.UpperSums
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.LongEstimate
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Main

section
open MeasureTheory Set Conjectures.Goldbach.GmUnsmoothPsiApAux

noncomputable section

namespace PrimeAP.Sharp

/- Comparing a smoothed sum centered at x exp(±δ/2) with the sharp sum at
x costs a quadratic taper on only one side. We integrate its level sets,
so the only input needed is an estimate on ordinary short intervals. -/

private def taper (u : ℝ) : ℝ := if u < 1 then (1 - u) ^ 2 / 8 else 0

private def slope (s : ℝ) : ℝ := (1 - s) / 4

private theorem taper_integral {u : ℝ} (hu : 0 ≤ u) :
    (∫ s in (0:ℝ)..1, (Ioi u).indicator slope s) = taper u := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_indicator measurableSet_Ioi, Ioc_inter_Ioi, max_eq_right hu]
  unfold taper
  split_ifs with h
  · rw [← intervalIntegral.integral_of_le h.le]
    have hd : ∀ s ∈ uIcc u 1, HasDerivAt (fun s : ℝ => s / 4 - s ^ 2 / 8) (slope s) s := by
      intro s _
      convert ((hasDerivAt_id' s).div_const 4).sub (((hasDerivAt_id' s).pow 2).div_const 8)
        using 1
      unfold slope
      ring
    have hc : Continuous slope := by unfold slope; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable u 1)]
    ring
  · rw [Ioc_eq_empty_of_le (le_of_not_gt h), setIntegral_empty]

private theorem main_integral (A B : ℝ) :
    (∫ s in (0 : ℝ)..1, (A * s + B) * slope s) = A / 24 + B / 8 := by
  have hd : ∀ s ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => ((A - B) * s ^ 2 / 2 - A * s ^ 3 / 3 + B * s) / 4)
        ((A * s + B) * slope s) s := by
    intro s _
    have h := hasDerivAt_id' s
    convert ((((((h.pow 2).const_mul (A-B)).div_const 2).sub
      (((h.pow 3).const_mul A).div_const 3)).add (h.const_mul B)).div_const 4) using 1
    unfold slope
    ring
  have hc : Continuous (fun s : ℝ => (A * s + B) * slope s) := by unfold slope; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)]
  ring

private theorem weighted_sum_le (S : Finset ℕ) (u : ℕ → ℝ) {A B : ℝ}
    (hu : ∀ n ∈ S, 0 ≤ u n)
    (h : ∀ s ∈ Icc (0:ℝ) 1, (∑ n ∈ S with u n < s, ArithmeticFunction.vonMangoldt n) ≤
        A * s + B) :
    (∑ n ∈ S, ArithmeticFunction.vonMangoldt n * taper (u n)) ≤ A / 24 + B / 8 := by
  let F (n : ℕ) (s : ℝ) := ArithmeticFunction.vonMangoldt n * (Ioi (u n)).indicator slope s
  have hF (n : ℕ) (_ : n ∈ S) : IntervalIntegrable (F n) volume 0 1 := by
    have hc : Continuous slope := by unfold slope; fun_prop
    unfold F
    apply IntervalIntegrable.const_mul
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hc.integrableOn_Ioc.indicator measurableSet_Ioi
  have he : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n * taper (u n) =
      ∫ s in (0 : ℝ)..1, F n s := by
    intro n hn
    unfold F
    rw [intervalIntegral.integral_const_mul, taper_integral (hu n hn)]
  rw [Finset.sum_congr rfl he, ← intervalIntegral.integral_finsetSum hF,
    ← main_integral]
  have hc : Continuous (fun s : ℝ => (A * s + B) * slope s) := by unfold slope; fun_prop
  have hsum : IntervalIntegrable (fun s => ∑ n ∈ S, F n s) volume 0 1 := by
    simpa only [← Finset.sum_apply] using IntervalIntegrable.sum S hF
  apply intervalIntegral.integral_mono_on zero_le_one
    hsum (hc.intervalIntegrable 0 1)
  intro s hs
  have hp : 0 ≤ slope s := div_nonneg (sub_nonneg.mpr hs.2) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right (h s hs) hp)
  rw [Finset.sum_filter, Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun n _ => by
    by_cases hn : u n < s <;> simp [F, Set.indicator, hn])

private def support (q a : ℕ) (x : ℝ) :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n => Nat.ModEq q n a)

private theorem mem_support {q a n : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    n ∈ support q a x ↔ 1 ≤ n ∧ (n : ℝ) ≤ x ∧ Nat.ModEq q n a := by
  simp [support, Nat.le_floor_iff hx, and_assoc]

private theorem sub_support {q a : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    support q a x ⊆ support q a y := by
  intro n hn
  rw [mem_support hx] at hn
  exact (mem_support (hx.trans hxy)).mpr ⟨hn.1,hn.2.1.trans hxy,hn.2.2⟩

private theorem psi_diff {q a : ℕ} {x y : ℝ} {S : Finset ℕ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hS : S ⊆ support q a y \ support q a x) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ psiAP y q a - psiAP x q a := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg hS (f:=fun k => ArithmeticFunction.vonMangoldt k)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  rw [Finset.sum_sdiff_eq_sub (sub_support hx hxy)] at h
  exact h

private theorem smoothSum_eq (q a : ℕ) (δ y : ℝ) :
    smoothSum q a δ y = ∑ n ∈ support q a (Real.exp δ * y),
      ArithmeticFunction.vonMangoldt n * smoothPhi δ (Real.log ((n : ℝ) / y)) := by
  unfold smoothSum support
  rw [Finset.sum_filter]

private theorem smoothPhi_left {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u) :
    1 - smoothPhi (2*h) (-u*h-h) = taper u := by
  unfold smoothPhi taper
  have huw := mul_nonneg hu hh.le
  by_cases hu' : u < 1
  · rw [ite_eq_right (by nlinarith), ite_eq_left (by linarith), ite_eq_left hu']
    field_simp
    ring
  · rw [ite_eq_left (by nlinarith), ite_eq_right hu']
    ring

private theorem smoothPhi_right {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u) :
    smoothPhi (2*h) (u*h+h) = taper u := by
  unfold smoothPhi taper
  have huw := mul_nonneg hu hh.le
  rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  by_cases hu' : u < 1
  · rw [ite_eq_left (by nlinarith), ite_eq_left hu']
    field_simp
    ring
  · rw [ite_eq_right (by nlinarith), ite_eq_right hu']

private theorem compare_left {q a : ℕ} {x h A B : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hshort : ∀ s ∈ Icc (0:ℝ) 1, psiAP x q a - psiAP (x * Real.exp (-(s*h))) q a ≤
      A * s + B) :
    psiAP x q a - smoothSum q a (2*h) (x * Real.exp h) ≤ A / 24 + B / 8 := by
  let y := x * Real.exp h
  have hy : 0 < y := by unfold y; positivity
  let S := support q a x
  let u (n : ℕ) := (Real.log x - Real.log (n:ℝ)) / h
  have hu : ∀ n ∈ S, 0 ≤ u n := by
    intro n hn
    obtain ⟨hn₁,hn₂,_⟩ := (mem_support hx.le).mp hn
    unfold u
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by positivity) hn₂)) hh.le
  have hT : x ≤ Real.exp (2*h) * y := by
    have hxy : x ≤ y := le_mul_of_one_le_right hx.le (Real.one_le_exp hh.le)
    exact hxy.trans (le_mul_of_one_le_left hy.le (Real.one_le_exp (by positivity)))
  apply le_trans _ (weighted_sum_le S u (A:=A) (B:=B) hu (by
    intro s hs
    apply le_trans _ (hshort s hs)
    have htx : x * Real.exp (-(s*h)) ≤ x :=
      mul_le_of_le_one_right hx.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.1 hh.le)))
    apply psi_diff (by positivity) htx
    intro n hn
    obtain ⟨hn,hun⟩ := Finset.mem_filter.mp hn
    have hn' : 0 < (n:ℝ) := by
      have := ((mem_support hx.le).mp hn).1
      positivity
    exact Finset.mem_sdiff.mpr ⟨hn,fun hn₂ => by
      have ht := ((mem_support (by positivity)).mp hn₂).2.1
      have hl := Real.log_le_log hn' ht
      rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
      unfold u at hun
      linarith only [hl,(div_lt_iff₀ hh).mp hun]⟩))
  have hsum : (∑ n ∈ S, ArithmeticFunction.vonMangoldt n *
      smoothPhi (2*h) (Real.log ((n:ℝ) / y))) ≤ smoothSum q a (2*h) y := by
    rw [smoothSum_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (sub_support hx.le hT)
      (fun _ _ _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (smoothPhi_nonneg (by positivity)))
  apply le_trans (sub_le_sub_left hsum (psiAP x q a))
  change (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) - _ ≤ _
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun n hn => le_of_eq ?_
  have hn' := ((mem_support hx.le).mp hn).1
  have hl : Real.log ((n:ℝ) / y) = -u n * h - h := by
    unfold u y
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, neg_mul,
      div_mul_cancel₀ _ hh.ne']
    ring
  rw [hl, ← smoothPhi_left hh (hu n hn)]
  ring

private theorem compare_right {q a : ℕ} {x h A B : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hshort : ∀ s ∈ Icc (0:ℝ) 1, psiAP (x * Real.exp (s*h)) q a - psiAP x q a ≤
      A * s + B) :
    smoothSum q a (2*h) (x * Real.exp (-h)) - psiAP x q a ≤ A / 24 + B / 8 := by
  let y := x * Real.exp (-h)
  let z := Real.exp (2*h) * y
  have hy : 0 < y := by unfold y; positivity
  have hz : x ≤ z := by
    have he : z = x * Real.exp h := by
      unfold z y
      rw [mul_left_comm, ← Real.exp_add, show 2*h + -h = h by ring]
    rw [he]
    exact le_mul_of_one_le_right hx.le (Real.one_le_exp hh.le)
  let S := support q a z \ support q a x
  let u (n : ℕ) := (Real.log (n:ℝ) - Real.log x) / h
  have hS : ∀ n ∈ S, x < (n:ℝ) ∧ 1 ≤ n ∧ Nat.ModEq q n a := by
    intro n hn
    obtain ⟨hn,hn'⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hn₁,_,hn₂⟩ := (mem_support (hx.le.trans hz)).mp hn
    exact ⟨lt_of_not_ge fun h => hn' ((mem_support hx.le).mpr ⟨hn₁,h,hn₂⟩), hn₁, hn₂⟩
  have hu : ∀ n ∈ S, 0 ≤ u n := by
    intro n hn
    unfold u
    exact div_nonneg (sub_nonneg.mpr (Real.log_le_log hx (hS n hn).1.le)) hh.le
  apply le_trans _ (weighted_sum_le S u (A:=A) (B:=B) hu (by
    intro s hs
    apply le_trans _ (hshort s hs)
    have htx : x ≤ x * Real.exp (s*h) :=
      le_mul_of_one_le_right hx.le (Real.one_le_exp (mul_nonneg hs.1 hh.le))
    apply psi_diff hx.le htx
    intro n hn
    obtain ⟨hn,hun⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn₀,hn₁,hn₂⟩ := hS n hn
    refine Finset.mem_sdiff.mpr ⟨(mem_support (hx.le.trans htx)).mpr
      ⟨hn₁,?_,hn₂⟩,(Finset.mem_sdiff.mp hn).2⟩
    apply (Real.log_le_log_iff (hx.trans hn₀) (hx.trans_le htx)).mp
    rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp]
    unfold u at hun
    linarith only [(div_lt_iff₀ hh).mp hun]))
  let F (n : ℕ) := ArithmeticFunction.vonMangoldt n *
    smoothPhi (2*h) (Real.log ((n:ℝ) / y))
  have hsum : (∑ n ∈ support q a x, F n) ≤ psiAP x q a := by
    refine Finset.sum_le_sum fun n _ => ?_
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
      (smoothPhi_le_one (by positivity))
  rw [smoothSum_eq]
  apply le_trans (sub_le_sub_left hsum _)
  change (∑ n ∈ support q a z, F n) - _ ≤ _
  rw [← Finset.sum_sdiff_eq_sub (sub_support hx.le hz)]
  refine Finset.sum_le_sum fun n hn => le_of_eq ?_
  have hn' := (hS n hn).2.1
  have hl : Real.log ((n:ℝ) / y) = u n * h + h := by
    unfold u y
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp, div_mul_cancel₀ _ hh.ne']
    ring
  unfold F
  rw [hl,smoothPhi_right hh (hu n hn)]

theorem log_small {x : ℝ} (hx : 0 < x) (hx' : x ≤ 11000000000000) : Real.log x ≤ 30.05 := by
  have hr := (logLo_le_log_le_logHi (n:=11000000000000) (by decide)).2
  have h : logHi 11000000000000 ≤ 30050000 := by decide +kernel
  have h' : (logHi 11000000000000 : ℝ) ≤ 30050000 := by exact_mod_cast h
  have hlo : Real.log (11000000000000:ℝ) ≤ 30.05 := by
    rw [Nat.cast_ofNat] at hr
    linarith only [hr,h']
  exact (Real.log_le_log hx hx').trans hlo

private theorem short_le {q a : ℕ} (h₃ : 3 ≤ q) (hp : q.Prime)
    {u v x s : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hlog : Real.log v ≤ 30.1)
    (hw : v - u ≤ 2.651 * q.totient * Real.sqrt x * s) :
    psiAP v q a - psiAP u q a ≤ 0.164 * 2.651 * Real.sqrt x * 30.1 * s + 265 * 30.1 := by
  have hf : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  apply le_trans (psiAP_short_phi_extra h₃ hp hu huv)
  have hd : 0.164 * (v - u) / (q.totient:ℝ) ≤ 0.164 * 2.651 * Real.sqrt x * s := by
    rw [div_le_iff₀ hf]
    linarith only [hw]
  have hn := sub_nonneg.mpr huv
  have hnp : 0 ≤ 0.164 * (v - u) / (q.totient:ℝ) + 265 := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left hlog hnp)
  linarith only [hd]

theorem window {q a : ℕ} (h₃ : 3 ≤ q) (hp : q.Prime) {x h : ℝ}
    (hx : 7840000000000 ≤ x) (hx' : x ≤ 11000000000000)
    (hh : 0 < h) (hh' : h ≤ 0.0001)
    (he : x * h = 2.65 * q.totient * Real.sqrt x) :
    psiAP x q a - smoothSum q a (2*h) (x * Real.exp h) ≤ 0.546 * Real.sqrt x ∧
    smoothSum q a (2*h) (x * Real.exp (-h)) - psiAP x q a ≤ 0.546 * Real.sqrt x := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hx₁ : 1 ≤ x := by linarith only [hx]
  have hsx : 2800000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hl := log_small hx₀ hx'
  have hw : 0.164 * 2.651 * Real.sqrt x * 30.1 / 24 + 265 * 30.1 / 8 ≤
      0.546 * Real.sqrt x := by linarith only [hsx]
  constructor
  · apply le_trans _ hw
    apply compare_left hx₀ hh
    intro s hs
    have ht := mul_nonneg hs.1 hh.le
    have ht' := mul_le_of_le_one_left hh.le hs.2
    have hge : 1 - s*h ≤ Real.exp (-(s*h)) := by linarith only [Real.add_one_le_exp (-(s*h))]
    have hlu : 1 ≤ x * Real.exp (-(s*h)) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hge hx₀.le)
      have h : 0.99 ≤ 1 - s*h := by linarith only [ht',hh']
      linarith only [hx, mul_le_mul_of_nonneg_left h hx₀.le]
    have hux : x * Real.exp (-(s*h)) ≤ x :=
      mul_le_of_le_one_right hx₀.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    apply short_le h₃ hp hlu hux (by linarith only [hl])
    have hz : 0 ≤ (q.totient:ℝ) * Real.sqrt x * s :=
      mul_nonneg (by positivity) hs.1
    linarith only [mul_le_mul_of_nonneg_left hge hx₀.le,
      congrArg (fun w : ℝ => w*s) he,hz]
  · apply le_trans _ hw
    apply compare_right hx₀ hh
    intro s hs
    have ht := mul_nonneg hs.1 hh.le
    have ht' := (mul_le_of_le_one_left hh.le hs.2).trans hh'
    have hxv : x ≤ x * Real.exp (s*h) :=
      le_mul_of_one_le_right hx₀.le (Real.one_le_exp ht)
    apply short_le h₃ hp hx₁ hxv
    · rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith only [ht',hl]
    · have hge : Real.exp (s*h) ≤ 1 + 1.0001 * (s*h) := by
        have h₁ := exp_sub_one_le_of_nonneg_le_half ht (by linarith only [ht'])
        linarith only [h₁,mul_le_mul_of_nonneg_right ht' ht]
      have hz : 0 ≤ (q.totient:ℝ) * Real.sqrt x * s :=
        mul_nonneg (by positivity) hs.1
      linarith only [mul_le_mul_of_nonneg_left hge hx₀.le,
        congrArg (fun w : ℝ => w*s) he,hz]

private theorem main_bounds {x f h : ℝ} (hx : 0 < x) (hf : 0 < f) (hh : 0 < h)
    (hh' : h ≤ 0.0001) (he : x * h = 2.65 * f * Real.sqrt x) :
    mainTerm (2*h) (x * Real.exp h) ≤ x + 2.651 * f * Real.sqrt x ∧
    x - 2.651 * f * Real.sqrt x ≤ mainTerm (2*h) (x * Real.exp (-h)) := by
  unfold mainTerm
  rw [show 2 * h / 2 = h by ring]
  have hf' : 0 ≤ f * Real.sqrt x := by positivity
  constructor
  · have h₁ := sinh_div_sq_le hh (by linarith only [hh'])
    have h₂ := exp_sub_one_le_of_nonneg_le_half hh.le (by linarith only [hh'])
    have h₃ : h ^ 2 ≤ 0.0001 * h := by linarith only [mul_le_mul_of_nonneg_right hh' hh.le]
    have h₄ : Real.exp h ≤ 2 := by linarith only [h₂,h₃,hh']
    have h₅ : Real.exp h * (1 + h ^ 2 / 2) ≤ 1 + 1.0002 * h := by
      linarith only [h₂,h₃,mul_le_mul_of_nonneg_right h₄ (sq_nonneg h)]
    apply le_trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
    linarith only [mul_le_mul_of_nonneg_left h₅ hx.le,he,hf']
  · apply le_trans _ (mul_le_mul_of_nonneg_left (sinh_div_sq_ge_one hh) (by positivity))
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-h)) hx.le,he,hf']

private theorem combine {S₁ S₂ M₁ M₂ ψ x f z Z : ℝ} (hf : 0 < f)
    (hs₁ : |f * S₁ - M₁| ≤ f*z*Z) (hs₂ : |f * S₂ - M₂| ≤ f*z*Z)
    (hm : M₁ ≤ x + 2.651*f*z ∧ x - 2.651*f*z ≤ M₂)
    (hw : ψ - S₁ ≤ 0.546*z ∧ S₂ - ψ ≤ 0.546*z) :
    |ψ - x / f| ≤ z * (Z + 3.197) := by
  apply le_of_mul_le_mul_left _ hf
  rw [← abs_of_pos hf, ← abs_mul, abs_of_pos hf, mul_sub, mul_div_cancel₀ _ hf.ne']
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp hs₂).1,hm.2,mul_le_mul_of_nonneg_left hw.2 hf.le]
  · linarith only [(abs_le.mp hs₁).2,hm.1,mul_le_mul_of_nonneg_left hw.1 hf.le]

open PrimePowerAP.FourPole Even4AP.FourPoleEven

theorem short_smooth (hGRH : GRHHyp) {q a : ℕ} (h₃ : 3 ≤ q) (h105 : q ≤ 105)
    (hp : q.Prime) (ha : a.Coprime q) {x : ℝ} (hx : 7840000000000 ≤ x)
    (hx' : x ≤ 11000000000000) :
    let f : ℝ := q.totient
    let δ := 5.3 * f / Real.sqrt x
    let L := Real.log (2 / δ)
    let avgQ := (∑ d ∈ q.divisors, (phiPrimInt d : ℝ) * Real.log (d : ℝ)) / f
    |psiAP x q a - x / f| ≤ Real.sqrt x * (
      (1 + 0.55 * δ) *
        ((1 / (2 * Real.pi)) * L ^ 2 + (1 / Real.pi) * avgQ * L - 0.4865 * L + 0.6280 * avgQ -
          0.7286 + 6.688676 / f + primePoleSumEven q / f) +
      (50.17 + 8 * Real.log x) / Real.sqrt x + 3.197) := by
  intro f δ L avgQ
  have : NeZero q := ⟨hp.ne_zero⟩
  have hx₀ : 0 < x := by linarith only [hx]
  have hsx : 2800000 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hf : 0 < f := by unfold f; exact_mod_cast Nat.totient_pos.mpr hp.pos
  have hf' : f ≤ 105 := by unfold f; exact_mod_cast (Nat.totient_le q).trans h105
  let h := 2.65 * f / Real.sqrt x
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 0.0001 := by
    unfold h
    rw [div_le_iff₀ (by positivity)]
    linarith only [hsx,hf']
  have hδ : δ = 2 * h := by unfold δ h; ring
  have he : x * h = 2.65 * f * Real.sqrt x := by
    unfold h
    rw [← mul_div_assoc, div_eq_iff (by positivity : Real.sqrt x ≠ 0), mul_assoc _ (Real.sqrt x),
      Real.mul_self_sqrt hx₀.le, mul_comm]
  have hpf : q.primeFactors.card ≤ 3 := by simp [hp.primeFactors]
  have hb := ap_smooth hGRH h₃ h105 hpf ha hx
  dsimp only at hb
  have hb' := fun y (hlo : x * Real.exp (-δ) ≤ y) (hhi : y ≤ x * Real.exp δ) =>
    hb y hlo hhi
  have hu := hb' (x * Real.exp h) (by rw [hδ]; gcongr; linarith)
    (by rw [hδ]; gcongr; linarith)
  have hl := hb' (x * Real.exp (-h)) (by rw [hδ]; gcongr; linarith)
    (by rw [hδ]; gcongr; linarith)
  have hm := main_bounds hx₀ hf hh hh' he
  have hw := window (a:=a) h₃ hp hx hx' hh hh' he
  rw [← hδ] at hm hw
  exact combine hf hu hl hm hw

end PrimeAP.Sharp
end
end

section
open Conjectures.Goldbach.GmUnsmoothPsiApAux PrimePowerAP.FourPole Even4AP.FourPoleEven

noncomputable section

namespace PrimeAP

/-- Lower endpoint of the estimate using the short interval comparison. -/
def upperSharpCut (q : ℕ) : ℕ :=
  match q with
  | 3 => 9025000000000
  | 5 => 8102000000000
  | 7 => 7926000000000
  | 11 => 7876000000000
  | 13 => 7881000000000
  | 17 => 7899000000000
  | 19 => 7907000000000
  | 23 => 7920000000000
  | 29 => 7931000000000
  | 31 => 7933000000000
  | 37 => 7935000000000
  | 41 => 7934000000000
  | 43 => 7932000000000
  | 47 => 7929000000000
  | 53 => 7921000000000
  | 59 => 7911000000000
  | 61 => 7908000000000
  | 67 => 7897000000000
  | 71 => 7889000000000
  | 73 => 7885000000000
  | 79 => 7873000000000
  | 83 => 7865000000000
  | 89 => 7852000000000
  | 97 => 7840000000000
  | 101 => 7840000000000
  | 103 => 7840000000000
  | _ => 10000000000000

open SharpBase

namespace Sharp

private def radius (q : ℕ) : ℕ := Nat.sqrt (upperSharpCut q)

private def value (r f B E : ℝ) : ℝ :=
  (1 + 0.55 * (5.3 * f / r)) * B + (50.17 + 8 * E) / r + 3.197

/- Put √x = r exp t, with r the radius at the lower endpoint. The error
divided by √x grows at most quadratically in t and log x at most linearly.
The cubic (1 + t / 3)^3 therefore suffices to control their product. -/
private theorem final_bound {r x t Q L f B E : ℝ}
    (hx : 1 < x) (hf : 0 ≤ f) (hf' : f ≤ 105)
    (hr : 2800000 ≤ r) (hrx : r ≤ Real.sqrt x)
    (ht : 0 ≤ t) (hy : r * Real.exp t = Real.sqrt x)
    (hlx : Real.log x ≤ E + 2 * t) (hE₀ : 0 ≤ E) (hE : E ≤ 31)
    (hQ : Q ≤ 5) (hL : L ≤ 14) (hZ : core Q L f ≤ B)
    (hB₀ : 0 ≤ B) (hB : B ≤ 29) (h : value r f B E * (3361 * E) ≤ r) :
    Real.sqrt x * (
        (1 + 0.55 * (5.3 * f / Real.sqrt x)) * core Q (L+t) f +
        (50.17 + 8 * Real.log x) / Real.sqrt x +
        3.197) ≤ x / (3361 * Real.log x) := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hlog := Real.log_pos hx
  have hs := Real.sqrt_pos.mpr hx₀
  have hr₀ : 0 < r := by linarith only [hr]
  have hδ : 5.3 * f / Real.sqrt x ≤ 5.3 * f / r := by gcongr
  have hδ' : 5.3 * f / r ≤ 0.001 := by
    rw [div_le_iff₀ hr₀]
    linarith only [hr,hf']
  have h₁ := core_raise hQ hL ht hZ
  have h₂ : (50.17 + 8 * Real.log x) / Real.sqrt x ≤
      (50.17 + 8 * E) / r + 0.001 * t := by
    apply le_trans (div_le_div_of_nonneg_left (by positivity) hr₀ hrx)
    rw [div_le_iff₀ hr₀, add_mul, div_mul_cancel₀ _ hr₀.ne']
    linarith only [mul_le_mul_of_nonneg_right hr ht,hlx,ht]
  have h₃ : (1 + 0.55 * (5.3 * f / Real.sqrt x)) * core Q (L+t) f ≤
      (1 + 0.55 * (5.3 * f / r)) * (B + 7 * t + 0.2 * t ^ 2) := by
    by_cases h' : core Q (L+t) f ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h').trans (by positivity)
    · exact mul_le_mul (by linarith only [hδ]) h₁ (le_of_not_ge h') (by positivity)
  have hA : value r f B E ≤ 35 := by
    have h₄ : (50.17 + 8 * E) / r ≤ 0.001 := by
      rw [div_le_iff₀ hr₀]
      linarith only [hr,hE]
    unfold value
    linarith only [hB,hδ',h₄,mul_le_mul_of_nonneg_right hδ' hB₀]
  rw [le_div_iff₀ (by positivity)]
  have h₅ := final_growth hr ht hA hE h
  rw [hy] at h₅
  rw [mul_assoc]
  apply le_trans _ (Real.mul_self_sqrt hx₀.le).le
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h₅) hs.le
  unfold value
  exact mul_le_mul (by linarith only [h₂,h₃,hδ,ht,sq_nonneg t,
    mul_le_mul_of_nonneg_right hδ' ht, mul_le_mul_of_nonneg_right hδ' (sq_nonneg t)])
    (by linarith only [hlx]) (by positivity) (by positivity)

/- The integer b bounds the quadratic at the endpoint in millionths.
The last two inequalities in endpointOK check this bound and the bound
for the whole expression, with denominators cleared in each case. -/
private def budget (q : ℕ) : ℕ :=
  let f := q - 1
  let j := q - 2
  let r := radius q
  let u := logHi (20*r) - logLo (53*f)
  let l := logLo (20*r) - logHi (53*f)
  let g := logHi q
  (159156 * u ^ 2 * f + 318311 * j * g * u + 628000 * j * g * 10 ^ 6 +
      6688676 * 10 ^ 12 - (486500 * l * f * 10 ^ 6 + 728600 * f * 10 ^ 12)) /
    (10 ^ 12 * f) + 1

private def endpointOK (q : ℕ) : Prop :=
  let f := q - 1
  let j := q - 2
  let r := radius q
  let u := logHi (20*r) - logLo (53*f)
  let l := logLo (20*r) - logHi (53*f)
  let g := logHi q
  let b := budget q
  let e := 2 * logHi r
  7840000000000 ≤ upperSharpCut q ∧
    upperSharpCut q ≤ upperCut q ∧
    e ≤ 31000000 ∧ logHi (53*f) ≤ logLo (20*r) ∧ logLo (53*f) ≤ logHi (20*r) ∧
    u ≤ 14000000 ∧ g ≤ 5000000 ∧ b ≤ 29000000 ∧
    159156 * u ^ 2 * f + 318311 * j * g * u + 628000 * j * g * 10 ^ 6 +
        6688676 * 10 ^ 12 ≤
      b * f * 10 ^ 12 + 486500 * l * f * 10 ^ 6 + 728600 * f * 10 ^ 12 ∧
    ((1000*r+2915*f)*b + (50170000000+8000*e) + 3197*r*1000000) * 3361 * e ≤
      1000 * r * r * 10 ^ 12

private theorem endpointOK_of_prime {q : ℕ} (h₃ : 3 ≤ q) (h₁ : q ≤ 105) (hp : q.Prime) :
    endpointOK q := by
  have h : ∀ p ∈ Finset.Icc 3 105, p.Prime → endpointOK p := by
    unfold endpointOK
    decide +kernel
  exact h q (Finset.mem_Icc.mpr ⟨h₃,h₁⟩) hp

private theorem endpoint_scale {r f b e : ℕ} (hr : 0 < r)
    (h : ((1000*r+2915*f)*b + (50170000000+8000*e) + 3197*r*1000000) * 3361 * e ≤
      1000 * r * r * 10 ^ 12) :
    value (r:ℝ) (f:ℝ) ((b:ℝ) / 1000000) ((e:ℝ) / 1000000) *
      (3361 * ((e:ℝ) / 1000000)) ≤ (r:ℝ) := by
  have h' : ((1000*(r:ℝ)+2915*f)*b + (50170000000+8000*e) + 3197*r*1000000) * 3361 * e ≤
      1000 * r * r * 10 ^ 12 := by exact_mod_cast h
  unfold value
  field_simp
  linarith only [h']

private theorem endpoint {q : ℕ} (h₃ : 3 ≤ q) (h₁ : q ≤ 105) (hp : q.Prime) :
    let f := ((q - 1 : ℕ) : ℝ)
    let r := (radius q : ℝ)
    let Q := ((q - 2 : ℕ) : ℝ) * Real.log (q:ℝ) / f
    let L := Real.log (20*r) - Real.log (53*f)
    let E := ((2 * logHi (radius q) : ℕ) : ℝ) / 1000000
    let B := (budget q : ℝ) / 1000000
    2 * Real.log r ≤ E ∧ E ≤ 31 ∧ Q ≤ 5 ∧ L ≤ 14 ∧ core Q L f ≤ B ∧
      B ≤ 29 ∧ value r f B E * (3361 * E) ≤ r := by
  intro f r Q L E B
  have he := endpointOK_of_prime h₃ h₁ hp
  unfold endpointOK at he
  dsimp only at he
  obtain ⟨hcut,_,hR,h₀,h₂,hU,hG,hB,h,hvalue⟩ := he
  have hr : 1 ≤ radius q := Nat.le_sqrt.mpr (by omega)
  have hf : 0 < q - 1 := by omega
  have hf' : 0 < f := by dsimp [f]; positivity
  have hq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg _
  have hr' := logLo_le_log_le_logHi hr
  have hg' := (logLo_le_log_le_logHi (n:=q) (by omega)).2
  have h2' := logLo_le_log_le_logHi (n:=53 * (q-1)) (by omega)
  have h20' := logLo_le_log_le_logHi (n:=20 * radius q) (by omega)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h2' h20'
  let u := logHi (20 * radius q) - logLo (53 * (q - 1))
  let l := logLo (20 * radius q) - logHi (53 * (q - 1))
  have hL₁ : (l : ℝ) / 1000000 ≤ L := by
    unfold l L f r
    rw [Nat.cast_sub h₀]
    linarith only [h20'.1, h2'.2]
  have hL₂ : L ≤ (u : ℝ) / 1000000 := by
    unfold u L f r
    rw [Nat.cast_sub h₂]
    linarith only [h20'.2, h2'.1]
  have hL₀ : 0 ≤ L := le_trans (by positivity) hL₁
  have hQ : Q ≤ ((q-2:ℕ) : ℝ) * ((logHi q : ℝ) / 1000000) / f := by
    unfold Q
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg' (by positivity)) hf'.le
  have hQ₀ : 0 ≤ Q := by unfold Q; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, endpoint_scale hr hvalue⟩
  · unfold E r
    push_cast
    linarith only [hr'.2]
  · have hr' : ((2 * logHi (radius q) : ℕ) : ℝ) ≤ 31000000 := by exact_mod_cast hR
    unfold E
    linarith only [hr']
  · have h : (logHi q : ℝ) ≤ 5000000 := by exact_mod_cast hG
    have hlog : Real.log (q:ℝ) ≤ 5 := by linarith only [hg',h]
    have hqf : ((q-2:ℕ) : ℝ) ≤ f := by unfold f; exact_mod_cast (by omega : q-2 ≤ q-1)
    unfold Q
    rw [div_le_iff₀ hf', mul_comm (5:ℝ)]
    exact mul_le_mul hqf hlog hq hf'.le
  · have h : (u : ℝ) ≤ 14000000 := by unfold u; exact_mod_cast hU
    linarith only [hL₂,h]
  · apply le_trans (core_poly Q L f hQ₀ hL₀)
    apply le_trans _ (endpoint_real hf h)
    exact core_compare hQ₀ hL₀ hQ hL₂ hL₁
  · have hb : (budget q : ℝ) ≤ 29000000 := by exact_mod_cast hB
    unfold B
    linarith only [hb]

private theorem bound_of_threshold {q n : ℕ} (h₃ : 3 ≤ q) (h₁ : q ≤ 105) (hp : q.Prime)
    (hn : upperSharpCut q ≤ n) :
    let x := (n : ℝ)
    let f := ((q - 1 : ℕ) : ℝ)
    let Q := ((q - 2 : ℕ) : ℝ) * Real.log (q:ℝ) / f
    let δ := 5.3 * f / Real.sqrt x
    Real.sqrt x * (
        (1 + 0.55 * δ) * core Q (Real.log (2 / δ)) f +
        (50.17 + 8 * Real.log x) / Real.sqrt x +
        3.197) ≤ x / (3361 * Real.log x) := by
  intro x f Q δ
  let r := (radius q : ℝ)
  let t := Real.log (Real.sqrt x) - Real.log r
  let L := Real.log (20 * r) - Real.log (53 * f)
  have hcut : 7840000000000 ≤ upperSharpCut q := (endpointOK_of_prime h₃ h₁ hp).1
  have hr : 2800000 ≤ r := by
    unfold r
    exact_mod_cast (Nat.le_sqrt.mpr hcut : 2800000 ≤ radius q)
  have hr₀ : 0 < r := by linarith only [hr]
  have hy : r ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    unfold r x
    rw [sq]
    exact_mod_cast (Nat.le_sqrt.mp le_rfl : radius q * radius q ≤ upperSharpCut q).trans hn
  have hx : 1 < x := by unfold x; exact_mod_cast (by omega : 1 < n)
  have hx₀ : 0 < x := by linarith only [hx]
  have hf : 0 < f := by unfold f; exact_mod_cast (by omega : 0 < q - 1)
  have hs := Real.sqrt_pos.mpr hx₀
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hr₀ hy)
  have he : r * Real.exp t = Real.sqrt x := by
    unfold t
    rw [Real.exp_sub, Real.exp_log hs, Real.exp_log hr₀]
    field_simp
  have hf' : f ≤ 105 := by unfold f; exact_mod_cast (by omega : q - 1 ≤ 105)
  have hL : Real.log (2 / δ) = L + t := by
    have : 2 / δ = 20 * Real.sqrt x / (53 * f) := by unfold δ; field_simp; ring
    rw [this, Real.log_div (by positivity) (by positivity)]
    unfold L t
    rw [Real.log_mul (by norm_num) hs.ne', Real.log_mul (by norm_num) hr₀.ne']
    ring
  obtain ⟨hlogr,hE,hQ,hL',hZ,hB,hvalue⟩ := endpoint h₃ h₁ hp
  have hlx : Real.log x ≤ ((2 * logHi (radius q) : ℕ) : ℝ) / 1000000 + 2 * t := by
    unfold t r
    linarith only [Real.log_sqrt hx₀.le,hlogr]
  rw [hL]
  exact final_bound hx hf.le hf' hr hy ht he hlx (by positivity) hE hQ hL' hZ
    (by positivity) hB hvalue

end Sharp

open Sharp

theorem upper_sharp (hGRH : GRHHyp) {q a n : ℕ}
    (h3 : 3 ≤ q) (h105 : q ≤ 105) (hp : q.Prime) (hc : a.Coprime q)
    (hn : upperSharpCut q ≤ n) :
    |(∑ k ∈ Finset.range (n+1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
      (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log n) := by
  by_cases hhi : upperCut q ≤ n
  · exact upper_of_cut hGRH h3 h105 hp hc hhi
  have hn₁ : (n:ℝ) ≤ 11000000000000 := by
    have h := upperCut_le h3 h105 hp
    exact_mod_cast (by split at h <;> omega : n ≤ 11000000000000)
  have hn' : (7840000000000 : ℝ) ≤ n := by
    exact_mod_cast (show 7840000000000 ≤ upperSharpCut q from (endpointOK_of_prime h3 h105 hp).1).trans hn
  have hb := short_smooth hGRH h3 h105 hp hc hn' hn₁
  dsimp only at hb
  have : 1 ∉ ({q} : Finset ℕ) := by simpa using hp.ne_one.symm
  rw [hp.divisors, Finset.sum_insert this, Finset.sum_singleton,
    Nat.totient_prime hp, prime_pole hp, prime_phi hp] at hb
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Int.cast_natCast,
    zero_div, add_zero] at hb
  rw [psi_eq, Nat.totient_prime hp]
  exact hb.trans (bound_of_threshold h3 h105 hp hn)

end PrimeAP
end
end

section
/-! On the open strip use the pinned Dirichlet zero theorem. At and to the
right of the line of absolute convergence use the nonvanishing theorem.
The finite estimates cover all integers through the analytic threshold. -/

namespace PrimeAP

theorem no_zeros : Conjectures.Goldbach.GmUnsmoothPsiApAux.GRHHyp := by
  intro q _ χ s hs hχ
  rcases lt_or_ge s.re 1 with h | h
  · intro hz
    exact (ne_of_gt hs) (LFunction_eq_zero_re q χ s (by linarith) h hz)
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχ h

def ready (q : ℕ) : Prop :=
  ∃ X : ℕ, 10^12 < X ∧ upperSharpCut q ≤ X ∧ LowCert X q

theorem strong {q a n : ℕ} (H : ready q) (h3 : 3 ≤ q) (h105 : q ≤ 105)
    (hp : q.Prime) (ha : a < q) (hc : a.Coprime q) (hn : 10^12 ≤ n) :
    |(∑ k ∈ Finset.range (n+1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
     (n : ℝ) / q.totient| ≤ (n : ℝ) / (3361 * Real.log n) := by
  obtain ⟨X, hX, hx, c⟩ := H
  rcases le_total n X with h | h
  · exact Low14.main_of_cert c ha hc hn h hX
  exact upper_sharp no_zeros h3 h105 hp hc (hx.trans h)

theorem bound {q a n : ℕ} (H : ready q) (h3 : 3 ≤ q) (h105 : q ≤ 105)
    (hp : q.Prime) (ha : a < q) (hc : a.Coprime q) (hn : 10^12 ≤ n) :
    |(∑ k ∈ Finset.range (n+1) with k % q = a % q, ArithmeticFunction.vonMangoldt k) -
     (n : ℝ) / q.totient| ≤ (n : ℝ) / (3360 * Real.log n) := by
  refine (strong H h3 h105 hp ha hc hn).trans ?_
  have logpos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem listed {q : ℕ} (h3 : 3 ≤ q) (h105 : q ≤ 105) (hp : q.Prime) :
    q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
      61, 67, 71, 73, 79, 83, 89, 97, 101, 103] := by
  have all : ∀ u : Fin 106, 3 ≤ u.val → u.val.Prime →
      u.val ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
        61, 67, 71, 73, 79, 83, 89, 97, 101, 103] := by decide +kernel
  exact all ⟨q, by omega⟩ h3 hp

end PrimeAP
end
