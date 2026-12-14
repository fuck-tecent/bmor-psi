import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.StrictTwo
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.PowLong

/-!
yxydw98, 77918ecd6, Apache-2.0.
For the powers of two we retain the center and integer scale of
Task526c9b49614d44d25300ea64.Edges2.  The strict short sum ends one step
before the register x.  The last long summand and the last von Mangoldt
value together use at most two units of the discrepancy parameter.
-/
noncomputable section
namespace QuadAP
open Finset Ap2PowBoxes Ap2PowNode Ap2PowLong Ap2PowLogShort Ap2PowWheelCertificate
open Ap2PowCenter Ap2PowResolvedCoarse Ap2PowEdges
open scoped ArithmeticFunction.Moebius

private theorem last_long_le {B x : ℕ} (hB : 0 < B) (hx : 1 ≤ x) :
    |long B x| ≤ ((nonzeroDivs B x).card : ℝ) * Real.log x := by
  let S := (factors B x).filter (fun dm => μ dm.1 ≠ 0)
  have hc : S.card ≤ (nonzeroDivs B x).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · rintro ⟨d, m⟩ h
      obtain ⟨h', hμ⟩ := mem_filter.mp h
      obtain ⟨hm, hmB, hd, _⟩ := mem_filter.mp h'
      have hdm : d * m = x := (Nat.mem_divisorsAntidiagonal.mp hm).1
      have hmul : d * B ≤ x := (Nat.mul_le_mul_left d hmB.le).trans_eq hdm
      have hd' : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at hdm; omega)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd', (Nat.le_div_iff_mul_le hB).mpr hmul⟩, hd⟩, hμ⟩
    · rintro ⟨d, m⟩ hm ⟨e, n⟩ hn he
      change d = e at he
      subst e
      have hdm : d * m = x := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_filter.mp hm).1).1).1
      have hdn : d * n = x := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      have hd' : 0 < d := Nat.pos_of_ne_zero (by intro hz; rw [hz, zero_mul] at hdm; omega)
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd' (hdm.trans hdn.symm))
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  rw [Ap2PowLong.mass_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ dm ∈ factors B x, if μ dm.1 ≠ 0 then Real.log x else 0 := by
      apply Finset.sum_le_sum
      intro dm hd
      have e := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hd).1).1
      by_cases hz : μ dm.1 = 0
      · simp [hz]
      · have hm : |(μ dm.1 : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := dm.1)
        rw [e, abs_mul, abs_of_nonneg hlog, ite_eq_left hz]
        exact mul_le_of_le_one_left hlog hm
    _ = (S.card : ℝ) * Real.log x := by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hlog

private theorem split_last (q a x : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), f n) =
      (∑ n ∈ (range x).filter (fun n => n % q = a % q), f n) +
        (if x % q = a % q then f x else 0) := by
  rw [sum_filter, sum_filter, sum_range_succ]

private theorem mass_at_cut {B q a x : ℕ} {D center : ℝ}
    (ha : a < q) (hB : 1 ≤ B) (hl : B ≤ x) (hx : 2 ≤ x)
    (hprod : x < (B + 1) * (B + 1)) (hcap : x < 37 ^ 8)
    (htot : |(∑ n ∈ (range (x + 1)).filter (fun n => n % q = a), long B n) - center| ≤
      ((nonzeroDivs B x).card : ℝ) * ((D - 2) * Real.log x)) :
    let s := ∑ n ∈ (range x).filter (fun n => n % q = a % q), short B n
    let err := ((nonzeroDivs B x).card : ℝ) * (D * Real.log x)
    s + center - err ≤ psi q a x ∧ psi q a x ≤ s + center + err + 11 * Real.log x := by
  intro s err
  have hm := full_mass_bounds B q a (x - 1) hB (by omega)
    (by omega) ((show x - 1 < 37 ^ 8 by omega).trans_le (by decide))
  simp only [mass, Nat.sub_add_cancel (by omega : 1 ≤ x), sum_add_distrib] at hm
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hmono := Real.log_le_log (by exact_mod_cast (show 0 < x - 1 by omega) : (0 : ℝ) < (x - 1 : ℕ))
    (show ((x - 1 : ℕ) : ℝ) ≤ x by exact_mod_cast Nat.sub_le x 1)
  have hnz : 1 ∈ nonzeroDivs B x :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hB).mpr
      (by simpa)⟩, Nat.coprime_one_left _⟩, by simp⟩
  have hcard : (1 : ℝ) ≤ (nonzeroDivs B x).card := by exact_mod_cast Finset.card_pos.mpr ⟨1, hnz⟩
  have hpay := le_mul_of_one_le_left hlog hcard
  have hv : 0 ≤ (if x % q = a % q then ArithmeticFunction.vonMangoldt x else 0) ∧
      (if x % q = a % q then ArithmeticFunction.vonMangoldt x else 0) ≤ Real.log x := by
    split
    · exact ⟨ArithmeticFunction.vonMangoldt_nonneg, ArithmeticFunction.vonMangoldt_le_log⟩
    · exact ⟨le_rfl, hlog⟩
  have h₁ : |if x % q = a % q then long B x else 0| ≤
      ((nonzeroDivs B x).card : ℝ) * Real.log x := by
    split
    · exact last_long_le hB (by omega)
    · simpa using (hlog.trans hpay)
  have htot' : |(∑ n ∈ (range (x + 1)).filter (fun n => n % q = a % q), long B n) - center| ≤
      ((nonzeroDivs B x).card : ℝ) * ((D - 2) * Real.log x) := by
    simpa only [Nat.mod_eq_of_lt ha] using htot
  rw [split_last] at htot'
  rw [psi, split_last]
  dsimp only [s, err]
  constructor <;> linarith only [hm.1, hm.2, hmono, hpay, hv.1, hv.2,
    (abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp htot').1, (abs_le.mp htot').2]

private theorem clear_scale {f rd R₀ F₀ H ρ D z J L m s v sl su cl cu : ℝ}
    (hR : 0 < R₀) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : 0 ≤ z) (hD : 0 ≤ D)
    (rden : rd = 840 * R₀ * f) (rcenter : rd * ρ = 840 * H * (F₀ * R₀))
    (hlog : R₀ * L ≤ J) (slo : sl ≤ 840 * R₀ * s) (shi : 840 * R₀ * s ≤ su)
    (clo : cl ≤ F₀ * R₀ * m) (chi : F₀ * R₀ * m ≤ cu)
    (vl : s + ρ * m - z * (D * L) ≤ v) (vu : v ≤ s + ρ * m + z * (D * L) + 11 * L) :
    f * sl + 840 * H * cl - 840 * f * z * D * J ≤ rd * v ∧
    rd * v ≤ f * su + 840 * H * cu + 840 * f * (z * D + 11) * J := by
  have hr : 0 ≤ rd := by rw [rden]; positivity
  have cL := mul_le_mul_of_nonneg_left clo (show 0 ≤ 840 * H by positivity)
  have cU := mul_le_mul_of_nonneg_left chi (show 0 ≤ 840 * H by positivity)
  have sL := mul_le_mul_of_nonneg_left slo hf
  have sU := mul_le_mul_of_nonneg_left shi hf
  have eL := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * z * D by positivity)
  have eU := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 840 * f * (z * D + 11) by positivity)
  have lv := mul_le_mul_of_nonneg_left vl hr
  have uv := mul_le_mul_of_nonneg_left vu hr
  have cE : rd * (ρ * m) = 840 * H * (F₀ * R₀ * m) := by rw [← mul_assoc, rcenter]; ring
  simp only [mul_add, mul_sub, cE] at lv uv
  rw [rden] at lv uv ⊢
  exact ⟨by linarith only [cL,sL,eL,lv], by linarith only [cU,sU,eU,uv]⟩

theorem box_sound_of_total {q dR a x J D : ℕ} {w : Box}
    (hdR : 0 < dR) (hdR_div : dR ∣ 4194304) (ha : a < q) (hJ : 0 < J)
    (hl : Real.log ((x : ℝ) - 1) < (J : ℝ) / ((4194304 / dR : ℕ) : ℝ))
    (hu : (J : ℝ) / ((4194304 / dR : ℕ) : ℝ) ≤ Real.log x)
    (hw : w = times (dR : ℤ) (strictCoarseExact (4194304 / dR) q capB a J))
    (xlow : 90000000000 ≤ x) (xhigh : x ≤ 1100000000000)
    (htot : |(∑ n ∈ (range (x + 1)).filter (fun n => n % q = a), long capB n) -
      ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) *
        ∑ d ∈ divs capB x, (μ d : ℝ) * mainTerm capB x d| ≤
      ((nonzeroDivs capB x).card : ℝ) * (((D : ℝ) - 2) * Real.log x)) :
    Contains (boxWith w q D x) ((boxScale q : ℝ) * psi q a x) := by
  let R := 4194304 / dR
  have hq : 0 < q := by omega
  have hR : 0 < R := Nat.div_pos (Nat.le_of_dvd (by norm_num) hdR_div) hdR
  have hDR : (dR : ℝ) * R = 4194304 := by
    exact_mod_cast (show dR * R = 4194304 from Nat.mul_div_cancel' hdR_div)
  have hB : 0 < capB := by decide
  have hx : 1 ≤ x := by omega
  have hcap : x < 37 ^ 8 := xhigh.trans_lt (by decide)
  have hprod : x < (capB + 1) * (capB + 1) := xhigh.trans_lt (by decide)
  have hb := mass_at_cut ha hB (by unfold capB; omega) (by omega) hprod hcap htot
  have hlog := bin_le_log 4194304 (by norm_num) (n := x) hx
  have cc := center_ok hB (show 3 ≤ x by omega)
  let s := ∑ n ∈ (range x).filter (fun n => n % q = a % q), short capB n
  have hs : Contains w (840 * 4194304 * s) := by
    rw [hw]
    have hs := strictCoarseExact_ok (a := a) (x := x - 1) hR hq hB
      (by omega) (by omega) hJ (by simpa only [Nat.cast_sub hx, Nat.cast_one] using hl)
      (by simpa only [Nat.cast_sub hx, Nat.cast_one, sub_add_cancel] using hu)
    rw [Nat.sub_add_cancel hx] at hs
    have e : (dR : ℝ) * (840 * R * s) = 840 * 4194304 * s := by rw [← hDR]; ring
    rw [← e, ← Int.cast_natCast (R := ℝ) dR]
    exact times_ok _ hs
  have rden : (boxScale q : ℝ) = 840 * (4194304 : ℝ) * (fac q : ℝ) := by
    unfold boxScale; push_cast; ring
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have wpos : (0 : ℝ) < wheel := by norm_num [wheel]
  have rc : (boxScale q : ℝ) * ((phiWheel : ℝ) / ((wheel : ℝ) * q.totient)) =
      840 * phiWheel * ((F : ℝ) * 4194304) := by
    rw [rden]; unfold fac; push_cast; field_simp
  have H := clear_scale (J := (logBinMax x : ℝ) + 1) (by norm_num) (Nat.cast_nonneg _)
    (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _) rden rc
    (by dsimp [logBinMax]; linarith only [hlog.2]) hs.1 hs.2 cc.1 cc.2 hb.1 hb.2
  simpa only [boxWith, Contains, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] using H

theorem box_sound_of {k dR a x J : ℕ} {w : Box} (hk : k ≤ 4)
    (hdR : 0 < dR) (hdR_div : dR ∣ 4194304) (ha : a < 4 * 2^k) (hc : a.Coprime (4 * 2^k))
    (hJ : 0 < J)
    (hl : Real.log ((x : ℝ) - 1) < (J : ℝ) / ((4194304 / dR : ℕ) : ℝ))
    (hu : (J : ℝ) / ((4194304 / dR : ℕ) : ℝ) ≤ Real.log x)
    (hw : w = times (dR : ℤ) (strictCoarseExact (4194304 / dR) (4 * 2^k) capB a J))
    (xlow : 90000000000 ≤ x) (xhigh : x ≤ 1100000000000) :
    Contains (boxWith w (4 * 2^k) (dValK k) x) ((boxScale (4 * 2^k) : ℝ) * psi (4 * 2^k) a x) :=
  box_sound_of_total hdR hdR_div ha hJ hl hu hw xlow xhigh (PowLong.total hk ha hc xlow xhigh)

end QuadAP
end
