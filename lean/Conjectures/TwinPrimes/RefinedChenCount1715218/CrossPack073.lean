import Conjectures.TwinPrimes.RefinedChenCount1715218.CrossPack069
import Conjectures.TwinPrimes.RefinedChenCount1715218.LirawPack072
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedChars
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedPhase
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartCrossLiBudget

open Filter Finset Real SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical

namespace Chen1715.Li

noncomputable section

private theorem raw_coefficients_le (J : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (x : ℝ) (N R S : ℕ)
      (α : ℕ → ℂ) (w : ℕ → ℕ → ℂ),
      1 ≤ x → 1 ≤ N → 1 ≤ R → 1 ≤ S → (N : ℝ) ≤ x →
      ((4 * (R * S) : ℕ) : ℝ) ≤ x →
      (∀ n ∈ Icc N (2*N), ‖α n‖ ≤ (Real.log x * (n.divisors.card : ℝ))^4) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S),
        ‖w r s‖ ≤ ((r.divisors.card : ℝ) * (s.divisors.card : ℝ))^J) →
      (∀ n ∈ Icc N (2*N), ‖α n‖ ≤ a * x^δ) ∧
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ b * x^δ) := by
  let κ := δ / 8
  let η := δ / (2 * ((J + 1 : ℕ) : ℝ))
  have hκ : 0 < κ := by unfold κ; positivity
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨a, ha, hτa⟩ := tau_le_const_rpow κ hκ
  obtain ⟨b, hb, hτb⟩ := tau_le_const_rpow η hη
  refine ⟨(a * (2 : ℝ)^κ / κ)^4, (b^2)^J, by positivity, by positivity, ?_⟩
  intro x N R S α w hx hN hR hS hNx hT hα hw
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hl0 := Real.log_nonneg hx
  have hlog := Real.log_le_rpow_div hx0.le hκ
  constructor
  · intro n hn
    have hn0 : 1 ≤ n := hN.trans (mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ 2 * x := (by exact_mod_cast (mem_Icc.mp hn).2 :
      (n : ℝ) ≤ 2 * N).trans (by gcongr)
    have hτn : (n.divisors.card : ℝ) ≤ a * (2 : ℝ)^κ * x^κ := by
      calc
        _ ≤ a * (n : ℝ)^κ := hτa n hn0
        _ ≤ a * (2 * x)^κ := by gcongr
        _ = _ := by rw [Real.mul_rpow (by norm_num) hx0.le, mul_assoc]
    calc
      _ ≤ (Real.log x * (n.divisors.card : ℝ))^4 := hα n hn
      _ ≤ ((x^κ / κ) * (a * (2 : ℝ)^κ * x^κ))^4 := by gcongr
      _ = _ := by
        have heq : (x^κ / κ) * (a * (2 : ℝ)^κ * x^κ) =
            (a * (2 : ℝ)^κ / κ) * x^(2 * κ) := by
          rw [two_mul, Real.rpow_add hx0]
          ring
        rw [heq, mul_pow]
        apply congrArg (fun z : ℝ => (a * (2 : ℝ)^κ / κ)^4 * z)
        rw [← Real.rpow_natCast (x^(2 * κ)) 4, ← Real.rpow_mul hx0.le]
        congr 1
        norm_num [κ]
        ring
  · intro r hr s hs
    have hrx : (r : ℝ) ≤ x := by
      have hrT : r ≤ 4 * (R * S) := (mem_Icc.mp hr).2.trans (by nlinarith)
      exact (by exact_mod_cast hrT : (r : ℝ) ≤ ((4 * (R * S) : ℕ) : ℝ)).trans hT
    have hsx : (s : ℝ) ≤ x := by
      have hsT : s ≤ 4 * (R * S) := (mem_Icc.mp hs).2.trans (by nlinarith)
      exact (by exact_mod_cast hsT : (s : ℝ) ≤ ((4 * (R * S) : ℕ) : ℝ)).trans hT
    have hτr : (r.divisors.card : ℝ) ≤ b * x^η :=
      (hτb r (hR.trans (mem_Icc.mp hr).1)).trans (by gcongr)
    have hτs : (s.divisors.card : ℝ) ≤ b * x^η :=
      (hτb s (hS.trans (mem_Icc.mp hs).1)).trans (by gcongr)
    have hexp : 2 * η * (J : ℝ) ≤ δ := by
      unfold η
      have hden : (0 : ℝ) < 2 * ((J + 1 : ℕ) : ℝ) := by positivity
      field_simp [hden.ne']
      push_cast
      linarith
    calc
      _ ≤ ((r.divisors.card : ℝ) * (s.divisors.card : ℝ))^J := hw r hr s hs
      _ ≤ ((b * x^η) * (b * x^η))^J := by gcongr
      _ = (b^2)^J * x^(2*η*(J : ℝ)) := by
        have heq : (b * x^η) * (b * x^η) = b^2 * x^(2*η) := by
          rw [two_mul, Real.rpow_add hx0]
          ring
        rw [heq, mul_pow, ← Real.rpow_natCast (x^(2*η)) J, ← Real.rpow_mul hx0.le]
      _ ≤ _ := by gcongr

set_option maxHeartbeats 700000 in

 
theorem eventually_rawE_budget (hspec : SpectralInput) (A J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {e M N Q R S : ℕ},
      RangesE X (smoothY X) (smoothZ X) e M N Q R S (frequencyCutoff X M Q R S) →
      auxiliaryScale X ≤ e →
      ∀ {M₀ : ℝ} {α : ℕ → ℂ} {w : ℕ → ℕ → ℂ},
      |M₀| ≤ 4*M →
      (∀ n ∈ Icc N (2*N), ‖α n‖ ≤ (Real.log (X : ℝ) * (n.divisors.card : ℝ))^4) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S),
        ‖w r s‖ ≤ ((r.divisors.card : ℝ) * (s.divisors.card : ℝ))^J) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ (r*s).Coprime e → w r s = 0) →
      ‖rawE α (splitWeight R S w) e M N Q R S (frequencyCutoff X M Q R S) M₀‖ ≤
        (N : ℝ)^2 / ((Q : ℝ) * auxiliaryScale X * (Real.log (X : ℝ))^A) := by
  let δ : ℝ := 1/10^12
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨a, b, ha, hb, hwgt⟩ := raw_coefficients_le J hδ
  let C := a^2 * b^2
  have hC : 0 < C := by unfold C; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (A : ℝ)
    (by norm_num : (0 : ℝ) < 71/10^12)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hlog := hsmall.bound (inv_pos.mpr hC)
  have hraw := tendsto_natCast_atTop_atTop.eventually (rawE_le hspec)
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_auxiliaryScale_bounds, hlog, hraw]
    with X hX hAux hlog hraw
  intro e M N Q R S m he M₀ α w hM₀ hα hw hcop
  let x : ℝ := X
  have hx2 : 1 < x := by unfold x; exact_mod_cast (show 1 < X by omega)
  have hx0 : 0 < x := zero_lt_one.trans hx2
  have hE : (0 : ℝ) < auxiliaryScale x := by
    have hePos : 0 < auxiliaryScale X := Nat.zero_lt_of_lt hAux.1
    unfold x
    exact_mod_cast hePos
  have hQ : (0 : ℝ) < Q := by exact_mod_cast m.hq
  have he0 : (0 : ℝ) < e := by exact_mod_cast m.he
  have heE : (auxiliaryScale x : ℝ) ≤ e := by exact_mod_cast he
  have hlog0 : 0 < Real.log x := Real.log_pos hx2
  obtain ⟨hαA, hwB⟩ := hwgt x N R S α w hx2.le m.hn.le m.hr m.hs m.hnhi m.tbound hα hw
  have hp : x^(1/10^10 : ℝ) * Real.sqrt (smoothY x / smoothZ x) = x^(-75/10^12 : ℝ) := by
    unfold smoothY smoothZ
    rw [← Real.rpow_sub hx0, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    norm_num
  have hlog' : Real.log x ^ A ≤ C⁻¹ * x^(71/10^12 : ℝ) := by
    change ‖Real.log x ^ (A : ℝ)‖ ≤ C⁻¹ * ‖x^(71/10^12 : ℝ)‖ at hlog
    rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hlog
    exact hlog
  have hbudget : C * x^(-71/10^12 : ℝ) ≤ (Real.log x ^ A)⁻¹ := by
    rw [show (-71/10^12 : ℝ) = -(71/10^12 : ℝ) by norm_num,
      Real.rpow_neg hx0.le, ← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hh := mul_le_mul_of_nonneg_left hlog' hC.le
    rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul] at hh
    simpa only [one_mul] using hh
  apply (hraw m hM₀ (show 0 ≤ b * x^δ by positivity) hαA hwB hcop).trans
  calc
    _ = (C * x^(-71/10^12 : ℝ)) * ((N : ℝ)^2 / (Q * e)) := by
      rw [mul_assoc (_ / _) (x^(1/10^10 : ℝ)), hp]
      unfold C
      have hEq : (x^δ)^2 * (x^δ)^2 * x^(-75/10^12 : ℝ) = x^(-71/10^12 : ℝ) := by
        rw [← Real.rpow_natCast (x^δ) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
          ← Real.rpow_add hx0]
        congr 1
        norm_num [δ]
      rw [← hEq]
      ring
    _ ≤ (Real.log x ^ A)⁻¹ * ((N : ℝ)^2 / (Q * e)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ ≤ (Real.log x ^ A)⁻¹ * ((N : ℝ)^2 / (Q * auxiliaryScale x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left heE hQ.le)
    _ = _ := by unfold x; simp only [div_eq_mul_inv, mul_inv_rev]; ring

end

end Chen1715.Li

end PartCrossLiBudget

section PartCrossKloosterman

open Finset TwinSwitch.RChenDisp

namespace Chen1715.Cross

noncomputable section

 
def compositeReciprocalBound (p : ℕ) (A : ℤ) : ℝ :=
  (p.divisors.card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs p : ℝ) * p) *
    (10 + 2 * Real.log p)

theorem compositeReciprocalBound_nonneg (p : ℕ) [NeZero p] (A : ℤ) :
    0 ≤ compositeReciprocalBound p A := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hlog := Real.log_nonneg hp
  unfold compositeReciprocalBound
  positivity

@[simp] theorem compositeReciprocalBound_neg (p : ℕ) (A : ℤ) :
    compositeReciprocalBound p (-A) = compositeReciprocalBound p A := by
  simp [compositeReciprocalBound]

 
theorem norm_odd_weighted_inverse_le
    {p B k r : ℕ} [NeZero p] (hpo : Odd p) (hBp : B ≤ 3 * p)
    (hr : Nat.Coprime r p) (hk : 0 < k) (A : ℤ)
    (W : ℕ → ℂ) (U V : ℝ) (hV : 0 ≤ V)
    (hU : ∀ t ≤ B, ‖W t‖ ≤ U)
    (hW : ∀ j l, j ≤ l → l ≤ B → ‖W l - W j‖ ≤ V * ((l : ℝ) - j)) :
    ‖∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q ∧ Nat.Coprime q p),
        W q * inversePhase p A (q * r)‖ ≤ (U + V * B) * compositeReciprocalBound p A := by
  classical
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hC0 := compositeReciprocalBound_nonneg p A
  by_cases hgood : k ≤ B ∧ Odd k ∧ Nat.Coprime k p
  swap
  · have hEmpty : (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q ∧ Nat.Coprime q p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hi, ho, hdvd, hcop⟩ := mem_filter.mp hq
      exact hgood ⟨(Nat.le_of_dvd (mem_Icc.mp hi).1 hdvd).trans (mem_Icc.mp hi).2,
        by obtain ⟨u, rfl⟩ := hdvd; exact (Nat.odd_mul.mp ho).1,
        hcop.coprime_dvd_left hdvd⟩
    rw [hEmpty, sum_empty, norm_zero]
    positivity
  obtain ⟨hkb, hko, hck⟩ := hgood
  have hFilter :
      (Icc 1 B).filter (fun q => Odd q ∧ k ∣ q ∧ Nat.Coprime q p) =
      ((Icc 1 B).filter (fun q => Odd q ∧ k ∣ q)).filter (fun q => Nat.Coprime q p) := by
    ext q
    simp [and_assoc]
  rw [hFilter, sum_filter, sum_odd_multiples B k hk hko]
  let L := (B / k + 1) / 2
  have hLpos : 0 < L := by
    dsimp [L]
    have : 1 ≤ B / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hkb)
    omega
  have hqB : k + (2 * k) * (L - 1) ≤ B := by
    have h : 2 * (L - 1) + 1 ≤ B / k := by dsimp [L] at *; omega
    have hh := (Nat.le_div_iff_mul_le hk).mp h
    convert hh using 1
    ring
  have hfEq (t : ℕ) : k * (2 * t + 1) = k + 2 * k * t := by ring
  simp only [hfEq]
  let c (t : ℕ) : ℤ := (((2 * k) * r : ℕ) : ℤ) * (t : ℤ) + ((k * r : ℕ) : ℤ)
  let f (t : ℕ) := if Nat.Coprime (k + 2 * k * t) p then
    inversePhase p A ((k + 2 * k * t) * r) else 0
  let w (t : ℕ) := W (k + 2 * k * t)
  have hwf (t : ℕ) : (if Nat.Coprime (k + 2 * k * t) p then
      W (k + 2 * k * t) * inversePhase p A ((k + 2 * k * t) * r) else 0) =
      w t * f t := by
    by_cases ht : Nat.Coprime (k + 2 * k * t) p <;> simp [w, f, ht]
  simp only [hwf]
  change ‖∑ t ∈ range L, w t * f t‖ ≤ _
  have hstep : Nat.Coprime ((2 * k) * r) p := (hpo.coprime_two_left.mul_left hck).mul_left hr
  have hc (t : ℕ) : (c t : ZMod p) = (((k + 2 * k * t) * r : ℕ) : ZMod p) := by
    dsimp [c]
    push_cast
    ring
  have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hlog : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p))
  have hg0 : (0 : ℝ) ≤ Nat.gcd A.natAbs p := Nat.cast_nonneg _
  have hg : (Nat.gcd A.natAbs p : ℝ) ≤ p := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.gcd_dvd_right A.natAbs p)
  have hsqrt : (Nat.gcd A.natAbs p : ℝ) ≤ Real.sqrt ((Nat.gcd A.natAbs p : ℝ) * p) := by
    apply (Real.le_sqrt hg0 (by positivity)).mpr
    simpa [pow_two] using mul_le_mul_of_nonneg_left hg hg0
  have hprefix (j : ℕ) (hj : j ≤ L) : ‖∑ t ∈ range j, f t‖ ≤ compositeReciprocalBound p A := by
    have hratio : (j : ℝ) / p ≤ 3 := by
      apply (div_le_iff₀ hpR).mpr
      have hLB : L ≤ B := by
        dsimp [L]
        have := Nat.div_le_self B k
        omega
      exact_mod_cast hj.trans (hLB.trans hBp)
    have hs : (∑ t ∈ range j, f t) = ∑ t ∈ (range j).filter
        (fun t => IsUnit (c t : ZMod p)),
        SwitchSqrt.eC (0 * (t : ℝ)) *
          SwitchSqrt.eC ((A : ℝ) * ((((c t : ZMod p)⁻¹).val : ℕ) : ℝ) / (p : ℝ)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      simp only [hc, ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_left, f, inversePhase,
        zero_mul, SwitchSqrt.eC_zero, one_mul]
      by_cases ht : Nat.Coprime (k + 2 * k * t) p
      · rw [ite_eq_left ht, ite_eq_left (And.intro ht hr)]
      · rw [ite_eq_right ht, ite_eq_right (fun h => ht h.1)]
    rw [hs]
    have hInc := SwitchSqrt.incomplete_kloosterman_ap_bound p j ((2 * k) * r)
      ((k * r : ℕ) : ℤ) A 0 hstep
    change ‖∑ t ∈ (range j).filter (fun t => IsUnit (c t : ZMod p)),
        SwitchSqrt.eC (0 * (t : ℝ)) *
          SwitchSqrt.eC ((A : ℝ) * ((((c t : ZMod p)⁻¹).val : ℕ) : ℝ) / (p : ℝ))‖ ≤ _ at hInc
    apply hInc.trans
    unfold compositeReciprocalBound
    calc
      _ ≤ 3 * (p.divisors.card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs p : ℝ) * p) +
          (p.divisors.card : ℝ) * Real.sqrt ((Nat.gcd A.natAbs p : ℝ) * p) *
            (3 + 2 * (Real.log (p : ℝ) + 2)) := by gcongr
      _ = _ := by ring
  apply (norm_range_weighted_le f w L _ hprefix).trans
  exact mul_le_mul_of_nonneg_right
    (progression_variation_le W k (2 * k) L B U V hV hqB hU hW) hC0

end

end Chen1715.Cross

end PartCrossKloosterman

section PartCrossFixed

open Finset TwinSwitch.RChenDisp
open scoped ArithmeticFunction.Moebius

namespace Chen1715.Cross

noncomputable section

private theorem sum_moebius_dvd (j q : ℕ) (hj : j ≠ 0) :
    (∑ d ∈ j.divisors, if d ∣ q then (μ d : ℂ) else 0) =
      if Nat.Coprime q j then 1 else 0 := by
  classical
  rw [← sum_filter]
  have hfilter : j.divisors.filter (fun d => d ∣ q) =
      j.divisors.filter (fun d => d ∣ q.gcd j) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [hfilter, Nat.divisors_filter_dvd_of_dvd hj (Nat.gcd_dvd_right q j)]
  have hsum := congrArg (fun f : ArithmeticFunction ℤ => f (q.gcd j))
    ArithmeticFunction.moebius_mul_coe_zeta
  change ((μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) (q.gcd j)) =
    (1 : ArithmeticFunction ℤ) (q.gcd j) at hsum
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hsum
  by_cases hc : Nat.Coprime q j
  · rw [ite_eq_left hc]
    rw [ite_eq_left hc.gcd_eq_one] at hsum
    exact_mod_cast hsum
  · rw [ite_eq_right hc]
    rw [ite_eq_right hc] at hsum
    exact_mod_cast hsum

private theorem norm_sum_coprime_le (I : Finset ℕ) (j : ℕ) (hj : j ≠ 0)
    (F : ℕ → ℂ) (C : ℝ)
    (h : ∀ d ∈ j.divisors, ‖∑ q ∈ I.filter (fun q => d ∣ q), F q‖ ≤ C) :
    ‖∑ q ∈ I.filter (fun q => Nat.Coprime q j), F q‖ ≤ (j.divisors.card : ℝ) * C := by
  classical
  have hsum : (∑ q ∈ I.filter (fun q => Nat.Coprime q j), F q) =
      ∑ d ∈ j.divisors, (μ d : ℂ) * ∑ q ∈ I.filter (fun q => d ∣ q), F q := by
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    have hterm (d : ℕ) :
        (μ d : ℂ) * (if d ∣ q then F q else 0) =
          (if d ∣ q then (μ d : ℂ) else 0) * F q := by
      by_cases hd : d ∣ q <;> simp [hd]
    simp_rw [hterm]
    rw [← sum_mul, sum_moebius_dvd j q hj]
    by_cases hq : Nat.Coprime q j <;> simp [hq]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ j.divisors, C := by
      apply sum_le_sum
      intro d hd
      rw [norm_mul]
      have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or d with hm | hm | hm <;> simp [hm]
      exact (mul_le_mul hμ (h _ hd) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ = _ := by simp

 
private theorem norm_firstFrequency_dvd_le
    {p B d r : ℕ} [NeZero p] (hpo : Odd p) (hB : 1 ≤ B) (hBp : B ≤ 3 * p)
    (hd : 0 < d) (hr : 0 < r) (hrp : Nat.Coprime r p)
    (A : ℤ) (W : ℕ → ℂ) (U V : ℝ) (hV : 0 ≤ V)
    (hU : ∀ t ≤ B, ‖firstFrequencyWeight p r A W t‖ ≤ U)
    (hW : ∀ j k, j ≤ k → k ≤ B →
      ‖firstFrequencyWeight p r A W k - firstFrequencyWeight p r A W j‖ ≤
        V * ((k : ℝ) - j)) :
    ‖∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ d ∣ q ∧ Nat.Coprime q p),
        W q / ((q : ℂ) * (q.totient : ℂ)) * firstFrequencyPhase p r A q‖ ≤
      totientHarmonicBound B * ((U + V * B) * compositeReciprocalBound p A) := by
  classical
  let I := (Icc 1 B).filter (fun q => Odd q ∧ d ∣ q ∧ Nat.Coprime q p)
  let D := (Icc 1 B).filter Squarefree
  let F (q : ℕ) := firstFrequencyWeight p r A W q * inversePhase p (-A) (q * r)
  let c (g : ℕ) := (1 : ℂ) / g.totient
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU 0 (Nat.zero_le _))
  have hC0 := compositeReciprocalBound_nonneg p A
  have hBound0 : 0 ≤ (U + V * B) * compositeReciprocalBound p A := by positivity
  have hterm (q : ℕ) (hq : q ∈ I) :
      W q / ((q : ℂ) * (q.totient : ℂ)) * firstFrequencyPhase p r A q =
        ∑ g ∈ D, if g ∣ q then c g * F q else 0 := by
    obtain ⟨hqi, _, _, hqp⟩ := mem_filter.mp hq
    obtain ⟨hq0, hqB⟩ := mem_Icc.mp hqi
    have hqd : D.filter (fun g => g ∣ q) = q.divisors.filter Squarefree := by
      ext g
      simp only [D, mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hsf⟩, hdiv⟩
        exact ⟨⟨hdiv, Nat.ne_of_gt hq0⟩, hsf⟩
      · rintro ⟨⟨hdiv, _⟩, hsf⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdiv hq0,
          (Nat.le_of_dvd hq0 hdiv).trans hqB⟩, hsf⟩, hdiv⟩
    rw [← sum_filter, hqd, ← sum_mul]
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq0
    have htC : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
    have hfactor : (∑ g ∈ q.divisors.filter Squarefree, c g) = (q : ℂ) / q.totient := by
      have h := congrArg Complex.ofReal (WeakChen17693.rChen_div_totient_eq_sum_sqfree_inv_totient q hq0).symm
      simpa [c] using h
    have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
    have hcop : Nat.Coprime p (q * r) := hqp.symm.mul_right hrp.symm
    have hqr : 0 < q * r := Nat.mul_pos hq0 hr
    have hphase : firstFrequencyPhase p r A q =
        inversePhase p (-A) (q * r) * SwitchSqrt.eC ((A : ℝ) / ((p : ℝ) * q * r)) := by
      unfold firstFrequencyPhase
      rw [dite_eq_right hqr.ne']
      simpa [inversePhase, Nat.cast_mul, mul_assoc] using
        (SwitchSqrt.bezout_reciprocity_eC hp hqr hcop A)
    rw [hfactor, hphase]
    dsimp [F, firstFrequencyWeight]
    field_simp [hqC, htC]
  change ‖∑ q ∈ I, _‖ ≤ _
  rw [sum_congr rfl hterm, sum_comm]
  calc
    _ ≤ ∑ g ∈ D, ‖∑ q ∈ I, if g ∣ q then c g * F q else 0‖ := norm_sum_le _ _
    _ ≤ ∑ g ∈ D, (1 : ℝ) / g.totient * ((U + V * B) * compositeReciprocalBound p A) := by
      apply sum_le_sum
      intro g hg
      rw [← sum_filter, ← mul_sum, norm_mul]
      have hcNorm : ‖c g‖ = (1 : ℝ) / g.totient := by simp [c]
      rw [hcNorm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hfilters : I.filter (fun q => g ∣ q) =
          (Icc 1 B).filter (fun q => Odd q ∧ Nat.lcm d g ∣ q ∧ Nat.Coprime q p) := by
        ext q
        simp only [I, mem_filter, Nat.lcm_dvd_iff]
        tauto
      rw [hfilters, ← compositeReciprocalBound_neg p A]
      exact norm_odd_weighted_inverse_le hpo hBp hrp
        (Nat.lcm_pos hd (mem_Icc.mp (mem_filter.mp hg).1).1) (-A) _ U V hV hU hW
    _ = (∑ g ∈ D, (1 : ℝ) / g.totient) * ((U + V * B) * compositeReciprocalBound p A) := by
      rw [sum_mul]
    _ ≤ (∑ g ∈ Icc 1 B, (1 : ℝ) / g.totient) * ((U + V * B) * compositeReciprocalBound p A) := by
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)) hBound0
    _ ≤ _ := mul_le_mul_of_nonneg_right (SwitchSqrt.rChen_sum_inv_totient_Icc_le B hB) hBound0

 
theorem norm_weighted_firstFrequency_le
    {p B j r : ℕ} [NeZero p] (hpo : Odd p) (hB : 1 ≤ B) (hBp : B ≤ 3 * p)
    (hj : j ≠ 0) (hr : 0 < r) (hrp : Nat.Coprime r p)
    (A : ℤ) (W : ℕ → ℂ) (U V : ℝ) (hV : 0 ≤ V)
    (hU : ∀ t ≤ B, ‖firstFrequencyWeight p r A W t‖ ≤ U)
    (hW : ∀ a b, a ≤ b → b ≤ B →
      ‖firstFrequencyWeight p r A W b - firstFrequencyWeight p r A W a‖ ≤
        V * ((b : ℝ) - a)) :
    ‖∑ q ∈ (Icc 1 B).filter (fun q => Odd q ∧ Nat.Coprime q (p * j)),
        W q / ((q : ℂ) * (q.totient : ℂ)) * firstFrequencyPhase p r A q‖ ≤
      (j.divisors.card : ℝ) * (totientHarmonicBound B *
        ((U + V * B) * compositeReciprocalBound p A)) := by
  classical
  let I := (Icc 1 B).filter (fun q => Odd q ∧ Nat.Coprime q p)
  have hI : (Icc 1 B).filter (fun q => Odd q ∧ Nat.Coprime q (p * j)) =
      I.filter (fun q => Nat.Coprime q j) := by
    ext q
    simp only [I, mem_filter, Nat.coprime_mul_iff_right]
    tauto
  rw [hI]
  apply norm_sum_coprime_le I j hj
  intro d hd
  have hfilters : I.filter (fun q => d ∣ q) =
      (Icc 1 B).filter (fun q => Odd q ∧ d ∣ q ∧ Nat.Coprime q p) := by
    ext q
    simp only [I, mem_filter]
    tauto
  rw [hfilters]
  have hd0 := Nat.pos_of_mem_divisors hd
  exact norm_firstFrequency_dvd_le hpo hB hBp hd0 hr hrp A W U V hV hU hW

end

end Chen1715.Cross

end PartCrossFixed

section PartCrossFrequencyMass

open Finset TwinSwitch.RChenDisp

namespace Chen1715.Cross

private theorem card_divides_Icc_le (H d : ℕ) (hd : 0 < d) :
    ((Icc 1 H).filter (fun n => d ∣ n)).card ≤ H / d := by
  classical
  calc
    _ ≤ (Icc 1 (H / d)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => n / d)
      · intro n hn
        change n ∈ (Icc 1 H).filter (fun n => d ∣ n) at hn
        obtain ⟨hn, hdiv⟩ := mem_filter.mp hn
        obtain ⟨hn0, hnH⟩ := mem_Icc.mp hn
        exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by simpa using Nat.le_of_dvd hn0 hdiv),
          Nat.div_le_div_right hnH⟩
      · intro n hn m hm hnm
        change n ∈ (Icc 1 H).filter (fun n => d ∣ n) at hn
        change m ∈ (Icc 1 H).filter (fun n => d ∣ n) at hm
        change n / d = m / d at hnm
        rw [← Nat.div_mul_cancel (mem_filter.mp hn).2, ← Nat.div_mul_cancel (mem_filter.mp hm).2, hnm]
    _ = _ := by simp [Nat.card_Icc]

private theorem sum_gcd_Icc_le (H p : ℕ) (hp : p ≠ 0) :
    ∑ n ∈ Icc 1 H, (n.gcd p : ℝ) ≤ (H : ℝ) * p.divisors.card := by
  classical
  calc
    _ ≤ ∑ n ∈ Icc 1 H, ∑ d ∈ p.divisors, if d ∣ n then (d : ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      have hg : n.gcd p ∈ p.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n p, hp⟩
      have hs := single_le_sum
        (f := fun d => if d ∣ n then (d : ℝ) else 0) (s := p.divisors)
        (fun d _ => by positivity) hg
      simpa only [ite_eq_left (Nat.gcd_dvd_left n p)] using hs
    _ = ∑ d ∈ p.divisors, ∑ n ∈ Icc 1 H, if d ∣ n then (d : ℝ) else 0 := sum_comm
    _ ≤ ∑ _d ∈ p.divisors, (H : ℝ) := by
      apply sum_le_sum
      intro d hd
      have hd0 := Nat.pos_of_mem_divisors hd
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((H / d : ℕ) : ℝ) * d := by exact_mod_cast Nat.mul_le_mul_right d (card_divides_Icc_le H d hd0)
        _ ≤ _ := by exact_mod_cast Nat.div_mul_le_self H d
    _ = _ := by simp [mul_comm]

private theorem sum_signed_natAbs (H : ℕ) (F : ℕ → ℝ) :
    ∑ h ∈ firstFrequencyIndices H, F h.natAbs = 2 * ∑ n ∈ Icc 1 H, F n := by
  classical
  let P := (Icc 1 H).image (fun n : ℕ => (n : ℤ))
  let N := (Icc 1 H).image (fun n : ℕ => -(n : ℤ))
  have hP (h : ℤ) : h ∈ P ↔ 1 ≤ h ∧ h ≤ (H : ℤ) := by
    simp only [P, mem_image, mem_Icc]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro hh
      exact ⟨h.toNat, by omega, by omega⟩
  have hN (h : ℤ) : h ∈ N ↔ -(H : ℤ) ≤ h ∧ h ≤ -1 := by
    simp only [N, mem_image, mem_Icc]
    constructor
    · rintro ⟨n, hn, rfl⟩
      omega
    · intro hh
      exact ⟨(-h).toNat, by omega, by omega⟩
  have hun : firstFrequencyIndices H = P ∪ N := by
    ext h
    simp only [firstFrequencyIndices, mem_filter, mem_Icc, mem_union, hP, hN]
    omega
  have hd : Disjoint P N := by
    apply disjoint_left.mpr
    intro h hhP hhN
    have := (hP h).mp hhP
    have := (hN h).mp hhN
    omega
  rw [hun, sum_union hd]
  have hp : (∑ h ∈ P, F h.natAbs) = ∑ n ∈ Icc 1 H, F n := by
    unfold P
    rw [sum_image (fun _ _ _ _ hh => by omega)]
    simp
  have hn : (∑ h ∈ N, F h.natAbs) = ∑ n ∈ Icc 1 H, F n := by
    unfold N
    rw [sum_image (fun _ _ _ _ hh => by omega)]
    simp
  rw [hp, hn, two_mul]

 
theorem sum_compositeReciprocalBound_le (H p : ℕ) (hp : 0 < p) (hpo : Odd p) :
    ∑ h ∈ firstFrequencyIndices H, compositeReciprocalBound p (2 * h) ≤
      (2 * H : ℝ) * (p.divisors.card : ℝ) ^ 2 * Real.sqrt p * (10 + 2 * Real.log p) := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hbound (h : ℤ) :
      compositeReciprocalBound p (2 * h) ≤
        (p.divisors.card : ℝ) * Real.sqrt p * (10 + 2 * Real.log p) * (h.natAbs.gcd p : ℝ) := by
    have heq : (2 * h).natAbs.gcd p = h.natAbs.gcd p := by
      rw [Int.natAbs_mul]
      exact Nat.Coprime.gcd_mul_left_cancel _ hpo.coprime_two_left
    have hg : (1 : ℝ) ≤ h.natAbs.gcd p := by
      exact_mod_cast Nat.gcd_pos_of_pos_right h.natAbs hp
    have hsq : Real.sqrt (h.natAbs.gcd p : ℝ) ≤ (h.natAbs.gcd p : ℝ) := by
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    unfold compositeReciprocalBound
    rw [heq, Real.sqrt_mul (Nat.cast_nonneg _)]
    calc
      _ ≤ (p.divisors.card : ℝ) * ((h.natAbs.gcd p : ℝ) * Real.sqrt p) *
          (10 + 2 * Real.log p) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∑ h ∈ firstFrequencyIndices H,
          (p.divisors.card : ℝ) * Real.sqrt p * (10 + 2 * Real.log p) * (h.natAbs.gcd p : ℝ) :=
      sum_le_sum (fun h _ => hbound h)
    _ = ((p.divisors.card : ℝ) * Real.sqrt p * (10 + 2 * Real.log p)) *
          (2 * ∑ n ∈ Icc 1 H, (n.gcd p : ℝ)) := by
      rw [← mul_sum, sum_signed_natAbs H (fun n => (n.gcd p : ℝ))]
    _ ≤ ((p.divisors.card : ℝ) * Real.sqrt p * (10 + 2 * Real.log p)) *
          (2 * ((H : ℝ) * p.divisors.card)) := by
      gcongr
      exact sum_gcd_Icc_le H p hp.ne'
    _ = _ := by ring

end Chen1715.Cross

end PartCrossFrequencyMass

section PartCrossSmooth

open Finset TwinSwitch.RChenDisp

namespace Chen1715.Cross

noncomputable section

open scoped Classical

 
def mixedModuli (Q p j : ℕ) : Finset ℕ :=
  (TwinSwitch.RChenETwo.qWindow Q).filter (fun q => Nat.Coprime q (p * j))

 
def mixedFactor (Q p j : ℕ) : ℝ :=
  (j.divisors.card : ℝ) * (p.divisors.card : ℝ) ^ 2 *
    (10 + 2 * Real.log p) * totientHarmonicBound (3 * Q)

theorem mixedFactor_nonneg {Q p j : ℕ} (hQ : 0 < Q) (hp : 0 < p) :
    0 ≤ mixedFactor Q p j := by
  have hpLog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  have hQLog : 0 ≤ Real.log ((3 * Q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega))
  unfold mixedFactor totientHarmonicBound
  positivity

 
def mixedFrequency (Q M H p j r : ℕ) (M₀ : ℝ) : ℂ :=
  ((M : ℂ) / r) * ∑ h ∈ firstFrequencyIndices H, ∑ q ∈ mixedModuli Q p j,
    firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * (q.totient : ℂ)) *
      firstFrequencyPhase p r (2 * h) q

private theorem sum_mixedModuli_eq (Q p j M r : ℕ) (hQ : 0 < Q) (M₀ : ℝ) (h : ℤ) :
    (∑ q ∈ mixedModuli Q p j,
      firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * (q.totient : ℂ)) *
        firstFrequencyPhase p r (2 * h) q) =
    ∑ q ∈ (Icc 1 (3 * Q)).filter (fun q => Odd q ∧ Nat.Coprime q (p * j)),
      firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * (q.totient : ℂ)) *
        firstFrequencyPhase p r (2 * h) q := by
  apply sum_subset
  · intro q hq
    simp only [mixedModuli, TwinSwitch.RChenETwo.qWindow, mem_filter] at hq ⊢
    tauto
  · intro q hq hqm
    have hqn : 2 * q < Q := by
      by_contra! hn
      apply hqm
      simp only [mixedModuli, TwinSwitch.RChenETwo.qWindow, mem_filter] at hq ⊢
      exact ⟨⟨hq.1, by omega, hq.2.1⟩, hq.2.2⟩
    have hu : (q : ℝ) / Q ≤ 1 / 2 := by
      have hc : (2 : ℝ) * q < Q := by exact_mod_cast hqn
      apply (div_le_iff₀ (by exact_mod_cast hQ)).mpr
      linarith
    simp [firstFrequencyWeightRaw, SwitchSqrt.bumpFun_eq_zero_of_le hu]

private theorem smooth_weight_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (p r Q M H : ℕ) (M₀ : ℝ) (h : ℤ),
      2 ≤ p → 0 < r → 0 < Q → h.natAbs ≤ H →
        (∀ q, ‖firstFrequencyWeight p r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q‖ ≤
          C / (Q : ℝ) ^ 2) ∧
        (∀ a b : ℕ, a ≤ b →
          ‖firstFrequencyWeight p r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) b -
            firstFrequencyWeight p r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) a‖ ≤
            C * firstFrequencyOscillation Q r M H M₀ / (Q : ℝ) ^ 3 * ((b : ℝ) - a)) := by
  obtain ⟨C, hC, hU, hLip⟩ := scaledFrequencyKernel_bounds
  refine ⟨C, hC, ?_⟩
  intro p r Q M H M₀ h hp hr hQ hh
  let α := (h : ℝ) * M / ((Q : ℝ) * r)
  let γ := ((h : ℝ) * M₀ - 2 * (h : ℝ) / p) / ((Q : ℝ) * r)
  let Λ := firstFrequencyOscillation Q r M H M₀
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQnorm : ‖((Q : ℂ) ^ 2)⁻¹‖ = ((Q : ℝ) ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  have hEq (q : ℕ) :
      firstFrequencyWeight p r (2 * h) (firstFrequencyWeightRaw Q M r M₀ h) q =
        ((Q : ℂ)^2)⁻¹ * scaledFrequencyKernel α γ ((q : ℝ) / Q) :=
    firstFrequency_weight_eq_scaled p r Q M q M₀ h (by omega) hr hQ
  constructor
  · intro q
    rw [hEq, norm_mul, hQnorm]
    calc
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left (hU α γ _) (by positivity)
      _ = _ := (div_eq_inv_mul _ _).symm
  · intro a b hab
    have hos : 1 + |α| + |γ| ≤ Λ :=
      firstFrequency_scaled_parameters_le Q r M H p r M₀ h hQ hr le_rfl hp hh
    rw [hEq, hEq, ← mul_sub, norm_mul, hQnorm]
    have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hs : (a : ℝ) / Q ≤ (b : ℝ) / Q := by gcongr
    calc
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (C * (1 + |α| + |γ|) * ((b : ℝ) / Q - (a : ℝ) / Q)) :=
        mul_le_mul_of_nonneg_left (hLip α γ _ _ hs) (by positivity)
      _ ≤ ((Q : ℝ) ^ 2)⁻¹ * (C * Λ * ((b : ℝ) / Q - (a : ℝ) / Q)) := by
        gcongr
      _ = _ := by field_simp; ring

 
theorem norm_mixedFrequency_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q M H p j r : ℕ) (M₀ : ℝ),
      0 < Q → Q ≤ p → 2 ≤ p → Odd p → j ≠ 0 → 0 < r → Nat.Coprime r p →
      ‖mixedFrequency Q M H p j r M₀‖ ≤
        C * (M : ℝ) * H / ((r : ℝ) * Q ^ 2) *
          firstFrequencyOscillation Q r M H M₀ * Real.sqrt p * mixedFactor Q p j := by
  obtain ⟨C, hC, hW⟩ := smooth_weight_bounds
  refine ⟨8 * C, by positivity, ?_⟩
  intro Q M H p j r M₀ hQ hQp hp hpo hj hr hrp
  let : NeZero p := ⟨by omega⟩
  let Λ := firstFrequencyOscillation Q r M H M₀
  let U := C / (Q : ℝ) ^ 2
  let V := C * Λ / (Q : ℝ) ^ 3
  let A := (j.divisors.card : ℝ) * totientHarmonicBound (3 * Q) * (4 * C * Λ / (Q : ℝ)^2)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hΛ : 1 ≤ Λ := by
    unfold Λ firstFrequencyOscillation
    exact le_add_of_nonneg_right (by positivity)
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hV : 0 ≤ V := by unfold V; positivity
  have hLog : 0 ≤ totientHarmonicBound (3 * Q) := by
    have hQLog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 3 * Q by omega) :
      (1 : ℝ) ≤ ((3 * Q : ℕ) : ℝ))
    unfold totientHarmonicBound
    positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hUV : U + V * ((3 * Q : ℕ) : ℝ) ≤ 4 * C * Λ / (Q : ℝ) ^ 2 := by
    have heq : U + V * ((3 * Q : ℕ) : ℝ) = C / (Q : ℝ) ^ 2 + 3 * C * Λ / (Q : ℝ) ^ 2 := by
      unfold U V
      push_cast
      field_simp
    rw [heq, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hΛ)]
  have hfixed (h : ℤ) (hh : h ∈ firstFrequencyIndices H) :
      ‖∑ q ∈ mixedModuli Q p j,
        firstFrequencyWeightRaw Q M r M₀ h q / ((q : ℂ) * (q.totient : ℂ)) *
          firstFrequencyPhase p r (2 * h) q‖ ≤ A * compositeReciprocalBound p (2 * h) := by
    have hhH : h.natAbs ≤ H := by
      have ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp hh).1
      omega
    obtain ⟨hU, hL⟩ := hW p r Q M H M₀ h hp hr hQ hhH
    rw [sum_mixedModuli_eq Q p j M r hQ M₀ h]
    have hi := norm_weighted_firstFrequency_le hpo (show 1 ≤ 3 * Q by omega)
      (Nat.mul_le_mul_left 3 hQp) hj hr hrp (2 * h) (firstFrequencyWeightRaw Q M r M₀ h)
      U V hV (fun q _ => hU q) (fun a b hab _ => hL a b hab)
    have hb := compositeReciprocalBound_nonneg p (2 * h)
    apply hi.trans
    calc
      _ ≤ (j.divisors.card : ℝ) * (totientHarmonicBound (3 * Q) *
          ((4 * C * Λ / (Q : ℝ)^2) * compositeReciprocalBound p (2 * h))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUV hb) hLog)
          (Nat.cast_nonneg _)
      _ = _ := by unfold A; ring
  unfold mixedFrequency
  rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hM : 0 ≤ (M : ℝ) / r := by positivity
  apply (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum hfixed)) hM).trans
  rw [← mul_sum]
  calc
    _ ≤ ((M : ℝ) / r) * (A * ((2 * H : ℝ) * (p.divisors.card : ℝ)^2 *
        Real.sqrt p * (10 + 2 * Real.log p))) := by
      gcongr
      exact sum_compositeReciprocalBound_le H p (by omega) hpo
    _ = _ := by unfold A Λ mixedFactor; ring

end

end Chen1715.Cross

end PartCrossSmooth

section PartCrossPoisson

open Finset TwinSwitch.RChenDisp SwitchSqrt

namespace Chen1715.Cross

noncomputable section

open scoped Classical

 
def mixedDiscrepancy (Q M p j r : ℕ) : ℂ :=
  ∑ q ∈ mixedModuli Q p j, bumpC ((q : ℝ) / Q) / (q.totient : ℂ) *
    ((∑ m ∈ (Icc 1 (3 * M)).filter
        (fun m : ℕ => ((m : ℤ) - 3 * M) * p ≡ 2 [ZMOD (q * r : ℕ)]),
      bumpC ((m : ℝ) / M)) - ((M : ℂ) / ((q : ℂ) * r)) * bumpHat 0)

private theorem mixedModuli_mem_bounds {Q p j q : ℕ} (hq : q ∈ mixedModuli Q p j) :
    1 ≤ q ∧ q ≤ 3 * Q ∧ Nat.Coprime q p := by
  obtain ⟨hq, hc⟩ := mem_filter.mp hq
  obtain ⟨hqi, _⟩ := mem_filter.mp hq
  obtain ⟨hql, hqu⟩ := mem_Icc.mp hqi
  exact ⟨hql, hqu, (Nat.coprime_mul_iff_right.mp hc).1⟩

private theorem mulShift_modEq_iff {d p M m : ℕ} [NeZero d] (hc : Nat.Coprime p d) :
    (((m : ℤ) - 3 * M) * p ≡ 2 [ZMOD (d : ℤ)]) ↔
      ((m : ℤ) ≡ 3 * M + 2 * (((p : ZMod d)⁻¹).val : ℤ) [ZMOD (d : ℤ)]) := by
  rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  have hu : IsUnit (p : ZMod d) := (ZMod.isUnit_iff_coprime p d).mpr hc
  have hp := ZMod.mul_inv_of_unit (p : ZMod d) hu
  constructor
  · intro h
    have hh := congrArg (fun a : ZMod d => a * (p : ZMod d)⁻¹) h
    change (((m : ZMod d) - 3 * M) * p) * (p : ZMod d)⁻¹ = 2 * (p : ZMod d)⁻¹ at hh
    rw [mul_assoc, hp, mul_one] at hh
    linear_combination hh
  · intro h
    rw [h]
    have hh : (p : ZMod d)⁻¹ * p = 1 := by rwa [mul_comm]
    linear_combination 2 * hh

set_option maxHeartbeats 300000 in
private theorem poisson_mixed_modulus (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q M H p r : ℕ),
      0 < q → 0 < M → 0 < r → Nat.Coprime q p → Nat.Coprime r p →
      ‖((∑ m ∈ (Icc 1 (3 * M)).filter
          (fun m : ℕ => ((m : ℤ) - 3 * M) * p ≡ 2 [ZMOD (q * r : ℕ)]),
        bumpC ((m : ℝ) / M)) - ((M : ℂ) / ((q : ℂ) * r)) * bumpHat 0) -
        ((M : ℂ) / ((q : ℂ) * r)) * ∑ h ∈ firstFrequencyIndices H,
          bumpHat ((h : ℝ) * M / ((q : ℝ) * r)) *
            eC ((h : ℝ) * (3 * M) / ((q : ℝ) * r)) *
            firstFrequencyPhase p r (2 * h) q‖ ≤
        C * (((q : ℝ) * r) / M) * ((((q : ℝ) * r) / (((H + 1 : ℕ) : ℝ) * M)) ^ P) := by
  obtain ⟨C, hC, hPoisson⟩ := finite_poisson_bump P
  refine ⟨C, hC, ?_⟩
  intro q M H p r hq hM hr hqp hrp
  let : NeZero (q * r) := ⟨Nat.mul_ne_zero hq.ne' hr.ne'⟩
  let v := (((p : ZMod (q * r))⁻¹).val)
  let μ : ℤ := 3 * M + 2 * v
  let f (h : ℤ) := bumpHat ((h : ℝ) * M / ((q : ℝ) * r)) *
    eC ((h : ℝ) * (μ : ℝ) / ((q : ℝ) * r))
  have hfilter : (Icc 1 (3 * M)).filter
      (fun m : ℕ => ((m : ℤ) - 3 * M) * p ≡ 2 [ZMOD (q * r : ℕ)]) =
      (Icc 1 (3 * M)).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (q * r : ℕ)]) := by
    ext m
    simp only [mem_filter]
    exact and_congr_right' (mulShift_modEq_iff (hqp.symm.mul_right hrp.symm))
  have hd : 1 ≤ q * r := Nat.mul_pos hq hr
  have hcast : (↑((M : ℝ) / ((q * r : ℕ) : ℝ)) : ℂ) = (M : ℂ) / ((q : ℂ) * r) := by push_cast; rfl
  have hb := hPoisson (q * r) (3 * M) H μ 0 M hd (by norm_num)
    (by exact_mod_cast hM) (by push_cast; ring_nf; exact le_rfl)
  rw [hcast] at hb
  simp only [sub_zero, Nat.cast_mul] at hb
  change ‖(∑ m ∈ (Icc 1 (3 * M)).filter (fun m : ℕ => (m : ℤ) ≡ μ [ZMOD (q * r : ℕ)]),
      bumpC ((m : ℝ) / M)) - ((M : ℂ) / ((q : ℂ) * r)) *
        ∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), f h‖ ≤ _ at hb
  have hzero : (0 : ℤ) ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr ⟨by omega, by omega⟩
  have hfreq : firstFrequencyIndices H = (Icc (-(H : ℤ)) (H : ℤ)).erase 0 := by
    ext h
    simp [firstFrequencyIndices, and_comm]
  have hf0 : f 0 = bumpHat 0 := by simp [f, eC_zero]
  have hsplit : (∑ h ∈ Icc (-(H : ℤ)) (H : ℤ), f h) =
      bumpHat 0 + ∑ h ∈ firstFrequencyIndices H, f h := by
    rw [hfreq, ← hf0, add_sum_erase _ _ hzero]
  have hphase (h : ℤ) : f h =
      bumpHat ((h : ℝ) * M / ((q : ℝ) * r)) *
        eC ((h : ℝ) * (3 * M) / ((q : ℝ) * r)) *
        firstFrequencyPhase p r (2 * h) q := by
    unfold f firstFrequencyPhase
    rw [dite_eq_right (Nat.ne_of_gt hd)]
    unfold inversePhase
    rw [mul_assoc, ← eC_add]
    apply congrArg (fun z : ℂ => bumpHat ((h : ℝ) * M / ((q : ℝ) * r)) * z)
    apply congrArg eC
    dsimp only [μ, v]
    push_cast
    ring
  rw [hsplit, sum_congr rfl (fun h _ => hphase h), mul_add, ← sub_sub] at hb
  rw [hfilter]
  exact hb

 
theorem norm_mixedDiscrepancy_sub_frequency_le (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q M H p j r : ℕ),
      0 < Q → 0 < M → 0 < r → Nat.Coprime r p →
      ‖mixedDiscrepancy Q M p j r - mixedFrequency Q M H p j r (-(3 * (M : ℝ)))‖ ≤
        C * (3 * (Q : ℝ) * r / M) * ((3 * (Q : ℝ) * r / (((H + 1 : ℕ) : ℝ) * M)) ^ P) *
          totientHarmonicBound (3 * Q) := by
  obtain ⟨C, hC, hPoisson⟩ := poisson_mixed_modulus P
  refine ⟨C, hC, ?_⟩
  intro Q M H p j r hQ hM hr hrp
  let I := mixedModuli Q p j
  let F (q : ℕ) := (∑ m ∈ (Icc 1 (3 * M)).filter
      (fun m : ℕ => ((m : ℤ) - 3 * M) * p ≡ 2 [ZMOD (q * r : ℕ)]),
    bumpC ((m : ℝ) / M)) - ((M : ℂ) / ((q : ℂ) * r)) * bumpHat 0
  let G (q : ℕ) := ((M : ℂ) / ((q : ℂ) * r)) * ∑ h ∈ firstFrequencyIndices H,
    bumpHat ((h : ℝ) * M / ((q : ℝ) * r)) *
      eC ((h : ℝ) * (3 * M) / ((q : ℝ) * r)) * firstFrequencyPhase p r (2 * h) q
  let w (q : ℕ) := bumpC ((q : ℝ) / Q) / (q.totient : ℂ)
  let B := C * (3 * (Q : ℝ) * r / M) * ((3 * (Q : ℝ) * r / (((H + 1 : ℕ) : ℝ) * M)) ^ P)
  have hB : 0 ≤ B := by unfold B; positivity
  have hfreq : mixedFrequency Q M H p j r (-(3 * (M : ℝ))) = ∑ q ∈ I, w q * G q := by
    unfold mixedFrequency
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro q hq
    unfold G
    rw [← mul_assoc, mul_sum, mul_sum]
    apply sum_congr rfl
    intro h _
    unfold firstFrequencyWeightRaw w bumpC
    have he : -(h : ℝ) * -(3 * (M : ℝ)) = (h : ℝ) * (3 * M) := by ring
    rw [he]
    ring
  have hnorm (q : ℕ) : ‖w q‖ ≤ (1 : ℝ) / q.totient := by
    unfold w bumpC
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _), Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (bumpFun_le_one _) (Nat.cast_nonneg _)
  have hI : I ⊆ Icc 1 (3 * Q) := fun q hq => by
    have hq' := mixedModuli_mem_bounds hq
    exact mem_Icc.mpr ⟨hq'.1, hq'.2.1⟩
  rw [hfreq]
  change ‖(∑ q ∈ I, w q * F q) - ∑ q ∈ I, w q * G q‖ ≤ B * _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ I, ‖w q * F q - w q * G q‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ I, ((1 : ℝ) / q.totient) * B := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hq0, hqQ, hqp⟩ := mixedModuli_mem_bounds hq
      have hbd : ‖F q - G q‖ ≤ B := (hPoisson q M H p r hq0 hM hr hqp hrp).trans (by
        unfold B
        have hq' : (q : ℝ) ≤ 3 * Q := by exact_mod_cast hqQ
        gcongr)
      rw [← mul_sub, norm_mul]
      exact mul_le_mul (hnorm q) hbd (norm_nonneg _) (by positivity)
    _ = B * ∑ q ∈ I, (1 : ℝ) / q.totient := by rw [← sum_mul, mul_comm]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hB
      refine (sum_le_sum_of_subset_of_nonneg hI (by intros; positivity)).trans ?_
      exact rChen_sum_inv_totient_Icc_le (3 * Q) (by omega)

end

end Chen1715.Cross

end PartCrossPoisson
