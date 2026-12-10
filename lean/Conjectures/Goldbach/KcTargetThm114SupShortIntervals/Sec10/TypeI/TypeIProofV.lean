import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.AsmA
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.TypeIProofW

/-! Block (c) (owner KTc3): `T₁(F) - T₂(F)` for the cell function `F = Fcells N S J` as a sum
over the multipliers `a ∈ S` and the primes `q` with `N - a q ∈ J a`, weighted by `log q`. -/

namespace KcSec10.TypeI

open Finset
open scoped BigOperators Classical
open KcSatheTarget

lemma RzR_eq_Rr (z : ℝ) (n : ℕ) : RzR z n = Rr z n := rfl

lemma FcR_zero_of_gt (N : ℕ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ) (v : ℕ) (hv : N < v) :
    FcR N S J v = 0 := by
  unfold FcR
  apply Finset.sum_eq_zero
  intro a ha
  exact absurd (Finset.mem_filter.mp ha).2.1 (by omega)

set_option maxHeartbeats 1000000 in
/-- Real form of `T₁(F) - T₂(F)`. -/
theorem T1_sub_T2_cells (z : ℝ) (N U W : ℕ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ) :
    T1 z N U (Fcells N S J) - T2 z N U W (Fcells N S J) =
      ((∑ v ∈ Icc 1 N, FcR N S J v * (Rr z v * wUV U W v) : ℝ) : ℂ) := by
  have hF : ∀ v, N < v → FcR N S J v = 0 := FcR_zero_of_gt N S J
  have h1 : T1 z N U (Fcells N S J) =
      ((∑ d ∈ Icc 1 U, ∑ g ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * Rr z d *
        ((Rr z g * Real.log (g : ℝ)) * FcR N S J (d * g)) : ℝ) : ℂ) := by
    unfold T1
    simp only [Rz_eq, Fcells_eq]
    push_cast
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro g _
    rw [RzR_eq_Rr, RzR_eq_Rr]
    ring
  have h2 : T2 z N U W (Fcells N S J) =
      ((∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W, (ArithmeticFunction.moebius d : ℝ) *
        ArithmeticFunction.vonMangoldt l * Rr z (d * l) *
        ∑ g ∈ Icc 1 N, Rr z g * FcR N S J (d * l * g) : ℝ) : ℂ) := by
    unfold T2
    simp only [Rz_eq, Fcells_eq]
    push_cast
    apply Finset.sum_congr rfl; intro d _
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _
    rw [RzR_eq_Rr, RzR_eq_Rr]
    ring
  rw [h1, h2, ← Complex.ofReal_sub, Complex.ofReal_inj]
  -- reindex `g ↦ v = d g`
  have e1 : ∀ d ∈ Icc 1 U, ∑ g ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) * Rr z d *
        ((Rr z g * Real.log (g : ℝ)) * FcR N S J (d * g)) =
      ∑ v ∈ Icc 1 N, FcR N S J v * (Rr z v *
        (if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ)
          else 0)) := by
    intro d hd
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    rw [← Finset.mul_sum, sum_reindex_mul N d hd1 (FcR N S J)
      (fun g => Rr z g * Real.log (g : ℝ)) hF, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v hv
    obtain ⟨hv1, _⟩ := Finset.mem_Icc.mp hv
    by_cases hdv : d ∣ v
    · simp only [hdv, ite_true]
      have hq0 : v / d ≠ 0 := by
        intro h0
        rcases Nat.div_eq_zero_iff.mp h0 with h | h
        · omega
        · exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
      have hR : Rr z d * Rr z (v / d) = Rr z v := by
        rw [Rr_mul z (by omega) hq0, Nat.mul_div_cancel' hdv]
      calc (ArithmeticFunction.moebius d : ℝ) * Rr z d *
            (Rr z (v / d) * Real.log ((v / d : ℕ) : ℝ) * FcR N S J v)
          = FcR N S J v * ((Rr z d * Rr z (v / d)) *
            ((ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ))) := by ring
        _ = _ := by rw [hR]
    · simp [hdv]
  have e2 : ∀ d ∈ Icc 1 U, ∀ l ∈ Icc 1 W, (ArithmeticFunction.moebius d : ℝ) *
        ArithmeticFunction.vonMangoldt l * Rr z (d * l) *
        ∑ g ∈ Icc 1 N, Rr z g * FcR N S J (d * l * g) =
      ∑ v ∈ Icc 1 N, FcR N S J v * (Rr z v *
        (if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) *
          ArithmeticFunction.vonMangoldt l else 0)) := by
    intro d hd l hl
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
    have hdl1 : 1 ≤ d * l := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    rw [sum_reindex_mul N (d * l) hdl1 (FcR N S J) (fun g => Rr z g) hF, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v hv
    obtain ⟨hv1, _⟩ := Finset.mem_Icc.mp hv
    by_cases hdv : d * l ∣ v
    · simp only [hdv, ite_true]
      have hq0 : v / (d * l) ≠ 0 := by
        intro h0
        rcases Nat.div_eq_zero_iff.mp h0 with h | h
        · omega
        · exact absurd (Nat.le_of_dvd (by omega) hdv) (by omega)
      have hR : Rr z (d * l) * Rr z (v / (d * l)) = Rr z v := by
        rw [Rr_mul z (by omega) hq0, Nat.mul_div_cancel' hdv]
      calc (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l * Rr z (d * l) *
            (Rr z (v / (d * l)) * FcR N S J v)
          = FcR N S J v * ((Rr z (d * l) * Rr z (v / (d * l))) *
            ((ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt l)) := by ring
        _ = _ := by rw [hR]
    · simp [hdv]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (e2 d hd))]
  have r1 : ∀ v ∈ Icc 1 N, FcR N S J v * (Rr z v * wUV U W v) =
      (∑ d ∈ Icc 1 U, FcR N S J v * (Rr z v *
        (if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ)
          else 0))) -
      ∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W, FcR N S J v * (Rr z v *
        (if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) *
          ArithmeticFunction.vonMangoldt l else 0)) := by
    intro v _
    unfold wUV
    rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro d _
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl r1, Finset.sum_sub_distrib]
  have a1 : (∑ d ∈ Icc 1 U, ∑ v ∈ Icc 1 N, FcR N S J v * (Rr z v *
        (if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ)
          else 0))) =
      ∑ v ∈ Icc 1 N, ∑ d ∈ Icc 1 U, FcR N S J v * (Rr z v *
        (if d ∣ v then (ArithmeticFunction.moebius d : ℝ) * Real.log ((v / d : ℕ) : ℝ)
          else 0)) := Finset.sum_comm
  have a2 : (∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W, ∑ v ∈ Icc 1 N, FcR N S J v * (Rr z v *
        (if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) *
          ArithmeticFunction.vonMangoldt l else 0))) =
      ∑ v ∈ Icc 1 N, ∑ d ∈ Icc 1 U, ∑ l ∈ Icc 1 W, FcR N S J v * (Rr z v *
        (if d * l ∣ v then (ArithmeticFunction.moebius d : ℝ) *
          ArithmeticFunction.vonMangoldt l else 0)) := by
    exact (Finset.sum_congr rfl (fun d _ => Finset.sum_comm)).trans Finset.sum_comm
  rw [a1, a2]

/-- The lower end of the range of `q`. -/
noncomputable def qlo (N a : ℕ) (y : ℝ) : ℕ := ⌈((N : ℝ) - y) / (a : ℝ)⌉₊ - 1

/-- The upper end of the range of `q`. -/
noncomputable def qhi (N a : ℕ) (x : ℝ) : ℕ := ⌊((N : ℝ) - x) / (a : ℝ)⌋₊

lemma mem_qrange {N a q : ℕ} {x y : ℝ} (ha : 1 ≤ a) (hq : 1 ≤ q) :
    (qlo N a y < q ∧ q ≤ qhi N a x) ↔
      ((N : ℝ) - y ≤ (a : ℝ) * q ∧ (a : ℝ) * q ≤ (N : ℝ) - x) := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  unfold qlo qhi
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ⌈((N : ℝ) - y) / (a : ℝ)⌉₊ ≤ q := by omega
    rw [Nat.ceil_le] at h1'
    rw [Nat.le_floor_iff' (by omega)] at h2
    rw [div_le_iff₀ hapos] at h1'
    rw [le_div_iff₀ hapos] at h2
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : ⌈((N : ℝ) - y) / (a : ℝ)⌉₊ ≤ q := by
        rw [Nat.ceil_le, div_le_iff₀ hapos]; linarith
      omega
    · rw [Nat.le_floor_iff' (by omega), le_div_iff₀ hapos]; linarith

/-- The cell sum regrouped by multipliers: `∑_v F(v) X(v) = ∑_a ∑_q log q X(N - a q)`. -/
theorem sum_FcR_eq (N : ℕ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ) (X : ℕ → ℝ)
    (hS : ∀ a ∈ S, 1 ≤ a ∧ 0 < (J a).1) :
    ∑ v ∈ Icc 1 N, FcR N S J v * X v =
      ∑ a ∈ S, ∑ q ∈ (Finset.Ioc (qlo N a (J a).2) (qhi N a (J a).1)).filter Nat.Prime,
        Real.log (q : ℝ) * X (N - a * q) := by
  unfold FcR
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a haS
  obtain ⟨ha1, hx0⟩ := hS a haS
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  rw [← Finset.sum_filter]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun v => (N - v) / a) (fun q => N - a * q)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    obtain ⟨⟨hv1, _⟩, hvN, hdvd, hpr, hxv, hvy⟩ := hv
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨?_, hpr⟩
    have hq1 : 1 ≤ (N - v) / a := hpr.one_lt.le
    rw [mem_qrange ha1 hq1]
    have hmul : (a : ℝ) * (((N - v) / a : ℕ) : ℝ) = (N : ℝ) - v := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, Nat.cast_sub hvN]
    rw [hmul]
    constructor <;> linarith
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hq
    have hq1 : 1 ≤ q := hpr.one_lt.le
    have hr := (mem_qrange (N := N) (x := (J a).1) (y := (J a).2) ha1 hq1).mp ⟨h1, h2⟩
    have haqN : a * q < N := by
      have : ((a * q : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith [hr.2]
      exact_mod_cast this
    have hcast : ((N - a * q : ℕ) : ℝ) = (N : ℝ) - (a : ℝ) * q := by
      rw [Nat.cast_sub haqN.le]; push_cast; ring
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hsub : N - (N - a * q) = a * q := Nat.sub_sub_self haqN.le
    refine ⟨⟨by omega, Nat.sub_le _ _⟩, Nat.sub_le _ _, ?_, ?_, ?_, ?_⟩
    · rw [hsub]; exact Dvd.intro q rfl
    · rw [hsub, Nat.mul_div_cancel_left q (by omega)]; exact hpr
    · rw [hcast]; linarith [hr.2]
    · rw [hcast]; linarith [hr.1]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    obtain ⟨_, hvN, hdvd, _⟩ := hv
    show N - a * ((N - v) / a) = v
    rw [Nat.mul_div_cancel' hdvd]; omega
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hq
    have hq1 : 1 ≤ q := hpr.one_lt.le
    have hr := (mem_qrange (N := N) (x := (J a).1) (y := (J a).2) ha1 hq1).mp ⟨h1, h2⟩
    have haqN : a * q ≤ N := by
      have : ((a * q : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith [hr.2]
      exact_mod_cast this
    show (N - (N - a * q)) / a = q
    rw [Nat.sub_sub_self haqN, Nat.mul_div_cancel_left q (by omega)]
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_Icc] at hv
    obtain ⟨_, hvN, hdvd, _⟩ := hv
    have : N - a * ((N - v) / a) = v := by rw [Nat.mul_div_cancel' hdvd]; omega
    rw [this]

end KcSec10.TypeI
