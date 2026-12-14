import Conjectures.Goldbach.OaildTwinRough.Small

namespace Conjectures.Goldbach.OaildTwinRough_aux

open Finset Filter Topology
open scoped Classical
noncomputable section

def ap (X q : ℕ) : ℝ :=
  ∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => q ∣ n+2), ArithmeticFunction.vonMangoldt n

def cop (X q : ℕ) : ℝ :=
  ∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => n.Coprime q), ArithmeticFunction.vonMangoldt n

lemma ap_err (X : ℕ) {q : ℕ} (hq : 0 < q) (ho : q.Coprime 2) :
    |ap X q - (X:ℝ) / q.totient| ≤ (endpointError X q:ℝ) := by
  let a := 2*q - 2
  have he : a + 2 = 2*q := by unfold a; omega
  have hcop : (a % q).Coprime q := by
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
    have hc : q.Coprime a := by
      apply Nat.coprime_iff_gcd_eq_one.mpr
      have h : q.gcd a ∣ 2 := by
        rw [show 2 = 2*q - a by omega]
        exact Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left q a) 2) (Nat.gcd_dvd_right q a)
      exact Nat.eq_one_of_dvd_one (by
        rw [← ho.gcd_eq_one]
        exact Nat.dvd_gcd (Nat.gcd_dvd_left q a) h)
    exact hc.gcd_eq_one
  have hzero : a + 2 ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (by rw [he]; exact dvd_mul_left _ _)
  have heq : ap X q = residuePrefix ArithmeticFunction.vonMangoldt X q (a % q) := by
    unfold ap residuePrefix residueSlice
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro n _
    change q ∣ n + 2 ↔ n ≡ a [MOD q]
    rw [← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' 2 (h.trans hzero.symm),
      fun h => (h.add_right 2).trans hzero⟩
  rw [heq]
  exact endpointClassError_le X (Nat.mod_lt _ hq) hcop

lemma cop_err {X q : ℕ} (hx : 2 ≤ X) (hl : 1 ≤ Real.log X) (hq : 0 < q) (hqX : q ≤ X) :
    |cop X q - (X:ℝ)| ≤ (endpointError X 1:ℝ) + 6 * Real.log X ^ 2 := by
  let f := ArithmeticFunction.vonMangoldt
  have h₁ : |(∑ n ∈ Ioc 0 X, f n) - (X:ℝ)| ≤ (endpointError X 1:ℝ) := by
    simpa [residuePrefix,residueSlice, f, filter_eq_self.mpr (show ∀ n ∈ Ioc 0 X, n % 1 = 0 from fun n _ => Nat.mod_one n)] using
      endpointClassError_le X (by decide : 0 < 1) (by decide)
  have hm : Nat.log 2 X ≤ dyadicExponent (X+1:ℕ) := by
    unfold dyadicExponent
    rw [Nat.floor_natCast]
    exact (Nat.log_mono_right (Nat.le_succ X)).trans (Nat.le_succ _)
  have hb := (show (Nat.log 2 X:ℝ) ≤ (dyadicExponent (X+1:ℕ):ℝ) by exact_mod_cast hm).trans
    (vaughanBinaryExponent_bounds hx hl).2
  let R := ∑ n ∈ (Ioc 0 X).filter (fun n : ℕ => ¬ n.Coprime q), f n
  have hR : R ≤ 6 * Real.log X ^ 2 := by
    refine (vonMangoldt_noncoprime_sum_le X hq).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul hb (log_nat_monotone hqX) (Real.log_natCast_nonneg _) (by linarith)
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hsum : cop X q + R = ∑ n ∈ Ioc 0 X, f n :=
    sum_filter_add_sum_filter_not _ (fun n : ℕ => n.Coprime q) f
  rw [← hsum, abs_le] at h₁
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (Real.log X)]

end
end Conjectures.Goldbach.OaildTwinRough_aux
