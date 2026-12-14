import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Bounds
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.PhysicalStrip
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset
namespace Estermann
noncomputable section

/-- Least n admitting both small factors. -/
def cellStart (q x f : ℕ) := max (q ^ 2) (x ^ 2 - f)

def cellDensity (q x f : ℕ) : ℝ :=
  if q.gcd x ∣ f then 1 / (q.lcm x : ℝ) else 0

theorem density_from_row {q x : ℕ} (f : ℕ) (hq : 0 < q) (hx : 0 < x) :
    cellDensity q x f = rowWeight q f x / x := by
  unfold cellDensity rowWeight
  rw [Nat.gcd_comm x q]
  split_ifs with h
  · have he : (q.gcd x : ℝ) * q.lcm x = (q : ℝ) * x := by exact_mod_cast Nat.gcd_mul_lcm q x
    have hq' : (q : ℝ) ≠ 0 := by positivity
    have hx' : (x : ℝ) ≠ 0 := by positivity
    have hL : (q.lcm x : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero hq.ne' hx.ne'
    field_simp
    linarith only [he]
  · simp

private theorem expanded_inner {M n : ℕ} (f : ℕ) (hn : n ≤ M) :
    (∑ a ∈ Icc 1 n.sqrt, ∑ b ∈ Icc 1 (n+f).sqrt, cellDensity a b f) =
     ∑ a ∈ Ioc 0 M.sqrt, ∑ b ∈ Ioc 0 (M+f).sqrt,
      if cellStart a b f ≤ n then cellDensity a b f else 0 := by
  have extS (N K : ℕ) (h : N ≤ K) :
      Icc 1 N.sqrt = (Ioc 0 K.sqrt).filter (fun a => a^2 ≤ N) := by
    ext a
    have hmon := Nat.sqrt_le_sqrt h
    simp only [mem_Icc,mem_filter,mem_Ioc,← Nat.le_sqrt']
    omega
  rw [extS n M hn]
  simp_rw [extS (n+f) (M+f) (by omega),sum_filter]
  apply sum_congr rfl
  intro a _
  split_ifs with ha
  · apply sum_congr rfl
    intro b _
    simp [cellStart,max_le_iff,ha]
  · simp [cellStart,max_le_iff,ha]

theorem model_by_cells (f M : ℕ) :
    model f M = 4 * ∑ q ∈ Ioc 0 M.sqrt, ∑ x ∈ Ioc 0 (M+f).sqrt,
        ((Icc (cellStart q x f) M).card : ℝ) * cellDensity q x f := by
  unfold model
  change 4 * (∑ n ∈ Icc 1 M, ∑ q ∈ Icc 1 n.sqrt, ∑ x ∈ Icc 1 (n+f).sqrt,
    cellDensity q x f) = _
  congr 1
  calc
    _ = ∑ n ∈ Icc 1 M, ∑ q ∈ Ioc 0 M.sqrt, ∑ x ∈ Ioc 0 (M+f).sqrt,
          if cellStart q x f ≤ n then cellDensity q x f else 0 :=
      sum_congr rfl fun n hn => expanded_inner f (mem_Icc.mp hn).2
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      have hqp := (mem_Ioc.mp hq).1
      have hq2 : 0 < q^2 := by positivity
      have hL : 0 < cellStart q x f := lt_of_lt_of_le hq2 (le_max_left ..)
      have hs : (Icc 1 M).filter (cellStart q x f ≤ ·) = Icc (cellStart q x f) M := by
        ext n
        simp only [mem_filter, mem_Icc]
        omega
      simp only [← sum_filter, hs, sum_const,nsmul_eq_mul]

/-- The two endpoint floors differ from the continuous interval length by at most one. -/
theorem cell_width_error {M q x f : ℕ} (hq : 0 < q) (hx : 0 < x)
    (hqM : q^2 ≤ M) (hxM : x^2 ≤ M+f) (hf : 0 < f) :
    |((Icc (lowerEdge (q^2+f-1) x) (upperEdge (M+f) x)).card:ℝ)
       - ((Icc (cellStart q x f) M).card:ℝ)/x| ≤ 1 := by
  let L := cellStart q x f
  let A := L+f-1
  let B := M+f
  have hq2 : 0 < q^2 := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le hq2 (le_max_left ..)
  have hLM : L ≤ M := by dsimp [L,cellStart]; omega
  have hAB : A ≤ B := by dsimp [A,B]; omega
  have hs : Icc (lowerEdge (q^2+f-1) x) (upperEdge (M+f) x) = Ioc (A/x) (B/x) := by
    rw [section_eq hx hf]
    ext y
    have hxy : y ≤ x*y := Nat.le_mul_of_pos_left _ hx
    have hprod : x ≤ y ↔ x^2 ≤ x*y := by simp [pow_two,hx]
    simp only [mem_filter, mem_Icc, mem_Ioc, Nat.div_lt_iff_lt_mul hx, Nat.le_div_iff_mul_le hx,
      Nat.mul_comm y x, hprod]
    dsimp [A,B,L,cellStart]
    omega
  rw [hs, Nat.card_Ioc,Nat.card_Icc,Nat.cast_sub (Nat.div_le_div_right hAB),
      Nat.cast_sub (show L ≤ M+1 by omega)]
  have hc : ((M+1 : ℕ):ℝ) - (L:ℝ) = (B:ℝ) - A := by
    dsimp [B,A]
    rw [Nat.cast_sub (by omega : 1 ≤ L+f)]
    push_cast
    ring
  rw [hc,sub_div]
  obtain ⟨h1,h2⟩ := integer_div_bounds (B:=A) hx
  obtain ⟨h3,h4⟩ := integer_div_bounds (B:=B) hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem mass_cell_error {q f M : ℕ} (hq : 0 < q) (hf : 0 < f) (hqM : q^2 ≤ M) :
    |mass q f M - ∑ x ∈ Ioc 0 (M+f).sqrt,
        ((Icc (cellStart q x f) M).card:ℝ) * cellDensity q x f| ≤
        ((M+f).sqrt : ℝ) * ((f:ℝ)/q) := by
  unfold mass
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _x ∈ Ioc 0 (M+f).sqrt, (f:ℝ)/q := by
      apply sum_le_sum
      intro x hmem
      obtain ⟨hx,hxM⟩ := mem_Ioc.mp hmem
      rw [density_from_row _ hq hx]
      have hw := weight_bounds (x:=x) hq hf
      have h := cell_width_error hq hx hqM (Nat.le_sqrt'.mp hxM) hf
      rw [show ∀ (u v w : ℝ), u*w-v*(w/x) = (u-v/x)*w by intros; ring,
          abs_mul,abs_of_nonneg hw.1]
      exact (mul_le_mul_of_nonneg_right h hw.1).trans (by simpa using hw.2)
    _ = _ := by simp [Nat.card_Ioc]
    
theorem mass_model_log_bound {f M : ℕ} (hf : 0 < f) (hM : 2 ≤ M) :
    |4 * ∑ q ∈ Ioc 0 M.sqrt, mass q f M - model f M| ≤
        4 * ((M+f).sqrt:ℝ) * f * (1+Real.log M) := by
  rw [model_by_cells,← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),← sum_sub_distrib]
  have hs (N : ℕ) : (∑ q ∈ Ioc 0 N, (q:ℝ)⁻¹) ≤ 1+Real.log N := by
    have hi : Ioc 0 N = Icc 1 N := by ext q; simp only [mem_Ioc,mem_Icc]; omega
    rw [hi]
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_le_one_add_log N
  have hlog : Real.log (M.sqrt:ℝ) ≤ Real.log M := Real.log_le_log
    (by exact_mod_cast (Nat.sqrt_pos.mpr (by omega : 0 < M))) (by exact_mod_cast Nat.sqrt_le_self M)
  have hi := abs_sum_le_sum_abs (fun q => mass q f M - ∑ x ∈ Ioc 0 (M+f).sqrt,
      ((Icc (cellStart q x f) M).card:ℝ) * cellDensity q x f) (Ioc 0 M.sqrt)
  have hj := sum_le_sum (s:=Ioc 0 M.sqrt) (fun q hq => mass_cell_error (M:=M) (mem_Ioc.mp hq).1 hf
      (Nat.le_sqrt'.mp (mem_Ioc.mp hq).2))
  calc
    _ ≤ 4 * ∑ q ∈ Ioc 0 M.sqrt, ((M+f).sqrt:ℝ)*((f:ℝ)/q) :=
      mul_le_mul_of_nonneg_left (hi.trans hj) (by norm_num)
    _ = (4 * ((M+f).sqrt:ℝ) * f) * ∑ q ∈ Ioc 0 M.sqrt, (q:ℝ)⁻¹ := by
      simp only [div_eq_mul_inv,← mul_assoc,← mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((hs _).trans (by linarith only [hlog])) (by positivity)

theorem mass_model_bound (f : ℕ) (hf : 0 < f) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      |4 * ∑ q ∈ Ioc 0 M.sqrt, mass q f M - model f M| ≤ C * (M:ℝ)^(3/4:ℝ) := by
  refine ⟨20*(1+(f:ℝ))*(f:ℝ), by positivity, ?_⟩
  intro M hM
  have hm : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hmp : (0:ℝ) < M := by linarith
  have hf0 : (0:ℝ) ≤ f := by positivity
  have hS := (show (((M+f).sqrt:ℝ))^2 ≤ (M:ℝ)+f by exact_mod_cast Nat.sqrt_le' (M+f))
  have hroot := Real.sq_sqrt hmp.le
  have h1 : (M:ℝ)+f ≤ (M:ℝ)*(1+f)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hf0,mul_nonneg hmp.le (sq_nonneg (f:ℝ))]
  have ht : ((M+f).sqrt:ℝ) ≤ (1+(f:ℝ))*Real.sqrt M := by
    have hh : (((M+f).sqrt:ℝ))^2 ≤ ((1+(f:ℝ))*Real.sqrt M)^2 := by
      rw [mul_pow, hroot]
      linarith only [hS,h1]
    exact le_of_sq_le_sq hh (by positivity)
  have hl := Real.log_le_rpow_div hmp.le (by norm_num : (0:ℝ)<1/4)
  have hp := Real.one_le_rpow hm (by norm_num : (0:ℝ) ≤ 1/4)
  have hl' : 1 + Real.log M ≤ 5*(M:ℝ)^(1/4:ℝ) := by linarith
  calc
    _ ≤ _ := mass_model_log_bound hf hM
    _ ≤ 4 * ((1+(f:ℝ))*Real.sqrt M) * f * (5*(M:ℝ)^(1/4:ℝ)) := by gcongr
    _ = (20*(1+(f:ℝ))*f)*((M:ℝ)^(1/2:ℝ)*(M:ℝ)^(1/4:ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
    _ = _ := by rw [← Real.rpow_add hmp]; norm_num


end
end Estermann
