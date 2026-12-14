import Conjectures.Goldbach.Anon12Artin.Progressions
import Conjectures.Goldbach.Anon12Artin.Reduction

namespace Conjectures.Goldbach.Anon12Artin_aux.Selberg

open Finset Filter

noncomputable section

def errorTerm (q H : ℕ) := Circle.loss q H * (Circle.loss q H * (2 * Real.sqrt q)) + 2 * H / q

lemma local_window (X : ℕ) {q d : ℕ} [Fact q.Prime] (hq : 2 < q) (hd : Squarefree d)
    (hc : d.Coprime q) (hr : ∀ r ∈ d.primeFactors, 3 < r) :
    |multiples (samples true 0 X q) (probe true) d - localMass (probability true) d *
      (((height X+1 : ℕ) : ℝ)^2 / q)| ≤ (d : ℝ)^2 * errorTerm q (height X+1) := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  let H := height X + 1
  have he : localMass (probability true) d * ((H : ℝ)^2 / q) =
      ∑ _pt ∈ bad d, ((H : ℝ) / d)^2 / q := by
    rw [sum_const, nsmul_eq_mul, bad_card hd hr, div_pow]
    have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
    field_simp
  have hcard : ((bad d).card : ℝ) ≤ (d : ℝ)^2 := by
    have hh := card_le_card (filter_subset (fun pt => d ∣ probe true pt) (range d ×ˢ range d))
    rw [card_product,card_range, ← sq] at hh
    exact_mod_cast hh
  rw [samples_sum hd0, he, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun _ hp => region_bound hq hc H hp).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hn := Circle.loss_nonneg (q := q) H
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

lemma height_upper {X : ℕ} (hx : 1 ≤ X) : ((height X+1 : ℕ) : ℝ) ≤ 2 * Real.sqrt X := by
  have hh : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr (by exact_mod_cast hx)
  have hle : (height X : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg _)
  push_cast
  linarith

lemma window_edges {X q : ℕ} (hl : 2 ≤ Real.log X) (hle : Real.log X ≤ step X)
    (hq : q ∈ moduli true 0 X) : 2 < q ∧ Real.sqrt X ≤ (q : ℝ) * step X^6 := by
  have hs : 2 ≤ step X := hl.trans hle
  have hs0 : 1 ≤ step X := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hh := (mem_band (show 0 ≤ lowerEdge X by unfold lowerEdge cutoff; positivity)
    (show 0 ≤ upperEdge X by unfold upperEdge; positivity)).mp hq
  have hlt : Real.sqrt X < (q : ℝ) * step X^6 :=
    ((div_lt_iff₀ (show 0 < cutoff X by unfold cutoff; positivity)).mp hh.1.1).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hle 6) (Nat.cast_nonneg _))
  refine ⟨?_,hlt.le⟩
  have hlow : 2 * step X^6 ≤ Real.sqrt X := by
    rw [← step_sqrt]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans
      ((show step X * step X^6 = step X^7 by ring).trans_le (pow_le_pow_right₀ hs0 (by decide)))
  exact_mod_cast (lt_of_mul_lt_mul_right (hlow.trans_lt hlt) (by positivity))

lemma window_error {X q d : ℕ} (hx : 1 ≤ X) (hl : 2 ≤ Real.log X) (hle : Real.log X ≤ step X)
    (hq : q ∈ moduli true 0 X) (hd : d ≤ level X^32) :
    (d : ℝ)^2 * errorTerm q (height X+1) ≤ step X ^ 950 / q := by
  obtain ⟨hp,hqhi,_⟩ := moduli_bounds hl hle hq
  have : Fact q.Prime := ⟨hp⟩
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hp.pos
  have hs : 1 ≤ step X := by linarith
  have hs0 : 0 < step X := by linarith
  have hs6 : step X ≤ step X^6 := le_self_pow₀ hs (by decide)
  have hlog : Real.log q ≤ step X^6 := by
    have hqx := hqhi.trans ((pow_le_pow_right₀ hs (by decide : 502 ≤ 1000)).trans_eq (step_pow X))
    exact ((Real.log_le_log hq0 hqx).trans hle).trans hs6
  have hdhi : (d : ℝ) ≤ step X ^ 32 := by
    refine (Nat.cast_le.mpr hd).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hs0.le) _
  have hroot : Real.sqrt q ≤ step X^251 := by
    apply Real.sqrt_le_iff.mpr
    rw [← pow_mul]
    exact ⟨by positivity,hqhi⟩
  let H := height X + 1
  have hh : (H : ℝ) / q ≤ 2 * step X^6 := by
    rw [div_le_iff₀ hq0, mul_assoc, mul_comm (step X^6)]
    exact (height_upper hx).trans (mul_le_mul_of_nonneg_left (window_edges hl hle hq).2 (by norm_num))
  have hloss : Circle.loss q H ≤ 6 * step X^6 := by
    unfold Circle.loss
    linarith only [hh,hlog,hs6,hs]
  have hlo := Circle.loss_nonneg (q := q) H
  have hterm : errorTerm q H ≤ 76 * step X^263 := by
    unfold errorTerm
    rw [mul_div_assoc]
    calc
      _ ≤ 6 * step X^6 * (6 * step X^6 * (2 * step X^251)) + 2 * (2 * step X^6) := by gcongr
      _ = 72 * step X^263 + 4 * step X^6 := by ring
      _ ≤ _ := by linarith only [pow_le_pow_right₀ hs (by decide : 6 ≤ 263)]
  rw [le_div_iff₀ hq0]
  calc
    _ ≤ (step X^32)^2 * (76 * step X^263) * step X^502 := by
      have hn : 0 ≤ errorTerm q H := by unfold errorTerm; positivity
      change (d : ℝ)^2 * errorTerm q H * q ≤ _
      gcongr
    _ = 76 * step X^829 := by ring
    _ ≤ step X^7 * step X^829 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_trans (by norm_num : (76 : ℝ) ≤ 2^7) (pow_le_pow_left₀ (by norm_num) (hl.trans hle) _)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hs (by decide)

theorem window_distribution : Distribution true 0 := by
  refine ⟨4,by norm_num,?_⟩
  filter_upwards [step_large,eventually_ge_atTop 1] with X hs hx
  obtain ⟨hl,hle,_⟩ := hs
  intro q hq
  have : Fact q.Prime := ⟨(moduli_bounds hl hle hq).1⟩
  refine ⟨((height X+1 : ℕ) : ℝ)^2 / q, by positivity, ?_, fun d hd hc hr hsize =>
    (local_window X (window_edges hl hle hq).1 hd hc hr).trans (window_error hx hl hle hq hsize)⟩
  have hlog : 0 < Real.log X := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (height_upper hx) 2) hq0.le).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [dimension, budget, secondFactor, ite_true, scale]
  field_simp
  norm_num

theorem window_result : WindowSieve := window_sieve window_distribution

end

end Conjectures.Goldbach.Anon12Artin_aux.Selberg
