import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APLowPrefix

/-! Every atom has the same main term. Möbius inversion preserves constants,
so it suffices to sum the discrepancies at small divisors. -/

namespace TDAP.Low
noncomputable section
open Finset ArithmeticFunction
open scoped Classical

private theorem proj_const {z q : ℕ} (hq : 1 ≤ q) (hz : 1 ≤ z) (c : ℝ) :
    proj z q (fun _ => c) = c := by
  have h (d : ℕ) :
      (∑ v ∈ d.divisors, (moebius (d / v) : ℝ) * c) = if d = 1 then c else 0 := by
    rw [← sum_mul, ← Nat.sum_divisorsAntidiagonal' (fun u _ => (moebius u : ℝ)),
      Nat.sum_divisorsAntidiagonal (fun u _ => (moebius u : ℝ))]
    simp only [← intCoe_apply, ← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
    split <;> simp
  unfold proj
  simp_rw [h]
  have hone : 1 ∈ q.divisors.filter (fun d => d ≤ z) := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), hz⟩
  rw [sum_eq_single_of_mem 1 hone (fun d _ hd => ite_eq_right hd), ite_eq_left rfl]

private theorem proj_bound {q z : ℕ} {F : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v ∈ q.divisors, v ≤ z → |F v| ≤ B) :
    |proj z q F| ≤ (q.divisors.card : ℝ)^2 * B := by
  let S := q.divisors.filter (fun d => d ≤ z)
  calc
    _ ≤ ∑ d ∈ S, (q.divisors.card : ℝ) * B := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
      obtain ⟨hdq, hdz⟩ := mem_filter.mp hd
      have hs := Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hdq).2
        (Nat.dvd_of_mem_divisors hdq)
      refine (abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ _v ∈ d.divisors, B := by
          refine sum_le_sum fun v hv => ?_
          rw [abs_mul]
          have hm : |(moebius (d / v) : ℝ)| ≤ 1 := by
            exact_mod_cast (abs_moebius_le_one (n := d / v))
          exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
            (h v (hs hv) ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hdq)
              (Nat.dvd_of_mem_divisors hv)).trans hdz))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs) hB
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_le q.divisors (fun d => d ≤ z))
        (Nat.cast_nonneg _)) hB

private def total (a : ℤ) (q y x v : ℕ) : ℝ :=
  ∑ t ∈ Ioc y x, vonMangoldt t * atom a q v t

private theorem total_proj {q z : ℕ} (hq : 1 ≤ q) (hz : 1 ≤ z) (a : ℤ) (y x : ℕ) :
    original a q y x - (∑ t ∈ Ioc y x, vonMangoldt t * ker z a q t) =
      proj z q (fun v => total a q y x v - total a q y x 1) := by
  have hp : (∑ t ∈ Ioc y x, vonMangoldt t * low z a q t) = proj z q (total a q y x) := by
    simp only [low, proj, total, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hs : proj z q (fun v => total a q y x v - total a q y x 1) =
      proj z q (total a q y x) - proj z q (fun _ => total a q y x 1) := by
    simp only [proj, mul_sub, sum_sub_distrib]
  rw [hs, proj_const hq hz, ← hp]
  simp only [original, err, ker, total, mul_sub, sum_sub_distrib]
  ring

private theorem total_diff :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x q y v : ℕ} {a : ℤ}, 4 ≤ x → y ≤ x →
      1 ≤ q → q ≤ x → q.Coprime a.natAbs → v ∈ q.divisors →
      |total a q y x v - total a q y x 1| ≤
        (v.totient : ℝ) / q.totient * (C * Real.sqrt x * (Real.log x)^2) := by
  obtain ⟨D, hD, hb⟩ := prefix_bound
  refine ⟨4 * D, by linarith, ?_⟩
  intro x q y v a hx hy hq hqx ha hv
  have hv' : 1 ≤ v := Nat.pos_of_mem_divisors hv
  have hd : v ∣ q := Nat.dvd_of_mem_divisors hv
  let R : ℝ := D * Real.sqrt x * (Real.log x)^2
  have hr : 0 ≤ R := by unfold R; positivity
  let P (v N : ℕ) := (∑ t ∈ range (N + 1), vonMangoldt t * atom a q v t) - (N:ℝ) / q.totient
  have hvp (N : ℕ) (hN : N ≤ x) : |P v N| ≤ (v.totient : ℝ) / q.totient * R :=
    hb hx hN hq hqx hv' hd ha
  have hop (N : ℕ) (hN : N ≤ x) : |P 1 N| ≤ (v.totient : ℝ) / q.totient * R := by
    refine (hb hx hN hq hqx le_rfl (one_dvd _) ha).trans ?_
    apply mul_le_mul_of_nonneg_right _ hr
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (show Nat.totient 1 ≤ v.totient by rw [Nat.totient_one]; exact Nat.totient_pos.mpr hv')
  have he : total a q y x v - total a q y x 1 =
      (P v x - P 1 x) - (P v y - P 1 y) := by
    have hI : Ioc y x = Ico (y + 1) (x + 1) := by ext t; simp
    unfold total P
    rw [hI, sum_Ico_eq_sub _ (Nat.succ_le_succ hy), sum_Ico_eq_sub _ (Nat.succ_le_succ hy)]
    ring
  rw [he]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add (hvp x le_rfl) (hop x le_rfl)))
    ((abs_sub _ _).trans (add_le_add (hvp y hy) (hop y hy)))).trans ?_)
  unfold R
  exact le_of_eq (by ring)

/-- Finite comparison for every cut, before absorbing the small factors. -/
theorem comparison :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x q y : ℕ} {a : ℤ}, 4 ≤ x → y ≤ x →
      1 ≤ q → q ≤ x → q.Coprime a.natAbs →
      |original a q y x| ≤ C * Real.sqrt x * (Real.log x)^2 ∧
      ∀ z : ℕ, 1 ≤ z →
        |original a q y x - ∑ t ∈ Ioc y x, vonMangoldt t * ker z a q t| ≤
          (q.divisors.card : ℝ)^2 * ((z : ℝ) / q.totient * (C * Real.sqrt x * (Real.log x)^2)) := by
  obtain ⟨C, hC, hb⟩ := total_diff
  refine ⟨C, hC, ?_⟩
  intro x q y a hx hy hq hqx ha
  constructor
  · have he : original a q y x = total a q y x q - total a q y x 1 := by
      simp only [original, total, err, mul_sub, sum_sub_distrib, full_atom hq ha]
    rw [he]
    have hv := hb hx hy hq hqx ha (Nat.mem_divisors.mpr ⟨dvd_refl q, by omega⟩)
    have hp : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    rwa [div_self hp, one_mul] at hv
  · intro z hz
    rw [total_proj hq hz]
    refine proj_bound (by positivity) fun v hv hvz => ?_
    refine (hb hx hy hq hqx ha hv).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.totient_le v).trans hvz)
        (Nat.cast_nonneg _)) (by positivity)

end
end TDAP.Low
