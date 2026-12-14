import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshAbs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshCore

/-! Removing the non-coprime prime powers and bounding short strips.
The prime-power argument follows TDAP.Low.nonunits in LowPrefix, adapted from
OAI.LargePrimeGaps.vonMangoldt_noncoprime_sum_le in Conjectures.Goldbach.ArcMajorFloor
(OpenAI, openai/math, revision f5702854040e97fa7675c21ba37a9608f5f92dd3,
Apache 2.0). -/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Classical
namespace TDAP.Mesh

theorem cop_size {x c b : ℕ} {a : ℤ} (h : Basic x a c b) :
    0 < cop a c ∧ (cop a c : ℝ) ≤ (x:ℝ) ^ 4 := by
  have hx : (2:ℝ) ≤ x := by exact_mod_cast h.hx
  have hL : L x ^ 50 ≤ (x:ℝ) := by
    rw [l_pow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (x:ℝ))
      (show (0.0000000001:ℝ) * (50:ℕ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hc := h.hcb.trans hL
  have ha := h.hab.trans (mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg x))
  unfold cop
  constructor
  · have hcp := h.hc
    have hap := Int.natAbs_pos.mpr h.ha
    positivity
  push_cast
  calc
    _ ≤ (x:ℝ) * x * (x*x) := by gcongr
    _ = _ := by ring

private theorem nonunit_mass {x D : ℕ} (hx : 2 ≤ x) (hD : 0 < D)
    (hDX : (D:ℝ) ≤ (x:ℝ)^4) (y : ℕ) :
    (∑ t ∈ Ioc y x with ¬ t.Coprime D, vonMangoldt t)
      ≤ 8 * Real.log x ^ 2 := by
  have log_two_low : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h
    linarith
  let r := Nat.log 2 x
  have hsub :
      ((Ioc y x).filter (fun t => ¬t.Coprime D)).filter (fun t => vonMangoldt t ≠ 0)
      ⊆ (D^r).divisors := by
    intro t ht
    obtain ⟨h, hΛ⟩ := mem_filter.mp ht
    obtain ⟨hm, hc⟩ := mem_filter.mp h
    obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hd : p ∣ D := by
      by_contra h'
      exact hc ((hp.coprime_iff_not_dvd.mpr h').pow_left k)
    have hk : k ≤ r := by
      apply Nat.le_log_of_pow_le (by decide : 1 < 2)
      exact (Nat.pow_le_pow_left hp.two_le k).trans (mem_Ioc.mp hm).2
    exact Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow D hk), pow_ne_zero _ (by omega)⟩
  have hr : (r : ℝ) ≤ 2 * Real.log x := by
    have h2 : (2 : ℝ)^r ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
    have h := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h
    linarith only [h, mul_le_mul_of_nonneg_left log_two_low (Nat.cast_nonneg r)]
  have hl : Real.log D ≤ 4 * Real.log x := by
    have h' := Real.log_le_log (by positivity) hDX
    rw [Real.log_pow] at h'
    norm_num at h'
    exact h'
  calc
    _ = ∑ t ∈ ((Ioc y x).filter (fun t => ¬t.Coprime D)).filter
          (fun t => vonMangoldt t ≠ 0), vonMangoldt t := (sum_filter_ne_zero _).symm
    _ ≤ ∑ t ∈ (D^r).divisors, vonMangoldt t :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
    _ = (r : ℝ) * Real.log D := by rw [vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
    _ ≤ 2 * Real.log x * (4 * Real.log x) :=
      mul_le_mul hr hl (Real.log_natCast_nonneg D) ((Nat.cast_nonneg _).trans hr)
    _ = _ := by ring

theorem remove_cop :
    ∀ᶠ x : ℕ in atTop, ∀ {q c b : ℕ} {a : ℤ}, Basic x a c b → 1 ≤ q → q ≤ x^10 →
      ∀ y : ℕ, (∑ t ∈ Ioc y x with ¬ t.Coprime (cop a c),
        |vonMangoldt t * ker (Z x) a q t|) ≤ L x ^ 10 := by
  filter_upwards [point_ker, log_small 2, tendsto_L.eventually (eventually_ge_atTop 8)]
    with x hp hlog hl
  intro q c b a h hq hqx y
  have hl' : 1 ≤ L x := one_le_L (le_trans (by decide) h.hx)
  obtain ⟨hD,hDX⟩ := cop_size h
  calc
    _ ≤ ∑ t ∈ Ioc y x with ¬ t.Coprime (cop a c), vonMangoldt t * L x ^ 4 := by
      apply sum_le_sum
      intro t _
      rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (hp a q t hq hqx) vonMangoldt_nonneg
    _ ≤ 8 * Real.log x ^ 2 * L x ^ 4 := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (nonunit_mass h.hx hD hDX y) (by positivity)
    _ ≤ L x * L x * L x ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hl hlog (sq_nonneg _) (zero_le_one.trans hl'))
        (by positivity)
    _ = L x ^ 6 := by ring
    _ ≤ _ := pow_le_pow_right₀ hl' (by decide)

private theorem edge_scales {x Q : ℕ} (hx : 2 ≤ x) (hQ : Near x Q) :
    (Q:ℝ) ≤ (x:ℝ) / L x ^ 340 ∧ (Z x:ℝ) ≤ (x:ℝ) / L x ^ 340 := by
  have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hxp := zero_lt_one.trans_le hx'
  have hl := one_le_L (x:=x) (by omega)
  have hlp := zero_lt_one.trans_le hl
  constructor
  · apply hQ.2.trans
    rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add, Real.sqrt_eq_rpow, l_pow,
      ← Real.rpow_add hxp]
    exact (Real.rpow_le_rpow_of_exponent_le hx'
      (show (1:ℝ) / 2 + 0.0000000001 * ((500+340:ℕ):ℝ) ≤ 1 by norm_num)).trans_eq
        (Real.rpow_one _)
  · apply (show (Z x:ℝ) ≤ L x ^ 10000 from Nat.floor_le (by positivity)).trans
    rw [le_div_iff₀ (by positivity), ← pow_add]
    calc
      _ ≤ L x ^ (10000000000 * 1 : ℕ) := pow_le_pow_right₀ hl (by decide)
      _ = (x:ℝ) := by rw [l_pow_big, pow_one]

private theorem edge_total {x Q : ℕ} (hl : 6 ≤ L x) (hQ : 1 ≤ Q) :
    (2 * (Q:ℝ)) * (L x ^ 5 * (3 * ((x:ℝ) / L x ^ 340 / Q))) ≤
      (x:ℝ) / L x ^ 315 := by
  have hl' : 1 ≤ L x := by linarith
  have hlp := zero_lt_one.trans_le hl'
  have hp : (0:ℝ) < Q := by positivity
  have ha (r s : ℝ) : 2 * (Q:ℝ) * (r * (3 * (s / Q))) = 6 * r * s := by
    field_simp
    ring
  calc
    _ = 6 * L x ^ 5 * ((x:ℝ) / L x ^ 340) := ha _ _
    _ ≤ L x ^ 25 * ((x:ℝ) / L x ^ 340) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (mul_le_mul_of_nonneg_right hl (show 0 ≤ L x ^ 5 by positivity)).trans
      rw [← pow_succ']
      exact pow_le_pow_right₀ hl' (by decide)
    _ = _ := by
      rw [mul_comm,show 340 = 315 + 25 from rfl,pow_add,div_mul_eq_div_div,
        div_mul_cancel₀ _ (by positivity)]

theorem edge :
    ∀ᶠ x : ℕ in atTop, ∀ {Q c b : ℕ} {a : ℤ}, Basic x a c b →
      Near x Q → ∀ r : ℝ, EdgePay x (kernel x Q c b a r) := by
  filter_upwards [abs_ker, tendsto_L.eventually (eventually_ge_atTop 6)] with x hk hl
  intro Q c b a h hQ r l u _ hu
  let S := mods a c b Q (2 * Q)
  let Y := (x:ℝ) / L x ^ 340
  obtain ⟨hQl,hQu⟩ := hQ.bounds h.hx
  obtain ⟨hQY,hZY⟩ := edge_scales h.hx hQ
  have hQp : (0:ℝ) < Q := by positivity
  have hL : 0 < L x := by linarith
  have hY : 0 ≤ Y := hQp.le.trans hQY
  have hu' : ((u-l:ℕ):ℝ) ≤ Y := by
    rcases le_total l u with hu₁ | hu₁
    · rw [Nat.cast_sub hu₁]
      exact sub_le_iff_le_add'.mpr hu
    · rw [Nat.sub_eq_zero_of_le hu₁, Nat.cast_zero]
      exact hY
  have hS : (S.card:ℝ) ≤ 2 * (Q:ℝ) := by
    have hs : S ⊆ Icc Q (2 * Q) := filter_subset _ _
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    exact_mod_cast (show S.card ≤ 2 * Q by omega)
  have hstrip (q : ℕ) (hq : q ∈ S) :
      (∑ t ∈ Ioc l u, |ker (Z x) a q t|) ≤ L x ^ 5 * (3 * (Y / Q)) := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
    apply (hk a q l u (hQl.trans h₁) (h₂.trans hQu)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb (s : ℕ) (hs : (s:ℝ) ≤ Y) : (s:ℝ) / q ≤ Y / Q :=
      div_le_div₀ hY hs hQp (Nat.cast_le.mpr h₁)
    have h₃ : 1 ≤ Y / Q := (one_le_div hQp).mpr hQY
    linarith only [hb _ hu', hb _ hZY, h₃]
  calc
    _ ≤ ∑ t ∈ Ioc l u, ∑ q ∈ S, |ker (Z x) a q t| := by
      apply sum_le_sum
      intro t _
      unfold kernel
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro q _
      have hc := Complete.cut_bound (L x ^ 10000) r ((q:ℝ) / Q)
      rw [abs_mul, abs_of_nonneg hc.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hc.2
    _ = ∑ q ∈ S, ∑ t ∈ Ioc l u, |ker (Z x) a q t| := sum_comm
    _ ≤ ∑ _q ∈ S, L x ^ 5 * (3 * (Y / Q)) := sum_le_sum hstrip
    _ ≤ (2 * (Q:ℝ)) * (L x ^ 5 * (3 * (Y / Q))) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hS (by positivity)
    _ ≤ _ := edge_total hl hQl

end TDAP.Mesh
end
