import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshSharpDyad
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshSharpCut
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshEdge

/-! Passage from the smoothed single block to the projected von Mangoldt sum.
The two errors are the omitted prime powers and the two strips of moduli. -/

noncomputable section
open Finset Filter ArithmeticFunction
open scoped Classical
namespace TDAP.Mesh
namespace Sharp

variable {x Q N c b y q : ℕ} {a : ℤ}

private theorem scales (hx : 1 ≤ x) (hn : Near x Q) :
    L x ^ 10000 ≤ (Q:ℝ) ∧ (Q:ℝ) ≤ (x:ℝ) / L x ^ 10000 := by
  have hl := one_le_L hx
  have h : L x ^ (10000 + 500) ≤ Real.sqrt x := by
    rw [l_pow, Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx)
    norm_num
  constructor
  · apply le_trans _ hn.1
    rw [le_div_iff₀ (by positivity), ← pow_add]
    exact h
  · apply hn.2.trans
    rw [le_div_iff₀ (by positivity), mul_assoc, mul_comm (L x ^ 500), ← pow_add]
    exact (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans_eq
      ((sq _).symm.trans (Real.sq_sqrt (Nat.cast_nonneg x)))

private theorem budget {k : ℕ} {r : ℝ} (hl : 1 ≤ L x) (hr : r ≤ L x) (hk : k ≤ 10) :
    (x:ℝ) * (r * L x ^ k) / L x ^ 10000 ≤ (x:ℝ) / L x ^ 250 := by
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc, mul_assoc, ← pow_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg x)
  apply (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ L x ^ (k+250))).trans
  rw [← pow_succ']
  exact pow_le_pow_right₀ hl (by omega)

private theorem strip_scale (hl : 4 ≤ L x) (hq : 1 ≤ Q) :
    4 * ((Q:ℝ) / L x ^ 10000) * (L x ^ 7 * ((x:ℝ)/Q)) ≤ (x:ℝ) / L x ^ 250 := by
  have hl1 : 1 ≤ L x := by linarith
  have he (r s t : ℝ) :
      4 * ((Q:ℝ) / s) * (r * (t/Q)) = t * (4*r) / s := by
    have hqp : (0:ℝ) < Q := by exact_mod_cast hq
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = t * (4*r) * s⁻¹ * ((Q:ℝ)*(Q:ℝ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hqp.ne', mul_one]
  rw [he]
  exact budget hl1 hl (by decide)

private theorem restricted_abs (hl : 4 ≤ L x) (hlog : Real.log x ≤ L x)
    (hQ : 1 ≤ Q) (hQx : (Q:ℝ) ≤ x) (hz : (Z x:ℝ) ≤ x) (hq : Q ≤ q)
    (hk : (∑ t ∈ Ioc y x, |ker (Z x) a q t|) ≤ L x ^ 5 *
      (((x-y:ℕ):ℝ)/q+1+(Z x:ℝ)/q)) :
    |restricted x c y a q| ≤ L x ^ 7 * ((x:ℝ)/Q) := by
  have hl1 : 1 ≤ L x := by linarith
  have hQp : (0:ℝ) < Q := by exact_mod_cast hQ
  have hq' : (Q:ℝ) ≤ q := Nat.cast_le.mpr hq
  have hbound : (((x-y:ℕ):ℝ)/q+1+(Z x:ℝ)/q) ≤ L x * ((x:ℝ)/Q) := by
    have h₁ := div_le_div₀ (Nat.cast_nonneg x)
      (Nat.cast_le.mpr (Nat.sub_le x y) : ((x-y:ℕ):ℝ) ≤ x) hQp hq'
    have h₂ := (one_le_div hQp).mpr hQx
    have h₃ := div_le_div₀ (Nat.cast_nonneg x) hz hQp hq'
    have h₄ := mul_le_mul_of_nonneg_right (show 3 ≤ L x by linarith)
      (show 0 ≤ (x:ℝ)/Q by positivity)
    linarith only [h₁,h₂,h₃,h₄]
  unfold restricted
  calc
    _ ≤ ∑ t ∈ piece (cop a c) y x, |vonMangoldt t * ker (Z x) a q t| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Ioc y x, |vonMangoldt t * ker (Z x) a q t| :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ t ∈ Ioc y x, L x * |ker (Z x) a q t| := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨hyt,htx⟩ := mem_Ioc.mp ht
      rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      exact vonMangoldt_le_log.trans ((Real.log_le_log
        (by exact_mod_cast (show 0 < t by omega)) (by exact_mod_cast htx)).trans hlog)
    _ ≤ L x * (L x ^ 5 * (L x * ((x:ℝ)/Q))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_left hbound
        (by positivity))) (by positivity)
    _ = _ := by ring

private theorem omitted (hl : 4 ≤ L x) (hQ : (Q:ℝ) ≤ (x:ℝ) / L x ^ 10000)
    (hN : N ≤ 2*Q)
    (h : ∀ q ∈ mods a c b Q N, (∑ t ∈ Ioc y x with ¬ t.Coprime (cop a c),
      |vonMangoldt t * ker (Z x) a q t|) ≤ L x ^ 10) :
    |(∑ q ∈ mods a c b Q N, projected a q y x) -
      ∑ q ∈ mods a c b Q N, restricted x c y a q| ≤ (x:ℝ) / L x ^ 250 := by
  have hl1 : 1 ≤ L x := by linarith
  have hc : (mods a c b Q N).card ≤ 2*Q := by
    have hs : mods a c b Q N ⊆ Icc 1 N := fun q hq =>
      mem_Icc.mpr ⟨(mem_filter.mp hq).2.1, (mem_Icc.mp (mem_filter.mp hq).1).2⟩
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ q ∈ mods a c b Q N, |projected a q y x - restricted x c y a q| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _q ∈ mods a c b Q N, L x ^ 10 := by
      refine sum_le_sum fun q hq => ?_
      rw [projected, ← sum_filter_add_sum_filter_not (Ioc y x) (fun t => t.Coprime (cop a c)),
        restricted, piece, add_sub_cancel_left]
      exact (abs_sum_le_sum_abs _ _).trans (h q hq)
    _ = ((mods a c b Q N).card:ℝ) * L x ^ 10 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((x:ℝ) / L x ^ 10000) * L x ^ 10 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show ((mods a c b Q N).card : ℝ) ≤ 2 * Q by exact_mod_cast hc).trans
        (mul_le_mul_of_nonneg_left hQ (by norm_num))
    _ = (x:ℝ) * (2 * L x ^ 10) / L x ^ 10000 := by
      rw [← mul_div_assoc, div_mul_eq_mul_div, mul_comm (2:ℝ) (x:ℝ), mul_assoc]
    _ ≤ _ := budget hl1 (by linarith) (by decide)

private theorem combine {A B C : ℝ} (hl : 4 ≤ L x)
    (h₁ : |A - B| ≤ (x:ℝ) / L x ^ 250) (h₂ : |B - C| ≤ (x:ℝ) / L x ^ 250)
    (h₃ : |C| ≤ (x:ℝ) / L x ^ 250) : |A| ≤ (x:ℝ) / L x ^ 249 := by
  have hl1 : 1 ≤ L x := by linarith
  calc
    _ ≤ 3 * ((x:ℝ) / L x ^ 250) := by
      have hA := abs_sub_le A B 0
      have hB := abs_sub_le B C 0
      rw [sub_zero, sub_zero] at hA hB
      linarith only [h₁,h₂,h₃,hA,hB]
    _ ≤ L x * ((x:ℝ) / L x ^ 250) := mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)
    _ = _ := by
      rw [← mul_div_assoc, show 250 = 249 + 1 by rfl, pow_succ',
        mul_div_mul_left _ _ (by positivity : L x ≠ 0)]

theorem blocks (h : SmoothPay) : ∀ᶠ x : ℕ in atTop, BlockPay x := by
  filter_upwards [h, abs_ker, remove_cop, log_small 1, tendsto_L.eventually_ge_atTop 4]
    with x hs hk hr hlog hl
  intro a c b y Q N hb hy hn hN
  have hx : 1 ≤ x := le_trans (by decide) hb.hx
  have hl1 := one_le_L hx
  obtain ⟨hQ,hQmax⟩ := hn.bounds hb.hx
  obtain ⟨hQS,hQx⟩ := scales hx hn
  have hQ' : (Q:ℝ) ≤ x := hn.2.trans (sqrt_le_X hx)
  have hz : (Z x:ℝ) ≤ x := (Nat.floor_le (by positivity : 0 ≤ L x ^ 10000)).trans
    (hQS.trans hQ')
  have hs' : mods a c b Q N ⊆ Icc Q N := filter_subset _ _
  have h₁ : |(∑ q ∈ mods a c b Q N, projected a q y x) -
      ∑ q ∈ mods a c b Q N, restricted x c y a q| ≤ (x:ℝ) / L x ^ 250 := by
    apply omitted hl hQx hN
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (hs' hq)
    exact hr hb (hQ.trans hq₁) (hq₂.trans (hN.trans hQmax)) y
  have h₂ : |(∑ q ∈ mods a c b Q N, restricted x c y a q) -
      ∑ q ∈ mods a c b Q N, taper (L x ^ 10000) Q N q * restricted x c y a q| ≤
      (x:ℝ) / L x ^ 250 := by
    apply le_trans _ (strip_scale hl hQ)
    apply cutoff_error hs' hQ (by positivity) hQS (by positivity)
    intro q hq
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (hs' hq)
    exact restricted_abs hl (by simpa using hlog) hQ hQ' hz hq₁
      (hk a q y x (hQ.trans hq₁) (hq₂.trans (hN.trans hQmax)))
  have hr' : (N:ℝ) / Q ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast hN
  exact combine hl h₁ h₂ (tapered hQ hN (by positivity) hy (hs hb hn hr'))

end Sharp

theorem sharp_of_smooth : SmoothPay → ProjectedBound :=
  fun h => Sharp.reduce (Sharp.blocks h)

end TDAP.Mesh
end
