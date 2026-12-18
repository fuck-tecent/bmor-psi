import Conjectures.Goldbach.AlreadFewValues.Curve
import Conjectures.Goldbach.AlreadFewValues.Low

/-!
# 合并曲线内外的上界
将素数幂尺度的值数上界变回任意实数尺度。曲线外每个值只取一个代表，
从而即使不同点可能同值，也可直接使用点数上界。
-/
namespace Conjectures.Goldbach.ValueCount
open Conjectures.Goldbach.SectorPacking Conjectures.Goldbach.SectorPacking.Newton
open Finset

/-- 在 X 的 k+1 次根附近取素数，预留越过固定阈值的余量。 -/
theorem prime_scale (C k : ℕ) (X : ℝ) (hx : 2 ≤ X) :
    ∃ m : ℕ, m.Prime ∧ C < m ∧ X < (m:ℝ)^(k+1) ∧
      (m:ℝ)^k ≤ (2*((C:ℝ)+2))^k * X^(1-((k:ℝ)+1)⁻¹) := by
  let e := ((k:ℝ)+1)⁻¹
  let t := X^e
  have xp : 0 < X := by linarith
  have ep : 0 < e := by unfold e; positivity
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) ep.le
  obtain ⟨m,hm,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (⌊t⌋₊+C+1) (by omega)
  have th : t < (m:ℝ) := (Nat.lt_floor_add_one t).trans_le (by
    exact_mod_cast (show ⌊t⌋₊+1 ≤ m by omega))
  have mu : (m:ℝ) ≤ 2*((C:ℝ)+2)*t := by
    have h : (m:ℝ) ≤ 2*((⌊t⌋₊:ℝ)+C+1) := by exact_mod_cast hu
    nlinarith [Nat.floor_le (by linarith : 0 ≤ t),Nat.cast_nonneg (α := ℝ) C]
  refine ⟨m,hm,by omega,?_,?_⟩
  · have eq : t^(k+1) = X := by
      simpa [t,e] using Real.rpow_inv_natCast_pow (n := k+1) xp.le (by omega)
    exact eq.symm.trans_lt (pow_lt_pow_left₀ th (by linarith) (by omega))
  · apply (pow_le_pow_left₀ (Nat.cast_nonneg m) mu k).trans_eq
    rw [mul_pow,show t^k = X^(1-((k:ℝ)+1)⁻¹) by
      unfold t e
      rw [← Real.rpow_mul_natCast xp.le]
      congr 1
      field_simp
      ring]

/-- 例外曲线的值集有幂次节省。 -/
theorem on_curve (F H : Poly) (hf : ∀ z, 0 ≤ value F z) (hH : H ≠ 0) :
    Sparse (value F '' {z | value H z = 0}) := by
  obtain ⟨k,C,h⟩ := curve_count F H hf hH
  apply Sparse.power ((k:ℝ)+1)⁻¹ ((C:ℝ)*(2*((C:ℝ)+2))^k) (by positivity) (by positivity)
  intro X hx T ht
  obtain ⟨m,hm,hc,hx',hm'⟩ := prime_scale C k X hx
  have nn (t) (hh : t ∈ T) : 0 ≤ t := by
    obtain ⟨z,_,rfl⟩ := (ht t hh).1
    exact hf z
  have inj : Set.InjOn Int.toNat T := by
    intro i hi j hj e
    have := nn i hi
    have := nn j hj
    omega
  have hc' := h m hm hc (T.image Int.toNat) (by
    intro j hj
    obtain ⟨t,hh,rfl⟩ := mem_image.mp hj
    have he := Int.toNat_of_nonneg (nn t hh)
    obtain ⟨z,hz,hf'⟩ := (ht t hh).1
    refine ⟨?_,z,hf'.trans he.symm,hz⟩
    have hle := ((le_abs_self _).trans (ht t hh).2).trans_lt hx'
    rw [← he] at hle
    exact_mod_cast hle)
  rw [card_image_of_injOn inj] at hc'
  rw [mul_assoc]
  exact (show (T.card:ℝ) ≤ C*(m:ℝ)^k by exact_mod_cast hc').trans
    (mul_le_mul_of_nonneg_left hm' (by positivity))

/-- 曲线外的点数上界也控制不同值的个数。 -/
theorem away (F H : Poly) (d C : ℝ) (hd : 0 < d) (hc : 0 < C)
    (h : ∀ n : ℕ, 0 < n → ∀ T : Finset Pt,
      (∀ z ∈ T, value H z ≠ 0 ∧ |(value F z:ℝ)| ≤ n) → (T.card:ℝ) ≤ C*(n:ℝ)^(1-d)) :
    Sparse (value F '' {z | value H z ≠ 0}) := by
  classical
  let e := min d 1
  have he : 0 < e := lt_min hd one_pos
  have el : e ≤ 1 := min_le_right _ _
  apply Sparse.power e (C*(2:ℝ)^(1-e)) he (by positivity)
  intro X hx T ht
  have xp : 0 < X := by linarith
  choose! z hz using fun t hh => (ht t hh).1
  have inj : Set.InjOn z T := by
    intro i hi j hj h'
    exact (hz i hi).2.symm.trans ((congrArg (value F) h').trans (hz j hj).2)
  have le := Nat.le_ceil X
  have ub : (⌈X⌉₊:ℝ) ≤ 2*X := by linarith [Nat.ceil_lt_add_one xp.le]
  have hc' := h ⌈X⌉₊ (by exact_mod_cast xp.trans_le le) (T.image z) (by
    intro p hp
    obtain ⟨t,hh,rfl⟩ := mem_image.mp hp
    exact ⟨(hz t hh).1,by rw [(hz t hh).2]; exact (ht t hh).2.trans le⟩)
  rw [card_image_of_injOn inj] at hc'
  refine hc'.trans ?_
  rw [mul_assoc,← Real.mul_rpow (by norm_num) xp.le]
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
    (sub_le_sub_left (min_le_left d 1) 1)).trans
    (Real.rpow_le_rpow (by positivity) ub (sub_nonneg.mpr el))

/-- 整系数非负模型的完整计数结论。 -/
theorem integral_sparse (P : Poly) (hn : ∀ z, 0 ≤ value P z) :
    Sparse (Set.range (value P)) := by
  by_contra bad
  obtain ⟨H,d,C,hH,hd,hc,h⟩ := full (persistent_of_failure hn bad)
  have off := away P H d C hd hc (fun n hp T ht => h n hp T fun z hz =>
    ⟨Set.mem_univ _,ht z hz⟩)
  apply bad
  apply ((on_curve P H hn hH).union off).mono
  rintro _ ⟨z,rfl⟩
  exact (eq_or_ne (value H z) 0).imp (fun e => ⟨z,e,rfl⟩) (fun e => ⟨z,e,rfl⟩)

end Conjectures.Goldbach.ValueCount
