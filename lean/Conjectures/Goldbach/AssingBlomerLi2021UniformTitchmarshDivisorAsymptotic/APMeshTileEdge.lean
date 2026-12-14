import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTileWeight

/-! A product box is retained if its whole interval lies in the target.
The discarded products inside the target belong to two short intervals. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh.Tile

def keep (x y U : ℕ) : Prop :=
  (x : ℝ) / L x ^ 5000 ≤ U ∧ U ≤ x ∧ ratio x ^ 8 * y < (U : ℝ)

def width (x : ℕ) : ℕ := ⌊(x:ℝ) / L x ^ 340⌋₊

def edge (x y : ℕ) : Finset ℕ :=
  Ioc y (min x (y + width x)) ∪ Ioc (x - width x) x

variable {x y U t : ℕ}

set_option maxRecDepth 16000 in
theorem inside (h : keep x y U) (h₁ : t ≤ U)
    (h₂ : (U:ℝ) ≤ ratio x ^ 8 * t) : t ∈ Ioc y x := by
  refine mem_Ioc.mpr ⟨?_,h₁.trans h.2.1⟩
  by_contra! ht
  exact (not_lt_of_ge (h₂.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ht) (by positivity)))) h.2.2

private theorem width_le (hl : 1 ≤ L x) : width x ≤ x ∧
    (width x : ℝ) ≤ (x:ℝ) / L x ^ 340 := by
  have h₀ := zero_lt_one.trans_le hl
  have hf : (width x : ℝ) ≤ (x:ℝ) / L x ^ 340 := Nat.floor_le (by positivity)
  exact ⟨Nat.cast_le.mp (hf.trans (div_le_self (by positivity) (one_le_pow₀ hl))),hf⟩

private theorem amount (hl : 4 ≤ L x) : (x:ℝ) / L x ^ 342 ≤ width x := by
  have h₁ : 1 ≤ L x := le_trans (by norm_num) hl
  have h₀ := zero_lt_one.trans_le h₁
  have hs : 1 ≤ (x:ℝ) / L x ^ 342 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    calc
      _ ≤ L x ^ (10000000000 * 1 : ℕ) := pow_le_pow_right₀ h₁ (by decide)
      _ = (x:ℝ) := by rw [l_pow_big,pow_one]
  have hd : 2 ≤ L x ^ 2 := by nlinarith
  have hm : (x:ℝ) / L x ^ 342 * L x ^ 2 = (x:ℝ) / L x ^ 340 := by
    rw [show 342 = 340 + 2 from rfl,pow_add,div_mul_eq_div_div,div_mul_cancel₀ _ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hd (show 0 ≤ (x:ℝ) / L x ^ 342 by positivity)
  rw [hm] at h
  unfold width
  linarith [Nat.lt_floor_add_one ((x:ℝ) / L x ^ 340)]

private theorem slack (hl : 4 ≤ L x) (hr : ratio x ^ 8 ≤ 1 + 1 / L x ^ 342)
    (ht : t ≤ x) : ratio x ^ 8 * (t:ℝ) ≤ t + (width x : ℝ) := by
  have h₀ : 0 < L x := by linarith
  calc
    _ ≤ (1 + 1 / L x ^ 342) * (t:ℝ) := by gcongr
    _ = (t:ℝ) + t / L x ^ 342 := by rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    _ ≤ _ := add_le_add_right ((div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ht) (by positivity)).trans (amount hl)) _

set_option maxRecDepth 16000 in
theorem outside (hl : 4 ≤ L x) (hr : ratio x ^ 8 ≤ 1 + 1 / L x ^ 342)
    (h : ¬keep x y U) (h₁ : t ≤ U) (h₂ : (U:ℝ) ≤ ratio x ^ 8 * t)
    (ht : t ∈ Ioc y x) : t ∈ edge x y := by
  obtain ⟨hy,hx⟩ := mem_Ioc.mp ht
  rw [edge,mem_union,mem_Ioc,mem_Ioc]
  by_cases hu : U ≤ x
  · refine Or.inl ⟨hy,le_min hx ?_⟩
    by_cases hk : (x:ℝ) / L x ^ 5000 ≤ U
    · have hle : (U:ℝ) ≤ ratio x ^ 8 * y := le_of_not_gt fun h' => h ⟨hk,hu,h'⟩
      exact_mod_cast (Nat.cast_le.mpr h₁).trans (hle.trans (slack hl hr (hy.le.trans hx)))
    · have hL : 1 ≤ L x := by linarith
      have h₀ := zero_lt_one.trans_le hL
      have hle : (t:ℝ) ≤ (width x : ℝ) := calc
        _ ≤ (U:ℝ) := Nat.cast_le.mpr h₁
        _ ≤ (x:ℝ) / L x ^ 5000 := le_of_not_ge hk
        _ ≤ (x:ℝ) / L x ^ 342 := div_le_div_of_nonneg_left (by positivity)
          (by positivity) (pow_le_pow_right₀ hL (by decide))
        _ ≤ _ := amount hl
      exact (Nat.cast_le.mp hle).trans (Nat.le_add_left _ _)
  · have hlt : x < t + width x := by
      exact_mod_cast (show (x:ℝ) < (U:ℝ) from Nat.cast_lt.mpr (lt_of_not_ge hu)).trans_le
        (h₂.trans (slack hl hr hx))
    exact Or.inr ⟨by omega,hx⟩

private theorem edge_bounds (ht : t ∈ edge x y) : 0 < t ∧ t ≤ x := by
  rcases mem_union.mp ht with ht | ht
  · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ht
    exact ⟨(Nat.zero_le y).trans_lt h₁,(le_min_iff.mp h₂).1⟩
  · obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ht
    exact ⟨(Nat.zero_le _).trans_lt h₁,h₂⟩

theorem edge_pay (hl : 1 ≤ L x) {K : ℕ → ℝ} (he : EdgePay x K) (y : ℕ) :
    (∑ t ∈ edge x y, |K t|) ≤ 2 * ((x:ℝ) / L x ^ 315) := by
  obtain ⟨h₁,h₂⟩ := width_le hl
  have hlo : ((min x (y + width x) : ℕ):ℝ) ≤ y + (x:ℝ) / L x ^ 340 := calc
    _ ≤ ((y + width x : ℕ):ℝ) := Nat.cast_le.mpr (min_le_right _ _)
    _ ≤ _ := by rw [Nat.cast_add]; exact add_le_add_right h₂ _
  have hhi : (x:ℝ) ≤ ((x - width x : ℕ):ℝ) + (x:ℝ) / L x ^ 340 := by
    rw [Nat.cast_sub h₁]
    linarith
  unfold edge
  rw [two_mul]
  refine le_trans ?_ (add_le_add (he y _ (min_le_left _ _) hlo)
    (he (x - width x) x le_rfl hhi))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)


theorem edge_sum : ∀ᶠ x : ℕ in atTop, ∀ {K : ℕ → ℝ}, EdgePay x K →
    ∀ {ι : Type} [Fintype ι] (w : ι → Option Bool) (S : Finset (ι → ℕ)) (y : ℕ),
      Fintype.card ι ≤ 8 →
      (∀ p ∈ S, (∏ i, p i) ∈ Ioc y x → (∏ i, p i) ∈ edge x y) →
      |∑ p ∈ S, prodWt w p * (if (∏ i, p i) ∈ Ioc y x then K (∏ i, p i) else 0)| ≤
        2 * ((x:ℝ) / L x ^ 299) := by
  filter_upwards [prodWt_sum,eventually_ge_atTop 1] with x hw hx
  intro K he ι _ w S y hi hs
  have hl := one_le_L hx
  have h₀ := zero_lt_one.trans_le hl
  let g (p : ι → ℕ) := ∏ i, p i
  let T := S.filter fun p => g p ∈ Ioc y x
  have hm : ∀ p ∈ T, g p ∈ edge x y := fun p hp =>
    hs p (mem_filter.mp hp).1 (mem_filter.mp hp).2
  have heq : (∑ p ∈ S, prodWt w p * (if g p ∈ Ioc y x then K (g p) else 0)) =
      ∑ p ∈ T, prodWt w p * K (g p) := by
    unfold T
    rw [sum_filter]
    simp only [mul_ite,mul_zero]
  rw [heq, ← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ t ∈ edge x y, |∑ p ∈ T with g p = t, prodWt w p * K (g p)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ edge x y, L x ^ 16 * |K t| := by
      refine sum_le_sum fun t ht => ?_
      have hgt : ∀ p ∈ T.filter (fun p => g p = t), g p = t :=
        fun _ hp => (mem_filter.mp hp).2
      have heq' : (∑ p ∈ T with g p = t, prodWt w p * K (g p)) =
          (∑ p ∈ T with g p = t, prodWt w p) * K t := by
        rw [sum_mul]
        exact sum_congr rfl fun p hp => by rw [hgt p hp]
      rw [heq',abs_mul]
      obtain ⟨ht₁,ht₂⟩ := edge_bounds ht
      exact mul_le_mul_of_nonneg_right (hw w _ hi ht₁ ht₂ hgt) (abs_nonneg _)
    _ = L x ^ 16 * ∑ t ∈ edge x y, |K t| := (mul_sum ..).symm
    _ ≤ L x ^ 16 * (2 * ((x:ℝ) / L x ^ 315)) :=
      mul_le_mul_of_nonneg_left (edge_pay hl he y) (by positivity)
    _ = _ := by
      rw [mul_left_comm,show 315 = 299 + 16 from rfl, pow_add,
        div_mul_eq_div_div,mul_div_cancel₀ _ (by positivity)]

end TDAP.Mesh.Tile
end
