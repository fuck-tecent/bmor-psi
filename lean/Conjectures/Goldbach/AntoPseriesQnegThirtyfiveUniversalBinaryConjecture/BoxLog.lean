import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.BoxGrid

/-! Removal of the logarithmic weights by upper and lower rectangles.
Only the coprime mass is charged for the oscillation of the logarithm. -/
open Finset Filter Real CMGold MaynardFiniteRay
open scoped Classical nonZeroDivisors
noncomputable section
namespace Disc35
namespace Rect

def logBase {n : ℕ} (F : Frame n) := ∏ i, F.lo i

variable {X n : ℕ} {x : Fin n → Idl} {F : Frame n}

theorem logBase_le (h : Fine n X) (hv : Valid F X) : 1 ≤ logBase F :=
  one_le_prod₀ (fun i _ => h.start.trans (hv.lower i))

theorem log_bracket (h : Fine n X) (hv : Valid F X) (ht : Thin F X)
    (hx : x ∈ F.points) :
    logBase F ≤ logProduct x ∧ logProduct x ≤ (1+spread X) * logBase F := by
  change logBase F ≤ ∏ i, ell (x i) ∧ (∏ i, ell (x i)) ≤ (1+spread X)*logBase F
  have he (i) := (mem_points.mp hx i).2.2
  have hl (i) := h.start.trans (hv.lower i)
  refine ⟨prod_le_prod₀ (fun i _ => zero_le_one.trans (hl i)) (fun i _ => (he i).1.le),
    h.product (fun i => (ell_pos (mem_points.mp hx i).1).le)
      (fun i => zero_le_one.trans (hl i)) (fun i => ?_)⟩
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (mesh X))
    (zero_le_one.trans (hl i))
  exact (he i).2.trans ((ht i).trans (by
    linarith [mul_le_mul_of_nonneg_left (hl i) (mesh_pos h.large).le]))

theorem sum_bracket (h : Fine n X) (hv : Valid F X) (ht : Thin F X)
    {s : Finset (Fin n → Idl)} (hs : s ⊆ F.points) :
    logBase F * s.card ≤ ∑ x ∈ s, logProduct x ∧
    (∑ x ∈ s, logProduct x) ≤ (1+spread X) * logBase F * s.card := by
  have he (x) (hx : x ∈ s) := log_bracket h hv ht (hs hx)
  constructor
  · rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hx => (he _ hx).1
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hx => (he _ hx).2

theorem compare {C ρ A B a b : ℝ} (hc : 1 ≤ C) (hr : 0 ≤ ρ) (hb : 0 ≤ B)
    (ha₁ : C*A ≤ a) (ha₂ : a ≤ (1+ρ)*C*A) (hb₁ : C*B ≤ b) (hb₂ : b ≤ (1+ρ)*C*B) :
    |A-B| ≤ |a-b| + ρ*B := by
  apply (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hc)).mp
  rw [← abs_of_nonneg (zero_le_one.trans hc),← abs_mul,abs_le,abs_of_nonneg (zero_le_one.trans hc)]
  have he := le_mul_of_one_le_left (abs_nonneg (a-b)) hc
  have ht := (abs_le.mp le_rfl : -|a-b| ≤ a-b ∧ a-b ≤ |a-b|)
  constructor
  · rcases le_total A B with h|h
    · linarith only [ha₂,hb₁,ht.1,he,
        mul_le_mul_of_nonneg_left h (mul_nonneg hr (zero_le_one.trans hc))]
    have hn := mul_nonneg (zero_le_one.trans hc) (add_nonneg (abs_nonneg (a-b)) (mul_nonneg hr hb))
    exact (neg_nonpos.mpr hn).trans (mul_nonneg (zero_le_one.trans hc) (sub_nonneg.mpr h))
  linarith only [ha₁,hb₂,ht.2,he]

def selected {d : Idl} (u : (O ⧸ d)ˣ) (x : Fin n → Idl) :=
  generatorResidue (1:Idl⁰) u (idealProduct x)

def unitAt (d : Idl) (x : Fin n → Idl) := IsCoprime (idealProduct x) d

def actual (s : Finset (Fin n → Idl)) {d : Idl} (u : (O ⧸ d)ˣ) : ℝ :=
  (s.filter (selected u)).card

def expected (s : Finset (Fin n → Idl)) (d : Idl) : ℝ :=
  ((s.filter (unitAt d)).card:ℝ) / rayIndex d

theorem index_nn (d : Idl) : 0 ≤ rayIndex d := Nat.cast_nonneg _

theorem expected_le (s : Finset (Fin n → Idl)) (d : Idl) :
    expected s d ≤ s.card / rayIndex d :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (index_nn d)

end Rect
open Rect

theorem remove_log_weights {X n : ℕ} {F : Frame n}
    (h : Fine n X) (hv : Valid F X) (ht : Thin F X) {d : Idl} (u : (O ⧸ d)ˣ) :
    |actual F.points u - expected F.points d| ≤
      rayError F.points logProduct idealProduct u + spread X * F.points.card / rayIndex d := by
  let s := F.points.filter (selected u)
  let t := F.points.filter (unitAt d)
  obtain ⟨hl,hr⟩ := sum_bracket h hv ht (show s ⊆ F.points from filter_subset ..)
  obtain ⟨hl',hr'⟩ := sum_bracket h hv ht (show t ⊆ F.points from filter_subset ..)
  have hl₁ := div_le_div_of_nonneg_right hl' (index_nn d)
  have hr₁ := div_le_div_of_nonneg_right hr' (index_nn d)
  rw [mul_div_assoc] at hl₁
  rw [mul_div_assoc] at hr₁
  have he := Rect.compare (logBase_le h hv) (spread_pos h.large).le
    (div_nonneg (Nat.cast_nonneg _) (index_nn d)) hl hr hl₁ hr₁
  refine he.trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (expected_le ..) (spread_pos h.large).le

end Disc35
end
