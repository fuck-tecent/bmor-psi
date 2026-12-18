import Conjectures.TriangleLogSaving.SF9.Arithmetic

noncomputable section
open Finset MeasureTheory
namespace SquareWindow

def saw (y : ℝ) : ℂ := -(Int.fract y : ℝ)

lemma saw_meas : Measurable saw := by
  unfold saw Int.fract
  fun_prop

lemma saw_le (y : ℝ) : ‖saw y‖ ≤ 1 := by
  unfold saw
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one y).le

lemma saw_eq {y : ℝ} (hy : 0 ≤ y) : saw y = Complex.ofReal ((⌊y⌋₊:ℝ) - y) := by
  have he : ((⌊y⌋₊:ℕ):ℝ) = (⌊y⌋:ℝ) := by exact_mod_cast Int.natCast_floor_eq_floor hy
  unfold saw Int.fract
  rw [he, ← Complex.ofReal_neg,neg_sub]

def big (D N : ℕ) (x : ℝ) : ℂ :=
  ∑ d ∈ Ioc D N, (muR d:ℂ) * saw (x/(d:ℝ)^2)

lemma big_meas (D N : ℕ) : Measurable (big D N) := by
  unfold big
  exact Finset.measurable_fun_sum _ (fun d _ =>
    measurable_const.mul (saw_meas.comp (measurable_id.div_const _)))

lemma big_norm (D N : ℕ) (x : ℝ) : ‖big D N x‖ ≤ N := by
  unfold big
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ Ioc D N, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (muAbs _)).trans (saw_le _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc]
      exact_mod_cast Nat.sub_le N D

lemma multiples_count {q : ℕ} (hq : 0 < q) (H n : ℕ) :
    multiples q H n = (((n+H)/q:ℕ):ℝ) - ((n/q:ℕ):ℝ) := by
  have mem (k : ℕ) : k ∈ Ioc (n/q) ((n+H)/q) ↔ k*q ∈ Ioc n (n+H) := by
    simp only [mem_Ioc, ← not_le (a:=k), Nat.le_div_iff_mul_le hq]
    omega
  have he : #{m ∈ Ioc n (n+H) | q ∣ m} = #(Ioc (n/q) ((n+H)/q)) := by
    symm
    apply card_bij (fun k _ => k*q)
    · exact fun k hk => mem_filter.mpr ⟨(mem k).mp hk,dvd_mul_left _ _⟩
    · exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_right hq h
    · intro m hm
      obtain ⟨hm,⟨k,rfl⟩⟩ := mem_filter.mp hm
      exact ⟨k,(mem k).mpr (by rwa [mul_comm]),mul_comm _ _⟩
  unfold multiples
  rw [sum_boole,he,Nat.card_Ioc,Nat.cast_sub (Nat.div_le_div_right (Nat.le_add_right _ _))]

lemma big_diff {H d : ℕ} {x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    (centered d H ⌊x⌋₊:ℂ) =
    (muR d:ℂ)*saw ((x+H)/(d:ℝ)^2) - (muR d:ℂ)*saw (x/(d:ℝ)^2) := by
  unfold centered
  rw [multiples_count (by positivity),saw_eq (by positivity),saw_eq (by positivity),
    ← Nat.cast_pow, Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.floor_add_natCast hx]
  push_cast
  ring

lemma big_window {H : ℕ} {x : ℝ} (D N : ℕ) (hx : 0 ≤ x) :
    (∑ d ∈ Ioc D N, centered d H ⌊x⌋₊)^2 =
      ‖big D N (x+H) - big D N x‖^2 := by
  rw [← sq_abs, ← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
  unfold big
  rw [← sum_sub_distrib]
  apply congrArg (fun z : ℂ => ‖z‖^2)
  exact sum_congr rfl fun d hd => big_diff ((Nat.zero_le D).trans_lt (mem_Ioc.mp hd).1) hx

end SquareWindow
end
