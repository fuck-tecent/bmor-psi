import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.ShortBoxes
open Finset
namespace Estermann
noncomputable section

theorem weight_bounds {q f x : ℕ} (hq : 0 < q) (hf : 0 < f) :
    0 ≤ rowWeight q f x ∧ rowWeight q f x ≤ (f:ℝ)/q := by
  unfold rowWeight
  split_ifs with h
  · exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd hf h) (by positivity)⟩
  · exact ⟨le_rfl,by positivity⟩

theorem hits_mono (q f x : ℕ) {a b A B : ℕ} (h : Icc a b ⊆ Icc A B) :
    rowHits q f a b x ≤ rowHits q f A B x := by
  apply sum_le_sum_of_subset_of_nonneg h
  intros; split_ifs <;> norm_num

theorem enclosed_error {q f L H ai bi ao bo : ℕ} (hq : 0 < q) (hf : 0 < f)
    (lo hi : ℕ → ℕ)
    (hin : ∀ x ∈ Ioc L H, Icc ai bi ⊆ Icc (lo x) (hi x))
    (hout : ∀ x ∈ Ioc L H, Icc (lo x) (hi x) ⊆ Icc ao bo)
    (E D : ℝ) (hD : 0 ≤ D)
    (hwidth : ((Icc ao bo).card:ℝ) - (Icc ai bi).card ≤ D)
    (hiE : |boxError q f L H ai bi| ≤ E) (hoE : |boxError q f L H ao bo| ≤ E) :
    |∑ x ∈ Ioc L H, rowError q f (lo x) (hi x) x| ≤
      E + ((H-L:ℕ):ℝ)*(D*((f:ℝ)/q)) := by
  have bound (x : ℕ) (hx : x ∈ Ioc L H) :
      rowError q f ai bi x - D*((f:ℝ)/q) ≤ rowError q f (lo x) (hi x) x ∧
      rowError q f (lo x) (hi x) x ≤ rowError q f ao bo x + D*((f:ℝ)/q) := by
    obtain ⟨hw,hw'⟩ := weight_bounds (x:=x) hq hf
    have h1 := hits_mono q f x (hin x hx)
    have h2 := hits_mono q f x (hout x hx)
    have hn : ((Icc ai bi).card:ℝ) ≤ (Icc (lo x) (hi x)).card := by exact_mod_cast card_le_card (hin x hx)
    have hm : ((Icc (lo x) (hi x)).card:ℝ) ≤ (Icc ao bo).card := by exact_mod_cast card_le_card (hout x hx)
    have hA := mul_le_mul_of_nonneg_right (show ((Icc (lo x) (hi x)).card:ℝ) - (Icc ai bi).card ≤ D by linarith) hw
    have hB := mul_le_mul_of_nonneg_right (show ((Icc ao bo).card:ℝ) - (Icc (lo x) (hi x)).card ≤ D by linarith) hw
    have hC := mul_le_mul_of_nonneg_left hw' hD
    unfold rowError
    constructor <;> linarith
  have hl := sum_le_sum fun x hx => (bound x hx).1
  have hu := sum_le_sum fun x hx => (bound x hx).2
  rw [sum_sub_distrib] at hl
  rw [sum_add_distrib] at hu
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc] at hl hu
  unfold boxError at hiE hoE
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hiE).1],by linarith [(abs_le.mp hoE).2]⟩

end
end Estermann
