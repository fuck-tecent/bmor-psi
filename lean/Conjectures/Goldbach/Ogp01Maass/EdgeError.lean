import Conjectures.Goldbach.Ogp01Maass.EdgeBudget

open Finset Filter
noncomputable section
namespace MaassReduction.Edge
open MaassMode

lemma boundary_card {l u d : ℕ} (hd : 0 < d) {S : Finset ℕ} (hs : S ⊆ Icc l u)
    (ht : ∀ n ∈ S, taper l u d n ≠ 1) : S.card ≤ 2*d := by
  have hsub : S ⊆ Ico l (l+d) ∪ Icc (u+1-d) u := by
    intro n hn
    obtain ⟨hlo,hup⟩ := mem_Icc.mp (hs hn)
    simp only [mem_union,mem_Ico,mem_Icc]
    by_contra! he
    have h₁ : l + d ≤ n := by omega
    have h₂ : n + d ≤ u := by omega
    have hd' : (0:ℝ) < d := by positivity
    apply ht n hn
    unfold taper
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
    · rw [le_div_iff₀ hd',one_mul,le_sub_iff_add_le',← Nat.cast_add]
      exact_mod_cast h₂
    · rw [le_div_iff₀ hd',one_mul,le_sub_iff_add_le',← Nat.cast_add]
      exact_mod_cast h₁
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico,Nat.card_Icc]
  omega

lemma edge_weight {X C R A : ℝ} {h : ℤ} {S : Finset ℕ} {a g : ℕ → ℂ}
    (hx : 1 < X) (hC : 1 ≤ C) (hr : 0 < R) (hA : 0 < A)
    (ha : ∑ n ∈ S, ‖a n‖^2 ≤ A*X)
    (hh : |(h:ℝ)| ≤ X) (hs : ∀ n ∈ S, (n:ℝ) ≤ X ∧ 0 < (n:ℤ)+h)
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ tau C n)
    (hsize : (S.card:ℝ) * MaassMode.loss C X ≤ X*R^4) :
    ∑ n ∈ S, ‖a n‖ * ‖g (shift h n)‖ ≤ (A+1)*X*R := by
  have hx0 := zero_lt_one.trans hx
  have h4' := weightFourth hC hx.le hh hs hg
  have h2 : (∑ n ∈ S, ‖g (shift h n)‖^2) ≤ 2*X*R^2 := by
    have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => ‖g (shift h n)‖^2)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul] at cs
    apply le_of_sq_le_sq _ (by positivity)
    refine (cs.trans (mul_le_mul_of_nonneg_left h4' (Nat.cast_nonneg _))).trans ?_
    calc
      _ = 2*X*(S.card * MaassMode.loss C X) := by ring
      _ ≤ 2*X*(X*R^4) := by gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ X^2*R^4 by positivity]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq S (fun n => ‖a n‖) (fun n => ‖g (shift h n)‖)).trans ?_
  refine (mul_le_mul ha h2 (by positivity) (by positivity)).trans ?_
  calc
    _ = 2*A * (X*R)^2 := by ring
    _ ≤ (A+1)^2 * (X*R)^2 := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg A]) (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
lemma edge_error {X C R A : ℝ} {h : ℤ} {q l u : ℕ} {a g : ℕ → ℂ}
    (hx : 1 < X) (hC : 1 ≤ C) (hr : 0 < R) (hA : 0 < A) (hz : 1 ≤ ceilingZ X)
    (hw : (threshold q ⌊2*X⌋₊ C X R:ℝ) ≤ ceilingZ X) (hd : 0 < width X)
    (hh : |(h:ℝ)| ≤ X) (hu : (u:ℝ) ≤ X) (hpos : 0 < (l:ℤ)+h)
    (ha : ∑ n ∈ Icc l u, ‖a n‖^2 ≤ A*X)
    (hg : ∀ n : ℕ, 0 < n → ‖g n‖ ≤ tau C n)
    (V : Finset ℕ) (hv : V ⊆ Icc l u) :
    ‖(∑ n ∈ V, a n * g (shift h n)) - ∑ n ∈ V, tapered X l u a n * g (shift h n)‖ ≤
      (A+1)*X*R := by
  let S := V.filter fun n => taper l u (width X) n ≠ 1
  have hsub : S ⊆ V := filter_subset _ _
  have hs := hsub.trans hv
  have hmain := edge_weight (a := a) hx hC hr hA
    ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ha) hh
    (fun n hn => ⟨(Nat.cast_le.mpr (mem_Icc.mp (hs hn)).2).trans hu,
      lt_of_lt_of_le hpos (add_le_add_left (Int.ofNat_le.mpr (mem_Icc.mp (hs hn)).1) _)⟩) hg
    (small_card hx hr hz hw (boundary_card hd hs (fun _ hn => (mem_filter.mp hn).2)))
  rw [← sum_sub_distrib,← sum_subset hsub]
  · refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hmain)
    intro n _
    rw [tapered,← sub_mul,← one_sub_mul,norm_mul,norm_mul,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (taper_range _ _ _ _).2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (taper_range _ _ _ _).1)) (norm_nonneg _)
  · intro n hn hout
    have he : taper l u (width X) n = 1 := by
      by_contra hne
      exact hout (mem_filter.mpr ⟨hn,hne⟩)
    simp [tapered,he]

end MaassReduction.Edge
end
