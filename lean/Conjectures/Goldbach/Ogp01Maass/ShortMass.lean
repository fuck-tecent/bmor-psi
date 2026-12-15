import Conjectures.Goldbach.Ogp01Maass.ShortMellin

noncomputable section
namespace MaassReduction.Rankin
open Filter Finset

variable {a : ℕ → ℂ} {N : ℕ}

lemma zoom_sum {X M b : ℝ} (hx : 1 ≤ X) (hm : 2 ≤ M) (hxm : M ≤ X) :
    ∑ n ∈ Icc 1 ⌊2*X⌋₊, zoom M b cut (n/X) ≤ 4 * (X/M) := by
  classical
  let S := (Icc 1 ⌊2*X⌋₊).filter fun n : ℕ => zoom M b cut (n/X) ≠ 0
  have hx0 : 0 < X := by linarith
  have hm0 : 0 < M := by linarith
  have h1 : 1 ≤ X/M := (one_le_div hm0).mpr hxm
  rw [← sum_subset (show S ⊆ Icc 1 ⌊2*X⌋₊ from filter_subset _ _) (by
    intro n hn ho
    exact by_contra fun hh => ho (mem_filter.mpr ⟨hn,hh⟩))]
  refine (sum_le_card_nsmul S _ 1 ?_).trans ?_
  · intro n _
    exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)
  rw [nsmul_eq_mul,mul_one]
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]; positivity
  let l := S.min' h
  let u := S.max' h
  have hc := card_le_card (show S ⊆ Icc l u from fun n hn =>
    mem_Icc.mpr ⟨min'_le _ _ hn,le_max' _ _ hn⟩)
  rw [Nat.card_Icc] at hc
  have hlu : l ≤ u := min'_le _ _ (max'_mem S h)
  have hh := (Nat.cast_le (α := ℝ)).mpr hc
  rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hh
  have hwin (n : ℕ) (hn : n ∈ S) : M*(n/X)-b ∈ Set.Icc (-1:ℝ) 2 :=
    cut_support (mem_filter.mp hn).2
  have hd : (u:ℝ)-l ≤ 3*(X/M) := by
    have ht : M*(u/X) - M*(l/X) ≤ 3 := by
      linarith [(hwin u (max'_mem S h)).2,(hwin l (min'_mem S h)).1]
    rw [← mul_sub,← sub_div,← mul_div_assoc,div_le_iff₀ hx0] at ht
    rw [← mul_div_assoc,le_div_iff₀ hm0,mul_comm]
    exact ht
  linarith

def ShortMass (a : ℕ → ℂ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ k : ℕ, ∀ X M : ℝ, 1 ≤ X → 2 ≤ M →
    M^(k+3) ≤ X^(1/4:ℝ) →
    ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ X) →
    (∀ n ∈ S, ∀ m ∈ S, (n:ℝ)-m ≤ X/M) →
    ∑ n ∈ S, ‖a n‖^2 ≤ K * (X/M)

set_option maxHeartbeats 900000 in
lemma short_mass (hs : MaassMode.LinearSecond a) (ha : Continuation N a) : ShortMass a := by
  obtain ⟨C,D,k,hC,_,h⟩ := ha
  obtain ⟨r,_,hr⟩ := h 1 one_pos squarefree_one (Nat.coprime_one_left _) 1
  rw [Nat.cast_one,Real.one_rpow,mul_one] at hr
  obtain ⟨K,hK,hk⟩ := window_shift k
  refine ⟨K*C + 4*‖r‖,by positivity,k,fun X M hx hm hmx S hS hdist => ?_⟩
  have hx0 : 0 < X := by linarith
  have hm0 : 0 < M := by linarith
  have hxm : M ≤ X := (le_self_pow₀ (by linarith : 1 ≤ M) (by omega : k+3 ≠ 0)).trans
    (hmx.trans (Real.rpow_le_self_of_one_le hx (by norm_num)))
  rcases S.eq_empty_or_nonempty with h0|hne
  · rw [h0,sum_empty]; positivity
  let l := S.min' hne
  let b := M*(l/X)
  have hb : 0 ≤ b := by unfold b; positivity
  have hbm : b ≤ M := mul_le_of_le_one_right hm0.le ((div_le_one hx0).mpr (hS l (min'_mem S hne)).2)
  let W := fun n : ℕ => zoom M b cut (n/X)
  have hw (n : ℕ) : 0 ≤ W n := cut_pos _
  have hw1 (n : ℕ) (hn : n ∈ S) : W n = 1 := by
    change cut (M*(n/X)-M*(l/X)) = 1
    rw [← mul_sub,← sub_div,← mul_div_assoc]
    apply cut_one
    · exact div_nonneg (mul_nonneg hm0.le (sub_nonneg.mpr (Nat.cast_le.mpr (min'_le S n hn)))) hx0.le
    rw [div_le_one hx0,mul_comm]
    exact (le_div_iff₀ hm0).mp (hdist n hn l (min'_mem S hne))
  have h1 : LSeriesSummable (1 : ℕ → ℂ) 2 := LSeriesSummable_one_iff.mpr (by norm_num)
  have h2 := hk M b hm hb hbm _ C hC
    ((coeff_summable hs (1 : DirichletCharacter ℂ 1) (by norm_num : 1 < (2:ℂ).re)).sub
      (h1.smul r)) hr X hx
  have e (n : ℕ) : coeff a (1 : DirichletCharacter ℂ 1) n = ((‖a n‖^2 : ℝ):ℂ) := by
    simpa [principal] using principal_eq a 1 n
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,sub_mul,
    sum_sub_distrib,← mul_sum,e,← Complex.ofReal_mul,← Complex.ofReal_sum] at h2
  let T := Icc 1 ⌊2*X⌋₊
  have hsub : S ⊆ T := fun n hn =>
    mem_Icc.mpr ⟨(hS n hn).1,Nat.le_floor (by linarith [(hS n hn).2])⟩
  have h3 : ∑ n ∈ S, ‖a n‖^2 ≤ ∑ n ∈ T, ‖a n‖^2 * W n := by
    refine le_trans (le_of_eq (sum_congr rfl fun n hn => ?_))
      (sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => mul_nonneg (sq_nonneg _) (hw n))
    rw [hw1 n hn,mul_one]
  refine h3.trans ?_
  have hz : 0 ≤ ∑ n ∈ T, W n := sum_nonneg fun n _ => hw n
  have h4 := norm_le_norm_sub_add (↑(∑ n ∈ T, ‖a n‖^2 * W n):ℂ) (r * (↑(∑ n ∈ T, W n):ℂ))
  rw [Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (hw n)),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hz] at h4
  refine h4.trans ((add_le_add h2 (mul_le_mul_of_nonneg_left
    (zoom_sum (b := b) hx hm hxm) (norm_nonneg r))).trans ?_)
  have h5 := mul_le_mul_of_nonneg_right hmx (by positivity : 0 ≤ X^(3/4:ℝ))
  rw [← Real.rpow_add hx0,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one,pow_succ M (k+2)] at h5
  have h6 : M^(k+2) * X^(3/4:ℝ) ≤ X/M := (le_div_iff₀ hm0).mpr (by linarith only [h5])
  linarith only [mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ K*C)]

end MaassReduction.Rankin
end
