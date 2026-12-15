import Conjectures.Goldbach.Ogp01Maass.KernelTransfer

noncomputable section
namespace MaassReduction.Harcos.KernelAux
open Finset Filter MaassMode
open scoped Topology ContDiff

def near (L : ℕ) (Y X : ℝ) := (range L).filter fun j => Y*|mesh L j| ≤ X

lemma mesh_abs {L j : ℕ} (hj : j ∈ range L) : |mesh L j| ≤ 1/2 := by
  have hj' := mem_range.mp hj
  have hl : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hh := (div_le_one hl).mpr (Nat.cast_le.mpr hj'.le)
  rw [mesh,abs_le]
  constructor <;> linarith [show 0 ≤ (j:ℝ)/L by positivity]

lemma near_card {Y X : ℝ} {L : ℕ} (hy : 1 ≤ Y) (hl : Y ≤ L) (hx : 1 ≤ X) :
    ((near L Y X).card:ℝ)*Y ≤ 3*X*L := by
  have hp : 0 < Y := by linarith
  have hp' : 0 < (L:ℝ) := hp.trans_le hl
  let s := near L Y X
  change (s.card:ℝ)*Y ≤ _
  rcases s.eq_empty_or_nonempty with he|he
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  let i := s.min' he
  let j := s.max' he
  have hij : i ≤ j := s.min'_le _ (s.max'_mem he)
  have hc : (s.card:ℝ) ≤ (j:ℝ)+1-i := by
    have hs : s ⊆ Icc i j := fun n hn => mem_Icc.mpr ⟨s.min'_le _ hn,s.le_max' _ hn⟩
    have h := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)
    rwa [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at h
  have hi : Y*|mesh L i| ≤ X := (mem_filter.mp (s.min'_mem he)).2
  have hj : Y*|mesh L j| ≤ X := (mem_filter.mp (s.max'_mem he)).2
  have hd : Y*(mesh L j-mesh L i) ≤ 2*X := by
    linarith [mul_le_mul_of_nonneg_left (le_abs_self (mesh L j)) hp.le,
      mul_le_mul_of_nonneg_left (neg_le_abs (mesh L i)) hp.le]
  rw [show mesh L j-mesh L i = ((j:ℝ)-i)/L by unfold mesh; ring,
    ← mul_div_assoc,div_le_iff₀ hp'] at hd
  refine (mul_le_mul_of_nonneg_right hc hp.le).trans ?_
  nlinarith only [hd,hl,le_mul_of_one_le_left hp'.le hx]

set_option maxHeartbeats 500000 in
lemma band_sum {Y b C : ℝ} {L : ℕ} (hy : 1 ≤ Y) (hl : Y ≤ L)
    (hb : 1 < b) (hc : 0 ≤ C) {u : ℕ → ℝ}
    (hu : ∀ j ∈ range L, 0 ≤ u j ∧ (1+Y*|mesh L j|)*u j ≤ C*Y)
    (m : ℕ) :
    (∑ j ∈ near L Y (b^m), u j) ≤ (m+1:ℝ)*3*b*C*L := by
  have hp : 0 < Y := by linarith
  have hb' : 0 < b := by linarith
  induction m with
  | zero =>
    rw [pow_zero]
    calc
      _ ≤ ((near L Y 1).card:ℝ)*(C*Y) := by
        rw [← nsmul_eq_mul]
        apply sum_le_card_nsmul
        intro j hj
        obtain ⟨hn,hh⟩ := hu _ (mem_filter.mp hj).1
        exact (le_mul_of_one_le_left hn (by simp; positivity)).trans hh
      _ = ((near L Y 1).card*Y)*C := by ring
      _ ≤ (3*1*L)*C := mul_le_mul_of_nonneg_right (near_card hy hl le_rfl) hc
      _ ≤ _ := by
        push_cast
        nlinarith only [mul_le_mul_of_nonneg_right hb.le
          (show 0 ≤ C*L by positivity)]
  | succ m ih =>
    have hs : near L Y (b^m) ⊆ near L Y (b^(m+1)) :=
      by
        intro j hj
        obtain ⟨h,h'⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨h,h'.trans (pow_le_pow_right₀ hb.le (Nat.le_succ _))⟩
    let S := near L Y (b^(m+1)) \ near L Y (b^m)
    have he : (∑ j ∈ S, u j) ≤ 3*b*C*L := by
      calc
        _ ≤ (S.card:ℝ)*(C*Y/b^m) := by
          rw [← nsmul_eq_mul]
          apply sum_le_card_nsmul
          intro j hj
          obtain ⟨h,h'⟩ := mem_sdiff.mp hj
          have hj' := (mem_filter.mp h).1
          obtain ⟨hn,hh⟩ := hu _ hj'
          have hg : b^m < Y*|mesh L j| :=
            lt_of_not_ge fun he => h' (mem_filter.mpr ⟨hj',he⟩)
          rw [le_div_iff₀ (by positivity),mul_comm]
          exact (mul_le_mul_of_nonneg_right (by linarith) hn).trans hh
        _ = ((S.card:ℝ)*Y)*C/b^m := by ring
        _ ≤ (3*b^(m+1)*L)*C/b^m := by
          have hs' : S ⊆ near L Y (b^(m+1)) := sdiff_subset
          have hcard := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs')) hp.le).trans
            (near_card hy hl (one_le_pow₀ hb.le))
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hc) (by positivity)
        _ = _ := by rw [pow_succ]; field_simp
    rw [← sum_sdiff hs]
    push_cast
    unfold S at he
    linarith only [he,ih]

lemma mesh_sum {Y b C : ℝ} {L m : ℕ} (hy : 1 ≤ Y) (hl : Y ≤ L)
    (hb : 1 < b) (hm : Y ≤ b^m) (hc : 0 ≤ C) {u : ℕ → ℝ}
    (hu : ∀ j ∈ range L, 0 ≤ u j ∧ (1+Y*|mesh L j|)*u j ≤ C*Y) :
    (∑ j ∈ range L, (1/(L:ℝ))*u j) ≤ (m+1:ℝ)*3*b*C := by
  have he : near L Y (b^m) = range L := by
    apply filter_true_of_mem
    intro j hj
    exact (mul_le_of_le_one_right (by linarith) ((mesh_abs hj).trans (by norm_num))).trans hm
  have hh := band_sum hy hl hb hc hu m
  rw [he] at hh
  rwa [← mul_sum,one_div,inv_mul_eq_div,div_le_iff₀ (by linarith : 0 < (L:ℝ))]

def heightConst (z : ℂ) := (‖z‖+1)/Real.sqrt z.im

lemma height_bound {z : ℂ} (hz : 0 < z.im) {Y : ℝ} (hy : 1 ≤ Y)
    {q r : ℕ} (hr : 0 < r) (t : ℝ) :
    Real.sqrt Y * cost q r ((z/(Y:ℂ)+t)/r) ≤
      (Real.sqrt Y + q*heightConst z)*(1+Y*|t|) := by
  have hp : 0 < Y := by linarith
  have hp' := Real.sqrt_pos.mpr hp
  have hs := Real.sqrt_pos.mpr hz
  let v := z/(Y:ℂ) + t
  have hv : v.im = z.im/Y := by simp [v,Complex.div_ofReal_im]
  have hn : Y*‖v‖ ≤ (‖z‖+1)*(1+Y*|t|) := by
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp.le).trans ?_
    rw [norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hp,mul_add,mul_div_cancel₀ _ hp.ne']
    nlinarith only [mul_nonneg (norm_nonneg z) (mul_nonneg hp.le (abs_nonneg t))]
  have he : 1/(cuspZero q r 0 (v/r)).im = ‖v‖^2 * (q:ℝ)^2 * Y / z.im := by
    rw [cuspZero_eq,mul_div_cancel₀ _ (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'),
      inverted_im,hv,Complex.normSq_eq_norm_sq]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  change Real.sqrt Y * (1 + Real.sqrt (1/(cuspZero q r 0 (v/r)).im)) ≤ _
  rw [he,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  unfold heightConst
  calc
    _ = Real.sqrt Y + (q:ℝ)*(Y*‖v‖)/Real.sqrt z.im := by
      rw [show Real.sqrt Y*(1+‖v‖*q*Real.sqrt Y/Real.sqrt z.im) =
        Real.sqrt Y + (q:ℝ)*((Real.sqrt Y)^2*‖v‖)/Real.sqrt z.im by ring,
        Real.sq_sqrt hp.le]
    _ ≤ Real.sqrt Y*(1+Y*|t|) + (q:ℝ)*((‖z‖+1)*(1+Y*|t|))/Real.sqrt z.im := by
      apply add_le_add
      · exact le_mul_of_one_le_right hp'.le (by simp; positivity)
      · gcongr
    _ = _ := by ring

end MaassReduction.Harcos.KernelAux
end

