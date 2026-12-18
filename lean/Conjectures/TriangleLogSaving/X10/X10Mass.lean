import Conjectures.TriangleLogSaving.X10.X10Kern

namespace X10
namespace Upper
open Finset Polynomial

noncomputable def drop (b z : ℝ) := 1/(z+b) - 1/(z+1+b)

lemma drop_id {b z : ℝ} (hb : 1 ≤ b) (hz : 0 ≤ z) :
    drop b z = 1/((z+b)*(z+1+b)) := by
  have hb' : 0 < b := by linarith only [hb]
  unfold drop
  field_simp
  ring

lemma drop_bd {b z v : ℝ} (hb : 1 ≤ b) (hz : 0 ≤ z) (hv : v ≤ 1)
    (ht : z^4 * v ≤ b^4) :
    z * v ≤ 8*b^3 * drop b z := by
  rw [drop_id hb hz, ← mul_div_assoc,mul_one]
  have hb' : 0 < b := by linarith only [hb]
  apply (le_div_iff₀ (by positivity)).mpr
  rcases le_total z b with h | h
  · have hzv : z*v ≤ b := (mul_le_of_le_one_right hz hv).trans h
    calc
      _ ≤ b*((2*b)*(3*b)) := by
        apply mul_le_mul hzv _ (by positivity) hb'.le
        gcongr <;> linarith only [h,hb]
      _ = 6*b^3 := by ring
      _ ≤ _ := by gcongr; norm_num
  · have hz' : 0 < z := hb'.trans_le h
    have hzv : z*v ≤ b^3/z^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      apply le_of_mul_le_mul_left _ hz'
      calc
        _ = z^4*v := by ring
        _ ≤ b^4 := ht
        _ = b*b^3 := by ring
        _ ≤ z*b^3 := by gcongr
    calc
      _ ≤ (b^3/z^2)*((2*z)*(3*z)) := by
        apply mul_le_mul hzv _ (by positivity) (by positivity)
        gcongr <;> linarith only [h,hb]
      _ = 6*b^3 := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num

lemma sum_drop (M : ℕ) {b : ℝ} (hb : 1 ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ range M, drop b ((i:ℝ)+x)) ≤ 1/b := by
  let f : ℕ → ℝ := fun i => 1/((i:ℝ)+x+b)
  have hb' : 0 < b := by linarith only [hb]
  have he : ∀ i : ℕ, drop b ((i:ℝ)+x) = f i - f (i+1) := by
    intro i
    simp only [drop,f,Nat.cast_add,Nat.cast_one]
    ring
  simp_rw [he]
  rw [sum_range_sub']
  apply le_trans (sub_le_self _ (show 0 ≤ f M by unfold f; positivity))
  unfold f
  rw [Nat.cast_zero,zero_add]
  exact one_div_le_one_div_of_le hb' (le_add_of_nonneg_left hx)

lemma sum_drop_two (M : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    (∑ i ∈ range (2*M), drop b |(i:ℝ)-M|) ≤ 1/b + 1/b := by
  rw [two_mul,sum_range_add,← sum_range_reflect (fun i : ℕ => drop b |(i:ℝ)-M|)]
  apply add_le_add
  · apply le_trans _ (sum_drop M hb 1 zero_le_one)
    refine le_of_eq (sum_congr rfl fun i hi => ?_)
    have h := mem_range.mp hi
    have he : ((M-1-i:ℕ):ℝ) + 1 + i = M := by exact_mod_cast (by omega :
      M-1-i + 1 + i = M)
    rw [abs_of_nonpos (by linarith only [he,Nat.cast_nonneg (α:=ℝ) i] :
      ((M-1-i:ℕ):ℝ) - M ≤ 0)]
    congr 1
    linarith only [he]
  · apply le_trans _ (sum_drop M hb 0 le_rfl)
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [Nat.cast_add,add_sub_cancel_left,abs_of_nonneg (Nat.cast_nonneg _),add_zero]

lemma ker_est_nat (a M b : ℕ) (hb : 0 < b) (hM : M = 2^a * b)
    (i : ℕ) (hi : i ∈ range (2*M)) :
    (kern a M).eval (i:ℝ) ≤ 1 ∧
    (|(i:ℝ)-M| ≤ (b:ℝ)/2 → 1/4 ≤ (kern a M).eval (i:ℝ)) ∧
    |(i:ℝ)-M|^4 * (kern a M).eval (i:ℝ) ≤ (b:ℝ)^4 := by
  refine ker_est a M b hb hM i ?_
  have h : (i:ℝ) < 2*M := by exact_mod_cast mem_range.mp hi
  apply abs_le.mpr
  constructor <;> linarith only [h,Nat.cast_nonneg (α:=ℝ) i]

lemma width (a M b : ℕ) (hb : 0 < b) (hM : M = 2^a * b) :
    (∑ i ∈ range (2*M), |(i:ℝ)-M| * (kern a M).eval (i:ℝ)) ≤ 16*(b:ℝ)^2 := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  calc
    _ ≤ ∑ i ∈ range (2*M), 8*(b:ℝ)^3 * drop b |(i:ℝ)-M| := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h,_,h'⟩ := ker_est_nat a M b hb hM i hi
      exact drop_bd hb' (abs_nonneg _) h h'
    _ = 8*(b:ℝ)^3 * ∑ i ∈ range (2*M), drop b |(i:ℝ)-M| := by rw [mul_sum]
    _ ≤ 8*(b:ℝ)^3 * (1/b + 1/b) :=
      mul_le_mul_of_nonneg_left (sum_drop_two M hb') (by positivity)
    _ = _ := by field_simp; ring

lemma weight (a M b : ℕ) (hb : 0 < b) (hM : M = 2^a * b) :
    (b:ℝ)/8 ≤ ∑ i ∈ range (2*M), (kern a M).eval (i:ℝ) := by
  have hMb : b ≤ M := by rw [hM]; exact Nat.le_mul_of_pos_left _ (by positivity)
  let I := Icc (M-b/2) M
  have hs : I ⊆ range (2*M) := by
    intro i hi
    have := (mem_Icc.mp hi).2
    exact mem_range.mpr (by omega)
  have hc : b ≤ 2 * I.card := by
    simp only [I,Nat.card_Icc]
    omega
  have hr : (b:ℝ) ≤ 2 * I.card := by exact_mod_cast hc
  calc
    _ ≤ ∑ _i ∈ I, (1:ℝ)/4 := by
      rw [sum_const,nsmul_eq_mul]
      linarith only [hr]
    _ ≤ ∑ i ∈ I, (kern a M).eval (i:ℝ) := by
      refine sum_le_sum fun i hi => (ker_est_nat a M b hb hM i (hs hi)).2.1 ?_
      have h := mem_Icc.mp hi
      have hl : 2*(M:ℝ) ≤ 2*i+b := by exact_mod_cast (by omega : 2*M ≤ 2*i+b)
      have hu : (i:ℝ) ≤ M := by exact_mod_cast h.2
      apply abs_le.mpr
      constructor <;> linarith only [hl,hu,Nat.cast_nonneg (α:=ℝ) b]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => kern_nn _ _ _)

end Upper
end X10
