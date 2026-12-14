import Mathlib

theorem Conjectures.TwinPrimes.ConvexFilterWholeRowDeletion : (by
  classical
  exact
    ∀ (n : ℕ) (m : Fin n → ℕ) (x w : (i : Fin n) → Fin (m i) → ℝ) (A t : ℝ),
    0 < t → (∀ i, 0 < m i) → (∀ i q, 0 < w i q ∧ 0 ≤ x i q ∧ x i q ≤ A) →
    let F := fun v : ℝ => if v ≤ t then v else 2*t-t^2/v
    let W := fun i => ∑ q, w i q
    let y := fun i => (∑ q, w i q * x i q)/W i
    let e := fun i => sSup (Set.range (w i))
    let J := ∑ i, ∑ q, w i q * x i q * F (y i-w i q*x i q/W i)
    let U := ∑ i, W i * (y i * F (y i))
    0 ≤ U-J ∧ U-J ≤ A^2*(∑ i, e i) ∧
    2*t*(∑ i, ∑ q, w i q*x i q)-t^2*(∑ i, W i) ≤ U ∧ U ≤ ∑ i, ∑ q, w i q*(x i q * F (x i q))) := by
  classical
  intro n m x w A t ht hm h F W y e J U
  have cancelDiv (a : ℝ) {b : ℝ} (hb : b ≠ 0) : b * (a / b) = a := by
    field_simp
  have high (v : ℝ) (hv : t ≤ v) : F v = 2*t-t^2/v := by
    change (if v ≤ t then v else 2*t-t^2/v) = _
    split
    · have : v = t := by linarith
      subst v
      field_simp
      ring
    · rfl
  have low (v : ℝ) (hv : v ≤ t) : F v = v := by simp [F, hv]
  have upperDiff (a b : ℝ) (ha : t ≤ a) (hab : a ≤ b) :
      0 ≤ F b - F a ∧ F b - F a ≤ b-a := by
    have pa := ht.trans_le ha
    have pb := pa.trans_le hab
    have heq : F b - F a = (b-a)*(t^2/(b*a)) := by
      rw [high b (ha.trans hab), high a ha]
      field_simp
      ring
    rw [heq]
    have hd : t^2/(b*a) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < b*a), one_mul, pow_two]
      exact mul_le_mul (ha.trans hab) ha ht.le pb.le
    exact ⟨mul_nonneg (sub_nonneg.mpr hab) (by positivity),
      mul_le_of_le_one_right (sub_nonneg.mpr hab) hd⟩
  have diff (a b : ℝ) (hab : a ≤ b) :
      0 ≤ F b - F a ∧ F b - F a ≤ b-a := by
    rcases le_total t a with ha | ha
    · exact upperDiff a b ha hab
    rcases le_total b t with hb | hb
    · rw [low b hb, low a ha]
      exact ⟨sub_nonneg.mpr hab, le_rfl⟩
    obtain ⟨h₁,h₂⟩ := upperDiff t b le_rfl hb
    rw [low t le_rfl] at h₁ h₂
    rw [low a ha]
    constructor <;> linarith
  have line (s v : ℝ) (hs : s ≤ t) : v*(2*s)-s^2 ≤ v*F v := by
    rcases le_total v t with hv | hv
    · rw [low v hv]
      nlinarith [sq_nonneg (v-s)]
    have pv := ht.trans_le hv
    rw [high v hv, mul_sub, cancelDiv _ pv.ne']
    nlinarith [sq_nonneg (t-s), mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hs)]
  have wp (i : Fin n) : 0 < W i := by
    change 0 < ∑ q, w i q
    exact Finset.sum_pos (fun q _ => (h i q).1)
      ⟨⟨0, hm i⟩, Finset.mem_univ _⟩
  have mean (i : Fin n) : W i * y i = ∑ q, w i q*x i q :=
    cancelDiv _ (wp i).ne'
  have err (i : Fin n) :
      0 ≤ W i * (y i * F (y i)) -
        (∑ q, w i q*x i q*F (y i-w i q*x i q/W i)) ∧
      W i * (y i * F (y i)) -
        (∑ q, w i q*x i q*F (y i-w i q*x i q/W i)) ≤ A^2*e i := by
    rw [← mul_assoc, mean, Finset.sum_mul, ← Finset.sum_sub_distrib]
    have point (q : Fin (m i)) :
        0 ≤ w i q*x i q*F (y i) - w i q*x i q*F (y i-w i q*x i q/W i) ∧
        w i q*x i q*F (y i) - w i q*x i q*F (y i-w i q*x i q/W i) ≤
          w i q*(A^2*e i/W i) := by
      obtain ⟨hw,hx,hA⟩ := h i q
      have hwx := mul_nonneg hw.le hx
      have he : w i q ≤ e i :=
        le_csSup (Set.finite_range (w i)).bddAbove (Set.mem_range_self q)
      obtain ⟨hl,hu⟩ := diff (y i-w i q*x i q/W i) (y i)
        (sub_le_self _ (div_nonneg hwx (wp i).le))
      rw [sub_sub_cancel] at hu
      rw [← mul_sub]
      refine ⟨mul_nonneg hwx hl, ?_⟩
      calc
        _ ≤ w i q*x i q*(w i q*x i q/W i) := mul_le_mul_of_nonneg_left hu hwx
        _ = w i q*(x i q^2*w i q/W i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul (pow_le_pow_left₀ hx hA 2) he hw.le (sq_nonneg _)) (wp i).le) hw.le
    constructor
    · exact Finset.sum_nonneg fun q _ => (point q).1
    · apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun q _ => (point q).2)
      rw [← Finset.sum_mul]
      exact (cancelDiv _ (wp i).ne').le
  have bound (i : Fin n) :
      W i*(y i*F (y i)) ≤ ∑ q, w i q*(x i q*F (x i q)) := by
    obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, s ≤ t ∧ y i*F (y i) = y i*(2*s)-s^2 := by
      rcases le_total (y i) t with hy | hy
      · refine ⟨y i, hy, ?_⟩
        rw [low _ hy]
        ring
      · refine ⟨t, le_rfl, ?_⟩
        rw [high _ hy, mul_sub, cancelDiv _ (ht.trans_le hy).ne']
    rw [hs', mul_sub, ← mul_assoc, mean, Finset.sum_mul]
    change _ - (∑ q, w i q)*s^2 ≤ _
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro q _
    rw [mul_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (line s _ hs) (h i q).1.le
  unfold U J
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine ⟨Finset.sum_nonneg (fun i _ => (err i).1),
    Finset.sum_le_sum (fun i _ => (err i).2), ?_,
    Finset.sum_le_sum (fun i _ => bound i)⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mean i]
  convert mul_le_mul_of_nonneg_left (line t (y i) le_rfl) (wp i).le using 1
  ring
