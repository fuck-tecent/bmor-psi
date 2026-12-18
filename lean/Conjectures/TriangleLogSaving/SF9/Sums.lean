import Mathlib

noncomputable section
open Finset
namespace SquareWindow

lemma recip_sq {m n : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Icc m n, 1 / (k:ℝ)^2 ≤ 2 / (m:ℝ) := by
  by_cases h : m ≤ n
  · calc
      _ ≤ ∑ k ∈ Icc m n, (-(2 / ((k+1:ℕ):ℝ)) - -(2 / (k:ℝ))) := by
        apply sum_le_sum
        intro k hk
        have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (hm.trans (mem_Icc.mp hk).1)
        have hk0 : 0 < (k:ℝ) := by linarith
        push_cast
        field_simp
        linarith
      _ ≤ _ := by
        rw [sum_Icc_sub h (fun k => -(2 / (k:ℝ)))]
        linarith [show 0 ≤ 2/((n+1:ℕ):ℝ) by positivity]
  · rw [Icc_eq_empty_of_lt (not_le.mp h), sum_empty]
    positivity

lemma recip_sq_one (n : ℕ) :
    ∑ k ∈ Icc 1 n, 1 / (k:ℝ)^2 ≤ 2 := by
  simpa using recip_sq (n := n) (m := 1) le_rfl

lemma recip_sq_tail (m n : ℕ) :
    ∑ k ∈ Ioc m n, 1 / (k:ℝ)^2 ≤ 2 / ((m:ℝ)+1) := by
  rw [show Ioc m n = Icc (m+1) n by ext; simp]
  simpa only [Nat.cast_add, Nat.cast_one] using
    recip_sq (m := m+1) (n := n) (Nat.succ_pos _)

lemma recip_sum (n : ℕ) :
    ∑ k ∈ Icc 1 n, 1 / (k:ℝ) ≤ 1 + Real.log n := by
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,one_div]
    using harmonic_le_one_add_log n

lemma split_sq_bound {t a b : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (n : ℕ) (f : ℕ → ℝ) (h1 : ∀ i ∈ Icc 1 n, f i ≤ a)
    (h2 : ∀ i ∈ Icc 1 n, f i ≤ b / (i:ℝ)^2) :
    ∑ i ∈ Icc 1 n, f i ≤ t*a + b*(2/t) := by
  let m := ⌊t⌋₊
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) (fun i => i ≤ m)]
  apply add_le_add
  · calc
      _ ≤ ∑ _i ∈ {i ∈ Icc 1 n | i ≤ m}, a :=
        sum_le_sum (fun i hi => h1 i (mem_filter.mp hi).1)
      _ ≤ ∑ _i ∈ Icc 1 m, a :=
        sum_le_sum_of_subset_of_nonneg (by
          intro i hi
          obtain ⟨hi,him⟩ := mem_filter.mp hi
          exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,him⟩) (fun _ _ _ => ha)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, Nat.card_Icc,Nat.add_sub_cancel]
        exact mul_le_mul_of_nonneg_right (Nat.floor_le ht.le) ha
  · calc
      _ ≤ ∑ i ∈ {i ∈ Icc 1 n | ¬i ≤ m}, b/(i:ℝ)^2 :=
        sum_le_sum (fun i hi => h2 i (mem_filter.mp hi).1)
      _ ≤ ∑ i ∈ Ioc m n, b/(i:ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg (by
          intro i hi
          obtain ⟨hi,him⟩ := mem_filter.mp hi
          exact mem_Ioc.mpr ⟨not_le.mp him,(mem_Icc.mp hi).2⟩) (fun _ _ _ => by positivity)
      _ = b * ∑ i ∈ Ioc m n, 1/(i:ℝ)^2 := by simp [mul_sum,div_eq_mul_inv]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hb
        exact (recip_sq_tail m n).trans
          (div_le_div_of_nonneg_left (by norm_num) ht (Nat.lt_floor_add_one t).le)

lemma min_sq_sum {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ i ∈ Icc 1 n, (min a (1/(i:ℝ)))^2 ≤ 3 * a := by
  apply (split_sq_bound (t := 1/a) (a := a^2) (b := 1) (by positivity)
    (by positivity) zero_le_one n (fun i => (min a (1/(i:ℝ)))^2) ?_ ?_).trans
  · field_simp
    linarith
  · intro i _
    gcongr
    exact min_le_left _ _
  · intro i _
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ min a (1/(i:ℝ))) (min_le_right _ _) 2).trans_eq
      (by rw [div_pow, one_pow])

lemma min_sq_sum' {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ i ∈ Icc 1 n, (min a (1/(i:ℝ)))^2 ≤ 2 := by
  apply le_trans _ (recip_sq_one n)
  apply sum_le_sum
  intro i _
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ min a (1/(i:ℝ))) (min_le_right _ _) 2).trans_eq
    (by rw [div_pow, one_pow])

lemma double_sq_sum {h : ℝ} (hh : 0 < h) (D N : ℕ) :
    ∑ g ∈ Icc 1 D, ∑ m ∈ Icc 1 N, (min (h/(g:ℝ)^2) (1/(m:ℝ)))^2 ≤
      8*Real.sqrt h := by
  have h₀ : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh
  apply (split_sq_bound h₀ (a := 2) (b := 3*h) (by norm_num)
    (by positivity) D (fun g => ∑ m ∈ Icc 1 N, (min (h/(g:ℝ)^2) (1/(m:ℝ)))^2)
    ?_ ?_).trans
  · field_simp
    nlinarith [Real.sq_sqrt hh.le]
  · intro g hg
    have hg' := (mem_Icc.mp hg).1
    exact min_sq_sum' (by positivity) N
  · intro g hg
    have hg' := (mem_Icc.mp hg).1
    rw [mul_div_assoc]
    exact min_sq_sum (by positivity) N


lemma sum_cover {α β : Type} [Nonempty β] (s : Finset α) (t : Finset β) (f : α → ℝ)
    (g : β → ℝ) (π : β → α) (hg : ∀ b ∈ t, 0 ≤ g b)
    (h : ∀ a ∈ s, ∃ b ∈ t, π b = a ∧ f a ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  classical
  choose! e he hp hc using h
  have hin : Set.InjOn e ↑s := by
    intro i hi j hj heq
    exact (hp i hi).symm.trans ((congrArg π heq).trans (hp j hj))
  calc
    _ ≤ ∑ a ∈ s, g (e a) := sum_le_sum hc
    _ = ∑ b ∈ s.image e, g b := (sum_image hin).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr he) (fun b hb _ => hg b hb)

def box (D N : ℕ) := Icc 1 D ×ˢ Icc 1 N

lemma box_iff {D N : ℕ} {p : ℕ × ℕ} :
    p ∈ box D N ↔ (1 ≤ p.1 ∧ p.1 ≤ D) ∧ (1 ≤ p.2 ∧ p.2 ≤ N) := by
  simp [box]

lemma factor_gcd {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∃ g r s : ℕ, g = d.gcd e ∧ 1 ≤ g ∧ 1 ≤ r ∧ 1 ≤ s ∧ r.Coprime s ∧
      d = g*r ∧ e = g*s := by
  have hg := Nat.gcd_pos_of_pos_left e hd
  exact ⟨d.gcd e,d/(d.gcd e),e/(d.gcd e),rfl,hg,
    Nat.div_pos (Nat.gcd_le_left e hd) hg,Nat.div_pos (Nat.gcd_le_right d he) hg,
    Nat.coprime_div_gcd_div_gcd hg,(Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm⟩

end SquareWindow
end
