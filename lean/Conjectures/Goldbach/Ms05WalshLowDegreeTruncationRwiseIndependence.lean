import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace Ms05WalshAux

open scoped BigOperators
open Finset

private def W_char {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  S.prod (fun i => if x i then (-1 : ℝ) else 1)

private lemma abs_W_char {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) :
    |W_char S x| = 1 := by
  unfold W_char
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul, ih, mul_one]
    cases x i <;> norm_num

private lemma W_char_sq {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool) :
    W_char S x * W_char S x = 1 := by
  unfold W_char
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> norm_num

private lemma W_char_mul {m : ℕ} (S T : Finset (Fin m)) (x : Fin m → Bool) :
    W_char S x * W_char T x = W_char (symmDiff S T) x := by
  have hS : W_char S x = W_char (S \ T) x * W_char (S ∩ T) x := by
    unfold W_char
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT : W_char T x = W_char (T \ S) x * W_char (S ∩ T) x := by
    unfold W_char
    rw [Finset.inter_comm S T, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  have hdisj : Disjoint (S \ T) (T \ S) :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hSD : W_char (symmDiff S T) x = W_char (S \ T) x * W_char (T \ S) x := by
    unfold W_char
    rw [symmDiff_def, Finset.prod_union hdisj]
  rw [hS, hT, hSD]
  calc
    W_char (S \ T) x * W_char (S ∩ T) x * (W_char (T \ S) x * W_char (S ∩ T) x)
        = (W_char (S \ T) x * W_char (T \ S) x) * (W_char (S ∩ T) x * W_char (S ∩ T) x) := by ring
    _ = W_char (S \ T) x * W_char (T \ S) x := by rw [W_char_sq, mul_one]

private lemma zpow_two_cancel (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n = 1 := by
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

private lemma sum_W_char {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ : Finset (Fin m → Bool)).sum (fun x => W_char S x) =
      if S = ∅ then (2 : ℝ) ^ m else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [W_char, Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
    norm_cast
  · simp only [hS, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin m → Bool) ≃ (Fin m → Bool) :=
      { toFun := fun x => Function.update x i₀ (!x i₀)
        invFun := fun x => Function.update x i₀ (!x i₀)
        left_inv := fun x => by
          ext i
          by_cases h : i = i₀
          · subst h; simp
          · simp [h]
        right_inv := fun x => by
          ext i
          by_cases h : i = i₀
          · subst h; simp
          · simp [h] }
    have hflip_neg : ∀ x : Fin m → Bool, W_char S (flip x) = -W_char S x := by
      intro x
      unfold W_char
      rw [← Finset.mul_prod_erase S _ hi₀, ← Finset.mul_prod_erase S _ hi₀]
      have hrest : (S.erase i₀).prod (fun i => if flip x i then (-1 : ℝ) else 1) =
          (S.erase i₀).prod (fun i => if x i then (-1 : ℝ) else 1) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        change (if Function.update x i₀ (!x i₀) i then (-1 : ℝ) else 1) = _
        rw [Function.update_of_ne hne]
      rw [hrest]
      have h0 : (if flip x i₀ then (-1 : ℝ) else 1) = -(if x i₀ then (-1 : ℝ) else 1) := by
        change (if Function.update x i₀ (!x i₀) i₀ then (-1 : ℝ) else 1) = _
        rw [Function.update_self]
        cases x i₀ <;> norm_num
      rw [h0, neg_mul]
    have hsum_eq : (∑ x : Fin m → Bool, W_char S x) = ∑ x : Fin m → Bool, W_char S (flip x) :=
      (Fintype.sum_equiv flip _ _ (fun _ => rfl)).symm
    have hsum_neg : (∑ x : Fin m → Bool, W_char S (flip x)) = -(∑ x : Fin m → Bool, W_char S x) := by
      simp_rw [hflip_neg, Finset.sum_neg_distrib]
    linarith

private lemma avg_W_char_mul {m : ℕ} (S T : Finset (Fin m)) :
    (2 : ℝ) ^ (-(m : ℤ)) * (Finset.univ : Finset (Fin m → Bool)).sum (fun x => W_char S x * W_char T x) =
      if S = T then 1 else 0 := by
  simp_rw [W_char_mul]
  rw [sum_W_char]
  by_cases hST : S = T
  · subst hST
    have hE : symmDiff S S = ∅ := by simp
    rw [hE]
    simp only [↓reduceIte]
    exact zpow_two_cancel m
  · have hne : symmDiff S T ≠ ∅ := by
      intro hE
      rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at hE
      exact hST hE
    simp only [hne, hST, ↓reduceIte, mul_zero]

private lemma indicator_eq_walsh {m : ℕ} (J : Finset (Fin m)) (pat x : Fin m → Bool) :
    (if ∀ i ∈ J, x i = pat i then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (-(J.card : ℤ)) * J.powerset.sum (fun T => W_char T pat * W_char T x) := by
  have hprod : J.powerset.sum (fun T => W_char T pat * W_char T x) =
      J.prod (fun i => 1 + (if pat i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro T _
    unfold W_char
    rw [Finset.prod_mul_distrib]
  rw [hprod]
  split_ifs with h
  · have hall2 : J.prod (fun i => 1 + (if pat i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) =
        (2 : ℝ) ^ J.card := by
      calc
        J.prod (fun i => 1 + (if pat i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1))
            = J.prod (fun _ => (2 : ℝ)) := by
              apply Finset.prod_congr rfl
              intro i hi
              rw [h i hi]
              cases pat i <;> norm_num
        _ = (2 : ℝ) ^ J.card := Finset.prod_const (2 : ℝ)
    rw [hall2, zpow_two_cancel]
  · push Not at h
    rcases h with ⟨i₀, hi₀, hne⟩
    have hzero : J.prod (fun i => 1 + (if pat i then (-1 : ℝ) else 1) * (if x i then (-1 : ℝ) else 1)) = 0 := by
      apply Finset.prod_eq_zero hi₀
      cases hx : x i₀ <;> cases hp : pat i₀
      · rw [hx, hp] at hne; exact False.elim (hne rfl)
      · norm_num
      · norm_num
      · rw [hx, hp] at hne; exact False.elim (hne rfl)
    rw [hzero, mul_zero]

private lemma main_standard (m r : ℕ) (f : (Fin m → Bool) → ℝ)
    (hf0 : ∀ x : Fin m → Bool, 0 ≤ f x)
    (hf1 : ((2 : ℝ) ^ (-(m : ℤ))) * ((Finset.univ : Finset (Fin m → Bool)).sum f) = 1) :
    let f_hat : Finset (Fin m) → ℝ := fun S =>
      ((2 : ℝ) ^ (-(m : ℤ))) *
        ((Finset.univ : Finset (Fin m → Bool)).sum (fun x => f x * W_char S x))
    let lowS : Finset (Finset (Fin m)) :=
      (Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)
    let H_r : (Fin m → Bool) → ℝ := fun x =>
      lowS.sum (fun S => f_hat S * W_char S x)
    let h0 : ℝ := lowS.sum (fun S => |f_hat S|)
    let f_ind : (Fin m → Bool) → ℝ := fun x => (f x - H_r x + h0) / (1 + h0)
    (∀ x : Fin m → Bool, 0 ≤ f_ind x) ∧
    (((2 : ℝ) ^ (-(m : ℤ))) * ((Finset.univ : Finset (Fin m → Bool)).sum f_ind) = 1) ∧
    (((2 : ℝ) ^ (-(m : ℤ))) *
      ((Finset.univ : Finset (Fin m → Bool)).sum (fun x => |f x - f_ind x|)) ≤ 2 * h0) ∧
    (∀ (J : Finset (Fin m)) (pat : Fin m → Bool),
      J.card ≤ r →
      ((2 : ℝ) ^ (-(m : ℤ))) *
        (((Finset.univ : Finset (Fin m → Bool)).filter
          (fun x => ∀ i ∈ J, x i = pat i)).sum f_ind) =
        (2 : ℝ) ^ (-(J.card : ℤ))) := by
  intro f_hat lowS H_r h0 f_ind
  have h0_nn : 0 ≤ h0 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h1h0_pos : 0 < 1 + h0 := by linarith
  have hHr_le : ∀ x : Fin m → Bool, H_r x ≤ h0 := by
    intro x
    apply Finset.sum_le_sum
    intro S _
    calc
      f_hat S * W_char S x ≤ |f_hat S * W_char S x| := le_abs_self _
      _ = |f_hat S| * |W_char S x| := abs_mul _ _
      _ = |f_hat S| := by rw [abs_W_char, mul_one]
  have hpart1 : ∀ x : Fin m → Bool, 0 ≤ f_ind x := by
    intro x
    exact div_nonneg (by linarith [hf0 x, hHr_le x]) h1h0_pos.le
  have hsum_Hr : (Finset.univ : Finset (Fin m → Bool)).sum H_r = 0 := by
    dsimp only [H_r]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro S hS
    rw [← Finset.mul_sum]
    have hSne : S ≠ ∅ := by
      intro hE
      have hcard := (Finset.mem_filter.mp hS).2.1
      rw [hE, Finset.card_empty] at hcard
      omega
    rw [sum_W_char]
    simp only [hSne, ↓reduceIte, mul_zero]
  have hcard_univ : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
    simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin]
    norm_cast
  have hpart2 : (2 : ℝ) ^ (-(m : ℤ)) * (Finset.univ : Finset (Fin m → Bool)).sum f_ind = 1 := by
    have hsum : (Finset.univ : Finset (Fin m → Bool)).sum f_ind =
        ((Finset.univ : Finset (Fin m → Bool)).sum f -
          (Finset.univ : Finset (Fin m → Bool)).sum H_r +
          (Finset.univ : Finset (Fin m → Bool)).sum (fun _ => h0)) / (1 + h0) := by
      dsimp only [f_ind]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum, hsum_Hr, sub_zero, Finset.sum_const, nsmul_eq_mul, hcard_univ, ← mul_div_assoc,
      mul_add, hf1, ← mul_assoc, zpow_two_cancel, one_mul, div_self h1h0_pos.ne']
  have hpart3 : (2 : ℝ) ^ (-(m : ℤ)) *
      (Finset.univ : Finset (Fin m → Bool)).sum (fun x => |f x - f_ind x|) ≤ 2 * h0 := by
    have hpt : ∀ x : Fin m → Bool, |f x - f_ind x| ≤ (h0 * f x + (h0 - H_r x)) / (1 + h0) := by
      intro x
      have heq : f x - f_ind x = (h0 * f x - (h0 - H_r x)) / (1 + h0) := by
        dsimp only [f_ind]
        field_simp [h1h0_pos.ne']
        ring
      rw [heq, abs_div, abs_of_pos h1h0_pos]
      apply div_le_div_of_nonneg_right _ h1h0_pos.le
      calc
        |h0 * f x - (h0 - H_r x)| ≤ |h0 * f x| + |h0 - H_r x| := abs_sub _ _
        _ = h0 * f x + (h0 - H_r x) := by
          rw [abs_of_nonneg (mul_nonneg h0_nn (hf0 x)), abs_of_nonneg (by linarith [hHr_le x])]
    have havg : (2 : ℝ) ^ (-(m : ℤ)) *
        (Finset.univ : Finset (Fin m → Bool)).sum (fun x => |f x - f_ind x|) ≤
        (2 : ℝ) ^ (-(m : ℤ)) *
        (Finset.univ : Finset (Fin m → Bool)).sum (fun x => (h0 * f x + (h0 - H_r x)) / (1 + h0)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => hpt x)) (by positivity)
    have hrhs : (2 : ℝ) ^ (-(m : ℤ)) *
        (Finset.univ : Finset (Fin m → Bool)).sum (fun x => (h0 * f x + (h0 - H_r x)) / (1 + h0)) =
        2 * h0 / (1 + h0) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsum_Hr, sub_zero, Finset.sum_const, nsmul_eq_mul, hcard_univ, ← mul_div_assoc, mul_add,
        mul_left_comm ((2 : ℝ) ^ (-(m : ℤ))) h0, hf1, mul_one, ← mul_assoc,
        zpow_two_cancel, one_mul]
      ring
    have hle : 2 * h0 / (1 + h0) ≤ 2 * h0 := by
      rw [div_le_iff₀ h1h0_pos]
      nlinarith
    linarith
  have hpart4 : ∀ (J : Finset (Fin m)) (pat : Fin m → Bool),
      J.card ≤ r →
      (2 : ℝ) ^ (-(m : ℤ)) *
        (((Finset.univ : Finset (Fin m → Bool)).filter (fun x => ∀ i ∈ J, x i = pat i)).sum f_ind) =
        (2 : ℝ) ^ (-(J.card : ℤ)) := by
    intro J pat hJr
    have hfilt : ((Finset.univ : Finset (Fin m → Bool)).filter (fun x => ∀ i ∈ J, x i = pat i)).sum f_ind =
        (Finset.univ : Finset (Fin m → Bool)).sum (fun x => (if ∀ i ∈ J, x i = pat i then (1 : ℝ) else 0) * f_ind x) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    rw [hfilt]
    simp_rw [indicator_eq_walsh J pat]
    have hswap : (2 : ℝ) ^ (-(m : ℤ)) *
        (Finset.univ : Finset (Fin m → Bool)).sum (fun x =>
          ((2 : ℝ) ^ (-(J.card : ℤ)) * J.powerset.sum (fun T => W_char T pat * W_char T x)) * f_ind x) =
        (2 : ℝ) ^ (-(J.card : ℤ)) * J.powerset.sum (fun T =>
          W_char T pat * ((2 : ℝ) ^ (-(m : ℤ)) *
            (Finset.univ : Finset (Fin m → Bool)).sum (fun x => f_ind x * W_char T x))) := by
      have h1 : ∀ x : Fin m → Bool,
          ((2 : ℝ) ^ (-(J.card : ℤ)) * J.powerset.sum (fun T => W_char T pat * W_char T x)) * f_ind x =
          (2 : ℝ) ^ (-(J.card : ℤ)) * J.powerset.sum (fun T => W_char T pat * (f_ind x * W_char T x)) := by
        intro x
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro T _
        ring
      simp_rw [h1]
      rw [← Finset.mul_sum, mul_left_comm, Finset.sum_comm, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.mul_sum, mul_left_comm]
    rw [hswap]
    have hcoeff : ∀ T ∈ J.powerset,
        W_char T pat * ((2 : ℝ) ^ (-(m : ℤ)) *
          (Finset.univ : Finset (Fin m → Bool)).sum (fun x => f_ind x * W_char T x)) =
        if T = ∅ then 1 else 0 := by
      intro T hT
      by_cases hTe : T = ∅
      · subst hTe
        have hW0 : ∀ x : Fin m → Bool, W_char ∅ x = 1 := fun _ => Finset.prod_empty
        simp_rw [hW0, mul_one, one_mul]
        simpa using hpart2
      · simp only [hTe, ↓reduceIte]
        have hTlow : T ∈ lowS := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ T, ?_, ?_⟩
          · exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hTe)
          · exact le_trans (Finset.card_le_card (Finset.mem_powerset.mp hT)) hJr
        have hsum_ind : (2 : ℝ) ^ (-(m : ℤ)) *
            (Finset.univ : Finset (Fin m → Bool)).sum (fun x => f_ind x * W_char T x) = 0 := by
          have hexp : ∀ x : Fin m → Bool,
              f_ind x * W_char T x =
                (f x * W_char T x - H_r x * W_char T x + h0 * W_char T x) / (1 + h0) := by
            intro x
            dsimp only [f_ind]
            ring
          simp_rw [hexp]
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← mul_div_assoc,
            mul_add, mul_sub]
          have hterm1 : (2 : ℝ) ^ (-(m : ℤ)) *
              (Finset.univ : Finset (Fin m → Bool)).sum (fun x => f x * W_char T x) = f_hat T := rfl
          have hterm2 : (2 : ℝ) ^ (-(m : ℤ)) *
              (Finset.univ : Finset (Fin m → Bool)).sum (fun x => H_r x * W_char T x) = f_hat T := by
            dsimp only [H_r]
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm, Finset.mul_sum]
            have hSterm : ∀ S ∈ lowS,
                (2 : ℝ) ^ (-(m : ℤ)) *
                  (Finset.univ : Finset (Fin m → Bool)).sum (fun x => f_hat S * W_char S x * W_char T x) =
                if S = T then f_hat S else 0 := by
              intro S _
              have hpull : (Finset.univ : Finset (Fin m → Bool)).sum (fun x => f_hat S * W_char S x * W_char T x) =
                  f_hat S * (Finset.univ : Finset (Fin m → Bool)).sum (fun x => W_char S x * W_char T x) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro x _
                ring
              rw [hpull, mul_left_comm, avg_W_char_mul]
              split_ifs <;> ring
            rw [Finset.sum_congr rfl hSterm]
            simp [hTlow]
          have hterm3 : (2 : ℝ) ^ (-(m : ℤ)) *
              (Finset.univ : Finset (Fin m → Bool)).sum (fun x => h0 * W_char T x) = 0 := by
            rw [← Finset.mul_sum, sum_W_char]
            simp only [hTe, ↓reduceIte, mul_zero]
          rw [hterm1, hterm2, hterm3]
          simp
        rw [hsum_ind, mul_zero]
    rw [Finset.sum_congr rfl hcoeff]
    simp
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

private lemma univ_eq_univ {α : Type*} (i₁ i₂ : Fintype α) :
    @Finset.univ α i₁ = @Finset.univ α i₂ :=
  Finset.ext fun _ => by simp

private lemma filter_eq_filter {α : Type*} (s₁ s₂ : Finset α) (hs : s₁ = s₂)
    (p : α → Prop) (d₁ d₂ : DecidablePred p) :
    @Finset.filter α p d₁ s₁ = @Finset.filter α p d₂ s₂ := by
  subst hs
  ext a
  simp

private lemma W_eq {m : ℕ} (S : Finset (Fin m)) (x : Fin m → Bool)
    (d : ∀ i, Decidable (x i = true)) :
    S.prod (fun i => @ite ℝ (x i = true) (d i) (-1) 1) = W_char S x := by
  unfold W_char
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : x i = true <;> simp [h]

end Ms05WalshAux

theorem Conjectures.Goldbach.Ms05WalshLowDegreeTruncationRwiseIndependence : (letI := Classical.propDecidable;
∀ (m r : ℕ) (f : (Fin m → Bool) → ℝ),
  1 ≤ m → 1 ≤ r → r ≤ m →
  (∀ x : Fin m → Bool, 0 ≤ f x) →
  ((2 : ℝ) ^ (- (m : ℤ))) * ((Finset.univ : Finset (Fin m → Bool)).sum f) = 1 →
  let W_char : Finset (Fin m) → (Fin m → Bool) → ℝ := fun S x =>
    S.prod (fun i => if x i then (-1 : ℝ) else 1)
  let f_hat : Finset (Fin m) → ℝ := fun S =>
    ((2 : ℝ) ^ (- (m : ℤ))) *
      ((Finset.univ : Finset (Fin m → Bool)).sum (fun x => f x * W_char S x))
  let lowS : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)
  let H_r : (Fin m → Bool) → ℝ := fun x =>
    lowS.sum (fun S => f_hat S * W_char S x)
  let h0 : ℝ := lowS.sum (fun S => |f_hat S|)
  let f_ind : (Fin m → Bool) → ℝ := fun x => (f x - H_r x + h0) / (1 + h0)
  (∀ x : Fin m → Bool, 0 ≤ f_ind x) ∧
  (((2 : ℝ) ^ (- (m : ℤ))) * ((Finset.univ : Finset (Fin m → Bool)).sum f_ind) = 1) ∧
  (((2 : ℝ) ^ (- (m : ℤ))) *
    ((Finset.univ : Finset (Fin m → Bool)).sum (fun x => |f x - f_ind x|)) ≤ 2 * h0) ∧
  (∀ (J : Finset (Fin m)) (pat : Fin m → Bool),
    J.card ≤ r →
    ((2 : ℝ) ^ (- (m : ℤ))) *
      (((Finset.univ : Finset (Fin m → Bool)).filter
        (fun x => ∀ i ∈ J, x i = pat i)).sum f_ind) =
      (2 : ℝ) ^ (- (J.card : ℤ)))) := by
  intro m r f _hm _hr _hrm hf0 hf1 W f_hat lowS H_r h0 f_ind
  have hU : @Finset.univ (Fin m → Bool)
      (@Pi.instFintype (Fin m) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b))
        (Fin.fintype m) (fun _ => Bool.fintype)) =
      (Finset.univ : Finset (Fin m → Bool)) :=
    Ms05WalshAux.univ_eq_univ _ _
  have hU2 : @Finset.univ (Finset (Fin m)) _ = (Finset.univ : Finset (Finset (Fin m))) :=
    Ms05WalshAux.univ_eq_univ _ _
  have hf1' : ((2 : ℝ) ^ (-(m : ℤ))) * ((Finset.univ : Finset (Fin m → Bool)).sum f) = 1 := by
    rw [← hU]
    exact hf1
  have hW : ∀ S x, W S x = Ms05WalshAux.W_char S x := fun S x => Ms05WalshAux.W_eq S x _
  have hfhat : ∀ S, f_hat S = ((2 : ℝ) ^ (-(m : ℤ))) *
      ((Finset.univ : Finset (Fin m → Bool)).sum (fun x => f x * Ms05WalshAux.W_char S x)) := by
    intro S
    dsimp only [f_hat]
    rw [hU]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [hW]
  have hlowS : lowS = (Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r) :=
    Ms05WalshAux.filter_eq_filter _ _ hU2 _ _ _
  have hHr : ∀ x, H_r x = ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
      (fun S => (((2 : ℝ) ^ (-(m : ℤ))) *
        ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))) *
        Ms05WalshAux.W_char S x) := by
    intro x
    dsimp only [H_r]
    rw [hlowS]
    exact Finset.sum_congr rfl fun S _ => by rw [hfhat, hW]
  have hh0 : h0 = ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
      (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
        ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|) := by
    dsimp only [h0]
    rw [hlowS]
    exact Finset.sum_congr rfl fun S _ => by rw [hfhat]
  have hfind : ∀ x, f_ind x = (f x -
      ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
        (fun S => (((2 : ℝ) ^ (-(m : ℤ))) *
          ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))) *
          Ms05WalshAux.W_char S x) +
      ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
        (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
          ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|)) /
      (1 + ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
        (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
          ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|)) := by
    intro x
    dsimp only [f_ind]
    rw [hHr, hh0]
  obtain ⟨hp1, hp2, hp3, hp4⟩ := Ms05WalshAux.main_standard m r f hf0 hf1'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [hfind]
    exact hp1 x
  · rw [hU]
    have heq : (Finset.univ : Finset (Fin m → Bool)).sum f_ind =
        (Finset.univ : Finset (Fin m → Bool)).sum (fun x => (f x -
          ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => (((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))) *
              Ms05WalshAux.W_char S x) +
          ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|)) /
          (1 + ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|))) :=
      Finset.sum_congr rfl fun x _ => hfind x
    rw [heq]
    exact hp2
  · rw [hU, hh0]
    have heq : (Finset.univ : Finset (Fin m → Bool)).sum (fun x => |f x - f_ind x|) =
        (Finset.univ : Finset (Fin m → Bool)).sum (fun x => |f x - (f x -
          ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => (((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))) *
              Ms05WalshAux.W_char S x) +
          ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|)) /
          (1 + ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|))|) :=
      Finset.sum_congr rfl fun x _ => by rw [hfind x]
    rw [heq]
    exact hp3
  · intro J pat hJr
    have hF : @Finset.filter (Fin m → Bool) (fun x => ∀ i ∈ J, x i = pat i)
        (fun x => Classical.propDecidable _)
        (@Finset.univ (Fin m → Bool)
          (@Pi.instFintype (Fin m) (fun _ => Bool) (fun a b => Classical.propDecidable (a = b))
            (Fin.fintype m) (fun _ => Bool.fintype))) =
        (Finset.univ : Finset (Fin m → Bool)).filter (fun x => ∀ i ∈ J, x i = pat i) :=
      Ms05WalshAux.filter_eq_filter _ _ hU _ _ _
    rw [hF]
    have heq : ((Finset.univ : Finset (Fin m → Bool)).filter (fun x => ∀ i ∈ J, x i = pat i)).sum f_ind =
        ((Finset.univ : Finset (Fin m → Bool)).filter (fun x => ∀ i ∈ J, x i = pat i)).sum (fun x => (f x -
          ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => (((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))) *
              Ms05WalshAux.W_char S x) +
          ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|)) /
          (1 + ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => 1 ≤ S.card ∧ S.card ≤ r)).sum
            (fun S => |((2 : ℝ) ^ (-(m : ℤ))) *
              ((Finset.univ : Finset (Fin m → Bool)).sum (fun y => f y * Ms05WalshAux.W_char S y))|))) :=
      Finset.sum_congr rfl fun x _ => hfind x
    rw [heq]
    exact hp4 J pat hJr
