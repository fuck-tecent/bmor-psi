import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part042

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open scoped Classical BigOperators

theorem exists_uniform_typeII_coefficient_recovery (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {J : Fin s → Type*} [∀ j, Fintype (J j)] (θ : ∀ j, J j → Bool → ℝ)
        (m : ∀ j, J j → ℕ) (_hm : ∀ j i, 0 < m j i) (L : ℕ) {t H X₀ X : ℝ},
      1 ≤ t → 0 ≤ H → H ≤ Real.exp t → (∀ j i, (m j i : ℝ) ≤ Real.exp t) →
      (Fintype.card ((Σ j : Fin s, J j) × Bool) : ℝ) ≤ t →
      Real.exp ((C : ℝ) * t) ≤ L → Real.exp ((C : ℝ) * t) ≤ X₀ / L →
      0 < X → X * Real.exp (-t) ≤ X₀ →
      ∀ (S : Finset (ℕ × ℕ)), S ⊆ dyadicDilationInterval L ×ˢ dyadicDilationInterval L →
      Real.exp (-t) * ((dyadicDilationInterval L).card : ℝ) ^ 2 ≤ S.card →
      (∀ d ∈ S, ∀ j i, ∃ a : ℤ,
        |((m j i : ℝ) * θ j i true) * (d.1 : ℝ) ^ (j.val + 1) +
          ((m j i : ℝ) * θ j i false) * (d.2 : ℝ) ^ (j.val + 1) - a| ≤
            H / (X₀ / L) ^ (j.val + 1)) →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((C : ℝ) * t ^ 2) ∧
        ∀ j i v, ∃ a : ℤ, |(q : ℝ) * θ j i v - a| ≤ Real.exp ((C : ℝ) * t ^ 2) / X ^ (j.val + 1) := by
  obtain ⟨c, _, hc⟩ := exists_uniform_leadingInverseBudget_exp_bound s
  let K : ℝ := 40 + 2 ^ s + (s : ℝ) + 1 +
    ∑ k ∈ Finset.range (s + 1), |interpolationCoefficientConstant k|
  obtain ⟨A, hA⟩ := exists_nat_gt (K + 18 * c + 18)
  let C := (12 + 7 * s) * A
  have hsum₀ : 0 ≤ ∑ k ∈ Finset.range (s + 1), |interpolationCoefficientConstant k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg _)
  have hs₀ : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have h2s₀ : (0 : ℝ) ≤ 2 ^ s := by positivity
  have hK : 40 ≤ K := by dsimp only [K]; linarith
  have hA₁ : 1 ≤ A := by
    have hc₀ : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    exact_mod_cast (show (1 : ℝ) ≤ A by linarith)
  have hCA : A ≤ C := by
    dsimp only [C]
    simpa only [one_mul] using Nat.mul_le_mul_right A (show 1 ≤ 12 + 7 * s by omega)
  have hC : 1 ≤ C := hA₁.trans hCA
  refine ⟨C, hC, ?_⟩
  intro J _ θ m hm L t H X₀ X ht hH hHt hmt hcard hL hside hX hX₀ S hS hdense hnear
  let U := Real.exp ((A : ℝ) * t)
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hAt : (A : ℝ) ≤ (A : ℝ) * t := le_mul_of_one_le_right (Nat.cast_nonneg _) ht
  have hAU : (A : ℝ) ≤ U := hAt.trans (by linarith [Real.add_one_le_exp ((A : ℝ) * t)])
  have hKU : K ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hU₄₀ : 40 ≤ U := hK.trans hKU
  have hU₁ : 1 ≤ U := by linarith
  have hU₀ : 0 ≤ U := zero_le_one.trans hU₁
  have heU : Real.exp t ≤ U :=
    Real.exp_le_exp.mpr (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (by exact_mod_cast hA₁ : (1 : ℝ) ≤ A) ht₀)
  obtain ⟨R, _, hRρ, hR⟩ := exists_dilation_frequency_cutoff (Real.exp_pos (-t))
  have hR' : (R : ℝ) ≤ Real.exp (18 * t) := by
    refine hR.trans ?_
    rw [Real.exp_neg, div_inv_eq_mul]
    have hex : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht₀
    have h17 : (17 : ℝ) ≤ Real.exp (17 * t) := by linarith [Real.add_one_le_exp (17 * t)]
    calc
      _ ≤ 17 * Real.exp t := by linarith
      _ ≤ Real.exp (17 * t) * Real.exp t := mul_le_mul_of_nonneg_right h17 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hRU : (R : ℝ) ≤ U := hR'.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) c]) ht₀))
  let D (j : Fin s) := WeylInverse.leadingInverseBudget (j.val + 1) R
  let Q (j : Fin s) := (R * D j) ^ 2
  let B (j : Fin s) := D j * 2 ^ (j.val + 1) + 1
  let N (j : Fin s) := 8 * (2 * (B j : ℝ) + 3) * ((j.val + 1 : ℕ) + 1 : ℝ)
  let E (j : Fin s) := (Q j : ℝ) * interpolationCoefficientConstant (j.val + 1) *
    ((↑(j.val + 1) : ℝ) + 1) * (N j / Real.exp (-t)) ^ (j.val + 1) * H
  let M (u : (Σ j : Fin s, J j) × Bool) := Q u.1.1 * m u.1.1 u.1.2
  have hk (j : Fin s) : j.val + 1 ≤ s := j.isLt
  have hDU (j : Fin s) : (D j : ℝ) ≤ U := by
    apply (hc _ (hk j) (by linarith : 1 ≤ 18 * t) R hR').trans
    apply Real.exp_le_exp.mpr
    have hA' : 18 * (c : ℝ) ≤ A := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hA' ht₀]
  have hpow (j : Fin s) : (2 : ℝ) ^ (j.val + 1) ≤ U := by
    refine (pow_le_pow_right₀ (by norm_num) (hk j)).trans ?_
    apply le_trans _ hKU
    dsimp only [K]
    linarith
  have hlin (j : Fin s) : ((↑(j.val + 1) : ℝ) + 1) ≤ U := by
    refine le_trans (add_le_add (by exact_mod_cast hk j : ((j.val + 1 : ℕ) : ℝ) ≤ s) le_rfl) ?_
    apply le_trans _ hKU
    dsimp only [K]
    linarith
  have hI (j : Fin s) : interpolationCoefficientConstant (j.val + 1) ≤ U := by
    refine (le_abs_self _).trans ((Finset.single_le_sum
      (fun k _ => abs_nonneg (interpolationCoefficientConstant k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk j)))).trans ?_)
    apply le_trans _ hKU
    dsimp only [K]
    linarith
  have hI₀ (j : Fin s) : 0 ≤ interpolationCoefficientConstant (j.val + 1) := by
    unfold interpolationCoefficientConstant
    apply add_nonneg zero_le_one
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hBU (j : Fin s) : (B j : ℝ) ≤ U ^ 3 := by
    push_cast [B]
    have hp : (D j : ℝ) * 2 ^ (j.val + 1) ≤ U * U :=
      mul_le_mul (hDU j) (hpow j) (by positivity) hU₀
    have h₁ : 1 ≤ U ^ 2 := one_le_pow₀ hU₁
    nlinarith only [hp, h₁, mul_le_mul_of_nonneg_right (show 2 ≤ U by linarith)
      (sq_nonneg U)]
  have hNU (j : Fin s) : N j ≤ U ^ 5 := by
    have hB : 2 * (B j : ℝ) + 3 ≤ 5 * U ^ 3 := by
      nlinarith only [hBU j, one_le_pow₀ hU₁ (n := 3)]
    calc
      _ ≤ 8 * (5 * U ^ 3) * U := by dsimp [N]; gcongr; exact hlin j
      _ = 40 * U ^ 4 := by ring
      _ ≤ U ^ 5 := by
        rw [show U ^ 5 = U ^ 4 * U from pow_succ _ _, mul_comm (40 : ℝ)]
        exact mul_le_mul_of_nonneg_left hU₄₀ (pow_nonneg hU₀ _)
  have hQU (j : Fin s) : (Q j : ℝ) ≤ U ^ 4 := by
    push_cast [Q]
    calc
      _ ≤ (U * U) ^ 2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul hRU (hDU j) (Nat.cast_nonneg _) hU₀) _
      _ = _ := by ring
  have hCU (j : Fin s) : N j / Real.exp (-t) ≤ U ^ 6 := by
    rw [Real.exp_neg, div_inv_eq_mul, pow_succ]
    exact mul_le_mul (hNU j) heU (Real.exp_pos _).le (pow_nonneg hU₀ _)
  have hHU : H ≤ U := hHt.trans heU
  have hE₀ (j : Fin s) : 0 ≤ E j := by
    have hIj := hI₀ j
    dsimp [E, N]
    positivity
  have hEU (j : Fin s) : E j ≤ U ^ (7 + 6 * s) := by
    have hpower : (N j / Real.exp (-t)) ^ (j.val + 1) ≤ U ^ (6 * s) := by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by dsimp [N]; positivity) (hCU j) _).trans
        (pow_le_pow_right₀ (one_le_pow₀ hU₁) (hk j))
    calc
      _ ≤ U ^ 4 * U * U * U ^ (6 * s) * U := by dsimp [E]; gcongr <;>
        first | exact hQU j | exact hI j | exact hlin j | exact hpower | exact hHU |
          exact hI₀ j
      _ = _ := by simp only [pow_add, show U ^ 7 = U ^ 4 * U * U * U by ring]; ring
  have hscale : U ^ 6 ≤ Real.exp ((C : ℝ) * t) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp only [C]
    push_cast
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (6 + 7 * (s : ℝ)) * A by positivity) ht₀]
  have hLp : 0 < L := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hL)
  have hside₁ : 1 ≤ X₀ / L := (one_le_pow₀ hU₁).trans (hscale.trans hside)
  have hLX : (L : ℝ) ≤ X₀ := (one_le_div (Nat.cast_pos.mpr hLp)).mp hside₁
  have hlow (k : ℕ) (hk : k ≤ 6) : U ^ k ≤ Real.exp ((C : ℝ) * t) :=
    (pow_le_pow_right₀ hU₁ hk).trans hscale
  have hfreq : 16 * (R : ℝ) * H ≤ X₀ / L := calc
    _ ≤ U * U * U := by gcongr; linarith
    _ = U ^ 3 := by ring
    _ ≤ _ := (hlow 3 (by decide)).trans hside
  have hden (j : Fin s) : ((R * D j : ℕ) : ℝ) * H ≤ X₀ / L := calc
    _ ≤ U * U * U := by
      push_cast
      exact mul_le_mul (mul_le_mul hRU (hDU j) (Nat.cast_nonneg _) hU₀) hHU hH
        (mul_nonneg hU₀ hU₀)
    _ = U ^ 3 := by ring
    _ ≤ _ := (hlow 3 (by decide)).trans hside
  have hsize (j : Fin s) : N j ≤ Real.exp (-t) * L := by
    have h := (hCU j).trans (hscale.trans hL)
    simpa only [mul_comm] using (div_le_iff₀ (Real.exp_pos (-t))).mp h
  obtain ⟨q, hq, hqM, ha⟩ := recover_typeII_coefficient_rows θ m hm L R hLp
    (Real.exp_pos (-t)) hH hLX hRρ hfreq hden hsize S hS hdense hnear
  have hprod : ((∏ u, M u : ℕ) : ℝ) ≤ Real.exp (5 * A * t ^ 2) := calc
    _ ≤ ∏ _ : (Σ j : Fin s, J j) × Bool, U ^ 5 := by
      rw [Nat.cast_prod]
      first | apply Finset.prod_le_prod₀ | apply Finset.prod_le_prod
      · exact fun _ _ => Nat.cast_nonneg _
      intro u _
      push_cast [M]
      rw [pow_succ]
      exact mul_le_mul (hQU u.1.1) ((hmt u.1.1 u.1.2).trans heU) (Nat.cast_nonneg _)
        (pow_nonneg hU₀ _)
    _ = Real.exp (((Fintype.card ((Σ j : Fin s, J j) × Bool) : ℕ) : ℝ) * (5 * (A * t))) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hnonneg : 0 ≤ 5 * ((A : ℝ) * t) := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right hcard hnonneg])
  have hfinal : 5 * (A : ℝ) * t ^ 2 + (A * t) * (7 + 6 * s) + s * t ≤ (C : ℝ) * t ^ 2 := by
    have hst : 0 ≤ (s : ℝ) * t := by positivity
    have h₁ : (s : ℝ) * t ≤ (s : ℝ) * t ^ 2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by decide)) (Nat.cast_nonneg _)
    have h₂ : (s : ℝ) * t ^ 2 ≤ s * A * t ^ 2 := by
      have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA₁
      nlinarith only [mul_le_mul_of_nonneg_right hA' (mul_nonneg hs₀ (sq_nonneg t))]
    have h₃ := mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by decide : (2 : ℕ) ≠ 0))
      (show 0 ≤ (A : ℝ) * (7 + 6 * (s : ℝ)) by positivity)
    dsimp [C]
    push_cast
    nlinarith only [h₁, h₂, h₃]
  have hfinal' : 5 * (A : ℝ) * t ^ 2 ≤ (C : ℝ) * t ^ 2 :=
    (le_add_of_nonneg_right (by positivity)).trans ((le_add_of_nonneg_right (by positivity)).trans hfinal)
  refine ⟨q, hq, (Nat.cast_le.mpr hqM).trans (hprod.trans (Real.exp_le_exp.mpr hfinal')), ?_⟩
  intro j i v
  obtain ⟨a, ha⟩ := ha j i v
  refine ⟨a, ha.trans ?_⟩
  change ((∏ u, M u : ℕ) : ℝ) * E j / X₀ ^ (j.val + 1) ≤ _
  have hX₀p : 0 < X₀ := (mul_pos hX (Real.exp_pos _)).trans_le hX₀
  calc
    _ ≤ (Real.exp (5 * A * t ^ 2) * U ^ (7 + 6 * s)) /
        (X * Real.exp (-t)) ^ (j.val + 1) := by
      gcongr <;> first | exact hprod | exact hEU j | exact hX₀ | exact hE₀ j
    _ = (Real.exp (5 * A * t ^ 2) * U ^ (7 + 6 * s) *
        Real.exp (t * (j.val + 1))) / X ^ (j.val + 1) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      push_cast
      rw [show (j.val + 1 : ℝ) * -t = -(t * (j.val + 1)) by ring, Real.exp_neg]
      rw [div_mul_eq_div_div, div_inv_eq_mul]
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hX.le _)
      dsimp only [U]
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htk := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hk j) : ((j.val + 1 : ℕ) : ℝ) ≤ s) ht₀
      push_cast at htk ⊢
      nlinarith only [hfinal, htk]

end PrimeUniformity

end

section
namespace PrimeUniformity

open scoped Classical BigOperators

theorem exists_uniform_typeI_coefficient_recovery (s : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {J : Fin s → Type*} [∀ j, Fintype (J j)] (θ : ∀ j, J j → ℝ)
        (m : ∀ j, J j → ℕ) (_hm : ∀ j i, 0 < m j i) (L : ℕ) {t H X₀ X : ℝ},
      1 ≤ t → 0 ≤ H → H ≤ Real.exp t → (∀ j i, (m j i : ℝ) ≤ Real.exp t) →
      (Fintype.card ((Σ j : Fin s, J j) × Bool) : ℝ) ≤ t →
      0 < L → Real.exp ((C : ℝ) * t) ≤ X₀ / L → 0 < X → X * Real.exp (-t) ≤ X₀ →
      ∀ (S : Finset ℕ), S ⊆ dyadicDilationInterval L →
      Real.exp (-t) * ((dyadicDilationInterval L).card : ℝ) ≤ S.card →
      (∀ d ∈ S, ∀ j i, ∃ a : ℤ,
        |((m j i : ℝ) * θ j i) * (d : ℝ) ^ (j.val + 1) - a| ≤ H / (X₀ / L) ^ (j.val + 1)) →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((C : ℝ) * t ^ 2) ∧
        ∀ j i, ∃ a : ℤ, |(q : ℝ) * θ j i - a| ≤ Real.exp ((C : ℝ) * t ^ 2) / X ^ (j.val + 1) := by
  obtain ⟨C₀, hC₀, hTypeII⟩ := exists_uniform_typeII_coefficient_recovery s
  let K := (C₀ + 1) * (s + 1)
  let C := 2 * K
  have hC₀K : C₀ ≤ K := (Nat.le_succ C₀).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos s))
  have hKC : K ≤ C := Nat.le_mul_of_pos_left _ (by decide)
  have hC₀C : C₀ ≤ C := hC₀K.trans hKC
  refine ⟨C, hC₀.trans hC₀C, ?_⟩
  intro J _ θ m hm L t H X₀ X ht hH hHt hmt hcard hL hside hX hX₀ S hS hdense hnear
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hC₀CR : (C₀ : ℝ) ≤ C := Nat.cast_le.mpr hC₀C
  let T := dyadicDilationInterval L
  by_cases hlong : Real.exp ((C₀ : ℝ) * t) ≤ (L : ℝ)
  · let θ₂ (j : Fin s) (i : J j) (b : Bool) := if b then θ j i else 0
    have hSide₀ : Real.exp ((C₀ : ℝ) * t) ≤ X₀ / L :=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₀CR ht₀)).trans hside
    have hS₂ : S ×ˢ T ⊆ T ×ˢ T := Finset.product_subset_product hS (by rfl)
    have hdense₂ : Real.exp (-t) * (T.card : ℝ) ^ 2 ≤ ((S ×ˢ T).card : ℝ) := by
      rw [Finset.card_product, Nat.cast_mul, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdense (Nat.cast_nonneg _)
    have hnear₂ (d : ℕ × ℕ) (hd : d ∈ S ×ˢ T) (j : Fin s) (i : J j) : ∃ a : ℤ,
        |((m j i : ℝ) * θ₂ j i true) * (d.1 : ℝ) ^ (j.val + 1) +
          ((m j i : ℝ) * θ₂ j i false) * (d.2 : ℝ) ^ (j.val + 1) - a| ≤
            H / (X₀ / L) ^ (j.val + 1) := by
      simpa [θ₂] using hnear d.1 (Finset.mem_product.mp hd).1 j i
    obtain ⟨q, hq, hqC, ha⟩ := hTypeII θ₂ m hm L ht hH hHt hmt hcard hlong hSide₀ hX hX₀
      (S ×ˢ T) hS₂ hdense₂ hnear₂
    have hExp : Real.exp ((C₀ : ℝ) * t ^ 2) ≤ Real.exp ((C : ℝ) * t ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₀CR (sq_nonneg t))
    refine ⟨q, hq, hqC.trans hExp, fun j i => ?_⟩
    obtain ⟨a, ha'⟩ := ha j i true
    exact ⟨a, (by simpa [θ₂] using ha' : |(q : ℝ) * θ j i - (a : ℝ)| ≤ _).trans
      (div_le_div_of_nonneg_right hExp (pow_nonneg hX.le _))⟩
  · have hshort : (L : ℝ) ≤ Real.exp ((C₀ : ℝ) * t) := (lt_of_not_ge hlong).le
    have hT : T.Nonempty := ⟨L, Finset.mem_Ico.mpr (by omega)⟩
    have hTpos : 0 < (T.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
    have hSpos : 0 < (S.card : ℝ) := (mul_pos (Real.exp_pos _) hTpos).trans_le hdense
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hSpos)
    have hdBounds := Finset.mem_Ico.mp (hS hd)
    have hdpos : 0 < d := by omega
    have hdL : d ≤ L := by omega
    let U := Real.exp (((C₀ : ℝ) + 1) * t)
    have hU₁ : 1 ≤ U := Real.one_le_exp (by positivity)
    have hU₀ : 0 ≤ U := zero_le_one.trans hU₁
    have htU : Real.exp t ≤ U := Real.exp_le_exp.mpr (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (Nat.cast_nonneg C₀) : (1 : ℝ) ≤ C₀ + 1) ht₀)
    have hLU : Real.exp ((C₀ : ℝ) * t) ≤ U := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht₀)
    have hdU : (d : ℝ) ≤ U := (Nat.cast_le.mpr hdL).trans (hshort.trans hLU)
    have hHU : H ≤ U := hHt.trans htU
    have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
    have hX₀pos : 0 < X₀ := (mul_pos hX (Real.exp_pos _)).trans_le hX₀
    have hScale : X ≤ U * (X₀ / L) := by
      calc
        X = Real.exp t * (X * Real.exp (-t)) := by rw [Real.exp_neg]; field_simp
        _ ≤ Real.exp t * X₀ := mul_le_mul_of_nonneg_left hX₀ (Real.exp_pos _).le
        _ = (Real.exp t * L) * (X₀ / L) := by field_simp [hLpos.ne']
        _ ≤ (Real.exp t * Real.exp ((C₀ : ℝ) * t)) * (X₀ / L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hshort (Real.exp_pos _).le)
            (div_nonneg hX₀pos.le hLpos.le)
        _ = U * (X₀ / L) := by
          rw [← Real.exp_add]
          congr 2
          ring
    let I := Σ j : Fin s, J j
    let B := ⌊U ^ (s + 1)⌋₊
    have hRow (u : I) : ∃ q : ℕ, ∃ a : ℤ,
        0 < q ∧ q ≤ B ∧ |(q : ℝ) * θ u.1 u.2 - a| ≤ U ^ (s + 1) / X ^ (u.1.val + 1) := by
      obtain ⟨j, i⟩ := u
      let k := j.val + 1
      have hk : k ≤ s := j.isLt
      have hdPow : (d : ℝ) ^ k ≤ U ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hdU _
      have hqU : ((m j i * d ^ k : ℕ) : ℝ) ≤ U ^ (s + 1) := by
        rw [Nat.cast_mul, Nat.cast_pow]
        calc
          _ ≤ U * U ^ k := mul_le_mul ((hmt j i).trans htU) hdPow (by positivity) hU₀
          _ = U ^ (k + 1) := by rw [show U ^ (k + 1) = U ^ k * U from pow_succ U k, mul_comm]
          _ ≤ _ := pow_le_pow_right₀ hU₁ (Nat.succ_le_succ hk)
      obtain ⟨a, ha⟩ := hnear d hd j i
      refine ⟨m j i * d ^ k, a, Nat.mul_pos (hm j i) (pow_pos hdpos _), Nat.le_floor hqU, ?_⟩
      have hErr : H / (X₀ / L) ^ k ≤ U ^ (s + 1) / X ^ k := by
        apply (div_le_div_iff₀ (pow_pos (div_pos hX₀pos hLpos) k) (pow_pos hX k)).mpr
        have hPow : X ^ k ≤ U ^ k * (X₀ / L) ^ k :=
          (pow_le_pow_left₀ hX.le hScale k).trans_eq (mul_pow _ _ _)
        calc
          _ ≤ U * (U ^ k * (X₀ / L) ^ k) := mul_le_mul hHU hPow (pow_nonneg hX.le _) hU₀
          _ = U ^ (k + 1) * (X₀ / L) ^ k := by rw [pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hU₁ (Nat.succ_le_succ hk)) (by positivity)
      have ha' : |((m j i * d ^ k : ℕ) : ℝ) * θ j i - (a : ℝ)| ≤ H / (X₀ / L) ^ k := by
        rw [Nat.cast_mul, Nat.cast_pow, mul_right_comm]
        exact ha
      exact ha'.trans hErr
    obtain ⟨q, hq, hqB, ha⟩ := common_denominator_of_bounded_coefficient_estimates
      (fun u : I => θ u.1 u.2) (fun u => U ^ (s + 1) / X ^ (u.1.val + 1)) (fun _ => B) hRow
    have hIcard : (Fintype.card I : ℝ) ≤ t := by
      have hh := hcard
      rw [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at hh
      have hnon : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
      exact (by nlinarith only [hnon] : (Fintype.card I : ℝ) ≤ (Fintype.card I : ℝ) * 2).trans hh
    have hPower (k : ℕ) : (U ^ (s + 1)) ^ k = Real.exp ((K : ℝ) * t * (k : ℝ)) := by
      dsimp only [U, K]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    have hProd : (↑(∏ _ : I, B) : ℝ) ≤ Real.exp ((K : ℝ) * t ^ 2) := by
      rw [Finset.prod_const, Finset.card_univ, Nat.cast_pow]
      calc
        _ ≤ (U ^ (s + 1)) ^ Fintype.card I :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (pow_nonneg hU₀ _)) _
        _ = Real.exp ((K : ℝ) * t * (Fintype.card I : ℝ)) := hPower _
        _ ≤ _ := Real.exp_le_exp.mpr (by
          rw [pow_two, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hIcard (mul_nonneg (Nat.cast_nonneg K) ht₀))
    have hUn : U ^ (s + 1) ≤ Real.exp ((K : ℝ) * t ^ 2) := by
      have htt : t ≤ t ^ 2 := by nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht)]
      calc
        _ = Real.exp ((K : ℝ) * t) := by
          simpa only [pow_one, Nat.cast_one, mul_one] using hPower 1
        _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htt (Nat.cast_nonneg _))
    have hExp : Real.exp ((K : ℝ) * t ^ 2) ≤ Real.exp ((C : ℝ) * t ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hKC) (sq_nonneg t))
    refine ⟨q, hq, ((Nat.cast_le.mpr hqB).trans hProd).trans hExp, fun j i => ?_⟩
    obtain ⟨a, ha'⟩ := ha ⟨j, i⟩
    refine ⟨a, ha'.trans ?_⟩
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hX.le _)
    calc
      _ ≤ Real.exp ((K : ℝ) * t ^ 2) * Real.exp ((K : ℝ) * t ^ 2) :=
        mul_le_mul hProd hUn (pow_nonneg hU₀ _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; dsimp only [C]; push_cast; congr 1; ring

end PrimeUniformity

end
