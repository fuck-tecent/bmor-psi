import Mathlib


theorem Conjectures.Goldbach.LiuSmoothBtodiag : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let H := fun (W : ℝ → ℂ) (X : ℝ) (N : ℕ) => ∑' k : ℕ, if k=0 then (0:ℂ) else
      (S (k*N):ℂ)*(2*((J W (k*N/X)).re:ℂ)-D W (k*N/X))
    let f := fun (W : ℝ → ℂ) (t : ℝ) => mellin W ((1/2:ℂ)+(t:ℂ)*Complex.I)
    let term := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (γ : ℝ) =>
      let s := (1/2:ℂ)+(γ:ℂ)*Complex.I
      letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
      let L := χ.primitiveCharacter.completedLFunction
      if L s=0 then ((analyticOrderAt L s).toNat:ℂ)*f W γ*Complex.exp (((a*γ*Real.log N:ℝ):ℂ)*Complex.I) else 0
    let K := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) [NeZero N] =>
      (2/(N.totient:ℝ))*∑ χ : DirichletCharacter ℂ N, if χ (-1:ZMod N) = -1 then ‖∑' γ : ℝ, term W a N χ γ‖^2 else 0
    let main := fun (W : ℝ → ℂ) (a : ℝ) (N : ℕ) =>
      a*Real.log N*(∫ u in Set.Ioi (0:ℝ), ‖W u‖^2) + (∫ u in Set.Ioi (0:ℝ), ‖W u‖^2*Real.log u)
    let Bridge := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n →
      ‖(K W 1 n:ℂ)-main W 1 n+R W n n/(n:ℂ)‖ ≤ C*(n:ℝ)^(-(1:ℝ)/2+ε)
    let Edge := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ (n : ℕ) [NeZero n], M≤n →
      ‖(K W 1 n:ℂ)-main W 1 n-H W n n‖ ≤ C*(n:ℝ)^(-(1:ℝ)/2+ε)
    let Diag := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n →
      ‖R W n n - (n:ℂ)*S n*D W 1‖ ≤ C*(n:ℝ)^((1:ℝ)/2+ε)
    Bridge → Edge → Diag) := by
  classical
  intro twin S V R Good Small D J H f term K main Bridge First Second hB hF W hw ε hε
  obtain ⟨C,hC,M,hM⟩ := hB W hw ε hε
  obtain ⟨C',hC',M',hM'⟩ := hF W hw ε hε
  refine ⟨C+C', by linarith, max 1 (max M M'), ?_⟩
  have hz (u : ℝ) (hu : 1 ≤ u) : W u = 0 := by
    by_contra h
    exact (not_lt.mpr hu) (hw.2 (subset_tsupport W h)).2
  have hj (y : ℝ) (hy : 1 ≤ y) : J W y = 0 := by
    change (∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)) = 0
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    rw [hz _ (by have : 0 < u := hu; linarith), zero_mul]
  have hd (y : ℝ) (hy : 2 ≤ y) : D W y = 0 := by
    have h (u : ℝ) : W u * star (W (y-u)) = 0 := by
      by_cases hu : 1 ≤ u
      · rw [hz u hu, zero_mul]
      rw [hz (y-u) (by linarith), star_zero, mul_zero]
    simp only [D,h]
    simp
  have hh (n : ℕ) (hn : 0 < n) : H W n n = -(S n:ℂ) * D W 1 := by
    have hr (k : ℕ) : (k:ℝ)*n/n = (k:ℝ) := mul_div_cancel_right₀ _ (by positivity)
    unfold H
    rw [tsum_eq_single 1]
    · simp [div_self (show (n:ℝ) ≠ 0 by positivity), hj 1 le_rfl]
    intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    simp [hr, hd _ h2, hj _ (le_trans (by norm_num : (1:ℝ) ≤ 2) h2)]
  intro n hnm
  have hn0 : 0 < n := by omega
  have hp : 0 < (n:ℝ) := by positivity
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  letI : NeZero n := ⟨hn0.ne'⟩
  have b := hM n (by omega)
  have d := hM' n (by omega)
  rw [hh n hn0] at d
  have he (a : ℂ) :
      R W n n - (n:ℂ)*S n*D W 1 =
        ((a + R W n n / (n:ℂ)) - (a - -(S n:ℂ) * D W 1)) * (n:ℂ) := by
    field_simp
    ring
  rw [he ((K W 1 n:ℂ)-main W 1 n), norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add b d)) hp.le).trans ?_
  rw [← add_mul, show (1:ℝ)/2+ε = -1/2+ε+1 by ring, Real.rpow_add hp (-1/2+ε) 1, Real.rpow_one, mul_assoc]
