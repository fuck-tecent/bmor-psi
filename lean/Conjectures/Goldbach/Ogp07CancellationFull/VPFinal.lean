import Conjectures.Goldbach.Ogp07CancellationFull.VPSingle

open Conjectures.Goldbach.Ogp07.Peluse.Varied

theorem Conjectures.Goldbach.Ogp07.Peluse.Varied.ready (hg : Uniform) : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∀ (k : ℕ) (P : Fin (k+1) → Polynomial ℤ), 1 ≤ k → P 0 = 0 → Function.Injective P → (∀ i, (P i).eval 0 = 0) →
    let D := Finset.univ.sup (fun i => (P i).natDegree)
    let F := ∀ i j, i ≠ j → (P i-P j).natDegree = D
    let G := ∃ b, ∀ i j, i ≠ b → j ≠ b → i ≠ j → (P i-P b).natDegree ≠ (P j-P b).natDegree
    ∃ E : ℝ, 1 ≤ E ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let S := (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 ⌊(N : ℝ)^(1/(D : ℝ))⌋₊)
    let v := fun (z : ℕ × ℕ) i => (z.1 : ℤ) + (P i).eval (z.2 : ℤ)
    let V := S.filter (fun z => ∀ i, 0 < v z i)
    let L := Real.log (Real.log N)
    let X := (16+2*∑ i, ∑ a ∈ Finset.range (D+1), ((P i).coeff a).natAbs : ℕ) * N
    ∀ (j : Fin (k+1)) (f : Fin (k+1) → ℕ → ℂ) (w : ℕ → ℂ),
    (∀ i, i ≠ j → (P j - P i).natDegree = D) → B (f j) → f j 1 = 1 → (∀ i n, 0 < n → ‖f i n‖ ≤ 1) → (∀ y, ‖w y‖ ≤ 1) →
    ‖∑ z ∈ V, w z.2 * ∏ i, f i (v z i).toNat‖ ≤ S.card * C * Real.exp (-c*(m X (Real.log X) (f j))^(1/E))) := by
  classical
  intro _ _ k P hk hp hi he d _ _
  choose C c A hC hc hA hbound using single_estimate hg hk P hp hi he
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  obtain ⟨j,_,hmin⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  refine ⟨1,le_rfl,C i,c j,hC i,hc j,Finset.univ.sup A,?_⟩
  intro N hN S v V L X a f w hdiff hf hf1 hfn hw
  have hNA : A a ≤ N := (Finset.le_sup (f := A) (Finset.mem_univ a)).trans hN
  have hn : 16 ≤ N := (hA a).trans hNA
  have hx : 16 ≤ X := hn.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hm := OGPWindow.m₀_nonneg hx hf
  let Y := rootY (degreeMax P) N
  have hs : S.card = N*Y := by
    unfold S
    rw [Finset.card_product,Nat.card_Icc,Nat.card_Icc]
    simp [Y,rootY,degreeMax,d]
  rw [hs,Nat.cast_mul,div_one,Real.rpow_one]
  apply (hbound a N hNA f w hdiff hf hf1 hfn hw).trans
  change (N:ℝ)*Y*C a*Real.exp (-c a * OGPWindow.m₀ X (f a)) ≤
    (N:ℝ)*Y*C i*Real.exp (-c j * OGPWindow.m₀ X (f a))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hmax a (Finset.mem_univ _)) (by positivity))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hmin a (Finset.mem_univ _))) hm))
    (Real.exp_pos _).le (mul_nonneg (by positivity) (hC i).le)
