import Mathlib

theorem Conjectures.TwinPrimes.PairedCutoffEnergyExactVariance : (by
  classical
  exact
    ∀ (n m : ℕ), 0 < n → ∀ (x : Fin n → Fin m → ℝ) (w : Fin m → ℝ), (∀ j, 0 ≤ w j) →
    let E := fun f : Fin n → ℝ => (∑ i, f i)/(n:ℝ)
    let a := fun j => E (fun i => x i j)
    let G := fun j k => E (fun i => (x i j-a j)*(x i k-a k))
    let B := fun i l => ∑ j, w j*x i j*x l j
    let V := ∑ j, w j*(a j)^2
    E (fun i => E (fun l => B i l)) = V ∧
    E (fun i => B i i) = V + (∑ j, w j*G j j) ∧
    E (fun i => E (fun l => (B i l - V)^2)) =
     ∑ j, ∑ k, w j*w k*((G j k)^2+2*a j*a k*G j k)) := by
  classical
  intro n m hn x w _hw E a G B V
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ec (c : ℝ) : E (fun _ => c) = c := by
    dsimp [E]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ c hn'
  have ea (f g : Fin n → ℝ) :
      E (fun i => f i + g i) = E f + E g := by
    dsimp [E]
    rw [Finset.sum_add_distrib, add_div]
  have es (f g : Fin n → ℝ) :
      E (fun i => f i - g i) = E f - E g := by
    dsimp [E]
    rw [Finset.sum_sub_distrib, sub_div]
  have em (c : ℝ) (f : Fin n → ℝ) :
      E (fun i => c * f i) = c * E f := by
    dsimp [E]
    rw [← Finset.mul_sum, mul_div_assoc]
  have et (f : Fin n → Fin m → ℝ) :
      E (fun i => ∑ j, f i j) = ∑ j, E (fun i => f i j) := by
    dsimp [E]
    rw [Finset.sum_comm, Finset.sum_div]
  have moment (j k : Fin m) :
      E (fun i => x i j * x i k) = G j k + a j * a k := by
    have h : G j k = E (fun i =>
        x i j * x i k - a k * x i j - a j * x i k + a j * a k) := by
      unfold G
      apply congrArg E
      funext i
      ring
    rw [h, ea, es, es, em, em, ec]
    unfold a
    ring
  let P := fun F : Fin n → Fin n → ℝ => E (fun i => E (F i))
  have pt (F : Fin n → Fin n → Fin m → ℝ) :
      P (fun i l => ∑ j, F i l j) = ∑ j, P (fun i l => F i l j) := by
    unfold P
    simp only [et]
  have pp (c : ℝ) (f : Fin n → ℝ) :
      P (fun i l => c * f i * f l) = c * (E f)^2 := by
    unfold P
    simp only [em]
    have h : (fun i => c * f i * E f) = (fun i => (c * E f) * f i) := by
      funext i
      ring
    rw [h, em]
    ring
  have mean : P B = V := by
    change P (fun i l => ∑ j, w j * x i j * x l j) = V
    rw [pt]
    exact Finset.sum_congr rfl (fun j _ => pp (w j) (fun i => x i j))
  refine ⟨mean, ?_, ?_⟩
  · change E (fun i => ∑ j, w j * x i j * x i j) = _
    unfold V
    rw [et, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_assoc, em, moment]
    ring
  · have variance : P (fun i l => (B i l - V)^2) =
        P (fun i l => (B i l)^2) - V^2 := by
      have h (i l : Fin n) : (B i l - V)^2 =
          (B i l)^2 - (2 * V) * B i l + V^2 := by ring
      unfold P at mean ⊢
      simp only [h, ea, es, em, ec]
      rw [mean]
      ring
    change P (fun i l => (B i l - V)^2) = _
    rw [variance]
    have expand (f : Fin m → ℝ) :
        (∑ j, f j)^2 = ∑ j, ∑ k, f j * f k := by
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
    unfold B V
    simp only [expand, pt]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have h (i l : Fin n) :
        w j * x i j * x l j * (w k * x i k * x l k) =
        w j * w k * (x i j * x i k) * (x l j * x l k) := by ring
    simp only [h]
    rw [pp (w j * w k) (fun i => x i j * x i k), moment]
    ring
