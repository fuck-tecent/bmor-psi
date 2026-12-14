import Main
import Conjectures.Goldbach.Ogp00ElliottAll

theorem Conjectures.Goldbach.Ogp00ElliottFixed : (
by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    let m := fun (X T : ℝ) (f : ℕ → ℂ) => sInf {r : ℝ | ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Real.log (2*X^2) ^ (1/125 : ℝ) ∧
      ∃ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ T ∧
        r = ∑ p ∈ (Finset.Icc 2 ⌊X/2⌋₊).filter Nat.Prime, (1 - (f p * star (χ p) * Complex.exp (-Complex.I * t * Real.log p)).re) / (p : ℝ)}
    ∃ A l : ℝ, 1000 ≤ A ∧ 0 < l ∧ ∀ h q : ℕ, 1 ≤ h → 1 ≤ q → ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (f g : ℕ → ℂ) (b : ℤ), 3 ≤ X → B f → B g →
    let d := m X (X^2) f
    let L := min (Real.log X ^ (1/A)) (Real.exp (d/40))
    let r := l/2
    (q : ℝ) * ‖∑ n ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)]), f n * g (n+h)‖/X ≤ C * (Real.exp (-r*d/40) + Real.log X ^ (-r/A))
) := by
  classical
  obtain ⟨A,l,hA,hl,C,hC,H⟩ := Conjectures.Goldbach.Ogp00ElliottAll
  refine ⟨A,2*l,hA,by positivity,?_⟩
  intro h q hh hq
  let K := (h : ℝ)^(100 : ℝ)
  let R := K^(-l)
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have kp : 0 < K := Real.rpow_pos_of_pos hp _
  have rp : 0 < R := Real.rpow_pos_of_pos kp _
  refine ⟨(q:ℝ) * (C + R⁻¹),by positivity,?_⟩
  intro X f g b hX hf hg d L r
  have xp : 0 < X := by linarith
  have lp : 0 < Real.log X := Real.log_pos (by linarith)
  let E := Real.exp (-l*d/40) + Real.log X ^ (-l/A)
  have ep : 0 < E := add_pos (Real.exp_pos _) (Real.rpow_pos_of_pos lp _)
  rw [show r = l from by dsimp [r]; ring, mul_div_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ qp.le
  by_cases small : K ≤ L
  · have inrange : (h:ℝ) ≤ L ^ (1/100:ℝ) := by
      have hpow := Real.rpow_le_rpow kp.le small (by norm_num : (0:ℝ) ≤ 1/100)
      dsimp only [K] at hpow
      rw [← Real.rpow_mul hp.le, show (100:ℝ)*(1/100) = 1 by norm_num, Real.rpow_one] at hpow
      exact hpow
    exact (H X f g b hX hf hg h q hh inrange hq).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (inv_nonneg.mpr rp.le)) ep.le)
  have re : R ≤ E := by
    have lb : 0 < L := lt_min (Real.rpow_pos_of_pos lp _) (Real.exp_pos _)
    have cmp := Real.rpow_le_rpow_of_nonpos lb (le_of_not_ge small) (neg_nonpos.mpr hl.le)
    refine cmp.trans ?_
    dsimp only [L, E]
    rcases le_total (Real.log X ^ (1/A)) (Real.exp (d/40)) with ht|ht
    · rw [min_eq_left ht, ← Real.rpow_mul lp.le, show 1/A * -l = -l/A by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    · rw [min_eq_right ht, ← Real.exp_mul, show d/40 * -l = -l*d/40 by ring]
      exact le_add_of_nonneg_right (Real.rpow_pos_of_pos lp _).le
  have one : 1 ≤ (C + R⁻¹) * E := by
    rw [add_mul]
    exact (inv_mul_cancel₀ rp.ne').symm.le.trans
      ((mul_le_mul_of_nonneg_left re (inv_nonneg.mpr rp.le)).trans
        (le_add_of_nonneg_left (mul_pos hC ep).le))
  refine le_trans ?_ one
  rw [div_le_iff₀ xp, one_mul]
  let S := (Finset.Icc 1 ⌊X⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)])
  have card : S.card ≤ ⌊X⌋₊ := by
    simpa [Nat.card_Icc] using (Finset.card_filter_le (Finset.Icc 1 ⌊X⌋₊)
      (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)]))
  refine (norm_sum_le_of_le S (n := fun _ => (1:ℝ)) ?_).trans ?_
  · intro n hn
    have hn' : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    rw [norm_mul]
    exact mul_le_one₀ (hf.1 n hn') (norm_nonneg _) (hg.1 _ (by omega))
  · simpa using (Nat.cast_le.mpr card : (S.card:ℝ) ≤ ⌊X⌋₊).trans (Nat.floor_le xp.le)
