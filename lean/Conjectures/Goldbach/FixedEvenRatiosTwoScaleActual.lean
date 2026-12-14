import Mathlib

theorem Conjectures.Goldbach.FixedEvenRatiosTwoScaleActual : (by
  classical
  exact ∀ (N n : ℕ) (τ H U V θ : ℝ) (R : Finset (Fin n))
    (sign : Fin n → ℝ) (a b x y : Fin n → ℂ) (s t : ℂ),
    3 ≤ N → 0 ≤ τ → τ ≤ Real.log N / 2 → n ≤ N →
    0 ≤ H → 0 ≤ U → 0 ≤ V → 0 ≤ θ →
    ((Finset.univ \ R).card : ℝ) ≤ N * θ →
    (∀ i, |sign i| ≤ 1 ∧ ‖a i‖ ≤ H ∧ ‖b i‖ ≤ H ∧
      ‖x i - a i‖ ≤ U ∧ ‖y i - b i‖ ≤ U) →
    let X := (N : ℝ) * Real.exp (-τ)
    ‖s - (Real.sqrt X : ℂ)‖ ≤ V → ‖t - (Real.sqrt (X/2) : ℂ)‖ ≤ V →
    let α := 2 / Real.log N
    let D := ((∑ i, sign i * (‖x i‖^2 - ‖y i‖^2)) + ‖s‖^2 - ‖t‖^2) / N
    let A := Real.exp (α*τ) * (∑ i ∈ R, sign i * (‖a i‖^2 - ‖b i‖^2)) / N
    |A - (Real.exp (α*τ)*D - Real.exp ((α-1)*τ)/2)| ≤
      Real.exp 1 * (2*θ*H^2 + 2*U*(2*H+U) + 2*V*(2*Real.sqrt X+V)/N)) := by
  classical
  intro N n τ H U V θ R sign a b x y s t hN hτ hτL hn hH hU hV hθ hcard hdata X
    hs ht α D A
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hfactor : Real.exp (α * τ) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    change 2 / Real.log (N : ℝ) * τ ≤ 1
    rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    linarith
  have normSquare {v w : ℂ} {M e : ℝ}
      (hw : ‖w‖ ≤ M) (he : ‖v - w‖ ≤ e) :
      |‖v‖^2 - ‖w‖^2| ≤ e * (2*M+e) := by
    have hdiff := (abs_norm_sub_norm_le v w).trans he
    have hsum : ‖v‖ + ‖w‖ ≤ 2*M+e := by
      linarith [le_abs_self (‖v‖ - ‖w‖)]
    rw [show ‖v‖^2 - ‖w‖^2 = (‖v‖ - ‖w‖) * (‖v‖ + ‖w‖) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖v‖ + ‖w‖)]
    exact mul_le_mul hdiff hsum (by positivity) ((abs_nonneg _).trans hdiff)
  let P := fun i => sign i * (‖a i‖^2 - ‖b i‖^2)
  let Q := fun i => sign i * (‖x i‖^2 - ‖y i‖^2)
  have hPQ (i : Fin n) : |P i - Q i| ≤ 2*U*(2*H+U) := by
    obtain ⟨hsg, ha, hb, hx, hy⟩ := hdata i
    have hxa := normSquare ha hx
    have hyb := normSquare hb hy
    have heq : P i - Q i = sign i * ((‖y i‖^2 - ‖b i‖^2) - (‖x i‖^2 - ‖a i‖^2)) := by
      dsimp [P, Q]; ring
    rw [heq, abs_mul]
    calc
      _ ≤ 1 * |(‖y i‖^2 - ‖b i‖^2) - (‖x i‖^2 - ‖a i‖^2)| :=
        mul_le_mul_of_nonneg_right hsg (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        linarith [abs_sub (‖y i‖^2 - ‖b i‖^2) (‖x i‖^2 - ‖a i‖^2)]
  have hP (i : Fin n) : |P i| ≤ 2*H^2 := by
    obtain ⟨hsg, ha, hb, _, _⟩ := hdata i
    have ha2 : ‖a i‖^2 ≤ H^2 := by gcongr
    have hb2 : ‖b i‖^2 ≤ H^2 := by gcongr
    dsimp [P]
    rw [abs_mul]
    calc
      _ ≤ 1 * |‖a i‖^2 - ‖b i‖^2| := mul_le_mul_of_nonneg_right hsg (abs_nonneg _)
      _ ≤ _ := by
        rw [one_mul]
        exact abs_le.mpr ⟨by linarith [sq_nonneg ‖a i‖, sq_nonneg H],
          by linarith [sq_nonneg ‖b i‖, sq_nonneg H]⟩
  have sumBound (S : Finset (Fin n)) (f : Fin n → ℝ) (c : ℝ)
      (hh : ∀ i ∈ S, |f i| ≤ c) : |∑ i ∈ S, f i| ≤ (S.card : ℝ) * c := by
    calc
      _ ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ S, c := Finset.sum_le_sum hh
      _ = _ := by simp [nsmul_eq_mul]
  have hsumPQ : |∑ i, (P i - Q i)| ≤ (N : ℝ) * (2*U*(2*H+U)) := by
    have h := sumBound Finset.univ (fun i => P i - Q i) (2*U*(2*H+U)) (fun i _ => hPQ i)
    exact h.trans (by simp only [Finset.card_univ, Fintype.card_fin]; gcongr)
  have hsumP : |∑ i ∈ (Finset.univ \ R), P i| ≤ (N : ℝ) * θ * (2*H^2) :=
    (sumBound _ _ _ (fun i _ => hP i)).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hR : (∑ i ∈ R, P i) - (∑ i, Q i) =
      (∑ i, (P i - Q i)) - (∑ i ∈ (Finset.univ \ R), P i) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_sdiff (Finset.subset_univ R) (f := P)]
    ring
  have hsignalS : |‖s‖^2-X| ≤ V*(2*Real.sqrt X+V) := by
    have h := normSquare (w := (Real.sqrt X : ℂ)) (M := Real.sqrt X)
      (by simp [abs_of_nonneg (Real.sqrt_nonneg X)]) hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg X),
      Real.sq_sqrt hX] using h
  have hX2 : 0 ≤ X/2 := by positivity
  have hsignalT : |‖t‖^2-X/2| ≤ V*(2*Real.sqrt X+V) := by
    have h := normSquare (w := (Real.sqrt (X/2) : ℂ)) (M := Real.sqrt (X/2))
      (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]) ht
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (X/2)),
      Real.sq_sqrt hX2] at h
    exact h.trans (by gcongr; linarith)
  have hsignal : |(‖s‖^2-X) - (‖t‖^2-X/2)| ≤ 2*V*(2*Real.sqrt X+V) := by
    calc
      _ ≤ |‖s‖^2-X| + |‖t‖^2-X/2| := abs_sub _ _
      _ ≤ _ := by linarith
  have hexp : Real.exp ((α-1)*τ) = Real.exp (α*τ) * Real.exp (-τ) := by
    rw [show (α-1)*τ = α*τ + -τ by ring, Real.exp_add]
  let e := (∑ i ∈ R, P i) - (∑ i, Q i) - ((‖s‖^2-X) - (‖t‖^2-X/2))
  have he : |e| ≤ (N : ℝ) * (2*θ*H^2+2*U*(2*H+U)) + 2*V*(2*Real.sqrt X+V) := by
    dsimp [e]
    rw [hR]
    calc
      _ ≤ |(∑ i, (P i - Q i)) - (∑ i ∈ (Finset.univ \ R), P i)| +
          |(‖s‖^2-X) - (‖t‖^2-X/2)| := abs_sub _ _
      _ ≤ _ := by
        linarith [abs_sub (∑ i, (P i - Q i)) (∑ i ∈ (Finset.univ \ R), P i)]
  have hrewrite : A - (Real.exp (α*τ)*D - Real.exp ((α-1)*τ)/2) =
      Real.exp (α*τ)*(e/N) := by
    rw [hexp]
    dsimp only [A, D, e, P, Q, X]
    field_simp [hNpos.ne']
    ring
  rw [hrewrite, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_div,
    abs_of_pos hNpos]
  apply mul_le_mul hfactor _ (by positivity) (Real.exp_pos _).le
  apply (div_le_iff₀ hNpos).2
  convert he using 1
  field_simp [hNpos.ne']
