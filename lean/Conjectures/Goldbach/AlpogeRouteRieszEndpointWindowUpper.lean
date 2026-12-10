import Mathlib

open Finset Real

theorem Conjectures.Goldbach.AlpogeRouteRieszEndpointWindowUpper : (by
  classical
  exact
    let L := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ)
    ∀ (N : ℕ), 2 ≤ N → ∀ η : ℝ, 0 ≤ η → η ≤ 1/16 →
      let A := ∑ m ∈ (Finset.range (N+1)).filter (fun m : ℕ =>
        (m : ℝ) ≤ (N : ℝ)^(3/5 : ℝ) ∨ ((N-m : ℕ) : ℝ) ≤ (N : ℝ)^(3/5 : ℝ)),
          ((m : ℝ)*((N-m : ℕ) : ℝ))^(1/2-η)/(N : ℝ)^2 * L m * L (N-m)
      0 ≤ A ∧ A ≤ 11*(N : ℝ)^(-3/5-(8/5)*η)*Real.log (N : ℝ)) := by
  classical
  dsimp only
  intro N hN η hη hη'
  let X := (N:ℝ)^(3/5:ℝ)
  let L := ArithmeticFunction.vonMangoldt
  let V (n : ℕ) : ℝ := if (n:ℝ)≤X then L n else 0
  let G := (X*(N:ℝ))^(1/2-η)/(N:ℝ)^2
  let W (n : ℕ) := ((n:ℝ)*((N-n:ℕ):ℝ))^(1/2-η)/(N:ℝ)^2
  have hN' : (2:ℝ)≤N := by exact_mod_cast hN
  have hnpos : 0<(N:ℝ) := by linarith
  have hX : 0≤X := by dsimp [X]; positivity
  have hG : 0≤G := by dsimp [G]; positivity
  have hlog : 0≤Real.log N := Real.log_nonneg (by linarith)
  have hL (n : ℕ) : 0≤L n := ArithmeticFunction.vonMangoldt_nonneg
  have hV (n : ℕ) : 0≤V n := by dsimp [V]; split_ifs <;> simp_all only [le_refl]
  have upperL (n : ℕ) (hn : n≤N) : L n ≤ Real.log N := by
    by_cases he : n=0
    · subst n; simpa [L] using hlog
    · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hn))
  have mass : ∑ n ∈ range (N+1), V n ≤ (11/2)*X := by
    change ∑ n ∈ range (N+1), (if (n:ℝ)≤X then L n else 0) ≤ _
    rw [← sum_filter]
    have hsub : (range (N+1)).filter (fun n : ℕ => (n:ℝ)≤X) ⊆ Icc 0 ⌊X⌋₊ := by
      intro n hn
      exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_floor (mem_filter.mp hn).2⟩
    calc
      _ ≤ ∑ n ∈ Icc 0 ⌊X⌋₊, L n := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hL n)
      _ = Chebyshev.psi X := by
        rw [← insert_left_Ioc (Nat.zero_le _),sum_insert (by simp)]
        simp [L,Chebyshev.psi]
      _ ≤ (Real.log 4+4)*X := Chebyshev.psi_le_const_mul_self hX
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hX
        rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; linarith [Real.log_two_lt_d9]
  let R := (range (N+1)).filter (fun n : ℕ => (n:ℝ)≤X ∨ ((N-n:ℕ):ℝ)≤X)
  have hterm (n : ℕ) (hn : n∈R) :
      W n*L n*L (N-n) ≤ G*Real.log N*(V n+V (N-n)) := by
    obtain ⟨hr,hs⟩ := mem_filter.mp hn
    have hnN : n≤N := by have := mem_range.mp hr; omega
    have hnn : (n:ℝ)≤N := by exact_mod_cast hnN
    have hsub : ((N-n:ℕ):ℝ)≤N := by exact_mod_cast Nat.sub_le N n
    have hprod : (n:ℝ)*((N-n:ℕ):ℝ)≤X*N := by
      rcases hs with ha|hb
      · exact mul_le_mul ha hsub (by positivity) hX
      · rw [mul_comm X]
        exact mul_le_mul hnn hb (by positivity) (by positivity)
    have hw : W n≤G := div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hprod (by linarith : 0≤1/2-η)) (sq_nonneg _)
    rcases hs with ha|hb
    · have hv : V n=L n := if_pos ha
      calc
        _ ≤ G*L n*Real.log N := mul_le_mul (mul_le_mul_of_nonneg_right hw (hL n))
          (upperL _ (Nat.sub_le _ _)) (hL _) (mul_nonneg hG (hL n))
        _ ≤ _ := by rw [hv]; nlinarith only [mul_nonneg (mul_nonneg hG hlog) (hV (N-n))]
    · have hv : V (N-n)=L (N-n) := if_pos hb
      calc
        _ ≤ G*Real.log N*L (N-n) := mul_le_mul_of_nonneg_right
          (mul_le_mul hw (upperL _ hnN) (hL _) hG) (hL _)
        _ ≤ _ := by rw [hv]; nlinarith only [mul_nonneg (mul_nonneg hG hlog) (hV n)]
  have refl : ∑ n ∈ range (N+1), V (N-n) = ∑ n ∈ range (N+1), V n := by
    simpa using (Finset.sum_range_reflect V (N+1))
  change 0≤∑ n ∈ R, W n*L n*L (N-n) ∧ _
  constructor
  · exact sum_nonneg (fun n _ => mul_nonneg (mul_nonneg (by dsimp [W]; positivity) (hL _)) (hL _))
  · change ∑ n ∈ R, W n*L n*L (N-n) ≤ _
    calc
      _ ≤ ∑ n ∈ R, G*Real.log N*(V n+V (N-n)) := sum_le_sum hterm
      _ ≤ ∑ n ∈ range (N+1), G*Real.log N*(V n+V (N-n)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => mul_nonneg (mul_nonneg hG hlog) (add_nonneg (hV _) (hV _)))
      _ ≤ G*Real.log N*((11/2)*X+(11/2)*X) := by
        rw [← mul_sum,sum_add_distrib,refl]
        exact mul_le_mul_of_nonneg_left (add_le_add mass mass) (mul_nonneg hG hlog)
      _ = _ := by
        have hXN : X*(N:ℝ) = (N:ℝ)^(8/5:ℝ) := by
          rw [show (8/5:ℝ)=3/5+1 by norm_num, Real.rpow_add hnpos,Real.rpow_one]
        have hscale : G*X=(N:ℝ)^(-3/5-(8/5)*η) := by
          dsimp only [G]
          rw [hXN, ← Real.rpow_mul hnpos.le, ← Real.rpow_natCast (N:ℝ) 2, ← Real.rpow_sub hnpos]
          dsimp only [X]
          rw [← Real.rpow_add hnpos]
          congr 1
          push_cast
          ring
        rw [← hscale]; ring
