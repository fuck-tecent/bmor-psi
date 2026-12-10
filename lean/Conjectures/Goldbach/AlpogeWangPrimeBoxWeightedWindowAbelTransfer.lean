import Mathlib

private def windowStarts (d H : ℕ) (a : ℤ →₀ ℂ) : Finset ℤ :=
  a.support.biUnion fun n => (Finset.range H).image fun j : ℕ => n - (d : ℤ) * (j : ℤ)

private lemma window_term_eq_zero {d H : ℕ} {a : ℤ →₀ ℂ} {s : ℤ}
    (hs : s ∉ windowStarts d H a) {j : ℕ} (hj : j < H) :
    a (s + (d : ℤ) * (j : ℤ)) = 0 := by
  by_contra hne
  apply hs
  refine Finset.mem_biUnion.mpr ⟨s + (d : ℤ) * (j : ℤ), Finsupp.mem_support_iff.mpr hne, ?_⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, add_sub_cancel_right _ _⟩

private lemma prefix_eq_zero {d H K : ℕ} {a : ℤ →₀ ℂ} {s : ℤ}
    (hK : K ≤ H) (hs : s ∉ windowStarts d H a) :
    ∑ j ∈ Finset.range K, a (s + (d : ℤ) * (j : ℤ)) = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  exact window_term_eq_zero hs (lt_of_lt_of_le (Finset.mem_range.mp hj) hK)

private lemma weighted_eq_zero {d H : ℕ} {a : ℤ →₀ ℂ} {w : ℤ → ℂ} {s : ℤ}
    (hs : s ∉ windowStarts d H a) :
    ∑ j ∈ Finset.range H, w (s + (d : ℤ) * (j : ℤ)) * a (s + (d : ℤ) * (j : ℤ)) = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [window_term_eq_zero hs (Finset.mem_range.mp hj), mul_zero]

private lemma l2_add_le (T : Finset ℤ) (f g : ℤ → ℝ) :
    √(∑ s ∈ T, (f s + g s) ^ 2) ≤
      √(∑ s ∈ T, f s ^ 2) + √(∑ s ∈ T, g s ^ 2) := by
  have hA : 0 ≤ ∑ s ∈ T, f s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∑ s ∈ T, g s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfg : ∑ s ∈ T, f s * g s ≤
      √(∑ s ∈ T, f s ^ 2) * √(∑ s ∈ T, g s ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt T f g
  have hexp : ∑ s ∈ T, (f s + g s) ^ 2 =
      ∑ s ∈ T, f s ^ 2 + ∑ s ∈ T, g s ^ 2 + 2 * ∑ s ∈ T, f s * g s := by
    calc
      ∑ s ∈ T, (f s + g s) ^ 2
          = ∑ s ∈ T, (f s ^ 2 + g s ^ 2 + 2 * f s * g s) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            ring
      _ = ∑ s ∈ T, f s ^ 2 + ∑ s ∈ T, g s ^ 2 + ∑ s ∈ T, 2 * f s * g s := by
            simp_rw [Finset.sum_add_distrib]
      _ = ∑ s ∈ T, f s ^ 2 + ∑ s ∈ T, g s ^ 2 + 2 * ∑ s ∈ T, f s * g s := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            ring
  have hsqexp :
      (√(∑ s ∈ T, f s ^ 2) + √(∑ s ∈ T, g s ^ 2)) ^ 2 =
        ∑ s ∈ T, f s ^ 2 + 2 * √(∑ s ∈ T, f s ^ 2) * √(∑ s ∈ T, g s ^ 2) +
          ∑ s ∈ T, g s ^ 2 := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hle : ∑ s ∈ T, (f s + g s) ^ 2 ≤
      (√(∑ s ∈ T, f s ^ 2) + √(∑ s ∈ T, g s ^ 2)) ^ 2 := by
    rw [hexp, hsqexp]
    have h2 : 2 * ∑ s ∈ T, f s * g s ≤
        2 * √(∑ s ∈ T, f s ^ 2) * √(∑ s ∈ T, g s ^ 2) := by
      have := mul_le_mul_of_nonneg_left hfg (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    linarith
  have hnn : 0 ≤ √(∑ s ∈ T, f s ^ 2) + √(∑ s ∈ T, g s ^ 2) :=
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  calc
    √(∑ s ∈ T, (f s + g s) ^ 2)
        ≤ √((√(∑ s ∈ T, f s ^ 2) + √(∑ s ∈ T, g s ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt hle
    _ = √(∑ s ∈ T, f s ^ 2) + √(∑ s ∈ T, g s ^ 2) := Real.sqrt_sq hnn

private lemma l2_smul (T : Finset ℤ) (c : ℝ) (f : ℤ → ℝ) :
    √(∑ s ∈ T, (c * f s) ^ 2) = |c| * √(∑ s ∈ T, f s ^ 2) := by
  have hsum : ∑ s ∈ T, (c * f s) ^ 2 = c ^ 2 * ∑ s ∈ T, f s ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma l2_sum_le (T : Finset ℤ) (F : ℕ → ℤ → ℝ) :
    ∀ n : ℕ,
      √(∑ s ∈ T, (∑ k ∈ Finset.range n, F k s) ^ 2) ≤
        ∑ k ∈ Finset.range n, √(∑ s ∈ T, (F k s) ^ 2) := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    refine (l2_add_le T (fun s => ∑ k ∈ Finset.range n, F k s) (fun s => F n s)).trans ?_
    exact add_le_add ih le_rfl

private lemma l2_mono (T : Finset ℤ) (f g : ℤ → ℝ)
    (hf : ∀ s ∈ T, 0 ≤ f s) (hfg : ∀ s ∈ T, f s ≤ g s) :
    ∑ s ∈ T, f s ^ 2 ≤ ∑ s ∈ T, g s ^ 2 := by
  refine Finset.sum_le_sum fun s hs => ?_
  have hg : 0 ≤ g s := le_trans (hf s hs) (hfg s hs)
  exact (sq_le_sq₀ (hf s hs) hg).2 (hfg s hs)

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxWeightedWindowAbelTransfer : (by
  classical
  exact
    ∀ (d H : ℕ) (a : ℤ →₀ ℂ) (w : ℤ → ℂ) (M V E : ℝ),
      0 < d → 0 ≤ M → 0 ≤ V → 0 ≤ E →
      (∀ s : ℤ, ‖w s‖ ≤ M ∧ ‖w (s+(d : ℤ))-w s‖ ≤ V) →
      (∀ K : ℕ, K ≤ H →
        (∑' s : ℤ, ‖∑ j ∈ Finset.range K, a (s+(d : ℤ)*(j : ℤ))‖^2) ≤ E) →
      (∑' s : ℤ, ‖∑ j ∈ Finset.range H, w (s+(d : ℤ)*(j : ℤ)) *
        a (s+(d : ℤ)*(j : ℤ))‖^2) ≤ (M+(H : ℝ)*V)^2*E) := by
  classical
  intro d H a w M V E _hd hM hV hE hw hpref
  by_cases hH : H = 0
  · subst hH
    have hz : ∀ s : ℤ,
        ‖∑ j ∈ Finset.range 0, w (s + (d : ℤ) * (j : ℤ)) *
          a (s + (d : ℤ) * (j : ℤ))‖ ^ 2 = 0 := by
      intro s
      simp
    simp_rw [hz]
    simp
    exact mul_nonneg (sq_nonneg _) hE
  · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
    let T := windowStarts d H a
    let pref : ℕ → ℤ → ℝ := fun K s =>
      ‖∑ j ∈ Finset.range K, a (s + (d : ℤ) * (j : ℤ))‖
    let Sw : ℤ → ℝ := fun s =>
      ‖∑ j ∈ Finset.range H, w (s + (d : ℤ) * (j : ℤ)) *
        a (s + (d : ℤ) * (j : ℤ))‖
    let maj : ℤ → ℝ := fun s =>
      M * pref H s + ∑ i ∈ Finset.range (H - 1), V * pref (i + 1) s
    have habel : ∀ s : ℤ,
        ∑ j ∈ Finset.range H, w (s + (d : ℤ) * (j : ℤ)) * a (s + (d : ℤ) * (j : ℤ)) =
          w (s + (d : ℤ) * ((H - 1 : ℕ) : ℤ)) *
            (∑ j ∈ Finset.range H, a (s + (d : ℤ) * (j : ℤ))) -
          ∑ i ∈ Finset.range (H - 1),
            (w (s + (d : ℤ) * ((i + 1 : ℕ) : ℤ)) - w (s + (d : ℤ) * (i : ℤ))) *
              (∑ j ∈ Finset.range (i + 1), a (s + (d : ℤ) * (j : ℤ))) := by
      intro s
      simpa [smul_eq_mul] using
        Finset.sum_range_by_parts
          (fun j : ℕ => w (s + (d : ℤ) * (j : ℤ)))
          (fun j : ℕ => a (s + (d : ℤ) * (j : ℤ))) H
    have hnorm : ∀ s : ℤ, Sw s ≤ maj s := by
      intro s
      dsimp [Sw, maj, pref]
      rw [habel s]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      refine add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_right
          (hw (s + (d : ℤ) * ((H - 1 : ℕ) : ℤ))).1 (norm_nonneg _)
      · refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun i _hi => ?_
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hstep :
            s + (d : ℤ) * ((i + 1 : ℕ) : ℤ) =
              s + (d : ℤ) * (i : ℤ) + (d : ℤ) := by
          rw [Nat.cast_succ, mul_add, mul_one, add_assoc]
        rw [hstep]
        exact (hw (s + (d : ℤ) * (i : ℤ))).2
    have hTS :
        ∑' s : ℤ, Sw s ^ 2 = ∑ s ∈ T, Sw s ^ 2 := by
      refine tsum_eq_sum ?_
      intro s hs
      have hz := weighted_eq_zero (w := w) hs
      simp [Sw, hz]
    have hTpref : ∀ K : ℕ, K ≤ H →
        ∑ s ∈ T, pref K s ^ 2 = ∑' s : ℤ, pref K s ^ 2 := by
      intro K hK
      refine (tsum_eq_sum ?_).symm
      intro s hs
      have hz := prefix_eq_zero (a := a) hK hs
      simp [pref, hz]
    have hprefT : ∀ K : ℕ, K ≤ H → ∑ s ∈ T, pref K s ^ 2 ≤ E := by
      intro K hK
      rw [hTpref K hK]
      exact hpref K hK
    have hsqrt : ∀ K : ℕ, K ≤ H → √(∑ s ∈ T, pref K s ^ 2) ≤ √E := by
      intro K hK
      exact Real.sqrt_le_sqrt (hprefT K hK)
    have hmono : ∑ s ∈ T, Sw s ^ 2 ≤ ∑ s ∈ T, maj s ^ 2 := by
      refine l2_mono T Sw maj (fun s _ => norm_nonneg _) (fun s _ => hnorm s)
    have hmaj_l2 :
        √(∑ s ∈ T, maj s ^ 2) ≤
          √(∑ s ∈ T, (M * pref H s) ^ 2) +
            √(∑ s ∈ T, (∑ i ∈ Finset.range (H - 1), V * pref (i + 1) s) ^ 2) := by
      simpa [maj] using
        l2_add_le T (fun s => M * pref H s)
          (fun s => ∑ i ∈ Finset.range (H - 1), V * pref (i + 1) s)
    have hMpart :
        √(∑ s ∈ T, (M * pref H s) ^ 2) ≤ M * √E := by
      rw [l2_smul, abs_of_nonneg hM]
      exact mul_le_mul_of_nonneg_left (hsqrt H le_rfl) hM
    have hVpart :
        √(∑ s ∈ T, (∑ i ∈ Finset.range (H - 1), V * pref (i + 1) s) ^ 2) ≤
          (H : ℝ) * (V * √E) := by
      refine (l2_sum_le T (fun i s => V * pref (i + 1) s) (H - 1)).trans ?_
      have hterm : ∑ i ∈ Finset.range (H - 1),
            √(∑ s ∈ T, (V * pref (i + 1) s) ^ 2) ≤
          ∑ i ∈ Finset.range (H - 1), V * √E := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [l2_smul, abs_of_nonneg hV]
        have hiH : i + 1 ≤ H := by
          have hlt : i < H - 1 := Finset.mem_range.mp hi
          omega
        exact mul_le_mul_of_nonneg_left (hsqrt (i + 1) hiH) hV
      have hconst :
          ∑ _i ∈ Finset.range (H - 1), V * √E =
            ((H - 1 : ℕ) : ℝ) * (V * √E) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hleH : ((H - 1 : ℕ) : ℝ) * (V * √E) ≤ (H : ℝ) * (V * √E) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le H 1))
          (mul_nonneg hV (Real.sqrt_nonneg _))
      exact hterm.trans (hconst.trans_le hleH)
    have hmajbound :
        √(∑ s ∈ T, maj s ^ 2) ≤ (M + (H : ℝ) * V) * √E := by
      have := hmaj_l2.trans (add_le_add hMpart hVpart)
      have hre : M * √E + (H : ℝ) * (V * √E) = (M + (H : ℝ) * V) * √E := by
        ring
      exact this.trans_eq hre
    have hright : 0 ≤ (M + (H : ℝ) * V) * √E :=
      mul_nonneg
        (add_nonneg hM (mul_nonneg (Nat.cast_nonneg _) hV))
        (Real.sqrt_nonneg _)
    have hsq :
        (√(∑ s ∈ T, maj s ^ 2)) ^ 2 ≤ ((M + (H : ℝ) * V) * √E) ^ 2 :=
      (sq_le_sq₀ (Real.sqrt_nonneg _) hright).2 hmajbound
    have hmaj_sq :
        ∑ s ∈ T, maj s ^ 2 ≤ (M + (H : ℝ) * V) ^ 2 * E := by
      have hnn : 0 ≤ ∑ s ∈ T, maj s ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.sq_sqrt hnn, mul_pow, Real.sq_sqrt hE] at hsq
      exact hsq
    have hgoal :
        ∑' s : ℤ, Sw s ^ 2 ≤ (M + (H : ℝ) * V) ^ 2 * E := by
      rw [hTS]
      exact hmono.trans hmaj_sq
    simpa [Sw] using hgoal
