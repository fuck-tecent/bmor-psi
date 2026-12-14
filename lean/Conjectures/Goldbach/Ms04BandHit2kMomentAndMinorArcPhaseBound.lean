import Mathlib

theorem Conjectures.Goldbach.Ms04BandHit2kMomentAndMinorArcPhaseBound : (letI := Classical.propDecidable;
(∀ (N_pts M_ev k : ℕ) (P_norm : Fin M_ev → ℝ) (dvd_rel : Fin M_ev → Fin N_pts → Prop)
   (C0 V M0 : ℝ),
  1 ≤ k → 1 ≤ C0 → 1 ≤ V → 1 ≤ M0 →
  (∀ p : Fin M_ev, 2 ≤ P_norm p) →
  (∀ S : Finset (Fin M_ev), S.Nonempty →
    (((Finset.univ : Finset (Fin N_pts)).filter (fun z => ∀ p ∈ S, dvd_rel p z)).card : ℝ) ≤
      C0 * V / (S.prod P_norm)) →
  ((Finset.univ : Finset (Fin M_ev)).sum (fun p => 1 / P_norm p)) ≤ M0 →
  ((Finset.univ : Finset (Fin N_pts)).sum (fun z =>
    ((((Finset.univ : Finset (Fin M_ev)).filter (fun p => dvd_rel p z)).card : ℝ) ^ (2 * k)))) ≤
    C0 * V * ((((2 * k : ℕ) : ℝ) * M0) ^ (2 * k))) ∧
(∀ (t : ℝ) (N : ℕ),
  let distZ : ℝ := |t - ((⌊t + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)|
  4 * distZ ≤ ‖(1 : ℂ) - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))‖ ∧
  2 * distZ *
    ‖(Finset.Icc (1 : ℕ) N).sum
      (fun n : ℕ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((t * (n : ℝ) : ℝ) : ℂ))))‖ ≤ 1)) := by
  refine ⟨?_, ?_⟩
  · intro N_pts M_ev k P_norm dvd_rel C0 V M0 hk hC0 hV hM0 hP hS hM
    have hPpos : ∀ p, 0 < P_norm p := fun p => by linarith [hP p]
    have hw0 : ∀ p, 0 ≤ 1 / P_norm p := fun p => le_of_lt (one_div_pos.2 (hPpos p))
    -- G bound
    have hG : ∀ n : ℕ, (Finset.univ : Finset (Fin n → Fin M_ev)).sum
        (fun f => ((Finset.univ : Finset (Fin n)).image f).prod (fun p => 1 / P_norm p)) ≤ ((n : ℝ) * M0) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← (Fin.consEquiv fun _ => Fin M_ev).sum_comp, Fintype.sum_prod_type]
        have himg : ∀ (a : Fin M_ev) (f : Fin n → Fin M_ev),
            (Finset.univ : Finset (Fin (n+1))).image ((Fin.consEquiv fun _ => Fin M_ev) (a, f)) =
              insert a ((Finset.univ : Finset (Fin n)).image f) := by
          intro a f
          ext q
          simp [Fin.consEquiv, Fin.exists_fin_succ, eq_comm]
        simp only [himg]
        rw [Finset.sum_comm]
        have hstep : ∀ f : Fin n → Fin M_ev, (Finset.univ : Finset (Fin M_ev)).sum
            (fun a => (insert a ((Finset.univ : Finset (Fin n)).image f)).prod (fun p => 1 / P_norm p)) ≤
            ((n : ℝ) + M0) * ((Finset.univ : Finset (Fin n)).image f).prod (fun p => 1 / P_norm p) := by
          intro f
          set W := ((Finset.univ : Finset (Fin n)).image f).prod (fun p => 1 / P_norm p) with hW
          have hW0 : 0 ≤ W := Finset.prod_nonneg fun p _ => hw0 p
          have h1 : ∀ a, (insert a ((Finset.univ : Finset (Fin n)).image f)).prod (fun p => 1 / P_norm p) ≤
              (if a ∈ (Finset.univ : Finset (Fin n)).image f then (1:ℝ) else 0) * W + (1 / P_norm a) * W := by
            intro a
            by_cases ha : a ∈ (Finset.univ : Finset (Fin n)).image f
            · rw [Finset.insert_eq_of_mem ha, if_pos ha]
              nlinarith [hw0 a]
            · rw [Finset.prod_insert ha, if_neg ha, zero_mul, zero_add]
          refine (Finset.sum_le_sum fun a _ => h1 a).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_boole]
          have hc : (((Finset.univ : Finset (Fin M_ev)).filter
              (fun a => a ∈ (Finset.univ : Finset (Fin n)).image f)).card : ℝ) ≤ n := by
            have := Finset.card_le_card (Finset.filter_subset
              (fun a => a ∈ (Finset.univ : Finset (Fin n)).image f) (Finset.univ : Finset (Fin M_ev)))
            have h2 : (Finset.univ.filter (fun a => a ∈ (Finset.univ : Finset (Fin n)).image f)) =
                (Finset.univ : Finset (Fin n)).image f := by
              ext a; simp
            rw [h2]
            have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f)
            rw [Finset.card_univ, Fintype.card_fin] at this
            exact_mod_cast this
          nlinarith
        calc _ ≤ (Finset.univ : Finset (Fin n → Fin M_ev)).sum (fun f =>
              ((n : ℝ) + M0) * ((Finset.univ : Finset (Fin n)).image f).prod (fun p => 1 / P_norm p)) :=
              Finset.sum_le_sum fun f _ => hstep f
          _ = ((n : ℝ) + M0) * (Finset.univ : Finset (Fin n → Fin M_ev)).sum
              (fun f => ((Finset.univ : Finset (Fin n)).image f).prod (fun p => 1 / P_norm p)) := by
              rw [Finset.mul_sum]
          _ ≤ ((n : ℝ) + M0) * ((n : ℝ) * M0) ^ n := by
              apply mul_le_mul_of_nonneg_left ih; positivity
          _ ≤ (((n + 1 : ℕ) : ℝ) * M0) * (((n + 1 : ℕ) : ℝ) * M0) ^ n := by
              push_cast
              apply mul_le_mul (by nlinarith) (pow_le_pow_left₀ (by positivity) (by nlinarith) n)
                (by positivity) (by positivity)
          _ = _ := by rw [pow_succ']
    classical
    have hbound : ∀ f : Fin (2 * k) → Fin M_ev, (Finset.univ : Finset (Fin N_pts)).sum
        (fun z => (Finset.univ : Finset (Fin (2 * k))).prod (fun i => if dvd_rel (f i) z then (1:ℝ) else 0)) ≤
        C0 * V * ((Finset.univ : Finset (Fin (2 * k))).image f).prod (fun p => 1 / P_norm p) := by
      intro f
      have hne : ((Finset.univ : Finset (Fin (2 * k))).image f).Nonempty :=
        ⟨f ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have h1 := hS _ hne
      rw [Finset.prod_div_distrib, Finset.prod_const_one, mul_one_div]
      refine le_trans (le_of_eq ?_) h1
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.prod_boole]
      by_cases h : ∀ p ∈ (Finset.univ : Finset (Fin (2 * k))).image f, dvd_rel p z
      · rw [if_pos h, if_pos (fun i _ => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      · rw [if_neg h, if_neg]
        intro h'
        apply h
        intro p hp
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
        exact h' i (Finset.mem_univ _)
    calc _ = (Finset.univ : Finset (Fin N_pts)).sum (fun z => (Finset.univ : Finset (Fin (2 * k) → Fin M_ev)).sum
          (fun f => (Finset.univ : Finset (Fin (2 * k))).prod (fun i => if dvd_rel (f i) z then (1:ℝ) else 0))) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.natCast_card_filter, Fintype.sum_pow]
      _ = (Finset.univ : Finset (Fin (2 * k) → Fin M_ev)).sum (fun f => (Finset.univ : Finset (Fin N_pts)).sum
          (fun z => (Finset.univ : Finset (Fin (2 * k))).prod (fun i => if dvd_rel (f i) z then (1:ℝ) else 0))) :=
          Finset.sum_comm
      _ ≤ (Finset.univ : Finset (Fin (2 * k) → Fin M_ev)).sum (fun f =>
          C0 * V * ((Finset.univ : Finset (Fin (2 * k))).image f).prod (fun p => 1 / P_norm p)) :=
          Finset.sum_le_sum fun f _ => hbound f
      _ = C0 * V * (Finset.univ : Finset (Fin (2 * k) → Fin M_ev)).sum (fun f =>
          ((Finset.univ : Finset (Fin (2 * k))).image f).prod (fun p => 1 / P_norm p)) := by
          rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hG _) (by positivity)
  · intro t N distZ
    have hm1 := Int.floor_le (t + 1/2)
    have hm2 := Int.lt_floor_add_one (t + 1/2)
    have hd : distZ = |t - ((⌊t + (1 / 2 : ℝ)⌋ : ℤ) : ℝ)| := rfl
    generalize ⌊t + (1 / 2 : ℝ)⌋ = m at hm1 hm2 hd
    set s := t - (m : ℝ) with hsdef
    have hs1 : -(1/2) ≤ s := by linarith
    have hs2 : s < 1/2 := by linarith
    have hsin : 2 * |s| ≤ |Real.sin (Real.pi * s)| := by
      rcases le_or_gt 0 s with h | h
      · have := Real.mul_le_sin (x := Real.pi * s) (by positivity) (by nlinarith [Real.pi_pos])
        rw [abs_of_nonneg h]
        have hp := Real.pi_pos
        calc 2 * s = 2 / Real.pi * (Real.pi * s) := by field_simp
          _ ≤ _ := this
          _ ≤ _ := le_abs_self _
      · have := Real.mul_le_sin (x := Real.pi * (-s)) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        rw [abs_of_neg h]
        have hp := Real.pi_pos
        rw [mul_neg, Real.sin_neg] at this
        calc 2 * (-s) = 2 / Real.pi * -(Real.pi * s) := by field_simp
          _ ≤ _ := this
          _ ≤ _ := neg_le_abs _
    have hsint : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * s)| := by
      have : Real.pi * t = Real.pi * s + m * Real.pi := by rw [hsdef]; ring
      rw [this, Real.sin_add_int_mul_pi, abs_mul]
      simp
    set z := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) with hz
    have hnz : ‖(1 : ℂ) - z‖ = 2 * |Real.sin (Real.pi * t)| := by
      have : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_sub_rev, hz, this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs, show 2 * Real.pi * t / 2 = Real.pi * t by ring]
      norm_num
    have hA : 4 * distZ ≤ ‖(1 : ℂ) - z‖ := by
      rw [hnz, hsint, hd]; linarith
    refine ⟨hA, ?_⟩
    have hz1 : ‖z‖ = 1 := by
      rw [hz, show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hterm : ∀ n : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((t * (n : ℝ) : ℝ) : ℂ))) = z ^ n := by
      intro n
      rw [hz, ← Complex.exp_nat_mul]
      congr 1
      push_cast; ring
    simp only [hterm]
    have hgeo : ∀ N : ℕ, (z - 1) * (Finset.Icc (1 : ℕ) N).sum (fun n => z ^ n) = z ^ (N + 1) - z := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
        ring
    have h2 : ‖z - 1‖ * ‖(Finset.Icc (1 : ℕ) N).sum (fun n => z ^ n)‖ ≤ 2 := by
      rw [← norm_mul, hgeo]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, hz1]; norm_num
    rw [norm_sub_rev] at hA
    have h0 : 0 ≤ distZ := by rw [hd]; exact abs_nonneg _
    have h3 : 0 ≤ ‖(Finset.Icc (1 : ℕ) N).sum (fun n => z ^ n)‖ := norm_nonneg _
    nlinarith
