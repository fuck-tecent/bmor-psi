import Mathlib

theorem Conjectures.Goldbach.Ms02CrtBoxTvAndSharedPairFp2Covariance : (letI := Classical.propDecidable;
(∀ (N q : ℕ) [NeZero q] (Phi : ℤ × ℤ → ℂ) (M : ℝ),
  1 ≤ N → 0 ≤ M →
  (∀ z : ℤ × ℤ, ‖Phi z‖ ≤ M) →
  (∀ x y u v : ℤ, Int.ModEq (q : ℤ) x u → Int.ModEq (q : ℤ) y v → Phi (x, y) = Phi (u, v)) →
  ‖(1 / (((N : ℝ) ^ 2 : ℝ) : ℂ)) *
      (Finset.Icc 1 N).sum (fun x => (Finset.Icc 1 N).sum (fun d => Phi ((x : ℤ), (d : ℤ)))) -
    (1 / (((q : ℝ) ^ 2 : ℝ) : ℂ)) *
      (Finset.univ : Finset (ZMod q × ZMod q)).sum (fun z => Phi ((z.1.val : ℤ), (z.2.val : ℤ)))‖ ≤
    ((q : ℝ) / (N : ℝ)) * M) ∧
(∀ (p k : ℕ) [NeZero p] (t : Fin k → ℝ),
  p.Prime → 2 ≤ k → k < p →
  let Z_p : ZMod p × ZMod p → ℝ := fun z =>
    Finset.univ.sum (fun j : Fin k =>
      t j * ((if z.1 + (j.val : ZMod p) * z.2 = 0 then (1 : ℝ) else 0) - 1 / (p : ℝ)))
  (Finset.univ : Finset (ZMod p × ZMod p)).sum Z_p = 0 ∧
  (1 / ((p : ℝ) ^ 2)) * (Finset.univ : Finset (ZMod p × ZMod p)).sum (fun z => (Z_p z) ^ 2) =
    (1 / (p : ℝ) - 1 / ((p : ℝ) ^ 2)) * (Finset.univ.sum (fun j : Fin k => (t j) ^ 2)))) := by
  refine ⟨?_, ?_⟩
  · intro N q _ Phi M hN hM hPhi hper
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    let ψ : ZMod q → ZMod q → ℂ := fun r s => Phi ((r.val : ℤ), (s.val : ℤ))
    have hcast : ∀ x : ℕ, Int.ModEq (q : ℤ) (x : ℤ) (((x : ZMod q).val : ℕ) : ℤ) := by
      intro x
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    have hPsi : ∀ x d : ℕ, Phi ((x : ℤ), (d : ℤ)) = ψ (x : ZMod q) (d : ZMod q) :=
      fun x d => hper _ _ _ _ (hcast x) (hcast d)
    let a : ZMod q → ℕ := fun r => ((Finset.Icc 1 N : Finset ℕ).filter (fun x : ℕ => (x : ZMod q) = r)).card
    have hfib : ∀ F : ZMod q → ℂ, (Finset.Icc 1 N).sum (fun x => F (x : ZMod q)) =
        (Finset.univ : Finset (ZMod q)).sum (fun r => (a r : ℂ) * F r) := by
      intro F
      rw [← Finset.sum_fiberwise (Finset.Icc 1 N) (fun x => (x : ZMod q))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_congr rfl (fun x hx => congrArg F (Finset.mem_filter.mp hx).2),
        Finset.sum_const, nsmul_eq_mul]
    have hdouble : (Finset.Icc 1 N).sum (fun x => (Finset.Icc 1 N).sum
        (fun d => Phi ((x : ℤ), (d : ℤ)))) =
        (Finset.univ : Finset (ZMod q)).sum (fun r => (Finset.univ : Finset (ZMod q)).sum (fun s =>
          (((a r : ℝ) * (a s : ℝ) : ℝ) : ℂ) * ψ r s)) := by
      simp only [hPsi]
      have h1 := hfib (fun r => (Finset.Icc 1 N).sum (fun d => ψ r (d : ZMod q)))
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hfib (ψ r), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      push_cast; ring
    have hsumA : (Finset.univ : Finset (ZMod q)).sum (fun r => (a r : ℝ)) = N := by
      have := Finset.card_eq_sum_card_fiberwise (s := (Finset.Icc 1 N : Finset ℕ)) (t := Finset.univ)
        (f := fun x : ℕ => (x : ZMod q)) (fun _ _ => Finset.mem_univ _)
      rw [Nat.card_Icc, add_tsub_cancel_right] at this
      exact_mod_cast this.symm
    have hlow : ∀ r : ZMod q, N / q ≤ a r := by
      intro r
      let rep : ℕ := if r.val = 0 then q else r.val
      have hrep1 : 1 ≤ rep := by
        simp only [rep]; split_ifs with h
        · omega
        · omega
      have hrepq : rep ≤ q := by
        simp only [rep]; split_ifs with h
        · exact le_rfl
        · exact (ZMod.val_lt r).le
      have hrepr : (rep : ZMod q) = r := by
        simp only [rep]; split_ifs with h
        · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero r).mp h).symm
        · exact ZMod.natCast_zmod_val r
      have := Finset.card_le_card_of_injOn (fun j => j * q + rep) (s := Finset.range (N / q))
        (t := (Finset.Icc 1 N : Finset ℕ).filter (fun x : ℕ => (x : ZMod q) = r)) ?_ ?_
      · simpa using this
      · intro j hj
        have hj' : j < N / q := by simpa using hj
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have h1 : (j + 1) * q ≤ (N / q) * q := Nat.mul_le_mul_right _ hj'
        have h2 := Nat.div_mul_le_self N q
        have h3 : (j + 1) * q = j * q + q := by ring
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        · push_cast
          rw [ZMod.natCast_self, mul_zero, zero_add, hrepr]
      · intro j1 _ j2 _ h
        simp only [add_left_inj] at h
        exact Nat.eq_of_mul_eq_mul_right hq h
    have hupp : ∀ r : ZMod q, a r ≤ N / q + 1 := by
      intro r
      have := Finset.card_le_card_of_injOn (fun x => (x - 1) / q)
        (s := (Finset.Icc 1 N : Finset ℕ).filter (fun x : ℕ => (x : ZMod q) = r))
        (t := Finset.range (N / q + 1)) ?_ ?_
      · simpa using this
      · intro x hx
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hx2 := Finset.mem_Icc.mp hx'.1
        simp only [Finset.mem_coe, Finset.mem_range]
        have : (x - 1) / q ≤ N / q := Nat.div_le_div_right (by omega)
        omega
      · intro x1 hx1 x2 hx2 h
        have hx1' := Finset.mem_filter.mp (Finset.mem_coe.mp hx1)
        have hx2' := Finset.mem_filter.mp (Finset.mem_coe.mp hx2)
        have hb1 := Finset.mem_Icc.mp hx1'.1
        have hb2 := Finset.mem_Icc.mp hx2'.1
        simp only at h
        have hm : Nat.ModEq q x1 x2 := by
          rw [← ZMod.natCast_eq_natCast_iff, hx1'.2, hx2'.2]
        have hm1 : Nat.ModEq q (x1 - 1) (x2 - 1) := by
          have e1 : x1 - 1 + 1 = x1 := by omega
          have e2 : x2 - 1 + 1 = x2 := by omega
          rw [← e1, ← e2] at hm
          exact Nat.ModEq.add_right_cancel' 1 hm
        have e1 := Nat.div_add_mod (x1 - 1) q
        have e2 := Nat.div_add_mod (x2 - 1) q
        unfold Nat.ModEq at hm1
        rw [h, hm1] at e1
        have : x1 - 1 = x2 - 1 := e1.symm.trans e2
        omega
    have hab : ∀ r : ZMod q, a r = N / q ∨ a r = N / q + 1 := by
      intro r; have := hlow r; have := hupp r; omega
    -- real arithmetic
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    set K : ℕ := N / q with hK
    have hdm := Nat.div_add_mod N q
    have hml := Nat.mod_lt N hq
    set S : ℝ := (N : ℝ) - (q : ℝ) * (K : ℝ) with hS
    have hS0 : 0 ≤ S := by
      have : q * K ≤ N := by rw [hK]; exact Nat.mul_div_le N q
      have : ((q * K : ℕ) : ℝ) ≤ N := by exact_mod_cast this
      push_cast at this; linarith
    have hSq : S ≤ q := by
      have : N < q * K + q := by rw [hK]; omega
      have : (N : ℝ) < ((q * K + q : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hper_r : ∀ r : ZMod q, |(a r : ℝ) * q - N| =
        ((a r : ℝ) - K) * (q - S) + ((K : ℝ) + 1 - (a r : ℝ)) * S := by
      intro r
      rcases hab r with h | h
      · rw [h]
        rw [abs_of_nonpos (by rw [hS] at hS0; nlinarith)]
        rw [hS]; ring
      · rw [h]; push_cast
        rw [abs_of_nonneg (by rw [hS] at hSq; nlinarith)]
        rw [hS]; ring
    have hE : (Finset.univ : Finset (ZMod q)).sum (fun r => |(a r : ℝ) * q - N|) =
        2 * S * (q - S) := by
      simp only [hper_r]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, hsumA, Finset.sum_const, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, nsmul_eq_mul]
      rw [hS]
      ring
    have hterm : ∀ r s : ZMod q,
        |(a r : ℝ) * (a s : ℝ) / (N : ℝ) ^ 2 - 1 / (q : ℝ) ^ 2| ≤
        (|(a r : ℝ) * q - N| * ((a s : ℝ) * q) + N * |(a s : ℝ) * q - N|) /
          ((N : ℝ) ^ 2 * (q : ℝ) ^ 2) := by
      intro r s
      rw [show (a r : ℝ) * (a s : ℝ) / (N : ℝ) ^ 2 - 1 / (q : ℝ) ^ 2 =
        (((a r : ℝ) * q - N) * ((a s : ℝ) * q) + N * ((a s : ℝ) * q - N)) /
          ((N : ℝ) ^ 2 * (q : ℝ) ^ 2) by field_simp; ring]
      rw [abs_div, abs_of_pos (mul_pos (pow_pos hNR 2) (pow_pos hqR 2))]
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (_ - _) (_ * _), abs_mul (N : ℝ), abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hqR.le : (0:ℝ) ≤ (a s : ℝ) * q),
        abs_of_nonneg hNR.le]
    have hbig : (Finset.univ : Finset (ZMod q)).sum (fun r => (Finset.univ : Finset (ZMod q)).sum
        (fun s => |(a r : ℝ) * (a s : ℝ) / (N : ℝ) ^ 2 - 1 / (q : ℝ) ^ 2|)) ≤ (q : ℝ) / (N : ℝ) := by
      refine (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hterm r s).trans ?_
      have hrow : ∀ r : ZMod q, (Finset.univ : Finset (ZMod q)).sum (fun s =>
          (|(a r : ℝ) * q - N| * ((a s : ℝ) * q) + N * |(a s : ℝ) * q - N|) /
            ((N : ℝ) ^ 2 * (q : ℝ) ^ 2)) =
          (|(a r : ℝ) * q - N| * ((N : ℝ) * q) + N * (2 * S * (q - S))) /
            ((N : ℝ) ^ 2 * (q : ℝ) ^ 2) := by
        intro r
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.sum_mul, hsumA, hE]
      rw [Finset.sum_congr rfl (fun r _ => hrow r), ← Finset.sum_div, Finset.sum_add_distrib,
        ← Finset.sum_mul, hE, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      rw [div_le_div_iff₀ (mul_pos (pow_pos hNR 2) (pow_pos hqR 2)) hNR]
      have : 4 * S * (q - S) ≤ (q : ℝ) ^ 2 := by nlinarith [sq_nonneg ((q : ℝ) - 2 * S)]
      have hNq : 0 < (N : ℝ) * q := mul_pos hNR hqR
      nlinarith [mul_le_mul_of_nonneg_left this (le_of_lt (mul_pos hNq hNq))]
    rw [hdouble, Fintype.sum_prod_type]
    have hexpr : (1 / (((N : ℝ) ^ 2 : ℝ) : ℂ)) * (Finset.univ : Finset (ZMod q)).sum (fun r =>
        (Finset.univ : Finset (ZMod q)).sum (fun s => (((a r : ℝ) * (a s : ℝ) : ℝ) : ℂ) * ψ r s)) -
        (1 / (((q : ℝ) ^ 2 : ℝ) : ℂ)) * (Finset.univ : Finset (ZMod q)).sum (fun r =>
        (Finset.univ : Finset (ZMod q)).sum (fun s => Phi ((r.val : ℤ), (s.val : ℤ)))) =
        (Finset.univ : Finset (ZMod q)).sum (fun r => (Finset.univ : Finset (ZMod q)).sum (fun s =>
          (((a r : ℝ) * (a s : ℝ) / (N : ℝ) ^ 2 - 1 / (q : ℝ) ^ 2 : ℝ) : ℂ) * ψ r s)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [ψ]
      push_cast
      ring
    rw [hexpr]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun r _ => norm_sum_le _ _).trans ?_
    have h3 : ∀ r s : ZMod q, ‖(((a r : ℝ) * (a s : ℝ) / (N : ℝ) ^ 2 - 1 / (q : ℝ) ^ 2 : ℝ) : ℂ) *
        ψ r s‖ ≤ |(a r : ℝ) * (a s : ℝ) / (N : ℝ) ^ 2 - 1 / (q : ℝ) ^ 2| * M := by
      intro r s
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hPhi _) (abs_nonneg _)
    refine (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => h3 r s).trans ?_
    simp only [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hbig hM
  · intro p k _ t hp hk hkp
    haveI := Fact.mk hp
    let ind : Fin k → ZMod p × ZMod p → ℝ := fun j z =>
      if z.1 + (j.val : ZMod p) * z.2 = 0 then (1 : ℝ) else 0
    have hcard : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card]; push_cast; ring
    have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have F1 : ∀ j : Fin k, (Finset.univ : Finset (ZMod p × ZMod p)).sum (ind j) = p := by
      intro j
      rw [← Finset.univ_product_univ, Finset.sum_product_right]
      have : ∀ z2 : ZMod p, (Finset.univ : Finset (ZMod p)).sum (fun z1 => ind j (z1, z2)) = 1 := by
        intro z2
        have : ∀ z1 : ZMod p, ind j (z1, z2) = if z1 = -((j.val : ZMod p) * z2) then 1 else 0 := by
          intro z1
          simp only [ind]
          congr 1
          exact propext ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h]; ring⟩
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      calc _ = (Finset.univ : Finset (ZMod p)).sum (fun _ => (1:ℝ)) :=
            Finset.sum_congr rfl fun z2 _ => this z2
        _ = p := by simp
    have hinj : ∀ j j' : Fin k, (j.val : ZMod p) = (j'.val : ZMod p) → j = j' := by
      intro j j' h
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      exact Fin.ext h
    have F2 : ∀ j j' : Fin k, (Finset.univ : Finset (ZMod p × ZMod p)).sum
        (fun z => ind j z * ind j' z) = if j = j' then (p : ℝ) else 1 := by
      intro j j'
      by_cases hjj : j = j'
      · subst hjj
        rw [if_pos rfl, ← F1 j]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [ind]; split_ifs <;> norm_num
      · rw [if_neg hjj]
        have : ∀ z : ZMod p × ZMod p, ind j z * ind j' z = if z = (0, 0) then 1 else 0 := by
          intro z
          simp only [ind]
          by_cases hz : z = (0, 0)
          · subst hz; simp
          · rw [if_neg hz]
            by_cases h1 : z.1 + (j.val : ZMod p) * z.2 = 0
            · rw [if_pos h1]
              by_cases h2 : z.1 + (j'.val : ZMod p) * z.2 = 0
              · exfalso
                have h3 : ((j.val : ZMod p) - (j'.val : ZMod p)) * z.2 = 0 := by
                  linear_combination h1 - h2
                rcases mul_eq_zero.mp h3 with h4 | h4
                · exact hjj (hinj j j' (sub_eq_zero.mp h4))
                · apply hz
                  have h5 : z.1 = 0 := by rw [h4, mul_zero, add_zero] at h1; exact h1
                  exact Prod.ext h5 h4
              · rw [if_neg h2, mul_zero]
            · rw [if_neg h1, zero_mul]
        simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    intro Z_p
    have hZ' : ∀ z, Z_p z = Finset.univ.sum (fun j : Fin k => t j * (ind j z - 1 / (p : ℝ))) := by
      intro z
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ind]
      split_ifs <;> rfl
    simp only [hZ']
    refine ⟨?_, ?_⟩
    · 
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, F1, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard]
      field_simp
      ring
    · 
      have hexp : ∀ z : ZMod p × ZMod p, (Finset.univ.sum (fun j : Fin k =>
          t j * (ind j z - 1 / (p : ℝ)))) ^ 2 = Finset.univ.sum (fun j : Fin k =>
          Finset.univ.sum (fun j' : Fin k => t j * t j' *
            (ind j z * ind j' z - ind j z / p - ind j' z / p + 1 / (p : ℝ) ^ 2))) := by
        intro z
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        field_simp
        ring
      simp only [hexp]
      have hin : ∀ j j' : Fin k, (Finset.univ : Finset (ZMod p × ZMod p)).sum (fun z => t j * t j' *
            (ind j z * ind j' z - ind j z / p - ind j' z / p + 1 / (p : ℝ) ^ 2)) =
            if j = j' then t j * t j' * ((p : ℝ) - 1) else 0 := by
        intro j j'
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          F2, ← Finset.sum_div, ← Finset.sum_div, F1, F1, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, hcard]
        split_ifs <;> field_simp <;> ring
      have hin2 : ∀ j : Fin k, (Finset.univ : Finset (Fin k)).sum (fun j' =>
          (Finset.univ : Finset (ZMod p × ZMod p)).sum (fun z => t j * t j' *
            (ind j z * ind j' z - ind j z / p - ind j' z / p + 1 / (p : ℝ) ^ 2))) =
            t j * t j * ((p : ℝ) - 1) := by
        intro j
        simp only [hin, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      have key : ∀ f : ZMod p × ZMod p → Fin k → Fin k → ℝ,
          (Finset.univ : Finset (ZMod p × ZMod p)).sum (fun z => Finset.univ.sum (fun j =>
            Finset.univ.sum (fun j' => f z j j'))) = Finset.univ.sum (fun j =>
            Finset.univ.sum (fun j' => (Finset.univ : Finset (ZMod p × ZMod p)).sum
              (fun z => f z j j'))) := by
        intro f
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
      rw [key]
      simp only [hin2]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
