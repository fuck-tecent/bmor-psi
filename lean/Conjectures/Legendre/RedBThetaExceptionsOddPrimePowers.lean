import Mathlib

private lemma delta_log_eq (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log ((n : ℝ) ^ 2) -
      (2 * (n : ℝ) + 1) * Real.log ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) +
      ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1) ^ 2) =
    Real.log (1 + 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  rw [hcast, Real.log_pow, Real.log_pow, Real.log_mul hn_pos.ne' hn1_pos.ne']
  have hdiv : 1 + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  rw [hdiv, Real.log_div hn1_pos.ne' hn_pos.ne']
  norm_num
  ring

private lemma delta_H_eval (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    let H : ℝ → ℕ → ℝ := fun x k => max 0 ((k : ℝ)⁻¹ - x⁻¹)
    let val : ℝ := (n : ℝ) * H ((n : ℝ) ^ 2) m -
      (2 * (n : ℝ) + 1) * H ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) m +
      ((n : ℝ) + 1) * H (((n : ℝ) + 1) ^ 2) m
    (m ∉ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n) → val = 0) ∧
    (m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n) → 0 < val) := by
  intro H val
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
  have ha_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hb_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) + 1) := mul_pos hn_pos hn1_pos
  have hc_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
  have hmax_ge : ∀ x : ℝ, 0 < x → (m : ℝ) ≤ x → H x m = (m : ℝ)⁻¹ - x⁻¹ := fun x hx hle => by
    dsimp only [H]
    rw [max_eq_right]
    have hinv : x⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ hm_pos hle
    linarith
  have hmax_le : ∀ x : ℝ, 0 < x → x ≤ (m : ℝ) → H x m = 0 := fun x hx hle => by
    dsimp only [H]
    rw [max_eq_left]
    have hinv : (m : ℝ)⁻¹ ≤ x⁻¹ := inv_anti₀ hx hle
    linarith
  constructor
  · intro hnot
    rw [Finset.mem_Ioc] at hnot
    by_cases hle : m ≤ n ^ 2
    · have ha : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
      have hb : (m : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      have hc : (m : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      dsimp only [val]
      rw [hcast, hmax_ge _ ha_pos ha, hmax_ge _ hb_pos hb, hmax_ge _ hc_pos hc]
      field_simp [hn_pos.ne', hn1_pos.ne', hm_pos.ne']
      ring
    · have hge : (n + 1) ^ 2 ≤ m := by
        have h1 : n ^ 2 + 2 * n < m := by omega
        have h2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      have hc : ((n : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by
        have h1 : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        push_cast at h1
        exact h1
      have ha : (n : ℝ) ^ 2 ≤ (m : ℝ) := by nlinarith
      have hb : (n : ℝ) * ((n : ℝ) + 1) ≤ (m : ℝ) := by nlinarith
      dsimp only [val]
      rw [hcast, hmax_le _ ha_pos ha, hmax_le _ hb_pos hb, hmax_le _ hc_pos hc]
      ring
  · intro hmem
    rw [Finset.mem_Ioc] at hmem
    have ha_lt : (n : ℝ) ^ 2 < (m : ℝ) := by exact_mod_cast hmem.1
    have hc_lt : (m : ℝ) < ((n : ℝ) + 1) ^ 2 := by
      have h1 : m < (n + 1) ^ 2 := by
        have h2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      have h2 : (m : ℝ) < (((n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact h2
    dsimp only [val]
    rw [hcast, hmax_le _ ha_pos ha_lt.le, hmax_ge _ hc_pos hc_lt.le]
    by_cases hmid : m ≤ n * (n + 1)
    · have hb : (m : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by
        have h1 : (m : ℝ) ≤ ((n * (n + 1) : ℕ) : ℝ) := by exact_mod_cast hmid
        push_cast at h1
        exact h1
      rw [hmax_ge _ hb_pos hb]
      have hrew :
          (n : ℝ) * 0 - (2 * (n : ℝ) + 1) * ((m : ℝ)⁻¹ - ((n : ℝ) * ((n : ℝ) + 1))⁻¹) +
            ((n : ℝ) + 1) * ((m : ℝ)⁻¹ - (((n : ℝ) + 1) ^ 2)⁻¹) =
          ((m : ℝ) - (n : ℝ) ^ 2) / ((n : ℝ) * (m : ℝ)) := by
        field_simp [hn_pos.ne', hn1_pos.ne', hm_pos.ne']
        ring
      rw [hrew]
      exact div_pos (by linarith) (mul_pos hn_pos hm_pos)
    · have hb : (n : ℝ) * ((n : ℝ) + 1) ≤ (m : ℝ) := by
        have h1 : ((n * (n + 1) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show n * (n + 1) ≤ m by omega)
        push_cast at h1
        exact h1
      rw [hmax_le _ hb_pos hb]
      have hinv : (((n : ℝ) + 1) ^ 2)⁻¹ < (m : ℝ)⁻¹ := inv_strictAnti₀ hm_pos hc_lt
      nlinarith

private lemma legendreSym_pow_nat (d : ℕ) [Fact d.Prime] (p e : ℕ) :
    legendreSym d ((p ^ e : ℕ) : ℤ) = (legendreSym d (p : ℤ)) ^ e := by
  induction e with
  | zero => simp [legendreSym.at_one]
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, legendreSym.mul, ih, pow_succ]

private lemma exists_prime_mod_nonresidue {Q p e : ℕ}
    (hQ4 : 4 ∣ Q / 2) (hQ_even : 2 * (Q / 2) = Q) (hQ_ge : 4 ≤ Q)
    (hp : p.Prime) (hcop : Nat.Coprime p Q) (he : Odd e) :
    ∃ d : ℕ, d.Prime ∧ p < d ∧ d % Q = Q / 2 - 1 ∧ ¬ IsSquare ((p ^ e : ℕ) : ZMod d) := by
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hcop
    have h2Q : 2 ∣ Q := by omega
    have hg : 2 ∣ Nat.gcd 2 Q := Nat.dvd_gcd (dvd_refl 2) h2Q
    rw [hcop.gcd_eq_one] at hg
    omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp_ne2
  have : Fact p.Prime := ⟨hp⟩
  have hQhalf_pos : 1 ≤ Q / 2 := by omega
  have hcop_Qhalf : Nat.Coprime (Q / 2 - 1) Q := by
    refine Nat.coprime_iff_gcd_eq_one.mpr ?_
    by_contra hne
    obtain ⟨ℓ, hℓp, hℓg⟩ := Nat.exists_prime_and_dvd hne
    have hℓ1 : ℓ ∣ Q / 2 - 1 := hℓg.trans (Nat.gcd_dvd_left _ _)
    have hℓQ : ℓ ∣ Q := hℓg.trans (Nat.gcd_dvd_right _ _)
    have hℓ_half : ℓ ∣ Q / 2 := by
      rw [← hQ_even] at hℓQ
      rcases hℓp.dvd_mul.mp hℓQ with hℓ2 | hℓh
      · exact hℓ2.trans (dvd_trans (by norm_num : (2 : ℕ) ∣ 4) hQ4)
      · exact hℓh
    have hsub : ℓ ∣ Q / 2 - (Q / 2 - 1) := Nat.dvd_sub hℓ_half hℓ1
    have h1 : Q / 2 - (Q / 2 - 1) = 1 := by omega
    rw [h1] at hsub
    exact hℓp.not_dvd_one hsub
  have hap : ∃ ap : ℕ, Nat.Coprime ap p ∧
      ((p % 4 = 1 → legendreSym p (ap : ℤ) = -1) ∧
       (p % 4 = 3 → legendreSym p (ap : ℤ) = 1)) := by
    by_cases hp1 : p % 4 = 1
    · have hrc : ringChar (ZMod p) ≠ 2 := by
        rw [ZMod.ringChar_zmod_n]
        exact hp_ne2
      obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hrc
      have hu_ne : u ≠ 0 := fun h0 => hu (h0 ▸ ⟨0, by simp⟩)
      have hval_pos : 0 < u.val := Nat.pos_of_ne_zero fun h0 => hu_ne ((ZMod.val_eq_zero u).mp h0)
      have hval_lt : u.val < p := u.val_lt
      have hcop_u : Nat.Coprime u.val p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hval_pos hval_lt)).symm
      have hleg : legendreSym p (u.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff']
        simpa [ZMod.natCast_zmod_val] using hu
      refine ⟨u.val, hcop_u, ?_, ?_⟩
      · intro _; exact hleg
      · intro h3; omega
    · refine ⟨1, Nat.coprime_one_left p, ?_, ?_⟩
      · intro h1; exact absurd h1 hp1
      · intro _
        simp [legendreSym.at_one]
  obtain ⟨ap, hap_cop, hap_leg⟩ := hap
  let cr := Nat.chineseRemainder hcop.symm (Q / 2 - 1) ap
  have hcr_cop : Nat.Coprime cr.val (Q * p) := by
    have h1 : Nat.Coprime cr.val Q := by
      have hmod : cr.val ≡ Q / 2 - 1 [MOD Q] := cr.property.1
      rw [Nat.coprime_iff_gcd_eq_one, Nat.ModEq.gcd_eq hmod]
      exact hcop_Qhalf.gcd_eq_one
    have h2 : Nat.Coprime cr.val p := by
      have hmod : cr.val ≡ ap [MOD p] := cr.property.2
      rw [Nat.coprime_iff_gcd_eq_one, Nat.ModEq.gcd_eq hmod]
      exact hap_cop.gcd_eq_one
    exact h1.mul_right h2
  have hQp_ne : Q * p ≠ 0 := Nat.mul_ne_zero (by omega) hp.ne_zero
  obtain ⟨d, hdp_gt, hd_prime, hd_mod⟩ := Nat.forall_exists_prime_gt_and_modEq p hQp_ne hcr_cop
  have : Fact d.Prime := ⟨hd_prime⟩
  have hd_mod_Q : d % Q = Q / 2 - 1 := by
    have h1 : d ≡ cr.val [MOD Q] := hd_mod.of_dvd (dvd_mul_right Q p)
    have h2 : d ≡ Q / 2 - 1 [MOD Q] := h1.trans cr.property.1
    change d % Q = (Q / 2 - 1) % Q at h2
    have hlt : Q / 2 - 1 < Q := by omega
    rw [Nat.mod_eq_of_lt hlt] at h2
    exact h2
  have hd_mod_p : d ≡ ap [MOD p] := (hd_mod.of_dvd (dvd_mul_left p Q)).trans cr.property.2
  have hd_mod4 : d % 4 = 3 := by
    have h4Q : 4 ∣ Q := dvd_trans hQ4 ⟨2, by omega⟩
    have h1 : d % 4 = (d % Q) % 4 := (Nat.mod_mod_of_dvd d h4Q).symm
    rw [h1, hd_mod_Q]
    rcases hQ4 with ⟨t, ht⟩
    have ht1 : 1 ≤ t := by omega
    rw [ht]
    omega
  have hd_ne2 : d ≠ 2 := by omega
  have hleg_pd : legendreSym p (d : ℤ) = legendreSym p (ap : ℤ) := by
    rw [legendreSym.mod p (d : ℤ), legendreSym.mod p (ap : ℤ)]
    have hmod_nat : d % p = ap % p := hd_mod_p
    have hmod_int : ((d : ℤ) % (p : ℤ)) = ((ap : ℤ) % (p : ℤ)) := by exact_mod_cast hmod_nat
    rw [hmod_int]
  have hleg_dp : legendreSym d (p : ℤ) = -1 := by
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp4 with hp1 | hp3
    · rw [legendreSym.quadratic_reciprocity_one_mod_four hp1 hd_ne2, hleg_pd]
      exact hap_leg.1 hp1
    · rw [legendreSym.quadratic_reciprocity_three_mod_four hp3 hd_mod4, hleg_pd, hap_leg.2 hp3]
  have hleg_pe : legendreSym d ((p ^ e : ℕ) : ℤ) = -1 := by
    rw [legendreSym_pow_nat, hleg_dp, Odd.neg_one_pow he]
  rw [legendreSym.eq_neg_one_iff'] at hleg_pe
  exact ⟨d, hd_prime, hdp_gt, hd_mod_Q, hleg_pe⟩

theorem Conjectures.Legendre.RedBThetaExceptionsOddPrimePowers :
(by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    let R (q d : ℕ) (x : ℝ) : ℝ :=
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta q d m * H x m) - Real.log x / (Nat.totient q : ℝ)
    let delta (G : ℝ → ℝ) (n : ℕ) : ℝ :=
      (n : ℝ) * G ((n : ℝ) ^ 2) - (2 * (n : ℝ) + 1) * G ((n : ℝ) * (n + 1 : ℕ)) +
        ((n : ℝ) + 1) * G (((n : ℝ) + 1) ^ 2)

    ∀ n r : ℕ, 3 ≤ n → r.Prime → n ≤ r → r ≤ 2*n →
      let Q := 18480*r
      ((∃ d : ℕ, d.Prime ∧ d % Q = Q/2-1 ∧
        -delta (R Q d) n < Real.log (1+1/(n : ℝ))/(Nat.totient Q : ℝ)) ↔
        (∃ p e : ℕ, p.Prime ∧ Odd e ∧ p^e ∈ Finset.Ioc (n^2) (n^2+2*n) ∧
          Q ∣ p^e-1)) ∧
      ((∀ m ∈ Finset.Ioc (n^2) (n^2+2*n), ¬ m.Prime) →
        ∀ p e : ℕ, p.Prime → Odd e → p^e ∈ Finset.Ioc (n^2) (n^2+2*n) → 3 ≤ e)) := by
  intro beta H R delta n r hn hr hnr hr2n Q
  have hn1 : 1 ≤ n := by omega
  have hQ_ge : 4 ≤ Q := by dsimp only [Q]; omega
  have hdelta_S : ∀ d : ℕ,
      (-delta (R Q d) n < Real.log (1 + 1 / (n : ℝ)) / (Nat.totient Q : ℝ)) ↔
      0 < ∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), beta Q d m * delta (fun x => H x m) n := by
    intro d
    let S : ℝ → ℝ := fun x => ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta Q d m * H x m
    have hR_eq : ∀ x : ℝ, R Q d x = S x - Real.log x / (Nat.totient Q : ℝ) := fun x => rfl
    have hdelta_R :
        delta (R Q d) n = delta S n - Real.log (1 + 1 / (n : ℝ)) / (Nat.totient Q : ℝ) := by
      have hlog := delta_log_eq n hn1
      dsimp only [delta]
      rw [hR_eq, hR_eq, hR_eq]
      have hlin :
          (n : ℝ) * (Real.log ((n : ℝ) ^ 2) / (Nat.totient Q : ℝ)) -
            (2 * (n : ℝ) + 1) * (Real.log ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) / (Nat.totient Q : ℝ)) +
            ((n : ℝ) + 1) * (Real.log (((n : ℝ) + 1) ^ 2) / (Nat.totient Q : ℝ)) =
          Real.log (1 + 1 / (n : ℝ)) / (Nat.totient Q : ℝ) := by
        rw [← hlog]
        ring
      linarith
    have hfa : ⌊(n : ℝ) ^ 2⌋₊ = n ^ 2 := by
      have h : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; rfl
      rw [← h, Nat.floor_natCast]
    have hfb : ⌊(n : ℝ) * ((n + 1 : ℕ) : ℝ)⌋₊ = n * (n + 1) := by
      have h : ((n * (n + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
      rw [← h, Nat.floor_natCast]
    have hfc : ⌊((n : ℝ) + 1) ^ 2⌋₊ = (n + 1) ^ 2 := by
      have h : (((n + 1) ^ 2 : ℕ) : ℝ) = ((n : ℝ) + 1) ^ 2 := by push_cast; rfl
      rw [← h, Nat.floor_natCast]
    have hSa :
        S ((n : ℝ) ^ 2) = ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * H ((n : ℝ) ^ 2) m := by
      dsimp only [S]
      rw [hfa]
      apply Finset.sum_subset
      · intro m hm
        rw [Finset.mem_Icc] at hm ⊢
        have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
        omega
      · intro m hm hnot
        rw [Finset.mem_Icc] at hm hnot
        have hgt : n ^ 2 < m := by omega
        have hH0 : H ((n : ℝ) ^ 2) m = 0 := by
          dsimp only [H]
          rw [max_eq_left]
          have h1 : (n : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hgt.le
          have h2 : (m : ℝ)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
          linarith
        rw [hH0, mul_zero]
    have hSb :
        S ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) =
          ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * H ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) m := by
      dsimp only [S]
      rw [hfb]
      apply Finset.sum_subset
      · intro m hm
        rw [Finset.mem_Icc] at hm ⊢
        have hle : n * (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
        omega
      · intro m hm hnot
        rw [Finset.mem_Icc] at hm hnot
        have hgt : n * (n + 1) < m := by omega
        have hH0 : H ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) m = 0 := by
          dsimp only [H]
          rw [max_eq_left]
          have h1 : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt.le
          have h2 : (m : ℝ)⁻¹ ≤ ((n : ℝ) * ((n + 1 : ℕ) : ℝ))⁻¹ := inv_anti₀ (by positivity) h1
          linarith
        rw [hH0, mul_zero]
    have hSc :
        S (((n : ℝ) + 1) ^ 2) =
          ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * H (((n : ℝ) + 1) ^ 2) m := by
      dsimp only [S]
      rw [hfc]
    have hS_comb :
        delta S n =
          ∑ m ∈ Finset.Icc 1 ((n + 1) ^ 2), beta Q d m * delta (fun x => H x m) n := by
      dsimp only [delta]
      rw [hSa, hSb, hSc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hS_Ioc :
        delta S n =
          ∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), beta Q d m * delta (fun x => H x m) n := by
      rw [hS_comb]
      symm
      apply Finset.sum_subset
      · intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [Finset.mem_Icc]
        have hsq : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      · intro m hm hnot
        rw [Finset.mem_Icc] at hm
        have h0 := (delta_H_eval n m hn1 hm.1).1 hnot
        dsimp only [delta]
        rw [h0, mul_zero]
    rw [hdelta_R, hS_Ioc]
    constructor <;> intro h <;> linarith
  have hbeta_nn : ∀ d m : ℕ, 0 ≤ beta Q d m := by
    intro d m
    dsimp only [beta]
    split_ifs
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by norm_num)
    · exact le_rfl
  constructor
  · constructor
    · rintro ⟨d, _hd_prime, _hd_mod, hlt⟩
      rw [hdelta_S d] at hlt
      have hex : ∃ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n),
          0 < beta Q d m * delta (fun x => H x m) n := by
        by_contra hall
        push Not at hall
        have hle : ∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n),
            beta Q d m * delta (fun x => H x m) n ≤ 0 :=
          Finset.sum_nonpos fun m hm => hall m hm
        linarith
      rcases hex with ⟨m, hm_mem, hm_pos⟩
      have hm1 : 1 ≤ m := by rw [Finset.mem_Ioc] at hm_mem; omega
      have hH_pos : 0 < delta (fun x => H x m) n := (delta_H_eval n m hn1 hm1).2 hm_mem
      have hbeta_pos : 0 < beta Q d m := by
        by_contra hle
        have h0 : beta Q d m = 0 := le_antisymm (not_lt.mp hle) (hbeta_nn d m)
        rw [h0, zero_mul] at hm_pos
        linarith
      have hmod1 : m % Q = 1 := by
        by_contra hne
        dsimp only [beta] at hbeta_pos
        simp only [hne, ite_false] at hbeta_pos
        linarith
      have hQ_dvd : Q ∣ m - 1 := by
        have hdiv := Nat.div_add_mod m Q
        rw [hmod1] at hdiv
        exact ⟨m / Q, by omega⟩
      have hvm_ne : ArithmeticFunction.vonMangoldt m ≠ 0 := by
        intro hz
        dsimp only [beta] at hbeta_pos
        simp only [hmod1, ite_true, hz, zero_mul] at hbeta_pos
        linarith
      have hpp : IsPrimePow m := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm_ne
      rcases (isPrimePow_nat_iff m).mp hpp with ⟨p, e, hp_prime, he_pos, hpe⟩
      have he_odd : Odd e := by
        by_contra hnot
        rw [Nat.not_odd_iff_even] at hnot
        rcases hnot with ⟨k, rfl⟩
        have hsq : m = (p ^ k) ^ 2 := by rw [← hpe, sq, ← pow_add]
        rw [Finset.mem_Ioc] at hm_mem
        have hlt1 : n < p ^ k := by
          by_contra hle
          have h1 : (p ^ k) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left (not_lt.mp hle) 2
          omega
        have hle2 : (n + 1) ^ 2 ≤ (p ^ k) ^ 2 := Nat.pow_le_pow_left hlt1 2
        have h3 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      exact ⟨p, e, hp_prime, he_odd, hpe ▸ hm_mem, hpe ▸ hQ_dvd⟩
    · rintro ⟨p, e, hp_prime, he_odd, hpe_mem, hQ_dvd⟩
      have he_pos : 0 < e := by rcases he_odd with ⟨k, rfl⟩; omega
      have hpe_ge1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp_prime.pos
      have hpe_mod : p ^ e % Q = 1 := by
        rcases hQ_dvd with ⟨k, hk⟩
        have h1 : p ^ e = Q * k + 1 := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      have hcop_pe : Nat.Coprime (p ^ e) Q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hpe_mod, Nat.gcd_one_left]
      have hcop_p : Nat.Coprime p Q := hcop_pe.coprime_dvd_left (dvd_pow_self p he_pos.ne')
      have hQ4 : 4 ∣ Q / 2 := ⟨2310 * r, by dsimp only [Q]; omega⟩
      have hQ_even : 2 * (Q / 2) = Q := by dsimp only [Q]; omega
      obtain ⟨d, hd_prime, hdp_gt, hd_mod, hnot_sq_zmod⟩ :=
        exists_prime_mod_nonresidue hQ4 hQ_even hQ_ge hp_prime hcop_p he_odd
      have hnot_sq : ¬ ∃ j ∈ Finset.range d, j ^ 2 % d = p ^ e % d := by
        rintro ⟨j, _hj, hsq_mod⟩
        have hsq_zmod : IsSquare ((p ^ e : ℕ) : ZMod d) := by
          refine ⟨(j : ZMod d), ?_⟩
          rw [← sq, ← Nat.cast_pow]
          exact (ZMod.natCast_eq_natCast_iff' (p ^ e) (j ^ 2) d).mpr hsq_mod.symm
        exact hnot_sq_zmod hsq_zmod
      have hnot_dvd : ¬ d ∣ p ^ e := by
        intro hdvd
        have hdp : d ∣ p := hd_prime.dvd_of_dvd_pow hdvd
        have hle : d ≤ p := Nat.le_of_dvd hp_prime.pos hdp
        omega
      have hbeta_pos : 0 < beta Q d (p ^ e) := by
        dsimp only [beta]
        simp only [hpe_mod, ite_true, hnot_dvd, ite_false, hnot_sq,
          ArithmeticFunction.vonMangoldt_apply_pow he_pos.ne',
          ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
        have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_prime.one_lt)
        linarith
      have hH_pos : 0 < delta (fun x => H x (p ^ e)) n :=
        (delta_H_eval n (p ^ e) hn1 hpe_ge1).2 hpe_mem
      have hterm_pos : 0 < beta Q d (p ^ e) * delta (fun x => H x (p ^ e)) n :=
        mul_pos hbeta_pos hH_pos
      have hsum_pos :
          0 < ∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), beta Q d m * delta (fun x => H x m) n := by
        have hsingle := Finset.single_le_sum
          (f := fun m => beta Q d m * delta (fun x => H x m) n)
          (fun m hm => mul_nonneg (hbeta_nn d m)
            ((delta_H_eval n m hn1 (by rw [Finset.mem_Ioc] at hm; omega)).2 hm).le)
          hpe_mem
        linarith
      exact ⟨d, hd_prime, hd_mod, (hdelta_S d).mpr hsum_pos⟩
  · intro hno_prime p e hp_prime he_odd hpe_mem
    rcases he_odd with ⟨k, rfl⟩
    by_contra hlt
    have hk0 : k = 0 := by omega
    rw [hk0] at hpe_mem
    simp only [mul_zero, zero_add, pow_one] at hpe_mem
    exact hno_prime p hpe_mem hp_prime
