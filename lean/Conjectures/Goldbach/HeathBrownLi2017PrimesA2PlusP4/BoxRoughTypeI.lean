import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxSmoothSequence

/-!
# Type I Error Bound for the Box Rough-Smooth Sequence

This module proves:
1. `boxPrimes_subset_boxRoughs`: for `z0 <= boxP1 X`, `boxPrimes X ⊆ boxRoughs X z0`, hence
   `(|boxPrimes X| : ℝ) / (|boxRoughs X z0| : ℝ) <= 1`.
2. `sum_rho_div_sq_tail_le`: dyadic tail bound
   `∑_{g ∈ oddSqfModuli M, z0 <= g} rho(g) / g^2 <= 32 * (Real.log z0 + 3) / z0` for `2 <= z0`.
3. `countEvenCong_sq_eq_of_gcd`: for `d` odd squarefree and `g = Nat.gcd b d`,
   `countEvenCong (b^2) d M = countEvenCong (u * b^2) (d / g) (M / g)` for a coprime `u`.
4. `boxRoughCount_typeI_error_sum_bound` and `boxRoughSeq_typeI_error_sum_bound`:
   sharp Type I remainder sum over `oddSqfModuli D` for `boxRoughCount X z0` and `boxRoughSeq X z0`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section BasicHelpers

lemma boxPrimes_subset_boxRoughs {X z₀ : ℕ} (hz : z₀ ≤ boxP1 X) :
    boxPrimes X ⊆ boxRoughs X z₀ := by
  intro p hp
  have hp' := mem_boxPrimes_iff.mp hp
  rw [mem_boxRoughs_iff]
  refine ⟨hp'.1, fun q hq hqz hqp => ?_⟩
  have hp_ge : z₀ ≤ p := le_trans hz (Finset.mem_Icc.mp hp'.1).1
  rcases hp'.2.eq_one_or_self_of_dvd q hqp with h1 | rfl
  · exact hq.ne_one h1
  · omega

lemma boxPrimes_div_boxRoughs_le_one {X z₀ : ℕ} (hz : z₀ ≤ boxP1 X) :
    ((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ) ≤ 1 := by
  by_cases h0 : (boxRoughs X z₀).card = 0
  · simp [h0]
  have hle : ((boxPrimes X).card : ℝ) ≤ ((boxRoughs X z₀).card : ℝ) :=
    by exact_mod_cast Finset.card_le_card (boxPrimes_subset_boxRoughs hz)
  have hpos : (0 : ℝ) < ((boxRoughs X z₀).card : ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero h0)
  exact (div_le_one hpos).mpr hle

/-- An odd squarefree integer dividing `(2 * k)^2` must divide `k`. -/
lemma odd_squarefree_dvd_of_dvd_two_mul_sq {g k : ℕ} (hodd : Odd g) (hsqf : Squarefree g)
    (hdvd : g ∣ (2 * k) ^ 2) : g ∣ k := by
  have hcop2 : Nat.Coprime g 2 := by
    rw [Nat.coprime_two_right]; exact hodd
  have hcop4 : Nat.Coprime g 4 := by
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_right 2
  have hg_k2 : g ∣ k ^ 2 := by
    have h4 : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [h4] at hdvd
    exact hcop4.dvd_of_dvd_mul_left hdvd
  -- A squarefree integer dividing k^2 divides k (compare prime factorizations)
  by_cases hk0 : k = 0
  · subst hk0; exact dvd_zero g
  have hg0 : g ≠ 0 := by
    intro h0; subst h0; rcases hodd with ⟨m, hm⟩; omega
  rw [← Nat.factorization_le_iff_dvd hg0 hk0]
  intro p
  by_cases hp : Nat.Prime p
  · have hle1 : g.factorization p ≤ 1 := by
      by_contra hgt
      push_neg at hgt
      have hp2 : p ^ 2 ∣ g := (hp.pow_dvd_iff_le_factorization hg0).mpr hgt
      rw [sq] at hp2
      exact hp.not_isUnit (hsqf p hp2)
    by_cases hgp : g.factorization p = 0
    · omega
    · have hgp1 : g.factorization p = 1 := by omega
      have hkp2 : g.factorization p ≤ (k ^ 2).factorization p :=
        (Nat.factorization_le_iff_dvd hg0 (pow_ne_zero 2 hk0)).mpr hg_k2 p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hkp2
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime g hp]; exact Nat.zero_le _

/-- For odd `d' > 0` and `a, c` coprime to `d'`, there exists `u` coprime to `d'` such that
counting `k in [1, M]` with `d' | (2 * a * k)^2 + c^2` equals `countEvenCong (u * c) d' M`. -/
lemma card_scaled_even_cong_eq {a c d' M : ℕ} (hd' : 0 < d')
    (hcop_a : Nat.Coprime a d') :
    ∃ u : ℕ, Nat.Coprime u d' ∧
      ((Finset.Icc 1 M).filter (fun k => d' ∣ (2 * a * k) ^ 2 + c ^ 2)).card =
        countEvenCong (u * c) d' M := by
  haveI : NeZero d' := ⟨by omega⟩
  set au : (ZMod d')ˣ := ZMod.unitOfCoprime a hcop_a
  set u : ℕ := (au⁻¹ : (ZMod d')ˣ).val.val
  have hu_cast : (u : ZMod d') = ((au⁻¹ : (ZMod d')ˣ) : ZMod d') := by
    dsimp only [u]; exact ZMod.natCast_zmod_val _
  have hu_mul : (u : ZMod d') * (a : ZMod d') = 1 := by
    rw [hu_cast]
    have ha_cast : (a : ZMod d') = (au : ZMod d') := rfl
    rw [ha_cast, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hu_cop : Nat.Coprime u d' := by
    have hunit : IsUnit (u : ZMod d') := by
      rw [hu_cast]; exact Units.isUnit _
    exact (ZMod.isUnit_iff_coprime u d').mp hunit
  refine ⟨u, hu_cop, ?_⟩
  unfold countEvenCong
  congr 1
  ext k
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    have h1 : (u : ZMod d') ^ 2 * ((2 * (a : ZMod d') * (k : ZMod d')) ^ 2 + (c : ZMod d') ^ 2) = 0 := by
      rw [h, mul_zero]
    have h2 : (u : ZMod d') ^ 2 * ((2 * (a : ZMod d') * (k : ZMod d')) ^ 2 + (c : ZMod d') ^ 2) =
        (2 * ((u : ZMod d') * (a : ZMod d')) * (k : ZMod d')) ^ 2 + ((u : ZMod d') * (c : ZMod d')) ^ 2 := by
      ring
    rw [h2, hu_mul, mul_one] at h1
    exact h1
  · intro h
    have ha_mul : (a : ZMod d') * (u : ZMod d') = 1 := by rw [mul_comm]; exact hu_mul
    have h1 : (a : ZMod d') ^ 2 * ((2 * (k : ZMod d')) ^ 2 + ((u : ZMod d') * (c : ZMod d')) ^ 2) = 0 := by
      rw [h, mul_zero]
    have h2 : (a : ZMod d') ^ 2 * ((2 * (k : ZMod d')) ^ 2 + ((u : ZMod d') * (c : ZMod d')) ^ 2) =
        (2 * (a : ZMod d') * (k : ZMod d')) ^ 2 + (((a : ZMod d') * (u : ZMod d')) * (c : ZMod d')) ^ 2 := by
      ring
    rw [h2, ha_mul, one_mul] at h1
    exact h1

/-- Reduction of `countEvenCong (b^2) d M` by `g = Nat.gcd b d` when `d` is odd squarefree. -/
lemma countEvenCong_sq_bound_of_gcd {b d M : ℕ} (hd : 0 < d) (hodd : Odd d) (hsqf : Squarefree d) :
    let g := Nat.gcd b d
    (countEvenCong (b ^ 2) d M : ℝ) ≤
      ((M / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) + (rho (d / g) : ℝ) := by
  intro g
  have hg_dvd_b : g ∣ b := Nat.gcd_dvd_left b d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right b d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right b hd
  have hg_odd : Odd g := by
    rcases hg_dvd_d with ⟨m, hm⟩
    rw [hm] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have hg_sqf : Squarefree g := hsqf.squarefree_of_dvd hg_dvd_d
  have hdg_pos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hdg_odd : Odd (d / g) := by
    rcases hg_dvd_d with ⟨m, hm⟩
    have hm_eq : d / g = m := by rw [hm, Nat.mul_div_right m hg_pos]
    rw [hm_eq]; rw [hm] at hodd; exact (Nat.odd_mul.mp hodd).2
  have hcop_g_dg : Nat.Coprime g (d / g) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set q := (Nat.gcd g (d / g)).minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime hne
    have hq_g : q ∣ g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hq_dg : q ∣ d / g := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hq2_d : q * q ∣ d := by
      have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
      rw [← hd_eq]
      exact mul_dvd_mul hq_g hq_dg
    exact hq_pr.not_isUnit (hsqf q hq2_d)
  have hcop_b_dg : Nat.Coprime b (d / g) := by
    have h1 : Nat.Coprime (b / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hb_eq : g * (b / g) = b := Nat.mul_div_cancel' hg_dvd_b
    rw [← hb_eq]
    exact hcop_g_dg.mul_left h1
  -- Bijection k |-> k / g from {k in [1, M] | d | (2k)^2 + b^4} to
  -- {k' in [1, M / g] | (d / g) | (2 * g * k')^2 + (b^2)^2}
  have hcard_le : countEvenCong (b ^ 2) d M ≤
      ((Finset.Icc 1 (M / g)).filter (fun k' => (d / g) ∣ (2 * g * k') ^ 2 + (b ^ 2) ^ 2)).card := by
    unfold countEvenCong
    have hsub : ((Finset.Icc 1 M).filter (fun k => d ∣ (2 * k) ^ 2 + (b ^ 2) ^ 2)).image (fun k => k / g) ⊆
        (Finset.Icc 1 (M / g)).filter (fun k' => (d / g) ∣ (2 * g * k') ^ 2 + (b ^ 2) ^ 2) := by
      intro k' hk'
      rcases Finset.mem_image.mp hk' with ⟨k, hk, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      have hg_sum : g ∣ (2 * k) ^ 2 + (b ^ 2) ^ 2 := hg_dvd_d.trans hk.2
      have hg_b4 : g ∣ (b ^ 2) ^ 2 := by
        have : (b ^ 2) ^ 2 = b * b ^ 3 := by ring
        rw [this]; exact hg_dvd_b.trans (dvd_mul_right b _)
      have hg_2k2 : g ∣ (2 * k) ^ 2 := (Nat.dvd_add_left hg_b4).mp hg_sum
      have hg_k : g ∣ k := odd_squarefree_dvd_of_dvd_two_mul_sq hg_odd hg_sqf hg_2k2
      have hk_eq : g * (k / g) = k := Nat.mul_div_cancel' hg_k
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg_k) hg_pos, Nat.div_le_div_right hk.1.2⟩, ?_⟩
      have hd_dvd : (d / g) ∣ d := Nat.div_dvd_of_dvd hg_dvd_d
      have hrew : (2 * g * (k / g)) ^ 2 + (b ^ 2) ^ 2 = (2 * k) ^ 2 + (b ^ 2) ^ 2 := by
        calc (2 * g * (k / g)) ^ 2 + (b ^ 2) ^ 2 = (2 * (g * (k / g))) ^ 2 + (b ^ 2) ^ 2 := by ring
          _ = (2 * k) ^ 2 + (b ^ 2) ^ 2 := by rw [hk_eq]
      rw [hrew]
      exact hd_dvd.trans hk.2
    have hinj : Set.InjOn (fun k : ℕ => k / g)
        (((Finset.Icc 1 M).filter (fun k => d ∣ (2 * k) ^ 2 + (b ^ 2) ^ 2) : Finset ℕ) : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
      dsimp only at heq
      have hget : ∀ k, d ∣ (2 * k) ^ 2 + (b ^ 2) ^ 2 → g ∣ k := fun k hk' =>
        odd_squarefree_dvd_of_dvd_two_mul_sq hg_odd hg_sqf
          ((Nat.dvd_add_left (by rw [show (b ^ 2) ^ 2 = b * b ^ 3 by ring]; exact hg_dvd_b.trans (dvd_mul_right b _))).mp
            (hg_dvd_d.trans hk'))
      rw [← Nat.mul_div_cancel' (hget k₁ hk₁.2), ← Nat.mul_div_cancel' (hget k₂ hk₂.2), heq]
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  obtain ⟨u, hu_cop, heq_card⟩ := card_scaled_even_cong_eq (a := g) (c := b ^ 2) (M := M / g) hdg_pos hcop_g_dg
  have hcop_ub2 : Nat.Coprime (u * b ^ 2) (d / g) := hu_cop.mul_left (hcop_b_dg.pow_left 2)
  have happrox := abs_countEvenCong_sub_main_le (M := M / g) hdg_pos hdg_odd hcop_ub2
  have hle_real : (countEvenCong (b ^ 2) d M : ℝ) ≤ (countEvenCong (u * b ^ 2) (d / g) (M / g) : ℝ) := by
    exact_mod_cast (hcard_le.trans_eq heq_card)
  linarith [(abs_le.mp happrox).2]

end BasicHelpers

section DyadicTailBounds

/-- Elementary geometric tail bound: `∑ j in Icc J₀ J, (j + 2 : ℝ) / 2 ^ j <= 8 * (J₀ + 3) / 2 ^ J₀`. -/
lemma sum_linear_div_pow_two_le (J₀ J : ℕ) :
    (∑ j ∈ Finset.Icc J₀ J, ((j + 2 : ℝ) / (2 : ℝ) ^ j)) ≤
      8 * ((J₀ : ℝ) + 3) / (2 : ℝ) ^ J₀ := by
  by_cases hJ : J < J₀
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  -- Prove by induction on m = J - J₀ using telescoping:
  -- (j + 2) / 2^j = 2 * ((j + 3) / 2^j - (j + 4) / 2^(j+1))
  have htele : ∀ j : ℕ, ((j : ℝ) + 2) / (2 : ℝ) ^ j =
      2 * (((j : ℝ) + 3) / (2 : ℝ) ^ j - (((j + 1 : ℕ) : ℝ) + 3) / (2 : ℝ) ^ (j + 1)) := by
    intro j
    have h2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
    rw [h2]; push_cast; field_simp; ring
  have hJ' : J₀ ≤ J := by omega
  have hsum_eq : ∑ j ∈ Finset.Icc J₀ J, ((j : ℝ) + 2) / (2 : ℝ) ^ j =
      2 * ((((J₀ : ℝ) + 3) / (2 : ℝ) ^ J₀) - ((((J + 1 : ℕ) : ℝ) + 3) / (2 : ℝ) ^ (J + 1))) := by
    clear hJ
    induction J, hJ' using Nat.le_induction with
    | base =>
        rw [Finset.Icc_self, Finset.sum_singleton, htele J₀]
    | succ k hk ih =>
        rw [show Finset.Icc J₀ (k + 1) = insert (k + 1) (Finset.Icc J₀ k) from by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, htele (k + 1)]
        ring
  have hsum_eq' : ∑ j ∈ Finset.Icc J₀ J, ((j + 2 : ℝ) / (2 : ℝ) ^ j) =
      2 * ((((J₀ : ℝ) + 3) / (2 : ℝ) ^ J₀) - ((((J + 1 : ℕ) : ℝ) + 3) / (2 : ℝ) ^ (J + 1))) := by
    simpa using hsum_eq
  rw [hsum_eq']
  have hnn : (0 : ℝ) ≤ ((((J + 1 : ℕ) : ℝ) + 3) / (2 : ℝ) ^ (J + 1)) := by positivity
  have hpos : (0 : ℝ) ≤ ((J₀ : ℝ) + 3) / (2 : ℝ) ^ J₀ := by positivity
  have h8 : 8 * ((J₀ : ℝ) + 3) / (2 : ℝ) ^ J₀ = 8 * (((J₀ : ℝ) + 3) / (2 : ℝ) ^ J₀) := by ring
  linarith

/-- Tail bound for `∑_{g ∈ oddSqfModuli M, z0 <= g} rho(g) / g^2` via dyadic decomposition. -/
theorem sum_rho_div_sq_tail_le {M z₀ : ℕ} (hz₀ : 2 ≤ z₀) :
    (∑ g ∈ (oddSqfModuli M).filter (fun g => z₀ ≤ g), (rho g : ℝ) / ((g : ℝ) ^ 2)) ≤
      64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := by
  by_cases hMz : M < z₀
  · have hempty : (oddSqfModuli M).filter (fun g => z₀ ≤ g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g hg hge
      simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc] at hg
      omega
    rw [hempty, Finset.sum_empty]
    have : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
    positivity
  set J₀ := Nat.log 2 z₀
  set J := Nat.log 2 M
  have hJ₀_le_J : J₀ ≤ J := Nat.log_mono_right (by omega)
  have h2J₀_le : 2 ^ J₀ ≤ z₀ := Nat.pow_log_le_self 2 (by omega)
  have hz₀_lt : z₀ < 2 ^ (J₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) z₀
  have hM_lt : M < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hcover : (oddSqfModuli M).filter (fun g => z₀ ≤ g) ⊆
      (Finset.Icc J₀ J).biUnion (fun j =>
        (oddSqfModuli (2 ^ (j + 1) - 1)).filter (fun g => 2 ^ j ≤ g)) := by
    intro g hg
    simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hg
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 g, Finset.mem_Icc.mpr ⟨Nat.log_mono_right hg.2, Nat.log_mono_right hg.1.1.2⟩, ?_⟩
    simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc]
    have hg_lt : g < 2 ^ (Nat.log 2 g + 1) := Nat.lt_pow_succ_log_self (by norm_num) g
    have hg_ge : 2 ^ Nat.log 2 g ≤ g := Nat.pow_log_le_self 2 (by omega)
    exact ⟨⟨⟨hg.1.1.1, by omega⟩, hg.1.2.1, hg.1.2.2⟩, hg_ge⟩
  have hblock : ∀ j ∈ Finset.Icc J₀ J,
      (∑ g ∈ (oddSqfModuli (2 ^ (j + 1) - 1)).filter (fun g => 2 ^ j ≤ g),
        (rho g : ℝ) / ((g : ℝ) ^ 2)) ≤
      2 * ((j : ℝ) + 2) / (2 : ℝ) ^ j := by
    intro j _
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h2j1_ge1 : 1 ≤ 2 ^ (j + 1) - 1 := by
      have : 2 ≤ 2 ^ (j + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hterm : ∀ g ∈ (oddSqfModuli (2 ^ (j + 1) - 1)).filter (fun g => 2 ^ j ≤ g),
        (rho g : ℝ) / ((g : ℝ) ^ 2) ≤ (rho g : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by
      intro g hg
      have hge : ((2 : ℝ) ^ j) ≤ (g : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hg).2
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_left₀ h2j_pos.le hge 2)
    have hsum_rho : (∑ g ∈ oddSqfModuli (2 ^ (j + 1) - 1), (rho g : ℝ)) ≤
        ((2 ^ (j + 1) - 1 : ℕ) : ℝ) * (Real.log ((2 ^ (j + 1) - 1 : ℕ) : ℝ) + 1) :=
      sum_rho_oddSqf_le h2j1_ge1
    have hle_2j1 : ((2 ^ (j + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      exact_mod_cast (Nat.sub_le (2 ^ (j + 1)) 1)
    have hlog_le : Real.log ((2 ^ (j + 1) - 1 : ℕ) : ℝ) + 1 ≤ (j : ℝ) + 2 := by
      have h1 : Real.log ((2 ^ (j + 1) - 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
        Real.log_le_log (by exact_mod_cast h2j1_ge1) hle_2j1
      rw [Real.log_pow] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have hj_nn : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
      push_cast at h1; nlinarith
    calc ∑ g ∈ (oddSqfModuli (2 ^ (j + 1) - 1)).filter (fun g => 2 ^ j ≤ g),
            (rho g : ℝ) / ((g : ℝ) ^ 2)
        ≤ ∑ g ∈ (oddSqfModuli (2 ^ (j + 1) - 1)).filter (fun g => 2 ^ j ≤ g),
            (rho g : ℝ) / ((2 : ℝ) ^ j) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ g ∈ oddSqfModuli (2 ^ (j + 1) - 1), (rho g : ℝ) / ((2 : ℝ) ^ j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ g ∈ oddSqfModuli (2 ^ (j + 1) - 1), (rho g : ℝ)) / ((2 : ℝ) ^ j) ^ 2 := by
            rw [← Finset.sum_div]
      _ ≤ (((2 ^ (j + 1) - 1 : ℕ) : ℝ) * (Real.log ((2 ^ (j + 1) - 1 : ℕ) : ℝ) + 1)) / ((2 : ℝ) ^ j) ^ 2 :=
            div_le_div_of_nonneg_right hsum_rho (by positivity)
      _ ≤ ((2 : ℝ) ^ (j + 1) * ((j : ℝ) + 2)) / ((2 : ℝ) ^ j) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul hle_2j1 hlog_le (by
              have : 0 ≤ Real.log ((2 ^ (j + 1) - 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast h2j1_ge1)
              linarith) (by positivity)
      _ = 2 * ((j : ℝ) + 2) / (2 : ℝ) ^ j := by
            rw [pow_succ]; field_simp
  have hsum_biUnion : ∑ g ∈ (oddSqfModuli M).filter (fun g => z₀ ≤ g), (rho g : ℝ) / ((g : ℝ) ^ 2) ≤
      ∑ j ∈ Finset.Icc J₀ J,
        ∑ g ∈ (oddSqfModuli (2 ^ (j + 1) - 1)).filter (fun g => 2 ^ j ≤ g),
          (rho g : ℝ) / ((g : ℝ) ^ 2) := by
    calc ∑ g ∈ (oddSqfModuli M).filter (fun g => z₀ ≤ g), (rho g : ℝ) / ((g : ℝ) ^ 2)
        ≤ ∑ g ∈ (Finset.Icc J₀ J).biUnion (fun j =>
            (oddSqfModuli (2 ^ (j + 1) - 1)).filter (fun g => 2 ^ j ≤ g)),
            (rho g : ℝ) / ((g : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.Icc J₀ J,
            ∑ g ∈ (oddSqfModuli (2 ^ (j + 1) - 1)).filter (fun g => 2 ^ j ≤ g),
              (rho g : ℝ) / ((g : ℝ) ^ 2) := by
          apply Finset.sum_biUnion
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro g h1 h2
          simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at h1 h2
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
  have hJ₀_bound : (J₀ : ℝ) ≤ 2 * Real.log (z₀ : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ J₀) ≤ Real.log (z₀ : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h2J₀_le)
    rw [Real.log_pow] at h1
    have hlog2 := Real.log_two_gt_d9
    nlinarith
  have hz₀_le_2J0 : (z₀ : ℝ) ≤ 2 * (2 : ℝ) ^ J₀ := by
    have : z₀ ≤ 2 * 2 ^ J₀ := by
      have : 2 ^ (J₀ + 1) = 2 * 2 ^ J₀ := by rw [pow_succ]; ring
      omega
    exact_mod_cast this
  have h2J0_inv : 1 / (2 : ℝ) ^ J₀ ≤ 2 / (z₀ : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < z₀))]
    linarith
  calc ∑ g ∈ (oddSqfModuli M).filter (fun g => z₀ ≤ g), (rho g : ℝ) / ((g : ℝ) ^ 2)
      ≤ ∑ j ∈ Finset.Icc J₀ J, (2 * ((j : ℝ) + 2) / (2 : ℝ) ^ j) :=
          hsum_biUnion.trans (Finset.sum_le_sum hblock)
    _ = 2 * ∑ j ∈ Finset.Icc J₀ J, ((j : ℝ) + 2) / (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ 2 * (8 * ((J₀ : ℝ) + 3) / (2 : ℝ) ^ J₀) :=
          mul_le_mul_of_nonneg_left (sum_linear_div_pow_two_le J₀ J) (by norm_num)
    _ = 16 * ((J₀ : ℝ) + 3) * (1 / (2 : ℝ) ^ J₀) := by ring
    _ ≤ 16 * (2 * Real.log (z₀ : ℝ) + 3) * (2 / (z₀ : ℝ)) := by
          apply mul_le_mul
          · linarith
          · exact h2J0_inv
          · positivity
          · have : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
            linarith
    _ ≤ 64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) := by
          have hlog_nn : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
          have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
          rw [show 16 * (2 * Real.log (z₀ : ℝ) + 3) * (2 / (z₀ : ℝ)) =
                (64 * Real.log (z₀ : ℝ) + 96) / (z₀ : ℝ) by ring]
          apply div_le_div_of_nonneg_right _ hz_pos.le
          linarith

/-- Elementary telescoping tail bound: `∑ g ∈ Icc z₀ M, 1 / g^2 <= 2 / z₀` for `2 <= z₀`. -/
lemma sum_inv_sq_tail_le {M z₀ : ℕ} (hz₀ : 2 ≤ z₀) :
    (∑ g ∈ Finset.Icc z₀ M, (1 : ℝ) / ((g : ℝ) ^ 2)) ≤ 2 / (z₀ : ℝ) := by
  by_cases hMz : M < z₀
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hstep : ∀ g ∈ Finset.Icc z₀ M,
      (1 : ℝ) / ((g : ℝ) ^ 2) ≤ (1 : ℝ) / ((g - 1 : ℕ) : ℝ) - (1 : ℝ) / (g : ℝ) := by
    intro g hg
    have hg2 : 2 ≤ g := le_trans hz₀ (Finset.mem_Icc.mp hg).1
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hgm1_pos : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
    have hgm1_eq : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ g)]; norm_num
    rw [hgm1_eq]
    rw [div_sub_div _ _ (by linarith) hg_pos.ne']
    rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith) hg_pos)]
    nlinarith
  have hMz' : z₀ ≤ M := by omega
  have htele : ∑ g ∈ Finset.Icc z₀ M, ((1 : ℝ) / ((g - 1 : ℕ) : ℝ) - (1 : ℝ) / (g : ℝ)) =
      (1 : ℝ) / ((z₀ - 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ) := by
    clear hstep hMz
    induction M, hMz' using Nat.le_induction with
    | base => rw [Finset.Icc_self, Finset.sum_singleton]
    | succ k hk ih =>
        rw [show Finset.Icc z₀ (k + 1) = insert (k + 1) (Finset.Icc z₀ k) from by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        simp only [Nat.add_sub_cancel]; ring
  have hzm1_le : (1 : ℝ) / ((z₀ - 1 : ℕ) : ℝ) ≤ 2 / (z₀ : ℝ) := by
    have hz_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
    have hzm1_pos : (0 : ℝ) < ((z₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z₀ - 1)
    rw [div_le_div_iff₀ hzm1_pos hz_pos]
    have h1 : (z₀ : ℝ) ≤ 2 * ((z₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : z₀ ≤ 2 * (z₀ - 1))
    linarith
  have hM_nn : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
  calc ∑ g ∈ Finset.Icc z₀ M, (1 : ℝ) / ((g : ℝ) ^ 2)
      ≤ ∑ g ∈ Finset.Icc z₀ M, ((1 : ℝ) / ((g - 1 : ℕ) : ℝ) - (1 : ℝ) / (g : ℝ)) :=
          Finset.sum_le_sum hstep
    _ = (1 : ℝ) / ((z₀ - 1 : ℕ) : ℝ) - (1 : ℝ) / (M : ℝ) := htele
    _ ≤ 2 / (z₀ : ℝ) := by linarith

end DyadicTailBounds

section BoxRoughTypeIEstimate

/-- Fiber decomposition of the divisibility sum of `boxRoughCount X z₀` over `b in boxRoughs X z₀`. -/
lemma sum_boxRoughCount_dvd_eq (X z₀ d : ℕ) :
    (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n) =
      ∑ b ∈ boxRoughs X z₀, countEvenCong (b ^ 2) d (boxK X) := by
  have hlhs : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n) =
      ((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter (fun kb => d ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).card := by
    unfold boxRoughCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext kb
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨n, ⟨⟨_, _⟩, hdn⟩, ⟨hkb, heq⟩⟩
        exact ⟨hkb, heq ▸ hdn⟩
      · rintro ⟨⟨⟨hk1, hkK⟩, hb⟩, hdn⟩
        have hb' := mem_boxRoughs_iff.mp hb
        have hb_le : kb.2 ≤ boxP2 X := (Finset.mem_Icc.mp hb'.1).2
        have hsum_le : (2 * kb.1) ^ 2 + kb.2 ^ 4 ≤ X := box_sum_le hkK hb_le
        have h2k_sq : 4 ≤ (2 * kb.1) ^ 2 := by nlinarith
        have hsum_ge2 : 2 ≤ (2 * kb.1) ^ 2 + kb.2 ^ 4 := by omega
        exact ⟨(2 * kb.1) ^ 2 + kb.2 ^ 4, ⟨⟨hsum_ge2, hsum_le⟩, hdn⟩, ⟨⟨⟨hk1, hkK⟩, hb⟩, rfl⟩⟩
    · intro n₁ _ n₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro kb h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hlhs]
  have hrhs : ((Finset.Icc 1 (boxK X) ×ˢ boxRoughs X z₀).filter
        (fun kb => d ∣ (2 * kb.1) ^ 2 + kb.2 ^ 4)).card =
      ((boxRoughs X z₀).sigma (fun b =>
        (Finset.Icc 1 (boxK X)).filter (fun k => d ∣ (2 * k) ^ 2 + b ^ 4))).card := by
    apply Finset.card_bij (fun kb _ => (⟨kb.2, kb.1⟩ : Σ _ : ℕ, ℕ))
    · intro kb hkb
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sigma] at hkb ⊢
      exact ⟨hkb.1.2, hkb.1.1, hkb.2⟩
    · intro a _ b _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.2 h.1
    · intro s hs
      rcases s with ⟨b, k⟩
      simp only [Finset.mem_sigma, Finset.mem_filter] at hs
      refine ⟨(k, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.2.1, hs.1⟩, hs.2.2⟩
  rw [hrhs, Finset.card_sigma]
  apply Finset.sum_congr rfl
  intro b _
  unfold countEvenCong
  congr 1
  ext k
  simp only [Finset.mem_filter]
  have hpow : (b ^ 2) ^ 2 = b ^ 4 := by ring
  rw [hpow]

/-- Sharp Type I error bound for `boxRoughCount X z₀` over `oddSqfModuli D`:
for `3 <= z₀`, the summed remainder against `(rho d / d) * boxK X * |boxRoughs X z₀|` is at most
`D * (log D + 1) * |boxRoughs X z₀| + (4 * boxP2 X * D * (log D + 1) + 132 * boxP2 X * boxK X * (log D + 1)^2 * (log z₀ + 3)) / z₀`. -/
theorem boxRoughCount_typeI_error_sum_bound {X z₀ D : ℕ} (hz₀ : 3 ≤ z₀) (hD : 1 ≤ D) :
    (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))|) ≤
      (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) +
        (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
          132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
            (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
  have hz₀_pos : (0 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 0 < z₀)
  have hlogD_nn : 0 ≤ Real.log (D : ℝ) + 1 := by
    have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD); linarith
  have hlogz_nn : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
  -- Step 1: Per-modulus triangle inequality splitting coprime vs non-coprime b
  have hper_d : ∀ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))| ≤
      (rho d : ℝ) * ((boxRoughs X z₀).card : ℝ) +
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
    intro d hd
    have hmem_odd : ∀ x, x ∈ oddSqfModuli D ↔ x ∈ Finset.Icc 1 D ∧ Odd x ∧ Squarefree x := by
      intro x; unfold oddSqfModuli; simp only [Finset.mem_filter]
    have hd' := (hmem_odd d).mp hd
    have hdIcc := Finset.mem_Icc.mp hd'.1
    have hd_pos : 0 < d := by omega
    rw [sum_boxRoughCount_dvd_eq X z₀ d, Nat.cast_sum]
    have hmain : ((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ)) =
        ∑ _b ∈ boxRoughs X z₀, ((boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hmain, ← Finset.sum_sub_distrib]
    have h1 : |∑ b ∈ boxRoughs X z₀, ((countEvenCong (b ^ 2) d (boxK X) : ℝ) -
          (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))| ≤
        ∑ b ∈ boxRoughs X z₀, |(countEvenCong (b ^ 2) d (boxK X) : ℝ) -
          (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ b ∈ boxRoughs X z₀, |(countEvenCong (b ^ 2) d (boxK X) : ℝ) -
          (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)| ≤
        ∑ b ∈ boxRoughs X z₀, ((rho d : ℝ) +
          if ¬ Nat.Coprime b d then
            let g := Nat.gcd b d
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))
          else 0) := by
      apply Finset.sum_le_sum
      intro b hb
      by_cases hcop : Nat.Coprime b d
      · rw [ite_eq_right_iff.mpr (fun h => absurd hcop h), add_zero]
        exact abs_countEvenCong_sub_main_le hd_pos hd'.2.1 (hcop.pow_left 2)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hcop h)]
        have hcnt_le := countEvenCong_sq_bound_of_gcd (b := b) (d := d) (M := boxK X) hd_pos hd'.2.1 hd'.2.2
        have hcnt_nn : (0 : ℝ) ≤ (countEvenCong (b ^ 2) d (boxK X) : ℝ) := Nat.cast_nonneg _
        have hmain_nn : (0 : ℝ) ≤ (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ) := by positivity
        have hrho_nn : (0 : ℝ) ≤ (rho d : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter] at h2
    -- Group non-coprime b by g = Nat.gcd b d; each such g is in oddSqfModuli D with z₀ <= g and g | d
    have hgroup : (∑ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
          (((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ) +
            (rho (d / Nat.gcd b d) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
      have hmap : ∀ b ∈ (boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d),
          Nat.gcd b d ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d) := by
        intro b hb
        simp only [Finset.mem_filter] at hb ⊢
        have hb' := mem_boxRoughs_iff.mp hb.1
        have hg_ne1 : Nat.gcd b d ≠ 1 := fun h => hb.2 (Nat.coprime_iff_gcd_eq_one.mpr h)
        have hg_pos : 0 < Nat.gcd b d := Nat.gcd_pos_of_pos_right b hd_pos
        have hg_dvd_b : Nat.gcd b d ∣ b := Nat.gcd_dvd_left b d
        have hg_dvd_d : Nat.gcd b d ∣ d := Nat.gcd_dvd_right b d
        have hmf_pr : Nat.Prime (Nat.gcd b d).minFac := Nat.minFac_prime hg_ne1
        have hmf_dvd_b : (Nat.gcd b d).minFac ∣ b := (Nat.minFac_dvd _).trans hg_dvd_b
        have hmf_ge : z₀ ≤ (Nat.gcd b d).minFac := by
          by_contra hlt; exact hb'.2 _ hmf_pr (by omega) hmf_dvd_b
        have hg_ge : z₀ ≤ Nat.gcd b d := le_trans hmf_ge (Nat.minFac_le hg_pos)
        have hg_le : Nat.gcd b d ≤ D := (Nat.le_of_dvd hd_pos hg_dvd_d).trans hdIcc.2
        have hg_odd : Odd (Nat.gcd b d) := by
          rcases hg_dvd_d with ⟨m, hm⟩; rw [hm] at hd'; exact (Nat.odd_mul.mp hd'.2.1).1
        have hg_sqf : Squarefree (Nat.gcd b d) := hd'.2.2.squarefree_of_dvd hg_dvd_d
        refine ⟨?_, hg_ge, hg_dvd_d⟩
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hg_pos, hg_le⟩, hg_odd, hg_sqf⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_le_sum
      intro g _
      have hsub : ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g) ⊆
          (boxRoughs X z₀).filter (fun b => g ∣ b) := by
        intro b hb
        simp only [Finset.mem_filter] at hb ⊢
        exact ⟨hb.1.1, hb.2 ▸ Nat.gcd_dvd_left b d⟩
      calc ∑ b ∈ ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g),
              (((boxK X / Nat.gcd b d : ℕ) : ℝ) * (rho (d / Nat.gcd b d) : ℝ) / ((d / Nat.gcd b d : ℕ) : ℝ) +
                (rho (d / Nat.gcd b d) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))
          = ∑ b ∈ ((boxRoughs X z₀).filter (fun b => ¬ Nat.Coprime b d)).filter (fun b => Nat.gcd b d = g),
              (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
                (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
                apply Finset.sum_congr rfl; intro b hb
                rw [(Finset.mem_filter.mp hb).2]
        _ ≤ ∑ b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
              (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
                (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    linarith [h1, h2, hgroup, show ((boxRoughs X z₀).card : ℝ) * (rho d : ℝ) =
        (rho d : ℝ) * ((boxRoughs X z₀).card : ℝ) by ring]
  -- Step 2: Sum over d in oddSqfModuli D
  have hsum1 : (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))|) ≤
      (∑ d ∈ oddSqfModuli D, (rho d : ℝ) * ((boxRoughs X z₀).card : ℝ)) +
      (∑ d ∈ oddSqfModuli D,
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d hd
    have hpd := hper_d d hd
    have hconst : ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          ∑ _b ∈ (boxRoughs X z₀).filter (fun b => g ∣ b),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) =
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
      apply Finset.sum_congr rfl; intro g _; rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hterm1 : (∑ d ∈ oddSqfModuli D, (rho d : ℝ) * ((boxRoughs X z₀).card : ℝ)) ≤
      (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_rho_oddSqf_le hD) (Nat.cast_nonneg _)
  -- Step 3: Swap the (d, g) double sum
  have hswap : (∑ d ∈ oddSqfModuli D,
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) =
      ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
        (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) := by
    trans (∑ d ∈ oddSqfModuli D, ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
      if g ∣ d then (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
        (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
          (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) else 0)
    · apply Finset.sum_congr rfl; intro d _
      rw [← Finset.sum_filter, Finset.filter_filter]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.sum_filter, Finset.mul_sum]
  -- Step 4: Bound each g-term
  have hg_term : ∀ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g),
      (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
        ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
          (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
            (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ)) ≤
      (2 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((g : ℝ) ^ 2)) +
      2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * ((rho g : ℝ) / ((g : ℝ) ^ 2)) := by
    intro g hg
    have hg' := Finset.mem_filter.mp hg
    have hmem_odd : ∀ x, x ∈ oddSqfModuli D ↔ x ∈ Finset.Icc 1 D ∧ Odd x ∧ Squarefree x := by
      intro x; unfold oddSqfModuli; simp only [Finset.mem_filter]
    have hg_odd_sqf := (hmem_odd g).mp hg'.1
    have hgIcc := Finset.mem_Icc.mp hg_odd_sqf.1
    have hg_pos : 0 < g := by omega
    have hg_pos_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    have hDg_ge1 : 1 ≤ D / g := Nat.div_pos hgIcc.2 hg_pos
    -- Bound |{b in boxRoughs X z₀ | g | b}| <= 2 * boxP2 X / g (and = 0 if g > boxP2 X)
    by_cases hgP2 : boxP2 X < g
    · have hempty : (boxRoughs X z₀).filter (fun b => g ∣ b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro b hb hgb
        have hb' := mem_boxRoughs_iff.mp hb
        have hb_le := (Finset.mem_Icc.mp hb'.1).2
        by_cases hb0 : b = 0
        · subst hb0; exact hb'.2 2 Nat.prime_two (by omega) (dvd_zero 2)
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hgb; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
    have hcard_b : (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤
        2 * (boxP2 X : ℝ) / (g : ℝ) := by
      have hsub : (boxRoughs X z₀).filter (fun b => g ∣ b) ⊆
          (Finset.Icc 1 (boxP2 X / g)).image (fun m => g * m) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hb ⊢
        have hb' := mem_boxRoughs_iff.mp hb.1
        have hb_le := (Finset.mem_Icc.mp hb'.1).2
        rcases hb.2 with ⟨m, rfl⟩
        have hm_pos : 1 ≤ m := by
          by_contra h0; have hm0 : m = 0 := by omega
          subst hm0; simp at hb'
          have := hb'.2 2 Nat.prime_two; omega
        exact ⟨m, ⟨hm_pos, (Nat.le_div_iff_mul_le hg_pos).mpr (by linarith)⟩, rfl⟩
      have hc1 : ((boxRoughs X z₀).filter (fun b => g ∣ b)).card ≤ boxP2 X / g :=
        (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hc2 : ((boxP2 X / g : ℕ) : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) := by
        rw [le_div_iff₀ hg_pos_r]
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (boxP2 X) g)
      have hc1r : (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) ≤ ((boxP2 X / g : ℕ) : ℝ) := by
        exact_mod_cast hc1
      have hnn : (0 : ℝ) ≤ (boxP2 X : ℝ) / (g : ℝ) := by positivity
      linarith [show 2 * (boxP2 X : ℝ) / (g : ℝ) = 2 * ((boxP2 X : ℝ) / (g : ℝ)) by ring]
    -- Map d |-> d / g injects into oddSqfModuli (D / g)
    have himg_sub : ((oddSqfModuli D).filter (fun d => g ∣ d)).image (fun d => d / g) ⊆
        oddSqfModuli (D / g) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
      simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hd ⊢
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd.2) hg_pos, Nat.div_le_div_right hd.1.1.2⟩,
        ?_, ?_⟩
      · rcases hd.2 with ⟨r, rfl⟩; rw [Nat.mul_div_right r hg_pos]; exact (Nat.odd_mul.mp hd.1.2.1).2
      · rcases hd.2 with ⟨r, rfl⟩; rw [Nat.mul_div_right r hg_pos]
        exact hd.1.2.2.squarefree_of_dvd (dvd_mul_left r g)
    have hinj : Set.InjOn (fun d : ℕ => d / g)
        (((oddSqfModuli D).filter (fun d => g ∣ d) : Finset ℕ) : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
    have hlogDg_le : Real.log ((D / g : ℕ) : ℝ) + 1 ≤ Real.log (D : ℝ) + 1 := by
      have h1' : Real.log ((D / g : ℕ) : ℝ) ≤ Real.log (D : ℝ) :=
        Real.log_le_log (by exact_mod_cast hDg_ge1) (by exact_mod_cast Nat.div_le_self D g)
      linarith
    have hDg_le : ((D / g : ℕ) : ℝ) ≤ (D : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hg_pos_r]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le D g)
    have hKg_le : ((boxK X / g : ℕ) : ℝ) ≤ (boxK X : ℝ) / (g : ℝ) := by
      rw [le_div_iff₀ hg_pos_r]
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le (boxK X) g)
    have hsum_A : (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
          (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) ≤ (Real.log (D : ℝ) + 1) ^ 2 := by
      set F : ℕ → ℝ := fun m => (rho m : ℝ) / (m : ℝ)
      have hre : ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d), F (d / g) =
          ∑ m ∈ ((oddSqfModuli D).filter (fun d => g ∣ d)).image (fun d => d / g), F m :=
        (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      rw [show (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) =
            ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d), F (d / g) from rfl, hre]
      have hsub_le : ∑ m ∈ ((oddSqfModuli D).filter (fun d => g ∣ d)).image (fun d => d / g), F m ≤
          ∑ m ∈ oddSqfModuli (D / g), F m :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun m _ _ => by dsimp only [F]; positivity)
      exact hsub_le.trans ((sum_rho_div_oddSqf_le hDg_ge1).trans
        (pow_le_pow_left₀ (by
          have : 0 ≤ Real.log ((D / g : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hDg_ge1)
          linarith) hlogDg_le 2))
    have hsum_B : (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d), (rho (d / g) : ℝ)) ≤
        ((D : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) := by
      set F : ℕ → ℝ := fun m => (rho m : ℝ)
      have hre : ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d), F (d / g) =
          ∑ m ∈ ((oddSqfModuli D).filter (fun d => g ∣ d)).image (fun d => d / g), F m :=
        (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
      rw [show (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d), (rho (d / g) : ℝ)) =
            ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d), F (d / g) from rfl, hre]
      have hsub_le : ∑ m ∈ ((oddSqfModuli D).filter (fun d => g ∣ d)).image (fun d => d / g), F m ≤
          ∑ m ∈ oddSqfModuli (D / g), F m :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun m _ _ => by dsimp only [F]; exact Nat.cast_nonneg _)
      exact hsub_le.trans ((sum_rho_oddSqf_le hDg_ge1).trans
        (mul_le_mul hDg_le hlogDg_le (by
          have : 0 ≤ Real.log ((D / g : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hDg_ge1)
          linarith) (by positivity)))
    have hsum_C : (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d), (rho d : ℝ) / (d : ℝ)) ≤
        ((rho g : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 := by
      have hrew : ∀ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
          (rho d : ℝ) / (d : ℝ) = ((rho g : ℝ) / (g : ℝ)) * ((rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) := by
        intro d hd
        simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hd
        have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hd.2
        have hcop : Nat.Coprime g (d / g) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          set q := (Nat.gcd g (d / g)).minFac
          have hq_pr : Nat.Prime q := Nat.minFac_prime hne
          have hq2 : q * q ∣ d := by
            rw [← hd_eq]
            exact mul_dvd_mul ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
              ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _))
          exact hq_pr.not_isUnit (hd.1.2.2 q hq2)
        have hrho_mul : rho d = rho g * rho (d / g) := by
          conv_lhs => rw [← hd_eq]
          exact rho_mul_of_coprime hcop
        conv_lhs => rw [hrho_mul, ← hd_eq]
        rw [Nat.mul_div_right _ hg_pos]
        push_cast; ring
      rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum_A (by positivity)
    have hinner_split : (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
          (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
            (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
        ((boxK X : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 +
        ((D : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) +
        (boxK X : ℝ) * (((rho g : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2) := by
      have hsp : (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) =
          ((boxK X / g : ℕ) : ℝ) * (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
              (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ)) +
          (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d), (rho (d / g) : ℝ)) +
          (boxK X : ℝ) * (∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
              (rho d : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1; congr 1
        · apply Finset.sum_congr rfl; intro d _; ring
        · apply Finset.sum_congr rfl; intro d _; ring
      rw [hsp]
      have h1' := mul_le_mul hKg_le hsum_A (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      have h3' := mul_le_mul_of_nonneg_left hsum_C (Nat.cast_nonneg (boxK X))
      linarith
    calc (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
          ∑ d ∈ (oddSqfModuli D).filter (fun d => g ∣ d),
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))
        ≤ (2 * (boxP2 X : ℝ) / (g : ℝ)) *
          (((boxK X : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2 +
            ((D : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) +
            (boxK X : ℝ) * (((rho g : ℝ) / (g : ℝ)) * (Real.log (D : ℝ) + 1) ^ 2)) :=
          mul_le_mul hcard_b hinner_split (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = (2 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
            2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((g : ℝ) ^ 2)) +
          2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 * ((rho g : ℝ) / ((g : ℝ) ^ 2)) := by
          ring
  -- Step 5: Sum over g in (oddSqfModuli D).filter (z₀ <= .)
  have hsub_g : (oddSqfModuli D).filter (fun g => z₀ ≤ g) ⊆ Finset.Icc z₀ D := by
    intro g hg
    simp only [Finset.mem_filter, oddSqfModuli, Finset.mem_Icc] at hg ⊢
    exact ⟨hg.2, hg.1.1.2⟩
  have hinv2 : (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (1 : ℝ) / ((g : ℝ) ^ 2)) ≤
      2 / (z₀ : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_g (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_tail_le (by omega))
  have hrho2 : (∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g), (rho g : ℝ) / ((g : ℝ) ^ 2)) ≤
      64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ) :=
    sum_rho_div_sq_tail_le (by omega)
  have hterm2 : (∑ d ∈ oddSqfModuli D,
        ∑ g ∈ (oddSqfModuli D).filter (fun g => z₀ ≤ g ∧ g ∣ d),
          (((boxRoughs X z₀).filter (fun b => g ∣ b)).card : ℝ) *
            (((boxK X / g : ℕ) : ℝ) * (rho (d / g) : ℝ) / ((d / g : ℕ) : ℝ) +
              (rho (d / g) : ℝ) + (boxK X : ℝ) * (rho d : ℝ) / (d : ℝ))) ≤
      (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
    rw [hswap]
    have hsum_g := Finset.sum_le_sum hg_term
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_g
    have hA := mul_le_mul_of_nonneg_left hinv2 (by positivity :
      (0 : ℝ) ≤ 2 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2)
    have hB := mul_le_mul_of_nonneg_left hrho2 (by positivity :
      (0 : ℝ) ≤ 2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2)
    have hcomb : (2 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
          2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) * (2 / (z₀ : ℝ)) +
        2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ)) ≤
        (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
          132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
            (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
      have hlhs : (2 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
            2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2) * (2 / (z₀ : ℝ)) +
          2 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
            (64 * (Real.log (z₀ : ℝ) + 3) / (z₀ : ℝ)) =
          (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
            4 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 +
            128 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
              (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by ring
      rw [hlhs]
      apply div_le_div_of_nonneg_right _ hz₀_pos.le
      have hnn : 0 ≤ (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 := by positivity
      nlinarith
    linarith
  linarith

/-- Sharp Type I error bound for the rescaled sequence `boxRoughSeq X z₀` against `boxMainTerm X`. -/
theorem boxRoughSeq_typeI_error_sum_bound {X z₀ D : ℕ}
    (hz₀ : 3 ≤ z₀) (hzP1 : z₀ ≤ boxP1 X) (hD : 1 ≤ D) (hpos : 0 < (boxRoughs X z₀).card) :
    (∑ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeq X z₀ n) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X|) ≤
      (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxPrimes X).card : ℝ) +
        (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
          132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
            (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
  set α : ℝ := ((boxPrimes X).card : ℝ) / ((boxRoughs X z₀).card : ℝ)
  have hα_nn : 0 ≤ α := by positivity
  have hα_le1 : α ≤ 1 := boxPrimes_div_boxRoughs_le_one hzP1
  have hne0 : (boxRoughs X z₀).card ≠ 0 := by omega
  have hne0_r : ((boxRoughs X z₀).card : ℝ) ≠ 0 := by exact_mod_cast hne0
  have hfactor : ∀ d ∈ oddSqfModuli D,
      |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeq X z₀ n) -
        ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X| =
      α * |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))| := by
    intro d _
    have hsum : (∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughSeq X z₀ n) =
        α * ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) := by
      unfold boxRoughSeq
      simp only [hne0, ↓reduceIte]
      rw [← Finset.mul_sum, Nat.cast_sum]
    have hmain : ((rho d : ℝ) / (d : ℝ)) * boxMainTerm X =
        α * (((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))) := by
      unfold boxMainTerm; dsimp only [α]; field_simp
    rw [hsum, hmain, ← mul_sub, abs_mul, abs_of_nonneg hα_nn]
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  have hbase := boxRoughCount_typeI_error_sum_bound (X := X) (z₀ := z₀) (D := D) hz₀ hD
  have h1 : α * (∑ d ∈ oddSqfModuli D,
      |((∑ n ∈ (Finset.Icc 2 X).filter (fun n => d ∣ n), boxRoughCount X z₀ n : ℕ) : ℝ) -
        ((rho d : ℝ) / (d : ℝ)) * ((boxK X : ℝ) * ((boxRoughs X z₀).card : ℝ))|) ≤
      α * ((D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ) +
        (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
          132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
            (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ)) :=
    mul_le_mul_of_nonneg_left hbase hα_nn
  have hmul1 : α * ((D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxRoughs X z₀).card : ℝ)) =
      (D : ℝ) * (Real.log (D : ℝ) + 1) * ((boxPrimes X).card : ℝ) := by
    dsimp only [α]; field_simp
  have htail_nn : 0 ≤ (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
      132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
        (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
    have : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    have : 0 ≤ Real.log (z₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₀))
    positivity
  have hmul2 : α * ((4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ)) ≤
      (4 * (boxP2 X : ℝ) * (D : ℝ) * (Real.log (D : ℝ) + 1) +
        132 * (boxP2 X : ℝ) * (boxK X : ℝ) * (Real.log (D : ℝ) + 1) ^ 2 *
          (Real.log (z₀ : ℝ) + 3)) / (z₀ : ℝ) := by
    nlinarith
  rw [mul_add, hmul1] at h1
  linarith

end BoxRoughTypeIEstimate

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
