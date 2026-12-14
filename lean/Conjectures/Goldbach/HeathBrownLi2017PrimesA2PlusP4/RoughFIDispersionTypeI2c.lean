import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2b

/-!
# Type I Dispersion Fixed-z Separated Jacobi Cancellation: Regime A (`RoughFIDispersionTypeI2c`)

Proves the Regime A (`2 ≤ d`, `d * R_cut ≤ q_odd`) cancellation bound for the fixed-`z`
separated Jacobi sum:
1. `sum_gridSquare_da_ge2_le`: 2D lattice Jacobi bound on a single grid square for `d_a ≥ 2`
   via `direct_jacobi_line_sum_ge2_le` (`RoughFIJacobiFejer`).
2. `sum_gridSquare_da_eq1_le`: 1D arithmetic-progression Jacobi bound on a single grid square
   for `d_a = 1, d_b ≥ 2` via `abs_sum_jacobi_arithProg_le` (`RoughFIDispersionTypeI2a`).
3. `regimeA_bad_squares_tau_le`: Cauchy-Schwarz bound on bad (boundary or `detIm = 0`-crossing)
   grid squares.
4. `regimeA_cutoff_crossing_le`: `1 / d`-convergent bound on grid squares crossing the cutoff
   lines `|detIm w₁ w₂| = d * 2^e * R_cut`.
5. `regimeA_mobius_tail_le`: Cauchy-Schwarz bound on the primitivity Möbius tail `k > K_prim`.
6. `regimeA_total_bound`: complete assembled bound for Regime A.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-! ## Section 1: Congruence & Single-Square Character Sum Bounds -/

/-- If `w₁` is primary and `w₂` agrees with `w₁` mod 8 on `re` and mod 4 on `im`,
then `w₂` is primary. -/
lemma isPrimary_of_zmod8_im4 {w₁ w₂ : GaussianInt} (hpri₁ : IsPrimary w₁)
    (hre8 : (w₁.re : ZMod 8) = (w₂.re : ZMod 8)) (him4 : w₁.im % 4 = w₂.im % 4) :
    IsPrimary w₂ := by
  have h8 : ((8 : ℕ) : ℤ) ∣ (w₁.re - w₂.re) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; exact sub_eq_zero.mpr hre8
  rcases h8 with ⟨t, ht⟩
  rcases hpri₁ with ⟨h1, h2, h3⟩
  refine ⟨by omega, by omega, by omega⟩

/-- Partition of `Finset.range L` by residue `r = j % q` into arithmetic progressions
`r + q * m` (`m < (L - r + q - 1) / q`, bounded by `L / q + 1`). -/
lemma sum_range_mod_partition {α : Type*} [AddCommMonoid α] {q : ℕ} (hq : 1 ≤ q)
    (L : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.range L, f j) =
      ∑ r ∈ Finset.range q,
        ∑ m ∈ Finset.range (if r < L then (L - 1 - r) / q + 1 else 0), f (r + q * m) := by
  have hmaps : ∀ j ∈ Finset.range L, j % q ∈ Finset.range q := fun j _ =>
    Finset.mem_range.mpr (Nat.mod_lt j (by omega))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt : r < q := Finset.mem_range.mp hr
  symm
  refine Finset.sum_bij (fun m _ => r + q * m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    rw [Finset.mem_range] at hm
    split_ifs at hm with hrL
    · have hmul : q * m ≤ L - 1 - r := by
        have hle : m ≤ (L - 1 - r) / q := by omega
        calc q * m ≤ q * ((L - 1 - r) / q) := Nat.mul_le_mul_left q hle
          _ ≤ L - 1 - r := Nat.mul_div_le (L - 1 - r) q
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
    · omega
  · intro m₁ _ m₂ _ heq
    have hmul : q * m₁ = q * m₂ := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmul
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjL, hjr⟩
    rw [Finset.mem_range] at hjL
    have hrL : r < L := by
      have : j % q ≤ j := Nat.mod_le j q
      omega
    refine ⟨j / q, ?_, ?_⟩
    · rw [Finset.mem_range, ite_eq_left hrL]
      have hdiv : j = r + q * (j / q) := by
        have := Nat.div_add_mod j q; omega
      have hle : j / q ≤ (L - 1 - r) / q := by
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
        omega
      omega
    · have := Nat.div_add_mod j q; omega

/-- Helper: length of each mod-`q` progression inside `Finset.range L` is at most `L / q + 1`. -/
lemma mod_partition_len_le {q : ℕ} (L r : ℕ) :
    (if r < L then (L - 1 - r) / q + 1 else 0) ≤ L / q + 1 := by
  split_ifs with h
  · exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1
  · exact Nat.zero_le _

/-- Helper: for odd `d_a ≥ 2`, `Nat.Coprime d_a w₁.re.natAbs`, letting
`t = ((w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹).val`, we have
`(d_a : ℤ) ∣ detIm w₁ w₂ ↔ (d_a : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re)`. -/
lemma dvd_detIm_iff_slope_sub {d_a : ℕ} (hda : 1 ≤ d_a) {w₁ w₂ : GaussianInt}
    (hcop : Nat.Coprime d_a w₁.re.natAbs) :
    let t := ((w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹).val
    (d_a : ℤ) ∣ detIm w₁ w₂ ↔ (d_a : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) := by
  dsimp only
  have : NeZero d_a := ⟨by omega⟩
  set t := ((w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹).val
  have hu : IsUnit (w₁.re : ZMod d_a) := by
    have huN : IsUnit ((w₁.re.natAbs : ℕ) : ZMod d_a) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
    rcases Int.natAbs_eq w₁.re with hpos | hneg
    · rwa [hpos, Int.cast_natCast]
    · have heq : (w₁.re : ZMod d_a) = -((w₁.re.natAbs : ℕ) : ZMod d_a) := by
        have h1 : w₁.re = -(w₁.re.natAbs : ℤ) := by omega
        conv_lhs => rw [h1]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [heq]; exact huN.neg
  have hinv : (w₁.re : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
  have ht_cast : (t : ZMod d_a) = (w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹ :=
    ZMod.natCast_zmod_val _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold detIm; push_cast
  rw [ht_cast]
  have hrel : (w₁.im : ZMod d_a) * (w₂.re : ZMod d_a) - (w₁.re : ZMod d_a) * (w₂.im : ZMod d_a) =
      -(w₁.re : ZMod d_a) * ((w₂.im : ZMod d_a) - (w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹ * (w₂.re : ZMod d_a)) := by
    calc (w₁.im : ZMod d_a) * (w₂.re : ZMod d_a) - (w₁.re : ZMod d_a) * (w₂.im : ZMod d_a)
        = ((w₁.re : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹) * (w₁.im : ZMod d_a) * (w₂.re : ZMod d_a) -
            (w₁.re : ZMod d_a) * (w₂.im : ZMod d_a) := by rw [hinv, one_mul]
      _ = _ := by ring
  rw [hrel]
  constructor
  · intro h
    have hmul : (w₁.re : ZMod d_a)⁻¹ * (-(w₁.re : ZMod d_a) *
        ((w₂.im : ZMod d_a) - (w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹ * (w₂.re : ZMod d_a))) = 0 := by
      rw [h, mul_zero]
    have hsimp : (w₁.re : ZMod d_a)⁻¹ * (-(w₁.re : ZMod d_a) *
        ((w₂.im : ZMod d_a) - (w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹ * (w₂.re : ZMod d_a))) =
        -((w₂.im : ZMod d_a) - (w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹ * (w₂.re : ZMod d_a)) := by
      calc _ = -((w₁.re : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹) *
              ((w₂.im : ZMod d_a) - (w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹ * (w₂.re : ZMod d_a)) := by ring
        _ = _ := by rw [hinv]; ring
    rw [hsimp, neg_eq_zero] at hmul; exact hmul
  · intro h; rw [h, mul_zero]

/-- **Single-Square 2D Lattice Bound for `d_a ≥ 2`** (Regime A, Case A-i):
applies `direct_jacobi_line_sum_ge2_le` to each residue class mod `q₀ = 2^(e' + 3) * coprimePart g d_a * d_b * k`. -/
theorem sum_gridSquare_da_ge2_le {L L_sq ix iy e' g d_a d_b k : ℕ}
    (hg : 1 ≤ g) (hg_sqf : Squarefree g)
    (hda : 2 ≤ d_a) (hda_odd : Odd d_a) (hda_sqf : Squarefree d_a)
    (hdb : 1 ≤ d_b) (hcop_ab : Nat.Coprime d_a d_b)
    (hk : 1 ≤ k) (hcop_ka : Nat.Coprime k d_a)
    {w₁ : GaussianInt} (hcop_re : Nat.Coprime d_a w₁.re.natAbs) :
    let g_cop := coprimePart g d_a
    let q₀ := 2 ^ (e' + 3) * g_cop * d_b * k
    |∑ w₂ ∈ gridSquare L L_sq ix iy,
        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
           ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (g : ℤ) ∣ detIm w₁ w₂ ∧
           (d_a : ℤ) ∣ detIm w₁ w₂ then
          (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
        else 0| ≤
      (q₀ : ℝ) ^ 2 *
        ((2 * ((L_sq / q₀ + 1 : ℕ) : ℝ)) * (Real.log (d_a : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
          Real.sqrt (d_a : ℝ) * (Real.log (d_a : ℝ) + 2) ^ 2) := by
  dsimp only
  set g_cop := coprimePart g d_a
  set g_sh := sharedPart g d_a
  set q₀ := 2 ^ (e' + 3) * g_cop * d_b * k
  have hg_eq : g_cop * g_sh = g := coprimePart_mul_sharedPart hg
  have hg_cop_pos : 1 ≤ g_cop := Nat.pos_of_dvd_of_pos ⟨g_sh, hg_eq.symm⟩ hg
  have hg_sh_pos : 1 ≤ g_sh := Nat.pos_of_dvd_of_pos ⟨g_cop, by rw [mul_comm]; exact hg_eq.symm⟩ hg
  have hq₀_pos : 1 ≤ q₀ := by
    have h2 : 1 ≤ 2 ^ (e' + 3) := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h2 hg_cop_pos) hdb) hk
  have hg_sh_dvd_da : g_sh ∣ d_a := by
    have hsh_sqf : Squarefree g_sh := hg_sqf.squarefree_of_dvd ⟨g_cop, by rw [mul_comm]; exact hg_eq.symm⟩
    have hsub := sharedPart_primeFactors_subset (m := g) (q₀ := d_a) hg (by omega)
    have hprod_sh : g_sh = ∏ p ∈ g_sh.primeFactors, p := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : g_sh ≠ 0)
      have h1 : ∀ p ∈ g_sh.primeFactors, g_sh.factorization p = 1 := fun p hp => by
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hge : 1 ≤ g_sh.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hle : g_sh.factorization p ≤ 1 := by
          by_contra h2; push Not at h2
          have hd : p * p ∣ g_sh := by
            rw [← sq]
            exact dvd_trans (pow_dvd_pow p (by omega : 2 ≤ g_sh.factorization p)) (Nat.ordProj_dvd g_sh p)
          exact hprime.ne_one (Nat.isUnit_iff.mp (hsh_sqf p hd))
        omega
      have h2 : g_sh = ∏ p ∈ g_sh.primeFactors, p ^ (g_sh.factorization p) := by
        simpa [Finsupp.prod, Nat.support_factorization] using h.symm
      conv_lhs => rw [h2]
      exact Finset.prod_congr rfl (fun p hp => by rw [h1 p hp, pow_one])
    rw [hprod_sh]
    have hprodZ : (∏ p ∈ g_sh.primeFactors, p) ∣ d_a := by
      have hpair : Set.Pairwise (g_sh.primeFactors : Set ℕ) (fun p₁ p₂ => Nat.Coprime p₁ p₂) :=
        fun p₁ hp₁ p₂ hp₂ hne =>
          (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp₁))
            (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp₂))).mpr hne
      have hdvd_each : ∀ p ∈ g_sh.primeFactors, p ∣ d_a := fun p hp =>
        Nat.dvd_of_mem_primeFactors (hsub hp)
      have hnat : ∀ s : Finset ℕ, Set.Pairwise (s : Set ℕ) Nat.Coprime →
          (∀ p ∈ s, p ∣ d_a) → (∏ p ∈ s, p) ∣ d_a := by
        intro s
        induction s using Finset.induction_on with
        | empty => intros; simp
        | @insert a s' ha ih =>
          intro hp hall
          rw [Finset.prod_insert ha]
          have hcop_s : Nat.Coprime a (∏ p ∈ s', p) :=
            Nat.Coprime.prod_right (fun p hp' =>
              hp (Finset.mem_coe.mpr (Finset.mem_insert_self a s'))
                 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp'))
                 (fun h => ha (h ▸ hp')))
          exact hcop_s.mul_dvd_of_dvd_of_dvd (hall a (Finset.mem_insert_self a s'))
            (ih (fun x hx y hy hne => hp (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
              (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy))) hne)
              (fun p hp' => hall p (Finset.mem_insert_of_mem hp')))
      exact hnat _ hpair hdvd_each
    exact hprodZ
  have hcop_q0_da : Nat.Coprime q₀ d_a := by
    have h2 : Nat.Coprime (2 ^ (e' + 3)) d_a := (Nat.coprime_two_left.mpr hda_odd).pow_left _
    have hg1 : Nat.Coprime g_cop d_a := coprimePart_coprime
    exact ((h2.mul_left hg1).mul_left hcop_ab.symm).mul_left hcop_ka
  have hre_iff : ∀ w₂ : GaussianInt,
      ((g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂) ↔
      ((g_cop : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂) := fun w₂ => by
    constructor
    · rintro ⟨hgw, hdw⟩
      exact ⟨dvd_trans (Int.natCast_dvd_natCast.mpr ⟨g_sh, hg_eq.symm⟩) hgw, hdw⟩
    · rintro ⟨hgc, hdw⟩
      have hshw : (g_sh : ℤ) ∣ detIm w₁ w₂ :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hg_sh_dvd_da) hdw
      have hcop_gs : Nat.Coprime g_cop g_sh :=
        (coprimePart_coprime (m := g) (q₀ := d_a)).coprime_dvd_right hg_sh_dvd_da
      have hmul : ((g_cop * g_sh : ℕ) : ℤ) ∣ detIm w₁ w₂ := by
        exact Int.natCast_dvd.mpr
          (hcop_gs.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hgc) (Int.natCast_dvd.mp hshw))
      rw [hg_eq] at hmul
      exact ⟨hmul, hdw⟩
  set x₀ := gridOrigin L L_sq ix
  set y₀ := gridOrigin L L_sq iy
  set t := ((w₁.im : ZMod d_a) * (w₁.re : ZMod d_a)⁻¹).val
  let P_q0 : ℤ → ℤ → Prop := fun a b =>
    (w₁.re : ZMod 8) = (a : ZMod 8) ∧ w₁.im % 4 = b % 4 ∧
    (d_b : ℤ) ∣ a ∧ (k : ℤ) ∣ a ∧ (k : ℤ) ∣ b ∧
    ((2 ^ e' : ℕ) : ℤ) ∣ (w₁.im * a - w₁.re * b) ∧ (g_cop : ℤ) ∣ (w₁.im * a - w₁.re * b)
  have hP_shift : ∀ (a b : ℤ) (i j : ℕ),
      P_q0 (a + (q₀ : ℤ) * (i : ℤ)) (b + (q₀ : ℤ) * (j : ℤ)) ↔ P_q0 a b := by
    intro a b i j
    have h8_dvd : (8 : ℤ) ∣ (q₀ : ℤ) := by
      have : 8 ∣ 2 ^ (e' + 3) := ⟨2 ^ e', by rw [pow_add]; ring⟩
      have : 8 ∣ q₀ := dvd_trans this ⟨g_cop * d_b * k, by dsimp only [q₀]; ring⟩
      exact Int.natCast_dvd_natCast.mpr this
    have h4_dvd : (4 : ℤ) ∣ (q₀ : ℤ) := dvd_trans ⟨2, by norm_num⟩ h8_dvd
    have h2e_dvd : ((2 ^ e' : ℕ) : ℤ) ∣ (q₀ : ℤ) := by
      have : 2 ^ e' ∣ 2 ^ (e' + 3) := ⟨8, by rw [pow_add]; ring⟩
      exact Int.natCast_dvd_natCast.mpr (dvd_trans this ⟨g_cop * d_b * k, by dsimp only [q₀]; ring⟩)
    have hdb_dvd : (d_b : ℤ) ∣ (q₀ : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨2 ^ (e' + 3) * g_cop * k, by dsimp only [q₀]; ring⟩
    have hk_dvd : (k : ℤ) ∣ (q₀ : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨2 ^ (e' + 3) * g_cop * d_b, by dsimp only [q₀]; ring⟩
    have hgc_dvd : (g_cop : ℤ) ∣ (q₀ : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨2 ^ (e' + 3) * d_b * k, by dsimp only [q₀]; ring⟩
    have hz8 : ((a + (q₀ : ℤ) * (i : ℤ) : ℤ) : ZMod 8) = (a : ZMod 8) := by
      have h0 : (q₀ : ZMod 8) = 0 := by
        have h' : ((q₀ : ℤ) : ZMod 8) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd (q₀ : ℤ) 8).mpr (by simpa using h8_dvd)
        simpa using h'
      push_cast; rw [h0]; ring
    have hm4 : (b + (q₀ : ℤ) * (j : ℤ)) % 4 = b % 4 := by
      rcases h4_dvd with ⟨c, hc⟩
      have : b + (q₀ : ℤ) * (j : ℤ) = b + 4 * (c * (j : ℤ)) := by rw [hc]; ring
      rw [this, Int.add_mul_emod_self_left]
    have hdet_diff : w₁.im * (a + (q₀ : ℤ) * (i : ℤ)) - w₁.re * (b + (q₀ : ℤ) * (j : ℤ)) =
        (w₁.im * a - w₁.re * b) + (q₀ : ℤ) * (w₁.im * (i : ℤ) - w₁.re * (j : ℤ)) := by ring
    dsimp only [P_q0]
    rw [hz8, hm4, hdet_diff]
    have hdvd_shift : ∀ {m : ℤ} (hm : m ∣ (q₀ : ℤ)) (u v : ℤ), (m ∣ u + (q₀ : ℤ) * v ↔ m ∣ u) :=
      fun hm u v => dvd_add_left (dvd_mul_of_dvd_left hm v)
    rw [hdvd_shift hdb_dvd, hdvd_shift hk_dvd, hdvd_shift hk_dvd,
        hdvd_shift h2e_dvd, hdvd_shift hgc_dvd]
  have hj_db_shift : ∀ (b : ℤ) (j : ℕ), jacobiSym (b + (q₀ : ℤ) * (j : ℤ)) d_b = jacobiSym b d_b := by
    intro b j
    have hdb_dvd : (d_b : ℤ) ∣ (q₀ : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨2 ^ (e' + 3) * g_cop * k, by dsimp only [q₀]; ring⟩
    rcases hdb_dvd with ⟨c, hc⟩
    have hmod : (b + (q₀ : ℤ) * (j : ℤ)) % (d_b : ℤ) = b % (d_b : ℤ) := by
      have : b + (q₀ : ℤ) * (j : ℤ) = b + (d_b : ℤ) * (c * (j : ℤ)) := by rw [hc]; ring
      rw [this, Int.add_mul_emod_self_left]
    exact jacobiSym.mod_left' hmod
  -- Rewrite the `gridSquare` sum as a double sum over `Finset.range L_sq × Finset.range L_sq`
  have hsq_eq : (∑ w₂ ∈ gridSquare L L_sq ix iy,
        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
           ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (g : ℤ) ∣ detIm w₁ w₂ ∧
           (d_a : ℤ) ∣ detIm w₁ w₂ then
          (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
        else 0) =
      ∑ px ∈ Finset.range L_sq, ∑ py ∈ Finset.range L_sq,
        if P_q0 (x₀ + (px : ℤ)) (y₀ + (py : ℤ)) ∧
           (d_a : ℤ) ∣ ((y₀ + (py : ℤ)) - (t : ℤ) * (x₀ + (px : ℤ))) then
          (jacobiSym (y₀ + (py : ℤ)) d_b : ℝ) * (jacobiSym (x₀ + (px : ℤ)) d_a : ℝ)
        else 0 := by
    unfold gridSquare
    rw [Finset.sum_image (by
      intro p₁ _ p₂ _ h
      have h1 : gridOrigin L L_sq ix + (p₁.1 : ℤ) = gridOrigin L L_sq ix + (p₂.1 : ℤ) := congrArg Zsqrtd.re h
      have h2 : gridOrigin L L_sq iy + (p₁.2 : ℤ) = gridOrigin L L_sq iy + (p₂.2 : ℤ) := congrArg Zsqrtd.im h
      ext <;> omega), Finset.sum_product]
    refine Finset.sum_congr rfl fun px _ => Finset.sum_congr rfl fun py _ => ?_
    set w₂ : GaussianInt := ⟨x₀ + (px : ℤ), y₀ + (py : ℤ)⟩
    have hiff : ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
           ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (g : ℤ) ∣ detIm w₁ w₂ ∧
           (d_a : ℤ) ∣ detIm w₁ w₂) ↔
        (P_q0 (x₀ + (px : ℤ)) (y₀ + (py : ℤ)) ∧
           (d_a : ℤ) ∣ ((y₀ + (py : ℤ)) - (t : ℤ) * (x₀ + (px : ℤ)))) := by
      have h1 := hre_iff w₂
      have h2 := dvd_detIm_iff_slope_sub (by omega : 1 ≤ d_a) hcop_re (w₂ := w₂)
      dsimp only [P_q0, detIm, w₂] at h1 h2 ⊢
      tauto
    simp only [hiff, w₂]
  rw [hsq_eq]
  rw [sum_range_mod_partition hq₀_pos L_sq]
  have hpart_inner : ∀ r_a ∈ Finset.range q₀,
      (∑ m ∈ Finset.range (if r_a < L_sq then (L_sq - 1 - r_a) / q₀ + 1 else 0),
        ∑ py ∈ Finset.range L_sq,
          if P_q0 (x₀ + ((r_a + q₀ * m : ℕ) : ℤ)) (y₀ + (py : ℤ)) ∧
             (d_a : ℤ) ∣ ((y₀ + (py : ℤ)) - (t : ℤ) * (x₀ + ((r_a + q₀ * m : ℕ) : ℤ))) then
            (jacobiSym (y₀ + (py : ℤ)) d_b : ℝ) * (jacobiSym (x₀ + ((r_a + q₀ * m : ℕ) : ℤ)) d_a : ℝ)
          else 0) =
      ∑ r_b ∈ Finset.range q₀,
        ∑ i ∈ Finset.range (if r_a < L_sq then (L_sq - 1 - r_a) / q₀ + 1 else 0),
          ∑ j ∈ Finset.range (if r_b < L_sq then (L_sq - 1 - r_b) / q₀ + 1 else 0),
            if P_q0 (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ)) (y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) ∧
               (d_a : ℤ) ∣ ((y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) -
                 (t : ℤ) * (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ))) then
              (jacobiSym (y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) d_b : ℝ) *
                (jacobiSym (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
            else 0 := by
    intro r_a _
    have h1 : ∀ i,
        (∑ py ∈ Finset.range L_sq,
          if P_q0 (x₀ + ((r_a + q₀ * i : ℕ) : ℤ)) (y₀ + (py : ℤ)) ∧
             (d_a : ℤ) ∣ ((y₀ + (py : ℤ)) - (t : ℤ) * (x₀ + ((r_a + q₀ * i : ℕ) : ℤ))) then
            (jacobiSym (y₀ + (py : ℤ)) d_b : ℝ) * (jacobiSym (x₀ + ((r_a + q₀ * i : ℕ) : ℤ)) d_a : ℝ)
          else 0) =
        ∑ r_b ∈ Finset.range q₀,
          ∑ j ∈ Finset.range (if r_b < L_sq then (L_sq - 1 - r_b) / q₀ + 1 else 0),
            if P_q0 (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ)) (y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) ∧
               (d_a : ℤ) ∣ ((y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) -
                 (t : ℤ) * (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ))) then
              (jacobiSym (y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) d_b : ℝ) *
                (jacobiSym (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
            else 0 := fun i => by
      rw [sum_range_mod_partition hq₀_pos L_sq]
      refine Finset.sum_congr rfl fun r_b _ => Finset.sum_congr rfl fun j _ => ?_
      have hx : x₀ + ((r_a + q₀ * i : ℕ) : ℤ) = x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ) := by push_cast; ring
      have hy : y₀ + ((r_b + q₀ * j : ℕ) : ℤ) = y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ) := by push_cast; ring
      rw [hx, hy]
    simp_rw [h1]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl hpart_inner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_r : ∀ r_a ∈ Finset.range q₀,
      |∑ r_b ∈ Finset.range q₀,
        ∑ i ∈ Finset.range (if r_a < L_sq then (L_sq - 1 - r_a) / q₀ + 1 else 0),
          ∑ j ∈ Finset.range (if r_b < L_sq then (L_sq - 1 - r_b) / q₀ + 1 else 0),
            if P_q0 (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ)) (y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) ∧
               (d_a : ℤ) ∣ ((y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) -
                 (t : ℤ) * (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ))) then
              (jacobiSym (y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) d_b : ℝ) *
                (jacobiSym (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
            else 0| ≤
      (q₀ : ℝ) *
        ((2 * ((L_sq / q₀ + 1 : ℕ) : ℝ)) * (Real.log (d_a : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
          Real.sqrt (d_a : ℝ) * (Real.log (d_a : ℝ) + 2) ^ 2) := by
    intro r_a _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    set L_a := if r_a < L_sq then (L_sq - 1 - r_a) / q₀ + 1 else 0
    have hLa : (L_a : ℝ) ≤ ((L_sq / q₀ + 1 : ℕ) : ℝ) := by exact_mod_cast mod_partition_len_le L_sq r_a
    have hinner_rb : ∀ r_b ∈ Finset.range q₀,
        |∑ i ∈ Finset.range L_a,
          ∑ j ∈ Finset.range (if r_b < L_sq then (L_sq - 1 - r_b) / q₀ + 1 else 0),
            if P_q0 (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ)) (y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) ∧
               (d_a : ℤ) ∣ ((y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) -
                 (t : ℤ) * (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ))) then
              (jacobiSym (y₀ + (r_b : ℤ) + (q₀ : ℤ) * (j : ℤ)) d_b : ℝ) *
                (jacobiSym (x₀ + (r_a : ℤ) + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
            else 0| ≤
        (2 * ((L_sq / q₀ + 1 : ℕ) : ℝ)) * (Real.log (d_a : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
          Real.sqrt (d_a : ℝ) * (Real.log (d_a : ℝ) + 2) ^ 2 := by
      intro r_b _
      set L_b := if r_b < L_sq then (L_sq - 1 - r_b) / q₀ + 1 else 0
      have hLb : (L_b : ℝ) ≤ ((L_sq / q₀ + 1 : ℕ) : ℝ) := by exact_mod_cast mod_partition_len_le L_sq r_b
      set a₀ := x₀ + (r_a : ℤ)
      set b₀ := y₀ + (r_b : ℤ)
      have hda_log_nn : 0 ≤ Real.log (d_a : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d_a))
      by_cases hP : P_q0 a₀ b₀
      · have hsimp : (∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
            if P_q0 (a₀ + (q₀ : ℤ) * (i : ℤ)) (b₀ + (q₀ : ℤ) * (j : ℤ)) ∧
               (d_a : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ))) then
              (jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) d_b : ℝ) *
                (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
            else 0) =
          (jacobiSym b₀ d_b : ℝ) *
            ∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
              if (d_a : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ))) then
                (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
              else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [hP_shift a₀ b₀ i j, hj_db_shift b₀ j, hP, true_and]
          split_ifs <;> ring
        rw [hsimp, abs_mul]
        have hj1 : |(jacobiSym b₀ d_b : ℝ)| ≤ 1 := by
          rcases jacobiSym.trichotomy b₀ d_b with h | h | h <;> simp [h]
        have hC_eq : |∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
              if (d_a : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ))) then
                (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
              else 0| =
            ‖∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
              if (d_a : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ))) then
                (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d_a : ℂ)
              else 0‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real]
          congr 1
          push_cast
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp
        have hdirect := direct_jacobi_line_sum_ge2_le hda hda_odd hda_sqf hcop_q0_da t a₀ b₀ L_a L_b
        have hdirectR : |∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
              if (d_a : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ))) then
                (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
              else 0| ≤
            ((L_a : ℝ) + (L_b : ℝ)) * (Real.log (d_a : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
              Real.sqrt (d_a : ℝ) * (Real.log (d_a : ℝ) + 2) ^ 2 := by
          rw [hC_eq]; exact hdirect
        have hbound : |(jacobiSym b₀ d_b : ℝ)| *
            |∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
              if (d_a : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ))) then
                (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
              else 0| ≤
            ((L_a : ℝ) + (L_b : ℝ)) * (Real.log (d_a : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
              Real.sqrt (d_a : ℝ) * (Real.log (d_a : ℝ) + 2) ^ 2 := by
          calc |(jacobiSym b₀ d_b : ℝ)| * _
              ≤ 1 * _ := mul_le_mul_of_nonneg_right hj1 (abs_nonneg _)
            _ = _ := one_mul _
            _ ≤ _ := hdirectR
        refine hbound.trans ?_
        have hsum_ab : (L_a : ℝ) + (L_b : ℝ) ≤ 2 * ((L_sq / q₀ + 1 : ℕ) : ℝ) := by linarith
        gcongr
      · have hzero : (∑ i ∈ Finset.range L_a, ∑ j ∈ Finset.range L_b,
            if P_q0 (a₀ + (q₀ : ℤ) * (i : ℤ)) (b₀ + (q₀ : ℤ) * (j : ℤ)) ∧
               (d_a : ℤ) ∣ ((b₀ + (q₀ : ℤ) * (j : ℤ)) - (t : ℤ) * (a₀ + (q₀ : ℤ) * (i : ℤ))) then
              (jacobiSym (b₀ + (q₀ : ℤ) * (j : ℤ)) d_b : ℝ) *
                (jacobiSym (a₀ + (q₀ : ℤ) * (i : ℤ)) d_a : ℝ)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          simp only [hP_shift a₀ b₀ i j, hP, false_and, ite_false]
        rw [hzero, abs_zero]
        positivity
    refine (Finset.sum_le_sum hinner_rb).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum hper_r).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, ← sq]

/-- **Single-Square 1D Progression Bound for `d_a = 1, d_b ≥ 2`** (Regime A, Case A-ii):
applies `abs_sum_jacobi_arithProg_le` (`RoughFIDispersionTypeI2a`) for each fixed `w₂.re`
and residue class of `w₂.im` mod `q_im = 2^(e' + 2) * coprimePart g d_b * k`. -/
theorem sum_gridSquare_da_eq1_le {L L_sq ix iy e' g d_b k : ℕ}
    (hg : 1 ≤ g) (hg_sqf : Squarefree g)
    (hdb : 2 ≤ d_b) (hdb_odd : Odd d_b) (hdb_sqf : Squarefree d_b)
    (hk : 1 ≤ k) (hcop_kb : Nat.Coprime k d_b)
    {w₁ : GaussianInt} (hdb_re1 : (d_b : ℤ) ∣ w₁.re) :
    let g_cop := coprimePart g d_b
    let q_im := 2 ^ (e' + 2) * g_cop * k
    |∑ w₂ ∈ gridSquare L L_sq ix iy,
        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
           ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (g : ℤ) ∣ detIm w₁ w₂ then
          (jacobiSym w₂.im d_b : ℝ)
        else 0| ≤
      (L_sq : ℝ) * (q_im : ℝ) * ((d_b.divisors.card : ℝ) * Real.sqrt (d_b : ℝ) * (Real.log (d_b : ℝ) + 1)) := by
  dsimp only
  set g_cop := coprimePart g d_b
  set g_sh := sharedPart g d_b
  set q_im := 2 ^ (e' + 2) * g_cop * k
  have hg_eq : g_cop * g_sh = g := coprimePart_mul_sharedPart hg
  have hg_cop_pos : 1 ≤ g_cop := Nat.pos_of_dvd_of_pos ⟨g_sh, hg_eq.symm⟩ hg
  have hg_sh_pos : 1 ≤ g_sh := Nat.pos_of_dvd_of_pos ⟨g_cop, by rw [mul_comm]; exact hg_eq.symm⟩ hg
  have hqim_pos : 1 ≤ q_im := Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow _ _ (by norm_num)) hg_cop_pos) hk
  have hg_sh_dvd_db : g_sh ∣ d_b := by
    have hsh_sqf : Squarefree g_sh := hg_sqf.squarefree_of_dvd ⟨g_cop, by rw [mul_comm]; exact hg_eq.symm⟩
    have hsub := sharedPart_primeFactors_subset (m := g) (q₀ := d_b) hg (by omega)
    have hprod_sh : g_sh = ∏ p ∈ g_sh.primeFactors, p := by
      have h := Nat.prod_factorization_pow_eq_self (by omega : g_sh ≠ 0)
      have h1 : ∀ p ∈ g_sh.primeFactors, g_sh.factorization p = 1 := fun p hp => by
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hge : 1 ≤ g_sh.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hle : g_sh.factorization p ≤ 1 := by
          by_contra h2; push Not at h2
          have hd : p * p ∣ g_sh := by
            rw [← sq]
            exact dvd_trans (pow_dvd_pow p (by omega : 2 ≤ g_sh.factorization p)) (Nat.ordProj_dvd g_sh p)
          exact hprime.ne_one (Nat.isUnit_iff.mp (hsh_sqf p hd))
        omega
      have h2 : g_sh = ∏ p ∈ g_sh.primeFactors, p ^ (g_sh.factorization p) := by
        simpa [Finsupp.prod, Nat.support_factorization] using h.symm
      conv_lhs => rw [h2]
      exact Finset.prod_congr rfl (fun p hp => by rw [h1 p hp, pow_one])
    rw [hprod_sh]
    have hpair : Set.Pairwise (g_sh.primeFactors : Set ℕ) Nat.Coprime :=
      fun p₁ hp₁ p₂ hp₂ hne =>
        (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp₁))
          (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp₂))).mpr hne
    have hnat : ∀ s : Finset ℕ, Set.Pairwise (s : Set ℕ) Nat.Coprime →
        (∀ p ∈ s, p ∣ d_b) → (∏ p ∈ s, p) ∣ d_b := by
      intro s
      induction s using Finset.induction_on with
      | empty => intros; simp
      | @insert a s' ha ih =>
        intro hp hall
        rw [Finset.prod_insert ha]
        have hcop_s : Nat.Coprime a (∏ p ∈ s', p) :=
          Nat.Coprime.prod_right (fun p hp' =>
            hp (Finset.mem_coe.mpr (Finset.mem_insert_self a s'))
               (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hp'))
               (fun h => ha (h ▸ hp')))
        exact hcop_s.mul_dvd_of_dvd_of_dvd (hall a (Finset.mem_insert_self a s'))
          (ih (fun x hx y hy hne => hp (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hy))) hne)
            (fun p hp' => hall p (Finset.mem_insert_of_mem hp')))
    exact hnat _ hpair (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
  have hcop_qim_db : Nat.Coprime q_im d_b := by
    have h2 : Nat.Coprime (2 ^ (e' + 2)) d_b := (Nat.coprime_two_left.mpr hdb_odd).pow_left _
    have hg1 : Nat.Coprime g_cop d_b := coprimePart_coprime
    exact (h2.mul_left hg1).mul_left hcop_kb
  have hcopPart_db : coprimePart d_b q_im = d_b := by
    have h1 := coprimePart_mul_sharedPart (m := d_b) (q₀ := q_im) (by omega)
    have hsh1 : sharedPart d_b q_im = 1 := by
      have hsub := sharedPart_primeFactors_subset (m := d_b) (q₀ := q_im) (by omega) hqim_pos
      have hsh_dvd : sharedPart d_b q_im ∣ d_b := ⟨coprimePart d_b q_im, by rw [mul_comm]; exact h1.symm⟩
      by_contra hne
      have hsh_pos : 1 ≤ sharedPart d_b q_im := Nat.pos_of_dvd_of_pos hsh_dvd (by omega)
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
      have hp_mem : p ∈ (sharedPart d_b q_im).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩
      have hp_qim : p ∣ q_im := Nat.dvd_of_mem_primeFactors (hsub hp_mem)
      have hp_db : p ∣ d_b := dvd_trans hp_dvd hsh_dvd
      have hdiv1 : p ∣ Nat.gcd q_im d_b := Nat.dvd_gcd hp_qim hp_db
      rw [hcop_qim_db.gcd_eq_one] at hdiv1
      exact hp_prime.not_dvd_one hdiv1
    rw [hsh1, mul_one] at h1; exact h1
  have hnsq_db : ¬ IsSquare (coprimePart d_b q_im) := by
    rw [hcopPart_db]
    rintro ⟨t, ht⟩
    have ht_dvd : t * t ∣ d_b := ⟨1, by omega⟩
    have hu : IsUnit t := hdb_sqf t ht_dvd
    have ht1 : t = 1 := Nat.isUnit_iff.mp hu
    rw [ht1] at ht; omega
  set x₀ := gridOrigin L L_sq ix
  set y₀ := gridOrigin L L_sq iy
  let P_im : ℤ → ℤ → Prop := fun a b =>
    (w₁.re : ZMod 8) = (a : ZMod 8) ∧ w₁.im % 4 = b % 4 ∧
    (d_b : ℤ) ∣ a ∧ (k : ℤ) ∣ a ∧ (k : ℤ) ∣ b ∧
    ((2 ^ e' : ℕ) : ℤ) ∣ (w₁.im * a - w₁.re * b) ∧ (g_cop : ℤ) ∣ (w₁.im * a - w₁.re * b)
  have hP_shift_b : ∀ (a b : ℤ) (j : ℕ), P_im a (b + (q_im : ℤ) * (j : ℤ)) ↔ P_im a b := by
    intro a b j
    have h4_dvd : (4 : ℤ) ∣ (q_im : ℤ) := by
      have : 4 ∣ 2 ^ (e' + 2) := ⟨2 ^ e', by rw [pow_add]; ring⟩
      exact Int.natCast_dvd_natCast.mpr (dvd_trans this ⟨g_cop * k, by dsimp only [q_im]; ring⟩)
    have h2e_dvd : ((2 ^ e' : ℕ) : ℤ) ∣ (q_im : ℤ) := by
      have : 2 ^ e' ∣ 2 ^ (e' + 2) := ⟨4, by rw [pow_add]; ring⟩
      exact Int.natCast_dvd_natCast.mpr (dvd_trans this ⟨g_cop * k, by dsimp only [q_im]; ring⟩)
    have hk_dvd : (k : ℤ) ∣ (q_im : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨2 ^ (e' + 2) * g_cop, by dsimp only [q_im]; ring⟩
    have hgc_dvd : (g_cop : ℤ) ∣ (q_im : ℤ) :=
      Int.natCast_dvd_natCast.mpr ⟨2 ^ (e' + 2) * k, by dsimp only [q_im]; ring⟩
    have hm4 : (b + (q_im : ℤ) * (j : ℤ)) % 4 = b % 4 := by
      rcases h4_dvd with ⟨c, hc⟩
      have : b + (q_im : ℤ) * (j : ℤ) = b + 4 * (c * (j : ℤ)) := by rw [hc]; ring
      rw [this, Int.add_mul_emod_self_left]
    have hdet_diff : w₁.im * a - w₁.re * (b + (q_im : ℤ) * (j : ℤ)) =
        (w₁.im * a - w₁.re * b) + (q_im : ℤ) * (-(w₁.re * (j : ℤ))) := by ring
    dsimp only [P_im]
    rw [hm4, hdet_diff]
    have hdvd_shift : ∀ {m : ℤ} (hm : m ∣ (q_im : ℤ)) (u v : ℤ), (m ∣ u + (q_im : ℤ) * v ↔ m ∣ u) :=
      fun hm u v => dvd_add_left (dvd_mul_of_dvd_left hm v)
    rw [hdvd_shift hk_dvd, hdvd_shift h2e_dvd, hdvd_shift hgc_dvd]
  have hsq_eq : (∑ w₂ ∈ gridSquare L L_sq ix iy,
        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
           ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (g : ℤ) ∣ detIm w₁ w₂ then
          (jacobiSym w₂.im d_b : ℝ)
        else 0) =
      ∑ px ∈ Finset.range L_sq, ∑ py ∈ Finset.range L_sq,
        if P_im (x₀ + (px : ℤ)) (y₀ + (py : ℤ)) then (jacobiSym (y₀ + (py : ℤ)) d_b : ℝ) else 0 := by
    unfold gridSquare
    rw [Finset.sum_image (by
      intro p₁ _ p₂ _ h
      have h1 : gridOrigin L L_sq ix + (p₁.1 : ℤ) = gridOrigin L L_sq ix + (p₂.1 : ℤ) := congrArg Zsqrtd.re h
      have h2 : gridOrigin L L_sq iy + (p₁.2 : ℤ) = gridOrigin L L_sq iy + (p₂.2 : ℤ) := congrArg Zsqrtd.im h
      ext <;> omega), Finset.sum_product]
    refine Finset.sum_congr rfl fun px _ => Finset.sum_congr rfl fun py _ => ?_
    set a := x₀ + (px : ℤ)
    set b := y₀ + (py : ℤ)
    have hiff : ((w₁.re : ZMod 8) = (a : ZMod 8) ∧ w₁.im % 4 = b % 4 ∧
           (d_b : ℤ) ∣ a ∧ (k : ℤ) ∣ a ∧ (k : ℤ) ∣ b ∧
           ((2 ^ e' : ℕ) : ℤ) ∣ (w₁.im * a - w₁.re * b) ∧ (g : ℤ) ∣ (w₁.im * a - w₁.re * b)) ↔
        P_im a b := by
      dsimp only [P_im]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨h1, h2, h3, h4, h5, h6, dvd_trans (Int.natCast_dvd_natCast.mpr ⟨g_sh, hg_eq.symm⟩) h7⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hdb_det : (d_b : ℤ) ∣ (w₁.im * a - w₁.re * b) :=
          dvd_sub (dvd_mul_of_dvd_right h3 _) (dvd_mul_of_dvd_left hdb_re1 _)
        have hsh_det : (g_sh : ℤ) ∣ (w₁.im * a - w₁.re * b) :=
          dvd_trans (Int.natCast_dvd_natCast.mpr hg_sh_dvd_db) hdb_det
        have hcop_gs : Nat.Coprime g_cop g_sh :=
          (coprimePart_coprime (m := g) (q₀ := d_b)).coprime_dvd_right hg_sh_dvd_db
        have hmul : (g : ℤ) ∣ (w₁.im * a - w₁.re * b) := by
          rw [← hg_eq]
          exact Int.natCast_dvd.mpr
            (hcop_gs.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp h7) (Int.natCast_dvd.mp hsh_det))
        exact ⟨h1, h2, h3, h4, h5, h6, hmul⟩
    simp only [detIm, hiff]
  rw [hsq_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_x : ∀ px ∈ Finset.range L_sq,
      |∑ py ∈ Finset.range L_sq,
        if P_im (x₀ + (px : ℤ)) (y₀ + (py : ℤ)) then (jacobiSym (y₀ + (py : ℤ)) d_b : ℝ) else 0| ≤
      (q_im : ℝ) * ((d_b.divisors.card : ℝ) * Real.sqrt (d_b : ℝ) * (Real.log (d_b : ℝ) + 1)) := by
    intro px _
    set a := x₀ + (px : ℤ)
    rw [sum_range_mod_partition hqim_pos L_sq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_r : ∀ r_b ∈ Finset.range q_im,
        |∑ j ∈ Finset.range (if r_b < L_sq then (L_sq - 1 - r_b) / q_im + 1 else 0),
          if P_im a (y₀ + ((r_b + q_im * j : ℕ) : ℤ)) then
            (jacobiSym (y₀ + ((r_b + q_im * j : ℕ) : ℤ)) d_b : ℝ)
          else 0| ≤
        (d_b.divisors.card : ℝ) * Real.sqrt (d_b : ℝ) * (Real.log (d_b : ℝ) + 1) := by
      intro r_b _
      set L_b := if r_b < L_sq then (L_sq - 1 - r_b) / q_im + 1 else 0
      set b₀ := y₀ + (r_b : ℤ)
      have hlog_nn : 0 ≤ Real.log (d_b : ℝ) + 1 := by
        have h1 : (1 : ℝ) ≤ (d_b : ℝ) := by exact_mod_cast (by omega : 1 ≤ d_b)
        have := Real.log_nonneg h1; linarith
      have hrew : (∑ j ∈ Finset.range L_b,
          if P_im a (y₀ + ((r_b + q_im * j : ℕ) : ℤ)) then
            (jacobiSym (y₀ + ((r_b + q_im * j : ℕ) : ℤ)) d_b : ℝ)
          else 0) =
        ∑ j ∈ Finset.range L_b,
          if P_im a b₀ then (jacobiSym (b₀ + (q_im : ℤ) * (j : ℤ)) d_b : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hy : y₀ + ((r_b + q_im * j : ℕ) : ℤ) = b₀ + (q_im : ℤ) * (j : ℤ) := by
          dsimp only [b₀]; push_cast; ring
        simp only [hy, hP_shift_b a b₀ j]
      rw [hrew]
      by_cases hP : P_im a b₀
      · simp only [hP, ite_true]
        exact abs_sum_jacobi_arithProg_le hdb_odd (by omega) hqim_pos hnsq_db b₀ L_b
      · simp only [hP, ite_false, Finset.sum_const_zero, abs_zero]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hlog_nn
    refine (Finset.sum_le_sum hper_r).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum hper_x).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]

/-! ## Section 2: Bad Squares, Cutoff-Crossing Squares, and Primitivity Möbius Tail -/

/-- Helper: `gridCount L L_sq ≤ 3 * (L / L_sq + 1)` and `gridCount L L_sq * L_sq ≤ 2 * L + 2 * L_sq`. -/
lemma gridCount_mul_le {L L_sq : ℕ} (hLsq : 1 ≤ L_sq) :
    gridCount L L_sq * L_sq ≤ 2 * L + 2 * L_sq := by
  unfold gridCount
  have h1 : (2 * L / L_sq) * L_sq ≤ 2 * L := Nat.div_mul_le_self (2 * L) L_sq
  calc (2 * L / L_sq + 1) * L_sq = (2 * L / L_sq) * L_sq + L_sq := by ring
    _ ≤ 2 * L + 2 * L_sq := by omega

/-- **Bad-Squares Bound for Fixed `w₁`** (non-interior or crossing `detIm w₁ w₂ = 0`):
via Cauchy-Schwarz against `∑_{w₂ ∈ W} τ(|detIm w₁ w₂|)² ≤ 36 M (log(2M) + 1)⁴`. -/
theorem regimeA_bad_squares_tau_le {X z₀ H M L_sq : ℕ}
    (hM : 1 ≤ M) (hLsq : 1 ≤ L_sq) (hLsq_le : L_sq ≤ Nat.sqrt (2 * M))
    {z : ℝ × ℝ} (hz : z.1 ≠ 0 ∨ z.2 ≠ 0)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    let L := Nat.sqrt (2 * M)
    let N := gridCount L L_sq
    let badSq := (Finset.range N ×ˢ Finset.range N).filter fun p =>
      ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 ∨
      ((∃ w₂ ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ) ≤ 0) ∧
       (∃ w₂ ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ)))
    let W_bad := (primaryPrimitiveSet M).filter fun w₂ =>
      detIm w₁ w₂ ≠ 0 ∧ ∃ p ∈ badSq, w₂ ∈ gridSquare L L_sq p.1 p.2
    (∑ w₂ ∈ W_bad,
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ≤
      12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
        (Real.log (2 * (M : ℝ)) + 1) ^ 2 := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  set badSq := (Finset.range N ×ˢ Finset.range N).filter fun p =>
    ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 ∨
    ((∃ w₂ ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ) ≤ 0) ∧
     (∃ w₂ ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ)))
  set W_bad := (primaryPrimitiveSet M).filter fun w₂ =>
    detIm w₁ w₂ ≠ 0 ∧ ∃ p ∈ badSq, w₂ ∈ gridSquare L L_sq p.1 p.2
  have hcard_badSq : badSq.card ≤ (6 * H + 39) * N := by
    have hsub : badSq ⊆
        ((Finset.range N ×ˢ Finset.range N).filter fun p =>
          ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2) ∪
        ((Finset.range N ×ˢ Finset.range N).filter fun p =>
          (∃ w₂ ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ) ≤ 0) ∧
          (∃ w₂ ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ))) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_box, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_box, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_box, h2⟩)
    have hc1 := card_boundaryGridSquares_le (X := X) (z₀ := z₀) (H := H) (M := M) (L := L) hLsq hz
    have hw1_ne : (w₁.im : ℝ) ≠ 0 ∨ (-w₁.re : ℝ) ≠ 0 := by
      right
      have hre_ne : w₁.re ≠ 0 := by
        rcases (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1 with ⟨h, _, _⟩; omega
      have : (w₁.re : ℝ) ≠ 0 := by exact_mod_cast hre_ne
      exact neg_ne_zero.mpr this
    have hc2 := card_gridSquares_crossing_line (L := L) hLsq (w₁.im : ℝ) (-w₁.re : ℝ) 0 hw1_ne
    dsimp only at hc1 hc2
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by nlinarith))
  have hcard_Wbad : W_bad.card ≤ 4 * (6 * H + 39) * L * L_sq := by
    have hsub : W_bad ⊆ badSq.biUnion (fun p => gridSquare L L_sq p.1 p.2) := by
      intro w₂ hw₂
      rcases (Finset.mem_filter.mp hw₂).2.2 with ⟨p, hp, hwp⟩
      exact Finset.mem_biUnion.mpr ⟨p, hp, hwp⟩
    have hsq_card : ∀ p ∈ badSq, (gridSquare L L_sq p.1 p.2).card ≤ L_sq * L_sq := fun p _ => by
      unfold gridSquare
      exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range])
    have h1 := (Finset.card_le_card hsub).trans
      ((Finset.card_biUnion_le).trans (Finset.sum_le_card_nsmul _ _ (L_sq * L_sq) hsq_card))
    rw [smul_eq_mul] at h1
    have hNL : N * L_sq ≤ 4 * L := by
      have := gridCount_mul_le (L := L) hLsq
      dsimp only [N]
      omega
    calc W_bad.card ≤ badSq.card * (L_sq * L_sq) := h1
      _ ≤ ((6 * H + 39) * N) * (L_sq * L_sq) := Nat.mul_le_mul_right _ hcard_badSq
      _ = (6 * H + 39) * (N * L_sq) * L_sq := by ring
      _ ≤ (6 * H + 39) * (4 * L) * L_sq := by gcongr
      _ = 4 * (6 * H + 39) * L * L_sq := by ring
  have hsum_sq : (∑ w₂ ∈ W_bad,
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2) ≤
      36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by
    have hpt : ∀ w₂ ∈ W_bad,
        (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2 ≤
        ((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2 := fun w₂ hw₂ => by
      have hdet := (Finset.mem_filter.mp hw₂).2.1
      have hq1 : 1 ≤ (detIm w₁ w₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast card_divisors_oddPart_le _ hq1) 2
    have hsubW : W_bad ⊆ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0) := by
      intro w₂ hw₂; rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet, _⟩
      exact Finset.mem_filter.mpr ⟨hw₂M, hdet⟩
    refine (Finset.sum_le_sum hpt).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubW
      (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 2)).trans ?_
    have hmaps : ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        (detIm w₁ w₂).natAbs ∈ Finset.Icc 1 (2 * M) := fun w₂ hw₂ => by
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet⟩
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet),
        detIm_natAbs_le_two_mul hw₁ hw₂M⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ m ∈ Finset.Icc 1 (2 * M),
        (∑ w₂ ∈ ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
          (fun w₂ => (detIm w₁ w₂).natAbs = m), ((detIm w₁ w₂).natAbs.divisors.card : ℝ) ^ 2) ≤
        18 * ((Nat.divisors m).card : ℝ) ^ 2 := by
      intro m _
      rw [Finset.sum_congr rfl (fun w₂ hw₂ => by rw [(Finset.mem_filter.mp hw₂).2]),
        Finset.sum_const, nsmul_eq_mul]
      have hcard : (((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
          (fun w₂ => (detIm w₁ w₂).natAbs = m)).card ≤ 18 := by
        refine (Finset.card_le_card ?_).trans (card_w2_of_detIm_eq_le hM hw₁ (m := m))
        intro w₂ hw₂; rw [Finset.mem_filter] at hw₂ ⊢
        exact ⟨(Finset.mem_filter.mp hw₂.1).1, hw₂.2⟩
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg (Nat.cast_nonneg _) 2)
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum]
    have h := sum_divisors_pow_le 2 (2 * M) (by omega)
    have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h22] at h
    have h2M : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
    rw [h2M] at h
    calc (18 : ℝ) * ∑ m ∈ Finset.Icc 1 (2 * M), ((Nat.divisors m).card : ℝ) ^ 2
        ≤ 18 * (2 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4) :=
          mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq W_bad
    (fun _ => (1 : ℝ))
    (fun w₂ => (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hcardR : (W_bad.card : ℝ) ≤ 4 * (6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) := by
    exact_mod_cast hcard_Wbad
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (M : ℝ))
    linarith
  have hsq_nn : 0 ≤ ∑ w₂ ∈ W_bad,
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hsq_bound : (∑ w₂ ∈ W_bad,
      (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)) ^ 2 ≤
      (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
        (Real.log (2 * (M : ℝ)) + 1) ^ 2) ^ 2 := by
    refine hcs.trans ?_
    calc (W_bad.card : ℝ) * ∑ w₂ ∈ W_bad,
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) ^ 2
        ≤ (4 * (6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ)) *
          (36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 4) :=
          mul_le_mul hcardR hsum_sq hsq_nn (by positivity)
      _ = 144 * ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
          (Real.log (2 * (M : ℝ)) + 1) ^ 4 := by ring
      _ = (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
          (Real.log (2 * (M : ℝ)) + 1) ^ 2) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith [Finset.sum_nonneg (s := W_bad) (f := fun w₂ =>
    (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ))
    (fun _ _ => Nat.cast_nonneg _),
    show (0 : ℝ) ≤ 12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
      (Real.log (2 * (M : ℝ)) + 1) ^ 2 by positivity]

/-- **Cutoff-Crossing Squares Bound for Fixed `(w₁, e, d)`**:
if `w₂ ∈ primaryPrimitiveSet M` lies in a grid square `S` that crosses `|detIm w₁ w₂| = C`
and `d ∣ |detIm w₁ w₂|`, then `|detIm w₁ w₂| = d * m` with `|(d * m : ℤ) - C| ≤ 2 * L * L_sq`,
so at most `18 * (4 * L * L_sq / d + 1)` such `w₂` exist! -/
lemma card_w2_cutoff_crossing_le {M L_sq d C : ℕ}
    (hM : 1 ≤ M) (hd : 1 ≤ d)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    let L := Nat.sqrt (2 * M)
    let N := gridCount L L_sq
    let crossSq := (Finset.range N ×ˢ Finset.range N).filter fun p =>
      (∃ u ∈ gridSquare L L_sq p.1 p.2, C ≤ (detIm w₁ u).natAbs) ∧
      (∃ v ∈ gridSquare L L_sq p.1 p.2, (detIm w₁ v).natAbs < C)
    ((primaryPrimitiveSet M).filter fun w₂ =>
      d ∣ (detIm w₁ w₂).natAbs ∧ ∃ p ∈ crossSq, w₂ ∈ gridSquare L L_sq p.1 p.2).card ≤
      18 * (4 * L * L_sq / d + 2) := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  set crossSq := (Finset.range N ×ˢ Finset.range N).filter fun p =>
    (∃ u ∈ gridSquare L L_sq p.1 p.2, C ≤ (detIm w₁ u).natAbs) ∧
    (∃ v ∈ gridSquare L L_sq p.1 p.2, (detIm w₁ v).natAbs < C)
  set S_hit := (primaryPrimitiveSet M).filter fun w₂ =>
    d ∣ (detIm w₁ w₂).natAbs ∧ ∃ p ∈ crossSq, w₂ ∈ gridSquare L L_sq p.1 p.2
  obtain ⟨hre1, hre2, him1, him2⟩ := primaryPrimitiveSet_coords_le hw₁
  have hre1_abs : |w₁.re| ≤ (L : ℤ) := abs_le.mpr ⟨hre1, hre2⟩
  have him1_abs : |w₁.im| ≤ (L : ℤ) := abs_le.mpr ⟨him1, him2⟩
  have hlip : ∀ p : ℕ × ℕ, ∀ u ∈ gridSquare L L_sq p.1 p.2, ∀ v ∈ gridSquare L L_sq p.1 p.2,
      |(detIm w₁ u : ℤ) - (detIm w₁ v : ℤ)| ≤ 2 * (L : ℤ) * (L_sq : ℤ) := by
    intro p u hu v hv
    rcases Finset.mem_image.mp hu with ⟨⟨ux, uy⟩, hpu, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨⟨vx, vy⟩, hpv, rfl⟩
    have hux : ux < L_sq := Finset.mem_range.mp (Finset.mem_product.mp hpu).1
    have huy : uy < L_sq := Finset.mem_range.mp (Finset.mem_product.mp hpu).2
    have hvx : vx < L_sq := Finset.mem_range.mp (Finset.mem_product.mp hpv).1
    have hvy : vy < L_sq := Finset.mem_range.mp (Finset.mem_product.mp hpv).2
    have hdx : |((ux : ℤ) - (vx : ℤ))| ≤ (L_sq : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hdy : |((uy : ℤ) - (vy : ℤ))| ≤ (L_sq : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hdiff : detIm w₁ ⟨gridOrigin L L_sq p.1 + (ux : ℤ), gridOrigin L L_sq p.2 + (uy : ℤ)⟩ -
        detIm w₁ ⟨gridOrigin L L_sq p.1 + (vx : ℤ), gridOrigin L L_sq p.2 + (vy : ℤ)⟩ =
        w₁.im * ((ux : ℤ) - (vx : ℤ)) - w₁.re * ((uy : ℤ) - (vy : ℤ)) := by
      unfold detIm; ring
    rw [hdiff]
    calc |w₁.im * ((ux : ℤ) - (vx : ℤ)) - w₁.re * ((uy : ℤ) - (vy : ℤ))|
        ≤ |w₁.im * ((ux : ℤ) - (vx : ℤ))| + |w₁.re * ((uy : ℤ) - (vy : ℤ))| := abs_sub _ _
      _ = |w₁.im| * |(ux : ℤ) - (vx : ℤ)| + |w₁.re| * |(uy : ℤ) - (vy : ℤ)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (L : ℤ) * (L_sq : ℤ) + (L : ℤ) * (L_sq : ℤ) := by
          exact add_le_add (mul_le_mul him1_abs hdx (abs_nonneg _) (Nat.cast_nonneg _))
            (mul_le_mul hre1_abs hdy (abs_nonneg _) (Nat.cast_nonneg _))
      _ = 2 * (L : ℤ) * (L_sq : ℤ) := by ring
  set lo := (C - 2 * L * L_sq) / d
  set hi := (C + 2 * L * L_sq) / d
  have hmaps : ∀ w₂ ∈ S_hit, (detIm w₁ w₂).natAbs / d ∈ Finset.Icc lo hi := by
    intro w₂ hw₂
    rcases Finset.mem_filter.mp hw₂ with ⟨_, hdvd, p, hp, hwp⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨⟨u, hu, huC⟩, ⟨v, hv, hvC⟩⟩
    have h1 := hlip p w₂ hwp u hu
    have h2 := hlip p w₂ hwp v hv
    have habs_lip : ∀ a b : ℤ, |(a.natAbs : ℤ) - (b.natAbs : ℤ)| ≤ |a - b| := fun a b => by
      rw [Int.natCast_natAbs, Int.natCast_natAbs]; exact abs_abs_sub_abs_le_abs_sub a b
    have h1' : ((detIm w₁ u).natAbs : ℤ) - ((detIm w₁ w₂).natAbs : ℤ) ≤ 2 * (L : ℤ) * (L_sq : ℤ) := by
      have := (abs_le.mp ((habs_lip _ _).trans h1)).1; linarith
    have h2' : ((detIm w₁ w₂).natAbs : ℤ) - ((detIm w₁ v).natAbs : ℤ) ≤ 2 * (L : ℤ) * (L_sq : ℤ) := by
      have := (abs_le.mp ((habs_lip _ _).trans h2)).2; linarith
    have hlo_nat : C - 2 * L * L_sq ≤ (detIm w₁ w₂).natAbs := by
      have h1Z : (C : ℤ) - 2 * (L : ℤ) * (L_sq : ℤ) ≤ ((detIm w₁ w₂).natAbs : ℤ) := by
        have hC_le : (C : ℤ) ≤ ((detIm w₁ u).natAbs : ℤ) := by exact_mod_cast huC
        linarith
      by_cases hC : 2 * L * L_sq ≤ C
      · have hcast : ((C - 2 * L * L_sq : ℕ) : ℤ) = (C : ℤ) - 2 * (L : ℤ) * (L_sq : ℤ) := by
          rw [Nat.cast_sub hC]; push_cast; ring
        have : ((C - 2 * L * L_sq : ℕ) : ℤ) ≤ ((detIm w₁ w₂).natAbs : ℤ) := by linarith
        exact_mod_cast this
      · have : C - 2 * L * L_sq = 0 := by omega
        rw [this]; exact Nat.zero_le _
    have hhi_nat : (detIm w₁ w₂).natAbs ≤ C + 2 * L * L_sq := by
      have h2Z : ((detIm w₁ w₂).natAbs : ℤ) ≤ (C : ℤ) + 2 * (L : ℤ) * (L_sq : ℤ) := by
        have hC_ge : ((detIm w₁ v).natAbs : ℤ) ≤ (C : ℤ) := by exact_mod_cast hvC.le
        linarith
      have : ((detIm w₁ w₂).natAbs : ℤ) ≤ ((C + 2 * L * L_sq : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; exact h2Z
      exact_mod_cast this
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right hlo_nat, Nat.div_le_div_right hhi_nat⟩
  have hpart : S_hit.card = ∑ m ∈ Finset.Icc lo hi,
      (S_hit.filter (fun w₂ => (detIm w₁ w₂).natAbs / d = m)).card := by
    simpa using Finset.card_eq_sum_card_fiberwise hmaps
  rw [hpart]
  have hfib : ∀ m ∈ Finset.Icc lo hi,
      (S_hit.filter (fun w₂ => (detIm w₁ w₂).natAbs / d = m)).card ≤ 18 := fun m _ => by
    refine (Finset.card_le_card ?_).trans (card_w2_of_detIm_eq_le hM hw₁ (m := d * m))
    intro w₂ hw₂
    rcases Finset.mem_filter.mp hw₂ with ⟨hw₂S, hmeq⟩
    rcases Finset.mem_filter.mp hw₂S with ⟨hw₂M, hdvd, _⟩
    refine Finset.mem_filter.mpr ⟨hw₂M, ?_⟩
    rw [← hmeq, Nat.mul_div_cancel' hdvd]
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]
  refine Nat.mul_le_mul_left 18 ?_
  have hhi_sub : hi - lo ≤ 4 * L * L_sq / d + 1 := by
    have h1 : hi * d ≤ C + 2 * L * L_sq := Nat.div_mul_le_self _ d
    have h2 : C - 2 * L * L_sq < lo * d + d := by
      simpa [lo] using Nat.lt_div_mul_add (a := C - 2 * L * L_sq) (b := d) (by omega)
    have hdiff : (hi - lo) * d ≤ 4 * L * L_sq + d := by
      by_cases hle : lo ≤ hi
      · rw [Nat.sub_mul]
        have hsum : hi * d ≤ lo * d + (4 * L * L_sq + d) := by
          have h4 : 2 * L * L_sq + 2 * L * L_sq = 4 * L * L_sq := by ring
          have hC : C + 2 * L * L_sq ≤ (C - 2 * L * L_sq) + 4 * L * L_sq := by omega
          omega
        omega
      · have : hi - lo = 0 := by omega
        rw [this, zero_mul]; omega
    have hdiv : (hi - lo) ≤ (4 * L * L_sq + d) / d :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hdiff
    rw [Nat.add_div_right _ (by omega)] at hdiv
    exact hdiv
  have hle_lh : lo ≤ hi := Nat.div_le_div_right (by omega)
  have heq_sub : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [heq_sub]
  exact Nat.add_le_add_right hhi_sub 1

/-- **Primitivity Möbius Tail Bound for Fixed `w₁`** (`k > K_prim`):
bounds `∑_{K_prim < k ≤ L} ∑_{w₂ ∈ [-L, L]², detIm ≠ 0, k ∣ w₂} τ(|detIm w₁ w₂|)`
by `192 * M * (log(4M) + 1)⁴ / √K_prim`. -/
theorem regimeA_mobius_tail_le {M K_prim : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K_prim)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    let L := Nat.sqrt (2 * M)
    (∑ k ∈ Finset.Icc (K_prim + 1) L,
      ∑ p ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun p => w₁.im * p.1 - w₁.re * p.2 ≠ 0 ∧ (k : ℤ) ∣ p.1 ∧ (k : ℤ) ∣ p.2),
        ((w₁.im * p.1 - w₁.re * p.2).natAbs.divisors.card : ℝ)) ≤
      384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ) := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  have hL_sq : L * L ≤ 2 * M := Nat.sqrt_le (2 * M)
  have hL_ge1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ 2 * M)
  have hlog4_nn : 0 ≤ Real.log (4 * (M : ℝ)) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact Real.log_nonneg (by linarith)
  have hper_k : ∀ k ∈ Finset.Icc (K_prim + 1) L,
      (∑ p ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (fun p => w₁.im * p.1 - w₁.re * p.2 ≠ 0 ∧ (k : ℤ) ∣ p.1 ∧ (k : ℤ) ∣ p.2),
        ((w₁.im * p.1 - w₁.re * p.2).natAbs.divisors.card : ℝ)) ≤
      108 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
        (((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk_lo, hk_hi⟩
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    set B := L / k
    have hB_ge1 : 1 ≤ B := Nat.div_pos hk_hi (by omega)
    have hB_le : B ≤ L := Nat.div_le_self L k
    set S_k := (Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
      (fun q => w₁.im * q.1 - w₁.re * q.2 ≠ 0)
    have hbij : (∑ p ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun p => w₁.im * p.1 - w₁.re * p.2 ≠ 0 ∧ (k : ℤ) ∣ p.1 ∧ (k : ℤ) ∣ p.2),
          ((w₁.im * p.1 - w₁.re * p.2).natAbs.divisors.card : ℝ)) ≤
        ((Nat.divisors k).card : ℝ) *
          ∑ q ∈ S_k, ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ) := by
      have hinj : Set.InjOn (fun q : ℤ × ℤ => ((k : ℤ) * q.1, (k : ℤ) * q.2)) S_k := by
        intro q₁ _ q₂ _ h
        simp only [Prod.mk.injEq] at h
        have hkZ : (k : ℤ) ≠ 0 := by omega
        exact Prod.ext (mul_left_cancel₀ hkZ h.1) (mul_left_cancel₀ hkZ h.2)
      have hsub : (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun p => w₁.im * p.1 - w₁.re * p.2 ≠ 0 ∧ (k : ℤ) ∣ p.1 ∧ (k : ℤ) ∣ p.2) ⊆
          S_k.image (fun q : ℤ × ℤ => ((k : ℤ) * q.1, (k : ℤ) * q.2)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpBox, hne, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
        rcases Finset.mem_Icc.mp (Finset.mem_product.mp hpBox).1 with ⟨hp1l, hp1u⟩
        rcases Finset.mem_Icc.mp (Finset.mem_product.mp hpBox).2 with ⟨hp2l, hp2u⟩
        have hq1_abs : q1.natAbs ≤ B := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          have : (k * q1.natAbs : ℕ) ≤ L := by
            have : ((k * q1.natAbs : ℕ) : ℤ) ≤ (L : ℤ) := by
              have habs : ((k * q1.natAbs : ℕ) : ℤ) = |p.1| := by
                rw [hq1, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) k), Nat.cast_mul, Int.natCast_natAbs]
              rw [habs, abs_le]; exact ⟨hp1l, hp1u⟩
            exact_mod_cast this
          linarith [mul_comm k q1.natAbs]
        have hq2_abs : q2.natAbs ≤ B := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          have : (k * q2.natAbs : ℕ) ≤ L := by
            have : ((k * q2.natAbs : ℕ) : ℤ) ≤ (L : ℤ) := by
              have habs : ((k * q2.natAbs : ℕ) : ℤ) = |p.2| := by
                rw [hq2, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) k), Nat.cast_mul, Int.natCast_natAbs]
              rw [habs, abs_le]; exact ⟨hp2l, hp2u⟩
            exact_mod_cast this
          linarith [mul_comm k q2.natAbs]
        have hq1_b : -(B : ℤ) ≤ q1 ∧ q1 ≤ (B : ℤ) := by
          have : |q1| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hq1_abs
          exact abs_le.mp this
        have hq2_b : -(B : ℤ) ≤ q2 ∧ q2 ≤ (B : ℤ) := by
          have : |q2| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hq2_abs
          exact abs_le.mp this
        have hqne : w₁.im * q1 - w₁.re * q2 ≠ 0 := by
          intro h0
          have : w₁.im * p.1 - w₁.re * p.2 = (k : ℤ) * (w₁.im * q1 - w₁.re * q2) := by rw [hq1, hq2]; ring
          rw [h0, mul_zero] at this; exact hne this
        refine Finset.mem_image.mpr ⟨(q1, q2), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hq1_b, Finset.mem_Icc.mpr hq2_b⟩, hqne⟩, ?_⟩
        ext <;> simp [hq1, hq2]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have heq : (w₁.im * ((k : ℤ) * q.1) - w₁.re * ((k : ℤ) * q.2)).natAbs =
          k * (w₁.im * q.1 - w₁.re * q.2).natAbs := by
        have h1 : w₁.im * ((k : ℤ) * q.1) - w₁.re * ((k : ℤ) * q.2) =
            (k : ℤ) * (w₁.im * q.1 - w₁.re * q.2) := by ring
        rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
      rw [heq]
      exact_mod_cast card_divisors_mul_le k (w₁.im * q.1 - w₁.re * q.2).natAbs
    refine hbij.trans ?_
    have hcard_Sk : (S_k.card : ℝ) ≤ 18 * (M : ℝ) / ((k : ℝ) ^ 2) := by
      have h1 : S_k.card ≤ (2 * B + 1) * (2 * B + 1) := by
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Finset.card_product, Int.card_Icc]
        have hsp : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
        rw [hsp]
      have h2 : (2 * B + 1) * (2 * B + 1) ≤ 9 * (B * B) := by nlinarith
      have hBR : (B : ℝ) ≤ (L : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self L k
      have hLsqR : (L : ℝ) ^ 2 ≤ 2 * (M : ℝ) := by
        have : (L : ℝ) * (L : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hL_sq
        nlinarith
      calc (S_k.card : ℝ) ≤ 9 * ((B : ℝ) ^ 2) := by
            have hnat : S_k.card ≤ 9 * (B * B) := h1.trans h2
            have hR : (S_k.card : ℝ) ≤ 9 * ((B : ℝ) * (B : ℝ)) := by exact_mod_cast hnat
            nlinarith
        _ ≤ 9 * (((L : ℝ) / (k : ℝ)) ^ 2) := by gcongr
        _ = 9 * ((L : ℝ) ^ 2) / ((k : ℝ) ^ 2) := by ring
        _ ≤ 9 * (2 * (M : ℝ)) / ((k : ℝ) ^ 2) := by gcongr
        _ = 18 * (M : ℝ) / ((k : ℝ) ^ 2) := by ring
    have hsum_sq_Sk : (∑ q ∈ S_k, ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ) ^ 2) ≤
        72 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / (k : ℝ) := by
      set N_m := 4 * M / k
      have hNm_ge1 : 1 ≤ N_m := by
        have h1 : k ≤ 2 * M := by
          have : L ≤ 2 * M := by nlinarith
          omega
        exact Nat.div_pos (by omega) (by omega)
      have hmaps : ∀ q ∈ S_k, (w₁.im * q.1 - w₁.re * q.2).natAbs ∈ Finset.Icc 1 N_m := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqBox, hne⟩
        rcases Finset.mem_Icc.mp (Finset.mem_product.mp hqBox).1 with ⟨hq1l, hq1u⟩
        rcases Finset.mem_Icc.mp (Finset.mem_product.mp hqBox).2 with ⟨hq2l, hq2u⟩
        obtain ⟨hre1, hre2, him1, him2⟩ := primaryPrimitiveSet_coords_le hw₁
        have hre_abs : |w₁.re| ≤ (L : ℤ) := abs_le.mpr ⟨hre1, hre2⟩
        have him_abs : |w₁.im| ≤ (L : ℤ) := abs_le.mpr ⟨him1, him2⟩
        have hq1_abs : |q.1| ≤ (B : ℤ) := abs_le.mpr ⟨hq1l, hq1u⟩
        have hq2_abs : |q.2| ≤ (B : ℤ) := abs_le.mpr ⟨hq2l, hq2u⟩
        have hbound : |w₁.im * q.1 - w₁.re * q.2| ≤ 2 * (L : ℤ) * (B : ℤ) := by
          calc |w₁.im * q.1 - w₁.re * q.2|
              ≤ |w₁.im * q.1| + |w₁.re * q.2| := abs_sub _ _
            _ = |w₁.im| * |q.1| + |w₁.re| * |q.2| := by rw [abs_mul, abs_mul]
            _ ≤ (L : ℤ) * (B : ℤ) + (L : ℤ) * (B : ℤ) := by
                exact add_le_add (mul_le_mul him_abs hq1_abs (abs_nonneg _) (Nat.cast_nonneg _))
                  (mul_le_mul hre_abs hq2_abs (abs_nonneg _) (Nat.cast_nonneg _))
            _ = 2 * (L : ℤ) * (B : ℤ) := by ring
        have hle_Nm : (w₁.im * q.1 - w₁.re * q.2).natAbs ≤ N_m := by
          have h1 : (w₁.im * q.1 - w₁.re * q.2).natAbs ≤ 2 * L * B := by
            have : ((w₁.im * q.1 - w₁.re * q.2).natAbs : ℤ) ≤ 2 * (L : ℤ) * (B : ℤ) := by
              rw [Int.natCast_natAbs]; exact hbound
            exact_mod_cast this
          have h2 : 2 * L * B * k ≤ 4 * M := by
            have hBk : B * k ≤ L := Nat.div_mul_le_self L k
            calc 2 * L * B * k = 2 * L * (B * k) := by ring
              _ ≤ 2 * L * L := by gcongr
              _ = 2 * (L * L) := by ring
              _ ≤ 2 * (2 * M) := by omega
              _ = 4 * M := by ring
          exact h1.trans ((Nat.le_div_iff_mul_le (by omega)).mpr h2)
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne), hle_Nm⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ m ∈ Finset.Icc 1 N_m,
          (∑ q ∈ S_k.filter (fun q => (w₁.im * q.1 - w₁.re * q.2).natAbs = m),
            ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ) ^ 2) ≤
          18 * ((Nat.divisors m).card : ℝ) ^ 2 := by
        intro m _
        rw [Finset.sum_congr rfl (fun q hq => by rw [(Finset.mem_filter.mp hq).2]),
          Finset.sum_const, nsmul_eq_mul]
        have hcard : (S_k.filter (fun q => (w₁.im * q.1 - w₁.re * q.2).natAbs = m)).card ≤ 18 := by
          refine (Finset.card_le_card ?_).trans (card_box_of_detIm_eq_le hM hw₁ hB_le (m := m))
          intro q hq; rw [Finset.mem_filter] at hq ⊢
          exact ⟨(Finset.mem_filter.mp hq.1).1, hq.2⟩
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (pow_nonneg (Nat.cast_nonneg _) 2)
      refine (Finset.sum_le_sum hfib).trans ?_
      rw [← Finset.mul_sum]
      have hsum := sum_divisors_pow_le 2 N_m hNm_ge1
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h22] at hsum
      have hNmR : (N_m : ℝ) ≤ 4 * (M : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]; exact_mod_cast Nat.div_mul_le_self (4 * M) k
      have hlog_le : Real.log (N_m : ℝ) ≤ Real.log (4 * (M : ℝ)) := by
        apply Real.log_le_log (by exact_mod_cast (by omega : 0 < N_m))
        have : N_m ≤ 4 * M := Nat.div_le_self _ _
        exact_mod_cast this
      have hlogNm_nn : 0 ≤ Real.log (N_m : ℝ) + 1 := by
        have := Real.log_nonneg (by exact_mod_cast hNm_ge1 : (1 : ℝ) ≤ (N_m : ℝ)); linarith
      calc (18 : ℝ) * ∑ m ∈ Finset.Icc 1 N_m, ((Nat.divisors m).card : ℝ) ^ 2
          ≤ 18 * ((N_m : ℝ) * (Real.log (N_m : ℝ) + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
        _ ≤ 18 * ((4 * (M : ℝ) / (k : ℝ)) * (Real.log (4 * (M : ℝ)) + 1) ^ 4) := by gcongr
        _ = 72 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / (k : ℝ) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_k (fun _ => (1 : ℝ))
      (fun q => ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_Sk_le : (∑ q ∈ S_k, ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ)) ≤
        36 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
      have hsq_nn : 0 ≤ ∑ q ∈ S_k, ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ) ^ 2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hsq : (∑ q ∈ S_k, ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ)) ^ 2 ≤
          (36 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ))) ^ 2 := by
        refine hcs.trans ?_
        calc (S_k.card : ℝ) * ∑ q ∈ S_k, ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ) ^ 2
            ≤ (18 * (M : ℝ) / ((k : ℝ) ^ 2)) *
              (72 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / (k : ℝ)) :=
              mul_le_mul hcard_Sk hsum_sq_Sk hsq_nn (by positivity)
          _ = 1296 * (M : ℝ) ^ 2 * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / ((k : ℝ) ^ 2 * (k : ℝ)) := by ring
          _ = (36 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ))) ^ 2 := by
              rw [div_pow, mul_pow ((k : ℝ)), Real.sq_sqrt hk_pos.le]; ring
      nlinarith [Finset.sum_nonneg (s := S_k)
        (f := fun q => ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ)) (fun _ _ => Nat.cast_nonneg _),
        show (0 : ℝ) ≤ 36 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) by positivity]
    calc ((Nat.divisors k).card : ℝ) *
          ∑ q ∈ S_k, ((w₁.im * q.1 - w₁.re * q.2).natAbs.divisors.card : ℝ)
        ≤ ((Nat.divisors k).card : ℝ) *
          (36 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_Sk_le (Nat.cast_nonneg _)
      _ ≤ 108 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
          (((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) := by
          have hnn : (0 : ℝ) ≤ (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
              (((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) 2))
              (div_nonneg (Nat.cast_nonneg _) (by positivity))
          have h1 : ((Nat.divisors k).card : ℝ) *
              (36 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / ((k : ℝ) * Real.sqrt (k : ℝ))) =
              36 * ((M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
                (((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)))) := by ring
          have h2 : 108 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
              (((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) =
              108 * ((M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
                (((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)))) := by ring
          linarith
  refine (Finset.sum_le_sum hper_k).trans ?_
  rw [← Finset.mul_sum]
  -- Bound `∑_{K_prim < k ≤ L} τ(k) / (k √k) ≤ 2 * (log(4M) + 1)² / √K_prim` by Cauchy-Schwarz
  have hsum_k : (∑ k ∈ Finset.Icc (K_prim + 1) L,
      ((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) ≤
      2 * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / Real.sqrt (K_prim : ℝ) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (K_prim + 1) L)
      (fun k => ((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ))
      (fun k => (1 : ℝ) / (k : ℝ))
    have hlhs : (∑ k ∈ Finset.Icc (K_prim + 1) L,
        (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) * ((1 : ℝ) / (k : ℝ))) =
        ∑ k ∈ Finset.Icc (K_prim + 1) L,
          ((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs] at hcs
    have hF1 : (∑ k ∈ Finset.Icc (K_prim + 1) L,
        (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) ^ 2) ≤
        (Real.log (4 * (M : ℝ)) + 1) ^ 4 := by
      have heq : (∑ k ∈ Finset.Icc (K_prim + 1) L,
          (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) ^ 2) =
          ∑ k ∈ Finset.Icc (K_prim + 1) L, (((Nat.divisors k).card : ℝ) ^ 2) / (k : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have := (Finset.mem_Icc.mp hk).1; exact_mod_cast (by omega : 0 < k)
        rw [div_pow, Real.sq_sqrt hk_pos.le]
      rw [heq]
      have hL_le4M : L ≤ 4 * M := by nlinarith
      have hsub : Finset.Icc (K_prim + 1) L ⊆ Finset.Icc 1 (4 * M) :=
        Finset.Icc_subset_Icc (by omega) hL_le4M
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun k : ℕ => (((Nat.divisors k).card : ℝ) ^ 2) / (k : ℝ))
        (fun _ _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) 2) (Nat.cast_nonneg _))
      have h2 := sum_divisors_pow_div_le 2 (4 * M) (by omega)
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [h22] at h2
      have h4M : ((4 * M : ℕ) : ℝ) = 4 * (M : ℝ) := by push_cast; ring
      rw [h4M] at h2
      exact h1.trans h2
    have hF2 : (∑ k ∈ Finset.Icc (K_prim + 1) L, ((1 : ℝ) / (k : ℝ)) ^ 2) ≤ 2 / (K_prim : ℝ) := by
      have heq : (∑ k ∈ Finset.Icc (K_prim + 1) L, ((1 : ℝ) / (k : ℝ)) ^ 2) =
          ∑ k ∈ Finset.Icc (K_prim + 1) L, (1 : ℝ) / ((k : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by rw [div_pow, one_pow]
      rw [heq]
      exact sum_inv_sq_Icc_succ_le hK
    have hK_pos : (0 : ℝ) < (K_prim : ℝ) := by exact_mod_cast (by omega : 0 < K_prim)
    have hF2_nn : 0 ≤ ∑ k ∈ Finset.Icc (K_prim + 1) L, ((1 : ℝ) / (k : ℝ)) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsq : (∑ k ∈ Finset.Icc (K_prim + 1) L,
        ((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) ^ 2 ≤
        (2 * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / Real.sqrt (K_prim : ℝ)) ^ 2 := by
      refine hcs.trans ?_
      calc (∑ k ∈ Finset.Icc (K_prim + 1) L, (((Nat.divisors k).card : ℝ) / Real.sqrt (k : ℝ)) ^ 2) *
            (∑ k ∈ Finset.Icc (K_prim + 1) L, ((1 : ℝ) / (k : ℝ)) ^ 2)
          ≤ (Real.log (4 * (M : ℝ)) + 1) ^ 4 * (2 / (K_prim : ℝ)) :=
            mul_le_mul hF1 hF2 hF2_nn (by positivity)
        _ ≤ (Real.log (4 * (M : ℝ)) + 1) ^ 4 * (4 / (K_prim : ℝ)) := by
            have : (0 : ℝ) ≤ (Real.log (4 * (M : ℝ)) + 1) ^ 4 / (K_prim : ℝ) := by positivity
            have h1 : (Real.log (4 * (M : ℝ)) + 1) ^ 4 * (2 / (K_prim : ℝ)) =
                2 * ((Real.log (4 * (M : ℝ)) + 1) ^ 4 / (K_prim : ℝ)) := by ring
            have h2 : (Real.log (4 * (M : ℝ)) + 1) ^ 4 * (4 / (K_prim : ℝ)) =
                4 * ((Real.log (4 * (M : ℝ)) + 1) ^ 4 / (K_prim : ℝ)) := by ring
            linarith
        _ = (2 * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / Real.sqrt (K_prim : ℝ)) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hK_pos.le]; ring
    nlinarith [Finset.sum_nonneg (s := Finset.Icc (K_prim + 1) L)
      (f := fun k => ((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)))
      (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity)),
      show (0 : ℝ) ≤ 2 * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / Real.sqrt (K_prim : ℝ) by positivity]
  calc 108 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
        ∑ k ∈ Finset.Icc (K_prim + 1) L, ((Nat.divisors k).card : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))
      ≤ 108 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
        (2 * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / Real.sqrt (K_prim : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_k (by positivity)
    _ ≤ 384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ) := by
        have hnn : (0 : ℝ) ≤ (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ) := by
          positivity
        have h1 : 108 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 2 *
            (2 * (Real.log (4 * (M : ℝ)) + 1) ^ 2 / Real.sqrt (K_prim : ℝ)) =
            216 * ((M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) := by ring
        have h2 : 384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ) =
            384 * ((M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) := by ring
        linarith

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
