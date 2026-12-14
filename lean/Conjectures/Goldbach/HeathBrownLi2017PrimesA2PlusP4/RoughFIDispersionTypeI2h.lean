import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2g

/-!
# Type I Dispersion Core (Part 2h): Complete Swapped Regime B Bilinear Bound

Proves `regimeB_fixedZ_total_le`: bounds the complete swapped Regime B double sum over
`(w₁, w₂) ∈ primaryPrimitiveSet M × primaryPrimitiveSet M` using:
1. `regimeB_rsf_triple_sum`: exact triple factorization `r_sf = r_b * r_sh * r_cop` with
   `r_b = gcd(r_sf, |w₁.re|) ≤ B_re`, `r_sh ∣ s * k`, and `r_cop` coprime to `2 * s * k * r_b * r_sh`.
2. `regimeB_subset_key_offdiag_le`: zero-loss `κ`-partitioned L² bilinear bound for any subset
   `S ⊆ oddSqfDyadicDiv D T_B` (by monotonicity of nonnegative sums of squares).
3. `dyadic_oddSqf_bound`: dyadic decomposition combining `primal_jacobi_line_l2_pv` (`D ≤ M^(1/5)`)
   and `primal_jacobi_line_l2_qls` + `heath_brown_quad_large_sieve_uniform_box` (`M^(1/5) < D`).
4. `regimeB_fixedZ_total_le`: full assembled Regime B bound with `card_primaryPrimitiveSet_re_dvd_le`
   giving the `16 * M / r_b` L² norm saving.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-! ## Section 1: Triple Factorization of `r_sf` -/

/-- Exact triple factorization of `r_sf ∈ (oddSqf U).filter (R_small ≤ r ∧ τ(r) ≤ T_B ∧ gcd(r, |w₁.re|) ≤ B_re)`
into `(r_b, r_sh, r_cop)`. Note `Nat.Coprime r_cop w₁.re.natAbs` is dropped cleanly on the RHS because
`jacobiSym w₁.re r_cop = 0` whenever `¬ Nat.Coprime r_cop w₁.re.natAbs`! -/
private lemma regimeB_rsf_triple_sum {M B_re U R_small T_B s k : ℕ}
    (hs : 1 ≤ s) (hk : 1 ≤ k) (hs_odd : Odd s) (hk_odd : Odd k)
    {w₁ w₂ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    (∑ r_sf ∈ (oddSqf U).filter (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
      if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) =
    ∑ r_b ∈ oddSqf B_re,
      ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
        ∑ r_cop ∈ (oddSqf (U / (r_b * r_sh))).filter (fun d =>
            R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
          if r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧
             ((s ^ 2 * k ^ 2 * r_b * r_sh : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (r_cop : ℤ) ∣ detIm w₁ w₂ then
            ((jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ)) *
            ((jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
            (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ)
          else 0 := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set q_odd := q / 2 ^ (q.factorization 2)
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hqo1 : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  set Bset := (oddSqf B_re).filter (fun r_b => r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs)
  set Shset := (s * k).divisors.filter (fun r_sh => Squarefree r_sh ∧ Nat.Coprime r_sh w₁.re.natAbs)
  let Copset : ℕ × ℕ → Finset ℕ := fun p =>
    (oddSqf (U / (p.1 * p.2))).filter (fun d =>
      R_small ≤ p.1 * p.2 * d ∧ (p.1 * p.2 * d).divisors.card ≤ T_B ∧
      Nat.Coprime d (s * k) ∧ Nat.Coprime d w₁.re.natAbs)
  set Sig := ((Bset ×ˢ Shset).sigma Copset).filter
    (fun t => ((s ^ 2 * k ^ 2 * t.1.1 * t.1.2 : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (t.2 : ℤ) ∣ detIm w₁ w₂)
  have hrhs_sig :
      (∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
        ∑ r_cop ∈ (oddSqf (U / (r_b * r_sh))).filter (fun d =>
            R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
          if r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧
             ((s ^ 2 * k ^ 2 * r_b * r_sh : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (r_cop : ℤ) ∣ detIm w₁ w₂ then
            ((jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ)) *
            ((jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
            (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ) else 0) =
      ∑ t ∈ Sig,
        ((jacobiSym w₁.im t.1.1 : ℝ) * (jacobiSym w₁.re t.1.2 : ℝ)) *
        ((jacobiSym w₂.im t.1.1 : ℝ) * (jacobiSym w₂.re t.1.2 : ℝ)) *
        (jacobiSym w₁.re t.2 : ℝ) * (jacobiSym w₂.re t.2 : ℝ) := by
    symm
    rw [Finset.sum_filter, Finset.sum_sigma, Finset.sum_product]
    dsimp only [Bset, Shset, Copset]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r_b _ => ?_
    by_cases hrb : r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs
    · rw [ite_eq_left hrb]
      have hsh_eq : (s * k).divisors.filter (fun r_sh => Squarefree r_sh ∧ Nat.Coprime r_sh w₁.re.natAbs) =
          ((s * k).divisors.filter Squarefree).filter (fun r_sh => Nat.Coprime r_sh w₁.re.natAbs) := by
        ext x; simp only [Finset.mem_filter]; tauto
      rw [hsh_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r_sh _ => ?_
      by_cases hsh : Nat.Coprime r_sh w₁.re.natAbs
      · rw [ite_eq_left hsh]
        have hcop_eq : (oddSqf (U / (r_b * r_sh))).filter (fun d =>
              R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧
              Nat.Coprime d (s * k) ∧ Nat.Coprime d w₁.re.natAbs) =
            ((oddSqf (U / (r_b * r_sh))).filter (fun d =>
              R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧
              Nat.Coprime d (s * k))).filter (fun d => Nat.Coprime d w₁.re.natAbs) := by
          ext x; simp only [Finset.mem_filter]; tauto
        rw [hcop_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r_cop hrc => ?_
        have hrc_sq := (Finset.mem_filter.mp hrc).1
        unfold oddSqf at hrc_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hrc_sq
        have hrc1 : 1 ≤ r_cop := hrc_sq.1.1
        by_cases hcop1 : Nat.Coprime r_cop w₁.re.natAbs
        · rw [ite_eq_left hcop1]
          by_cases hd : ((s ^ 2 * k ^ 2 * r_b * r_sh : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (r_cop : ℤ) ∣ detIm w₁ w₂
          · rw [ite_eq_left hd, ite_eq_left ⟨hrb.1, hrb.2, hsh, hd.1, hd.2⟩]
          · rw [ite_eq_right hd, ite_eq_right (fun h => hd ⟨h.2.2.2.1, h.2.2.2.2⟩)]
        · rw [ite_eq_right hcop1]
          have hj0 : jacobiSym w₁.re r_cop = 0 := by
            by_contra hne
            exact hcop1 (coprime_of_jacobiSym_ne_zero hrc1 hne)
          split_ifs
          · rw [hj0]; simp
          · rfl
      · rw [ite_eq_right hsh]; symm
        exact Finset.sum_eq_zero fun r_cop _ => ite_eq_right fun h => hsh h.2.2.1
    · rw [ite_eq_right hrb]; symm
      exact Finset.sum_eq_zero fun r_sh _ => Finset.sum_eq_zero fun r_cop _ =>
        ite_eq_right fun h => hrb ⟨h.1, h.2.1⟩
  rw [hrhs_sig, ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ =>
      let r_b := Nat.gcd r w₁.re.natAbs
      let r_a := r / r_b
      (⟨(r_b, sharedPart r_a (s * k)), coprimePart r_a (s * k)⟩ : Σ _ : ℕ × ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_f, hdvd_all⟩
    rcases Finset.mem_filter.mp hr_f with ⟨hr_sq, hRs_le, htau_le, hgcd_le⟩
    unfold oddSqf at hr_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hr_sq
    rcases hr_sq with ⟨⟨hr1, hr_le⟩, hr_odd, hr_sqf⟩
    have hr_qo : r ∣ q_odd := dvd_trans ⟨s ^ 2 * k ^ 2, by ring⟩ hdvd_all
    have hsp := jacobiSym_canonicalLam2_dvd_split hw₁ hw₂ hdet hr1 hr_odd hr_sqf hr_qo
    dsimp only at hsp
    rcases hsp with ⟨hr_eq, hrb_re1, hrb_re2, hra_cop1, _, _⟩
    set r_b := Nat.gcd r w₁.re.natAbs
    set r_a := r / r_b
    have hrb_dvd_r : r_b ∣ r := Nat.gcd_dvd_left _ _
    have hra_dvd_r : r_a ∣ r := ⟨r_b, by rw [mul_comm]; exact hr_eq⟩
    have hrb1 : 1 ≤ r_b := Nat.pos_of_dvd_of_pos hrb_dvd_r (by omega)
    have hra1 : 1 ≤ r_a := Nat.pos_of_dvd_of_pos hra_dvd_r (by omega)
    have hcm := coprimePart_mul_sharedPart (q₀ := s * k) hra1
    set r_sh := sharedPart r_a (s * k)
    set r_cop := coprimePart r_a (s * k)
    have hsh_dvd_ra : r_sh ∣ r_a := ⟨r_cop, by rw [mul_comm]; exact hcm.symm⟩
    have hcop_dvd_ra : r_cop ∣ r_a := ⟨r_sh, hcm.symm⟩
    have hsh1 : 1 ≤ r_sh := Nat.pos_of_dvd_of_pos hsh_dvd_ra (by omega)
    have hcop1 : 1 ≤ r_cop := Nat.pos_of_dvd_of_pos hcop_dvd_ra (by omega)
    have hra_sqf : Squarefree r_a := hr_sqf.squarefree_of_dvd hra_dvd_r
    have hsh_sqf : Squarefree r_sh := hra_sqf.squarefree_of_dvd hsh_dvd_ra
    have hcop_sqf : Squarefree r_cop := hra_sqf.squarefree_of_dvd hcop_dvd_ra
    have hsh_dvd_sk : r_sh ∣ s * k := by
      rw [← Nat.factorization_le_iff_dvd (by omega) (by positivity)]
      intro p
      by_cases hp : p ∈ r_sh.primeFactors
      · have hp_sk : p ∈ (s * k).primeFactors := sharedPart_primeFactors_subset hra1 (Nat.mul_pos hs hk) hp
        have hle1 : r_sh.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one (by omega)).mp hsh_sqf p
        have hpos_sk : 1 ≤ (s * k).factorization p :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp_sk) (by positivity)
            (Nat.mem_primeFactors.mp hp_sk).2.1
        omega
      · by_cases hpr : p.Prime
        · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, by omega⟩))]; omega
        · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]; omega
    have hr_triple : r_b * r_sh * r_cop = r := by
      calc r_b * r_sh * r_cop = r_b * (r_cop * r_sh) := by ring
        _ = r_b * r_a := by rw [hcm]
        _ = r := hr_eq.symm
    have hcop_le : r_cop ≤ U / (r_b * r_sh) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hrb1 hsh1)]
      calc r_cop * (r_b * r_sh) = r := by rw [← hr_triple]; ring
        _ ≤ U := hr_le
    have hall_q : s ^ 2 * k ^ 2 * r ∣ q := dvd_trans hdvd_all (Nat.ordCompl_dvd q 2)
    have hd1 : s ^ 2 * k ^ 2 * r_b * r_sh ∣ q :=
      dvd_trans ⟨r_cop, by rw [← hr_triple]; ring⟩ hall_q
    have hd2 : r_cop ∣ q := dvd_trans ⟨s ^ 2 * k ^ 2 * r_b * r_sh, by rw [← hr_triple]; ring⟩ hall_q
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩,
      Int.natCast_dvd.mpr hd1, Int.natCast_dvd.mpr hd2⟩
    · refine Finset.mem_filter.mpr ⟨?_, hrb_re1, hrb_re2⟩
      unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hrb1, hgcd_le⟩, hr_odd.of_dvd_nat hrb_dvd_r, hr_sqf.squarefree_of_dvd hrb_dvd_r⟩
    · exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hsh_dvd_sk, by positivity⟩,
        hsh_sqf, hra_cop1.coprime_dvd_left hsh_dvd_ra⟩
    · refine Finset.mem_filter.mpr ⟨?_, by rw [hr_triple]; exact hRs_le,
        by rw [hr_triple]; exact htau_le, coprimePart_coprime, hra_cop1.coprime_dvd_left hcop_dvd_ra⟩
      unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hcop1, hcop_le⟩, hr_odd.of_dvd_nat (dvd_trans hcop_dvd_ra hra_dvd_r), hcop_sqf⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1_pos : 1 ≤ r₁ := by
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).1
      unfold oddSqf at h; simp only [Finset.mem_filter, Finset.mem_Icc] at h; exact h.1.1
    have h2_pos : 1 ≤ r₂ := by
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).1).1
      unfold oddSqf at h; simp only [Finset.mem_filter, Finset.mem_Icc] at h; exact h.1.1
    have hfst := congrArg Sigma.fst heq; have hsnd := congrArg Sigma.snd heq
    dsimp only at hfst hsnd
    have hrb_eq : Nat.gcd r₁ w₁.re.natAbs = Nat.gcd r₂ w₁.re.natAbs := congrArg Prod.fst hfst
    have hsh_eq : sharedPart (r₁ / Nat.gcd r₁ w₁.re.natAbs) (s * k) =
        sharedPart (r₂ / Nat.gcd r₂ w₁.re.natAbs) (s * k) := congrArg Prod.snd hfst
    have hra1 : 1 ≤ r₁ / Nat.gcd r₁ w₁.re.natAbs :=
      Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (by omega)
    have hra2 : 1 ≤ r₂ / Nat.gcd r₂ w₁.re.natAbs :=
      Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (by omega)
    have hra_eq : r₁ / Nat.gcd r₁ w₁.re.natAbs = r₂ / Nat.gcd r₂ w₁.re.natAbs := by
      rw [← coprimePart_mul_sharedPart (q₀ := s * k) hra1, ← coprimePart_mul_sharedPart (q₀ := s * k) hra2, hsnd, hsh_eq]
    calc r₁ = Nat.gcd r₁ w₁.re.natAbs * (r₁ / Nat.gcd r₁ w₁.re.natAbs) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = Nat.gcd r₂ w₁.re.natAbs * (r₂ / Nat.gcd r₂ w₁.re.natAbs) := by rw [hra_eq, hrb_eq]
      _ = r₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  · intro t ht
    rcases Finset.mem_filter.mp ht with ⟨ht_sig, hd1Z, hd2Z⟩
    rcases Finset.mem_sigma.mp ht_sig with ⟨ht_p, hcop_m⟩
    rcases Finset.mem_product.mp ht_p with ⟨hrb_m, hsh_m⟩
    rcases Finset.mem_filter.mp hrb_m with ⟨hrb_sq, hrb_re1, _⟩
    unfold oddSqf at hrb_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hrb_sq
    rcases hrb_sq with ⟨⟨hrb1, hrb_le⟩, hrb_odd, hrb_sqf⟩
    rcases Finset.mem_filter.mp hsh_m with ⟨hsh_div, hsh_sqf, hsh_cop1⟩
    have hsh_dvd_sk := Nat.dvd_of_mem_divisors hsh_div
    have hsh1 : 1 ≤ t.1.2 := Nat.pos_of_dvd_of_pos hsh_dvd_sk (by positivity)
    have hsh_odd : Odd t.1.2 := (hs_odd.mul hk_odd).of_dvd_nat hsh_dvd_sk
    rcases Finset.mem_filter.mp hcop_m with ⟨hcop_sq, hRs_le, htau_le, hcop_sk, hcop_re1⟩
    unfold oddSqf at hcop_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hcop_sq
    rcases hcop_sq with ⟨⟨hcop1, hcop_le⟩, hcop_odd, hcop_sqf⟩
    set r := t.1.1 * t.1.2 * t.2
    have hcop_sh : Nat.Coprime t.2 t.1.2 := hcop_sk.coprime_dvd_right hsh_dvd_sk
    have hcop_b : Nat.Coprime t.2 t.1.1 := hcop_re1.coprime_dvd_right hrb_re1
    have hsh_b : Nat.Coprime t.1.2 t.1.1 := hsh_cop1.coprime_dvd_right hrb_re1
    have hr_sqf : Squarefree r := by
      have h1 : Squarefree (t.1.1 * t.1.2) := (Nat.squarefree_mul hsh_b.symm).mpr ⟨hrb_sqf, hsh_sqf⟩
      exact (Nat.squarefree_mul (hcop_b.mul_right hcop_sh).symm).mpr ⟨h1, hcop_sqf⟩
    have hr_odd : Odd r := (hrb_odd.mul hsh_odd).mul hcop_odd
    have hr_leU : r ≤ U := by
      have h := (Nat.le_div_iff_mul_le (Nat.mul_pos hrb1 hsh1)).mp hcop_le
      dsimp only [r]; linarith
    have hall_q : s ^ 2 * k ^ 2 * r ∣ q := by
      have hcop_tot : Nat.Coprime (s ^ 2 * k ^ 2 * t.1.1 * t.1.2) t.2 := by
        have h1 : Nat.Coprime (s ^ 2 * k ^ 2) t.2 := by
          have : s ^ 2 * k ^ 2 = (s * k) ^ 2 := by ring
          rw [this]; exact hcop_sk.symm.pow_left 2
        exact (h1.mul_left hcop_b.symm).mul_left hcop_sh.symm
      have hm := hcop_tot.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hd1Z) (Int.natCast_dvd.mp hd2Z)
      have heq : s ^ 2 * k ^ 2 * t.1.1 * t.1.2 * t.2 = s ^ 2 * k ^ 2 * r := by dsimp only [r]; ring
      rwa [heq] at hm
    have hall_odd : Odd (s ^ 2 * k ^ 2 * r) := ((hs_odd.pow).mul (hk_odd.pow)).mul hr_odd
    have hall_qo : s ^ 2 * k ^ 2 * r ∣ q_odd := (odd_dvd_oddPart_iff hall_odd hq1).mpr hall_q
    have hgcd_eq : Nat.gcd r w₁.re.natAbs = t.1.1 := by
      have hcop_a : Nat.Coprime (t.1.2 * t.2) w₁.re.natAbs := hsh_cop1.mul_left hcop_re1
      have heq : r = (t.1.2 * t.2) * t.1.1 := by dsimp only [r]; ring
      rw [heq, Nat.Coprime.gcd_mul_left_cancel t.1.1 hcop_a, Nat.gcd_eq_left hrb_re1]
    have hdiv_eq : r / Nat.gcd r w₁.re.natAbs = t.1.2 * t.2 := by
      rw [hgcd_eq]; have heq : r = t.1.1 * (t.1.2 * t.2) := by dsimp only [r]; ring
      rw [heq]; exact Nat.mul_div_cancel_left _ (by omega)
    have hsh_eq : sharedPart (t.1.2 * t.2) (s * k) = t.1.2 := by
      unfold sharedPart
      have hne : t.1.2 * t.2 ≠ 0 := by positivity
      have hfac : ∀ p ∈ (t.1.2 * t.2).primeFactors,
          (if p ∣ s * k then p ^ ((t.1.2 * t.2).factorization p) else 1) =
          if p ∈ t.1.2.primeFactors then p ^ (t.1.2.factorization p) else 1 := fun p hp => by
        have hpr := Nat.prime_of_mem_primeFactors hp
        rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply]
        by_cases hpd : p ∣ s * k
        · rw [ite_eq_left hpd]
          have hnd2 : ¬ p ∣ t.2 := fun hd => hpr.not_dvd_one (hcop_sk.gcd_eq_one ▸ Nat.dvd_gcd hd hpd)
          have hz2 : t.2.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnd2
          have hd1 : p ∣ t.1.2 := by
            rcases hpr.dvd_mul.mp (Nat.mem_primeFactors.mp hp).2.1 with h1 | h2
            · exact h1
            · exact absurd h2 hnd2
          rw [ite_eq_left (Nat.mem_primeFactors.mpr ⟨hpr, hd1, by omega⟩), hz2, add_zero]
        · rw [ite_eq_right hpd]
          have hnd1 : ¬ p ∈ t.1.2.primeFactors := fun hm =>
            hpd (dvd_trans (Nat.mem_primeFactors.mp hm).2.1 hsh_dvd_sk)
          rw [ite_eq_right hnd1]
      rw [Finset.prod_filter, Finset.prod_congr rfl hfac, ← Finset.prod_filter]
      have hfilt : (t.1.2 * t.2).primeFactors.filter (fun p => p ∈ t.1.2.primeFactors) = t.1.2.primeFactors := by
        ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
        exact ⟨fun h => h.2, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, dvd_mul_of_dvd_left h2 _, hne⟩, h1, h2, h3⟩⟩
      rw [hfilt]
      have hprod := Nat.prod_factorization_pow_eq_self (by omega : t.1.2 ≠ 0)
      rwa [Finsupp.prod, Nat.support_factorization] at hprod
    have hcop_eq : coprimePart (t.1.2 * t.2) (s * k) = t.2 := by
      have hm := coprimePart_mul_sharedPart (q₀ := s * k) (Nat.mul_pos hsh1 hcop1)
      rw [hsh_eq] at hm
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < t.1.2) (by rw [hm, mul_comm])
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hRs_le, htau_le, hgcd_eq ▸ hrb_le⟩, hall_qo⟩, ?_⟩
    · unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos (Nat.mul_pos hrb1 hsh1) hcop1, hr_leU⟩, hr_odd, hr_sqf⟩
    · cases t with
      | mk p d =>
        cases p with
        | mk rb rsh =>
          simp only [Sigma.mk.injEq, Prod.mk.injEq] at *
          exact ⟨⟨hgcd_eq, by rw [hdiv_eq]; exact hsh_eq⟩, heq_of_eq (by rw [hdiv_eq]; exact hcop_eq)⟩
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_f, hdvd_all⟩
    have hr_sq := (Finset.mem_filter.mp hr_f).1
    unfold oddSqf at hr_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hr_sq
    rcases hr_sq with ⟨⟨hr1, _⟩, hr_odd, hr_sqf⟩
    have hr_qo : r ∣ q_odd := dvd_trans ⟨s ^ 2 * k ^ 2, by ring⟩ hdvd_all
    have hsp := jacobiSym_canonicalLam2_dvd_split hw₁ hw₂ hdet hr1 hr_odd hr_sqf hr_qo
    dsimp only at hsp
    set r_b := Nat.gcd r w₁.re.natAbs
    set r_a := r / r_b
    have hra1 : 1 ≤ r_a := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) (by omega)
    have hcm := coprimePart_mul_sharedPart (q₀ := s * k) hra1
    have hne1 : coprimePart r_a (s * k) ≠ 0 := by intro h0; rw [h0, zero_mul] at hcm; omega
    have hne2 : sharedPart r_a (s * k) ≠ 0 := by intro h0; rw [h0, mul_zero] at hcm; omega
    rw [hsp.2.2.2.2.2]
    have hj1 : jacobiSym w₁.re r_a = jacobiSym w₁.re (coprimePart r_a (s * k)) *
        jacobiSym w₁.re (sharedPart r_a (s * k)) := by
      conv_lhs => rw [← hcm]
      exact jacobiSym.mul_right' w₁.re hne1 hne2
    have hj2 : jacobiSym w₂.re r_a = jacobiSym w₂.re (coprimePart r_a (s * k)) *
        jacobiSym w₂.re (sharedPart r_a (s * k)) := by
      conv_lhs => rw [← hcm]
      exact jacobiSym.mul_right' w₂.re hne1 hne2
    rw [hj1, hj2]; push_cast; ring

/-! ## Section 2: Subset-Dyadic Bilinear Bound (PV + QLS) -/

set_option maxHeartbeats 600000 in
/-- **Subset-Dyadic Zero-Loss Partitioned L² Bilinear Bound (Off-Diagonal)**:
for ANY subset `S ⊆ oddSqfDyadicDiv D T_τ`, achieves the same bound as `regimeB_dyadic_key_offdiag_le`
by monotonicity of nonnegative sums of squares. -/
private lemma regimeB_subset_key_offdiag_le {M D T_τ : ℕ} (hM : 1 ≤ M) (hD : 1 ≤ D)
    (S : Finset ℕ) (hS_sub : S ⊆ oddSqfDyadicDiv D T_τ)
    {ι : Type*} [DecidableEq ι] (κ : GaussianInt → ι)
    (α β : GaussianInt → ℝ)
    (hα1 : ∀ w ∈ primaryPrimitiveSet M, |α w| ≤ 1)
    (hβ1 : ∀ w ∈ primaryPrimitiveSet M, |β w| ≤ 1)
    {B_tot : ℝ} (hB_nn : 0 ≤ B_tot)
    (hL2 : ∀ f : ℤ × ℤ → ℂ,
      (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ) ×ˢ
                Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ),
          if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        B_tot * ∑ ab ∈ Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ) ×ˢ
                       Finset.Icc (-(Nat.sqrt (2 * M) : ℤ)) (Nat.sqrt (2 * M) : ℤ), ‖f ab‖ ^ 2) :
    |∑ d ∈ S,
      ∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ)
          else 0| ≤
      B_tot * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
        Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) +
      288 * (M : ℝ) * (D : ℝ) := by
  set W := primaryPrimitiveSet M
  set L := Nat.sqrt (2 * M)
  set Box := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  set Keys := W.image κ
  have hfull :
      |∑ d ∈ S, ∑ w₁ ∈ W, ∑ w₂ ∈ W,
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤
      B_tot * Real.sqrt (∑ w ∈ W, (α w) ^ 2) * Real.sqrt (∑ w ∈ W, (β w) ^ 2) := by
    have hpart_keys :
        (∑ d ∈ S, ∑ w₁ ∈ W, ∑ w₂ ∈ W,
            if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) =
        ∑ k₀ ∈ Keys, ∑ d ∈ S,
          ∑ w₁ ∈ W.filter (fun w => κ w = k₀), ∑ w₂ ∈ W.filter (fun w => κ w = k₀),
            if (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0 := by
      have h1 : ∀ d ∈ S,
          (∑ w₁ ∈ W, ∑ w₂ ∈ W,
              if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
                α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) =
          ∑ k₀ ∈ Keys, ∑ w₁ ∈ W.filter (fun w => κ w = k₀), ∑ w₂ ∈ W.filter (fun w => κ w = k₀),
            if (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0 := by
        intro d _
        rw [← Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem κ hw)]
        refine Finset.sum_congr rfl fun k₀ _ => Finset.sum_congr rfl fun w₁ hw₁ => ?_
        have hk1 : κ w₁ = k₀ := (Finset.mem_filter.mp hw₁).2
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        by_cases h2 : κ w₂ = k₀
        · by_cases hd : (d : ℤ) ∣ detIm w₁ w₂ <;> simp [hk1, h2, hd]
        · have h2' : k₀ ≠ κ w₂ := Ne.symm h2
          by_cases hd : (d : ℤ) ∣ detIm w₁ w₂ <;> simp [hk1, h2, h2', hd]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [hpart_keys]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hfiber_le : ∀ k₀ ∈ Keys,
        |∑ d ∈ S, ∑ w₁ ∈ W.filter (fun w => κ w = k₀), ∑ w₂ ∈ W.filter (fun w => κ w = k₀),
            if (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤
        B_tot * Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
          Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2) := by
      intro k₀ _
      set Wk := W.filter (fun w => κ w = k₀)
      have hslope_id : ∀ d ∈ S,
          (∑ w₁ ∈ Wk, ∑ w₂ ∈ Wk,
              if (d : ℤ) ∣ detIm w₁ w₂ then
                α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) =
          ∑ t ∈ Finset.range d,
            (∑ w₁ ∈ Wk, if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0) *
            (∑ w₂ ∈ Wk, if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0) := by
        intro d hd
        have hd_m := hS_sub hd
        unfold oddSqfDyadicDiv at hd_m; simp only [Finset.mem_filter] at hd_m
        have hd1 : 1 ≤ d := le_trans hD hd_m.2.1
        have hrew : ∀ w₁ ∈ Wk, ∀ w₂ ∈ Wk,
            (if (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) =
            ∑ t ∈ Finset.range d,
              (if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0) *
              (if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0) := by
          intro w₁ _ w₂ _
          by_cases hj1 : jacobiSym w₁.re d = 0
          · simp only [hj1, Int.cast_zero, mul_zero, zero_mul, ite_self, Finset.sum_const_zero]
          · by_cases hj2 : jacobiSym w₂.re d = 0
            · simp only [hj2, Int.cast_zero, mul_zero, ite_self, Finset.sum_const_zero]
            · have hcop1 := coprime_of_jacobiSym_ne_zero hd1 hj1
              have hslope1 := exists_unique_slope_mod hd1 hcop1
              dsimp only at hslope1
              set t₁ := ((w₁.im : ZMod d) * (w₁.re : ZMod d)⁻¹).val
              rcases hslope1 with ⟨ht₁_mem, ht₁_d, ht₁_u⟩
              rw [Finset.sum_eq_single t₁
                (fun t ht hne => by
                  have hnd : ¬ ((d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re)) := fun h =>
                    hne (ht₁_u t ht h)
                  simp [hnd])
                (fun hnot => absurd ht₁_mem hnot),
                ite_eq_left ht₁_d]
              have hiff : (d : ℤ) ∣ detIm w₁ w₂ ↔ (d : ℤ) ∣ (w₂.im - (t₁ : ℤ) * w₂.re) := by
                have hcop1Z : IsCoprime (w₁.re : ℤ) (d : ℤ) :=
                  Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_def, Int.natAbs_natCast]; exact hcop1.symm.gcd_eq_one)
                constructor
                · intro hdet
                  have hlin : (d : ℤ) ∣ w₁.re * (w₂.im - (t₁ : ℤ) * w₂.re) := by
                    have heq : w₁.re * (w₂.im - (t₁ : ℤ) * w₂.re) =
                        (w₁.im - (t₁ : ℤ) * w₁.re) * w₂.re - detIm w₁ w₂ := by unfold detIm; ring
                    rw [heq]; exact dvd_sub (dvd_mul_of_dvd_left ht₁_d _) hdet
                  exact hcop1Z.symm.dvd_of_dvd_mul_left hlin
                · intro h2
                  have heq : detIm w₁ w₂ = (w₁.im - (t₁ : ℤ) * w₁.re) * w₂.re - w₁.re * (w₂.im - (t₁ : ℤ) * w₂.re) := by
                    unfold detIm; ring
                  rw [heq]; exact dvd_sub (dvd_mul_of_dvd_left ht₁_d _) (dvd_mul_of_dvd_right h2 _)
              by_cases hd_det : (d : ℤ) ∣ detIm w₁ w₂
              · rw [ite_eq_left hd_det, ite_eq_left (hiff.mp hd_det)]; ring
              · rw [ite_eq_right hd_det, ite_eq_right (fun h => hd_det (hiff.mpr h)), mul_zero]
        have h1 : (∑ w₁ ∈ Wk, ∑ w₂ ∈ Wk,
            if (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) =
            ∑ w₁ ∈ Wk, ∑ w₂ ∈ Wk, ∑ t ∈ Finset.range d,
              (if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0) *
              (if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0) :=
          Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => hrew w₁ hw₁ w₂ hw₂
        rw [h1]
        have h2 : (∑ w₁ ∈ Wk, ∑ w₂ ∈ Wk, ∑ t ∈ Finset.range d,
            (if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0) *
            (if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0)) =
            ∑ t ∈ Finset.range d, ∑ w₁ ∈ Wk, ∑ w₂ ∈ Wk,
              (if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0) *
              (if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0) := by
          trans (∑ w₁ ∈ Wk, ∑ t ∈ Finset.range d, ∑ w₂ ∈ Wk,
            (if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0) *
            (if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0))
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [h2]; refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w₁ _ => (Finset.mul_sum _ _ _).symm
      rw [Finset.sum_congr rfl hslope_id]
      let A : ℕ → ℕ → ℝ := fun d t =>
        ∑ w₁ ∈ Wk, if (d : ℤ) ∣ (w₁.im - (t : ℤ) * w₁.re) then α w₁ * (jacobiSym w₁.re d : ℝ) else 0
      let B : ℕ → ℕ → ℝ := fun d t =>
        ∑ w₂ ∈ Wk, if (d : ℤ) ∣ (w₂.im - (t : ℤ) * w₂.re) then β w₂ * (jacobiSym w₂.re d : ℝ) else 0
      set SigDT := S.sigma (fun d => Finset.range d)
      have hcs : |∑ d ∈ S, ∑ t ∈ Finset.range d, A d t * B d t| ≤
          Real.sqrt (∑ d ∈ S, ∑ t ∈ Finset.range d, (A d t) ^ 2) *
          Real.sqrt (∑ d ∈ S, ∑ t ∈ Finset.range d, (B d t) ^ 2) := by
        have hsig : ∀ f : ℕ → ℕ → ℝ,
            (∑ d ∈ S, ∑ t ∈ Finset.range d, f d t) = ∑ p ∈ SigDT, f p.1 p.2 :=
          fun f => (Finset.sum_sigma S (fun d => Finset.range d) (fun p => f p.1 p.2)).symm
        rw [hsig (fun d t => A d t * B d t), hsig (fun d t => (A d t) ^ 2), hsig (fun d t => (B d t) ^ 2)]
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq SigDT (fun p => A p.1 p.2) (fun p => B p.1 p.2)
        have hsq : |∑ p ∈ SigDT, A p.1 p.2 * B p.1 p.2| ^ 2 ≤
            (Real.sqrt (∑ p ∈ SigDT, (A p.1 p.2) ^ 2) * Real.sqrt (∑ p ∈ SigDT, (B p.1 p.2) ^ 2)) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact h1
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hL2_box : ∀ g : GaussianInt → ℝ,
          (∑ d ∈ S, ∑ t ∈ Finset.range d,
            (∑ w ∈ Wk, if (d : ℤ) ∣ (w.im - (t : ℤ) * w.re) then g w * (jacobiSym w.re d : ℝ) else 0) ^ 2) ≤
          B_tot * ∑ w ∈ Wk, (g w) ^ 2 := by
        intro g
        let f : ℤ × ℤ → ℂ := fun ab =>
          if (⟨ab.1, ab.2⟩ : GaussianInt) ∈ Wk then (g ⟨ab.1, ab.2⟩ : ℂ) else 0
        have hinj : Set.InjOn (fun w : GaussianInt => (w.re, w.im)) Wk := by
          intro w₁ _ w₂ _ heq; dsimp only at heq
          cases w₁; cases w₂; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
        have him : Wk.image (fun w : GaussianInt => (w.re, w.im)) ⊆ Box := by
          intro ab hab; rcases Finset.mem_image.mp hab with ⟨w, hw, rfl⟩
          obtain ⟨h1, h2, h3, h4⟩ := primaryPrimitiveSet_coords_le (Finset.mem_filter.mp hw).1
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩
        have hterm_eq : ∀ (d t : ℕ),
            ((∑ w ∈ Wk, if (d : ℤ) ∣ (w.im - (t : ℤ) * w.re) then g w * (jacobiSym w.re d : ℝ) else 0) ^ 2) =
            ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
          intro d t
          have hsum_eq : (∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0) =
              ((∑ w ∈ Wk, if (d : ℤ) ∣ (w.im - (t : ℤ) * w.re) then g w * (jacobiSym w.re d : ℝ) else 0 : ℝ) : ℂ) := by
            rw [← Finset.sum_subset him]
            · rw [Finset.sum_image hinj, Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun w hw => ?_
              dsimp only [f]; rw [ite_eq_left hw]
              split_ifs <;> simp
            · intro ab _ hnot
              have hnotW : (⟨ab.1, ab.2⟩ : GaussianInt) ∉ Wk := fun h =>
                hnot (Finset.mem_image.mpr ⟨⟨ab.1, ab.2⟩, h, rfl⟩)
              dsimp only [f]; rw [ite_eq_right hnotW]; simp
          rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hnorm_f : (∑ ab ∈ Box, ‖f ab‖ ^ 2) = ∑ w ∈ Wk, (g w) ^ 2 := by
          rw [← Finset.sum_subset him]
          · rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun w hw => ?_
            dsimp only [f]; rw [ite_eq_left hw, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · intro ab _ hnot
            have hnotW : (⟨ab.1, ab.2⟩ : GaussianInt) ∉ Wk := fun h =>
              hnot (Finset.mem_image.mpr ⟨⟨ab.1, ab.2⟩, h, rfl⟩)
            dsimp only [f]; rw [ite_eq_right hnotW]; simp
        have hmono := Finset.sum_le_sum_of_subset_of_nonneg hS_sub
          (f := fun d => ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2)
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        calc (∑ d ∈ S, ∑ t ∈ Finset.range d,
              (∑ w ∈ Wk, if (d : ℤ) ∣ (w.im - (t : ℤ) * w.re) then g w * (jacobiSym w.re d : ℝ) else 0) ^ 2)
            = ∑ d ∈ S, ∑ t ∈ Finset.range d,
                ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
              Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => hterm_eq d t
          _ ≤ ∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
                ‖∑ ab ∈ Box, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then f ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := hmono
          _ ≤ B_tot * ∑ ab ∈ Box, ‖f ab‖ ^ 2 := hL2 f
          _ = B_tot * ∑ w ∈ Wk, (g w) ^ 2 := by rw [hnorm_f]
      have hA_le := Real.sqrt_le_sqrt (hL2_box α)
      have hB_le := Real.sqrt_le_sqrt (hL2_box β)
      rw [Real.sqrt_mul hB_nn] at hA_le hB_le
      refine hcs.trans ?_
      calc Real.sqrt (∑ d ∈ S, ∑ t ∈ Finset.range d, (A d t) ^ 2) *
            Real.sqrt (∑ d ∈ S, ∑ t ∈ Finset.range d, (B d t) ^ 2)
          ≤ (Real.sqrt B_tot * Real.sqrt (∑ w ∈ Wk, (α w) ^ 2)) *
            (Real.sqrt B_tot * Real.sqrt (∑ w ∈ Wk, (β w) ^ 2)) :=
            mul_le_mul hA_le hB_le (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (Real.sqrt B_tot ^ 2) * Real.sqrt (∑ w ∈ Wk, (α w) ^ 2) * Real.sqrt (∑ w ∈ Wk, (β w) ^ 2) := by ring
        _ = B_tot * Real.sqrt (∑ w ∈ Wk, (α w) ^ 2) * Real.sqrt (∑ w ∈ Wk, (β w) ^ 2) := by rw [Real.sq_sqrt hB_nn]
    refine (Finset.sum_le_sum hfiber_le).trans ?_
    have hpull : (∑ k₀ ∈ Keys,
        B_tot * Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
          Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2)) =
        B_tot * ∑ k₀ ∈ Keys,
          Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
          Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hB_nn
    have hcs_k := Finset.sum_mul_sq_le_sq_mul_sq Keys
      (fun k₀ => Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2))
      (fun k₀ => Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2))
    have hsqA : (∑ k₀ ∈ Keys, Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) ^ 2) =
        ∑ w ∈ W, (α w) ^ 2 := by
      have h1 : ∀ k₀ ∈ Keys, Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) ^ 2 =
          ∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2 := fun _ _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Finset.sum_congr rfl h1, Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem κ hw)]
    have hsqB : (∑ k₀ ∈ Keys, Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2) ^ 2) =
        ∑ w ∈ W, (β w) ^ 2 := by
      have h1 : ∀ k₀ ∈ Keys, Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2) ^ 2 =
          ∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2 := fun _ _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [Finset.sum_congr rfl h1, Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_image_of_mem κ hw)]
    rw [hsqA, hsqB] at hcs_k
    have hsq_le : (∑ k₀ ∈ Keys,
          Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (α w) ^ 2) *
          Real.sqrt (∑ w ∈ W.filter (fun w => κ w = k₀), (β w) ^ 2)) ^ 2 ≤
        (Real.sqrt (∑ w ∈ W, (α w) ^ 2) * Real.sqrt (∑ w ∈ W, (β w) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hcs_k
    exact le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hdiff :
      (∑ d ∈ S, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) =
      (∑ d ∈ S, ∑ w₁ ∈ W, ∑ w₂ ∈ W,
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) -
      (∑ d ∈ S, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0),
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    have h := Finset.sum_filter_add_sum_filter_not W (fun w₂ => detIm w₁ w₂ ≠ 0)
      (fun w₂ => if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
        α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0)
    simpa [not_not] using h
  rw [hdiff]
  refine (abs_sub _ _).trans (add_le_add hfull ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard_S : S.card ≤ D := by
    have hsub : S ⊆ Finset.Icc D (2 * D - 1) := fun d hd => by
      have hm := hS_sub hd
      unfold oddSqfDyadicDiv at hm
      rcases Finset.mem_filter.mp hm with ⟨hsq, hD_le, _⟩
      unfold oddSqf at hsq; simp only [Finset.mem_filter, Finset.mem_Icc] at hsq
      exact Finset.mem_Icc.mpr ⟨hD_le, hsq.1.2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hper_d : ∀ d ∈ S,
      |∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0),
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤
      288 * (M : ℝ) := fun d _ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_w1 : ∀ w₁ ∈ W,
        |∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0),
            if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤ 18 := by
      intro w₁ hw₁
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ = 0),
          |if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤ 1 := by
        intro w₂ hw₂
        split_ifs
        · rw [abs_mul, abs_mul, abs_mul]
          have h1 := hα1 w₁ hw₁; have h2 := hβ1 w₂ (Finset.mem_filter.mp hw₂).1
          have h3 : |(jacobiSym w₁.re d : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy w₁.re d with h | h | h <;> simp [h]
          have h4 : |(jacobiSym w₂.re d : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy w₂.re d with h | h | h <;> simp [h]
          calc _ ≤ 1 * 1 * 1 * 1 := mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
                h3 (abs_nonneg _) (by norm_num)) h4 (abs_nonneg _) (by norm_num)
            _ = 1 := by ring
        · norm_num
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have heq_f : W.filter (fun w₂ => detIm w₁ w₂ = 0) = W.filter (fun w₂ => (detIm w₁ w₂).natAbs = 0) := by
        ext w₂; simp only [Finset.mem_filter, Int.natAbs_eq_zero]
      rw [heq_f]; exact_mod_cast card_w2_of_detIm_eq_le hM hw₁ (m := 0)
    refine (Finset.sum_le_sum hper_w1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardW : (W.card : ℝ) ≤ 16 * (M : ℝ) := by exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
    nlinarith
  refine (Finset.sum_le_sum hper_d).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcR : (S.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hcard_S
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  nlinarith

set_option maxHeartbeats 600000 in
/-- Dyadic decomposition of `d ∈ (oddSqf R_hi).filter (R_lo ≤ d ∧ d.divisors.card ≤ T_B ∧ P d)`
combining PV (`D ≤ M^(1/5)`) and QLS (`M^(1/5) < D`). -/
private lemma dyadic_oddSqf_bound {M T_B D₀ R_lo R_hi R_cut : ℕ}
    (hM : 1 ≤ M) (hTB : 1 ≤ T_B) (hD₀ : 1 ≤ D₀) (hRlo : 1 ≤ R_lo)
    (hD₀_le : D₀ ≤ R_lo) (hRhi_le : R_hi ≤ R_cut)
    {ι : Type*} [DecidableEq ι] (κ : GaussianInt → ι)
    (α β : GaussianInt → ℝ)
    (hα1 : ∀ w ∈ primaryPrimitiveSet M, |α w| ≤ 1)
    (hβ1 : ∀ w ∈ primaryPrimitiveSet M, |β w| ≤ 1)
    (P : ℕ → Prop)
    {C_qls : ℝ} (hC_pos : 0 < C_qls)
    (hHB : ∀ (D : ℕ), 1 ≤ D →
      ∀ G ≤ 2 * D, ∀ N ≤ Nat.sqrt (2 * M),
        QuadSieveBound N G (C_qls * ((N : ℝ) + (G : ℝ)) * (((Nat.sqrt (2 * M) : ℝ) * (2 * (D : ℝ))) ^ ((1 : ℝ) / 1000)))) :
    let L := Nat.sqrt (2 * M)
    let L_f := 2 * L + 2
    let D_mid := max 1 (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5)))
    let B_pv_max : ℝ :=
      8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
          48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
        ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_lo : ℝ) / 2) +
          16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2))
    let K_max : ℝ := ((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)
    let B_qls_max : ℝ :=
      8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
          48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
        ((D₀ : ℝ) / ((R_lo : ℝ) / 2) +
          4 * C_qls * K_max * (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
            2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ)))
    |∑ d ∈ (oddSqf R_hi).filter (fun d => R_lo ≤ d ∧ d.divisors.card ≤ T_B ∧ P d),
      ∑ w₁ ∈ primaryPrimitiveSet M,
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
            α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤
      ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
        ((B_pv_max + B_qls_max) *
          Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
          Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) +
         288 * (M : ℝ) * (R_cut : ℝ)) := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set L_f := 2 * L + 2
  set D_mid := max 1 (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5)))
  set B_pv_max : ℝ :=
    8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
        48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
      ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_lo : ℝ) / 2) +
        16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2))
  set B_qls_max : ℝ :=
    8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
        48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
      ((D₀ : ℝ) / ((R_lo : ℝ) / 2) +
        4 * C_qls * (((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)) *
          (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
            2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ)))
  set S_d := (oddSqf R_hi).filter (fun d => R_lo ≤ d ∧ d.divisors.card ≤ T_B ∧ P d)
  set J := Nat.log 2 (R_cut + 1)
  have hL1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hDmid1 : 1 ≤ D_mid := le_max_left _ _
  have hlogR_nn : 0 ≤ Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2 := by
    have h1 : (1 : ℝ) ≤ (2 * (R_cut : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) R_cut]
    linarith [Real.log_nonneg h1]
  have hBpv_nn : 0 ≤ B_pv_max := by dsimp only [B_pv_max]; positivity
  have hBqls_nn : 0 ≤ B_qls_max := by dsimp only [B_qls_max]; positivity
  have hmaps : ∀ d ∈ S_d, Nat.log 2 d ∈ Finset.range (J + 1) := fun d hd => by
    have hd_sq := (Finset.mem_filter.mp hd).1
    unfold oddSqf at hd_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hd_sq
    rw [Finset.mem_range]
    have hle := Nat.log_mono_right (b := 2) (by omega : d ≤ R_cut + 1)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_j : ∀ j ∈ Finset.range (J + 1),
      |∑ d ∈ S_d.filter (fun d => Nat.log 2 d = j),
        ∑ w₁ ∈ primaryPrimitiveSet M,
          ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤
      (B_pv_max + B_qls_max) *
        Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
        Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) +
      288 * (M : ℝ) * (R_cut : ℝ) := by
    intro j _
    set S_j := S_d.filter (fun d => Nat.log 2 d = j)
    by_cases hemp : S_j = ∅
    · rw [hemp, Finset.sum_empty, abs_zero]; positivity
    · obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      set D := 2 ^ j
      have hD1 : 1 ≤ D := Nat.one_le_pow j 2 (by norm_num)
      have hd₀_f := Finset.mem_filter.mp hd₀
      have hd₀_sd := Finset.mem_filter.mp hd₀_f.1
      have hd₀_sq := hd₀_sd.1
      unfold oddSqf at hd₀_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hd₀_sq
      have hD_le_d0 : D ≤ d₀ := by
        dsimp only [D]; rw [← hd₀_f.2]; exact Nat.pow_log_le_self 2 (by omega)
      have hd0_lt_2D : d₀ < 2 * D := by
        have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d₀
        rw [hd₀_f.2, pow_succ'] at h; exact h
      have hD_le_Rcut : D ≤ R_cut := (hD_le_d0.trans hd₀_sq.1.2).trans hRhi_le
      have hRlo_lt_2D : R_lo < 2 * D := lt_of_le_of_lt hd₀_sd.2.1 hd0_lt_2D
      have hD₀_le_2D : D₀ ≤ 2 * D := hD₀_le.trans (by omega)
      have hD_ge_half : (R_lo : ℝ) / 2 ≤ (D : ℝ) := by
        have hR : (R_lo : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast (by omega : R_lo ≤ 2 * D)
        linarith
      have hD_le_RcutR : (D : ℝ) ≤ (R_cut : ℝ) := by exact_mod_cast hD_le_Rcut
      have hS_sub : S_j ⊆ oddSqfDyadicDiv D T_B := by
        intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hd_sd, hlog_d⟩
        rcases Finset.mem_filter.mp hd_sd with ⟨hd_sq, _, htau_le, _⟩
        unfold oddSqf at hd_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hd_sq
        have hlo : D ≤ d := by
          dsimp only [D]; rw [← hlog_d]; exact Nat.pow_log_le_self 2 (by omega)
        have hhi : d < 2 * D := by
          have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) d
          rw [hlog_d, pow_succ'] at h; exact h
        unfold oddSqfDyadicDiv
        refine Finset.mem_filter.mpr ⟨?_, hlo, htau_le⟩
        unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hd_sq.2.1, hd_sq.2.2⟩
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
      have hD1R : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hhalf_pos : (0 : ℝ) < (R_lo : ℝ) / 2 := by positivity
      by_cases hsmall : D ≤ D_mid
      · set M_pv : ℝ := (D₀ : ℝ) * (2 * (L : ℝ) + 1) +
          16 * (T_B : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2)
        set B_pv : ℝ :=
          8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
              48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_B : ℝ) / (D : ℝ)) * M_pv
        have hlogD_nn : 0 ≤ Real.log ((2 * (D : ℝ)) ^ 2) := by
          have h1 : (1 : ℝ) ≤ (2 * (D : ℝ)) ^ 2 := by nlinarith
          exact Real.log_nonneg h1
        have hB_nn : 0 ≤ B_pv := by dsimp only [B_pv, M_pv]; positivity
        have hbd := regimeB_subset_key_offdiag_le hM hD1 S_j hS_sub κ α β hα1 hβ1 hB_nn
          (fun f => primal_jacobi_line_l2_pv (L := L) hD1 hD₀ hD₀_le_2D f)
        have hB_le : B_pv ≤ B_pv_max := by
          have h1 : 8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
                48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) ≤
              8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
                48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) := by gcongr
          have h2 : ((T_B : ℝ) / (D : ℝ)) * M_pv ≤
              (T_B : ℝ) * ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_lo : ℝ) / 2) +
                16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2)) := by
            have hrew : ((T_B : ℝ) / (D : ℝ)) * M_pv =
                (T_B : ℝ) * ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / (D : ℝ) +
                  16 * (T_B : ℝ) ^ 2 * (D : ℝ) * (Real.log ((2 * (D : ℝ)) ^ 2) + 2)) := by
              dsimp only [M_pv]; field_simp [hD_pos.ne']
            rw [hrew]
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
            · exact div_le_div_of_nonneg_left (by positivity) hhalf_pos hD_ge_half
            · have hD_le_mid : (D : ℝ) ≤ (D_mid : ℝ) := by exact_mod_cast hsmall
              have hlog_le : Real.log ((2 * (D : ℝ)) ^ 2) + 2 ≤ Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2 := by
                have hle : (2 * (D : ℝ)) ^ 2 ≤ (2 * (R_cut : ℝ) + 2) ^ 2 := by nlinarith
                linarith [Real.log_le_log (by positivity) hle]
              gcongr
          dsimp only [B_pv, B_pv_max]
          have h4_nn : 0 ≤ 4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) := by positivity
          have h3 := mul_le_mul_of_nonneg_left h2 h4_nn
          linarith
        refine hbd.trans (add_le_add ?_ (by nlinarith))
        have hsqrt_nn : 0 ≤ Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
            Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) := by positivity
        calc B_pv * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
              Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2)
            = B_pv * (Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
              Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2)) := by ring
          _ ≤ (B_pv_max + B_qls_max) * (Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
              Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) hsqrt_nn
          _ = _ := by ring
      · have hD_gt_mid : (D_mid : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : D_mid ≤ D)
        set K_D : ℝ := ((L : ℝ) * (2 * (D : ℝ))) ^ ((1 : ℝ) / 1000)
        set M_qls : ℝ := (D₀ : ℝ) +
          4 * C_qls * K_D * (4 * (D₀ : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D : ℝ)))
        set B_qls : ℝ :=
          8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
              48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_B : ℝ) / (D : ℝ)) * M_qls
        have hK_nn : 0 ≤ K_D := by dsimp only [K_D]; positivity
        have hB_nn : 0 ≤ B_qls := by dsimp only [B_qls, M_qls]; positivity
        have hbd := regimeB_subset_key_offdiag_le hM hD1 S_j hS_sub κ α β hα1 hβ1 hB_nn
          (fun f => primal_jacobi_line_l2_qls (L := L) hD1 hD₀ hD₀_le_2D hC_pos.le hK_nn (hHB D hD1) f)
        have hB_le : B_qls ≤ B_qls_max := by
          have h1 : 8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (D : ℝ)) ^ 2 +
                48 * (D : ℝ) * ((L_f : ℝ) + 12 * (D : ℝ))) ≤
              8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
                48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) := by gcongr
          have hK_le : K_D ≤ ((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000) := by
            dsimp only [K_D]
            exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
          have h2 : ((T_B : ℝ) / (D : ℝ)) * M_qls ≤
              (T_B : ℝ) * ((D₀ : ℝ) / ((R_lo : ℝ) / 2) +
                4 * C_qls * (((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)) *
                  (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
                    2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ))) := by
            have hrew : ((T_B : ℝ) / (D : ℝ)) * M_qls =
                (T_B : ℝ) * ((D₀ : ℝ) / (D : ℝ) +
                  4 * C_qls * K_D * (4 * (D₀ : ℝ) * (L : ℝ) / (D : ℝ) +
                    2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ))) := by
              dsimp only [M_qls]; field_simp [hD_pos.ne']
            rw [hrew]
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
            · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hhalf_pos hD_ge_half
            · have hdiv_mid : 4 * (D₀ : ℝ) * (L : ℝ) / (D : ℝ) ≤ 4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hD_gt_mid
              gcongr
          dsimp only [B_qls, B_qls_max]
          have h4_nn : 0 ≤ 4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) := by positivity
          have h3 := mul_le_mul_of_nonneg_left h2 h4_nn
          linarith
        refine hbd.trans (add_le_add ?_ (by nlinarith))
        have hsqrt_nn : 0 ≤ Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
            Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2) := by positivity
        calc B_qls * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
              Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2)
            = B_qls * (Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
              Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2)) := by ring
          _ ≤ (B_pv_max + B_qls_max) * (Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) *
              Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) hsqrt_nn
          _ = _ := by ring
  refine (Finset.sum_le_sum hper_j).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ## Section 3: Complete Assembled Regime B Total Bound (`regimeB_fixedZ_total_le`) -/

set_option maxHeartbeats 800000 in
/-- **Complete Regime B Total Bound (`regimeB_fixedZ_total_le`)**:
bounds the full swapped Regime B double sum over `(w₁, w₂) ∈ primaryPrimitiveSet M × primaryPrimitiveSet M`
(with `r_sf.divisors.card ≤ T_B` and `gcd(r_sf, |w₁.re|) ≤ B_re`) using `projLineKeyAny`,
`quadrantSpinSign_eq_ite`, `card_primaryPrimitiveSet_re_dvd_le`, and `dyadic_oddSqf_bound`. -/
theorem regimeB_fixedZ_total_le :
    ∃ C_qls > 0, ∀ (X z₀ H G₀ M E_2 B_re B_sq R_small R_cut T_B D₀ : ℕ),
      100000 ≤ X → 1 ≤ M → 1 ≤ G₀ → 1 ≤ E_2 → 1 ≤ B_re → 1 ≤ B_sq →
      1 ≤ R_small → 1 ≤ R_cut → 1 ≤ T_B → 1 ≤ D₀ →
      D₀ * (B_re * B_sq ^ 2) ≤ R_small →
      ∀ z : ℝ × ℝ,
        let L := Nat.sqrt (2 * M)
        let L_f := 2 * L + 2
        let e_max := Nat.log 2 E_2
        let D_mid := max 1 (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5)))
        let R_min : ℕ := R_small / (B_re * B_sq ^ 2)
        let B_pv_max : ℝ :=
          8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
              48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
            ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) +
              16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2))
        let K_max : ℝ := ((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)
        let B_qls_max : ℝ :=
          8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
              48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
            ((D₀ : ℝ) / ((R_min : ℝ) / 2) +
              4 * C_qls * K_max * (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
                2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ)))
        |∑ w₁ ∈ primaryPrimitiveSet M,
          ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
              detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
            let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
            normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                  ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter
                      (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
                    if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                      (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)| ≤
          16 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
            ((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) *
            ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
            ((Real.log (B_re : ℝ) + 1) * (B_pv_max + B_qls_max) * (16 * (M : ℝ)) +
             (B_re : ℝ) * (288 * (M : ℝ) * (R_cut : ℝ))) := by
  obtain ⟨C_qls, hC_pos, hHB_all⟩ := heath_brown_quad_large_sieve_uniform_box (ε := (1 : ℝ) / 1000) (by norm_num)
  refine ⟨C_qls, hC_pos, fun X z₀ H G₀ M E_2 B_re B_sq R_small R_cut T_B D₀
      hX hM hG₀ hE hBre hBsq hRs hR hTB hD₀ hRmin_ge z => ?_⟩
  dsimp only
  set L := Nat.sqrt (2 * M)
  set L_f := 2 * L + 2
  set e_max := Nat.log 2 E_2
  set D_mid := max 1 (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5)))
  set R_min : ℕ := R_small / (B_re * B_sq ^ 2)
  set W := primaryPrimitiveSet M
  have hL1 : 1 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hDmid1 : 1 ≤ D_mid := le_max_left _ _
  have hD₀_le_Rmin : D₀ ≤ R_min := (Nat.le_div_iff_mul_le (by positivity)).mpr hRmin_ge
  have hRmin1 : 1 ≤ R_min := hD₀.trans hD₀_le_Rmin
  have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀
    linarith [Real.log_nonneg this]
  have hlogBsq_nn : 0 ≤ Real.log (B_sq : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (B_sq : ℝ) := by exact_mod_cast hBsq
    linarith [Real.log_nonneg this]
  have hlogBre_nn : 0 ≤ Real.log (B_re : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (B_re : ℝ) := by exact_mod_cast hBre
    linarith [Real.log_nonneg this]
  have hlogR_nn : 0 ≤ Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2 := by
    have h1 : (1 : ℝ) ≤ (2 * (R_cut : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) R_cut]
    linarith [Real.log_nonneg h1]
  -- Step 1: Rewrite the double sum over `(w₁, w₂)` with `(e, g, s, k, r_b, r_sh, r_cop)` outside
  have hper_pair : ∀ w₁ ∈ W, ∀ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
      (if 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2 then
        let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
        normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
          (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
          ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
            ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
              ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter
                  (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
                if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                  (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)
      else 0) =
      ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
        ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
          ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
            ∑ r_cop ∈ (oddSqf (((R_cut - 1) / s ^ 2) / (r_b * r_sh))).filter (fun d =>
                R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
              if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                 (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                 ((Nat.lcm (s ^ 2 * k ^ 2 * r_b * r_sh) g : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                 (r_cop : ℤ) ∣ detIm w₁ w₂ ∧
                 r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs then
                (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
                  (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                  (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
                  (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
                (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ)
              else 0 := by
    intro w₁ hw₁ w₂ hw₂
    rcases Finset.mem_filter.mp hw₂ with ⟨hw₂_M, hdet⟩
    have hpri₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
    have hpri₂ := (mem_primaryPrimitiveSet_iff.mp hw₂_M).2.2.1
    set q := (detIm w₁ w₂).natAbs; set q_odd := q / 2 ^ (q.factorization 2)
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
    have hqo_odd : Odd q_odd := Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q ≠ 0); omega)
    have h2_iff : 2 ^ (q.factorization 2) ≤ E_2 ↔ q.factorization 2 ∈ Finset.range (e_max + 1) := by
      rw [Finset.mem_range]
      exact ⟨fun hle => by have := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hle; omega,
        fun hlt => (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mp (by omega)⟩
    have hc8 : dispC8 w₁ w₂ = if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 then (4 : ℝ) else 0 := by
      unfold dispC8; exact c8_count_primary hpri₁ hpri₂
    have hg_rew : (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) =
        ∑ g ∈ oddSqf G₀, if (g : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) / (Nat.totient g : ℝ) else 0 := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext g; simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hsqf, hle⟩
        have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos hdvd (Nat.ordCompl_pos 2 (by omega))
        have hg_odd : Odd g := hqo_odd.of_dvd_nat hdvd
        exact ⟨⟨⟨hg1, hle⟩, hg_odd, hsqf⟩, Int.natCast_dvd.mpr ((odd_dvd_oddPart_iff hg_odd hq1).mp hdvd)⟩
      · rintro ⟨⟨⟨_, hle⟩, hg_odd, hsqf⟩, hdivZ⟩
        exact ⟨⟨(odd_dvd_oddPart_iff hg_odd hq1).mpr (Int.natCast_dvd.mp hdivZ), (Nat.ordCompl_pos 2 (by omega)).ne'⟩, hsqf, hle⟩
    by_cases he_ok : 2 ^ (q.factorization 2) ≤ E_2
    · rw [ite_eq_left he_ok]; dsimp only
      rw [hc8, hg_rew]
      symm
      rw [Finset.sum_eq_single (q.factorization 2)
        (fun e _ hne => Finset.sum_eq_zero fun g _ => by
          rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
            rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_sh _ =>
              Finset.sum_eq_zero fun r_cop _ => ite_eq_right fun h => hne h.2.2.1.symm)
        (fun hnot => absurd (h2_iff.mp he_ok) hnot)]
      by_cases hc8_ok : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4
      · rw [ite_eq_left hc8_ok]
        have hrhs_g :
            normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * 4 *
              (∑ g ∈ oddSqf G₀, if (g : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) / (Nat.totient g : ℝ) else 0) *
              ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                  ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter
                      (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
                    if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                      (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) =
            ∑ g ∈ oddSqf G₀,
              (if (g : ℤ) ∣ detIm w₁ w₂ then 4 / (Nat.totient g : ℝ) else 0) *
                (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
                  (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                  ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                    ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter
                        (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
                      if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                        (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) := by
          rw [← Finset.sum_mul]
          have hfg : (∑ g ∈ oddSqf G₀, if (g : ℤ) ∣ detIm w₁ w₂ then (4 : ℝ) / (Nat.totient g : ℝ) else 0) =
              4 * ∑ g ∈ oddSqf G₀, if (g : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) / (Nat.totient g : ℝ) else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          rw [hfg]; ring
        rw [hrhs_g]
        refine Finset.sum_congr rfl fun g _ => ?_
        by_cases hg_ok : (g : ℤ) ∣ detIm w₁ w₂
        · rw [ite_eq_left hg_ok]; congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
          have hs_odd : Odd s := (Finset.mem_filter.mp hs).2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          unfold oddSqf at hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk
          have hk1 : 1 ≤ k := hk.1.1; have hk_odd : Odd k := hk.2.1
          have htri := regimeB_rsf_triple_sum (B_re := B_re) (U := (R_cut - 1) / s ^ 2)
            (R_small := R_small) (T_B := T_B) hs1 hk1 hs_odd hk_odd hw₁ hw₂_M hdet
          dsimp only at htri
          rw [htri]
          have hpull : (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
                (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)) *
              ((ArithmeticFunction.moebius k : ℝ) * ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
                ∑ r_cop ∈ (oddSqf (((R_cut - 1) / s ^ 2) / (r_b * r_sh))).filter (fun d =>
                    R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
                  if r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧
                     ((s ^ 2 * k ^ 2 * r_b * r_sh : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (r_cop : ℤ) ∣ detIm w₁ w₂ then
                    ((jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ)) *
                    ((jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
                    (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ) else 0) =
              (ArithmeticFunction.moebius k : ℝ) * ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
                ∑ r_cop ∈ (oddSqf (((R_cut - 1) / s ^ 2) / (r_b * r_sh))).filter (fun d =>
                    R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
                  if r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧
                     ((s ^ 2 * k ^ 2 * r_b * r_sh : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (r_cop : ℤ) ∣ detIm w₁ w₂ then
                    (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
                      (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                      (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
                      (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
                    (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ) else 0 := by
            set A_w : ℝ := normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
              (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)
            rw [← mul_assoc, mul_comm A_w, mul_assoc]; congr 1
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
          rw [hpull]; congr 1
          refine Finset.sum_congr rfl fun r_b _ => Finset.sum_congr rfl fun r_sh _ =>
            Finset.sum_congr rfl fun r_cop _ => ?_
          have hlcm_iff : ((Nat.lcm (s ^ 2 * k ^ 2 * r_b * r_sh) g : ℕ) : ℤ) ∣ detIm w₁ w₂ ↔
              ((s ^ 2 * k ^ 2 * r_b * r_sh : ℕ) : ℤ) ∣ detIm w₁ w₂ := by
            rw [Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]
            exact ⟨fun h => h.1, fun h => ⟨h, Int.natCast_dvd.mp hg_ok⟩⟩
          by_cases hcond : r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧
              ((s ^ 2 * k ^ 2 * r_b * r_sh : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (r_cop : ℤ) ∣ detIm w₁ w₂
          · rw [ite_eq_left hcond, ite_eq_left ⟨hc8_ok.1, hc8_ok.2, rfl, hlcm_iff.mpr hcond.2.2.2.1,
              hcond.2.2.2.2, hcond.1, hcond.2.1, hcond.2.2.1⟩]
          · rw [ite_eq_right hcond, ite_eq_right fun h => hcond ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
              h.2.2.2.2.2.2.2, hlcm_iff.mp h.2.2.2.1, h.2.2.2.2.1⟩]
        · rw [ite_eq_right hg_ok, zero_mul, mul_eq_zero]; right
          exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
            rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_sh _ =>
              Finset.sum_eq_zero fun r_cop _ => ite_eq_right fun h =>
                hg_ok (Int.natCast_dvd.mpr (dvd_trans (Nat.dvd_lcm_right _ _) (Int.natCast_dvd.mp h.2.2.2.1)))
      · rw [ite_eq_right hc8_ok, mul_zero, zero_mul, zero_mul]
        exact Finset.sum_eq_zero fun g _ => by
          rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
            rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_sh _ =>
              Finset.sum_eq_zero fun r_cop _ => ite_eq_right fun h => hc8_ok ⟨h.1, h.2.1⟩
    · rw [ite_eq_right he_ok]; symm
      exact Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun g _ => by
        have hne_e : q.factorization 2 ≠ e := fun heq => he_ok (h2_iff.mpr (heq ▸ he))
        rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun k _ => by
          rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun r_b _ => Finset.sum_eq_zero fun r_sh _ =>
            Finset.sum_eq_zero fun r_cop _ => ite_eq_right fun h => hne_e h.2.2.1
  -- Rewrite the LHS double sum using `hper_pair` and commute `(w₁, w₂)` inside `(e, g, s, k, r_b, r_sh, r_cop)`!
  have hrew_outer :
      (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
        let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
        normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
          (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
          ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
            ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
              ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter
                  (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
                if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                  (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)) =
      ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
        ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
          ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
            ∑ r_cop ∈ (oddSqf (((R_cut - 1) / s ^ 2) / (r_b * r_sh))).filter (fun d =>
                R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
              ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   ((Nat.lcm (s ^ 2 * k ^ 2 * r_b * r_sh) g : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                   (r_cop : ℤ) ∣ detIm w₁ w₂ ∧
                   r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs then
                  (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
                    (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                    (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
                    (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
                  (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ) else 0 := by
    have hstep1 : ∀ w₁ ∈ W,
        (∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
          let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
          normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
            (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
            ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
              ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter
                    (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
                  if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                    (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)) =
        ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
              ∑ r_cop ∈ (oddSqf (((R_cut - 1) / s ^ 2) / (r_b * r_sh))).filter (fun d =>
                  R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
                ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     ((Nat.lcm (s ^ 2 * k ^ 2 * r_b * r_sh) g : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
                     (r_cop : ℤ) ∣ detIm w₁ w₂ ∧
                     r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs then
                    (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
                      (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                      (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
                      (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
                    (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ) else 0 := by
      intro w₁ hw₁
      have hfeq : W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2) =
          (W.filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter (fun w₂ => 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2) := by
        ext w₂; simp only [Finset.mem_filter]; tauto
      rw [hfeq, Finset.sum_filter, Finset.sum_congr rfl (hper_pair w₁ hw₁), Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r_b _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_sh _ => ?_; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
    refine Finset.sum_congr rfl fun r_b _ => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r_sh _ => ?_; rw [Finset.sum_comm]
  rw [hrew_outer]
  -- Step 2: Bound each `(e, g, s, k, r_b, r_sh)` block via `ite_factorization_two_eq_sub`,
  -- `quadrantSpinSign_eq_ite`, `dvd_detIm_iff_projLineKeyAny_eq`, and `dyadic_oddSqf_bound`!
  set B_pv_max : ℝ :=
    8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
        48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
      ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) +
        16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2))
  set B_qls_max : ℝ :=
    8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
        48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
      ((D₀ : ℝ) / ((R_min : ℝ) / 2) +
        4 * C_qls * (((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)) *
          (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
            2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ)))
  have hBpv_nn : 0 ≤ B_pv_max := by dsimp only [B_pv_max]; positivity
  have hBqls_nn : 0 ≤ B_qls_max := by dsimp only [B_qls_max]; positivity
  have hblock : ∀ (e : ℕ) (g : ℕ), g ∈ oddSqf G₀ →
      ∀ s ∈ oddIcc B_sq, ∀ k ∈ oddSqf B_sq, ∀ r_b ∈ oddSqf B_re,
      ∀ r_sh ∈ (s * k).divisors.filter Squarefree,
        |∑ r_cop ∈ (oddSqf (((R_cut - 1) / s ^ 2) / (r_b * r_sh))).filter (fun d =>
            R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
          ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (detIm w₁ w₂).natAbs.factorization 2 = e ∧
               ((Nat.lcm (s ^ 2 * k ^ 2 * r_b * r_sh) g : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
               (r_cop : ℤ) ∣ detIm w₁ w₂ ∧
               r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs then
              (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
                (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
                (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
              (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ) else 0| ≤
        4 * ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
          ((B_pv_max + B_qls_max) * (16 * (M : ℝ) / (r_b : ℝ)) +
           288 * (M : ℝ) * (R_cut : ℝ)) := by
    intro e g hg s hs k hk r_b hrb r_sh hrsh
    unfold oddSqf at hg hk hrb; simp only [Finset.mem_filter, Finset.mem_Icc] at hg hk hrb
    rcases Finset.mem_filter.mp hs with ⟨hsI, hs_odd⟩; rcases Finset.mem_Icc.mp hsI with ⟨hs1, hs_le⟩
    rcases hg with ⟨⟨hg1, _⟩, hg_odd, _⟩
    rcases hk with ⟨⟨hk1, hk_le⟩, hk_odd, _⟩
    rcases hrb with ⟨⟨hrb1, hrb_le⟩, hrb_odd, _⟩
    rcases Finset.mem_filter.mp hrsh with ⟨hrsh_div, _⟩
    have hrsh_dvd := Nat.dvd_of_mem_divisors hrsh_div
    have hrsh1 : 1 ≤ r_sh := Nat.pos_of_dvd_of_pos hrsh_dvd (by positivity)
    have hrsh_le : r_sh ≤ s * k := Nat.le_of_dvd (by positivity) hrsh_dvd
    have hrsh_odd : Odd r_sh := (hs_odd.mul hk_odd).of_dvd_nat hrsh_dvd
    set m_odd := Nat.lcm (s ^ 2 * k ^ 2 * r_b * r_sh) g
    have hm_odd_pos : 1 ≤ m_odd := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by positivity) (by omega))
    have hm_odd_odd : Odd m_odd := by
      have h1 : Odd (s ^ 2 * k ^ 2 * r_b * r_sh) := (((hs_odd.pow).mul (hk_odd.pow)).mul hrb_odd).mul hrsh_odd
      have hnd : ¬ 2 ∣ m_odd := fun h2 => by
        rcases Nat.prime_two.dvd_mul.mp (dvd_trans h2 (Nat.lcm_dvd_mul _ _)) with h' | h'
        · rw [Nat.odd_iff] at h1; omega
        · rw [Nat.odd_iff] at hg_odd; omega
      rw [Nat.odd_iff]; omega
    -- Rewrite the `r_cop` set as `(oddSqf R_hi).filter (R_lo ≤ d ∧ d.divisors.card ≤ T_B ∧ P d)`
    set R_hi := ((R_cut - 1) / s ^ 2) / (r_b * r_sh)
    set R_lo := (R_small + r_b * r_sh - 1) / (r_b * r_sh)
    have hRhi_le : R_hi ≤ R_cut :=
      ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans (Nat.sub_le _ _)
    have hrbsh_le : r_b * r_sh ≤ B_re * B_sq ^ 2 := by
      calc r_b * r_sh ≤ B_re * (s * k) := Nat.mul_le_mul hrb_le hrsh_le
        _ ≤ B_re * (B_sq * B_sq) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hs_le hk_le)
        _ = B_re * B_sq ^ 2 := by ring
    have hRmin_le_Rlo : R_min ≤ R_lo := by
      have h1 : R_min ≤ R_small / (r_b * r_sh) := Nat.div_le_div_left hrbsh_le (Nat.mul_pos hrb1 hrsh1)
      have h2 : R_small / (r_b * r_sh) ≤ R_lo := Nat.div_le_div_right (by
        have : 1 ≤ r_b * r_sh := Nat.mul_pos hrb1 hrsh1; omega)
      exact h1.trans h2
    have hRlo1 : 1 ≤ R_lo := hRmin1.trans hRmin_le_Rlo
    have hD₀_le_Rlo : D₀ ≤ R_lo := hD₀_le_Rmin.trans hRmin_le_Rlo
    have hRlo_iff : ∀ d : ℕ, R_small ≤ r_b * r_sh * d ↔ R_lo ≤ d := fun d => by
      have hp : 0 < r_b * r_sh := Nat.mul_pos hrb1 hrsh1
      dsimp only [R_lo]; rw [Nat.div_le_iff_le_mul_add_pred hp]; omega
    have hS_eq : (oddSqf R_hi).filter (fun d =>
          R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)) =
        (oddSqf R_hi).filter (fun d =>
          R_lo ≤ d ∧ d.divisors.card ≤ T_B ∧ ((r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k))) := by
      ext d; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hd_sq, h1, h2, h3⟩
        have hd1 : 1 ≤ d := by unfold oddSqf at hd_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hd_sq; exact hd_sq.1.1
        have hsub_div : d.divisors ⊆ (r_b * r_sh * d).divisors :=
          Nat.divisors_subset_of_dvd (by positivity) ⟨r_b * r_sh, by ring⟩
        exact ⟨hd_sq, (hRlo_iff d).mp h1, (Finset.card_le_card hsub_div).trans h2, h2, h3⟩
      · rintro ⟨hd_sq, h1, _, h2, h3⟩
        exact ⟨hd_sq, (hRlo_iff d).mpr h1, h2, h3⟩
    rw [hS_eq]
    set S_cop := (oddSqf R_hi).filter (fun d =>
      R_lo ≤ d ∧ d.divisors.card ≤ T_B ∧ ((r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)))
    -- Helper bound for a single `(e', halfPlane : Bool)` term via `dyadic_oddSqf_bound`!
    have hsingle : ∀ (e' : ℕ) (hp : Bool),
        |∑ d ∈ S_cop, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (m_odd : ℤ) ∣ detIm w₁ w₂ ∧
             (d : ℤ) ∣ detIm w₁ w₂ ∧
             r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧
             ((0 < w₁.im) ↔ (hp = true)) then
            (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ *
              (if hp = true then (1 : ℝ) else (if 0 < w₁.re then 1 else -1) * (if 0 < w₂.re then 1 else -1)) *
              (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
              (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
              (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
            (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤
        ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
          ((B_pv_max + B_qls_max) * (16 * (M : ℝ) / (r_b : ℝ)) + 288 * (M : ℝ) * (R_cut : ℝ)) := by
      intro e' hp
      set m₀ := 2 ^ e' * m_odd
      have hm₀1 : 1 ≤ m₀ := Nat.mul_pos (pow_pos (by norm_num) _) hm_odd_pos
      let κ := fun w : GaussianInt =>
        (projLineKeyAny m₀ w, (w.re : ZMod 8), w.im % 4)
      let α : GaussianInt → ℝ := fun w₁ =>
        if r_b ∣ w₁.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧ ((0 < w₁.im) ↔ (hp = true)) then
          normBoxF X z₀ H z w₁ * (if hp = true then 1 else if 0 < w₁.re then 1 else -1) *
            (gSpin w₁ : ℝ) * (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ)
        else 0
      let β : GaussianInt → ℝ := fun w₂ =>
        if r_b ∣ w₂.re.natAbs then
          normBoxF X z₀ H z w₂ * (if hp = true then 1 else if 0 < w₂.re then 1 else -1) *
            (gSpin w₂ : ℝ) * (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)
        else 0
      have hα1 : ∀ w ∈ W, |α w| ≤ 1 := fun w _ => by
        dsimp only [α]
        by_cases hcond : r_b ∣ w.re.natAbs ∧ Nat.Coprime r_sh w.re.natAbs ∧ ((0 < w.im) ↔ (hp = true))
        · rw [ite_eq_left hcond, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (normBoxF_nonneg _ _ _ _ _)]
          have h1 := normBoxF_le_one hX z w (z₀ := z₀) (H := H)
          have h2 : |(if hp = true then (1 : ℝ) else if 0 < w.re then 1 else -1)| ≤ 1 := by split_ifs <;> norm_num
          have h3 : |(gSpin w : ℝ)| ≤ 1 := by unfold gSpin; rcases jacobiSym.trichotomy w.im w.re.natAbs with h | h | h <;> simp [h]
          have h4 : |(jacobiSym w.im r_b : ℝ)| ≤ 1 := by rcases jacobiSym.trichotomy w.im r_b with h | h | h <;> simp [h]
          have h5 : |(jacobiSym w.re r_sh : ℝ)| ≤ 1 := by rcases jacobiSym.trichotomy w.re r_sh with h | h | h <;> simp [h]
          have hm := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
            h3 (abs_nonneg _) (by norm_num)) h4 (abs_nonneg _) (by norm_num)) h5 (abs_nonneg _) (by norm_num)
          linarith
        · rw [ite_eq_right hcond]; simp
      have hβ1 : ∀ w ∈ W, |β w| ≤ 1 := fun w _ => by
        dsimp only [β]
        by_cases hcond : r_b ∣ w.re.natAbs
        · rw [ite_eq_left hcond, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (normBoxF_nonneg _ _ _ _ _)]
          have h1 := normBoxF_le_one hX z w (z₀ := z₀) (H := H)
          have h2 : |(if hp = true then (1 : ℝ) else if 0 < w.re then 1 else -1)| ≤ 1 := by split_ifs <;> norm_num
          have h3 : |(gSpin w : ℝ)| ≤ 1 := by unfold gSpin; rcases jacobiSym.trichotomy w.im w.re.natAbs with h | h | h <;> simp [h]
          have h4 : |(jacobiSym w.im r_b : ℝ)| ≤ 1 := by rcases jacobiSym.trichotomy w.im r_b with h | h | h <;> simp [h]
          have h5 : |(jacobiSym w.re r_sh : ℝ)| ≤ 1 := by rcases jacobiSym.trichotomy w.re r_sh with h | h | h <;> simp [h]
          have hm := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
            h3 (abs_nonneg _) (by norm_num)) h4 (abs_nonneg _) (by norm_num)) h5 (abs_nonneg _) (by norm_num)
          linarith
        · rw [ite_eq_right hcond]; simp
      have hrew_κ :
          (∑ d ∈ S_cop, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (m_odd : ℤ) ∣ detIm w₁ w₂ ∧
               (d : ℤ) ∣ detIm w₁ w₂ ∧
               r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧
               ((0 < w₁.im) ↔ (hp = true)) then
              (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ *
                (if hp = true then (1 : ℝ) else (if 0 < w₁.re then 1 else -1) * (if 0 < w₂.re then 1 else -1)) *
                (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
                (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
              (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0) =
          ∑ d ∈ S_cop, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w₁ hw₁ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
        have hprim1 := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.2
        have hprim2 := (mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₂).1).2.2.2
        have hcop_2m : Nat.Coprime (2 ^ e') m_odd :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at hm_odd_odd; omega)).pow_left e'
        have hm₀_iff : (m₀ : ℤ) ∣ detIm w₁ w₂ ↔ ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (m_odd : ℤ) ∣ detIm w₁ w₂ := by
          rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd]
          exact ⟨fun h => ⟨dvd_trans ⟨m_odd, rfl⟩ h, dvd_trans ⟨2 ^ e', by ring⟩ h⟩,
            fun ⟨h1, h2⟩ => hcop_2m.mul_dvd_of_dvd_of_dvd h1 h2⟩
        have hκ_iff : κ w₁ = κ w₂ ↔ (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
            ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (m_odd : ℤ) ∣ detIm w₁ w₂ := by
          dsimp only [κ]
          rw [Prod.mk.injEq, Prod.mk.injEq, ← dvd_detIm_iff_projLineKeyAny_eq hm₀1 hprim1 hprim2, hm₀_iff]
          tauto
        by_cases hA : r_b ∣ w₁.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧ ((0 < w₁.im) ↔ (hp = true))
        · by_cases hB : r_b ∣ w₂.re.natAbs
          · dsimp only [α, β]; rw [ite_eq_left hA, ite_eq_left hB]
            by_cases hK : κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂
            · have hK' := hκ_iff.mp hK.1
              rw [ite_eq_left hK, ite_eq_left ⟨hK'.1, hK'.2.1, hK'.2.2.1, hK'.2.2.2, hK.2, hA.1, hB, hA.2.1, hA.2.2⟩]
              cases hp
              · simp only [Bool.false_eq_true, ↓reduceIte]; ring
              · simp only [↓reduceIte]; ring
            · rw [ite_eq_right hK, ite_eq_right fun h => hK ⟨hκ_iff.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2.1⟩]
          · dsimp only [β]; rw [ite_eq_right hB, ite_eq_right fun h => hB h.2.2.2.2.2.2.1]; simp
        · dsimp only [α]; rw [ite_eq_right hA, ite_eq_right fun h => hA ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩]; simp
      rw [hrew_κ]
      have hdy := dyadic_oddSqf_bound (R_lo := R_lo) (R_hi := R_hi) (R_cut := R_cut)
        hM hTB hD₀ hRlo1 hD₀_le_Rlo hRhi_le κ α β hα1 hβ1
        (fun d => (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k))
        hC_pos (fun D hD => hHB_all L D hL1 hD)
      dsimp only at hdy
      have hα_L2 : (∑ w ∈ W, (α w) ^ 2) ≤ 16 * (M : ℝ) / (r_b : ℝ) := by
        have hpt : ∀ w ∈ W, (α w) ^ 2 ≤ if r_b ∣ w.re.natAbs then (1 : ℝ) else 0 := fun w hw => by
          by_cases hd : r_b ∣ w.re.natAbs
          · rw [ite_eq_left hd]
            have h1 := hα1 w hw; rw [← sq_abs]; nlinarith [abs_nonneg (α w)]
          · rw [ite_eq_right hd]; dsimp only [α]; rw [ite_eq_right fun h => hd h.1]; norm_num
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc := card_primaryPrimitiveSet_re_dvd_le hM hrb1
        have hrb_pos : (0 : ℝ) < (r_b : ℝ) := by exact_mod_cast hrb1
        have h1 : (((W.filter (fun w => r_b ∣ w.re.natAbs)).card : ℕ) : ℝ) ≤ ((16 * M / r_b : ℕ) : ℝ) := by
          exact_mod_cast hc
        have h2 : ((16 * M / r_b : ℕ) : ℝ) ≤ 16 * (M : ℝ) / (r_b : ℝ) := by
          rw [le_div_iff₀ hrb_pos]
          have hnat : (16 * M / r_b) * r_b ≤ 16 * M := Nat.div_mul_le_self (16 * M) r_b
          have hR : ((16 * M / r_b : ℕ) : ℝ) * (r_b : ℝ) ≤ ((16 * M : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hR; exact hR
        exact h1.trans h2
      have hβ_L2 : (∑ w ∈ W, (β w) ^ 2) ≤ 16 * (M : ℝ) / (r_b : ℝ) := by
        have hpt : ∀ w ∈ W, (β w) ^ 2 ≤ if r_b ∣ w.re.natAbs then (1 : ℝ) else 0 := fun w hw => by
          by_cases hd : r_b ∣ w.re.natAbs
          · rw [ite_eq_left hd]
            have h1 := hβ1 w hw; rw [← sq_abs]; nlinarith [abs_nonneg (β w)]
          · rw [ite_eq_right hd]; dsimp only [β]; rw [ite_eq_right hd]; norm_num
        refine (Finset.sum_le_sum hpt).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc := card_primaryPrimitiveSet_re_dvd_le hM hrb1
        have hrb_pos : (0 : ℝ) < (r_b : ℝ) := by exact_mod_cast hrb1
        have h1 : (((W.filter (fun w => r_b ∣ w.re.natAbs)).card : ℕ) : ℝ) ≤ ((16 * M / r_b : ℕ) : ℝ) := by
          exact_mod_cast hc
        have h2 : ((16 * M / r_b : ℕ) : ℝ) ≤ 16 * (M : ℝ) / (r_b : ℝ) := by
          rw [le_div_iff₀ hrb_pos]
          have hnat : (16 * M / r_b) * r_b ≤ 16 * M := Nat.div_mul_le_self (16 * M) r_b
          have hR : ((16 * M / r_b : ℕ) : ℝ) * (r_b : ℝ) ≤ ((16 * M : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hR; exact hR
        exact h1.trans h2
      have hsqrt_prod : Real.sqrt (∑ w ∈ W, (α w) ^ 2) * Real.sqrt (∑ w ∈ W, (β w) ^ 2) ≤
          16 * (M : ℝ) / (r_b : ℝ) := by
        calc Real.sqrt (∑ w ∈ W, (α w) ^ 2) * Real.sqrt (∑ w ∈ W, (β w) ^ 2)
            ≤ Real.sqrt (16 * (M : ℝ) / (r_b : ℝ)) * Real.sqrt (16 * (M : ℝ) / (r_b : ℝ)) :=
              mul_le_mul (Real.sqrt_le_sqrt hα_L2) (Real.sqrt_le_sqrt hβ_L2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = 16 * (M : ℝ) / (r_b : ℝ) := Real.mul_self_sqrt (by positivity)
      have hRlo_ge_Rmin : (R_min : ℝ) / 2 ≤ (R_lo : ℝ) / 2 := by
        have h1 : (R_min : ℝ) ≤ (R_lo : ℝ) := by exact_mod_cast hRmin_le_Rlo
        linarith
      have hB_mono_pv :
          8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
              48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
            ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_lo : ℝ) / 2) +
              16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2)) ≤ B_pv_max := by
        dsimp only [B_pv_max]
        have hd : (D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_lo : ℝ) / 2) ≤
            (D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hRlo_ge_Rmin
        gcongr
      have hB_mono_qls :
          8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
              48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
            ((D₀ : ℝ) / ((R_lo : ℝ) / 2) +
              4 * C_qls * (((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)) *
                (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
                  2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ))) ≤ B_qls_max := by
        dsimp only [B_qls_max]
        have hd : (D₀ : ℝ) / ((R_lo : ℝ) / 2) ≤ (D₀ : ℝ) / ((R_min : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hRlo_ge_Rmin
        gcongr
      have hdy' :
          |∑ d ∈ S_cop, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            if κ w₁ = κ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ then
              α w₁ * β w₂ * (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0| ≤
          ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
            ((B_pv_max + B_qls_max) * (16 * (M : ℝ) / (r_b : ℝ)) + 288 * (M : ℝ) * (R_cut : ℝ)) := by
        refine (le_of_eq ?_).trans (hdy.trans ?_)
        · congr 1
          refine Finset.sum_congr (by ext d; simp only [S_cop, Finset.mem_filter]) fun d _ =>
            Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => by split_ifs <;> rfl
        · refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _)
          calc _ * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2)
              = _ * (Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (α w) ^ 2) * Real.sqrt (∑ w ∈ primaryPrimitiveSet M, (β w) ^ 2)) := by ring
            _ ≤ (B_pv_max + B_qls_max) * (16 * (M : ℝ) / (r_b : ℝ)) :=
                mul_le_mul (add_le_add hB_mono_pv hB_mono_qls) hsqrt_prod (by positivity) (add_nonneg hBpv_nn hBqls_nn)
      exact hdy'
    -- Split the block into `e' = e` minus `e' = e + 1` and `hp = true` plus `hp = false` (4 pieces!)
    let T_ep : ℕ → Bool → ℝ := fun e' hp =>
      ∑ d ∈ S_cop, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (m_odd : ℤ) ∣ detIm w₁ w₂ ∧
           (d : ℤ) ∣ detIm w₁ w₂ ∧
           r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧
           ((0 < w₁.im) ↔ (hp = true)) then
          (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ *
            (if hp = true then (1 : ℝ) else (if 0 < w₁.re then 1 else -1) * (if 0 < w₂.re then 1 else -1)) *
            (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
            (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
            (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
          (jacobiSym w₁.re d : ℝ) * (jacobiSym w₂.re d : ℝ) else 0
    have hsplit4 :
        (∑ r_cop ∈ S_cop, ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
             (detIm w₁ w₂).natAbs.factorization 2 = e ∧
             (m_odd : ℤ) ∣ detIm w₁ w₂ ∧ (r_cop : ℤ) ∣ detIm w₁ w₂ ∧
             r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs then
            (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
              (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
              (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
              (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
            (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ) else 0) =
        (T_ep e true - T_ep (e + 1) true) + (T_ep e false - T_ep (e + 1) false) := by
      dsimp only [T_ep]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ hw₂ => ?_
      have hdet := (Finset.mem_filter.mp hw₂).2
      have hq1 : 1 ≤ (detIm w₁ w₂).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      by_cases hbase : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
          (m_odd : ℤ) ∣ detIm w₁ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ ∧
          r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs
      · have hd1 : ((2 ^ e : ℕ) : ℤ) ∣ detIm w₁ w₂ ↔ 2 ^ e ∣ (detIm w₁ w₂).natAbs := Int.natCast_dvd
        have hd2 : ((2 ^ (e + 1) : ℕ) : ℤ) ∣ detIm w₁ w₂ ↔ 2 ^ (e + 1) ∣ (detIm w₁ w₂).natAbs := Int.natCast_dvd
        rw [quadrantSpinSign_eq_ite]
        by_cases him : 0 < w₁.im
        · simp only [hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
            eq_true hbase.2.2.2.2.2.2, true_and, and_true, hd1, hd2, him, ↓reduceIte, Bool.false_eq_true, iff_false,
            not_true_eq_false, and_false, sub_self, add_zero, Int.cast_one]
          exact ite_factorization_two_eq_sub (e := e) hq1 _
        · simp only [hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2.1,
            eq_true hbase.2.2.2.2.2.2, true_and, and_true, hd1, hd2, him, ↓reduceIte, Bool.false_eq_true,
            iff_true, and_false, sub_self, zero_add, Int.cast_mul, apply_ite (Int.cast : ℤ → ℝ),
            Int.cast_one, Int.cast_neg]
          exact ite_factorization_two_eq_sub (e := e) hq1 _
      · have h0 : ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
            (detIm w₁ w₂).natAbs.factorization 2 = e ∧ (m_odd : ℤ) ∣ detIm w₁ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ ∧
            r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs) :=
          fun h => hbase ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
        have h1 : ∀ (e' : ℕ) (Q : Prop), ¬ ((w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
            ((2 ^ e' : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧ (m_odd : ℤ) ∣ detIm w₁ w₂ ∧ (d : ℤ) ∣ detIm w₁ w₂ ∧
            r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs ∧ Q) := fun _ _ h =>
          hbase ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
        rw [ite_eq_right h0, ite_eq_right (h1 e _), ite_eq_right (h1 (e + 1) _),
          ite_eq_right (h1 e _), ite_eq_right (h1 (e + 1) _)]
        ring
    rw [hsplit4]
    have h1 : |T_ep e true| ≤ _ := hsingle e true
    have h2 : |T_ep (e + 1) true| ≤ _ := hsingle (e + 1) true
    have h3 : |T_ep e false| ≤ _ := hsingle e false
    have h4 : |T_ep (e + 1) false| ≤ _ := hsingle (e + 1) false
    have htri4 : ∀ a b c d : ℝ, |(a - b) + (c - d)| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      linarith [abs_add_le (a - b) (c - d), abs_sub a b, abs_sub c d]
    have hsum4 : |T_ep e true| + |T_ep (e + 1) true| + |T_ep e false| + |T_ep (e + 1) false| ≤
        4 * (((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
          ((B_pv_max + B_qls_max) * (16 * (M : ℝ) / (r_b : ℝ)) + 288 * (M : ℝ) * (R_cut : ℝ))) := by linarith
    refine (htri4 _ _ _ _).trans (hsum4.trans ?_)
    ring_nf; exact le_rfl
  -- Step 3: Sum `hblock` over `(e, g, s, k, r_b, r_sh)`!
  have hBtot_nn : 0 ≤ B_pv_max + B_qls_max := add_nonneg hBpv_nn hBqls_nn
  have hFacM_nn : 0 ≤ (B_pv_max + B_qls_max) * (16 * (M : ℝ)) :=
    mul_nonneg hBtot_nn (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hLogRcut_nn : 0 ≤ 4 * ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) :=
    mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  set InnerBd : ℝ := 4 * ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
    ((Real.log (B_re : ℝ) + 1) * (B_pv_max + B_qls_max) * (16 * (M : ℝ)) +
     (B_re : ℝ) * (288 * (M : ℝ) * (R_cut : ℝ)))
  have hInner_nn : 0 ≤ InnerBd := mul_nonneg hLogRcut_nn
    (add_nonneg (mul_nonneg (mul_nonneg hlogBre_nn hBtot_nn) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      (by positivity))
  let BlockSum : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ := fun e g s k r_b r_sh =>
    ∑ r_cop ∈ (oddSqf (((R_cut - 1) / s ^ 2) / (r_b * r_sh))).filter (fun d =>
        R_small ≤ r_b * r_sh * d ∧ (r_b * r_sh * d).divisors.card ≤ T_B ∧ Nat.Coprime d (s * k)),
      ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
           (detIm w₁ w₂).natAbs.factorization 2 = e ∧
           ((Nat.lcm (s ^ 2 * k ^ 2 * r_b * r_sh) g : ℕ) : ℤ) ∣ detIm w₁ w₂ ∧
           (r_cop : ℤ) ∣ detIm w₁ w₂ ∧
           r_b ∣ w₁.re.natAbs ∧ r_b ∣ w₂.re.natAbs ∧ Nat.Coprime r_sh w₁.re.natAbs then
          (normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * (quadrantSpinSign w₁ w₂ : ℝ) *
            (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
            (jacobiSym w₁.im r_b : ℝ) * (jacobiSym w₁.re r_sh : ℝ) *
            (jacobiSym w₂.im r_b : ℝ) * (jacobiSym w₂.re r_sh : ℝ)) *
          (jacobiSym w₁.re r_cop : ℝ) * (jacobiSym w₂.re r_cop : ℝ) else 0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_e : ∀ e ∈ Finset.range (e_max + 1),
      |∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
        ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
          ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
            BlockSum e g s k r_b r_sh| ≤
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        ((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) * InnerBd := by
    intro e _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_g : ∀ g ∈ oddSqf G₀,
        |(4 / (Nat.totient g : ℝ)) *
          ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
              BlockSum e g s k r_b r_sh| ≤
        (4 / (Nat.totient g : ℝ)) *
          (((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) * InnerBd) := by
      intro g hg
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (Nat.totient g : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_s : ∀ s ∈ oddIcc B_sq,
          |∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
            ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
              BlockSum e g s k r_b r_sh| ≤
          (s.divisors.card : ℝ) * ((B_sq : ℝ) * (Real.log (B_sq : ℝ) + 1) ^ 2) * InnerBd := by
        intro s hs
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_k : ∀ k ∈ oddSqf B_sq,
            |(ArithmeticFunction.moebius k : ℝ) *
              ∑ r_b ∈ oddSqf B_re, ∑ r_sh ∈ (s * k).divisors.filter Squarefree,
                BlockSum e g s k r_b r_sh| ≤
            (s.divisors.card : ℝ) * (k.divisors.card : ℝ) * InnerBd := by
          intro k hk
          rw [abs_mul]
          have hm1 : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
            by_cases h : Squarefree k
            · rw [ArithmeticFunction.moebius_apply_of_squarefree h]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; simp
          refine (mul_le_mul hm1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _) (by norm_num)).trans (by rw [one_mul])
          have hper_rb : ∀ r_b ∈ oddSqf B_re,
              |∑ r_sh ∈ (s * k).divisors.filter Squarefree, BlockSum e g s k r_b r_sh| ≤
              (s.divisors.card : ℝ) * (k.divisors.card : ℝ) *
                (4 * ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
                  ((B_pv_max + B_qls_max) * (16 * (M : ℝ) / (r_b : ℝ)) + 288 * (M : ℝ) * (R_cut : ℝ))) := by
            intro r_b hrb
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine (Finset.sum_le_sum fun r_sh hrsh => hblock e g hg s hs k hk r_b hrb r_sh hrsh).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            have hcard_sh : (((s * k).divisors.filter Squarefree).card : ℝ) ≤ (s.divisors.card : ℝ) * (k.divisors.card : ℝ) := by
              have h1 := (Finset.card_le_card (Finset.filter_subset Squarefree (s * k).divisors)).trans (card_divisors_mul_le s k)
              exact_mod_cast h1
            have hnn_blk : 0 ≤ 4 * ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
                ((B_pv_max + B_qls_max) * (16 * (M : ℝ) / (r_b : ℝ)) + 288 * (M : ℝ) * (R_cut : ℝ)) :=
              mul_nonneg hLogRcut_nn (add_nonneg (mul_nonneg hBtot_nn (by positivity)) (by positivity))
            exact mul_le_mul_of_nonneg_right hcard_sh hnn_blk
          refine (Finset.sum_le_sum hper_rb).trans ?_
          have hpull_sk :
              (∑ r_b ∈ oddSqf B_re, (s.divisors.card : ℝ) * (k.divisors.card : ℝ) *
                (4 * ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
                  ((B_pv_max + B_qls_max) * (16 * (M : ℝ) / (r_b : ℝ)) + 288 * (M : ℝ) * (R_cut : ℝ)))) =
              (s.divisors.card : ℝ) * (k.divisors.card : ℝ) *
                (4 * ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
                  ((∑ r_b ∈ oddSqf B_re, (1 : ℝ) / (r_b : ℝ)) * (B_pv_max + B_qls_max) * (16 * (M : ℝ)) +
                   ((oddSqf B_re).card : ℝ) * (288 * (M : ℝ) * (R_cut : ℝ)))) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
            congr 2; congr 1
            · rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
            · rw [Finset.sum_const, nsmul_eq_mul]
          rw [hpull_sk]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hLogRcut_nn)
            (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          · have hsub : oddSqf B_re ⊆ Finset.Icc 1 B_re := fun x hx => by
              unfold oddSqf at hx; simp only [Finset.mem_filter] at hx; exact hx.1
            have hharm : (∑ r_b ∈ oddSqf B_re, (1 : ℝ) / (r_b : ℝ)) ≤ Real.log (B_re : ℝ) + 1 := by
              have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x : ℕ => (1 : ℝ) / (x : ℝ)) (fun _ _ _ => by positivity)
              have h2 := sum_divisors_pow_div_le 0 B_re hBre
              simpa using h1.trans h2
            calc (∑ r_b ∈ oddSqf B_re, (1 : ℝ) / (r_b : ℝ)) * (B_pv_max + B_qls_max) * (16 * (M : ℝ))
                = (∑ r_b ∈ oddSqf B_re, (1 : ℝ) / (r_b : ℝ)) * ((B_pv_max + B_qls_max) * (16 * (M : ℝ))) := by ring
              _ ≤ (Real.log (B_re : ℝ) + 1) * ((B_pv_max + B_qls_max) * (16 * (M : ℝ))) :=
                  mul_le_mul_of_nonneg_right hharm hFacM_nn
              _ = _ := by ring
          · have hcardB : ((oddSqf B_re).card : ℝ) ≤ (B_re : ℝ) := by
              have hsub : oddSqf B_re ⊆ Finset.Icc 1 B_re := fun x hx => by
                unfold oddSqf at hx; simp only [Finset.mem_filter] at hx; exact hx.1
              exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
            exact mul_le_mul_of_nonneg_right hcardB (by positivity)
        refine (Finset.sum_le_sum hper_k).trans ?_
        have hpull_k : (∑ k ∈ oddSqf B_sq, (s.divisors.card : ℝ) * (k.divisors.card : ℝ) * InnerBd) =
            (s.divisors.card : ℝ) * (∑ k ∈ oddSqf B_sq, (k.divisors.card : ℝ)) * InnerBd := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hpull_k]
        have hsum_k : (∑ k ∈ oddSqf B_sq, (k.divisors.card : ℝ)) ≤ (B_sq : ℝ) * (Real.log (B_sq : ℝ) + 1) ^ 2 := by
          have hsub : oddSqf B_sq ⊆ Finset.Icc 1 B_sq := fun x hx => by
            unfold oddSqf at hx; simp only [Finset.mem_filter] at hx; exact hx.1
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun x : ℕ => (x.divisors.card : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
          have h2 : (∑ n ∈ Finset.Icc 1 B_sq, (n.divisors.card : ℝ)) ≤ (B_sq : ℝ) * (Real.log (B_sq : ℝ) + 1) ^ 2 := by
            have h := sum_divisors_pow_le 1 B_sq hBsq
            simpa only [pow_one] using h
          exact h1.trans h2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_k (Nat.cast_nonneg _)) hInner_nn
      refine (Finset.sum_le_sum hper_s).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hsum_s : (∑ s ∈ oddIcc B_sq, (s.divisors.card : ℝ)) ≤ (B_sq : ℝ) * (Real.log (B_sq : ℝ) + 1) ^ 2 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Odd (Finset.Icc 1 B_sq))
          (f := fun x : ℕ => (x.divisors.card : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
        have h2 : (∑ n ∈ Finset.Icc 1 B_sq, (n.divisors.card : ℝ)) ≤ (B_sq : ℝ) * (Real.log (B_sq : ℝ) + 1) ^ 2 := by
          have h := sum_divisors_pow_le 1 B_sq hBsq
          simpa only [pow_one] using h
        exact h1.trans h2
      calc (∑ s ∈ oddIcc B_sq, (s.divisors.card : ℝ)) * ((B_sq : ℝ) * (Real.log (B_sq : ℝ) + 1) ^ 2) * InnerBd
          ≤ ((B_sq : ℝ) * (Real.log (B_sq : ℝ) + 1) ^ 2) * ((B_sq : ℝ) * (Real.log (B_sq : ℝ) + 1) ^ 2) * InnerBd :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_s (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))) hInner_nn
        _ = ((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) * InnerBd := by ring
    refine (Finset.sum_le_sum hper_g).trans ?_
    rw [← Finset.sum_mul]
    have hnn_g : 0 ≤ ((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) * InnerBd :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hlogBsq_nn 4)) hInner_nn
    calc (∑ g ∈ oddSqf G₀, (4 : ℝ) / (Nat.totient g : ℝ)) * (((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) * InnerBd)
        ≤ (4 * (Real.log (G₀ : ℝ) + 1) ^ 2) * (((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) * InnerBd) :=
          mul_le_mul_of_nonneg_right (sum_oddSqf_four_div_totient_le hG₀) hnn_g
      _ = _ := by ring
  refine (Finset.sum_le_sum hper_e).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp only [InnerBd]
  ring_nf; exact le_rfl

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
