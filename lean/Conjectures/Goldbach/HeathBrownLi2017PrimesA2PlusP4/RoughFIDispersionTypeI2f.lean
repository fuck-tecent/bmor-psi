import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2e

/-!
# Type I Dispersion Fixed-z Separated Jacobi Cancellation: Total Regime A Bound (`RoughFIDispersionTypeI2f`)

Proves the complete fixed-`z` finite-`(X, M)` bound `regimeA_fixedZ_single_w1_le` for Regime A
(`2 ≤ d`, `d * R_cut ≤ q_odd`, `2^e ≤ E_2`, `gcd(d, |w₁.re|) ≤ B_re`), modularized into fast
independent lemmas for:
1. `regimeA_divisor_sum_eq_pair_sum`: exact bijection `d ↔ (d_b, d_a)`.
2. `regimeA_S_cross_le`: cutoff-crossing squares bound via `card_w2_cutoff_crossing_le`.
3. `regimeA_S_mobTail_le`: primitivity Möbius tail `k > K_prim` via `regimeA_mobius_tail_le`.
4. `regimeA_S_main_le`: interior `k ≤ K_prim` bound via `regimeA_allInSquare_main_le`.
5. `regimeA_fixedZ_single_w1_le`: complete assembled Regime A bound for fixed `w₁`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical

/-! ## Section 1: Odd-Divisor, Density, and Elementary Sum Helpers -/

/-- For an odd natural number `m` and any nonzero `q : ℕ`, `m ∣ q / 2^(q.factorization 2) ↔ m ∣ q`. -/
lemma odd_dvd_oddPart_iff {m q : ℕ} (hm_odd : Odd m) (hq : 1 ≤ q) :
    m ∣ q / 2 ^ (q.factorization 2) ↔ m ∣ q := by
  have hord : 2 ^ (q.factorization 2) * (q / 2 ^ (q.factorization 2)) = q :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)
  have hcop : Nat.Coprime m (2 ^ (q.factorization 2)) :=
    (Nat.coprime_two_right.mpr hm_odd).pow_right _
  constructor
  · intro h; exact dvd_trans h ⟨2 ^ (q.factorization 2), by rw [mul_comm]; exact hord.symm⟩
  · intro h
    rw [← hord] at h
    exact hcop.dvd_of_dvd_mul_left h

/-- Normalized nonnegative box density `normBoxF = boxP1 X * boxDensityF X z₀ H w z ∈ [0, 1]`. -/
noncomputable def normBoxF (X z₀ H : ℕ) (z : ℝ × ℝ) (w : GaussianInt) : ℝ :=
  (boxP1 X : ℝ) * boxDensityF X z₀ H w z

lemma normBoxF_nonneg (X z₀ H : ℕ) (z : ℝ × ℝ) (w : GaussianInt) :
    0 ≤ normBoxF X z₀ H z w :=
  mul_nonneg (Nat.cast_nonneg _) (boxDensityF_nonneg X z₀ H w z)

lemma normBoxF_le_one {X z₀ H : ℕ} (hX : 100000 ≤ X) (z : ℝ × ℝ) (w : GaussianInt) :
    normBoxF X z₀ H z w ≤ 1 := by
  unfold normBoxF
  have hP1 : 4 ≤ boxP1 X := (box_params_ge hX).1
  have hP1_pos : (0 : ℝ) < (boxP1 X : ℝ) := by exact_mod_cast (by omega : 0 < boxP1 X)
  have hle := boxDensityF_le (z₀ := z₀) (H := H) hX w z
  calc (boxP1 X : ℝ) * boxDensityF X z₀ H w z
      ≤ (boxP1 X : ℝ) * (1 / (boxP1 X : ℝ)) := mul_le_mul_of_nonneg_left hle hP1_pos.le
    _ = 1 := by field_simp [hP1_pos.ne']

lemma abs_jacobiSym_le_one (a : ℤ) (b : ℕ) : |(jacobiSym a b : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

lemma typeI_abs_moebius_le_one (k : ℕ) : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
  have hZ : |ArithmeticFunction.moebius k| ≤ 1 := by
    by_cases hsq : Squarefree k
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, abs_zero]; norm_num
  exact_mod_cast hZ

lemma sum_oddSqf_four_div_totient_le {G₀ : ℕ} (hG₀ : 1 ≤ G₀) :
    (∑ g ∈ oddSqf G₀, (4 : ℝ) / (Nat.totient g : ℝ)) ≤ 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 := by
  have heq : (∑ g ∈ oddSqf G₀, (4 : ℝ) / (Nat.totient g : ℝ)) =
      4 * ∑ g ∈ oddSqf G₀, (1 : ℝ) / (Nat.totient g : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [heq]
  have hsub : oddSqf G₀ ⊆ (Finset.Icc 1 G₀).filter Squarefree := by
    intro g hg; unfold oddSqf at hg; simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
    exact ⟨hg.1, hg.2.2⟩
  exact mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (sum_inv_totient_sqf_le hG₀))
    (by norm_num)

private lemma sum_inv_sqrt_Icc_le_2f {D : ℕ} :
    (∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / Real.sqrt (d : ℝ)) ≤ 2 * Real.sqrt (D : ℝ) := by
  induction D with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
    have hsq_pos : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
    have hdiff : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
      have h1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_nn]; push_cast; ring
      nlinarith
    have hsum_le : Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      linarith [Real.sqrt_le_sqrt (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ))]
    have hsub_ge : 1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by push_cast; linarith))
      nlinarith
    have h2 : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) = 2 * (1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
      field_simp [hsq_pos.ne']
    linarith

lemma sum_sqrt_Icc_le {D : ℕ} :
    (∑ d ∈ Finset.Icc 1 D, Real.sqrt (d : ℝ)) ≤ (D : ℝ) * Real.sqrt (D : ℝ) := by
  refine (Finset.sum_le_sum (fun d hd =>
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2))).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp

/-- Exact bijection between squarefree odd divisors `d ∣ q_odd` (`2 ≤ d`, `d * R_cut ≤ q_odd`,
`gcd(d, |w₁.re|) ≤ B_re`) and pairs `(d_b, d_a)`. -/
lemma regimeA_divisor_sum_eq_pair_sum {M B_re R_cut : ℕ} (hR : 1 ≤ R_cut)
    {w₁ w₂ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0) :
    let q := (detIm w₁ w₂).natAbs
    let q_odd := q / 2 ^ (q.factorization 2)
    let D_max := 2 * M / R_cut
    (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
        Nat.gcd d w₁.re.natAbs ≤ B_re),
      (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) =
    ∑ d_b ∈ (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs),
      ∑ d_a ∈ (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b),
        if (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧ d_a * d_b * R_cut ≤ q_odd then
          (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            ((jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ))
        else 0 := by
  dsimp only
  set q := (detIm w₁ w₂).natAbs
  set q_odd := q / 2 ^ (q.factorization 2)
  set D_max := 2 * M / R_cut
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
  have hqo1 : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
  have hqo_odd : Odd q_odd := Nat.odd_iff.mpr (by
    have hnd : ¬ 2 ∣ q_odd := Nat.not_dvd_ordCompl Nat.prime_two (by omega); omega)
  have hqo_le : q_odd ≤ 2 * M := (Nat.div_le_self q _).trans (detIm_natAbs_le_two_mul hw₁ hw₂)
  let Aset : ℕ → Finset ℕ := fun d_b =>
    (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b)
  set Bset := (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs)
  set Sig := (Bset.sigma Aset).filter
    (fun p => (p.1 : ℤ) ∣ w₂.re ∧ (p.2 : ℤ) ∣ detIm w₁ w₂ ∧ p.2 * p.1 * R_cut ≤ q_odd)
  have hrhs_sig :
      (∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
        if (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧ d_a * d_b * R_cut ≤ q_odd then
          (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            ((jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ))
        else 0) =
      ∑ p ∈ Sig,
        (jacobiSym w₁.im p.1 : ℝ) * (jacobiSym w₁.re p.2 : ℝ) *
          ((jacobiSym w₂.im p.1 : ℝ) * (jacobiSym w₂.re p.2 : ℝ)) := by
    symm; rw [Finset.sum_filter, Finset.sum_sigma]
  rw [hrhs_sig]
  refine Finset.sum_bij (fun d _ => (⟨Nat.gcd d w₁.re.natAbs, d / Nat.gcd d w₁.re.natAbs⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sqf, hd2, hdR, hgcd_le⟩
    have hd_dvd : d ∣ q_odd := Nat.dvd_of_mem_divisors hd_div
    have hd_odd : Odd d := hqo_odd.of_dvd_nat hd_dvd
    have hsp := jacobiSym_canonicalLam2_dvd_split hw₁ hw₂ hdet (by omega) hd_odd hd_sqf hd_dvd
    dsimp only at hsp
    rcases hsp with ⟨hd_eq, hdb_re1, hdb_re2, hda_cop1, _, _⟩
    set d_b := Nat.gcd d w₁.re.natAbs
    set d_a := d / d_b
    have hdb_dvd_d : d_b ∣ d := Nat.gcd_dvd_left _ _
    have hda_dvd_d : d_a ∣ d := ⟨d_b, by rw [mul_comm]; exact hd_eq⟩
    have hdb1 : 1 ≤ d_b := Nat.pos_of_dvd_of_pos hdb_dvd_d (by omega)
    have hda1 : 1 ≤ d_a := Nat.pos_of_dvd_of_pos hda_dvd_d (by omega)
    have hd_le : d ≤ D_max := (Nat.le_div_iff_mul_le (by omega)).mpr (hdR.trans hqo_le)
    have hda_le : d_a ≤ D_max := (Nat.le_of_dvd (by omega) hda_dvd_d).trans hd_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨?_, hdb_re1⟩
      unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hdb1, hgcd_le⟩, hd_odd.of_dvd_nat hdb_dvd_d, hd_sqf.squarefree_of_dvd hdb_dvd_d⟩
    · refine Finset.mem_filter.mpr ⟨?_, hda_cop1, by rw [mul_comm, ← hd_eq]; exact hd2⟩
      unfold oddSqf; simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hda1, hda_le⟩, hd_odd.of_dvd_nat hda_dvd_d, hd_sqf.squarefree_of_dvd hda_dvd_d⟩
    · exact Int.natCast_dvd.mpr hdb_re2
    · exact Int.natCast_dvd.mpr (dvd_trans hda_dvd_d (dvd_trans hd_dvd (Nat.ordCompl_dvd q 2)))
    · dsimp only; rw [mul_comm d_a d_b, ← hd_eq]; exact hdR
  · intro d₁ _ d₂ _ heq
    have h1 := congrArg Sigma.fst heq
    have h2 := congrArg Sigma.snd heq
    dsimp only at h1 h2
    calc d₁ = Nat.gcd d₁ w₁.re.natAbs * (d₁ / Nat.gcd d₁ w₁.re.natAbs) :=
          (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ w₁.re.natAbs)).symm
      _ = Nat.gcd d₂ w₁.re.natAbs * (d₂ / Nat.gcd d₂ w₁.re.natAbs) := by rw [h2, h1]
      _ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₂ w₁.re.natAbs)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_sig, hdb_re2Z, hda_detZ, hmulR⟩
    rcases Finset.mem_sigma.mp hp_sig with ⟨hdb_mem, hda_mem⟩
    rcases Finset.mem_filter.mp hdb_mem with ⟨hdb_sq, hdb_re1⟩
    rcases Finset.mem_filter.mp hda_mem with ⟨hda_sq, hda_cop1, hd2⟩
    unfold oddSqf at hdb_sq hda_sq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hdb_sq hda_sq
    rcases hdb_sq with ⟨⟨hdb1, hdb_le⟩, hdb_odd, hdb_sqf⟩
    rcases hda_sq with ⟨⟨hda1, _⟩, hda_odd, hda_sqf⟩
    set d := p.1 * p.2
    have hcop_ab : Nat.Coprime p.2 p.1 := hda_cop1.coprime_dvd_right hdb_re1
    have hdb_det : p.1 ∣ q := by
      have h1 : (p.1 : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr hdb_re1
      exact Int.natCast_dvd.mp (by unfold detIm; exact dvd_sub (dvd_mul_of_dvd_right hdb_re2Z _) (dvd_mul_of_dvd_left h1 _))
    have hd_qo : d ∣ q_odd := hcop_ab.symm.mul_dvd_of_dvd_of_dvd
      ((odd_dvd_oddPart_iff hdb_odd hq1).mpr hdb_det) ((odd_dvd_oddPart_iff hda_odd hq1).mpr (Int.natCast_dvd.mp hda_detZ))
    have hd_sqf : Squarefree d := (Nat.squarefree_mul hcop_ab.symm).mpr ⟨hdb_sqf, hda_sqf⟩
    have hgcd_eq : Nat.gcd d w₁.re.natAbs = p.1 := by
      dsimp only [d]; rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel p.1 hda_cop1, Nat.gcd_eq_left hdb_re1]
    have hdiv_eq : d / Nat.gcd d w₁.re.natAbs = p.2 := by
      rw [hgcd_eq]; exact Nat.mul_div_cancel_left p.2 (by omega)
    refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_qo, by omega⟩, hd_sqf,
      by dsimp only [d]; rw [mul_comm]; exact hd2,
      by dsimp only [d]; rw [mul_comm p.1 p.2]; exact hmulR,
      by rw [hgcd_eq]; exact hdb_le⟩, ?_⟩
    cases p; simp only [Sigma.mk.injEq] at *; exact ⟨hgcd_eq, heq_of_eq hdiv_eq⟩
  · intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_div, hd_sqf, hd2, _, _⟩
    have hd_dvd : d ∣ q_odd := Nat.dvd_of_mem_divisors hd_div
    have hsp := jacobiSym_canonicalLam2_dvd_split hw₁ hw₂ hdet (by omega) (hqo_odd.of_dvd_nat hd_dvd) hd_sqf hd_dvd
    dsimp only at hsp
    rw [hsp.2.2.2.2.2]; push_cast; ring

/-! ## Section 2: Modular Bounds for `S_cross`, `S_mobTail`, and `S_main` -/

private lemma regimeA_S_cross_le {G₀ M E_2 B_re R_cut L_sq : ℕ}
    (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀) (hR : 1 ≤ R_cut) (hLsq : 1 ≤ L_sq)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M)
    (actSq : Finset (ℕ × ℕ)) (hact_sub : actSq ⊆ Finset.range (gridCount (Nat.sqrt (2 * M)) L_sq) ×ˢ
      Finset.range (gridCount (Nat.sqrt (2 * M)) L_sq))
    (cSq : ℕ × ℕ → ℝ) (hcSq : ∀ p, 0 ≤ cSq p ∧ cSq p ≤ 1) :
    let L := Nat.sqrt (2 * M)
    let D_max := 2 * M / R_cut
    let e_max := Nat.log 2 E_2
    let Bset := (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs)
    let Aset : ℕ → Finset ℕ := fun d_b =>
      (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b)
    let isCross : ℕ → ℕ → ℕ → ℕ × ℕ → Prop := fun e d_b d_a p =>
      (∃ u ∈ gridSquare L L_sq p.1 p.2, d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ u).natAbs) ∧
      (∃ v ∈ gridSquare L L_sq p.1 p.2, (detIm w₁ v).natAbs < d_a * d_b * 2 ^ e * R_cut)
    |∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
      ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
        ∑ p ∈ actSq.filter (isCross e d_b d_a), cSq p *
          ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
               (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
               d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
              (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
            else 0| ≤
      4 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (18 * (4 * (L : ℝ) * (L_sq : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 1) + 2 * (D_max : ℝ))) := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  set D_max := 2 * M / R_cut
  set e_max := Nat.log 2 E_2
  set Bset := (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs)
  let Aset : ℕ → Finset ℕ := fun d_b =>
    (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b)
  let isCross : ℕ → ℕ → ℕ → ℕ × ℕ → Prop := fun e d_b d_a p =>
    (∃ u ∈ gridSquare L L_sq p.1 p.2, d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ u).natAbs) ∧
    (∃ v ∈ gridSquare L L_sq p.1 p.2, (detIm w₁ v).natAbs < d_a * d_b * 2 ^ e * R_cut)
  have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀
    linarith [Real.log_nonneg h1]
  have hlogD_nn : 0 ≤ Real.log ((D_max + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 D_max)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_e : ∀ e ∈ Finset.range (e_max + 1),
      |∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
        ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
          ∑ p ∈ actSq.filter (isCross e d_b d_a), cSq p *
            ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
              if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                 (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                 (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
                 d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
                (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
              else 0| ≤
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (18 * (4 * (L : ℝ) * (L_sq : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 1) + 2 * (D_max : ℝ))) := by
    intro e _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_g : ∀ g ∈ oddSqf G₀,
        |(4 / (Nat.totient g : ℝ)) *
          ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            ∑ p ∈ actSq.filter (isCross e d_b d_a), cSq p *
              ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
                   d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0| ≤
        (4 / (Nat.totient g : ℝ)) *
          (18 * (4 * (L : ℝ) * (L_sq : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 1) + 2 * (D_max : ℝ))) := by
      intro g _
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (Nat.totient g : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_ab : ∀ d_b ∈ Bset,
          |∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            ∑ p ∈ actSq.filter (isCross e d_b d_a), cSq p *
              ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
                   d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0| ≤
          ∑ d_a ∈ Aset d_b,
            if d_b * d_a ≤ D_max then 18 * (4 * (L : ℝ) * (L_sq : ℝ) / ((d_b * d_a : ℕ) : ℝ) + 2) else 0 := by
        intro d_b hdb
        have hdb_re1 : d_b ∣ w₁.re.natAbs := (Finset.mem_filter.mp hdb).2
        have hdb1 : 1 ≤ d_b := by
          have hsq := (Finset.mem_filter.mp hdb).1
          unfold oddSqf at hsq; simp only [Finset.mem_filter, Finset.mem_Icc] at hsq; exact hsq.1.1
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d_a hda => ?_)
        have hda_cop1 : Nat.Coprime d_a w₁.re.natAbs := (Finset.mem_filter.mp hda).2.1
        have hda1 : 1 ≤ d_a := by
          have hsq := (Finset.mem_filter.mp hda).1
          unfold oddSqf at hsq; simp only [Finset.mem_filter, Finset.mem_Icc] at hsq; exact hsq.1.1
        set d := d_b * d_a
        have hd1 : 1 ≤ d := Nat.mul_pos hdb1 hda1
        by_cases hd_le : d ≤ D_max
        · rw [ite_eq_left hd_le, abs_mul]
          have hj1 : |(jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ)| ≤ 1 := by
            rw [abs_mul]; exact (mul_le_mul (abs_jacobiSym_le_one _ _) (abs_jacobiSym_le_one _ _)
              (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
          refine (mul_le_mul_of_nonneg_right hj1 (abs_nonneg _)).trans ?_
          rw [one_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hpt_p : ∀ p ∈ actSq.filter (isCross e d_b d_a),
              |cSq p * ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
                   d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0| ≤
              ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                if d ∣ (detIm w₁ w₂).natAbs then (1 : ℝ) else 0 := fun p _ => by
            rw [abs_mul, abs_of_nonneg (hcSq p).1]
            refine (mul_le_mul_of_nonneg_right (hcSq p).2 (abs_nonneg _)).trans ?_
            rw [one_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ _ => ?_)
            split_ifs with hc hdvd
            · rw [abs_mul]; exact (mul_le_mul (abs_jacobiSym_le_one _ _) (abs_jacobiSym_le_one _ _)
                (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
            · exfalso
              have hcop_ba : Nat.Coprime d_b d_a := (hda_cop1.coprime_dvd_right hdb_re1).symm
              have hdb_det : d_b ∣ (detIm w₁ w₂).natAbs := by
                have h1 : (d_b : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr hdb_re1
                exact Int.natCast_dvd.mp (by unfold detIm; exact dvd_sub (dvd_mul_of_dvd_right hc.2.2.1 _) (dvd_mul_of_dvd_left h1 _))
              exact hdvd (hcop_ba.mul_dvd_of_dvd_of_dvd hdb_det (Int.natCast_dvd.mp hc.2.2.2.2.2.1))
            · rw [abs_zero]; norm_num
            · rw [abs_zero]
          refine (Finset.sum_le_sum hpt_p).trans ?_
          set C_cut := d_a * d_b * 2 ^ e * R_cut
          set crossSq := (Finset.range N ×ˢ Finset.range N).filter fun p =>
            (∃ u ∈ gridSquare L L_sq p.1 p.2, C_cut ≤ (detIm w₁ u).natAbs) ∧
            (∃ v ∈ gridSquare L L_sq p.1 p.2, (detIm w₁ v).natAbs < C_cut)
          have hact_sub_cross : actSq.filter (isCross e d_b d_a) ⊆ crossSq := fun p hp =>
            Finset.mem_filter.mpr ⟨hact_sub (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
          have hsum_le_card :
              (∑ p ∈ actSq.filter (isCross e d_b d_a),
                ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                  if d ∣ (detIm w₁ w₂).natAbs then (1 : ℝ) else 0) ≤
              (((primaryPrimitiveSet M).filter fun w₂ =>
                d ∣ (detIm w₁ w₂).natAbs ∧ ∃ p ∈ crossSq, w₂ ∈ gridSquare L L_sq p.1 p.2).card : ℝ) := by
            have h1 : (∑ p ∈ actSq.filter (isCross e d_b d_a),
                ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                  if d ∣ (detIm w₁ w₂).natAbs then (1 : ℝ) else 0) ≤
              ∑ p ∈ crossSq,
                ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                  if d ∣ (detIm w₁ w₂).natAbs ∧ ∃ q ∈ crossSq, w₂ ∈ gridSquare L L_sq q.1 q.2 then (1 : ℝ) else 0 := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hact_sub_cross
                (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))).trans ?_
              refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun w₂ hw₂ => ?_
              by_cases hdd : d ∣ (detIm w₁ w₂).natAbs
              · rw [ite_eq_left hdd, ite_eq_left ⟨hdd, p, hp, (Finset.mem_filter.mp hw₂).1⟩]
              · rw [ite_eq_right hdd, ite_eq_right (fun h => hdd h.1)]
            refine h1.trans ?_
            have h2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _ : crossSq ⊆ Finset.range N ×ˢ Finset.range N)
              (f := fun p => ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                if d ∣ (detIm w₁ w₂).natAbs ∧ ∃ q ∈ crossSq, w₂ ∈ gridSquare L L_sq q.1 q.2 then (1 : ℝ) else 0)
              (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
            refine h2.trans ?_
            rw [← sum_primaryPrimitiveSet_eq_sum_gridSquares hLsq, ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul, mul_one]
          refine hsum_le_card.trans ?_
          have hcc := card_w2_cutoff_crossing_le (L_sq := L_sq) (d := d) (C := C_cut) hM hd1 hw₁
          dsimp only at hcc
          have hccR : (((primaryPrimitiveSet M).filter fun w₂ =>
              d ∣ (detIm w₁ w₂).natAbs ∧ ∃ p ∈ crossSq, w₂ ∈ gridSquare L L_sq p.1 p.2).card : ℝ) ≤
              18 * (((4 * L * L_sq / d : ℕ) : ℝ) + 2) := by
            have hR : (((primaryPrimitiveSet M).filter fun w₂ =>
                d ∣ (detIm w₁ w₂).natAbs ∧ ∃ p ∈ crossSq, w₂ ∈ gridSquare L L_sq p.1 p.2).card : ℝ) ≤
                ((18 * (4 * L * L_sq / d + 2) : ℕ) : ℝ) := by exact_mod_cast hcc
            simpa [Nat.cast_mul, Nat.cast_add] using hR
          have hdiv_le : ((4 * L * L_sq / d : ℕ) : ℝ) ≤ 4 * (L : ℝ) * (L_sq : ℝ) / (d : ℝ) := by
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
            rw [le_div_iff₀ hd_pos]
            have hR : ((4 * L * L_sq / d : ℕ) : ℝ) * (d : ℝ) ≤ ((4 * L * L_sq : ℕ) : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self (4 * L * L_sq) d
            simpa [Nat.cast_mul] using hR
          exact hccR.trans (by gcongr)
        · rw [ite_eq_right hd_le]
          have hzero : (∑ p ∈ actSq.filter (isCross e d_b d_a), cSq p *
              ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
                   d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            rw [mul_eq_zero]; right
            refine Finset.sum_eq_zero fun w₂ hw₂ => ?_
            have hq_le := detIm_natAbs_le_two_mul hw₁ (Finset.mem_filter.mp hw₂).2
            have h1 : 2 * M < d * R_cut := by
              have := Nat.lt_div_mul_add (a := 2 * M) (b := R_cut) (by omega)
              have h2 : (D_max + 1) * R_cut ≤ d * R_cut := Nat.mul_le_mul_right R_cut (by omega)
              dsimp only [D_max] at h2; nlinarith
            have h2e : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by norm_num)
            have h3 : d * R_cut ≤ d_a * d_b * 2 ^ e * R_cut := by
              calc d * R_cut = d_a * d_b * 1 * R_cut := by dsimp only [d]; ring
                _ ≤ d_a * d_b * 2 ^ e * R_cut := by gcongr
            exact ite_eq_right (fun h => by omega)
          rw [hzero, mul_zero, abs_zero]
      refine (Finset.sum_le_sum hper_ab).trans ?_
      set Sig_le := (Bset.sigma Aset).filter (fun p => p.1 * p.2 ≤ D_max)
      have hsig_eq : (∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
            if d_b * d_a ≤ D_max then 18 * (4 * (L : ℝ) * (L_sq : ℝ) / ((d_b * d_a : ℕ) : ℝ) + 2) else 0) =
          ∑ p ∈ Sig_le, 18 * (4 * (L : ℝ) * (L_sq : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) + 2) := by
        symm; rw [Finset.sum_filter, Finset.sum_sigma]
      rw [hsig_eq]
      have hinj : Set.InjOn (fun p : Σ _ : ℕ, ℕ => p.1 * p.2) Sig_le := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        rcases Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).1 with ⟨hb1, ha1⟩
        rcases Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).1 with ⟨hb2, ha2⟩
        have hg1 : Nat.gcd (p₁.1 * p₁.2) w₁.re.natAbs = p₁.1 := by
          rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel p₁.1 (Finset.mem_filter.mp ha1).2.1,
            Nat.gcd_eq_left (Finset.mem_filter.mp hb1).2]
        have hg2 : Nat.gcd (p₂.1 * p₂.2) w₁.re.natAbs = p₂.1 := by
          rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel p₂.1 (Finset.mem_filter.mp ha2).2.1,
            Nat.gcd_eq_left (Finset.mem_filter.mp hb2).2]
        have hp1_eq : p₁.1 = p₂.1 := by rw [← hg1, ← hg2, heq]
        have hp1_pos : 0 < p₁.1 := by
          have hsq := (Finset.mem_filter.mp hb1).1
          unfold oddSqf at hsq; simp only [Finset.mem_filter, Finset.mem_Icc] at hsq; omega
        have hp2_eq : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [← hp1_eq] at heq; exact heq)
        cases p₁; cases p₂; simp only [Sigma.mk.injEq] at *; exact ⟨hp1_eq, heq_of_eq hp2_eq⟩
      have him_sub : Sig_le.image (fun p : Σ _ : ℕ, ℕ => p.1 * p.2) ⊆ Finset.Icc 1 D_max := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hp_sig, hle⟩
        rcases Finset.mem_sigma.mp hp_sig with ⟨hb, ha⟩
        have hb1 : 1 ≤ p.1 := by
          have hsq := (Finset.mem_filter.mp hb).1
          unfold oddSqf at hsq; simp only [Finset.mem_filter, Finset.mem_Icc] at hsq; exact hsq.1.1
        have ha1 : 1 ≤ p.2 := by
          have hsq := (Finset.mem_filter.mp ha).1
          unfold oddSqf at hsq; simp only [Finset.mem_filter, Finset.mem_Icc] at hsq; exact hsq.1.1
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hb1 ha1, hle⟩
      have hsum_d : (∑ p ∈ Sig_le, 18 * (4 * (L : ℝ) * (L_sq : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) + 2)) ≤
          ∑ d ∈ Finset.Icc 1 D_max, 18 * (4 * (L : ℝ) * (L_sq : ℝ) / (d : ℝ) + 2) := by
        have hrew_img : (∑ p ∈ Sig_le, 18 * (4 * (L : ℝ) * (L_sq : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) + 2)) =
            ∑ d ∈ Sig_le.image (fun p : Σ _ : ℕ, ℕ => p.1 * p.2),
              18 * (4 * (L : ℝ) * (L_sq : ℝ) / (d : ℝ) + 2) :=
          (Finset.sum_image (g := fun p : Σ _ : ℕ, ℕ => p.1 * p.2)
            (f := fun d : ℕ => 18 * (4 * (L : ℝ) * (L_sq : ℝ) / (d : ℝ) + 2)) hinj).symm
        rw [hrew_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg him_sub (fun _ _ _ => by positivity)
      refine hsum_d.trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : (∑ d ∈ Finset.Icc 1 D_max, 4 * (L : ℝ) * (L_sq : ℝ) / (d : ℝ)) ≤
          4 * (L : ℝ) * (L_sq : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 1) := by
        have heq : (∑ d ∈ Finset.Icc 1 D_max, 4 * (L : ℝ) * (L_sq : ℝ) / (d : ℝ)) =
            4 * (L : ℝ) * (L_sq : ℝ) * ∑ d ∈ Finset.Icc 1 D_max, (1 : ℝ) / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsub : Finset.Icc 1 D_max ⊆ Finset.Icc 1 (D_max + 1) := Finset.Icc_subset_Icc le_rfl (Nat.le_succ D_max)
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) (fun _ _ _ => by positivity)
        have h3 := sum_divisors_pow_div_le 0 (D_max + 1) (Nat.le_add_left 1 D_max)
        simpa using h2.trans h3
      have h2 : (∑ _d ∈ Finset.Icc 1 D_max, (2 : ℝ)) = 2 * (D_max : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [mul_comm]
      rw [h2]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) (by norm_num)
    refine (Finset.sum_le_sum hper_g).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_oddSqf_four_div_totient_le hG₀) (by positivity)
  refine (Finset.sum_le_sum hper_e).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

private lemma regimeA_S_mobTail_le {G₀ M E_2 B_re R_cut L_sq K_prim : ℕ}
    (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀) (hLsq : 1 ≤ L_sq) (hK : 1 ≤ K_prim)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M)
    (actSq : Finset (ℕ × ℕ))
    (hact_det : ∀ p ∈ actSq, ∀ w₂ ∈ gridSquare (Nat.sqrt (2 * M)) L_sq p.1 p.2,
      detIm w₁ w₂ ≠ 0 ∧ w₂.norm ≤ (2 * M : ℤ))
    (cSq : ℕ × ℕ → ℝ) (hcSq : ∀ p, 0 ≤ cSq p ∧ cSq p ≤ 1) :
    let L := Nat.sqrt (2 * M)
    let D_max := 2 * M / R_cut
    let e_max := Nat.log 2 E_2
    let Bset := (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs)
    let Aset : ℕ → Finset ℕ := fun d_b =>
      (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b)
    let isAllIn : ℕ → ℕ → ℕ → ℕ × ℕ → Prop := fun e d_b d_a p =>
      ∀ w₂ ∈ gridSquare L L_sq p.1 p.2, d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs
    |∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
      ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
        ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
          ∑ k ∈ Finset.Icc (K_prim + 1) L, (ArithmeticFunction.moebius k : ℝ) *
            ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
              if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                 (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                 (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                 (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
              else 0| ≤
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set D_max := 2 * M / R_cut
  set e_max := Nat.log 2 E_2
  set Bset := (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs)
  let Aset : ℕ → Finset ℕ := fun d_b =>
    (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b)
  let isAllIn : ℕ → ℕ → ℕ → ℕ × ℕ → Prop := fun e d_b d_a p =>
    ∀ w₂ ∈ gridSquare L L_sq p.1 p.2, d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_g : ∀ g ∈ oddSqf G₀,
      |∑ e ∈ Finset.range (e_max + 1), (4 / (Nat.totient g : ℝ)) *
        ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
          ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
            ∑ k ∈ Finset.Icc (K_prim + 1) L, (ArithmeticFunction.moebius k : ℝ) *
              ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                   (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0| ≤
      (4 / (Nat.totient g : ℝ)) *
        (384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) := by
    intro g _
    rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (Nat.totient g : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∀ e ∈ Finset.range (e_max + 1),
        |∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
          ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
            ∑ k ∈ Finset.Icc (K_prim + 1) L, (ArithmeticFunction.moebius k : ℝ) *
              ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                   (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0| ≤
        ∑ k ∈ Finset.Icc (K_prim + 1) L, ∑ p ∈ actSq, ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
          if (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧ (detIm w₁ w₂).natAbs.factorization 2 = e then
            ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
              if (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) else 0
          else 0 := by
      intro e _
      have h1 : ∀ d_b ∈ Bset, ∀ d_a ∈ Aset d_b,
          |(jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
              ∑ k ∈ Finset.Icc (K_prim + 1) L, (ArithmeticFunction.moebius k : ℝ) *
                ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                     (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                    (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                  else 0| ≤
          ∑ p ∈ actSq, ∑ k ∈ Finset.Icc (K_prim + 1) L, ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
            if (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
               (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) else 0 := by
        intro d_b _ d_a _
        rw [abs_mul]
        have hj1 : |(jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ)| ≤ 1 := by
          rw [abs_mul]; exact (mul_le_mul (abs_jacobiSym_le_one _ _) (abs_jacobiSym_le_one _ _)
            (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
        refine (mul_le_mul_of_nonneg_right hj1 (abs_nonneg _)).trans ?_
        rw [one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans ?_
        refine Finset.sum_le_sum fun p _ => ?_
        rw [abs_mul, abs_of_nonneg (hcSq p).1]
        refine (mul_le_mul_of_nonneg_right (hcSq p).2 (abs_nonneg _)).trans ?_
        rw [one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right (typeI_abs_moebius_le_one k) (abs_nonneg _)).trans ?_
        rw [one_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₂ _ => ?_)
        split_ifs with h1 h2
        · rw [abs_mul]; exact (mul_le_mul (abs_jacobiSym_le_one _ _) (abs_jacobiSym_le_one _ _)
            (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
        · exact absurd ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.1, h1.2.2.2.2.2.2.2⟩ h2
        · rw [abs_zero]; norm_num
        · rw [abs_zero]
      have h2 : |∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
          ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
            ∑ k ∈ Finset.Icc (K_prim + 1) L, (ArithmeticFunction.moebius k : ℝ) *
              ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                   (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0| ≤
          ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
            ∑ p ∈ actSq, ∑ k ∈ Finset.Icc (K_prim + 1) L, ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
              if (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                 (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) else 0 :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d_b hdb =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d_a hda => h1 d_b hdb d_a hda))
      refine h2.trans (le_of_eq ?_)
      calc _ = ∑ p ∈ actSq, ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
                ∑ k ∈ Finset.Icc (K_prim + 1) L, ∑ w₂ ∈ gridSquare L L_sq p.1 p.2, _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d_b _ => Finset.sum_comm
        _ = ∑ p ∈ actSq, ∑ k ∈ Finset.Icc (K_prim + 1) L, ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
              ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, _ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            calc _ = ∑ k ∈ Finset.Icc (K_prim + 1) L, ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
                      ∑ w₂ ∈ gridSquare L L_sq p.1 p.2, _ := by
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d_b _ => Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d_b _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.Icc (K_prim + 1) L, ∑ p ∈ actSq, ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
              ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w₂ _ => ?_
            by_cases hc : (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧ (detIm w₁ w₂).natAbs.factorization 2 = e
            · rw [ite_eq_left hc]
              refine Finset.sum_congr rfl fun d_b _ => Finset.sum_congr rfl fun d_a _ => ?_
              simp [hc]
            · rw [ite_eq_right hc]
              refine Finset.sum_eq_zero fun d_b _ => Finset.sum_eq_zero fun d_a _ => ?_
              exact ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_comm]
    have hper_k : ∀ k ∈ Finset.Icc (K_prim + 1) L,
        (∑ e ∈ Finset.range (e_max + 1), ∑ p ∈ actSq, ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
          if (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧ (detIm w₁ w₂).natAbs.factorization 2 = e then
            ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
              if (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) else 0
          else 0) ≤
        ∑ ab ∈ (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
          (fun ab => w₁.im * ab.1 - w₁.re * ab.2 ≠ 0 ∧ (k : ℤ) ∣ ab.1 ∧ (k : ℤ) ∣ ab.2),
          ((w₁.im * ab.1 - w₁.re * ab.2).natAbs.divisors.card : ℝ) := by
      intro k _
      rw [Finset.sum_comm]
      have hcomm_w : ∀ p ∈ actSq,
          (∑ e ∈ Finset.range (e_max + 1), ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
            if (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧ (detIm w₁ w₂).natAbs.factorization 2 = e then
              ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
                if (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) else 0
            else 0) ≤
          ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
            if (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im then ((detIm w₁ w₂).natAbs.divisors.card : ℝ) else 0 := by
        intro p hp
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun w₂ hw₂ => ?_
        have hdet := (hact_det p hp w₂ hw₂).1
        by_cases hk12 : (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im
        · rw [ite_eq_left hk12]
          by_cases hmem : (detIm w₁ w₂).natAbs.factorization 2 ∈ Finset.range (e_max + 1)
          · rw [Finset.sum_eq_single ((detIm w₁ w₂).natAbs.factorization 2)
              (fun e _ hne => ite_eq_right (fun h => hne h.2.2.symm)) (fun h => absurd hmem h),
              ite_eq_left ⟨hk12.1, hk12.2, rfl⟩]
            set Sig_d := (Bset.sigma Aset).filter (fun r => (r.1 : ℤ) ∣ w₂.re ∧ (r.2 : ℤ) ∣ detIm w₁ w₂)
            have heq_sig : (∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b,
                  if (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then (1 : ℝ) else 0) = (Sig_d.card : ℝ) := by
              have hcard : (Sig_d.card : ℝ) = ∑ _r ∈ Sig_d, (1 : ℝ) := by simp
              rw [hcard]; symm; rw [Finset.sum_filter, Finset.sum_sigma]
            rw [heq_sig]
            have hinj_d : Set.InjOn (fun r : Σ _ : ℕ, ℕ => r.1 * r.2) Sig_d := by
              intro r₁ hr₁ r₂ hr₂ heq
              dsimp only at heq
              rcases Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1 with ⟨hb1, ha1⟩
              rcases Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1 with ⟨hb2, ha2⟩
              have hg1 : Nat.gcd (r₁.1 * r₁.2) w₁.re.natAbs = r₁.1 := by
                rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel r₁.1 (Finset.mem_filter.mp ha1).2.1,
                  Nat.gcd_eq_left (Finset.mem_filter.mp hb1).2]
              have hg2 : Nat.gcd (r₂.1 * r₂.2) w₁.re.natAbs = r₂.1 := by
                rw [mul_comm, Nat.Coprime.gcd_mul_left_cancel r₂.1 (Finset.mem_filter.mp ha2).2.1,
                  Nat.gcd_eq_left (Finset.mem_filter.mp hb2).2]
              have hr1_eq : r₁.1 = r₂.1 := by rw [← hg1, ← hg2, heq]
              have hr1_pos : 0 < r₁.1 := by
                have hsq := (Finset.mem_filter.mp hb1).1
                unfold oddSqf at hsq; simp only [Finset.mem_filter, Finset.mem_Icc] at hsq; omega
              have hr2_eq : r₁.2 = r₂.2 := Nat.eq_of_mul_eq_mul_left hr1_pos (by rw [← hr1_eq] at heq; exact heq)
              cases r₁; cases r₂; simp only [Sigma.mk.injEq] at *; exact ⟨hr1_eq, heq_of_eq hr2_eq⟩
            have him_div : Sig_d.image (fun r : Σ _ : ℕ, ℕ => r.1 * r.2) ⊆ (detIm w₁ w₂).natAbs.divisors := by
              intro d hd
              rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
              rcases Finset.mem_filter.mp hr with ⟨hr_sig, hr1_re2, hr2_det⟩
              rcases Finset.mem_sigma.mp hr_sig with ⟨hb, ha⟩
              have hr1_re1 : r.1 ∣ w₁.re.natAbs := (Finset.mem_filter.mp hb).2
              have hcop : Nat.Coprime r.1 r.2 := ((Finset.mem_filter.mp ha).2.1.coprime_dvd_right hr1_re1).symm
              have hr1_det : r.1 ∣ (detIm w₁ w₂).natAbs := by
                have h1 : (r.1 : ℤ) ∣ w₁.re := Int.natCast_dvd.mpr hr1_re1
                exact Int.natCast_dvd.mp (by unfold detIm; exact dvd_sub (dvd_mul_of_dvd_right hr1_re2 _) (dvd_mul_of_dvd_left h1 _))
              exact Nat.mem_divisors.mpr
                ⟨hcop.mul_dvd_of_dvd_of_dvd hr1_det (Int.natCast_dvd.mp hr2_det), Int.natAbs_ne_zero.mpr hdet⟩
            have hcard_le : Sig_d.card ≤ (detIm w₁ w₂).natAbs.divisors.card := by
              rw [← Finset.card_image_of_injOn hinj_d]; exact Finset.card_le_card him_div
            exact_mod_cast hcard_le
          · rw [Finset.sum_eq_zero (fun e he => ite_eq_right
              (fun h : (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧ (detIm w₁ w₂).natAbs.factorization 2 = e =>
                hmem (h.2.2 ▸ he)))]
            exact Nat.cast_nonneg _
        · rw [ite_eq_right hk12, Finset.sum_eq_zero (fun e _ => ite_eq_right (fun h => hk12 ⟨h.1, h.2.1⟩))]
      refine (Finset.sum_le_sum hcomm_w).trans ?_
      set Sig_w := actSq.sigma (fun p => (gridSquare L L_sq p.1 p.2).filter (fun w₂ => (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im))
      have hrew_sig :
          (∑ p ∈ actSq, ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
            if (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im then ((detIm w₁ w₂).natAbs.divisors.card : ℝ) else 0) =
          ∑ pw ∈ Sig_w, ((detIm w₁ pw.2).natAbs.divisors.card : ℝ) := by
        rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
      rw [hrew_sig]
      have hcoord_of_norm : ∀ w₂ : GaussianInt, w₂.norm ≤ (2 * M : ℤ) →
          (-(L : ℤ) ≤ w₂.re ∧ w₂.re ≤ (L : ℤ)) ∧ (-(L : ℤ) ≤ w₂.im ∧ w₂.im ≤ (L : ℤ)) := fun w₂ hle => by
        have hn : w₂.norm = w₂.re ^ 2 + w₂.im ^ 2 := by unfold Zsqrtd.norm; ring
        have hre_nat : w₂.re.natAbs ≤ L := Nat.le_sqrt.mpr (by
          have : (w₂.re.natAbs : ℤ) * (w₂.re.natAbs : ℤ) ≤ (2 * M : ℤ) := by
            have h1 : (w₂.re.natAbs : ℤ) ^ 2 = w₂.re ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
            nlinarith [sq_nonneg w₂.im]
          exact_mod_cast this)
        have him_nat : w₂.im.natAbs ≤ L := Nat.le_sqrt.mpr (by
          have : (w₂.im.natAbs : ℤ) * (w₂.im.natAbs : ℤ) ≤ (2 * M : ℤ) := by
            have h1 : (w₂.im.natAbs : ℤ) ^ 2 = w₂.im ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
            nlinarith [sq_nonneg w₂.re]
          exact_mod_cast this)
        exact ⟨abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast hre_nat),
          abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast him_nat)⟩
      have hinj_w : Set.InjOn (fun pw : Σ _ : ℕ × ℕ, GaussianInt => (pw.2.re, pw.2.im)) Sig_w := by
        intro a ha b hb heq
        have ha_m := Finset.mem_sigma.mp (Finset.mem_coe.mp ha)
        have hb_m := Finset.mem_sigma.mp (Finset.mem_coe.mp hb)
        have hw_eq : a.2 = b.2 := by
          dsimp only at heq
          cases a_2 : a.2; cases b_2 : b.2
          rw [a_2, b_2] at heq; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
        have ha_sq : a.2 ∈ gridSquare L L_sq a.1.1 a.1.2 := (Finset.mem_filter.mp ha_m.2).1
        have hb_sq : a.2 ∈ gridSquare L L_sq b.1.1 b.1.2 := hw_eq ▸ (Finset.mem_filter.mp hb_m.2).1
        have hco := hcoord_of_norm a.2 (hact_det a.1 ha_m.1 a.2 ha_sq).2
        obtain ⟨_, _, _, huniq⟩ := mem_gridSquare_unique (L := L) hLsq hco.1 hco.2
        have h1 := huniq a.1.1 a.1.2 ha_sq
        have h2 := huniq b.1.1 b.1.2 hb_sq
        have hp_eq : a.1 = b.1 := Prod.ext (by omega) (by omega)
        cases a; cases b; simp only [Sigma.mk.injEq] at *; exact ⟨hp_eq, heq_of_eq hw_eq⟩
      have him_w : Sig_w.image (fun pw : Σ _ : ℕ × ℕ, GaussianInt => (pw.2.re, pw.2.im)) ⊆
          (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
            (fun ab => w₁.im * ab.1 - w₁.re * ab.2 ≠ 0 ∧ (k : ℤ) ∣ ab.1 ∧ (k : ℤ) ∣ ab.2) := by
        intro ab hab
        rcases Finset.mem_image.mp hab with ⟨pw, hpw, rfl⟩
        rcases Finset.mem_sigma.mp hpw with ⟨hp_act, hw_f⟩
        rcases Finset.mem_filter.mp hw_f with ⟨hw_sq, hk1, hk2⟩
        obtain ⟨hdet, hle2M⟩ := hact_det pw.1 hp_act pw.2 hw_sq
        have hco := hcoord_of_norm pw.2 hle2M
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr hco.1, Finset.mem_Icc.mpr hco.2⟩, hdet, hk1, hk2⟩
      have hrew_img : (∑ pw ∈ Sig_w, ((detIm w₁ pw.2).natAbs.divisors.card : ℝ)) =
          ∑ ab ∈ Sig_w.image (fun pw : Σ _ : ℕ × ℕ, GaussianInt => (pw.2.re, pw.2.im)),
            ((w₁.im * ab.1 - w₁.re * ab.2).natAbs.divisors.card : ℝ) := by
        symm
        exact Finset.sum_image (g := fun pw : Σ _ : ℕ × ℕ, GaussianInt => (pw.2.re, pw.2.im))
          (f := fun ab : ℤ × ℤ => ((w₁.im * ab.1 - w₁.re * ab.2).natAbs.divisors.card : ℝ)) hinj_w
      rw [hrew_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg him_w (fun _ _ _ => Nat.cast_nonneg _)
    exact (Finset.sum_le_sum hper_k).trans (regimeA_mobius_tail_le hM hK hw₁)
  refine (Finset.sum_le_sum hper_g).trans ?_
  rw [← Finset.sum_mul]
  have hlog4_nn : 0 ≤ Real.log (4 * (M : ℝ)) + 1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 4 * (M : ℝ))]
  exact mul_le_mul_of_nonneg_right (sum_oddSqf_four_div_totient_le hG₀) (by positivity)

private lemma regimeA_S_main_le {G₀ M E_2 B_re R_cut L_sq K_prim : ℕ}
    (hG₀ : 1 ≤ G₀) (hBre : 1 ≤ B_re) (hK : 1 ≤ K_prim)
    {w₁ : GaussianInt} (hpri₁ : IsPrimary w₁)
    (actSq : Finset (ℕ × ℕ)) (hact_sub : actSq ⊆ Finset.range (gridCount (Nat.sqrt (2 * M)) L_sq) ×ˢ
      Finset.range (gridCount (Nat.sqrt (2 * M)) L_sq))
    (hact_det : ∀ p ∈ actSq, ∀ w₂ ∈ gridSquare (Nat.sqrt (2 * M)) L_sq p.1 p.2, detIm w₁ w₂ ≠ 0)
    (cSq : ℕ × ℕ → ℝ) (hcSq : ∀ p, 0 ≤ cSq p ∧ cSq p ≤ 1) :
    let L := Nat.sqrt (2 * M)
    let N := gridCount L L_sq
    let D_max := 2 * M / R_cut
    let e_max := Nat.log 2 E_2
    let Q_max := 2 ^ (e_max + 4) * G₀ * B_re * K_prim
    let Bset := (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs)
    let Aset : ℕ → Finset ℕ := fun d_b =>
      (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b)
    let isAllIn : ℕ → ℕ → ℕ → ℕ × ℕ → Prop := fun e d_b d_a p =>
      ∀ w₂ ∈ gridSquare L L_sq p.1 p.2, d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs
    |∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
      ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
        ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
          ∑ k ∈ Finset.Icc 1 K_prim, (ArithmeticFunction.moebius k : ℝ) *
            ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
              if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                 (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                 (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                 (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
              else 0| ≤
      8 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 * ((N : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) *
        ((Q_max : ℝ) ^ 2 *
          (4 * ((L_sq : ℝ) + 1) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) +
            (D_max : ℝ) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2) +
         (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  set D_max := 2 * M / R_cut
  set e_max := Nat.log 2 E_2
  set Q_max := 2 ^ (e_max + 4) * G₀ * B_re * K_prim
  set Bset := (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs)
  let Aset : ℕ → Finset ℕ := fun d_b =>
    (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b)
  let isAllIn : ℕ → ℕ → ℕ → ℕ × ℕ → Prop := fun e d_b d_a p =>
    ∀ w₂ ∈ gridSquare L L_sq p.1 p.2, d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs
  have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀
    linarith [Real.log_nonneg h1]
  have hlogD_nn : 0 ≤ Real.log ((D_max + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 D_max)
  have hlogBre_nn : 0 ≤ Real.log (B_re : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (B_re : ℝ) := by exact_mod_cast hBre
    linarith [Real.log_nonneg h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_e : ∀ e ∈ Finset.range (e_max + 1),
      |∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
        ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
          ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
            ∑ k ∈ Finset.Icc 1 K_prim, (ArithmeticFunction.moebius k : ℝ) *
              ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                   (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0| ≤
      8 * (Real.log (G₀ : ℝ) + 1) ^ 2 * ((N : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) *
        ((Q_max : ℝ) ^ 2 *
          (4 * ((L_sq : ℝ) + 1) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) +
            (D_max : ℝ) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2) +
         (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) := by
    intro e he
    have he_le : e ≤ e_max := by have := Finset.mem_range.mp he; omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_g : ∀ g ∈ oddSqf G₀,
        |(4 / (Nat.totient g : ℝ)) *
          ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
              ∑ k ∈ Finset.Icc 1 K_prim, (ArithmeticFunction.moebius k : ℝ) *
                ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                     (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                    (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                  else 0| ≤
        (4 / (Nat.totient g : ℝ)) *
          (2 * ((N : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) *
            ((Q_max : ℝ) ^ 2 *
              (4 * ((L_sq : ℝ) + 1) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) +
                (D_max : ℝ) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2) +
             (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1))) := by
      intro g hg
      have hg' := hg; unfold oddSqf at hg'; simp only [Finset.mem_filter, Finset.mem_Icc] at hg'
      rcases hg' with ⟨⟨hg1, hg_le⟩, _, hg_sqf⟩
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / (Nat.totient g : ℝ))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hper_db : ∀ d_b ∈ Bset,
          |∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
              ∑ k ∈ Finset.Icc 1 K_prim, (ArithmeticFunction.moebius k : ℝ) *
                ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                     (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                    (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                  else 0| ≤
          2 * ((N : ℝ) ^ 2) * (K_prim : ℝ) *
            ((Q_max : ℝ) ^ 2 *
              (4 * ((L_sq : ℝ) + 1) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) +
                (D_max : ℝ) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2) +
             (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) := by
        intro d_b hdb
        have hdb_re1 : d_b ∣ w₁.re.natAbs := (Finset.mem_filter.mp hdb).2
        have hdb_sq := (Finset.mem_filter.mp hdb).1
        unfold oddSqf at hdb_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hdb_sq
        rcases hdb_sq with ⟨⟨hdb1, hdb_le⟩, hdb_odd, hdb_sqf⟩
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hper_da : ∀ d_a ∈ Aset d_b,
            |(jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
              ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
                ∑ k ∈ Finset.Icc 1 K_prim, (ArithmeticFunction.moebius k : ℝ) *
                  ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                    if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                       (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                       (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                       (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                      (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                    else 0| ≤
            2 * ((N : ℝ) ^ 2) * (K_prim : ℝ) *
              (if 2 ≤ d_a then
                (Q_max : ℝ) ^ 2 *
                  (2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
                    Real.sqrt (d_a : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2)
              else
                (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) := by
          intro d_a hda
          rcases Finset.mem_filter.mp hda with ⟨hda_sq, hda_cop1, hd2⟩
          unfold oddSqf at hda_sq; simp only [Finset.mem_filter, Finset.mem_Icc] at hda_sq
          rcases hda_sq with ⟨⟨hda1, hda_le⟩, hda_odd, hda_sqf⟩
          rw [abs_mul]
          have hj1 : |(jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ)| ≤ 1 := by
            rw [abs_mul]; exact (mul_le_mul (abs_jacobiSym_le_one _ _) (abs_jacobiSym_le_one _ _)
              (abs_nonneg _) (by norm_num)).trans_eq (one_mul 1)
          refine (mul_le_mul_of_nonneg_right hj1 (abs_nonneg _)).trans ?_
          rw [one_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hper_p : ∀ p ∈ actSq.filter (isAllIn e d_b d_a),
              |cSq p * ∑ k ∈ Finset.Icc 1 K_prim, (ArithmeticFunction.moebius k : ℝ) *
                ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                  if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                     (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                     (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                     (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                    (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                  else 0| ≤
              2 * (K_prim : ℝ) *
                (if 2 ≤ d_a then
                  (Q_max : ℝ) ^ 2 *
                    (2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
                      Real.sqrt (d_a : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2)
                else
                  (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) := by
            intro p hp
            have hp_act : p ∈ actSq := (Finset.mem_filter.mp hp).1
            rw [abs_mul, abs_of_nonneg (hcSq p).1]
            refine (mul_le_mul_of_nonneg_right (hcSq p).2 (abs_nonneg _)).trans ?_
            rw [one_mul]
            have hraw := regimeA_allInSquare_main_le (L := L) (L_sq := L_sq) (ix := p.1) (iy := p.2)
              (e := e) hg1 hg_sqf hda1 hda_odd hda_sqf hdb1 hdb_odd hdb_sqf hd2
              (hda_cop1.coprime_dvd_right hdb_re1) hK hpri₁ hdb_re1 hda_cop1 (hact_det p hp_act)
            dsimp only at hraw
            refine hraw.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have hQ_le : ((2 ^ (e + 4) * g * d_b * K_prim : ℕ) : ℝ) ≤ (Q_max : ℝ) := by
              have h2 : 2 ^ (e + 4) ≤ 2 ^ (e_max + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast (show 2 ^ (e + 4) * g * d_b * K_prim ≤ Q_max by dsimp only [Q_max]; gcongr)
            split_ifs with hda2
            · have hlog_le : Real.log (d_a : ℝ) ≤ Real.log ((D_max + 1 : ℕ) : ℝ) :=
                Real.log_le_log (by exact_mod_cast (by omega : 0 < d_a)) (by exact_mod_cast (by omega : d_a ≤ D_max + 1))
              have hlog_a_nn : 0 ≤ Real.log (d_a : ℝ) := Real.log_nonneg (by exact_mod_cast hda1)
              gcongr
            · have hdiv_le : (d_b.divisors.card : ℝ) ≤ (B_re : ℝ) := by
                have hsub : d_b.divisors ⊆ Finset.Icc 1 d_b := fun x hx =>
                  Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hx, Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hx)⟩
                exact_mod_cast ((Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)).trans hdb_le
              have hsq_le : Real.sqrt (d_b : ℝ) ≤ Real.sqrt (B_re : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hdb_le)
              have hlog_le : Real.log (d_b : ℝ) + 1 ≤ Real.log (B_re : ℝ) + 1 := by
                linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < d_b) : (0 : ℝ) < (d_b : ℝ))
                  (by exact_mod_cast hdb_le : (d_b : ℝ) ≤ (B_re : ℝ))]
              have hlog_db_nn : 0 ≤ Real.log (d_b : ℝ) + 1 := by
                have h1 : (1 : ℝ) ≤ (d_b : ℝ) := by exact_mod_cast hdb1
                linarith [Real.log_nonneg h1]
              calc (L_sq : ℝ) * ((2 ^ (e + 4) * g * d_b * K_prim : ℕ) : ℝ) *
                    ((d_b.divisors.card : ℝ) * Real.sqrt (d_b : ℝ) * (Real.log (d_b : ℝ) + 1))
                  ≤ (L_sq : ℝ) * (Q_max : ℝ) * ((B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg _))
                      (mul_le_mul (mul_le_mul hdiv_le hsq_le (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
                        hlog_le hlog_db_nn (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)))
                      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hlog_db_nn)
                      (by positivity)
                _ = (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1) := by ring
          refine (Finset.sum_le_sum hper_p).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_p : ((actSq.filter (isAllIn e d_b d_a)).card : ℝ) ≤ (N : ℝ) ^ 2 := by
            have hsub : actSq.filter (isAllIn e d_b d_a) ⊆ Finset.range N ×ˢ Finset.range N :=
              fun p hp => hact_sub (Finset.mem_filter.mp hp).1
            have hc : (actSq.filter (isAllIn e d_b d_a)).card ≤ N * N :=
              (Finset.card_le_card hsub).trans (by rw [Finset.card_product, Finset.card_range])
            have hR : ((actSq.filter (isAllIn e d_b d_a)).card : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast hc
            nlinarith
          have hfac_nn : 0 ≤ 2 * (K_prim : ℝ) *
              (if 2 ≤ d_a then
                (Q_max : ℝ) ^ 2 *
                  (2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
                    Real.sqrt (d_a : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2)
              else
                (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) := by
            split_ifs <;> positivity
          calc ((actSq.filter (isAllIn e d_b d_a)).card : ℝ) * _
              ≤ (N : ℝ) ^ 2 * _ := mul_le_mul_of_nonneg_right hcard_p hfac_nn
            _ = _ := by ring
        refine (Finset.sum_le_sum hper_da).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsubA : Aset d_b ⊆ Finset.Icc 1 D_max := fun d_a hda => by
          have hsq := (Finset.mem_filter.mp hda).1
          unfold oddSqf at hsq; simp only [Finset.mem_filter] at hsq; exact hsq.1
        have hpt_a : ∀ d_a ∈ Aset d_b,
            (if 2 ≤ d_a then
              (Q_max : ℝ) ^ 2 *
                (2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
                  Real.sqrt (d_a : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2)
            else
              (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) ≤
            ((Q_max : ℝ) ^ 2 *
              (2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
                Real.sqrt (d_a : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2)) +
            (if d_a = 1 then
              (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)
            else 0) := fun d_a hda => by
          have hd1 : 1 ≤ d_a := (Finset.mem_Icc.mp (hsubA hda)).1
          by_cases h2 : 2 ≤ d_a
          · rw [ite_eq_left h2, ite_eq_right (by omega : d_a ≠ 1), add_zero]
          · have h1 : d_a = 1 := by omega
            rw [ite_eq_right h2, ite_eq_left h1]
            have hnn : 0 ≤ (Q_max : ℝ) ^ 2 *
                (2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
                  Real.sqrt (d_a : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2) := by positivity
            linarith
        have hsplit_a :
            (∑ d_a ∈ Aset d_b,
              if 2 ≤ d_a then
                (Q_max : ℝ) ^ 2 *
                  (2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
                    Real.sqrt (d_a : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2)
              else
                (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) ≤
            (∑ d_a ∈ Finset.Icc 1 D_max,
              (Q_max : ℝ) ^ 2 *
                (2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ) +
                  Real.sqrt (d_a : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2)) +
            (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1) := by
          refine (Finset.sum_le_sum hpt_a).trans ?_
          rw [Finset.sum_add_distrib]
          refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hsubA (fun _ _ _ => by positivity)) ?_
          by_cases h1mem : 1 ∈ Aset d_b
          · rw [Finset.sum_eq_single 1 (fun d _ hne => ite_eq_right hne) (fun h => absurd h1mem h), ite_eq_left rfl]
          · rw [Finset.sum_eq_zero (fun d hd => ite_eq_right (fun h : d = 1 => h1mem (h ▸ hd)))]; positivity
        refine hsplit_a.trans (add_le_add ?_ le_rfl)
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
        · have heq : (∑ d_a ∈ Finset.Icc 1 D_max,
              2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) / Real.sqrt (d_a : ℝ)) =
              2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) *
                ∑ d_a ∈ Finset.Icc 1 D_max, (1 : ℝ) / Real.sqrt (d_a : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [heq]
          calc _ ≤ 2 * ((L_sq : ℝ) + 1) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) * (2 * Real.sqrt (D_max : ℝ)) :=
                mul_le_mul_of_nonneg_left sum_inv_sqrt_Icc_le_2f (by positivity)
            _ = 4 * ((L_sq : ℝ) + 1) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) := by ring
        · rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right sum_sqrt_Icc_le (sq_nonneg _)
      refine (Finset.sum_le_sum hper_db).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcardB : (Bset.card : ℝ) ≤ (B_re : ℝ) := by
        have hsub : Bset ⊆ Finset.Icc 1 B_re := fun d_b hdb => by
          have hsq := (Finset.mem_filter.mp hdb).1
          unfold oddSqf at hsq; simp only [Finset.mem_filter] at hsq; exact hsq.1
        exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      calc (Bset.card : ℝ) * _ ≤ (B_re : ℝ) * _ := mul_le_mul_of_nonneg_right hcardB (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum hper_g).trans ?_
    rw [← Finset.sum_mul]
    calc (∑ g ∈ oddSqf G₀, (4 : ℝ) / (Nat.totient g : ℝ)) * _
        ≤ (4 * (Real.log (G₀ : ℝ) + 1) ^ 2) * _ :=
          mul_le_mul_of_nonneg_right (sum_oddSqf_four_div_totient_le hG₀) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hper_e).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-! ## Section 3: Complete Assembled Regime A Bound (`regimeA_fixedZ_single_w1_le`) -/

set_option maxHeartbeats 800000 in
/-- **Regime A Bound for a Single Fixed `w₁ ∈ primaryPrimitiveSet M`**:
combines bad squares, circle `w₂.norm = M`, `regimeA_S_cross_le`, `regimeA_S_mobTail_le`,
and `regimeA_S_main_le`. -/
theorem regimeA_fixedZ_single_w1_le {X z₀ H G₀ M E_2 B_re R_cut L_sq K_prim : ℕ}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hG₀ : 1 ≤ G₀) (hE : 1 ≤ E_2) (hBre : 1 ≤ B_re)
    (hR : 1 ≤ R_cut) (hLsq : 1 ≤ L_sq) (hLsq_le : L_sq ≤ Nat.sqrt (2 * M)) (hK : 1 ≤ K_prim)
    {z : ℝ × ℝ} (hz : z.1 ≠ 0 ∨ z.2 ≠ 0)
    {w₁ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) :
    let L := Nat.sqrt (2 * M)
    let N := gridCount L L_sq
    let D_max := 2 * M / R_cut
    let e_max := Nat.log 2 E_2
    let Q_max := 2 ^ (e_max + 4) * G₀ * B_re * K_prim
    |∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
      let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
      normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
            Nat.gcd d w₁.re.natAbs ≤ B_re),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))| ≤
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
          (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
      4 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (18 * (4 * (L : ℝ) * (L_sq : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 1) + 2 * (D_max : ℝ))) +
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) +
      8 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 * ((N : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) *
        ((Q_max : ℝ) ^ 2 *
          (4 * ((L_sq : ℝ) + 1) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) +
            (D_max : ℝ) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2) +
         (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1)) := by
  dsimp only
  set L := Nat.sqrt (2 * M)
  set N := gridCount L L_sq
  set D_max := 2 * M / R_cut
  set e_max := Nat.log 2 E_2
  have hpri₁ : IsPrimary w₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
  have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀
    linarith [Real.log_nonneg h1]
  let badSq := (Finset.range N ×ˢ Finset.range N).filter fun p =>
    ¬ isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 ∨
    ((∃ w₂ ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ) ≤ 0) ∧
     (∃ w₂ ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (w₂.re : ℝ) + (-w₁.re : ℝ) * (w₂.im : ℝ)))
  let goodSq := (Finset.range N ×ˢ Finset.range N).filter fun p => p ∉ badSq
  let F_A : GaussianInt → ℝ := fun w₂ =>
    if detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2 then
      let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
      normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
            Nat.gcd d w₁.re.natAbs ≤ B_re),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
    else 0
  have hFA_bound : ∀ w₂ ∈ primaryPrimitiveSet M,
      |F_A w₂| ≤ if detIm w₁ w₂ ≠ 0 then
        4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
          (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ)
      else 0 := by
    intro w₂ hw₂; dsimp only [F_A]
    split_ifs with h1 h2
    · set q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
      rw [abs_mul, abs_mul, abs_mul]
      have hf1 : |normBoxF X z₀ H z w₂| ≤ 1 := by
        rw [abs_of_nonneg (normBoxF_nonneg _ _ _ _ _)]; exact normBoxF_le_one hX z w₂
      have hf2 : |dispC8 w₁ w₂| ≤ 4 := by
        rw [abs_of_nonneg (dispC8_nonneg _ _)]
        exact dispC8_le_four hpri₁ (mem_primaryPrimitiveSet_iff.mp hw₂).2.2.1
      have hf3 : |∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)| ≤
          (Real.log (G₀ : ℝ) + 1) ^ 2 := by
        rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => by positivity))]
        exact sum_divisors_inv_totient_le hG₀
      have hf4 : |∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
            Nat.gcd d w₁.re.natAbs ≤ B_re), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)| ≤
          (q_odd.divisors.card : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (fun d _ => abs_jacobiSym_le_one _ d)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_filter_le _ _
      calc |normBoxF X z₀ H z w₂| * |dispC8 w₁ w₂| * _ * _
          ≤ 1 * 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 * (q_odd.divisors.card : ℝ) :=
            mul_le_mul (mul_le_mul (mul_le_mul hf1 hf2 (abs_nonneg _) (by norm_num)) hf3 (abs_nonneg _) (by positivity))
              hf4 (abs_nonneg _) (by positivity)
        _ = 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 * (q_odd.divisors.card : ℝ) := by ring
    · exact absurd h1.1 h2
    · rw [abs_zero]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _)
    · rw [abs_zero]
  have hrew_F : (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ =>
        detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
      let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
      normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
        (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
            Nat.gcd d w₁.re.natAbs ≤ B_re),
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))) = ∑ w₂ ∈ primaryPrimitiveSet M, F_A w₂ := by
    rw [Finset.sum_filter]
  rw [hrew_F, sum_primaryPrimitiveSet_eq_sum_gridSquares hLsq F_A]
  have hdisj_bg : Disjoint badSq goodSq :=
    Finset.disjoint_filter.mpr (fun p hp h1 h2 => h2 (Finset.mem_filter.mpr ⟨hp, h1⟩))
  have hunion_bg : badSq ∪ goodSq = Finset.range N ×ˢ Finset.range N := by
    ext p; simp only [Finset.mem_union, badSq, goodSq, Finset.mem_filter]; tauto
  have hsq_split :
      (∑ p ∈ Finset.range N ×ˢ Finset.range N,
        ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_A w₂) =
      (∑ p ∈ badSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_A w₂) +
      (∑ p ∈ goodSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)), F_A w₂) +
      (∑ p ∈ goodSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_A w₂) := by
    rw [← hunion_bg, Finset.sum_union hdisj_bg, add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hdisj2 : Disjoint
        ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)))
        ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion2 :
        ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ))) ∪
        ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm)) =
        (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M) := by
      ext w₂; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases eq_or_lt_of_le (mem_primaryPrimitiveSet_iff.mp h2).1 with heq | hlt
        · exact Or.inl ⟨h1, h2, heq.symm⟩
        · exact Or.inr ⟨h1, h2, hlt⟩
    rw [← Finset.sum_union hdisj2, hunion2]
  rw [hsq_split]
  -- Part (a): badSq
  have hPartA :
      |∑ p ∈ badSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_A w₂| ≤
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
        (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) := by
    have hrew : (∑ p ∈ badSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_A w₂) =
        ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => ∃ p ∈ badSq, w₂ ∈ gridSquare L L_sq p.1 p.2), F_A w₂ := by
      have h1 := sum_primaryPrimitiveSet_eq_sum_gridSquares (M := M) hLsq
        (fun w₂ => if ∃ p ∈ badSq, w₂ ∈ gridSquare L L_sq p.1 p.2 then F_A w₂ else 0)
      dsimp only at h1; rw [← Finset.sum_filter] at h1; rw [h1, ← hunion_bg, Finset.sum_union hdisj_bg]
      have hgood0 : (∑ p ∈ goodSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
            if ∃ q ∈ badSq, w₂ ∈ gridSquare L L_sq q.1 q.2 then F_A w₂ else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun w₂ hw₂ => ?_
        rcases Finset.mem_filter.mp hw₂ with ⟨hw₂_sq, hw₂_M⟩
        refine ite_eq_right fun ⟨q, hq_bad, hw₂_q⟩ => ?_
        obtain ⟨h1, h2, h3, h4⟩ := primaryPrimitiveSet_coords_le hw₂_M
        obtain ⟨_, _, _, huniq⟩ := mem_gridSquare_unique (L := L) hLsq ⟨h1, h2⟩ ⟨h3, h4⟩
        have hpeq := huniq p.1 p.2 hw₂_sq; have hqeq := huniq q.1 q.2 hw₂_q
        have hpq : p = q := Prod.ext (by omega) (by omega)
        rw [hpq] at hp; exact (Finset.mem_filter.mp hp).2 hq_bad
      rw [hgood0, add_zero]
      exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun w₂ hw₂ =>
        (ite_eq_left ⟨p, hp, (Finset.mem_filter.mp hw₂).1⟩).symm
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun w₂ hw₂ => hFA_bound w₂ (Finset.mem_filter.mp hw₂).1).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hfeq : ((primaryPrimitiveSet M).filter (fun w₂ => ∃ p ∈ badSq, w₂ ∈ gridSquare L L_sq p.1 p.2)).filter
        (fun w₂ => detIm w₁ w₂ ≠ 0) =
        (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ ∃ p ∈ badSq, w₂ ∈ gridSquare L L_sq p.1 p.2) := by
      ext w₂; simp only [Finset.mem_filter]; tauto
    rw [hfeq]
    exact mul_le_mul_of_nonneg_left (regimeA_bad_squares_tau_le hM hLsq hLsq_le hz hw₁) (by positivity)
  -- Part (b): circle `w₂.norm = M`
  have hPartB :
      |∑ p ∈ goodSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)), F_A w₂| ≤
      4 * (Real.log (G₀ : ℝ) + 1) ^ 2 * (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : (∑ p ∈ goodSq, |∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)), F_A w₂|) ≤
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
            if w₂.norm = (M : ℤ) then |F_A w₂| else 0 := by
      refine (Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))
      rw [← Finset.sum_filter]
      have heq : ((gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M)).filter
          (fun w₂ => w₂.norm = (M : ℤ)) =
          (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ w₂.norm = (M : ℤ)) := by
        ext w₂; simp only [Finset.mem_filter]; tauto
      rw [heq]
    refine h1.trans ?_
    rw [← sum_primaryPrimitiveSet_eq_sum_gridSquares hLsq (fun w₂ => if w₂.norm = (M : ℤ) then |F_A w₂| else 0),
      ← Finset.sum_filter]
    refine (Finset.sum_le_sum fun w₂ hw₂ => hFA_bound w₂ (Finset.mem_filter.mp hw₂).1).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hfeq : ((primaryPrimitiveSet M).filter (fun w₂ => w₂.norm = (M : ℤ))).filter (fun w₂ => detIm w₁ w₂ ≠ 0) =
        (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ w₂.norm = (M : ℤ)) := by
      ext w₂; simp only [Finset.mem_filter]; tauto
    rw [hfeq]
    exact mul_le_mul_of_nonneg_left (sum_tau_norm_eq_le hM hw₁) (by positivity)
  -- Part (c): active interior squares `actSq`
  let actSq := goodSq.filter fun p =>
    ∃ w₀ ∈ gridSquare L L_sq p.1 p.2, (M : ℤ) < w₀.norm ∧ w₀.norm ≤ (2 * M : ℤ)
  have hact_sub : actSq ⊆ Finset.range N ×ˢ Finset.range N :=
    fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hact_prop : ∀ p ∈ actSq, ∀ w₂ ∈ gridSquare L L_sq p.1 p.2,
      detIm w₁ w₂ ≠ 0 ∧ (M : ℤ) < w₂.norm ∧ w₂.norm ≤ (2 * M : ℤ) ∧
      (∀ w₃ ∈ gridSquare L L_sq p.1 p.2, normBoxF X z₀ H z w₂ = normBoxF X z₀ H z w₃) := by
    intro p hp w₂ hw₂
    rcases Finset.mem_filter.mp hp with ⟨hp_good, w₀, hw₀_sq, hw₀_gt, hw₀_le⟩
    have hp_not_bad := (Finset.mem_filter.mp hp_good).2
    have hp_box := (Finset.mem_filter.mp hp_good).1
    have hint : isInteriorGridSquare X z₀ H M L L_sq z p.1 p.2 := by
      by_contra hni; exact hp_not_bad (Finset.mem_filter.mpr ⟨hp_box, Or.inl hni⟩)
    have hnc : ¬ ((∃ u ∈ gridSquare L L_sq p.1 p.2, (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ) ≤ 0) ∧
        (∃ u ∈ gridSquare L L_sq p.1 p.2, 0 ≤ (w₁.im : ℝ) * (u.re : ℝ) + (-w₁.re : ℝ) * (u.im : ℝ))) := fun hc =>
      hp_not_bad (Finset.mem_filter.mpr ⟨hp_box, Or.inr hc⟩)
    have hgp := goodSquare_properties hint hnc hw₀_sq hw₀_gt hw₀_le
    obtain ⟨hbox2, hdet2, ⟨hgt2, hle2⟩, _, _⟩ := hgp w₂ hw₂
    exact ⟨hdet2, hgt2, hle2, fun w₃ hw₃ => by unfold normBoxF; rw [hbox2, (hgp w₃ hw₃).1]⟩
  let cSq : ℕ × ℕ → ℝ := fun p =>
    if h : p ∈ actSq then normBoxF X z₀ H z (Classical.choose (Finset.mem_filter.mp h).2) else 0
  have hcSq_eq : ∀ p ∈ actSq, ∀ w₂ ∈ gridSquare L L_sq p.1 p.2, normBoxF X z₀ H z w₂ = cSq p := fun p hp w₂ hw₂ => by
    dsimp only [cSq]; rw [dite_eq_left hp]
    exact (hact_prop p hp w₂ hw₂).2.2.2 _ (Classical.choose_spec (Finset.mem_filter.mp hp).2).1
  have hcSq_le : ∀ p, 0 ≤ cSq p ∧ cSq p ≤ 1 := fun p => by
    dsimp only [cSq]; split_ifs
    · exact ⟨normBoxF_nonneg _ _ _ _ _, normBoxF_le_one hX _ _⟩
    · exact ⟨le_rfl, by norm_num⟩
  let Bset := (oddSqf B_re).filter (fun d_b => d_b ∣ w₁.re.natAbs)
  let Aset : ℕ → Finset ℕ := fun d_b =>
    (oddSqf D_max).filter (fun d_a => Nat.Coprime d_a w₁.re.natAbs ∧ 2 ≤ d_a * d_b)
  let isAllIn : ℕ → ℕ → ℕ → ℕ × ℕ → Prop := fun e d_b d_a p =>
    ∀ w₂ ∈ gridSquare L L_sq p.1 p.2, d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs
  let isCross : ℕ → ℕ → ℕ → ℕ × ℕ → Prop := fun e d_b d_a p =>
    (∃ u ∈ gridSquare L L_sq p.1 p.2, d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ u).natAbs) ∧
    (∃ v ∈ gridSquare L L_sq p.1 p.2, (detIm w₁ v).natAbs < d_a * d_b * 2 ^ e * R_cut)
  -- Expand goodSq into `S_cross + S_mobTail + S_main`
  have hPartC_eq :
      (∑ p ∈ goodSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_A w₂) =
      (∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
        ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
          ∑ p ∈ actSq.filter (isCross e d_b d_a), cSq p *
            ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
              if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                 (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                 (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
                 d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
                (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
              else 0) +
      (∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
        ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
          ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
            ∑ k ∈ Finset.Icc (K_prim + 1) L, (ArithmeticFunction.moebius k : ℝ) *
              ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                   (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0) +
      (∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
        ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
          ∑ p ∈ actSq.filter (isAllIn e d_b d_a), cSq p *
            ∑ k ∈ Finset.Icc 1 K_prim, (ArithmeticFunction.moebius k : ℝ) *
              ∑ w₂ ∈ gridSquare L L_sq p.1 p.2,
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                   (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)
                else 0) := by
    have hgood_eq_act :
        (∑ p ∈ goodSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_A w₂) =
        ∑ p ∈ actSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_A w₂ := by
      have h1 : (∑ p ∈ actSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_A w₂) =
          ∑ p ∈ goodSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm), F_A w₂ := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
        have hemp : (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M ∧ (M : ℤ) < w₂.norm) = ∅ := by
          ext w₂; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
          rintro ⟨hw₂_sq, hw₂_M, hw₂_gt⟩
          exact hnot (Finset.mem_filter.mpr ⟨hp, w₂, hw₂_sq, hw₂_gt, (mem_primaryPrimitiveSet_iff.mp hw₂_M).2.1⟩)
        rw [hemp, Finset.sum_empty]
      rw [← h1]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w₂; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, (hact_prop p hp w₂ h1).2.1⟩⟩
    rw [hgood_eq_act]
    -- Per `(p, w₂)` expansion of `F_A w₂`
    have hper_w2 : ∀ p ∈ actSq, ∀ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
        F_A w₂ =
        ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
          ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            (cSq p * if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
               (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
               d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
              (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ) else 0) := by
      intro p hp w₂ hw₂
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂_sq, hw₂_M⟩
      have hdet := (hact_prop p hp w₂ hw₂_sq).1
      set q := (detIm w₁ w₂).natAbs; set q_odd := q / 2 ^ (q.factorization 2)
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hqo_odd : Odd q_odd := Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q ≠ 0); omega)
      have hc8 : dispC8 w₁ w₂ = if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 then (4 : ℝ) else 0 := by
        unfold dispC8; exact c8_count_primary hpri₁ (mem_primaryPrimitiveSet_iff.mp hw₂_M).2.2.1
      have h2_iff : 2 ^ (q.factorization 2) ≤ E_2 ↔ q.factorization 2 ∈ Finset.range (e_max + 1) := by
        rw [Finset.mem_range]
        exact ⟨fun hle => by have := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hle; omega,
          fun hlt => (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mp (by omega)⟩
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
      have hd_rew := regimeA_divisor_sum_eq_pair_sum (B_re := B_re) hR hw₁ hw₂_M hdet; dsimp only at hd_rew
      have hcut_iff : ∀ d_a d_b : ℕ, d_a * d_b * R_cut ≤ q_odd ↔ d_a * d_b * 2 ^ (q.factorization 2) * R_cut ≤ q := by
        intro d_a d_b
        have hmul : 2 ^ (q.factorization 2) * q_odd = q := Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)
        have h2pos : 0 < 2 ^ (q.factorization 2) := pow_pos (by norm_num) _
        exact ⟨fun h => by calc d_a * d_b * 2 ^ (q.factorization 2) * R_cut = 2 ^ (q.factorization 2) * (d_a * d_b * R_cut) := by ring
            _ ≤ 2 ^ (q.factorization 2) * q_odd := Nat.mul_le_mul_left _ h
            _ = q := hmul,
          fun h => Nat.le_of_mul_le_mul_left (by calc 2 ^ (q.factorization 2) * (d_a * d_b * R_cut) = d_a * d_b * 2 ^ (q.factorization 2) * R_cut := by ring
            _ ≤ q := h
            _ = 2 ^ (q.factorization 2) * q_odd := hmul.symm) h2pos⟩
      dsimp only [F_A]; rw [hcSq_eq p hp w₂ hw₂_sq, hc8, hg_rew, hd_rew]
      by_cases he_ok : 2 ^ (q.factorization 2) ≤ E_2
      · rw [ite_eq_left ⟨hdet, he_ok⟩]; symm
        rw [Finset.sum_eq_single (q.factorization 2)
          (fun e _ hne => Finset.sum_eq_zero fun g _ => by
            rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun d_b _ => Finset.sum_eq_zero fun d_a _ => by
              rw [ite_eq_right (fun h => hne h.2.2.2.1.symm)]; ring)
          (fun hnot => absurd (h2_iff.mp he_ok) hnot)]
        by_cases hc8_ok : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4
        · rw [ite_eq_left hc8_ok, Finset.mul_sum (s := oddSqf G₀), Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases hg_ok : (g : ℤ) ∣ detIm w₁ w₂
          · rw [ite_eq_left hg_ok]; simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d_b _ => Finset.sum_congr rfl fun d_a _ => ?_
            have hci := hcut_iff d_a d_b
            by_cases hcond : (d_b : ℤ) ∣ w₂.re ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧ d_a * d_b * R_cut ≤ q_odd
            · rw [ite_eq_left hcond, ite_eq_left ⟨hc8_ok.1, hc8_ok.2, hcond.1, trivial, hg_ok, hcond.2.1, hci.mp hcond.2.2⟩]; ring
            · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.2.2.1, h.2.2.2.2.2.1, hci.mpr h.2.2.2.2.2.2⟩)]; ring
          · rw [ite_eq_right hg_ok, mul_zero, zero_mul, mul_eq_zero]; right
            exact Finset.sum_eq_zero fun d_b _ => Finset.sum_eq_zero fun d_a _ => by
              rw [ite_eq_right (fun h => hg_ok h.2.2.2.2.1)]; ring
        · rw [ite_eq_right hc8_ok, mul_zero, zero_mul, zero_mul]
          exact Finset.sum_eq_zero fun g _ => by
            rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun d_b _ => Finset.sum_eq_zero fun d_a _ => by
              rw [ite_eq_right (fun h => hc8_ok ⟨h.1, h.2.1⟩)]; ring
      · rw [ite_eq_right (fun h => he_ok h.2)]; symm
        exact Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun g _ => by
          have hne_e : q.factorization 2 ≠ e := fun heq => he_ok (h2_iff.mpr (heq ▸ he))
          rw [mul_eq_zero]; right; exact Finset.sum_eq_zero fun d_b _ => Finset.sum_eq_zero fun d_a _ => by
            rw [ite_eq_right (fun h => hne_e h.2.2.2.1)]; ring
    have hact_expand :
        (∑ p ∈ actSq, ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_A w₂) =
        ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
          ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
            ∑ p ∈ actSq, cSq p * ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
              if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                 (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                 (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
                 d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
                (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ) else 0 := by
      have hcomm : ∀ p ∈ actSq,
          (∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M), F_A w₂) =
          ∑ e ∈ Finset.range (e_max + 1), ∑ g ∈ oddSqf G₀, (4 / (Nat.totient g : ℝ)) *
            ∑ d_b ∈ Bset, ∑ d_a ∈ Aset d_b, (jacobiSym w₁.im d_b : ℝ) * (jacobiSym w₁.re d_a : ℝ) *
              (cSq p * ∑ w₂ ∈ (gridSquare L L_sq p.1 p.2).filter (fun w₂ => w₂ ∈ primaryPrimitiveSet M),
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
                   d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ) else 0) := by
        intro p hp; rw [Finset.sum_congr rfl (hper_w2 p hp), Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        refine Finset.sum_congr rfl fun d_b _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d_a _ => ?_; rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hcomm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun d_b _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d_a _ => ?_; rw [← Finset.mul_sum]
    rw [hact_expand, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_; rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; congr 1
    refine Finset.sum_congr rfl fun d_b _ => ?_; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d_a _ => ?_; rw [← mul_add, ← mul_add]
    congr 1
    have hdisj : Disjoint (actSq.filter (isCross e d_b d_a)) (actSq.filter (isAllIn e d_b d_a)) :=
      Finset.disjoint_filter.mpr (fun p _ ⟨_, ⟨v, hv, hlt⟩⟩ hall => absurd (hall v hv) (not_le.mpr hlt))
    have hsub : actSq.filter (isCross e d_b d_a) ∪ actSq.filter (isAllIn e d_b d_a) ⊆ actSq :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_union hdisj]; congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_act : p ∈ actSq := (Finset.mem_filter.mp hp).1
      have hall : isAllIn e d_b d_a p := (Finset.mem_filter.mp hp).2
      rw [← mul_add]; congr 1
      -- Rewrite `w₂ ∈ primaryPrimitiveSet M` on all-in square via Möbius inversion
      rw [Finset.sum_filter]
      have hpt_mob : ∀ w₂ ∈ gridSquare L L_sq p.1 p.2,
          (if w₂ ∈ primaryPrimitiveSet M then
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
               (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ ∧
               d_a * d_b * 2 ^ e * R_cut ≤ (detIm w₁ w₂).natAbs then
              (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ) else 0 else 0) =
          ∑ k ∈ Finset.Icc 1 (max K_prim L), (ArithmeticFunction.moebius k : ℝ) *
            if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
               (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
               (detIm w₁ w₂).natAbs.factorization 2 = e ∧
               (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
              (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ) else 0 := by
        intro w₂ hw₂
        have hge_cut := hall w₂ hw₂
        simp only [hge_cut, and_true]
        obtain ⟨_, hgtM, hle2M, _⟩ := hact_prop p hp_act w₂ hw₂
        by_cases hbase : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
            (d_b : ℤ) ∣ w₂.re ∧ (detIm w₁ w₂).natAbs.factorization 2 = e ∧
            (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂
        · have hpri2 := isPrimary_of_zmod8_im4 hpri₁ hbase.1 hbase.2.1
          have hmem_iff : w₂ ∈ primaryPrimitiveSet M ↔ Int.gcd w₂.re w₂.im = 1 := by
            rw [mem_primaryPrimitiveSet_iff]; exact ⟨fun h => h.2.2.2, fun h => ⟨hgtM.le, hle2M, hpri2, h⟩⟩
          have hre_ne : w₂.re ≠ 0 := by rcases hpri2 with ⟨h, _, _⟩; omega
          have hgcd_pos : 1 ≤ Int.gcd w₂.re w₂.im := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hre_ne)
          have hre_leL : w₂.re.natAbs ≤ L := Nat.le_sqrt.mpr (by
            have hn : w₂.norm = w₂.re ^ 2 + w₂.im ^ 2 := by unfold Zsqrtd.norm; ring
            have h1 : (w₂.re.natAbs : ℤ) ^ 2 = w₂.re ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
            have : (w₂.re.natAbs : ℤ) * (w₂.re.natAbs : ℤ) ≤ (2 * M : ℤ) := by nlinarith [sq_nonneg w₂.im]
            exact_mod_cast this)
          have hgcd_leL : Int.gcd w₂.re w₂.im ≤ L := (Nat.gcd_le_left _ (Int.natAbs_pos.mpr hre_ne)).trans hre_leL
          have hsub_div : (Int.gcd w₂.re w₂.im).divisors ⊆ Finset.Icc 1 (max K_prim L) := fun k hk =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hk,
              (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hk)).trans (hgcd_leL.trans (le_max_right _ _))⟩
          have hrhs_eq :
              (∑ k ∈ Finset.Icc 1 (max K_prim L), (ArithmeticFunction.moebius k : ℝ) *
                if (w₁.re : ZMod 8) = (w₂.re : ZMod 8) ∧ w₁.im % 4 = w₂.im % 4 ∧
                   (d_b : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.re ∧ (k : ℤ) ∣ w₂.im ∧
                   (detIm w₁ w₂).natAbs.factorization 2 = e ∧
                   (g : ℤ) ∣ detIm w₁ w₂ ∧ (d_a : ℤ) ∣ detIm w₁ w₂ then
                  (jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ) else 0) =
              (∑ k ∈ (Int.gcd w₂.re w₂.im).divisors, (ArithmeticFunction.moebius k : ℝ)) *
                ((jacobiSym w₂.im d_b : ℝ) * (jacobiSym w₂.re d_a : ℝ)) := by
            rw [Finset.sum_mul, ← Finset.sum_subset hsub_div]
            · refine Finset.sum_congr rfl fun k hk => ?_
              have hkd := Nat.dvd_of_mem_divisors hk
              rw [ite_eq_left ⟨hbase.1, hbase.2.1, hbase.2.2.1,
                Int.natCast_dvd.mpr (dvd_trans hkd (Nat.gcd_dvd_left _ _)),
                Int.natCast_dvd.mpr (dvd_trans hkd (Nat.gcd_dvd_right _ _)),
                hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2⟩]
            · intro k _ hnot
              rw [ite_eq_right (fun h => hnot (Nat.mem_divisors.mpr
                ⟨Nat.dvd_gcd (Int.natCast_dvd.mp h.2.2.2.1) (Int.natCast_dvd.mp h.2.2.2.2.1), by omega⟩)), mul_zero]
          rw [hrhs_eq, sum_moebius_divisors_eq_ite_real hgcd_pos, ite_eq_left hbase]
          by_cases hp2 : Int.gcd w₂.re w₂.im = 1
          · rw [ite_eq_left (hmem_iff.mpr hp2), ite_eq_left hp2, one_mul]
          · rw [ite_eq_right (fun h => hp2 (hmem_iff.mp h)), ite_eq_right hp2, zero_mul]
        · rw [ite_eq_right hbase, ite_self]; symm
          exact Finset.sum_eq_zero fun k _ => by
            rw [ite_eq_right (fun h => hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩), mul_zero]
      rw [Finset.sum_congr rfl hpt_mob, Finset.sum_comm]
      have hsplit_k : Finset.Icc 1 (max K_prim L) = Finset.Icc (K_prim + 1) L ∪ Finset.Icc 1 K_prim := by
        ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj_k : Disjoint (Finset.Icc (K_prim + 1) L) (Finset.Icc 1 K_prim) :=
        Finset.disjoint_left.mpr (fun k h1 h2 => by
          have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega)
      rw [hsplit_k, Finset.sum_union hdisj_k]
      simp_rw [← Finset.mul_sum]
    · intro p hp hnot
      have hall_out : ∀ w₂ ∈ gridSquare L L_sq p.1 p.2, (detIm w₁ w₂).natAbs < d_a * d_b * 2 ^ e * R_cut := by
        intro w₂ hw₂; by_contra hge; push Not at hge
        by_cases hall : isAllIn e d_b d_a p
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hall⟩))
        · unfold isAllIn at hall; push Not at hall
          exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, ⟨w₂, hw₂, hge⟩, hall⟩))
      rw [mul_eq_zero]; right
      exact Finset.sum_eq_zero fun w₂ hw₂ =>
        ite_eq_right (fun h => absurd h.2.2.2.2.2.2 (not_le.mpr (hall_out w₂ (Finset.mem_filter.mp hw₂).1)))
  -- Final assembly of the 5 bounds!
  rw [hPartC_eq]
  have hS_cross := regimeA_S_cross_le hM hG₀ hR hLsq hw₁ actSq hact_sub cSq hcSq_le (E_2 := E_2) (B_re := B_re)
  have hS_mob := regimeA_S_mobTail_le hM hG₀ hLsq hK hw₁ actSq
    (fun p hp w₂ hw₂ => ⟨(hact_prop p hp w₂ hw₂).1, (hact_prop p hp w₂ hw₂).2.2.1⟩)
    cSq hcSq_le (E_2 := E_2) (B_re := B_re) (R_cut := R_cut)
  have hS_main := regimeA_S_main_le hG₀ hBre hK hpri₁ actSq hact_sub
    (fun p hp w₂ hw₂ => (hact_prop p hp w₂ hw₂).1) cSq hcSq_le (M := M) (E_2 := E_2) (R_cut := R_cut)
  dsimp only at hS_cross hS_mob hS_main
  have htri : ∀ a b c d e : ℝ, |a + b + (c + d + e)| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
    linarith [abs_add_le (a + b) (c + d + e), abs_add_le a b, abs_add_le (c + d) e, abs_add_le c d]
  exact (htri _ _ _ _ _).trans (by linarith [hPartA, hPartB, hS_cross, hS_mob, hS_main])

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
