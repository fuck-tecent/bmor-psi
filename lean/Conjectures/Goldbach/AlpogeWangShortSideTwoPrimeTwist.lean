import Mathlib
import Conjectures.Goldbach.AlpogeWangShortSideDivisorStripping
import Conjectures.Goldbach.AlpogeWangShortSideProductSeparator
import Conjectures.Goldbach.AlpogeWangShortSidePrimeTwistGrh

/-!
# GRH twist bound for a two-prime short side after divisor and unit masks

Matches the two-prime short-side estimate in Section 4 of Yafu Wang's preprint:
strips `gcd(d, e)` via `AlpogeWangShortSideDivisorStripping`, handles the fixed-pair
and one-free-prime cases directly, and splits the two-free-prime case into dyadic boxes
with `AlpogeWangShortSideProductSeparator` and `AlpogeWangShortSidePrimeTwistGrh`.
-/

namespace AlpogeWangTwoPrimeTwist

open Finset MeasureTheory Set
open scoped BigOperators

noncomputable section

private def phase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_phase (t : ℝ) (n : ℕ) : ‖phase t n‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma phase_mul (t : ℝ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    phase t (a * b) = phase t a * phase t b := by
  unfold phase
  rw [← Complex.exp_add, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha.ne') (by exact_mod_cast hb.ne')]
  congr 1
  push_cast
  ring

private lemma phase_shift (t s : ℝ) (n : ℕ) :
    Complex.exp (((s * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) * phase t n =
      phase (t - s) n := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_dirichlet_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q)‖ ≤ 1 := by
  by_cases h : IsUnit (n : ZMod q)
  · obtain ⟨u, hu⟩ := h
    rw [← hu]
    have hpow : (χ (u : ZMod q)) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
      rw [← map_pow]
      have hu1 : u ^ Fintype.card (ZMod q)ˣ = 1 := pow_card_eq_one
      rw [← Units.val_pow_eq_pow_val, hu1, Units.val_one, map_one]
    have hn : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have h1 : (1 : ℝ) < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
      one_lt_pow₀ hgt hpos.ne'
    linarith
  · rw [MulChar.map_nonunit χ h, norm_zero]
    norm_num

/-! ### Step 1: Elementary arithmetic and logarithm helpers -/

private lemma ceil_div_le_iff {A d n : ℕ} (hd : 0 < d) (hA : 0 < A) :
    (A + d - 1) / d ≤ n ↔ A ≤ d * n := by
  constructor
  · intro h
    have h1 : A + d - 1 < d * ((A + d - 1) / d + 1) := by
      have hrem := Nat.lt_div_mul_add (a := A + d - 1) hd
      have hmul : d * ((A + d - 1) / d + 1) = (A + d - 1) / d * d + d := by ring
      omega
    have h2 : d * ((A + d - 1) / d + 1) ≤ d * (n + 1) :=
      Nat.mul_le_mul_left d (Nat.add_le_add_right h 1)
    have h3 : d * (n + 1) = d * n + d := by ring
    omega
  · intro h
    have h1 : A + d - 1 ≤ d * n + (d - 1) := by omega
    have h2 : (A + d - 1) / d ≤ (d * n + (d - 1)) / d := Nat.div_le_div_right h1
    have h3 : (d * n + (d - 1)) / d = n := by
      rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), add_zero]
    omega

private lemma geom_sqrt2_sum_le (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k ≤ 4 * (Real.sqrt 2) ^ K := by
  induction K with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsq2 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
      have h1 : (16 : ℝ) ≤ 18 := by norm_num
      have h2 : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hpow_nn : 0 ≤ (Real.sqrt 2) ^ m := pow_nonneg (Real.sqrt_nonneg 2) m
    have hstep : 4 * (Real.sqrt 2) ^ m + (Real.sqrt 2) ^ (m + 1) ≤ 4 * (Real.sqrt 2) ^ (m + 1) := by
      rw [pow_succ]
      nlinarith
    linarith

private lemma log_cube_le_rpow {ν : ℝ} (hν : 0 < ν) {X : ℕ} (hX : 2 ≤ X) :
    (Real.log (2 * (X : ℝ))) ^ 3 ≤
      (27 / (8 * (ν / 4) ^ 3)) * (2 : ℝ) ^ (ν / 2) * (X : ℝ) ^ (ν / 2) := by
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  let δ : ℝ := ν / 6
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have h2X : 0 < 2 * (X : ℝ) := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2X δ)
  rw [Real.log_rpow h2X] at h1
  have hlog_le : Real.log (2 * (X : ℝ)) ≤ (2 * (X : ℝ)) ^ δ / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have hlog_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
  have hcube := pow_le_pow_left₀ hlog_nn hlog_le 3
  have hrpow3 : ((2 * (X : ℝ)) ^ δ / δ) ^ 3 =
      (1 / δ ^ 3) * (2 : ℝ) ^ (ν / 2) * (X : ℝ) ^ (ν / 2) := by
    rw [div_pow, ← Real.rpow_natCast ((2 * (X : ℝ)) ^ δ) 3, ← Real.rpow_mul h2X.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hXpos.le]
    have h3δ : δ * ((3 : ℕ) : ℝ) = ν / 2 := by dsimp [δ]; ring
    rw [h3δ]
    ring
  have hcoef : (1 : ℝ) / δ ^ 3 = 27 / (8 * (ν / 4) ^ 3) := by
    dsimp [δ]; field_simp; ring
  rw [hrpow3, hcoef] at hcube
  exact hcube

private lemma natLog2_add_one_le {U X : ℕ} (hX : 2 ≤ X) (hU : U ≤ 4 * X) :
    ((Nat.log 2 U + 1 : ℕ) : ℝ) ≤ 5 * Real.log (2 * (X : ℝ)) := by
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (1 : ℝ) < Real.log 4 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h1
    have h3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hlog4 : (1 : ℝ) < Real.log (2 * (X : ℝ)) := by
    have h1 : (4 : ℝ) ≤ 2 * (X : ℝ) := by linarith
    have h2 : Real.log 4 ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by norm_num) h1
    have h3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
    linarith
  by_cases hU0 : U = 0
  · subst hU0
    simp only [Nat.log_zero_right, zero_add, Nat.cast_one]
    linarith
  · have hpow : 2 ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 hU0
    have hle : (2 : ℝ) ^ Nat.log 2 U ≤ 4 * (X : ℝ) := by exact_mod_cast hpow.trans hU
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hlog
    have h4X : Real.log (4 * (X : ℝ)) = Real.log 2 + Real.log (2 * (X : ℝ)) := by
      rw [show 4 * (X : ℝ) = 2 * (2 * (X : ℝ)) by ring, Real.log_mul (by norm_num) (by linarith)]
    rw [h4X] at hlog
    have hK_le : (Nat.log 2 U : ℝ) ≤ 1 + 2 * Real.log (2 * (X : ℝ)) := by
      have hdiv := (le_div_iff₀ (by linarith : 0 < Real.log 2)).mpr (by linarith : (Nat.log 2 U : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log (2 * (X : ℝ)))
      have h1 : (Real.log 2 + Real.log (2 * (X : ℝ))) / Real.log 2 = 1 + Real.log (2 * (X : ℝ)) / Real.log 2 := by
        rw [add_div, div_self (by linarith)]
      have h2 : Real.log (2 * (X : ℝ)) / Real.log 2 ≤ 2 * Real.log (2 * (X : ℝ)) := by
        rw [div_le_iff₀ (by linarith : 0 < Real.log 2)]
        nlinarith
      linarith
    push_cast
    linarith

/-! ### Step 2: Dyadic partition of a prime interval and GRH twist bound -/

private lemma dyadic_filter_partition (lo hi : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP0 : ¬P 0) (K : ℕ) (hK : hi < 2 ^ (K + 1)) :
    (Finset.Icc lo hi).filter P =
      (Finset.range (K + 1)).biUnion
        (fun k => (Finset.Icc (max lo (2 ^ k)) (min hi (2 ^ (k + 1) - 1))).filter P) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range,
    max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    have hp0 : p ≠ 0 := fun h => hP0 (h ▸ hp)
    let k : ℕ := Nat.log 2 p
    have hk_le : 2 ^ k ≤ p := Nat.pow_log_le_self 2 hp0
    have hk_lt : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hk_range : k < K + 1 := by
      by_contra hge
      push Not at hge
      have h1 : 2 ^ (K + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
      omega
    exact ⟨k, hk_range, ⟨⟨hlo, hk_le⟩, ⟨hhi, by omega⟩⟩, hp⟩
  · rintro ⟨k, _, ⟨⟨hlo, _⟩, ⟨hhi, _⟩⟩, hp⟩
    exact ⟨⟨hlo, hhi⟩, hp⟩

private lemma sqrt_two_pow (k : ℕ) : Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private lemma dyadic_blocks_disjoint (lo hi K : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ)
      (fun k => (Finset.Icc (max lo (2 ^ k)) (min hi (2 ^ (k + 1) - 1))).filter P) := by
  intro j _ k _ hjk
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hpj hpk
  simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff] at hpj hpk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have h1 : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
    have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow (j + 1) 2 (by norm_num)
    omega
  · have h1 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hgt
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by norm_num)
    omega

private lemma dyadic_prime_sum_bound
    {C_pt η : ℝ} (hCpt : 0 < C_pt)
    (hprime_grh :
      ∀ (X q v lo hi : ℕ) [NeZero q] (Y t : ℝ) (χ : DirichletCharacter ℂ q),
        2 ≤ X → 1 ≤ v → v ≤ 2 * X → q ≤ X → χ ≠ 1 →
        1 / 2 ≤ Y → Y ≤ 16 * (X : ℝ) → Y ≤ (lo : ℝ) → (hi : ℝ) ≤ 2 * Y →
        |t| ≤ 2 * (X : ℝ) ^ 4 →
        ‖∑ p ∈ (Finset.Icc lo hi).filter (fun p => p.Prime ∧ p.Coprime v),
          χ (p : ZMod q) * phase t p‖ ≤ C_pt * Real.sqrt Y * (X : ℝ) ^ η)
    {X q v lo hi : ℕ} [NeZero q] {t : ℝ} {χ : DirichletCharacter ℂ q}
    (hX : 2 ≤ X) (hv1 : 1 ≤ v) (hvX : v ≤ 2 * X) (hqX : q ≤ X) (hχ : χ ≠ 1)
    (hhi : hi ≤ 16 * X) (ht : |t| ≤ 2 * (X : ℝ) ^ 4) :
    ‖∑ p ∈ (Finset.Icc lo hi).filter (fun p => p.Prime ∧ p.Coprime v),
        χ (p : ZMod q) * phase t p‖ ≤
      (4 * C_pt) * Real.sqrt (max (hi : ℝ) 1) * (X : ℝ) ^ η := by
  by_cases hhi0 : hi = 0
  · subst hhi0
    have hemp : (Finset.Icc lo 0).filter (fun p => p.Prime ∧ p.Coprime v) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h2⟩, hpr, _⟩
      have := hpr.two_le; omega
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · let K : ℕ := Nat.log 2 hi
    have hK_lt : hi < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) hi
    have hK_le : 2 ^ K ≤ hi := Nat.pow_log_le_self 2 hhi0
    have hpart := dyadic_filter_partition lo hi (fun p => p.Prime ∧ p.Coprime v)
      (fun h => Nat.not_prime_zero h.1) K hK_lt
    have hdisj := dyadic_blocks_disjoint lo hi K (fun p => p.Prime ∧ p.Coprime v)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hblock : ∀ k ∈ Finset.range (K + 1),
        ‖∑ p ∈ (Finset.Icc (max lo (2 ^ k)) (min hi (2 ^ (k + 1) - 1))).filter
            (fun p => p.Prime ∧ p.Coprime v),
          χ (p : ZMod q) * phase t p‖ ≤ C_pt * (Real.sqrt 2) ^ k * (X : ℝ) ^ η := by
      intro k hk
      have hkK : k ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have h2k_le_hi : 2 ^ k ≤ hi := (Nat.pow_le_pow_right (by norm_num) hkK).trans hK_le
      have hY1 : (1 / 2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hYX : ((2 ^ k : ℕ) : ℝ) ≤ 16 * (X : ℝ) := by exact_mod_cast h2k_le_hi.trans hhi
      have hlo' : ((2 ^ k : ℕ) : ℝ) ≤ ((max lo (2 ^ k) : ℕ) : ℝ) := by exact_mod_cast le_max_right lo (2 ^ k)
      have hhi' : ((min hi (2 ^ (k + 1) - 1) : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
        have h1 : min hi (2 ^ (k + 1) - 1) ≤ 2 * 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
          omega
        exact_mod_cast h1
      have hbd := hprime_grh X q v (max lo (2 ^ k)) (min hi (2 ^ (k + 1) - 1))
        ((2 ^ k : ℕ) : ℝ) t χ hX hv1 hvX hqX hχ hY1 hYX hlo' hhi' ht
      have hsq : Real.sqrt ((2 ^ k : ℕ) : ℝ) = (Real.sqrt 2) ^ k := by
        rw [Nat.cast_pow, Nat.cast_ofNat, sqrt_two_pow]
      rwa [hsq] at hbd
    have hsqrtK : (Real.sqrt 2) ^ K ≤ Real.sqrt (max (hi : ℝ) 1) := by
      rw [← sqrt_two_pow]
      apply Real.sqrt_le_sqrt
      exact le_trans (by exact_mod_cast hK_le) (le_max_left (hi : ℝ) 1)
    have hXnn : 0 ≤ (X : ℝ) ^ η := Real.rpow_nonneg (Nat.cast_nonneg X) η
    calc
      ‖∑ k ∈ Finset.range (K + 1),
          ∑ p ∈ (Finset.Icc (max lo (2 ^ k)) (min hi (2 ^ (k + 1) - 1))).filter
              (fun p => p.Prime ∧ p.Coprime v),
            χ (p : ZMod q) * phase t p‖
          ≤ ∑ k ∈ Finset.range (K + 1),
              ‖∑ p ∈ (Finset.Icc (max lo (2 ^ k)) (min hi (2 ^ (k + 1) - 1))).filter
                  (fun p => p.Prime ∧ p.Coprime v),
                χ (p : ZMod q) * phase t p‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (K + 1), C_pt * (Real.sqrt 2) ^ k * (X : ℝ) ^ η :=
        Finset.sum_le_sum hblock
      _ = (C_pt * (X : ℝ) ^ η) * ∑ k ∈ Finset.range (K + 1), (Real.sqrt 2) ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _; ring
      _ ≤ (C_pt * (X : ℝ) ^ η) * (4 * (Real.sqrt 2) ^ K) :=
        mul_le_mul_of_nonneg_left (geom_sqrt2_sum_le K) (by positivity)
      _ ≤ (C_pt * (X : ℝ) ^ η) * (4 * Real.sqrt (max (hi : ℝ) 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtK (by norm_num)) (by positivity)
      _ = (4 * C_pt) * Real.sqrt (max (hi : ℝ) 1) * (X : ℝ) ^ η := by ring

/-! ### Step 3: Prime-pair classification for `d₀ ∣ p₁ * p₂` -/

private lemma card_prime_pairs_mul_eq (d₀ : ℕ) (_hd₀ : 0 < d₀) :
    ((Finset.Icc 1 d₀).product (Finset.Icc 1 d₀) |>.filter
      (fun p => p.1.Prime ∧ p.2.Prime ∧ p.1 * p.2 = d₀)).card ≤ 2 := by
  let r : ℕ := d₀.minFac
  let s : ℕ := d₀ / r
  have hsub : ((Finset.Icc 1 d₀).product (Finset.Icc 1 d₀) |>.filter
      (fun p => p.1.Prime ∧ p.2.Prime ∧ p.1 * p.2 = d₀)) ⊆ ({(r, s), (s, r)} : Finset (ℕ × ℕ)) := by
    intro p hp
    simp only [Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨_, hp1, hp2, hmul⟩ := hp
    have hd1 : d₀ ≠ 1 := by
      have := hp1.two_le; have := hp2.two_le
      nlinarith
    have hr_prime : r.Prime := Nat.minFac_prime hd1
    have hr_dvd : r ∣ p.1 * p.2 := hmul ▸ Nat.minFac_dvd d₀
    rcases hr_prime.dvd_mul.mp hr_dvd with h1 | h2
    · have hpr : p.1 = r := ((Nat.prime_dvd_prime_iff_eq hr_prime hp1).mp h1).symm
      have hps : p.2 = s := by
        dsimp only [s]
        rw [← hmul, hpr, Nat.mul_div_cancel_left _ hr_prime.pos]
      have hpeq : p = (r, s) := Prod.ext hpr hps
      simp [hpeq]
    · have hpr : p.2 = r := ((Nat.prime_dvd_prime_iff_eq hr_prime hp2).mp h2).symm
      have hps : p.1 = s := by
        dsimp only [s]
        rw [← hmul, hpr, Nat.mul_div_cancel _ hr_prime.pos]
      have hpeq : p = (s, r) := Prod.ext hps hpr
      simp [hpeq]
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

private lemma dvd_prime_mul_eq_of_not_one_not_prime {d₀ p₁ p₂ : ℕ}
    (hd1 : d₀ ≠ 1) (hdnp : ¬d₀.Prime) (hp1 : p₁.Prime) (hp2 : p₂.Prime)
    (hdvd : d₀ ∣ p₁ * p₂) : d₀ = p₁ * p₂ := by
  have hd0 : 0 < d₀ := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos hp1.pos hp2.pos)
  let r : ℕ := d₀.minFac
  have hr : r.Prime := Nat.minFac_prime hd1
  have hrd : r ∣ d₀ := Nat.minFac_dvd d₀
  have hrd' : r ∣ d₀ := hrd
  obtain ⟨m, hm⟩ := hrd'
  have hm_ne1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm; exact hdnp (hm ▸ hr)
  rcases hr.dvd_mul.mp (dvd_trans hrd hdvd) with h1 | h2
  · have hr1 : r = p₁ := (Nat.prime_dvd_prime_iff_eq hr hp1).mp h1
    rw [hr1] at hm
    have hm_dvd : m ∣ p₂ := (Nat.mul_dvd_mul_iff_left hp1.pos).mp (hm ▸ hdvd)
    have hm2 : m = p₂ := (Nat.dvd_prime hp2).mp hm_dvd |>.resolve_left hm_ne1
    rw [hm, hm2]
  · have hr2 : r = p₂ := (Nat.prime_dvd_prime_iff_eq hr hp2).mp h2
    rw [hr2] at hm
    have hm_dvd : m ∣ p₁ := by
      have : p₂ * m ∣ p₂ * p₁ := by rw [mul_comm p₂ p₁]; exact hm ▸ hdvd
      exact (Nat.mul_dvd_mul_iff_left hp2.pos).mp this
    have hm1 : m = p₁ := (Nat.dvd_prime hp1).mp hm_dvd |>.resolve_left hm_ne1
    rw [hm, hm1, mul_comm]

/-! ### Step 4: Two-free-prime case on a single dyadic box via `ProductSeparator` -/

private lemma integrable_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ x : ℝ, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) :=
      integrable_finset_sum_aux s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma continuous_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integrable_mul_phase_sep {A : ℝ → ℂ} (hA : Integrable A) (c : ℂ) (m : ℕ) :
    Integrable (fun s : ℝ =>
      A s * Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c) := by
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => A s * Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c) volume := by
    have hcont : Continuous (fun s : ℝ =>
        Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c) := by fun_prop
    have heq : (fun s : ℝ => A s * Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c) =
        (fun s : ℝ => A s * (Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I) * c)) := by
      funext s; ring
    rw [heq]
    exact hA.aestronglyMeasurable.mul hcont.aestronglyMeasurable
  refine (hA.norm.const_mul ‖c‖).mono' hmeas ?_
  filter_upwards with s
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, mul_comm]

private lemma dyadic_box_two_prime_bound
    {C_pt C_sep η : ℝ} (hCpt : 0 < C_pt) (hCsep : 0 < C_sep) (hη : 0 < η)
    (hprime_grh :
      ∀ (X q v lo hi : ℕ) [NeZero q] (Y t : ℝ) (χ : DirichletCharacter ℂ q),
        2 ≤ X → 1 ≤ v → v ≤ 2 * X → q ≤ X → χ ≠ 1 →
        1 / 2 ≤ Y → Y ≤ 16 * (X : ℝ) → Y ≤ (lo : ℝ) → (hi : ℝ) ≤ 2 * Y →
        |t| ≤ 2 * (X : ℝ) ^ 4 →
        ‖∑ p ∈ (Finset.Icc lo hi).filter (fun p => p.Prime ∧ p.Coprime v),
          χ (p : ZMod q) * phase t p‖ ≤ C_pt * Real.sqrt Y * (X : ℝ) ^ η)
    {X v q L_m U_m l₁ u₁ l₂ u₂ j k : ℕ} [NeZero q]
    {Y t : ℝ} {χ : DirichletCharacter ℂ q} {A : ℝ → ℂ}
    (hX : 2 ≤ X) (hv1 : 1 ≤ v) (hvX : v ≤ 2 * X) (hqX : q ≤ X) (hχ : χ ≠ 1)
    (hY1 : 1 / 2 ≤ Y) (hYX : Y ≤ 2 * (X : ℝ)) (ht : |t| ≤ (X : ℝ) ^ 4)
    (hUm : (U_m : ℝ) ≤ 2 * Y)
    (hjk : 2 ^ (j + k) ≤ U_m)
    (hA_int : Integrable A)
    (hA_supp : Function.support A ⊆ Set.Icc (-(X : ℝ) ^ 3) ((X : ℝ) ^ 3))
    (hA_mass : (∫ s : ℝ, ‖A s‖) ≤ C_sep * Real.log (2 * (X : ℝ)))
    (hA_err : ∀ m : ℕ, 1 ≤ m → m ≤ 16 * X →
      ‖(∫ s : ℝ, A s * Complex.exp (((s * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I)) -
        (if L_m ≤ m ∧ m ≤ U_m then (1 : ℂ) else 0)‖ ≤ C_sep / (X : ℝ) ^ 2) :
    let B₁ := (Finset.Icc (max l₁ (2 ^ j)) (min u₁ (2 ^ (j + 1) - 1))).filter
      (fun p => p.Prime ∧ p.Coprime v)
    let B₂ := (Finset.Icc (max l₂ (2 ^ k)) (min u₂ (2 ^ (k + 1) - 1))).filter
      (fun p => p.Prime ∧ p.Coprime v)
    ‖∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
        (if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) *
          (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))‖ ≤
      (2 * C_sep * C_pt ^ 2 * Real.log (2 * (X : ℝ)) + 4 * C_sep) *
        Real.sqrt Y * (X : ℝ) ^ (2 * η) := by
  intro B₁ B₂
  have hXr : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have hYpos : (0 : ℝ) < Y := by linarith
  have hUm_X : U_m ≤ 4 * X := by
    have : (U_m : ℝ) ≤ 4 * (X : ℝ) := by linarith
    exact_mod_cast this
  have h2j_le : 2 ^ j ≤ U_m := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right j k)) hjk
  have h2k_le : 2 ^ k ≤ U_m := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left k j)) hjk
  have hprod_range : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂, 1 ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ 16 * X := by
    intro p₁ hp₁ p₂ hp₂
    simp only [B₁, B₂, Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff] at hp₁ hp₂
    constructor
    · exact Nat.mul_pos hp₁.2.1.pos hp₂.2.1.pos
    · have h1 : p₁ ≤ 2 ^ (j + 1) := le_trans hp₁.1.2.2 (Nat.sub_le _ 1)
      have h2 : p₂ ≤ 2 ^ (k + 1) := le_trans hp₂.1.2.2 (Nat.sub_le _ 1)
      have hmul : p₁ * p₂ ≤ 4 * 2 ^ (j + k) := by
        calc
          p₁ * p₂ ≤ 2 ^ (j + 1) * 2 ^ (k + 1) := Nat.mul_le_mul h1 h2
          _ = 4 * 2 ^ (j + k) := by rw [pow_succ, pow_succ, pow_add]; ring
      omega
  let S_ind : ℂ := ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
    (if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) *
      (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))
  let S_int : ℂ := ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
    (∫ s : ℝ, A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) *
      (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))
  have hdiff_bound : ‖S_ind - S_int‖ ≤ 4 * C_sep * Real.sqrt Y * (X : ℝ) ^ (2 * η) := by
    have hsub : S_ind - S_int = ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
        ((if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) -
          (∫ s : ℝ, A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))) *
          (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂)) := by
      dsimp only [S_ind, S_int]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p₁ _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p₂ _
      ring
    rw [hsub]
    have hcard1 : B₁.card ≤ 2 ^ j := by
      have hsub1 : B₁ ⊆ Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1) := by
        intro p hp
        simp only [B₁, Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff] at hp ⊢
        exact ⟨hp.1.1.2, hp.1.2.2⟩
      have hc : (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).card = 2 ^ j := by
        rw [Nat.card_Icc]
        have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
        omega
      exact (Finset.card_le_card hsub1).trans_eq hc
    have hcard2 : B₂.card ≤ 2 ^ k := by
      have hsub2 : B₂ ⊆ Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1) := by
        intro p hp
        simp only [B₂, Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff] at hp ⊢
        exact ⟨hp.1.1.2, hp.1.2.2⟩
      have hc : (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).card = 2 ^ k := by
        rw [Nat.card_Icc]
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
        omega
      exact (Finset.card_le_card hsub2).trans_eq hc
    have hterm_le : ∀ p₁ ∈ B₁, ∀ p₂ ∈ B₂,
        ‖((if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) -
          (∫ s : ℝ, A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))) *
          (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))‖ ≤ C_sep / (X : ℝ) ^ 2 := by
      intro p₁ hp₁ p₂ hp₂
      obtain ⟨h1, h16⟩ := hprod_range p₁ hp₁ p₂ hp₂
      have he := hA_err (p₁ * p₂) h1 h16
      rw [norm_sub_rev] at he
      rw [norm_mul, norm_mul, norm_phase, mul_one]
      have hχ1 := norm_dirichlet_le_one χ (p₁ * p₂)
      calc
        _ ≤ (C_sep / (X : ℝ) ^ 2) * 1 := mul_le_mul he hχ1 (norm_nonneg _) (by positivity)
        _ = C_sep / (X : ℝ) ^ 2 := mul_one _
    have hsum_le :
        ‖∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
            ((if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) -
              (∫ s : ℝ, A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))) *
              (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))‖ ≤
          (B₁.card : ℝ) * (B₂.card : ℝ) * (C_sep / (X : ℝ) ^ 2) := by
      calc
        _ ≤ ∑ p₁ ∈ B₁, ‖∑ p₂ ∈ B₂,
              ((if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) -
                (∫ s : ℝ, A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))) *
                (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))‖ := norm_sum_le _ _
        _ ≤ ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂, (C_sep / (X : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p₁ hp₁
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p₂ hp₂ => hterm_le p₁ hp₁ p₂ hp₂)
        _ = (B₁.card : ℝ) * (B₂.card : ℝ) * (C_sep / (X : ℝ) ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
    have hcards : (B₁.card : ℝ) * (B₂.card : ℝ) ≤ 2 * Y := by
      have h1 : B₁.card * B₂.card ≤ U_m := by
        calc
          B₁.card * B₂.card ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul hcard1 hcard2
          _ = 2 ^ (j + k) := (pow_add 2 j k).symm
          _ ≤ U_m := hjk
      exact le_trans (by exact_mod_cast h1) hUm
    have h2Y_le : 2 * Y / (X : ℝ) ^ 2 ≤ 4 * Real.sqrt Y := by
      have h2X2 : 2 * Y ≤ 2 * (X : ℝ) ^ 2 := by nlinarith
      have h1 : 2 * Y / (X : ℝ) ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (sq_pos_of_pos hXpos)]; linarith
      have hsq : 1 ≤ 2 * Real.sqrt Y := by
        have : (1 / 2 : ℝ) ^ 2 ≤ Y := by nlinarith
        have h2 := Real.sqrt_le_sqrt this
        rw [Real.sqrt_sq (by norm_num)] at h2
        linarith
      linarith
    have hX2η : (1 : ℝ) ≤ (X : ℝ) ^ (2 * η) :=
      Real.one_le_rpow (by linarith) (by linarith)
    have h1 : (B₁.card : ℝ) * (B₂.card : ℝ) * (C_sep / (X : ℝ) ^ 2) ≤ 4 * C_sep * Real.sqrt Y := by
      calc
        _ ≤ (2 * Y) * (C_sep / (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hcards (by positivity)
        _ = C_sep * (2 * Y / (X : ℝ) ^ 2) := by ring
        _ ≤ C_sep * (4 * Real.sqrt Y) := mul_le_mul_of_nonneg_left h2Y_le hCsep.le
        _ = 4 * C_sep * Real.sqrt Y := by ring
    exact hsum_le.trans (h1.trans (le_mul_of_one_le_right (by positivity) hX2η))
  have hint_eq : S_int = ∫ s : ℝ, A s *
      (∑ p₁ ∈ B₁, χ (p₁ : ZMod q) * phase (t - s) p₁) *
      (∑ p₂ ∈ B₂, χ (p₂ : ZMod q) * phase (t - s) p₂) := by
    have hstep1 : S_int = ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
        ∫ s : ℝ, A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂)) := by
      dsimp only [S_int]
      apply Finset.sum_congr rfl
      intro p₁ _
      apply Finset.sum_congr rfl
      intro p₂ _
      rw [← integral_mul_const]
    rw [hstep1]
    have hswap1 :
        ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          ∫ s : ℝ, A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂)) =
        ∫ s : ℝ, ∑ p₁ ∈ B₁, ∑ p₂ ∈ B₂,
          A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂)) := by
      symm
      rw [integral_finset_sum_aux]
      · apply Finset.sum_congr rfl
        intro p₁ _
        rw [integral_finset_sum_aux]
        intro p₂ _
        exact integrable_mul_phase_sep hA_int _ _
      · intro p₁ _
        apply integrable_finset_sum_aux
        intro p₂ _
        exact integrable_mul_phase_sep hA_int _ _
    rw [hswap1]
    apply integral_congr_ae
    filter_upwards with s
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p₂ hp₂
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p₁ hp₁
    have hp1pos : 0 < p₁ := (Finset.mem_filter.mp hp₁).2.1.pos
    have hp2pos : 0 < p₂ := (Finset.mem_filter.mp hp₂).2.1.pos
    have hmul_c : χ ((p₁ * p₂ : ℕ) : ZMod q) = χ (p₁ : ZMod q) * χ (p₂ : ZMod q) := by
      rw [Nat.cast_mul, map_mul]
    have hph : Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
        phase t (p₁ * p₂) = phase (t - s) p₁ * phase (t - s) p₂ := by
      rw [phase_shift, phase_mul (t - s) hp1pos hp2pos]
    calc
      A s * Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))
          = A s * χ ((p₁ * p₂ : ℕ) : ZMod q) *
              (Complex.exp (((s * Real.log ((p₁ * p₂ : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
                phase t (p₁ * p₂)) := by ring
      _ = A s * (χ (p₁ : ZMod q) * χ (p₂ : ZMod q)) * (phase (t - s) p₁ * phase (t - s) p₂) := by
          rw [hmul_c, hph]
      _ = A s * (χ (p₁ : ZMod q) * phase (t - s) p₁) * (χ (p₂ : ZMod q) * phase (t - s) p₂) := by
          ring
  have hint_bound : ‖S_int‖ ≤
      2 * C_sep * C_pt ^ 2 * Real.log (2 * (X : ℝ)) * Real.sqrt Y * (X : ℝ) ^ (2 * η) := by
    rw [hint_eq]
    have hpw : ∀ s : ℝ,
        ‖A s * (∑ p₁ ∈ B₁, χ (p₁ : ZMod q) * phase (t - s) p₁) *
          (∑ p₂ ∈ B₂, χ (p₂ : ZMod q) * phase (t - s) p₂)‖ ≤
        ‖A s‖ * (2 * C_pt ^ 2 * Real.sqrt Y * (X : ℝ) ^ (2 * η)) := by
      intro s
      by_cases hs : A s = 0
      · simp [hs]
      · have hs_mem : s ∈ Set.Icc (-(X : ℝ) ^ 3) ((X : ℝ) ^ 3) := hA_supp hs
        have hs_abs : |s| ≤ (X : ℝ) ^ 3 := abs_le.mpr hs_mem
        have hts : |t - s| ≤ 2 * (X : ℝ) ^ 4 := by
          have hX34 : (X : ℝ) ^ 3 ≤ (X : ℝ) ^ 4 := by
            have : (1 : ℝ) ≤ (X : ℝ) := by linarith
            calc
              (X : ℝ) ^ 3 = (X : ℝ) ^ 3 * 1 := (mul_one _).symm
              _ ≤ (X : ℝ) ^ 3 * (X : ℝ) := mul_le_mul_of_nonneg_left this (by positivity)
              _ = (X : ℝ) ^ 4 := by ring
          calc
            |t - s| ≤ |t| + |s| := abs_sub t s
            _ ≤ (X : ℝ) ^ 4 + (X : ℝ) ^ 3 := add_le_add ht hs_abs
            _ ≤ 2 * (X : ℝ) ^ 4 := by linarith
        have hB1 : ‖∑ p₁ ∈ B₁, χ (p₁ : ZMod q) * phase (t - s) p₁‖ ≤
            C_pt * Real.sqrt ((2 ^ j : ℕ) : ℝ) * (X : ℝ) ^ η := by
          apply hprime_grh X q v (max l₁ (2 ^ j)) (min u₁ (2 ^ (j + 1) - 1))
            ((2 ^ j : ℕ) : ℝ) (t - s) χ hX hv1 hvX hqX hχ
          · have : (1 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow j 2 (by norm_num)
            linarith
          · exact_mod_cast h2j_le.trans (hUm_X.trans (by omega : 4 * X ≤ 16 * X))
          · exact_mod_cast le_max_right l₁ (2 ^ j)
          · have h1 : min u₁ (2 ^ (j + 1) - 1) ≤ 2 * 2 ^ j := by
              have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
              omega
            exact_mod_cast h1
          · exact hts
        have hB2 : ‖∑ p₂ ∈ B₂, χ (p₂ : ZMod q) * phase (t - s) p₂‖ ≤
            C_pt * Real.sqrt ((2 ^ k : ℕ) : ℝ) * (X : ℝ) ^ η := by
          apply hprime_grh X q v (max l₂ (2 ^ k)) (min u₂ (2 ^ (k + 1) - 1))
            ((2 ^ k : ℕ) : ℝ) (t - s) χ hX hv1 hvX hqX hχ
          · have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
            linarith
          · exact_mod_cast h2k_le.trans (hUm_X.trans (by omega : 4 * X ≤ 16 * X))
          · exact_mod_cast le_max_right l₂ (2 ^ k)
          · have h1 : min u₂ (2 ^ (k + 1) - 1) ≤ 2 * 2 ^ k := by
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
              omega
            exact_mod_cast h1
          · exact hts
        have hsq_jk : Real.sqrt ((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ k : ℕ) : ℝ) ≤ 2 * Real.sqrt Y := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Nat.cast_mul, ← pow_add]
          have hle : ((2 ^ (j + k) : ℕ) : ℝ) ≤ 2 * Y := le_trans (by exact_mod_cast hjk) hUm
          calc
            Real.sqrt ((2 ^ (j + k) : ℕ) : ℝ) ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt hle
            _ = Real.sqrt 2 * Real.sqrt Y := Real.sqrt_mul (by norm_num) Y
            _ ≤ 2 * Real.sqrt Y :=
              mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg Y)
        have hX2η : (X : ℝ) ^ η * (X : ℝ) ^ η = (X : ℝ) ^ (2 * η) := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
        have hprod_bd :
            ‖∑ p₁ ∈ B₁, χ (p₁ : ZMod q) * phase (t - s) p₁‖ *
              ‖∑ p₂ ∈ B₂, χ (p₂ : ZMod q) * phase (t - s) p₂‖ ≤
            2 * C_pt ^ 2 * Real.sqrt Y * (X : ℝ) ^ (2 * η) := by
          calc
            _ ≤ (C_pt * Real.sqrt ((2 ^ j : ℕ) : ℝ) * (X : ℝ) ^ η) *
                  (C_pt * Real.sqrt ((2 ^ k : ℕ) : ℝ) * (X : ℝ) ^ η) :=
              mul_le_mul hB1 hB2 (norm_nonneg _) (by positivity)
            _ = C_pt ^ 2 * (Real.sqrt ((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ k : ℕ) : ℝ)) *
                  ((X : ℝ) ^ η * (X : ℝ) ^ η) := by ring
            _ = C_pt ^ 2 * (Real.sqrt ((2 ^ j : ℕ) : ℝ) * Real.sqrt ((2 ^ k : ℕ) : ℝ)) *
                  (X : ℝ) ^ (2 * η) := by rw [hX2η]
            _ ≤ C_pt ^ 2 * (2 * Real.sqrt Y) * (X : ℝ) ^ (2 * η) := by gcongr
            _ = 2 * C_pt ^ 2 * Real.sqrt Y * (X : ℝ) ^ (2 * η) := by ring
        rw [norm_mul, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod_bd (norm_nonneg (A s))
    have hint_lhs : Integrable (fun s : ℝ =>
        ‖A s * (∑ p₁ ∈ B₁, χ (p₁ : ZMod q) * phase (t - s) p₁) *
          (∑ p₂ ∈ B₂, χ (p₂ : ZMod q) * phase (t - s) p₂)‖) volume := by
      refine (hA_int.norm.mul_const (2 * C_pt ^ 2 * Real.sqrt Y * (X : ℝ) ^ (2 * η))).mono' ?_ ?_
      · have hcont1 : Continuous (fun s : ℝ => ∑ p₁ ∈ B₁, χ (p₁ : ZMod q) * phase (t - s) p₁) := by
          apply continuous_finset_sum_aux
          intro p₁ _
          unfold phase; fun_prop
        have hcont2 : Continuous (fun s : ℝ => ∑ p₂ ∈ B₂, χ (p₂ : ZMod q) * phase (t - s) p₂) := by
          apply continuous_finset_sum_aux
          intro p₂ _
          unfold phase; fun_prop
        exact ((hA_int.aestronglyMeasurable.mul hcont1.aestronglyMeasurable).mul
          hcont2.aestronglyMeasurable).norm
      · filter_upwards with s
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpw s
    calc
      ‖∫ s : ℝ, A s * (∑ p₁ ∈ B₁, χ (p₁ : ZMod q) * phase (t - s) p₁) *
          (∑ p₂ ∈ B₂, χ (p₂ : ZMod q) * phase (t - s) p₂)‖
          ≤ ∫ s : ℝ, ‖A s * (∑ p₁ ∈ B₁, χ (p₁ : ZMod q) * phase (t - s) p₁) *
              (∑ p₂ ∈ B₂, χ (p₂ : ZMod q) * phase (t - s) p₂)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ s : ℝ, ‖A s‖ * (2 * C_pt ^ 2 * Real.sqrt Y * (X : ℝ) ^ (2 * η)) :=
        integral_mono hint_lhs (hA_int.norm.mul_const _) hpw
      _ = (∫ s : ℝ, ‖A s‖) * (2 * C_pt ^ 2 * Real.sqrt Y * (X : ℝ) ^ (2 * η)) :=
        integral_mul_const _ _
      _ ≤ (C_sep * Real.log (2 * (X : ℝ))) * (2 * C_pt ^ 2 * Real.sqrt Y * (X : ℝ) ^ (2 * η)) :=
        mul_le_mul_of_nonneg_right hA_mass (by positivity)
      _ = 2 * C_sep * C_pt ^ 2 * Real.log (2 * (X : ℝ)) * Real.sqrt Y * (X : ℝ) ^ (2 * η) := by ring
  have htri : ‖S_ind‖ ≤ ‖S_ind - S_int‖ + ‖S_int‖ := by
    simpa [sub_add_cancel] using norm_add_le (S_ind - S_int) S_int
  change ‖S_ind‖ ≤ _
  linarith [htri, hdiff_bound, hint_bound]

end

end AlpogeWangTwoPrimeTwist

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.AlpogeWangShortSideTwoPrimeTwist : (by
  classical
  exact
    let phase := fun (t : ℝ) (n : ℕ) =>
      Complex.exp (((-t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)
    let cnt := fun (X e l₁ u₁ l₂ u₂ A B n : ℕ) =>
      if n ≤ 2*X ∧ A ≤ n ∧ n ≤ B then
        (((Finset.Icc l₁ u₁).product (Finset.Icc l₂ u₂)).filter
          (fun p => p.1.Prime ∧ p.2.Prime ∧ e*p.1*p.2=n)).card
      else 0
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
    ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧
      ∀ (X d e v q l₁ u₁ l₂ u₂ A B lo hi : ℕ) [NeZero q]
        (Y t : ℝ) (χ : DirichletCharacter ℂ q),
        2 ≤ X → 0 < d → d ≤ 2*X → 0 < e → e ≤ 2*X →
        0 < v → v ≤ 2*X → q ≤ Nat.sqrt X → χ ≠ 1 →
        1/2 ≤ Y → Y ≤ 2*(X : ℝ) → Y ≤ (lo : ℝ) → (hi : ℝ) ≤ 2*Y →
        |t| ≤ (X : ℝ)^4 →
        ‖∑ n ∈ (Finset.Icc lo hi).filter (fun n => 0 < n ∧ n.Coprime v),
          (cnt X e l₁ u₁ l₂ u₂ A B (d*n) : ℂ)*χ (n : ZMod q)*phase t n‖ ≤
          C*Real.sqrt Y*(X : ℝ)^ν) := by
  classical
  open Finset MeasureTheory Set AlpogeWangTwoPrimeTwist in
  intro ph cnt hGRH ν hν
  let η : ℝ := ν / 4
  have hη : 0 < η := by dsimp [η]; linarith
  obtain ⟨C_pt, hCpt, hprime_grh⟩ :=
    Conjectures.Goldbach.AlpogeWangShortSidePrimeTwistGrh hGRH η hη
  obtain ⟨C_sep, hCsep, hsep⟩ :=
    Conjectures.Goldbach.AlpogeWangShortSideProductSeparator
  let C_log : ℝ := (27 / (8 * (ν / 4) ^ 3)) * (2 : ℝ) ^ (ν / 2)
  have hClog : 0 < C_log := by dsimp [C_log]; positivity
  let C_two : ℝ := 25 * (2 * C_sep * C_pt ^ 2 + 4 * C_sep) * C_log
  let C_one : ℝ := 16 * C_pt + 4
  let C : ℝ := max C_two C_one
  have hCpos : 0 < C := lt_of_lt_of_le (by dsimp [C_one]; positivity) (le_max_right _ _)
  refine ⟨C, hCpos, ?_⟩
  intro X d e v q l₁ u₁ l₂ u₂ A B lo hi _ Y t χ
    hX hd hdX he heX hv hvX hqsqrt hχ hY1 hYX hlo hhi ht
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hYpos : (0 : ℝ) < Y := by linarith
  have hqX : q ≤ X := hqsqrt.trans (Nat.sqrt_le_self X)
  have hXη_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ η := Real.one_le_rpow (by linarith) hη.le
  have hXν_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ν := Real.one_le_rpow (by linarith) hν.le
  have hXη_le_ν : (X : ℝ) ^ η ≤ (X : ℝ) ^ ν :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [η]; linarith)
  have hsqrtY_lb : (1 : ℝ) ≤ 2 * Real.sqrt Y := by
    have : (1 / 2 : ℝ) ^ 2 ≤ Y := by nlinarith
    have h1 := Real.sqrt_le_sqrt this
    rw [Real.sqrt_sq (by norm_num)] at h1
    linarith
  -- Step 1: Divisor stripping `g = gcd(d, e)`, `d₀ = d / g`, `e₀ = e / g`
  let g : ℕ := d.gcd e
  let d₀ : ℕ := d / g
  let e₀ : ℕ := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hd₀_pos : 0 < d₀ := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d e)) hg
  have he₀_pos : 0 < e₀ := Nat.div_pos (Nat.le_of_dvd he (Nat.gcd_dvd_right d e)) hg
  have hgd : g * d₀ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hge : g * e₀ = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  -- Restrict to active `n` in `Ngood`
  let L_n : ℕ := max 1 (max lo (if A = 0 then 1 else (A + d - 1) / d))
  let U_n : ℕ := min hi (min (2 * X) B / d)
  let Nset := (Finset.Icc lo hi).filter (fun n => 0 < n ∧ n.Coprime v)
  let Ngood := (Finset.Icc L_n U_n).filter (fun n => n.Coprime v)
  have hNgood_iff (n : ℕ) :
      n ∈ Ngood ↔ n ∈ Nset ∧ d * n ≤ 2 * X ∧ A ≤ d * n ∧ d * n ≤ B := by
    simp only [Ngood, Nset, Finset.mem_filter, Finset.mem_Icc, L_n, U_n, max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨⟨h1, hlo', hA'⟩, ⟨hhi', hU'⟩⟩, hcop⟩
      have hdn_le : d * n ≤ min (2 * X) B := by
        have := (Nat.le_div_iff_mul_le hd).mp hU'
        rwa [mul_comm] at this
      have hA_le : A ≤ d * n := by
        split_ifs at hA' with hA0
        · omega
        · exact (ceil_div_le_iff hd (Nat.pos_of_ne_zero hA0)).mp hA'
      exact ⟨⟨⟨hlo', hhi'⟩, by omega, hcop⟩, le_trans hdn_le (min_le_left _ _), hA_le,
        le_trans hdn_le (min_le_right _ _)⟩
    · rintro ⟨⟨⟨hlo', hhi'⟩, hn0, hcop⟩, h2X, hA_le, hB_le⟩
      have hU' : n ≤ min (2 * X) B / d := by
        apply (Nat.le_div_iff_mul_le hd).mpr
        rw [mul_comm]
        exact le_min h2X hB_le
      have hA' : (if A = 0 then 1 else (A + d - 1) / d) ≤ n := by
        split_ifs with hA0
        · omega
        · exact (ceil_div_le_iff hd (Nat.pos_of_ne_zero hA0)).mpr hA_le
      exact ⟨⟨⟨by omega, hlo', hA'⟩, ⟨hhi', hU'⟩⟩, hcop⟩
  -- Collapse the sum over `n` into a single sum over prime pairs `p ∈ P_all`
  let φ : ℕ × ℕ → ℕ := fun p => e₀ * ((p.1 * p.2) / d₀)
  let P_all := ((Finset.Icc l₁ u₁).product (Finset.Icc l₂ u₂)).filter
    (fun p => p.1.Prime ∧ p.2.Prime ∧ d₀ ∣ p.1 * p.2 ∧ φ p ∈ Ngood)
  have hsum_eq :
      (∑ n ∈ Nset, (cnt X e l₁ u₁ l₂ u₂ A B (d * n) : ℂ) * χ (n : ZMod q) * phase t n) =
        ∑ p ∈ P_all, χ ((φ p : ℕ) : ZMod q) * phase t (φ p) := by
    have h1 :
        (∑ n ∈ Nset, (cnt X e l₁ u₁ l₂ u₂ A B (d * n) : ℂ) * χ (n : ZMod q) * phase t n) =
        ∑ n ∈ Ngood, (cnt X e l₁ u₁ l₂ u₂ A B (d * n) : ℂ) * χ (n : ZMod q) * phase t n := by
      symm
      apply Finset.sum_subset
      · intro n hn; exact (hNgood_iff n).mp hn |>.1
      · intro n hn hnot
        have hbad : ¬(d * n ≤ 2 * X ∧ A ≤ d * n ∧ d * n ≤ B) := fun h =>
          hnot ((hNgood_iff n).mpr ⟨hn, h⟩)
        simp [cnt, hbad]
    rw [h1]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := P_all) (t := Ngood) (g := φ)
      (f := fun p => χ ((φ p : ℕ) : ZMod q) * phase t (φ p))
      (fun p hp => (Finset.mem_filter.mp hp).2.2.2.2)
    rw [← hfib]
    apply Finset.sum_congr rfl
    intro n hn
    have hcond := (hNgood_iff n).mp hn
    have hfib_eq : P_all.filter (fun p => φ p = n) =
        ((Finset.Icc l₁ u₁).product (Finset.Icc l₂ u₂)).filter
          (fun p => p.1.Prime ∧ p.2.Prime ∧ e * p.1 * p.2 = d * n) := by
      ext p
      simp only [P_all, Finset.mem_filter, φ]
      constructor
      · rintro ⟨⟨hmem, hp1, hp2, hdvd, _⟩, heqn⟩
        have hst := Conjectures.Goldbach.AlpogeWangShortSideDivisorStripping d e (p.1 * p.2) hd he
        have hd_dvd : d ∣ e * (p.1 * p.2) := hst.1.mpr hdvd
        have hdiv : (e * (p.1 * p.2)) / d = n := by rw [hst.2 hdvd, heqn]
        have hmul : e * p.1 * p.2 = d * n := by
          rw [mul_assoc, ← hdiv, Nat.mul_div_cancel' hd_dvd]
        exact ⟨hmem, hp1, hp2, hmul⟩
      · rintro ⟨hmem, hp1, hp2, hmul⟩
        have hst := Conjectures.Goldbach.AlpogeWangShortSideDivisorStripping d e (p.1 * p.2) hd he
        have hd_dvd : d ∣ e * (p.1 * p.2) := ⟨n, by rw [← mul_assoc, hmul]⟩
        have hdvd : d₀ ∣ p.1 * p.2 := hst.1.mp hd_dvd
        have heqn : e₀ * ((p.1 * p.2) / d₀) = n := by
          rw [← hst.2 hdvd, ← mul_assoc, hmul, Nat.mul_div_cancel_left n hd]
        exact ⟨⟨hmem, hp1, hp2, hdvd, heqn.symm ▸ hn⟩, heqn⟩
    have hconst : ∑ p ∈ P_all.filter (fun p => φ p = n), χ ((φ p : ℕ) : ZMod q) * phase t (φ p) =
        ((P_all.filter (fun p => φ p = n)).card : ℂ) * (χ (n : ZMod q) * phase t n) := by
      calc
        _ = ∑ _p ∈ P_all.filter (fun p => φ p = n), (χ (n : ZMod q) * phase t n) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst, hfib_eq]
    have hc_eq : (cnt X e l₁ u₁ l₂ u₂ A B (d * n) : ℂ) =
        ((((Finset.Icc l₁ u₁).product (Finset.Icc l₂ u₂)).filter
          (fun p => p.1.Prime ∧ p.2.Prime ∧ e * p.1 * p.2 = d * n)).card : ℂ) := by
      simp [cnt, hcond.2.1, hcond.2.2.1, hcond.2.2.2]
    rw [hc_eq, mul_assoc]
  change ‖∑ n ∈ Nset, (cnt X e l₁ u₁ l₂ u₂ A B (d * n) : ℂ) * χ (n : ZMod q) * phase t n‖ ≤ _
  rw [hsum_eq]
  -- If `¬ e₀.Coprime v`, `P_all` is empty
  by_cases he₀cop : e₀.Coprime v
  swap
  · have hemp : P_all = ∅ := by
      ext p
      simp only [P_all, Ngood, φ, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, _, _, _, hcop⟩
      exact he₀cop (Nat.coprime_mul_iff_left.mp hcop).1
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  -- Also if `U_n < L_n`, `P_all` is empty
  by_cases hLU_n : U_n < L_n
  · have hemp : P_all = ∅ := by
      ext p
      simp only [P_all, Ngood, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, _, _, ⟨h1, h2⟩, _⟩
      omega
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  -- Define the quotient range `[L_m, U_m]` for `m = (p₁ * p₂) / d₀`
  let L_m : ℕ := (L_n + e₀ - 1) / e₀
  let U_m : ℕ := U_n / e₀
  have hLn_pos : 0 < L_n := by dsimp [L_n]; omega
  have hLm_pos : 1 ≤ L_m := by
    dsimp [L_m]
    exact Nat.div_pos (by omega) he₀_pos
  have hUm_le_Un : U_m ≤ U_n := Nat.div_le_self U_n e₀
  have hUm_le_hi : U_m ≤ hi := hUm_le_Un.trans (min_le_left _ _)
  have hUm_le_2Y : (U_m : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hUm_le_hi).trans hhi
  have hUm_le_4X : U_m ≤ 4 * X := by
    have : (U_m : ℝ) ≤ 4 * (X : ℝ) := by linarith
    exact_mod_cast this
  have hmem_Ngood_iff (m : ℕ) :
      e₀ * m ∈ Ngood ↔ L_m ≤ m ∧ m ≤ U_m ∧ m.Coprime v := by
    simp only [Ngood, Finset.mem_filter, Finset.mem_Icc, Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨⟨h1, h2⟩, _, hcop⟩
      refine ⟨(ceil_div_le_iff he₀_pos hLn_pos).mpr h1, ?_, hcop⟩
      exact (Nat.le_div_iff_mul_le he₀_pos).mpr (by rwa [mul_comm])
    · rintro ⟨h1, h2, hcop⟩
      refine ⟨⟨(ceil_div_le_iff he₀_pos hLn_pos).mp h1, ?_⟩, he₀cop, hcop⟩
      have := (Nat.le_div_iff_mul_le he₀_pos).mp h2
      rwa [mul_comm] at this
  by_cases hLU_m : U_m < L_m
  · have hemp : P_all = ∅ := by
      ext p
      simp only [P_all, φ, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, _, _, _, hmem⟩
      have := (hmem_Ngood_iff _).mp hmem
      omega
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  -- Factor out `χ(e₀) * phase t e₀` (which has norm `≤ 1`)
  have hfactor :
      ‖∑ p ∈ P_all, χ ((φ p : ℕ) : ZMod q) * phase t (φ p)‖ ≤
        ‖∑ p ∈ P_all, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)‖ := by
    have heq :
        (∑ p ∈ P_all, χ ((φ p : ℕ) : ZMod q) * phase t (φ p)) =
        (χ (e₀ : ZMod q) * phase t e₀) *
          ∑ p ∈ P_all, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      simp only [P_all, Finset.mem_filter] at hp
      have hm_pos : 0 < (p.1 * p.2) / d₀ := by
        have hmem := (hmem_Ngood_iff _).mp hp.2.2.2.2
        omega
      dsimp only [φ]
      rw [Nat.cast_mul, map_mul, phase_mul t he₀_pos hm_pos]
      ring
    rw [heq, norm_mul, norm_mul, norm_phase, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_dirichlet_le_one χ e₀)
  refine hfactor.trans ?_
  -- Split into the three cases for `d₀`: `d₀ = 1`, `d₀.Prime`, or `d₀` composite (`> 1`)
  by_cases hd1 : d₀ = 1
  · -- CASE 0: `d₀ = 1` (two free prime factors)
    let P₁ := (Finset.Icc l₁ (min u₁ U_m)).filter (fun p => p.Prime ∧ p.Coprime v)
    let P₂ := (Finset.Icc l₂ (min u₂ U_m)).filter (fun p => p.Prime ∧ p.Coprime v)
    have hPall_eq :
        (∑ p ∈ P_all, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)) =
        ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂,
          (if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) *
            (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂)) := by
      rw [← Finset.sum_product']
      have hfilt : P_all = (P₁ ×ˢ P₂).filter (fun p => L_m ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ U_m) := by
        ext p
        simp only [P_all, P₁, P₂, φ, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, le_min_iff, hd1, Nat.div_one, one_dvd, true_and, hmem_Ngood_iff,
          Nat.coprime_mul_iff_left]
        constructor
        · rintro ⟨⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩, hp1, hp2, hL, hU, hc1, hc2⟩
          have hp1_le : p.1 ≤ U_m := le_trans (Nat.le_mul_of_pos_right p.1 hp2.pos) hU
          have hp2_le : p.2 ≤ U_m := le_trans (Nat.le_mul_of_pos_left p.2 hp1.pos) hU
          exact ⟨⟨⟨⟨hl1, hu1, hp1_le⟩, hp1, hc1⟩, ⟨⟨hl2, hu2, hp2_le⟩, hp2, hc2⟩⟩, hL, hU⟩
        · rintro ⟨⟨⟨⟨hl1, hu1, _⟩, hp1, hc1⟩, ⟨⟨hl2, hu2, _⟩, hp2, hc2⟩⟩, hL, hU⟩
          exact ⟨⟨⟨hl1, hu1⟩, ⟨hl2, hu2⟩⟩, hp1, hp2, hL, hU, hc1, hc2⟩
      rw [hfilt, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      simp only [hd1, Nat.div_one]
      split_ifs <;> simp
    rw [hPall_eq]
    -- Obtain Perron product separator for `[L_m, U_m]`
    obtain ⟨A_sep, hA_int, hA_supp, hA_mass, hA_err⟩ :=
      hsep X L_m U_m hX hLm_pos (by omega) (hUm_le_4X.trans (by omega : 4 * X ≤ 16 * X))
    let K : ℕ := Nat.log 2 U_m
    have hK_lt : U_m < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) U_m
    have hpart1 := dyadic_filter_partition l₁ (min u₁ U_m) (fun p => p.Prime ∧ p.Coprime v)
      (fun h => Nat.not_prime_zero h.1) K (lt_of_le_of_lt (min_le_right _ _) hK_lt)
    have hpart2 := dyadic_filter_partition l₂ (min u₂ U_m) (fun p => p.Prime ∧ p.Coprime v)
      (fun h => Nat.not_prime_zero h.1) K (lt_of_le_of_lt (min_le_right _ _) hK_lt)
    have hdisj1 := dyadic_blocks_disjoint l₁ (min u₁ U_m) K (fun p => p.Prime ∧ p.Coprime v)
    have hdisj2 := dyadic_blocks_disjoint l₂ (min u₂ U_m) K (fun p => p.Prime ∧ p.Coprime v)
    have hdecomp :
        (∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂,
          (if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) *
            (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))) =
        ∑ j ∈ Finset.range (K + 1), ∑ k ∈ Finset.range (K + 1),
          ∑ p₁ ∈ (Finset.Icc (max l₁ (2 ^ j)) (min (min u₁ U_m) (2 ^ (j + 1) - 1))).filter
              (fun p => p.Prime ∧ p.Coprime v),
          ∑ p₂ ∈ (Finset.Icc (max l₂ (2 ^ k)) (min (min u₂ U_m) (2 ^ (k + 1) - 1))).filter
              (fun p => p.Prime ∧ p.Coprime v),
            (if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) *
              (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂)) := by
      dsimp only [P₁, P₂]
      rw [hpart1, Finset.sum_biUnion hdisj1]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      rw [hpart2, Finset.sum_biUnion hdisj2]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    rw [hdecomp]
    have hbox_le : ∀ j ∈ Finset.range (K + 1), ∀ k ∈ Finset.range (K + 1),
        ‖∑ p₁ ∈ (Finset.Icc (max l₁ (2 ^ j)) (min (min u₁ U_m) (2 ^ (j + 1) - 1))).filter
            (fun p => p.Prime ∧ p.Coprime v),
         ∑ p₂ ∈ (Finset.Icc (max l₂ (2 ^ k)) (min (min u₂ U_m) (2 ^ (k + 1) - 1))).filter
            (fun p => p.Prime ∧ p.Coprime v),
          (if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) *
            (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))‖ ≤
        (2 * C_sep * C_pt ^ 2 * Real.log (2 * (X : ℝ)) + 4 * C_sep) *
          Real.sqrt Y * (X : ℝ) ^ (2 * η) := by
      intro j _ k _
      by_cases hjk : 2 ^ (j + k) ≤ U_m
      · exact dyadic_box_two_prime_bound hCpt hCsep hη hprime_grh hX hv hvX hqX hχ hY1 hYX ht
          hUm_le_2Y hjk hA_int hA_supp hA_mass hA_err
      · have hzero :
            (∑ p₁ ∈ (Finset.Icc (max l₁ (2 ^ j)) (min (min u₁ U_m) (2 ^ (j + 1) - 1))).filter
                (fun p => p.Prime ∧ p.Coprime v),
             ∑ p₂ ∈ (Finset.Icc (max l₂ (2 ^ k)) (min (min u₂ U_m) (2 ^ (k + 1) - 1))).filter
                (fun p => p.Prime ∧ p.Coprime v),
              (if L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m then (1 : ℂ) else 0) *
                (χ ((p₁ * p₂ : ℕ) : ZMod q) * phase t (p₁ * p₂))) = 0 := by
          apply Finset.sum_eq_zero
          intro p₁ hp₁
          apply Finset.sum_eq_zero
          intro p₂ hp₂
          simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff, le_min_iff] at hp₁ hp₂
          have hmul : 2 ^ (j + k) ≤ p₁ * p₂ := by
            rw [pow_add]; exact Nat.mul_le_mul hp₁.1.1.2 hp₂.1.1.2
          have hnot : ¬(L_m ≤ p₁ * p₂ ∧ p₁ * p₂ ≤ U_m) := by omega
          simp [hnot]
        rw [hzero, norm_zero]
        have hlog_nn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
        positivity
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (2 * (X : ℝ)) := by
      have h1 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
    have hK_bd : ((K + 1 : ℕ) : ℝ) ≤ 5 * Real.log (2 * (X : ℝ)) :=
      natLog2_add_one_le hX hUm_le_4X
    have hK_sq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 25 * (Real.log (2 * (X : ℝ))) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_bd 2
      linarith [show (5 * Real.log (2 * (X : ℝ))) ^ 2 = 25 * (Real.log (2 * (X : ℝ))) ^ 2 by ring]
    have hlin_log :
        2 * C_sep * C_pt ^ 2 * Real.log (2 * (X : ℝ)) + 4 * C_sep ≤
          (2 * C_sep * C_pt ^ 2 + 4 * C_sep) * Real.log (2 * (X : ℝ)) := by
      nlinarith
    have hcube := log_cube_le_rpow hν hX
    have hXsplit : (X : ℝ) ^ (ν / 2) * (X : ℝ) ^ (2 * η) = (X : ℝ) ^ ν := by
      rw [← Real.rpow_add hXpos]
      congr 1; dsimp [η]; ring
    calc
      ‖∑ j ∈ Finset.range (K + 1), ∑ k ∈ Finset.range (K + 1), _‖
          ≤ ∑ j ∈ Finset.range (K + 1), ∑ k ∈ Finset.range (K + 1),
              ((2 * C_sep * C_pt ^ 2 * Real.log (2 * (X : ℝ)) + 4 * C_sep) *
                Real.sqrt Y * (X : ℝ) ^ (2 * η)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => hbox_le j hj k hk)
      _ = ((K + 1 : ℕ) : ℝ) ^ 2 *
            ((2 * C_sep * C_pt ^ 2 * Real.log (2 * (X : ℝ)) + 4 * C_sep) *
              Real.sqrt Y * (X : ℝ) ^ (2 * η)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (25 * (Real.log (2 * (X : ℝ))) ^ 2) *
            (((2 * C_sep * C_pt ^ 2 + 4 * C_sep) * Real.log (2 * (X : ℝ))) *
              Real.sqrt Y * (X : ℝ) ^ (2 * η)) := by
        have hnn1 : 0 ≤ (2 * C_sep * C_pt ^ 2 * Real.log (2 * (X : ℝ)) + 4 * C_sep) *
            Real.sqrt Y * (X : ℝ) ^ (2 * η) := by positivity
        apply mul_le_mul hK_sq _ hnn1 (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlin_log (Real.sqrt_nonneg Y))
          (Real.rpow_nonneg hXpos.le _)
      _ = 25 * (2 * C_sep * C_pt ^ 2 + 4 * C_sep) *
            (Real.log (2 * (X : ℝ))) ^ 3 * Real.sqrt Y * (X : ℝ) ^ (2 * η) := by ring
      _ ≤ 25 * (2 * C_sep * C_pt ^ 2 + 4 * C_sep) *
            (C_log * (X : ℝ) ^ (ν / 2)) * Real.sqrt Y * (X : ℝ) ^ (2 * η) := by
        have h1 : (Real.log (2 * (X : ℝ))) ^ 3 ≤ C_log * (X : ℝ) ^ (ν / 2) := by
          dsimp only [C_log]; exact hcube
        gcongr
      _ = C_two * Real.sqrt Y * ((X : ℝ) ^ (ν / 2) * (X : ℝ) ^ (2 * η)) := by
        dsimp only [C_two]; ring
      _ = C_two * Real.sqrt Y * (X : ℝ) ^ ν := by rw [hXsplit]
      _ ≤ C * Real.sqrt Y * (X : ℝ) ^ ν := by
        have hle : C_two ≤ C := le_max_left _ _
        gcongr
  · by_cases hdpr : d₀.Prime
    · -- CASE 1: `d₀.Prime` (at most one free prime factor: `p₁ = d₀` or `p₂ = d₀`)
      let S1 := P_all.filter (fun p => p.1 = d₀)
      let S2 := P_all.filter (fun p => p.2 = d₀ ∧ p.1 ≠ d₀)
      have hP_union : P_all = S1 ∪ S2 := by
        ext p
        simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          have hinfo := (Finset.mem_filter.mp hp).2
          rcases hdpr.dvd_mul.mp hinfo.2.2.1 with h1 | h2
          · left
            exact ⟨hp, ((Nat.prime_dvd_prime_iff_eq hdpr hinfo.1).mp h1).symm⟩
          · by_cases h1eq : p.1 = d₀
            · left; exact ⟨hp, h1eq⟩
            · right; exact ⟨hp, ((Nat.prime_dvd_prime_iff_eq hdpr hinfo.2.1).mp h2).symm, h1eq⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hdisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_filter.mp hp2).2.2 (Finset.mem_filter.mp hp1).2
      rw [hP_union, Finset.sum_union hdisj12]
      have hmax_le : Real.sqrt (max (U_m : ℝ) 1) ≤ 2 * Real.sqrt Y := by
        have hle : max (U_m : ℝ) 1 ≤ 2 * Y := max_le hUm_le_2Y (by linarith)
        calc
          Real.sqrt (max (U_m : ℝ) 1) ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt hle
          _ = Real.sqrt 2 * Real.sqrt Y := Real.sqrt_mul (by norm_num) Y
          _ ≤ 2 * Real.sqrt Y :=
            mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg Y)
      have ht2 : |t| ≤ 2 * (X : ℝ) ^ 4 := by linarith [pow_nonneg hXpos.le 4]
      -- Bound `S1` (where `p.1 = d₀`, free prime `p.2`)
      have hS1 : ‖∑ p ∈ S1, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)‖ ≤
          (8 * C_pt) * Real.sqrt Y * (X : ℝ) ^ η := by
        by_cases hd0_mem : d₀ ∈ Finset.Icc l₁ u₁
        · let I₂ := (Finset.Icc (max l₂ L_m) (min u₂ U_m)).filter (fun p => p.Prime ∧ p.Coprime v)
          have hS1_eq :
              (∑ p ∈ S1, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)) =
              ∑ p₂ ∈ I₂, χ (p₂ : ZMod q) * phase t p₂ := by
            refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [S1, P_all, I₂, φ, Finset.product_eq_sprod, Finset.mem_filter,
                Finset.mem_product, Finset.mem_Icc, max_le_iff, le_min_iff] at hp ⊢
              obtain ⟨⟨⟨_, ⟨hl2, hu2⟩⟩, _, hp2, _, hmem⟩, h1eq⟩ := hp
              rw [h1eq, Nat.mul_div_cancel_left p.2 hd₀_pos] at hmem
              obtain ⟨hL, hU, hcop⟩ := (hmem_Ngood_iff p.2).mp hmem
              exact ⟨⟨⟨hl2, hL⟩, ⟨hu2, hU⟩⟩, hp2, hcop⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (Finset.mem_filter.mp hp₁).2
              have h2 := (Finset.mem_filter.mp hp₂).2
              exact Prod.ext (h1.trans h2.symm) heq
            · intro p₂ hp₂
              refine ⟨(d₀, p₂), ?_, rfl⟩
              simp only [S1, P_all, I₂, φ, Finset.product_eq_sprod, Finset.mem_filter,
                Finset.mem_product, Finset.mem_Icc, max_le_iff, le_min_iff] at hp₂ ⊢
              obtain ⟨⟨⟨hl2, hL⟩, ⟨hu2, hU⟩⟩, hp2, hcop⟩ := hp₂
              refine ⟨⟨⟨Finset.mem_Icc.mp hd0_mem, ⟨hl2, hu2⟩⟩, hdpr, hp2, dvd_mul_right d₀ p₂, ?_⟩,
                trivial⟩
              rw [Nat.mul_div_cancel_left p₂ hd₀_pos]
              exact (hmem_Ngood_iff p₂).mpr ⟨hL, hU, hcop⟩
            · intro p hp
              have h1 := (Finset.mem_filter.mp hp).2
              rw [h1, Nat.mul_div_cancel_left p.2 hd₀_pos]
          rw [hS1_eq]
          have hbd := dyadic_prime_sum_bound (lo := max l₂ L_m) hCpt hprime_grh hX hv hvX hqX hχ
            ((min_le_right u₂ U_m).trans (hUm_le_4X.trans (by omega : 4 * X ≤ 16 * X))) ht2
          have hmin_le : Real.sqrt (max ((min u₂ U_m : ℕ) : ℝ) 1) ≤ Real.sqrt (max (U_m : ℝ) 1) :=
            Real.sqrt_le_sqrt (max_le_max_right 1 (by exact_mod_cast min_le_right u₂ U_m))
          calc
            _ ≤ (4 * C_pt) * Real.sqrt (max ((min u₂ U_m : ℕ) : ℝ) 1) * (X : ℝ) ^ η := hbd
            _ ≤ (4 * C_pt) * (2 * Real.sqrt Y) * (X : ℝ) ^ η := by
              gcongr
              exact hmin_le.trans hmax_le
            _ = (8 * C_pt) * Real.sqrt Y * (X : ℝ) ^ η := by ring
        · have hemp : S1 = ∅ := by
            ext p
            simp only [S1, P_all, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
              Finset.notMem_empty, iff_false]
            rintro ⟨⟨⟨h1, _⟩, _⟩, h1eq⟩
            exact hd0_mem (h1eq ▸ h1)
          rw [hemp, Finset.sum_empty, norm_zero]
          positivity
      -- Bound `S2` (where `p.2 = d₀ ∧ p.1 ≠ d₀`, free prime `p.1` minus at most 1 term `p.1 = d₀`)
      have hS2 : ‖∑ p ∈ S2, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)‖ ≤
          (8 * C_pt + 2) * Real.sqrt Y * (X : ℝ) ^ η := by
        by_cases hd0_mem : d₀ ∈ Finset.Icc l₂ u₂
        · let I₁ := (Finset.Icc (max l₁ L_m) (min u₁ U_m)).filter (fun p => p.Prime ∧ p.Coprime v)
          have hS2_eq :
              (∑ p ∈ S2, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)) =
              ∑ p₁ ∈ I₁.erase d₀, χ (p₁ : ZMod q) * phase t p₁ := by
            refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [S2, P_all, I₁, φ, Finset.product_eq_sprod, Finset.mem_erase,
                Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, max_le_iff, le_min_iff] at hp ⊢
              obtain ⟨⟨⟨⟨hl1, hu1⟩, _⟩, hp1, _, _, hmem⟩, h2eq, h1ne⟩ := hp
              rw [h2eq, Nat.mul_div_cancel p.1 hd₀_pos] at hmem
              obtain ⟨hL, hU, hcop⟩ := (hmem_Ngood_iff p.1).mp hmem
              exact ⟨h1ne, ⟨⟨hl1, hL⟩, ⟨hu1, hU⟩⟩, hp1, hcop⟩
            · intro p₁ hp₁ p₂ hp₂ heq
              have h1 := (Finset.mem_filter.mp hp₁).2.1
              have h2 := (Finset.mem_filter.mp hp₂).2.1
              exact Prod.ext heq (h1.trans h2.symm)
            · intro p₁ hp₁
              refine ⟨(p₁, d₀), ?_, rfl⟩
              simp only [S2, P_all, I₁, φ, Finset.product_eq_sprod, Finset.mem_erase,
                Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, max_le_iff, le_min_iff] at hp₁ ⊢
              obtain ⟨h1ne, ⟨⟨hl1, hL⟩, ⟨hu1, hU⟩⟩, hp1, hcop⟩ := hp₁
              refine ⟨⟨⟨⟨hl1, hu1⟩, Finset.mem_Icc.mp hd0_mem⟩, hp1, hdpr, dvd_mul_left d₀ p₁, ?_⟩,
                trivial, h1ne⟩
              rw [Nat.mul_div_cancel p₁ hd₀_pos]
              exact (hmem_Ngood_iff p₁).mpr ⟨hL, hU, hcop⟩
            · intro p hp
              have h2 := (Finset.mem_filter.mp hp).2.1
              rw [h2, Nat.mul_div_cancel p.1 hd₀_pos]
          rw [hS2_eq]
          have hbd := dyadic_prime_sum_bound (lo := max l₁ L_m) hCpt hprime_grh hX hv hvX hqX hχ
            ((min_le_right u₁ U_m).trans (hUm_le_4X.trans (by omega : 4 * X ≤ 16 * X))) ht2
          have hmin_le : Real.sqrt (max ((min u₁ U_m : ℕ) : ℝ) 1) ≤ Real.sqrt (max (U_m : ℝ) 1) :=
            Real.sqrt_le_sqrt (max_le_max_right 1 (by exact_mod_cast min_le_right u₁ U_m))
          have hI1_bd : ‖∑ p₁ ∈ I₁, χ (p₁ : ZMod q) * phase t p₁‖ ≤
              (8 * C_pt) * Real.sqrt Y * (X : ℝ) ^ η := by
            calc
              _ ≤ (4 * C_pt) * Real.sqrt (max ((min u₁ U_m : ℕ) : ℝ) 1) * (X : ℝ) ^ η := hbd
              _ ≤ (4 * C_pt) * (2 * Real.sqrt Y) * (X : ℝ) ^ η := by
                gcongr
                exact hmin_le.trans hmax_le
              _ = (8 * C_pt) * Real.sqrt Y * (X : ℝ) ^ η := by ring
          by_cases hmem : d₀ ∈ I₁
          · have hsplit := Finset.add_sum_erase I₁ (fun p₁ => χ (p₁ : ZMod q) * phase t p₁) hmem
            have hsub : (∑ p₁ ∈ I₁.erase d₀, χ (p₁ : ZMod q) * phase t p₁) =
                (∑ p₁ ∈ I₁, χ (p₁ : ZMod q) * phase t p₁) - χ (d₀ : ZMod q) * phase t d₀ := by
              rw [← hsplit]; ring
            rw [hsub]
            have h1term : ‖χ (d₀ : ZMod q) * phase t d₀‖ ≤ 2 * Real.sqrt Y * (X : ℝ) ^ η := by
              rw [norm_mul, norm_phase, mul_one]
              exact (norm_dirichlet_le_one χ d₀).trans
                (hsqrtY_lb.trans (le_mul_of_one_le_right (by positivity) hXη_ge1))
            calc
              _ ≤ ‖∑ p₁ ∈ I₁, χ (p₁ : ZMod q) * phase t p₁‖ + ‖χ (d₀ : ZMod q) * phase t d₀‖ :=
                norm_sub_le _ _
              _ ≤ (8 * C_pt) * Real.sqrt Y * (X : ℝ) ^ η + 2 * Real.sqrt Y * (X : ℝ) ^ η :=
                (add_le_add hI1_bd h1term)
              _ = (8 * C_pt + 2) * Real.sqrt Y * (X : ℝ) ^ η := by ring
          · rw [Finset.erase_eq_of_notMem hmem]
            have hnn : 0 ≤ 2 * Real.sqrt Y * (X : ℝ) ^ η := by positivity
            linarith
        · have hemp : S2 = ∅ := by
            ext p
            simp only [S2, P_all, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
              Finset.notMem_empty, iff_false]
            rintro ⟨⟨⟨_, h2⟩, _⟩, h2eq, _⟩
            exact hd0_mem (h2eq ▸ h2)
          rw [hemp, Finset.sum_empty, norm_zero]
          positivity
      calc
        _ ≤ ‖∑ p ∈ S1, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)‖ +
            ‖∑ p ∈ S2, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)‖ :=
          norm_add_le _ _
        _ ≤ (8 * C_pt) * Real.sqrt Y * (X : ℝ) ^ η + (8 * C_pt + 2) * Real.sqrt Y * (X : ℝ) ^ η :=
          (add_le_add hS1 hS2)
        _ ≤ C_one * Real.sqrt Y * (X : ℝ) ^ η := by
          dsimp only [C_one]
          have hnn : 0 ≤ Real.sqrt Y * (X : ℝ) ^ η := by positivity
          linarith
        _ ≤ C * Real.sqrt Y * (X : ℝ) ^ ν := by
          have hle : C_one ≤ C := le_max_right _ _
          have hC1_nn : 0 ≤ C_one := by dsimp [C_one]; positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg Y))
            hXη_le_ν (Real.rpow_nonneg hXpos.le _) (by positivity)
    · -- CASE 2: `d₀ ≠ 1 ∧ ¬d₀.Prime` (`p₁ * p₂ = d₀`, at most 2 pairs)
      have hsub : P_all ⊆ ((Finset.Icc 1 d₀).product (Finset.Icc 1 d₀)).filter
          (fun p => p.1.Prime ∧ p.2.Prime ∧ p.1 * p.2 = d₀) := by
        intro p hp
        simp only [P_all, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at hp ⊢
        obtain ⟨_, hp1, hp2, hdvd, _⟩ := hp
        have heq := dvd_prime_mul_eq_of_not_one_not_prime hd1 hdpr hp1 hp2 hdvd
        have hp1_le : p.1 ≤ d₀ := heq ▸ Nat.le_mul_of_pos_right p.1 hp2.pos
        have hp2_le : p.2 ≤ d₀ := heq ▸ Nat.le_mul_of_pos_left p.2 hp1.pos
        exact ⟨⟨⟨hp1.one_le, hp1_le⟩, ⟨hp2.one_le, hp2_le⟩⟩, hp1, hp2, heq.symm⟩
      have hcard : P_all.card ≤ 2 :=
        (Finset.card_le_card hsub).trans (card_prime_pairs_mul_eq d₀ hd₀_pos)
      have hbd : ‖∑ p ∈ P_all, χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)‖ ≤ 2 := by
        calc
          _ ≤ ∑ p ∈ P_all, ‖χ ((((p.1 * p.2) / d₀ : ℕ) : ZMod q)) * phase t ((p.1 * p.2) / d₀)‖ :=
            norm_sum_le _ _
          _ ≤ ∑ _p ∈ P_all, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro p _
            rw [norm_mul, norm_phase, mul_one]
            exact norm_dirichlet_le_one χ _
          _ = (P_all.card : ℝ) := by simp
          _ ≤ 2 := by exact_mod_cast hcard
      have h4 : (2 : ℝ) ≤ C_one * Real.sqrt Y * (X : ℝ) ^ ν := by
        have hC1_ge4 : (4 : ℝ) ≤ C_one := by dsimp [C_one]; linarith
        calc
          (2 : ℝ) = 4 * (1 / 2) := by norm_num
          _ ≤ 4 * Real.sqrt Y := by nlinarith [hsqrtY_lb]
          _ ≤ C_one * Real.sqrt Y := mul_le_mul_of_nonneg_right hC1_ge4 (Real.sqrt_nonneg Y)
          _ ≤ C_one * Real.sqrt Y * (X : ℝ) ^ ν := le_mul_of_one_le_right (by positivity) hXν_ge1
      calc
        _ ≤ (2 : ℝ) := hbd
        _ ≤ C_one * Real.sqrt Y * (X : ℝ) ^ ν := h4
        _ ≤ C * Real.sqrt Y * (X : ℝ) ^ ν := by
          have hle : C_one ≤ C := le_max_right _ _
          gcongr
