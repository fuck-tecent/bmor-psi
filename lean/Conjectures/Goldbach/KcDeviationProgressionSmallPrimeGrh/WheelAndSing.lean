import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeGrh.WheelAndSingular

/-!
# Progression Wheel & Singular Series Helpers for `KcDeviationProgressionSmallPrimeGrh`

Provides:
1. Canonical even-modulus reduction for `(Even n ∧ d ∣ n - a)` to `n % d0 = r0` with `2 ∣ d0`, `Even r0`.
2. Squarefree coprime lift `Q_lift d0 z = ∏_{p ≤ z, p ∤ d0} p`, `D = d0 * Q_lift d0 z`.
3. Product formula `SD_fn D b`, exact lift average `∑_{b ≡ r0 (d0)} SD_fn D b = Q * SD_fn d0 r0`,
   and second-moment lift bound `∑_{b ≡ r0 (d0)} SD_fn D b ^ 2 ≤ exp 8 * Q * SD_fn d0 r0 ^ 2`.
4. Exact cardinality of the Goldbach residue class set `GV_prog D b sgn` in terms of `SD_fn D b`.
5. Pointwise bounds `C2 * SD_fn d0 r0 ≤ S n`, `S n ≤ SD_fn d0 r0 * sing_cop d0 n`,
   and `|S n - SD_fn D n| ≤ S n * (4 * sigmaD D n + 8 / z)`.
6. Mean-square singular-series truncation bound on the progression `n ≡ r0 (mod d0)` (Piece 3).
-/

namespace KcProgGrh

open Finset Real KcDev.SingularWheel
open scoped BigOperators Classical

noncomputable section

/-- Singular-series finite product `S_D(b)` matching `KcDeviationProgressionComparison`. -/
def SD_fn (D : ℕ) (b : ℤ) : ℝ :=
  (∏ l ∈ D.primeFactors.filter (fun q : ℕ => (q : ℤ) ∣ b), ((l : ℝ) / ((l : ℝ) - 1))) *
  (∏ l ∈ D.primeFactors.filter (fun q : ℕ => ¬ ((q : ℤ) ∣ b)), (1 - 1 / ((l : ℝ) - 1) ^ 2))

/-- Local factor of `SD_fn` at a prime `l`. -/
def SD_loc (l : ℕ) (b : ℤ) : ℝ :=
  if (l : ℤ) ∣ b then (l : ℝ) / ((l : ℝ) - 1) else 1 - 1 / ((l : ℝ) - 1) ^ 2

lemma SD_fn_eq_prod_loc (D : ℕ) (b : ℤ) :
    SD_fn D b = ∏ l ∈ D.primeFactors, SD_loc l b := by
  unfold SD_fn SD_loc
  rw [← Finset.prod_filter_mul_prod_filter_not D.primeFactors (fun q : ℕ => (q : ℤ) ∣ b)]
  congr 1
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [if_pos (Finset.mem_filter.mp hl).2]
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [if_neg (Finset.mem_filter.mp hl).2]

lemma SD_loc_pos {l : ℕ} (hl : Nat.Prime l) (b : ℤ) (h2 : l = 2 → (2 : ℤ) ∣ b) :
    0 < SD_loc l b := by
  unfold SD_loc
  by_cases hlb : (l : ℤ) ∣ b
  · rw [if_pos hlb]
    have hl2 : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl.two_le
    exact div_pos (by linarith) (by linarith)
  · rw [if_neg hlb]
    have hne2 : l ≠ 2 := fun h => hlb (h ▸ h2 h)
    have hl3 : (3 : ℝ) ≤ (l : ℝ) := by
      have := hl.two_le
      exact_mod_cast (show 3 ≤ l by omega)
    have hsq : (4 : ℝ) ≤ ((l : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv : 1 / ((l : ℝ) - 1) ^ 2 < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    linarith

lemma SD_fn_pos {D : ℕ} {b : ℤ} (hb : Even b) : 0 < SD_fn D b := by
  rw [SD_fn_eq_prod_loc]
  refine Finset.prod_pos fun l hl => SD_loc_pos (Nat.prime_of_mem_primeFactors hl) b (fun _ => ?_)
  rcases hb with ⟨k, rfl⟩
  exact ⟨k, by ring⟩

lemma SD_fn_nonneg {D : ℕ} {b : ℤ} (hb : Even b) : 0 ≤ SD_fn D b := (SD_fn_pos hb).le

lemma SD_fn_eq_of_dvd_sub {D : ℕ} {b1 b2 : ℤ} (h : (D : ℤ) ∣ b1 - b2) :
    SD_fn D b1 = SD_fn D b2 := by
  rw [SD_fn_eq_prod_loc, SD_fn_eq_prod_loc]
  refine Finset.prod_congr rfl fun l hl => ?_
  have hlD : (l : ℤ) ∣ (D : ℤ) := by exact_mod_cast Nat.dvd_of_mem_primeFactors hl
  have hdiff : (l : ℤ) ∣ b1 - b2 := dvd_trans hlD h
  have hiff : (l : ℤ) ∣ b1 ↔ (l : ℤ) ∣ b2 := by
    constructor
    · intro h1
      have : b2 = b1 - (b1 - b2) := by ring
      rw [this]; exact dvd_sub h1 hdiff
    · intro h2
      have : b1 = b2 + (b1 - b2) := by ring
      rw [this]; exact dvd_add h2 hdiff
  unfold SD_loc
  rw [if_congr hiff rfl rfl]

lemma SD_fn_eq_of_mod_eq {D n r : ℕ} (h : n % D = r % D) :
    SD_fn D (n : ℤ) = SD_fn D (r : ℤ) := by
  apply SD_fn_eq_of_dvd_sub
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [← ZMod.natCast_mod n D, ← ZMod.natCast_mod r D, h, sub_self]

lemma SD_fn_mul_coprime {d0 Q : ℕ} (hd0 : 0 < d0) (hQ : 0 < Q) (hcop : Nat.Coprime d0 Q) (b : ℤ) :
    SD_fn (d0 * Q) b = SD_fn d0 b * SD_fn Q b := by
  rw [SD_fn_eq_prod_loc, SD_fn_eq_prod_loc, SD_fn_eq_prod_loc]
  rw [Nat.primeFactors_mul hd0.ne' hQ.ne']
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 : p ∣ d0 := Nat.dvd_of_mem_primeFactors hp1
  have h2 : p ∣ Q := Nat.dvd_of_mem_primeFactors hp2
  have hgcd : p ∣ Nat.gcd d0 Q := Nat.dvd_gcd h1 h2
  rw [hcop.gcd_eq_one] at hgcd
  exact (Nat.prime_of_mem_primeFactors hp1).ne_one (Nat.dvd_one.mp hgcd)

lemma SD_fn_one (b : ℤ) : SD_fn 1 b = 1 := by
  rw [SD_fn_eq_prod_loc]; simp

lemma SD_fn_prime {p : ℕ} (hp : Nat.Prime p) (b : ℤ) : SD_fn p b = SD_loc p b := by
  rw [SD_fn_eq_prod_loc, hp.primeFactors]; simp

/-- Coprime squarefree lift `Q_lift d0 z = ∏_{p ≤ z, p ∤ d0} p`. -/
def Q_lift (d0 z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range (z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ d0), p

lemma Q_lift_pos (d0 z : ℕ) : 0 < Q_lift d0 z :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.1.pos

lemma Q_lift_primeFactors (d0 z : ℕ) :
    (Q_lift d0 z).primeFactors = (Finset.range (z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ d0) :=
  Nat.primeFactors_prod fun _ hp => (Finset.mem_filter.mp hp).2.1

lemma Q_lift_squarefree (d0 z : ℕ) : Squarefree (Q_lift d0 z) := by
  have hfac := Q_lift_primeFactors d0 z
  have hprod : ∏ p ∈ (Q_lift d0 z).primeFactors, p = Q_lift d0 z := by
    rw [hfac]; rfl
  rw [← hprod]
  exact Nat.squarefree_prod_primeFactors (Q_lift d0 z)

lemma Q_lift_coprime (d0 z : ℕ) : Nat.Coprime d0 (Q_lift d0 z) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpd0 : p ∣ d0 := dvd_trans hpg (Nat.gcd_dvd_left d0 _)
  have hpQ : p ∣ Q_lift d0 z := dvd_trans hpg (Nat.gcd_dvd_right d0 _)
  have hmem : p ∈ (Q_lift d0 z).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpQ, (Q_lift_pos d0 z).ne'⟩
  rw [Q_lift_primeFactors] at hmem
  exact (Finset.mem_filter.mp hmem).2.2 hpd0

lemma Q_lift_le_V (d0 z : ℕ) : Q_lift d0 z ≤ V z := by
  rw [V_eq_prod_primesLE]
  unfold Q_lift
  have hsub : (Finset.range (z + 1)).filter (fun p => Nat.Prime p ∧ ¬ p ∣ d0) ⊆ z.primesLE := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hplt, hpr, _⟩
    rw [Finset.mem_range] at hplt
    exact Nat.mem_primesLE.mpr ⟨by omega, hpr⟩
  refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_le

lemma prime_dvd_mul_Q_lift {d0 z l : ℕ} (hl : Nat.Prime l) (hlz : l ≤ z) :
    l ∣ d0 * Q_lift d0 z := by
  by_cases hld : l ∣ d0
  · exact dvd_mul_of_dvd_left hld _
  · refine dvd_mul_of_dvd_right ?_ d0
    unfold Q_lift
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hl, hld⟩)

lemma odd_of_two_dvd_coprime {d0 Q : ℕ} (h2 : 2 ∣ d0) (hcop : Nat.Coprime d0 Q) : ¬ (2 ∣ Q) := by
  intro h2Q
  have h2g : 2 ∣ Nat.gcd d0 Q := Nat.dvd_gcd h2 h2Q
  rw [hcop.gcd_eq_one] at h2g
  exact absurd (Nat.le_of_dvd one_pos h2g) (by decide)

/-! ### Exact first moment and second moment of `SD_fn` over a coprime squarefree lift -/

lemma sum_SD_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    ∑ r ∈ Finset.range p, SD_loc p (r : ℤ) = (p : ℝ) := by
  have hp0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  rw [← Finset.add_sum_erase _ _ hp0]
  have h0 : SD_loc p ((0 : ℕ) : ℤ) = (p : ℝ) / ((p : ℝ) - 1) := by
    unfold SD_loc; simp
  have hrest : ∀ r ∈ (Finset.range p).erase 0,
      SD_loc p (r : ℤ) = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hr0, hrp⟩
    rw [Finset.mem_range] at hrp
    unfold SD_loc
    have hndvd : ¬ ((p : ℤ) ∣ (r : ℤ)) := by
      intro hd
      have hdn : p ∣ r := Int.ofNat_dvd.mp hd
      have := Nat.le_of_dvd (by omega) hdn
      omega
    rw [if_neg hndvd]
  rw [h0, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hp0,
    Finset.card_range, nsmul_eq_mul]
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hcast]
  field_simp [h1]
  ring

lemma sum_SD_sq_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    ∑ r ∈ Finset.range p, (SD_loc p (r : ℤ)) ^ 2 ≤ (p : ℝ) * (1 + 4 / (p : ℝ) ^ 2) := by
  have hp0 : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  rw [← Finset.add_sum_erase _ _ hp0]
  have h0 : SD_loc p ((0 : ℕ) : ℤ) = (p : ℝ) / ((p : ℝ) - 1) := by
    unfold SD_loc; simp
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  have hrest : ∀ r ∈ (Finset.range p).erase 0, (SD_loc p (r : ℤ)) ^ 2 ≤ 1 := by
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hr0, hrp⟩
    rw [Finset.mem_range] at hrp
    unfold SD_loc
    have hndvd : ¬ ((p : ℤ) ∣ (r : ℤ)) := by
      intro hd
      have := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hd)
      omega
    rw [if_neg hndvd]
    have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hdiv0 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    have hdiv1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith
  have hsum_le : ∑ r ∈ (Finset.range p).erase 0, (SD_loc p (r : ℤ)) ^ 2 ≤ ((p - 1 : ℕ) : ℝ) := by
    calc _ ≤ ∑ _r ∈ (Finset.range p).erase 0, (1 : ℝ) := Finset.sum_le_sum hrest
      _ = ((p - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hp0, Finset.card_range, nsmul_eq_mul, mul_one]
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [h0]
  rw [hcast] at hsum_le
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have halg : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 + ((p : ℝ) - 1) ≤ (p : ℝ) * (1 + 4 / (p : ℝ) ^ 2) := by
    have hdiff : (p : ℝ) * (1 + 4 / (p : ℝ) ^ 2) - (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 + ((p : ℝ) - 1)) =
        (2 * (p : ℝ) ^ 2 - 7 * (p : ℝ) + 4) / ((p : ℝ) * ((p : ℝ) - 1) ^ 2) := by
      field_simp [h1, hp_pos.ne']
      ring
    have hnum : 0 ≤ 2 * (p : ℝ) ^ 2 - 7 * (p : ℝ) + 4 := by nlinarith
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) ^ 2 := by positivity
    linarith [div_nonneg hnum hden.le]
  linarith

lemma sum_SD_sqfree_odd {Q : ℕ} (hQ : 0 < Q) (hsq : Squarefree Q) (hodd : ¬ 2 ∣ Q) :
    ∑ r ∈ Finset.range Q, SD_fn Q (r : ℤ) = (Q : ℝ) := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    rcases Nat.eq_or_lt_of_le (show 1 ≤ Q by omega) with rfl | hQgt1
    · simp [SD_fn_one]
    · obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd (by omega : Q ≠ 1)
      rcases hpQ with ⟨m, rfl⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hQ)
      have hp2 : 2 < p := by
        have := hp.two_le
        have hne2 : p ≠ 2 := fun h => hodd (h ▸ dvd_mul_right 2 m)
        omega
      have hcop : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hsq_dvd : p * p ∣ p * m := mul_dvd_mul_left p hpm
        exact hp.not_isUnit (hsq p hsq_dvd)
      have hsqm : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m p)
      have hoddm : ¬ 2 ∣ m := fun h => hodd (dvd_mul_of_dvd_right h p)
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      have him : ∑ s ∈ Finset.range m, SD_fn m (s : ℤ) = (m : ℝ) := ih m hm_lt hm_pos hsqm hoddm
      have hbij : ∑ r ∈ Finset.range (p * m), SD_fn (p * m) (r : ℤ) =
          (∑ u ∈ Finset.range p, SD_loc p (u : ℤ)) * (∑ v ∈ Finset.range m, SD_fn m (v : ℤ)) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun r _ => (r % p, r % m)) ?_ ?_ ?_ ?_
        · intro r _
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hp.pos),
            Finset.mem_range.mpr (Nat.mod_lt r hm_pos)⟩
        · intro r1 hr1 r2 hr2 heq
          have h1 : r1 % p = r2 % p := congrArg Prod.fst heq
          have h2 : r1 % m = r2 % m := congrArg Prod.snd heq
          have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
          rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1),
            Nat.mod_eq_of_lt (Finset.mem_range.mp hr2)] at hmod
          exact hmod
        · intro uv huv
          rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
          rw [Finset.mem_range] at hu hv
          let x := (Nat.chineseRemainder hcop uv.1 uv.2).1 % (p * m)
          refine ⟨x, Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos hm_pos)), ?_⟩
          have hx := (Nat.chineseRemainder hcop uv.1 uv.2).2
          ext
          · change x % p = uv.1
            have h1 : x % p = (Nat.chineseRemainder hcop uv.1 uv.2).1 % p :=
              Nat.mod_mod_of_dvd _ (dvd_mul_right p m)
            rw [h1, hx.1, Nat.mod_eq_of_lt hu]
          · change x % m = uv.2
            have h2 : x % m = (Nat.chineseRemainder hcop uv.1 uv.2).1 % m :=
              Nat.mod_mod_of_dvd _ (dvd_mul_left m p)
            rw [h2, hx.2, Nat.mod_eq_of_lt hv]
        · intro r _
          rw [SD_fn_mul_coprime hp.pos hm_pos hcop, SD_fn_prime hp,
            ← SD_fn_prime hp, SD_fn_eq_of_mod_eq (Nat.mod_mod r p).symm, SD_fn_prime hp,
            SD_fn_eq_of_mod_eq (Nat.mod_mod r m).symm]
      rw [hbij, sum_SD_prime hp hp2, him]; push_cast; ring

lemma sum_SD_sq_sqfree_odd {Q : ℕ} (hQ : 0 < Q) (hsq : Squarefree Q) (hodd : ¬ 2 ∣ Q) :
    ∑ r ∈ Finset.range Q, (SD_fn Q (r : ℤ)) ^ 2 ≤
      (Q : ℝ) * ∏ p ∈ Q.primeFactors, (1 + 4 / (p : ℝ) ^ 2) := by
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    rcases Nat.eq_or_lt_of_le (show 1 ≤ Q by omega) with rfl | hQgt1
    · simp [SD_fn_one]
    · obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd (by omega : Q ≠ 1)
      rcases hpQ with ⟨m, rfl⟩
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hQ)
      have hp2 : 2 < p := by
        have := hp.two_le
        have hne2 : p ≠ 2 := fun h => hodd (h ▸ dvd_mul_right 2 m)
        omega
      have hcop : Nat.Coprime p m := by
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        exact hp.not_isUnit (hsq p (mul_dvd_mul_left p hpm))
      have hsqm : Squarefree m := hsq.squarefree_of_dvd (dvd_mul_left m p)
      have hoddm : ¬ 2 ∣ m := fun h => hodd (dvd_mul_of_dvd_right h p)
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos hp.one_lt
      have him := ih m hm_lt hm_pos hsqm hoddm
      have hbij : ∑ r ∈ Finset.range (p * m), (SD_fn (p * m) (r : ℤ)) ^ 2 =
          (∑ u ∈ Finset.range p, (SD_loc p (u : ℤ)) ^ 2) *
          (∑ v ∈ Finset.range m, (SD_fn m (v : ℤ)) ^ 2) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun r _ => (r % p, r % m)) ?_ ?_ ?_ ?_
        · intro r _
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hp.pos),
            Finset.mem_range.mpr (Nat.mod_lt r hm_pos)⟩
        · intro r1 hr1 r2 hr2 heq
          have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
            ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
          rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hr1),
            Nat.mod_eq_of_lt (Finset.mem_range.mp hr2)] at hmod
          exact hmod
        · intro uv huv
          rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
          rw [Finset.mem_range] at hu hv
          let x := (Nat.chineseRemainder hcop uv.1 uv.2).1 % (p * m)
          refine ⟨x, Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos hm_pos)), ?_⟩
          have hx := (Nat.chineseRemainder hcop uv.1 uv.2).2
          ext
          · change x % p = uv.1
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right p m), hx.1, Nat.mod_eq_of_lt hu]
          · change x % m = uv.2
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m p), hx.2, Nat.mod_eq_of_lt hv]
        · intro r _
          rw [SD_fn_mul_coprime hp.pos hm_pos hcop, mul_pow, SD_fn_prime hp,
            ← SD_fn_prime hp, SD_fn_eq_of_mod_eq (Nat.mod_mod r p).symm, SD_fn_prime hp,
            SD_fn_eq_of_mod_eq (Nat.mod_mod r m).symm]
      have hpf : (p * m).primeFactors = insert p m.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hm_pos.ne', hp.primeFactors, Finset.singleton_union]
      have hp_not_mem : p ∉ m.primeFactors := by
        intro hmem
        exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hmem)
      rw [hbij, hpf, Finset.prod_insert hp_not_mem]
      have h1 := sum_SD_sq_prime hp hp2
      have hnn1 : 0 ≤ ∑ v ∈ Finset.range m, (SD_fn m (v : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ (p : ℝ) * (1 + 4 / (p : ℝ) ^ 2) := by positivity
      calc _ ≤ ((p : ℝ) * (1 + 4 / (p : ℝ) ^ 2)) *
              ((m : ℝ) * ∏ q ∈ m.primeFactors, (1 + 4 / (q : ℝ) ^ 2)) :=
            mul_le_mul h1 him hnn1 hnn2
        _ = ((p * m : ℕ) : ℝ) * ((1 + 4 / (p : ℝ) ^ 2) *
              ∏ q ∈ m.primeFactors, (1 + 4 / (q : ℝ) ^ 2)) := by push_cast; ring

lemma prod_one_add_four_div_sq_le (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    ∏ p ∈ s, (1 + 4 / (p : ℝ) ^ 2) ≤ Real.exp 8 := by
  by_cases hemp : s = ∅
  · subst hemp; simp [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 8)]
  · let M := s.sup id
    have hsub : s ⊆ Finset.Icc 1 M := fun p hp =>
      Finset.mem_Icc.mpr ⟨hs p hp, Finset.le_sup (f := id) hp⟩
    calc ∏ p ∈ s, (1 + 4 / (p : ℝ) ^ 2)
        ≤ ∏ p ∈ s, Real.exp (4 / (p : ℝ) ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp (4 / (p : ℝ) ^ 2)])
      _ = Real.exp (4 * ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ^ 2) := by
          rw [← Real.exp_sum]; congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ Real.exp (4 * ∑ p ∈ Finset.Icc 1 M, (1 : ℝ) / (p : ℝ) ^ 2) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ Real.exp 8 := by
          apply Real.exp_le_exp.mpr
          linarith [sum_inv_sq_Icc_le M]

lemma sum_SD_over_lift {d0 Q r0 : ℕ} (hd0 : 0 < d0) (hQ : 0 < Q) (hcop : Nat.Coprime d0 Q)
    (hsq : Squarefree Q) (hodd : ¬ 2 ∣ Q) (hr0 : r0 < d0) :
    ∑ b ∈ (Finset.range (d0 * Q)).filter (fun b => b % d0 = r0), SD_fn (d0 * Q) (b : ℤ) =
      (Q : ℝ) * SD_fn d0 (r0 : ℤ) := by
  have hbij : ∑ b ∈ (Finset.range (d0 * Q)).filter (fun b => b % d0 = r0), SD_fn (d0 * Q) (b : ℤ) =
      SD_fn d0 (r0 : ℤ) * ∑ r ∈ Finset.range Q, SD_fn Q (r : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => b % Q) ?_ ?_ ?_ ?_
    · intro b _; exact Finset.mem_range.mpr (Nat.mod_lt b hQ)
    · intro b1 hb1 b2 hb2 heq
      rcases Finset.mem_filter.mp hb1 with ⟨hb1r, hb1m⟩
      rcases Finset.mem_filter.mp hb2 with ⟨hb2r, hb2m⟩
      have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hb1m.trans hb2m.symm, heq⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hb1r),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hb2r)] at hmod
      exact hmod
    · intro r hr
      rw [Finset.mem_range] at hr
      let x := (Nat.chineseRemainder hcop r0 r).1 % (d0 * Q)
      have hx := (Nat.chineseRemainder hcop r0 r).2
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hd0 hQ)), ?_⟩, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d0 Q), hx.1, Nat.mod_eq_of_lt hr0]
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left Q d0), hx.2, Nat.mod_eq_of_lt hr]
    · intro b hb
      have hbm := (Finset.mem_filter.mp hb).2
      rw [SD_fn_mul_coprime hd0 hQ hcop,
        SD_fn_eq_of_mod_eq (hbm.trans (Nat.mod_eq_of_lt hr0).symm),
        SD_fn_eq_of_mod_eq (Nat.mod_mod b Q).symm]
  rw [hbij, sum_SD_sqfree_odd hQ hsq hodd, mul_comm]

lemma sum_SD_sq_over_lift {d0 Q r0 : ℕ} (hd0 : 0 < d0) (hQ : 0 < Q) (hcop : Nat.Coprime d0 Q)
    (hsq : Squarefree Q) (hodd : ¬ 2 ∣ Q) (hr0 : r0 < d0) :
    ∑ b ∈ (Finset.range (d0 * Q)).filter (fun b => b % d0 = r0), (SD_fn (d0 * Q) (b : ℤ)) ^ 2 ≤
      Real.exp 8 * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 := by
  have hbij : ∑ b ∈ (Finset.range (d0 * Q)).filter (fun b => b % d0 = r0), (SD_fn (d0 * Q) (b : ℤ)) ^ 2 =
      (SD_fn d0 (r0 : ℤ)) ^ 2 * ∑ r ∈ Finset.range Q, (SD_fn Q (r : ℤ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b _ => b % Q) ?_ ?_ ?_ ?_
    · intro b _; exact Finset.mem_range.mpr (Nat.mod_lt b hQ)
    · intro b1 hb1 b2 hb2 heq
      rcases Finset.mem_filter.mp hb1 with ⟨hb1r, hb1m⟩
      rcases Finset.mem_filter.mp hb2 with ⟨hb2r, hb2m⟩
      have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hb1m.trans hb2m.symm, heq⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hb1r),
        Nat.mod_eq_of_lt (Finset.mem_range.mp hb2r)] at hmod
      exact hmod
    · intro r hr
      rw [Finset.mem_range] at hr
      let x := (Nat.chineseRemainder hcop r0 r).1 % (d0 * Q)
      have hx := (Nat.chineseRemainder hcop r0 r).2
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hd0 hQ)), ?_⟩, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right d0 Q), hx.1, Nat.mod_eq_of_lt hr0]
      · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left Q d0), hx.2, Nat.mod_eq_of_lt hr]
    · intro b hb
      have hbm := (Finset.mem_filter.mp hb).2
      rw [SD_fn_mul_coprime hd0 hQ hcop, mul_pow,
        SD_fn_eq_of_mod_eq (hbm.trans (Nat.mod_eq_of_lt hr0).symm),
        SD_fn_eq_of_mod_eq (Nat.mod_mod b Q).symm]
  rw [hbij]
  have h1 := sum_SD_sq_sqfree_odd hQ hsq hodd
  have h2 := prod_one_add_four_div_sq_le Q.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)
  have h3 : ∑ r ∈ Finset.range Q, (SD_fn Q (r : ℤ)) ^ 2 ≤ Real.exp 8 * (Q : ℝ) := by
    calc _ ≤ (Q : ℝ) * ∏ p ∈ Q.primeFactors, (1 + 4 / (p : ℝ) ^ 2) := h1
      _ ≤ (Q : ℝ) * Real.exp 8 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Q)
      _ = Real.exp 8 * (Q : ℝ) := by ring
  calc (SD_fn d0 (r0 : ℤ)) ^ 2 * ∑ r ∈ Finset.range Q, (SD_fn Q (r : ℤ)) ^ 2
      ≤ (SD_fn d0 (r0 : ℤ)) ^ 2 * (Real.exp 8 * (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    _ = Real.exp 8 * (Q : ℝ) * (SD_fn d0 (r0 : ℤ)) ^ 2 := by ring

/-! ### Relationship between `SD_fn`, `Sq`, `GV_prog`, and `S` -/

/-- Exact relation `Sq D b = SD_fn D b` for any `0 < D` and `b : ℕ` (when `2 ∣ D → Even b`). -/
lemma Sq_eq_SD_fn {D : ℕ} (hD : 0 < D) (b : ℕ) :
    Sq D b = SD_fn D (b : ℤ) := by
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    rcases Nat.eq_or_lt_of_le (show 1 ≤ D by omega) with rfl | hDgt1
    · unfold Sq; rw [goldbachCoprimeCount_one, SD_fn_one]; simp
    · obtain ⟨p, hp, hpD⟩ := Nat.exists_prime_and_dvd (by omega : D ≠ 1)
      let k := D.factorization p
      have hk_pos : 1 ≤ k := (Nat.Prime.dvd_iff_one_le_factorization hp hD.ne').mp hpD
      let m := D / p ^ k
      have hm_eq : D = p ^ k * m := (Nat.ordProj_mul_ordCompl_eq_self D p).symm
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at hm_eq; omega)
      have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hD.ne').pow_left k
      have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
      -- First prove `Sq (p^k) b = SD_loc p b`
      have hSq_pk : Sq (p ^ k) b = SD_loc p (b : ℤ) := by
        haveI : NeZero (p ^ k) := ⟨hpk_pos.ne'⟩
        haveI : NeZero p := ⟨hp.ne_zero⟩
        have hcnt : goldbachCoprimeCount b (p ^ k) = p ^ (k - 1) * goldbachCoprimeCount b p := by
          rw [goldbachCoprimeCount_eq_card, goldbachCoprimeCount_eq_card]
          have heq1 : (goldbachUnitSet (p ^ k) b).card =
              ((Finset.range (p ^ k)).filter (fun c => Nat.Coprime c p ∧ Nat.Coprime ((b + p ^ k - c) % p) p)).card := by
            refine Finset.card_bij (fun c _ => c.val) ?_ ?_ ?_
            · intro c hc
              rw [mem_goldbachUnitSet] at hc
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c.val_lt, ?_, ?_⟩
              · exact ((zmod_isUnit_iff_coprime_val c).mp hc.1).coprime_dvd_right (dvd_pow_self p (by omega))
              · have h2 := ((zmod_isUnit_iff_coprime_val _).mp hc.2).coprime_dvd_right (dvd_pow_self p (by omega))
                have hmod_eq : ((b : ZMod (p ^ k)) - c).val % p = (b + p ^ k - c.val) % p := by
                  have hz : (((((b : ZMod (p ^ k)) - c).val : ℕ) : ZMod p)) = (((b + p ^ k - c.val : ℕ) : ZMod p)) := by
                    have h1 : (((((b : ZMod (p ^ k)) - c).val : ℕ) : ZMod (p ^ k))) = (b : ZMod (p ^ k)) - c :=
                      ZMod.natCast_zmod_val _
                    have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) h1
                    simp only [map_natCast, map_sub] at hcast
                    rw [hcast, Nat.cast_sub (by have := c.val_lt; omega)]
                    push_cast
                    rw [ZMod.natCast_self, zero_pow (by omega), add_zero]
                    have hc_cast : ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) c = (c.val : ZMod p) := by
                      have hcv : (c.val : ZMod (p ^ k)) = c := ZMod.natCast_zmod_val c
                      have := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) hcv
                      simpa only [map_natCast] using this.symm
                    rw [hc_cast]
                  have hv := congrArg ZMod.val hz
                  rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
                rw [← hmod_eq, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
                exact h2.symm.gcd_eq_one
            · intro c1 _ c2 _ h; exact ZMod.val_injective _ h
            · intro c hc
              rcases Finset.mem_filter.mp hc with ⟨hclt, hc1, hc2⟩
              rw [Finset.mem_range] at hclt
              refine ⟨(c : ZMod (p ^ k)), ?_, ZMod.val_natCast_of_lt hclt⟩
              rw [mem_goldbachUnitSet, zmod_isUnit_iff_coprime_val, zmod_isUnit_iff_coprime_val,
                ZMod.val_natCast_of_lt hclt]
              refine ⟨hc1.pow_right k, ?_⟩
              have hval_mod : (((b : ZMod (p ^ k)) - (c : ZMod (p ^ k))).val) % p = (b + p ^ k - c) % p := by
                have hz : (((((b : ZMod (p ^ k)) - (c : ZMod (p ^ k))).val : ℕ) : ZMod p)) =
                    (((b + p ^ k - c : ℕ) : ZMod p)) := by
                  have h1 : (((((b : ZMod (p ^ k)) - (c : ZMod (p ^ k))).val : ℕ) : ZMod (p ^ k))) =
                      (b : ZMod (p ^ k)) - (c : ZMod (p ^ k)) := ZMod.natCast_zmod_val _
                  have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)) h1
                  simp only [map_natCast, map_sub] at hcast
                  rw [hcast, Nat.cast_sub (by omega)]
                  push_cast
                  rw [ZMod.natCast_self, zero_pow (by omega), add_zero]
                have hv := congrArg ZMod.val hz
                rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
              have hcp : Nat.Coprime ((b : ZMod (p ^ k)) - (c : ZMod (p ^ k))).val p := by
                rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hval_mod]
                exact hc2.gcd_eq_one
              exact hcp.pow_right k
          have heq2 : ((Finset.range (p ^ k)).filter (fun c => Nat.Coprime c p ∧ Nat.Coprime ((b + p ^ k - c) % p) p)).card =
              p ^ (k - 1) * ((Finset.range p).filter (fun r => Nat.Coprime r p ∧ Nat.Coprime ((b + p - r) % p) p)).card := by
            have hprod_eq : p ^ k = p ^ (k - 1) * p := by
              rw [← pow_succ, Nat.sub_add_cancel hk_pos]
            rw [← Finset.card_range (p ^ (k - 1)), ← Finset.card_product]
            refine Finset.card_bij (fun c _ => (c / p, c % p)) ?_ ?_ ?_
            · intro c hc
              rcases Finset.mem_filter.mp hc with ⟨hclt, hc1, hc2⟩
              rw [Finset.mem_range] at hclt
              refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [← hprod_eq]; exact hclt)),
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c hp.pos), ?_, ?_⟩⟩
              · rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]; exact hc1.symm.gcd_eq_one
              · have hmeq : (b + p - c % p) % p = (b + p ^ k - c) % p := by
                  have hz : (((b + p - c % p : ℕ) : ZMod p)) = (((b + p ^ k - c : ℕ) : ZMod p)) := by
                    rw [Nat.cast_sub (by have := Nat.mod_lt c hp.pos; omega),
                      Nat.cast_sub (by omega)]
                    push_cast
                    rw [ZMod.natCast_self, zero_pow (by omega), add_zero, ZMod.natCast_mod]
                  have hv := congrArg ZMod.val hz
                  rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
                rwa [hmeq]
            · intro c1 _ c2 _ h
              have h1 : c1 / p = c2 / p := congrArg Prod.fst h
              have h2 : c1 % p = c2 % p := congrArg Prod.snd h
              have e1 := Nat.div_add_mod c1 p
              have e2 := Nat.div_add_mod c2 p
              rw [h1, h2] at e1; omega
            · intro qr hqr
              rcases Finset.mem_product.mp hqr with ⟨hq, hr⟩
              rcases Finset.mem_filter.mp hr with ⟨hrlt, hr1, hr2⟩
              rw [Finset.mem_range] at hq hrlt
              refine ⟨qr.1 * p + qr.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩, ?_⟩
              · have h1 : (qr.1 + 1) * p ≤ p ^ (k - 1) * p := Nat.mul_le_mul_right p hq
                rw [add_mul, one_mul] at h1; omega
              · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec,
                  Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
                exact hr1.gcd_eq_one
              · have hmeq : (b + p ^ k - (qr.1 * p + qr.2)) % p = (b + p - qr.2) % p := by
                  have hz : (((b + p ^ k - (qr.1 * p + qr.2) : ℕ) : ZMod p)) = (((b + p - qr.2 : ℕ) : ZMod p)) := by
                    have hle : qr.1 * p + qr.2 < p ^ k := by
                      have h1 : (qr.1 + 1) * p ≤ p ^ (k - 1) * p := Nat.mul_le_mul_right p hq
                      rw [add_mul, one_mul] at h1; omega
                    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
                    push_cast
                    rw [ZMod.natCast_self, zero_pow (by omega), mul_zero, zero_add, add_zero]
                  have hv := congrArg ZMod.val hz
                  rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
                rwa [hmeq]
              · ext
                · change (qr.1 * p + qr.2) / p = qr.1
                  rw [mul_comm qr.1 p, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hrlt, add_zero]
                · change (qr.1 * p + qr.2) % p = qr.2
                  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrlt]
          have heq3 : ((Finset.range p).filter (fun r => Nat.Coprime r p ∧ Nat.Coprime ((b + p - r) % p) p)).card =
              (goldbachUnitSet p b).card := by
            refine Finset.card_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_
            · intro r hr
              rcases Finset.mem_filter.mp hr with ⟨hrlt, hr1, hr2⟩
              rw [Finset.mem_range] at hrlt
              rw [mem_goldbachUnitSet, zmod_isUnit_iff_coprime_val, zmod_isUnit_iff_coprime_val,
                ZMod.val_natCast_of_lt hrlt]
              refine ⟨hr1, ?_⟩
              have hmeq : ((b : ZMod p) - (r : ZMod p)).val = (b + p - r) % p := by
                have hz : (b : ZMod p) - (r : ZMod p) = (((b + p - r : ℕ) : ZMod p)) := by
                  rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self, add_zero]
                rw [hz, ZMod.val_natCast]
              rwa [hmeq]
            · intro r1 hr1 r2 hr2 h
              have hv := congrArg ZMod.val h
              rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1),
                ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1)] at hv
            · intro c hc
              rw [mem_goldbachUnitSet, zmod_isUnit_iff_coprime_val, zmod_isUnit_iff_coprime_val] at hc
              refine ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c.val_lt, hc.1, ?_⟩, ZMod.natCast_zmod_val c⟩
              have hmeq : (b + p - c.val) % p = ((b : ZMod p) - c).val := by
                have hz : (((b + p - c.val : ℕ) : ZMod p)) = (b : ZMod p) - c := by
                  rw [Nat.cast_sub (by have := c.val_lt; omega)]; push_cast
                  rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
                rw [← ZMod.val_natCast, hz]
              rw [hmeq]; exact hc.2
          rw [heq1, heq2, heq3]
        unfold Sq
        rw [hcnt, Nat.totient_prime_pow hp hk_pos, goldbachCoprimeCount_prime b p hp]
        have hpk_eq : p ^ k = p ^ (k - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          linarith
        have hcast1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
        unfold SD_loc
        by_cases hpb : p ∣ b
        · have hpbZ : (p : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr hpb
          rw [if_pos hpb, if_pos hpbZ, hpk_eq]; push_cast; rw [hcast1]
          field_simp [hp_ne, hp1_ne]
        · have hpbZ : ¬ (p : ℤ) ∣ (b : ℤ) := fun h => hpb (Int.ofNat_dvd.mp h)
          rw [if_neg hpb, if_neg hpbZ, hpk_eq]
          by_cases hp2 : p = 2
          · subst hp2; simp; norm_num
          · have hcast2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
              rw [Nat.cast_sub hp.two_le]; norm_num
            push_cast; rw [hcast1, hcast2]
            field_simp [hp_ne, hp1_ne]; ring
      have hSD_pk : SD_fn (p ^ k) (b : ℤ) = SD_loc p (b : ℤ) := by
        rw [SD_fn_eq_prod_loc, Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors]; simp
      rw [hm_eq]
      have hSq_mul : Sq (p ^ k * m) b = Sq (p ^ k) b * Sq m b := by
        unfold Sq
        rw [goldbachCoprimeCount_mul b (p ^ k) m hcop, Nat.totient_mul hcop]
        push_cast; ring
      rw [hSq_mul, SD_fn_mul_coprime hpk_pos hm_pos hcop, hSq_pk, hSD_pk]
      congr 1
      have hm_lt : m < D := by
        rw [hm_eq]
        exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt (by omega))
      exact ih m hm_lt hm_pos

/-- Cardinality of the Goldbach unit set on `range D` for both signs (`sgn = true` for `b - c`, `false` for `b + c`). -/
def GV_prog (D b : ℕ) (sgn : Bool) : Finset ℕ :=
  (Finset.range D).filter (fun c =>
    Nat.Coprime c D ∧ Nat.Coprime (if sgn then (b + D - c) % D else (b + c) % D) D)

lemma GV_prog_card_eq_SD {D : ℕ} (hD : 0 < D) (b : ℕ) (sgn : Bool) :
    ((GV_prog D b sgn).card : ℝ) = ((D.totient : ℝ) ^ 2 / (D : ℝ)) * SD_fn D (b : ℤ) := by
  haveI : NeZero D := ⟨hD.ne'⟩
  have hcard_eq : (GV_prog D b sgn).card = goldbachCoprimeCount b D := by
    rw [goldbachCoprimeCount_eq_card]
    refine Finset.card_bij (fun c _ => if sgn then (c : ZMod D) else -(c : ZMod D)) ?_ ?_ ?_
    · intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hclt, hc1, hc2⟩
      rw [Finset.mem_range] at hclt
      rw [mem_goldbachUnitSet]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte] at hc2 ⊢
        refine ⟨((ZMod.isUnit_iff_coprime c D).mpr hc1).neg, ?_⟩
        rw [sub_neg_eq_add]
        have hz : (b : ZMod D) + (c : ZMod D) = (((b + c) % D : ℕ) : ZMod D) := by
          rw [ZMod.natCast_mod]; push_cast; rfl
        rw [hz]; exact (ZMod.isUnit_iff_coprime _ D).mpr hc2
      · simp only [↓reduceIte] at hc2 ⊢
        refine ⟨(ZMod.isUnit_iff_coprime c D).mpr hc1, ?_⟩
        have hz : (b : ZMod D) - (c : ZMod D) = (((b + D - c) % D : ℕ) : ZMod D) := by
          rw [ZMod.natCast_mod, Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self, add_zero]
        rw [hz]; exact (ZMod.isUnit_iff_coprime _ D).mpr hc2
    · intro c1 hc1 c2 hc2 heq
      have h1lt := Finset.mem_range.mp (Finset.mem_filter.mp hc1).1
      have h2lt := Finset.mem_range.mp (Finset.mem_filter.mp hc2).1
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_inj] at heq
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
      · simp only [↓reduceIte] at heq
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv
    · intro x hx
      rw [mem_goldbachUnitSet] at hx
      cases sgn
      · refine ⟨(-x).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (-x).val_lt, ?_, ?_⟩, ?_⟩
        · exact (zmod_isUnit_iff_coprime_val (-x)).mp hx.1.neg
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : (((b + (-x).val) % D : ℕ) : ZMod D) = (b : ZMod D) - x := by
            rw [ZMod.natCast_mod]; push_cast; rw [ZMod.natCast_zmod_val, sub_eq_add_neg]
          rw [← ZMod.isUnit_iff_coprime, hz]; exact hx.2
        · simp only [Bool.false_eq_true, ↓reduceIte, ZMod.natCast_zmod_val, neg_neg]
      · refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_, ?_⟩, ?_⟩
        · exact (zmod_isUnit_iff_coprime_val x).mp hx.1
        · simp only [↓reduceIte]
          have hz : (((b + D - x.val) % D : ℕ) : ZMod D) = (b : ZMod D) - x := by
            rw [ZMod.natCast_mod, Nat.cast_sub (by have := x.val_lt; omega)]
            push_cast; rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
          rw [← ZMod.isUnit_iff_coprime, hz]; exact hx.2
        · simp only [↓reduceIte, ZMod.natCast_zmod_val]
  rw [hcard_eq, ← Sq_eq_SD_fn hD b]
  unfold Sq
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hphine : (D.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hD).ne'
  field_simp [hDne, hphine]

/-! ### Comparison between `S n`, `SD_fn d0 b0`, and `SD_fn D n` -/

/-- Odd-prime singular product coprime to `d0`. -/
def sing_cop (d0 n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Tail reciprocal prime sum over primes dividing `n` and not dividing `D`. -/
def sigmaD (D n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ D), (1 : ℝ) / (p : ℝ)

private lemma real_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) hf

private lemma real_prod_le_of_subset {ι : Type*} {s t : Finset ι} {f : ι → ℝ}
    (hst : s ⊆ t) (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ t, i ∉ s → 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.union_sdiff_of_subset hst, Finset.prod_union Finset.disjoint_sdiff]
  refine le_mul_of_one_le_right (Finset.prod_nonneg hf0) (real_one_le_prod fun i hi => ?_)
  have hi' := Finset.mem_sdiff.mp hi
  exact hf1 i hi'.1 hi'.2

lemma sing_cop_ge_one (d0 n : ℕ) : 1 ≤ sing_cop d0 n := by
  unfold sing_cop
  refine real_one_le_prod fun p hp => ?_
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
  rw [one_le_div (by linarith)]; linarith

lemma SD_fn_even_euler {D n : ℕ} (h2D : 2 ∣ D) (hDpos : 0 < D) (heven : Even n) (hn : 0 < n) :
    SD_fn D (n : ℤ) =
      2 * (∏ p ∈ D.primeFactors.filter (fun p => 2 < p), twin p) *
        (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ D),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have h2mem : 2 ∈ D.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2D, hDpos.ne'⟩
  have h2dvd : ((2 : ℕ) : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr (even_iff_two_dvd.mp heven)
  rw [SD_fn_eq_prod_loc, ← Finset.mul_prod_erase D.primeFactors _ h2mem]
  have h2val : SD_loc 2 (n : ℤ) = 2 := by
    unfold SD_loc; rw [if_pos h2dvd]; norm_num
  rw [h2val]
  have herase : D.primeFactors.erase 2 = D.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hne, hpr, hdvd, hDne⟩
      have := hpr.two_le; exact ⟨⟨hpr, hdvd, hDne⟩, by omega⟩
    · rintro ⟨⟨hpr, hdvd, hDne⟩, hgt⟩
      exact ⟨by omega, hpr, hdvd, hDne⟩
  rw [herase]
  have hloc : ∏ p ∈ D.primeFactors.filter (fun p => 2 < p), SD_loc p (n : ℤ) =
      ∏ p ∈ D.primeFactors.filter (fun p => 2 < p),
        (twin p * (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpmem, hp2⟩ := Finset.mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpmem
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have htw : twin p = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by unfold twin; rw [if_pos ⟨hpr, hp2⟩]
    rw [htw]
    unfold SD_loc
    by_cases hpn : p ∣ n
    · have hpnZ : (p : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hpn
      rw [if_pos hpnZ, if_pos hpn]
      field_simp [h1, h2]; ring
    · have hpnZ : ¬ (p : ℤ) ∣ (n : ℤ) := fun h => hpn (Int.ofNat_dvd.mp h)
      rw [if_neg hpnZ, if_neg hpn, mul_one]
  rw [hloc, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨⟨hpr, hpD, _⟩, hgt⟩, hpn⟩
    exact ⟨⟨⟨hpr, hpn, hn.ne'⟩, hgt⟩, hpD⟩
  · rintro ⟨⟨⟨hpr, hpn, _⟩, hgt⟩, hpD⟩
    exact ⟨⟨⟨hpr, hpD, hDpos.ne'⟩, hgt⟩, hpn⟩

lemma C2_le_prod_twin (s : Finset ℕ) : C2 ≤ ∏ p ∈ s, twin p := by
  have h1 : ∏ p ∈ s, twin p = Real.exp (∑ p ∈ s, Real.log (twin p)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => (Real.exp_log (twin_pos p)).symm
  rw [C2_eq_exp_tsum, h1]
  apply Real.exp_le_exp.mpr
  have hle : ∀ p, Real.log (twin p) ≤ 0 := fun p => Real.log_nonpos (twin_pos p).le (twin_le_one p)
  have hsum := summable_log_twin.sum_add_tsum_compl (s := s)
  have htail_le : ∑' p : ↑(s : Set ℕ)ᶜ, Real.log (twin p.1) ≤ 0 :=
    tsum_nonpos fun p => hle p.1
  linarith

lemma prod_twin_le_one (s : Finset ℕ) : ∏ p ∈ s, twin p ≤ 1 := by
  calc ∏ p ∈ s, twin p ≤ ∏ _p ∈ s, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun p _ => (twin_pos p).le) (fun p _ => twin_le_one p)
    _ = 1 := Finset.prod_const_one

lemma SD_fn_ge_two_C2 {d0 : ℕ} {b0 : ℤ} (h2d0 : 2 ∣ d0) (hb0 : Even b0) (hd0 : 0 < d0) :
    2 * C2 ≤ SD_fn d0 b0 := by
  let r0 := Int.toNat (b0 % (d0 : ℤ))
  have hr0_mod : (d0 : ℤ) ∣ ((r0 + d0 : ℕ) : ℤ) - b0 := by
    have hnn : 0 ≤ b0 % (d0 : ℤ) := Int.emod_nonneg b0 (by exact_mod_cast hd0.ne')
    have hto : (r0 : ℤ) = b0 % (d0 : ℤ) := Int.toNat_of_nonneg hnn
    have htoZ : (r0 : ZMod d0) = (b0 : ZMod d0) := by
      have := congrArg (Int.cast (R := ZMod d0)) hto
      simpa [ZMod.intCast_mod] using this
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [htoZ, ZMod.natCast_self, add_zero, sub_self]
  have heven_r : Even (r0 + d0) := by
    have h2 : (2 : ℤ) ∣ ((r0 + d0 : ℕ) : ℤ) := by
      have h1 : (2 : ℤ) ∣ (d0 : ℤ) := by exact_mod_cast h2d0
      have h2b : (2 : ℤ) ∣ b0 := by rcases hb0 with ⟨k, rfl⟩; exact ⟨k, by ring⟩
      have h3 : ((r0 + d0 : ℕ) : ℤ) = b0 + (((r0 + d0 : ℕ) : ℤ) - b0) := by ring
      rw [h3]; exact dvd_add h2b (dvd_trans h1 hr0_mod)
    exact even_iff_two_dvd.mpr (Int.ofNat_dvd.mp h2)
  rw [← SD_fn_eq_of_dvd_sub hr0_mod, SD_fn_even_euler h2d0 hd0 heven_r (by omega)]
  have h1 : C2 ≤ ∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p := C2_le_prod_twin _
  have h2 : 1 ≤ ∏ p ∈ ((r0 + d0).primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine real_one_le_prod fun p hp => ?_
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rw [one_le_div (by linarith)]; linarith
  have hC2_pos := C2_pos
  have hprod_nn : 0 ≤ ∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p :=
    Finset.prod_nonneg fun p _ => (twin_pos p).le
  calc 2 * C2 ≤ 2 * (∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p) := by linarith
    _ ≤ 2 * (∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p) *
          (∏ p ∈ ((r0 + d0).primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
        le_mul_of_one_le_right (by linarith) h2

lemma C2_mul_SD_le_S {d0 n : ℕ} {b0 : ℤ} (h2d0 : 2 ∣ d0) (hd0 : 0 < d0) (heven : Even n) (hn : 0 < n)
    (hdvd : (d0 : ℤ) ∣ (n : ℤ) - b0) :
    C2 * SD_fn d0 b0 ≤ S n := by
  rw [← SD_fn_eq_of_dvd_sub hdvd, SD_fn_even_euler h2d0 hd0 heven hn]
  unfold S
  have htw_le : ∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p ≤ 1 := prod_twin_le_one _
  have hsub : (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0) ⊆
      n.primeFactors.filter (fun p => 2 < p) := Finset.filter_subset _ _
  have hprod_le : ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine real_prod_le_of_subset hsub (fun p hp => ?_) (fun p hp _ => ?_)
    · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact div_nonneg (by linarith) (by linarith)
    · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      rw [one_le_div (by linarith)]; linarith
  have htw_nn : 0 ≤ ∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p :=
    Finset.prod_nonneg fun p _ => (twin_pos p).le
  have hC2_pos := C2_pos
  have hprod_nn : 0 ≤ ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact div_nonneg (by linarith) (by linarith)
  calc C2 * (2 * (∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p) *
          (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)))
      ≤ C2 * (2 * 1 * (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
        gcongr
    _ = 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by ring

lemma S_le_SD_mul_sing_cop {d0 n : ℕ} {b0 : ℤ} (h2d0 : 2 ∣ d0) (hd0 : 0 < d0) (heven : Even n) (hn : 0 < n)
    (hdvd : (d0 : ℤ) ∣ (n : ℤ) - b0) :
    S n ≤ SD_fn d0 b0 * sing_cop d0 n := by
  rw [← SD_fn_eq_of_dvd_sub hdvd, SD_fn_even_euler h2d0 hd0 heven hn]
  have hsplit : n.primeFactors.filter (fun p => 2 < p) =
      (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0) ∪
      n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0))
      (n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
  have hS_split : S n = 2 * C2 * ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
        ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
      (∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0), ((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
    unfold S; conv_lhs => rw [hsplit, Finset.prod_union hdisj]
  rw [hS_split]; unfold sing_cop
  have hC2_le : C2 ≤ ∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p := C2_le_prod_twin _
  have hnn1 : 0 ≤ ∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact div_nonneg (by linarith) (by linarith)
  have hnn2 : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
      exact div_nonneg (by linarith) (by linarith)
  have h1 : 2 * C2 ≤ 2 * ∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p := by linarith
  calc 2 * C2 * ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0), ((p : ℝ) - 1) / ((p : ℝ) - 2)))
      ≤ (2 * ∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p) *
          ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0), ((p : ℝ) - 1) / ((p : ℝ) - 2))) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hnn1 hnn2)
    _ = 2 * (∏ p ∈ d0.primeFactors.filter (fun p => 2 < p), twin p) *
          (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ d0),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0), ((p : ℝ) - 1) / ((p : ℝ) - 2)) := by ring

lemma abs_S_sub_SD_le {d0 z n : ℕ} (hz : 8 ≤ z) (h2d0 : 2 ∣ d0) (hd0 : 0 < d0)
    (heven : Even n) (hn : 0 < n) :
    let D := d0 * Q_lift d0 z
    |S n - SD_fn D (n : ℤ)| ≤ S n * (4 * sigmaD D n + 8 / (z : ℝ)) := by
  intro D
  have hDpos : 0 < D := Nat.mul_pos hd0 (Q_lift_pos d0 z)
  have h2D : 2 ∣ D := dvd_mul_of_dvd_left h2d0 _
  have hz2 : 2 ≤ z := by omega
  have hSpos : 0 < S n := by
    rw [S_eq_two_C2_singular]
    have h1 := CentralSelberg.singular_one_le n
    have hC2 := C2_pos
    nlinarith
  let PD := ∏ p ∈ D.primeFactors.filter (fun p => 2 < p), twin p
  let Pz := ∏ p ∈ z.primesLE.filter (fun p => 2 < p), twin p
  let A := PD / C2
  let tailPrimes := n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ D)
  let B := ∏ p ∈ tailPrimes, ((p : ℝ) - 2) / ((p : ℝ) - 1)
  have hsub_z : z.primesLE.filter (fun p => 2 < p) ⊆ D.primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpz, hp2⟩
    rcases Nat.mem_primesLE.mp hpz with ⟨hple, hpr⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, prime_dvd_mul_Q_lift hpr hple, hDpos.ne'⟩, hp2⟩
  have hPD_le_Pz : PD ≤ Pz := by
    dsimp [PD, Pz]
    have hdiff : D.primeFactors.filter (fun p => 2 < p) =
        z.primesLE.filter (fun p => 2 < p) ∪
        ((D.primeFactors.filter (fun p => 2 < p)) \ (z.primesLE.filter (fun p => 2 < p))) :=
      (Finset.union_sdiff_of_subset hsub_z).symm
    rw [hdiff, Finset.prod_union Finset.disjoint_sdiff]
    exact mul_le_of_le_one_right (Finset.prod_nonneg fun p _ => (twin_pos p).le) (prod_twin_le_one _)
  have hA1 : 1 ≤ A := (one_le_div C2_pos).mpr (C2_le_prod_twin _)
  have htail := C2_tail_bound hz2
  have hzR : (8 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hA_le : A ≤ 1 + 8 / (z : ℝ) := by
    have h1 : A ≤ Pz / C2 := div_le_div_of_nonneg_right hPD_le_Pz C2_pos.le
    have h2 : Pz / C2 ≤ Real.exp (4 / (z : ℝ)) := htail.2
    have h3 : Real.exp (4 / (z : ℝ)) ≤ 1 + 2 * (4 / (z : ℝ)) :=
      exp_le_one_add_two_mul (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    have h4 : 2 * (4 / (z : ℝ)) = 8 / (z : ℝ) := by ring
    linarith
  have hA2 : A ≤ 2 := by
    have : 8 / (z : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hzR
    linarith
  have hSD_eq : SD_fn D (n : ℤ) = S n * (A * B) := by
    rw [SD_fn_even_euler h2D hDpos heven hn]
    have hsplit : n.primeFactors.filter (fun p => 2 < p) =
        (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ D) ∪ tailPrimes := by
      ext p; simp only [tailPrimes, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint ((n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ D)) tailPrimes := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
    have hS_split : S n = 2 * C2 * ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ D),
          ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
        (∏ p ∈ tailPrimes, ((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
      unfold S; conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    rw [hS_split]
    have hcancel : (∏ p ∈ tailPrimes, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * B = 1 := by
      dsimp [B]; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => ?_
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [h1, h2]
    dsimp [A, PD]
    have hC2ne : C2 ≠ 0 := C2_pos.ne'
    calc 2 * (∏ p ∈ D.primeFactors.filter (fun p => 2 < p), twin p) *
          (∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ D), ((p : ℝ) - 1) / ((p : ℝ) - 2))
        = (2 * C2 * ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ D),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          ((∏ p ∈ tailPrimes, ((p : ℝ) - 1) / ((p : ℝ) - 2)) * B))) *
          ((∏ p ∈ D.primeFactors.filter (fun p => 2 < p), twin p) / C2) := by
            rw [hcancel, mul_one]; field_simp [hC2ne]
      _ = 2 * C2 * ((∏ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => p ∣ D),
            ((p : ℝ) - 1) / ((p : ℝ) - 2)) *
          (∏ p ∈ tailPrimes, ((p : ℝ) - 1) / ((p : ℝ) - 2))) *
          ((∏ p ∈ D.primeFactors.filter (fun p => 2 < p), twin p) / C2 * B) := by ring
  have hB_le1 : B ≤ 1 := by
    dsimp [B]
    calc ∏ p ∈ tailPrimes, ((p : ℝ) - 2) / ((p : ℝ) - 1) ≤ ∏ _p ∈ tailPrimes, (1 : ℝ) :=
          Finset.prod_le_prod₀
            (fun p hp => by
              have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
              exact div_nonneg (by linarith) (by linarith))
            (fun p hp => by
              have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
              rw [div_le_one (by linarith)]; linarith)
      _ = 1 := Finset.prod_const_one
  have hB_ge : 1 - 2 * sigmaD D n ≤ B := by
    have hrew : B = ∏ p ∈ tailPrimes, (1 - 1 / ((p : ℝ) - 1)) := by
      dsimp [B]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
      have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [h1]; ring
    rw [hrew]
    have h1 := one_sub_prod_one_sub_le_sum tailPrimes (fun p => 1 / ((p : ℝ) - 1))
      (fun p hp => by
        have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
        exact div_nonneg zero_le_one (by linarith))
      (fun p hp => by
        have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
        rw [div_le_one (by linarith)]; linarith)
    have h2 : ∑ p ∈ tailPrimes, 1 / ((p : ℝ) - 1) ≤ 2 * sigmaD D n := by
      unfold sigmaD
      rw [Finset.mul_sum]
      have hsub_t : tailPrimes ⊆ n.primeFactors.filter (fun p => ¬ p ∣ D) := fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨h1, _, h3⟩
        exact Finset.mem_filter.mpr ⟨h1, h3⟩
      calc ∑ p ∈ tailPrimes, 1 / ((p : ℝ) - 1)
          ≤ ∑ p ∈ tailPrimes, 2 * ((1 : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp2 : (3 : ℝ) ≤ (p : ℝ) := by
              have := (Finset.mem_filter.mp hp).2.1
              exact_mod_cast (show 3 ≤ p by omega)
            rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        _ ≤ ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ D), 2 * ((1 : ℝ) / (p : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun _ _ _ => by positivity
    linarith
  have hB_nn : 0 ≤ B := Finset.prod_nonneg fun p hp => by
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    exact div_nonneg (by linarith) (by linarith)
  have hdiff_abs : |1 - A * B| ≤ 4 * sigmaD D n + 8 / (z : ℝ) := by
    have h1 : 1 - A * B ≤ 2 * sigmaD D n := by nlinarith
    have h2 : A * B - 1 ≤ 8 / (z : ℝ) := by nlinarith
    have hsig_nn : 0 ≤ sigmaD D n := Finset.sum_nonneg fun _ _ => by positivity
    rw [abs_le]; constructor <;> linarith
  rw [hSD_eq, show S n - S n * (A * B) = S n * (1 - A * B) by ring,
    abs_mul, abs_of_pos hSpos]
  exact mul_le_mul_of_nonneg_left hdiff_abs hSpos.le

/-! ### Progression singular-series mean-square truncation bound (Piece 3) -/

lemma sing_cop_sq_le_sum_divisors {d0 n : ℕ} (hn : 0 < n) :
    (sing_cop d0 n) ^ 2 ≤
      ∑ e ∈ (n.divisors.filter Squarefree).filter (fun e => Nat.Coprime e d0),
        (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) := by
  let Sodd := n.primeFactors.filter (fun p => 2 < p ∧ ¬ p ∣ d0)
  have hprime : ∀ p ∈ Sodd, Nat.Prime p := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hloc : ∀ p ∈ Sodd, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 ≤ 1 + 9 / (p : ℝ) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have := (Finset.mem_filter.mp hp).2.1
      exact_mod_cast (show 3 ≤ p by omega)
    have h1 : 0 < (p : ℝ) - 2 := by linarith
    have h2 : 0 < (p : ℝ) := by linarith
    rw [div_pow, div_le_iff₀ (pow_pos h1 2)]
    have hmul : (1 + 9 / (p : ℝ)) * ((p : ℝ) - 2) ^ 2 =
        ((p : ℝ) + 9) * ((p : ℝ) - 2) ^ 2 / (p : ℝ) := by field_simp [h2.ne']
    rw [hmul, le_div_iff₀ h2]
    nlinarith [sq_nonneg ((p : ℝ) - 3)]
  have hfac (t : Finset ℕ) (ht : t ∈ Sodd.powerset) : (∏ p ∈ t, p).primeFactors = t :=
    Nat.primeFactors_prod fun p hp => hprime p (Finset.mem_powerset.mp ht hp)
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (Sodd.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 h
    exact (hfac t1 ht1).symm.trans ((congrArg Nat.primeFactors h).trans (hfac t2 ht2))
  have hsub : Sodd.powerset.image (fun t => ∏ p ∈ t, p) ⊆
      (n.divisors.filter Squarefree).filter (fun e => Nat.Coprime e d0) := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
    have ht_sub : t ⊆ Sodd := Finset.mem_powerset.mp ht
    have hpr : ∀ p ∈ t, Nat.Prime p := fun p hp => hprime p (ht_sub hp)
    have hdvd : ∏ p ∈ t, p ∣ n :=
      (Finset.prod_dvd_prod_of_subset t n.primeFactors id
        (fun p hp => (Finset.mem_filter.mp (ht_sub hp)).1)).trans (Nat.prod_primeFactors_dvd n)
    have hsq : Squarefree (∏ p ∈ t, p) := by
      rw [← hfac t ht]; exact Nat.squarefree_prod_primeFactors _
    have hcop : Nat.Coprime (∏ p ∈ t, p) d0 := by
      refine Nat.Coprime.prod_left fun p hp => ?_
      exact (hpr p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (ht_sub hp)).2.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩, hsq⟩, hcop⟩
  calc (sing_cop d0 n) ^ 2
      = ∏ p ∈ Sodd, (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 := by
        unfold sing_cop; rw [Finset.prod_pow]
    _ ≤ ∏ p ∈ Sodd, (1 + 9 / (p : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) hloc
    _ = ∑ t ∈ Sodd.powerset, ∏ p ∈ t, 9 / (p : ℝ) := Finset.prod_one_add _
    _ = ∑ t ∈ Sodd.powerset, (9 : ℝ) ^ (∏ p ∈ t, p).primeFactors.card / ((∏ p ∈ t, p : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hfac t ht, Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
    _ = ∑ e ∈ Sodd.powerset.image (fun t => ∏ p ∈ t, p), (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) :=
        (Finset.sum_image (f := fun e : ℕ => (9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

lemma sing_cop_mul_prime_le {d0 p m : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hm : 0 < m) :
    sing_cop d0 (p * m) ≤ 2 * sing_cop d0 m := by
  unfold sing_cop
  have hsub : (p * m).primeFactors.filter (fun q => 2 < q ∧ ¬ q ∣ d0) ⊆
      insert p (m.primeFactors.filter (fun q => 2 < q ∧ ¬ q ∣ d0)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqpm, hq2, hqd⟩
    rw [Nat.primeFactors_mul hp.ne_zero hm.ne', hp.primeFactors] at hqpm
    rcases Finset.mem_union.mp hqpm with hqp | hqm
    · rw [Finset.mem_singleton.mp hqp]; exact Finset.mem_insert_self p _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hqm, hq2, hqd⟩)
  have h1 : ∏ q ∈ (p * m).primeFactors.filter (fun q => 2 < q ∧ ¬ q ∣ d0), ((q : ℝ) - 1) / ((q : ℝ) - 2) ≤
      ∏ q ∈ insert p (m.primeFactors.filter (fun q => 2 < q ∧ ¬ q ∣ d0)), ((q : ℝ) - 1) / ((q : ℝ) - 2) := by
    refine real_prod_le_of_subset hsub (fun q hq => ?_) (fun q hq _ => ?_)
    · have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
      exact div_nonneg (by linarith) (by linarith)
    · have hq2 : (2 : ℝ) < (q : ℝ) := by
        rcases Finset.mem_insert.mp hq with rfl | hqm
        · exact_mod_cast hp2
        · exact_mod_cast (Finset.mem_filter.mp hqm).2.1
      rw [one_le_div (by linarith)]; linarith
  by_cases hpm : p ∈ m.primeFactors.filter (fun q => 2 < q ∧ ¬ q ∣ d0)
  · rw [Finset.insert_eq_of_mem hpm] at h1
    have hnn : 0 ≤ ∏ q ∈ m.primeFactors.filter (fun q => 2 < q ∧ ¬ q ∣ d0), ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
      Finset.prod_nonneg fun q hq => by
        have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
        exact div_nonneg (by linarith) (by linarith)
    linarith
  · rw [Finset.prod_insert hpm] at h1
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have hrat : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hnn : 0 ≤ ∏ q ∈ m.primeFactors.filter (fun q => 2 < q ∧ ¬ q ∣ d0), ((q : ℝ) - 1) / ((q : ℝ) - 2) :=
      Finset.prod_nonneg fun q hq => by
        have hq2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.1
        exact div_nonneg (by linarith) (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_right hrat hnn)

lemma card_Icc_filter_mod_and_dvd_le {B d0 r0 e : ℕ} (hd0 : 0 < d0) (he : 0 < e) (hr0 : r0 < d0)
    (hcop : Nat.Coprime e d0) :
    (((Finset.Icc 1 B).filter (fun n => n % d0 = r0 ∧ e ∣ n)).card : ℝ) ≤
      (B : ℝ) / ((d0 : ℝ) * (e : ℝ)) + 1 := by
  let x0 := (Nat.chineseRemainder hcop 0 r0).1 % (e * d0)
  have hx0 := (Nat.chineseRemainder hcop 0 r0).2
  have hx0_lt : x0 < e * d0 := Nat.mod_lt _ (Nat.mul_pos he hd0)
  have hfilt : (Finset.Icc 1 B).filter (fun n => n % d0 = r0 ∧ e ∣ n) =
      (Finset.Icc 1 B).filter (fun n => n % (e * d0) = x0) := by
    ext n
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hnd, hen⟩
      have hne : n % e = 0 := Nat.mod_eq_zero_of_dvd hen
      have hx0e : x0 % e = 0 := by rw [Nat.mod_mod_of_dvd _ (dvd_mul_right e d0), hx0.1, Nat.zero_mod]
      have hx0d : x0 % d0 = r0 := by rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d0 e), hx0.2, Nat.mod_eq_of_lt hr0]
      have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hne.trans hx0e.symm, hnd.trans hx0d.symm⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx0_lt] at hmod
      exact hmod
    · intro hmod
      constructor
      · have h1 := Nat.mod_mod_of_dvd n (dvd_mul_left d0 e)
        rw [hmod] at h1
        rw [← h1, Nat.mod_mod_of_dvd _ (dvd_mul_left d0 e), hx0.2, Nat.mod_eq_of_lt hr0]
      · refine Nat.dvd_of_mod_eq_zero ?_
        have h1 := Nat.mod_mod_of_dvd n (dvd_mul_right e d0)
        rw [hmod] at h1
        rw [← h1, Nat.mod_mod_of_dvd _ (dvd_mul_right e d0), hx0.1, Nat.zero_mod]
  rw [hfilt]
  have hcard : ((Finset.Icc 1 B).filter (fun n => n % (e * d0) = x0)).card ≤ B / (e * d0) + 1 := by
    have hinj : Set.InjOn (fun n => n / (e * d0))
        ↑((Finset.Icc 1 B).filter (fun n => n % (e * d0) = x0)) := by
      intro n1 hn1 n2 hn2 hdiv
      have e1 := Nat.div_add_mod n1 (e * d0)
      have e2 := Nat.div_add_mod n2 (e * d0)
      rw [(Finset.mem_filter.mp hn1).2, (show n1 / (e * d0) = n2 / (e * d0) from hdiv)] at e1
      rw [(Finset.mem_filter.mp hn2).2] at e2
      omega
    have himg : ((Finset.Icc 1 B).filter (fun n => n % (e * d0) = x0)).image (fun n => n / (e * d0)) ⊆
        Finset.range (B / (e * d0) + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨n, hn, rfl⟩
      have hnB := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnB))
    calc ((Finset.Icc 1 B).filter (fun n => n % (e * d0) = x0)).card
        = (((Finset.Icc 1 B).filter (fun n => n % (e * d0) = x0)).image (fun n => n / (e * d0))).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (B / (e * d0) + 1)).card := Finset.card_le_card himg
      _ = B / (e * d0) + 1 := Finset.card_range _
  have hdiv : ((B / (e * d0) : ℕ) : ℝ) ≤ (B : ℝ) / ((d0 : ℝ) * (e : ℝ)) := by
    have h1 : ((B / (e * d0) : ℕ) : ℝ) ≤ (B : ℝ) / ((e * d0 : ℕ) : ℝ) := Nat.cast_div_le
    simpa [Nat.cast_mul, mul_comm] using h1
  have hcast : (((Finset.Icc 1 B).filter (fun n => n % (e * d0) = x0)).card : ℝ) ≤
      ((B / (e * d0) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  linarith

lemma sum_Icc_mod_sing_cop_sq_le {B d0 r0 : ℕ} (hB : 2 ≤ B) (hd0 : 0 < d0) (hr0 : r0 < d0) :
    ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0), (sing_cop d0 n) ^ 2 ≤
      Real.exp 18 * ((B : ℝ) / (d0 : ℝ)) + Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) := by
  have h1 : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0), (sing_cop d0 n) ^ 2 ≤
      ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0),
        ∑ e ∈ ((Finset.Icc 1 B).filter Squarefree).filter (fun e => Nat.Coprime e d0),
          if e ∣ n then (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    refine (sing_cop_sq_le_sum_divisors (by omega)).trans ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => by positivity)
    rcases Finset.mem_filter.mp he with ⟨he1, hcop⟩
    rcases Finset.mem_filter.mp he1 with ⟨hedvd, hsq⟩
    rcases Nat.mem_divisors.mp hedvd with ⟨hen, _⟩
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos hen (by omega)
    have hele : e ≤ B := le_trans (Nat.le_of_dvd (by omega) hen) hnI.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hepos, hele⟩, hsq⟩, hcop⟩, hen⟩
  rw [Finset.sum_comm] at h1
  have hinner : ∀ e ∈ ((Finset.Icc 1 B).filter Squarefree).filter (fun e => Nat.Coprime e d0),
      (∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0),
        if e ∣ n then (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) else 0) ≤
      ((B : ℝ) / (d0 : ℝ)) * ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ) ^ 2) +
      (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨he1, hcop⟩
    have hepos : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he1).1).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hfilt : ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => e ∣ n) =
        (Finset.Icc 1 B).filter (fun n => n % d0 = r0 ∧ e ∣ n) := by
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hfilt]
    have hc := card_Icc_filter_mod_and_dvd_le (B := B) hd0 hepos hr0 hcop
    have hw0 : 0 ≤ (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) := by positivity
    calc _ ≤ ((B : ℝ) / ((d0 : ℝ) * (e : ℝ)) + 1) * ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ)) :=
          mul_le_mul_of_nonneg_right hc hw0
      _ = ((B : ℝ) / (d0 : ℝ)) * ((9 : ℝ) ^ e.primeFactors.card / (e : ℝ) ^ 2) +
            (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) := by
          have hdne : (d0 : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
          have hene : (e : ℝ) ≠ 0 := by exact_mod_cast hepos.ne'
          field_simp [hdne, hene]
  refine h1.trans ((Finset.sum_le_sum hinner).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsub : ((Finset.Icc 1 B).filter Squarefree).filter (fun e => Nat.Coprime e d0) ⊆
      (Finset.Icc 1 B).filter Squarefree := Finset.filter_subset _ _
  have hs1 : ∑ e ∈ ((Finset.Icc 1 B).filter Squarefree).filter (fun e => Nat.Coprime e d0),
      (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) ^ 2 ≤ Real.exp 18 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (by simpa [show (2 : ℝ) * 9 = 18 by norm_num] using sum_sqfree_pow_div_sq_le 9 (by norm_num) B)
  have hs2 : ∑ e ∈ ((Finset.Icc 1 B).filter Squarefree).filter (fun e => Nat.Coprime e d0),
      (9 : ℝ) ^ e.primeFactors.card / (e : ℝ) ≤ Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    refine (sum_sqfree_pow_div_le 9 (by norm_num) B).trans ?_
    have hprod := prod_one_add_const_div_prime_le (c := 9) (δ := 1 / 90)
      (by norm_num) (by norm_num) (by norm_num) hB
    rw [show (9 : ℝ) + 2 * 9 / (1 / 90) = 1629 by norm_num,
      show (9 : ℝ) * (1 / 90) = 1 / 10 by norm_num] at hprod
    exact hprod
  have hmul := mul_le_mul_of_nonneg_left hs1 (div_nonneg (Nat.cast_nonneg B) (Nat.cast_nonneg d0))
  linarith

set_option maxHeartbeats 800000 in
/-- Mean-square singular-series truncation bound on the progression `n % d0 = r0` (Piece 3). -/
theorem sum_NS_S_sub_SD_sq_le {N : ℝ} {d0 r0 z : ℕ}
    (hN : 16 ≤ N) (hz : 8 ≤ z) (h2d0 : 2 ∣ d0) (hd0 : 0 < d0) (hr0 : r0 < d0)
    (heven_r0 : Even r0)
    (hN_large : Real.exp 1629 * (2 * N) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 *
        (d0 : ℝ) * (z : ℝ) ^ 2 ≤ N) :
    let D := d0 * Q_lift d0 z
    let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => n % d0 = r0)
    ∑ n ∈ NS, (S n - SD_fn D (n : ℤ)) ^ 2 ≤
      200000 * Real.exp 18 * (N / (d0 : ℝ)) * (SD_fn d0 (r0 : ℤ)) ^ 2 / (z : ℝ) ^ 2 := by
  intro D NS
  let B := Nat.floor (2 * N)
  have hB2 : 2 ≤ B := Nat.le_floor (by norm_num; linarith)
  have hB_le : (B : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hN0 : 0 < N := by linarith
  have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hd0pos : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0
  have hlog2N_nn : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log (2 * N) := by linarith
  have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have htail_err : Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 ≤
      (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
    have hBpow : (B : ℝ) ^ (1 / 10 : ℝ) ≤ (2 * N) ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg B) hB_le (by norm_num)
    rw [le_div_iff₀ (pow_pos hzpos 2), le_div_iff₀ hd0pos]
    have h1 : Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 * (z : ℝ) ^ 2 * (d0 : ℝ) ≤
        Real.exp 1629 * (2 * N) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 * (d0 : ℝ) * (z : ℝ) ^ 2 := by
      have hnn : 0 ≤ Real.exp 1629 * (1 + Real.log (2 * N)) ^ 2 * (z : ℝ) ^ 2 * (d0 : ℝ) := by positivity
      calc _ = (Real.exp 1629 * (1 + Real.log (2 * N)) ^ 2 * (z : ℝ) ^ 2 * (d0 : ℝ)) * (B : ℝ) ^ (1 / 10 : ℝ) := by ring
        _ ≤ (Real.exp 1629 * (1 + Real.log (2 * N)) ^ 2 * (z : ℝ) ^ 2 * (d0 : ℝ)) * (2 * N) ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hBpow hnn
        _ = _ := by ring
    exact h1.trans hN_large
  have htail_err0 : Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) ≤ N / (d0 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 + Real.log (2 * N)) ^ 2 := one_le_pow₀ hlog_ge1
    have h2 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := one_le_pow₀ hz_ge1
    have h3 : Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) ≤
        Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 :=
      le_mul_of_one_le_right (by positivity) h1
    have h4 : (N / (d0 : ℝ)) / (z : ℝ) ^ 2 ≤ N / (d0 : ℝ) :=
      div_le_self (by positivity) h2
    exact (h3.trans htail_err).trans h4
  -- Pointwise reduction: factor out `(SD_fn d0 r0) ^ 2`
  have hpt : ∀ n ∈ NS,
      (S n - SD_fn D (n : ℤ)) ^ 2 ≤
        (SD_fn d0 (r0 : ℤ)) ^ 2 *
          (32 * (sing_cop d0 n) ^ 2 * (sigmaD D n) ^ 2 +
           128 * (sing_cop d0 n) ^ 2 / (z : ℝ) ^ 2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnm⟩
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hnI).1; omega
    have hn_dvd : (d0 : ℤ) ∣ (n : ℤ) - (r0 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [← ZMod.natCast_mod n d0, hnm, sub_self]
    have hn_even : Even n := by
      rcases h2d0 with ⟨k, hk⟩
      have hdm := Nat.div_add_mod n d0
      rw [hnm] at hdm
      rcases even_iff_two_dvd.mp heven_r0 with ⟨m, hm⟩
      exact even_iff_two_dvd.mpr ⟨k * (n / d0) + m, by
        calc n = d0 * (n / d0) + r0 := hdm.symm
          _ = 2 * k * (n / d0) + 2 * m := by rw [hk, hm]
          _ = 2 * (k * (n / d0) + m) := by ring⟩
    have habs := abs_S_sub_SD_le hz h2d0 hd0 hn_even hn_pos
    have hS_le := S_le_SD_mul_sing_cop h2d0 hd0 hn_even hn_pos hn_dvd
    have hS_nn : 0 ≤ S n := by
      rw [S_eq_two_C2_singular]
      have := CentralSelberg.singular_one_le n
      have := C2_pos; positivity
    have hsig_nn : 0 ≤ sigmaD D n := Finset.sum_nonneg fun _ _ => by positivity
    have h1 : (S n - SD_fn D (n : ℤ)) ^ 2 ≤ (S n) ^ 2 * (4 * sigmaD D n + 8 / (z : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow] at hsq; exact hsq
    have h2 : (S n) ^ 2 ≤ (SD_fn d0 (r0 : ℤ)) ^ 2 * (sing_cop d0 n) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS_nn hS_le 2
    have h3 : (4 * sigmaD D n + 8 / (z : ℝ)) ^ 2 ≤ 32 * (sigmaD D n) ^ 2 + 128 / (z : ℝ) ^ 2 := by
      have hid : (4 * sigmaD D n + 8 / (z : ℝ)) ^ 2 + (4 * sigmaD D n - 8 / (z : ℝ)) ^ 2 =
          32 * (sigmaD D n) ^ 2 + 128 / (z : ℝ) ^ 2 := by ring
      linarith [sq_nonneg (4 * sigmaD D n - 8 / (z : ℝ)), hid]
    calc (S n - SD_fn D (n : ℤ)) ^ 2
        ≤ (S n) ^ 2 * (4 * sigmaD D n + 8 / (z : ℝ)) ^ 2 := h1
      _ ≤ ((SD_fn d0 (r0 : ℤ)) ^ 2 * (sing_cop d0 n) ^ 2) *
            (32 * (sigmaD D n) ^ 2 + 128 / (z : ℝ) ^ 2) :=
          mul_le_mul h2 h3 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hNS_sub : NS ⊆ (Finset.Icc 1 B).filter (fun n => n % d0 = r0) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnm⟩
    rcases Finset.mem_Icc.mp hnI with ⟨hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hnm⟩
  -- Term A: `∑_{n ∈ NS} (sing_cop d0 n)^2 ≤ 3 * exp 18 * (N / d0)`
  have hsum_sing : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0), (sing_cop d0 n) ^ 2 ≤
      3 * Real.exp 18 * (N / (d0 : ℝ)) := by
    have h1 := sum_Icc_mod_sing_cop_sq_le hB2 hd0 hr0
    have h2 : Real.exp 18 * ((B : ℝ) / (d0 : ℝ)) ≤ 2 * Real.exp 18 * (N / (d0 : ℝ)) := by
      have : (B : ℝ) / (d0 : ℝ) ≤ 2 * (N / (d0 : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hB_le hd0pos.le
      nlinarith only [this, Real.exp_pos 18]
    have h3 : (1 : ℝ) ≤ Real.exp 18 := Real.one_le_exp (by norm_num)
    have h4 : N / (d0 : ℝ) ≤ Real.exp 18 * (N / (d0 : ℝ)) := le_mul_of_one_le_left (by positivity) h3
    linarith [h1, h2, htail_err0, h4]
  -- Term B: `∑_{n ∈ Icc 1 B, n % d0 = r0} (sing_cop d0 n)^2 * (sigmaD D n)^2`
  let Pz := (Finset.Icc 1 B).filter (fun p => Nat.Prime p ∧ z < p ∧ ¬ p ∣ d0)
  have hsigma_eq : ∀ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0),
      sigmaD D n ≤ ∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0 := by
    intro n hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    unfold sigmaD
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => by positivity)
    rcases Finset.mem_filter.mp hp with ⟨hpf, hnpD⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpn := Nat.dvd_of_mem_primeFactors hpf
    have hp_gt_z : z < p := by
      by_contra hle; push_neg at hle
      exact hnpD (prime_dvd_mul_Q_lift hpr hle)
    have hp_nd0 : ¬ p ∣ d0 := fun h => hnpD (dvd_mul_of_dvd_left h _)
    have hp_le_B : p ≤ B := le_trans (Nat.le_of_dvd (by omega) hpn) hnI.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, hp_le_B⟩, hpr, hp_gt_z, hp_nd0⟩, hpn⟩
  have hPz_sub_gt : Pz ⊆ B.primesLE.filter (fun p => z < p) := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hI, hpr, hgt, _⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hI).2, hpr⟩, hgt⟩
  have hPz_inv_sq : ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / (z : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hPz_sub_gt fun _ _ _ => by positivity).trans
      (KcDeviationSmallPrimeGrh.sum_primes_inv_sq_le (z := z) (B := B) (by omega))
  have hPz_inv : ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ≤ 1 + Real.log (2 * N) := by
    have hsub : Pz ⊆ B.primesLE := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hI, hpr, _, _⟩
      exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hI).2, hpr⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_primes_le_one_add_log B)
    have h2 : Real.log (max 1 B : ℕ) ≤ Real.log (2 * N) := by
      rw [max_eq_right (by omega : 1 ≤ B)]
      exact Real.log_le_log (by exact_mod_cast (show 0 < B by omega)) hB_le
    linarith
  -- Helper: for any `k` with `Nat.Coprime k d0`, bound `∑_{m ≤ B/k, m % d0 = r_k} (sing_cop d0 m)^2`
  have hshift_mod : ∀ (k : ℕ), 1 ≤ k → Nat.Coprime k d0 →
      ∃ rk < d0, ∀ m : ℕ, (k * m) % d0 = r0 ↔ m % d0 = rk := by
    intro k hk hcop
    haveI : NeZero d0 := ⟨hd0.ne'⟩
    let uk : (ZMod d0)ˣ := ZMod.unitOfCoprime k hcop
    let rk : ℕ := ((uk⁻¹ : (ZMod d0)ˣ).val * (r0 : ZMod d0)).val
    refine ⟨rk, ZMod.val_lt _, fun m => ?_⟩
    have hiff : ((k * m : ℕ) : ZMod d0) = (r0 : ZMod d0) ↔ (m : ZMod d0) = (rk : ZMod d0) := by
      rw [ZMod.natCast_zmod_val]; push_cast
      have huk : (k : ZMod d0) = (uk : ZMod d0) := rfl
      rw [huk]
      constructor
      · intro h
        have h' := congrArg (fun x => (uk⁻¹ : (ZMod d0)ˣ).val * x) h
        simpa [← mul_assoc] using h'
      · intro h
        rw [h, ← mul_assoc, Units.mul_inv, one_mul]
    constructor
    · intro hm
      have hz : ((k * m : ℕ) : ZMod d0) = (r0 : ZMod d0) := by
        rw [← ZMod.natCast_mod (k * m) d0, hm]
      have hz' := hiff.mp hz
      have hv := congrArg ZMod.val hz'
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (ZMod.val_lt _)] at hv
    · intro hm
      have hz' : (m : ZMod d0) = (rk : ZMod d0) := by
        rw [← ZMod.natCast_mod m d0, hm]
      have hz := hiff.mpr hz'
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr0] at hv
  have hsum_k_sing : ∀ (k : ℕ), 1 ≤ k → Nat.Coprime k d0 →
      ∀ rk < d0, ∑ m ∈ (Finset.Icc 1 (B / k)).filter (fun m => m % d0 = rk), (sing_cop d0 m) ^ 2 ≤
        Real.exp 18 * ((B : ℝ) / ((k : ℝ) * (d0 : ℝ))) + Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) := by
    intro k hk _ rk hrk
    by_cases hBk2 : 2 ≤ B / k
    · have h1 := sum_Icc_mod_sing_cop_sq_le hBk2 hd0 hrk
      have hBk_le : ((B / k : ℕ) : ℝ) ≤ (B : ℝ) / (k : ℝ) := Nat.cast_div_le
      have hBk_le_B : ((B / k : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.div_le_self B k
      have hpow : ((B / k : ℕ) : ℝ) ^ (1 / 10 : ℝ) ≤ (B : ℝ) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hBk_le_B (by norm_num)
      have hdiv : ((B / k : ℕ) : ℝ) / (d0 : ℝ) ≤ (B : ℝ) / ((k : ℝ) * (d0 : ℝ)) := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right hBk_le hd0pos.le
      have h2 := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos 18).le
      have h3 := mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1629).le
      linarith
    · have hBk1 : B / k ≤ 1 := by omega
      have hsub1 : (Finset.Icc 1 (B / k)).filter (fun m => m % d0 = rk) ⊆ {1} := by
        intro m hm
        have hmI := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
        exact Finset.mem_singleton.mpr (by omega)
      have hsing1 : sing_cop d0 1 = 1 := by unfold sing_cop; simp
      have hle1 : ∑ m ∈ (Finset.Icc 1 (B / k)).filter (fun m => m % d0 = rk), (sing_cop d0 m) ^ 2 ≤ 1 := by
        calc _ ≤ ∑ m ∈ ({1} : Finset ℕ), (sing_cop d0 m) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => sq_nonneg _
          _ = 1 := by simp [hsing1]
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
      have hpow1 : (1 : ℝ) ≤ (B : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hB1 (by norm_num)
      have hexp1 : (1 : ℝ) ≤ Real.exp 1629 := Real.one_le_exp (by norm_num)
      have hnn : 0 ≤ Real.exp 18 * ((B : ℝ) / ((k : ℝ) * (d0 : ℝ))) := by positivity
      nlinarith only [hle1, hpow1, hexp1, hnn]
  -- Expand `(sigmaD D n)^2` as diagonal `p = q` + off-diagonal `p ≠ q`
  have hsum_sig : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0),
      (sing_cop d0 n) ^ 2 * (sigmaD D n) ^ 2 ≤
      400 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
    have hstep1 : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0),
        (sing_cop d0 n) ^ 2 * (sigmaD D n) ^ 2 ≤
        ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0),
          (sing_cop d0 n) ^ 2 * (∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) ^ 2 := by
      refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (hsigma_eq n hn) 2
    have hstep2 : ∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0),
        (sing_cop d0 n) ^ 2 * (∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) ^ 2 =
        (∑ p ∈ Pz, (1 / (p : ℝ) ^ 2) *
          ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n), (sing_cop d0 n) ^ 2) +
        (∑ p ∈ Pz, ∑ q ∈ Pz.erase p, (1 / ((p : ℝ) * (q : ℝ))) *
          ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n), (sing_cop d0 n) ^ 2) := by
      have hexp : ∀ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0),
          (sing_cop d0 n) ^ 2 * (∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) ^ 2 =
          (∑ p ∈ Pz, if p ∣ n then (1 / (p : ℝ) ^ 2) * (sing_cop d0 n) ^ 2 else 0) +
          (∑ p ∈ Pz, ∑ q ∈ Pz.erase p, if p * q ∣ n then (1 / ((p : ℝ) * (q : ℝ))) * (sing_cop d0 n) ^ 2 else 0) := by
        intro n _
        have hsq_sum : (∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) ^ 2 =
            ∑ p ∈ Pz, (if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) *
              (∑ q ∈ Pz, if q ∣ n then (1 : ℝ) / (q : ℝ) else 0) := by
          rw [sq, Finset.sum_mul]
        rw [hsq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← Finset.add_sum_erase _ _ hp, mul_add, mul_add]
        congr 1
        · split_ifs <;> ring
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q hq => ?_
          rcases Finset.mem_erase.mp hq with ⟨hqp, hqP⟩
          have hp_pr := (Finset.mem_filter.mp hp).2.1
          have hq_pr := (Finset.mem_filter.mp hqP).2.1
          have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr (Ne.symm hqp)
          have hdvd_iff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
            ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
             fun h => hcop_pq.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
          by_cases hpq : p * q ∣ n
          · rcases hdvd_iff.mp hpq with ⟨hpn, hqn⟩
            rw [if_pos hpq, if_pos hpn, if_pos hqn]; ring
          · rw [if_neg hpq]
            by_cases hpn : p ∣ n
            · have hqn : ¬ q ∣ n := fun h => hpq (hdvd_iff.mpr ⟨hpn, h⟩)
              rw [if_pos hpn, if_neg hqn]; ring
            · rw [if_neg hpn]; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_filter, ← Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_filter, ← Finset.mul_sum]
    -- Bound diagonal sum over `p ∈ Pz`
    have hdiag : (∑ p ∈ Pz, (1 / (p : ℝ) ^ 2) *
        ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n), (sing_cop d0 n) ^ 2) ≤
        20 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
      have hper_p : ∀ p ∈ Pz,
          (1 / (p : ℝ) ^ 2) *
            (∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n), (sing_cop d0 n) ^ 2) ≤
          (1 / (p : ℝ) ^ 2) *
            (4 * Real.exp 18 * ((B : ℝ) / ((p : ℝ) * (d0 : ℝ))) + 4 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ)) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hpr, hpz, hpnd0⟩
        have hcop_p : Nat.Coprime p d0 := hpr.coprime_iff_not_dvd.mpr hpnd0
        obtain ⟨rp, hrp, hrp_iff⟩ := hshift_mod p hpr.one_le hcop_p
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hbij : ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n), (sing_cop d0 n) ^ 2 ≤
            4 * ∑ m ∈ (Finset.Icc 1 (B / p)).filter (fun m => m % d0 = rp), (sing_cop d0 m) ^ 2 := by
          rw [Finset.mul_sum]
          -- Direct reindex `n ↦ n / p`
          have hinj : Set.InjOn (fun n => n / p)
              ↑(((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n)) := by
            intro n1 hn1 n2 hn2 hdiv
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn1).2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn2).2
            rw [← h1, ← h2, (show n1 / p = n2 / p from hdiv)]
          have himg : (((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n)).image (fun n => n / p) ⊆
              (Finset.Icc 1 (B / p)).filter (fun m => m % d0 = rp) := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
            rcases Finset.mem_filter.mp hn with ⟨hn1, hpn⟩
            rcases Finset.mem_filter.mp hn1 with ⟨hnI, hnm⟩
            have hnpos : 0 < n := (Finset.mem_Icc.mp hnI).1
            have hmul := Nat.mul_div_cancel' hpn
            have hmpos : 0 < n / p := by
              by_contra h0; have hzero : n / p = 0 := Nat.eq_zero_of_not_pos h0
              rw [hzero, mul_zero] at hmul; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmpos, Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩, ?_⟩
            exact (hrp_iff (n / p)).mp (by rw [hmul]; exact hnm)
          have hpt_le : ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n), (sing_cop d0 n) ^ 2 ≤
              ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n), 4 * (sing_cop d0 (n / p)) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            rcases Finset.mem_filter.mp hn with ⟨hn1, hpn⟩
            have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).1
            have hmul := Nat.mul_div_cancel' hpn
            have hmpos : 0 < n / p := by
              by_contra h0; have hzero : n / p = 0 := Nat.eq_zero_of_not_pos h0
              rw [hzero, mul_zero] at hmul; omega
            have hsc := sing_cop_mul_prime_le (d0 := d0) hpr (by omega) hmpos
            rw [hmul] at hsc
            have hsq := pow_le_pow_left₀ (le_trans zero_le_one (sing_cop_ge_one d0 n)) hsc 2
            linarith [show (2 * sing_cop d0 (n / p)) ^ 2 = 4 * (sing_cop d0 (n / p)) ^ 2 by ring]
          calc _ ≤ ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n),
                  4 * (sing_cop d0 (n / p)) ^ 2 := hpt_le
            _ = ∑ m ∈ (((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p ∣ n)).image (fun n => n / p),
                  4 * (sing_cop d0 m) ^ 2 :=
                (Finset.sum_image (f := fun m => 4 * (sing_cop d0 m) ^ 2) hinj).symm
            _ ≤ ∑ m ∈ (Finset.Icc 1 (B / p)).filter (fun m => m % d0 = rp), 4 * (sing_cop d0 m) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        have hs := hsum_k_sing p hpr.one_le hcop_p rp hrp
        linarith
      calc _ ≤ ∑ p ∈ Pz, (1 / (p : ℝ) ^ 2) *
              (4 * Real.exp 18 * ((B : ℝ) / ((p : ℝ) * (d0 : ℝ))) + 4 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ)) :=
            Finset.sum_le_sum hper_p
        _ ≤ ∑ p ∈ Pz, (1 / (p : ℝ) ^ 2) *
              (4 * Real.exp 18 * ((B : ℝ) / ((z : ℝ) * (d0 : ℝ))) + 4 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hpz : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2.1.le
            have hdiv : (B : ℝ) / ((p : ℝ) * (d0 : ℝ)) ≤ (B : ℝ) / ((z : ℝ) * (d0 : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg B) (by positivity) (mul_le_mul_of_nonneg_right hpz hd0pos.le)
            linarith [mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 4 * Real.exp 18)]
        _ = (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ^ 2) *
              (4 * Real.exp 18 * ((B : ℝ) / ((z : ℝ) * (d0 : ℝ))) + 4 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ (2 / (z : ℝ)) *
              (4 * Real.exp 18 * (2 * N / ((z : ℝ) * (d0 : ℝ))) + 4 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2)) := by
            refine mul_le_mul hPz_inv_sq ?_ (by positivity) (by positivity)
            have h1 : (B : ℝ) / ((z : ℝ) * (d0 : ℝ)) ≤ 2 * N / ((z : ℝ) * (d0 : ℝ)) :=
              div_le_div_of_nonneg_right hB_le (by positivity)
            have h2 : Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) ≤ (N / (d0 : ℝ)) / (z : ℝ) ^ 2 :=
              (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog_ge1)).trans htail_err
            linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * Real.exp 18)]
        _ ≤ 20 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
            have h1 : (2 / (z : ℝ)) * (4 * Real.exp 18 * (2 * N / ((z : ℝ) * (d0 : ℝ)))) =
                16 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by field_simp [hzpos.ne', hd0pos.ne']; ring
            have h2 : (2 / (z : ℝ)) * (4 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2)) ≤
                4 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
              have hz2' : (2 : ℝ) / (z : ℝ) ≤ 1 := by rw [div_le_one hzpos]; exact_mod_cast (show 2 ≤ z by omega)
              have he1 : (1 : ℝ) ≤ Real.exp 18 := Real.one_le_exp (by norm_num)
              have hnn : 0 ≤ 4 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2) := by positivity
              calc (2 / (z : ℝ)) * (4 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2))
                  ≤ 1 * (4 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hz2' hnn
                _ = 4 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2) := one_mul _
                _ ≤ 4 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
                    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            calc (2 / (z : ℝ)) *
                  (4 * Real.exp 18 * (2 * N / ((z : ℝ) * (d0 : ℝ))) + 4 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2))
                = (2 / (z : ℝ)) * (4 * Real.exp 18 * (2 * N / ((z : ℝ) * (d0 : ℝ)))) +
                  (2 / (z : ℝ)) * (4 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2)) := mul_add _ _ _
              _ ≤ 16 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 +
                  4 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := add_le_add h1.le h2
              _ = 20 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by ring
    -- Bound off-diagonal sum over `p ∈ Pz`, `q ∈ Pz.erase p`
    have hoff : (∑ p ∈ Pz, ∑ q ∈ Pz.erase p, (1 / ((p : ℝ) * (q : ℝ))) *
        ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n), (sing_cop d0 n) ^ 2) ≤
        380 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
      have hper_pq : ∀ p ∈ Pz, ∀ q ∈ Pz.erase p,
          (1 / ((p : ℝ) * (q : ℝ))) *
            (∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n), (sing_cop d0 n) ^ 2) ≤
          16 * Real.exp 18 * ((B : ℝ) / (d0 : ℝ)) * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) +
          16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
        intro p hp q hq
        rcases Finset.mem_filter.mp hp with ⟨_, hp_pr, hpz, hpnd0⟩
        rcases Finset.mem_filter.mp (Finset.mem_erase.mp hq).2 with ⟨_, hq_pr, hqz, hqnd0⟩
        have hcop_pq : Nat.Coprime (p * q) d0 :=
          (hp_pr.coprime_iff_not_dvd.mpr hpnd0).mul_left (hq_pr.coprime_iff_not_dvd.mpr hqnd0)
        have hpq1 : 1 ≤ p * q := Nat.mul_pos hp_pr.pos hq_pr.pos
        obtain ⟨rpq, hrpq, hrpq_iff⟩ := hshift_mod (p * q) hpq1 hcop_pq
        have hbij : ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n), (sing_cop d0 n) ^ 2 ≤
            16 * ∑ m ∈ (Finset.Icc 1 (B / (p * q))).filter (fun m => m % d0 = rpq), (sing_cop d0 m) ^ 2 := by
          rw [Finset.mul_sum]
          have hinj : Set.InjOn (fun n => n / (p * q))
              ↑(((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n)) := by
            intro n1 hn1 n2 hn2 hdiv
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn1).2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn2).2
            rw [← h1, ← h2, (show n1 / (p * q) = n2 / (p * q) from hdiv)]
          have himg : (((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n)).image (fun n => n / (p * q)) ⊆
              (Finset.Icc 1 (B / (p * q))).filter (fun m => m % d0 = rpq) := by
            intro m hm
            rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
            rcases Finset.mem_filter.mp hn with ⟨hn1, hpqn⟩
            rcases Finset.mem_filter.mp hn1 with ⟨hnI, hnm⟩
            have hnpos : 0 < n := (Finset.mem_Icc.mp hnI).1
            have hmul := Nat.mul_div_cancel' hpqn
            have hmpos : 0 < n / (p * q) := by
              by_contra h0; have hzero : n / (p * q) = 0 := Nat.eq_zero_of_not_pos h0
              rw [hzero, mul_zero] at hmul; omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmpos, Nat.div_le_div_right (Finset.mem_Icc.mp hnI).2⟩, ?_⟩
            exact (hrpq_iff (n / (p * q))).mp (by rw [hmul]; exact hnm)
          have hpt_le : ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n), (sing_cop d0 n) ^ 2 ≤
              ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n), 16 * (sing_cop d0 (n / (p * q))) ^ 2 := by
            refine Finset.sum_le_sum fun n hn => ?_
            rcases Finset.mem_filter.mp hn with ⟨hn1, hpqn⟩
            have hnpos : 0 < n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).1
            have hmul := Nat.mul_div_cancel' hpqn
            have hmpos : 0 < n / (p * q) := by
              by_contra h0; have hzero : n / (p * q) = 0 := Nat.eq_zero_of_not_pos h0
              rw [hzero, mul_zero] at hmul; omega
            have hsc1 := sing_cop_mul_prime_le (d0 := d0) hq_pr (by omega) hmpos
            have hsc2 := sing_cop_mul_prime_le (d0 := d0) hp_pr (by omega) (Nat.mul_pos hq_pr.pos hmpos)
            rw [← mul_assoc, hmul] at hsc2
            have hsc : sing_cop d0 n ≤ 4 * sing_cop d0 (n / (p * q)) := by linarith
            have hsq := pow_le_pow_left₀ (le_trans zero_le_one (sing_cop_ge_one d0 n)) hsc 2
            linarith [show (4 * sing_cop d0 (n / (p * q))) ^ 2 = 16 * (sing_cop d0 (n / (p * q))) ^ 2 by ring]
          calc _ ≤ ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n),
                  16 * (sing_cop d0 (n / (p * q))) ^ 2 := hpt_le
            _ = ∑ m ∈ (((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n)).image (fun n => n / (p * q)),
                  16 * (sing_cop d0 m) ^ 2 :=
                (Finset.sum_image (f := fun m => 16 * (sing_cop d0 m) ^ 2) hinj).symm
            _ ≤ ∑ m ∈ (Finset.Icc 1 (B / (p * q))).filter (fun m => m % d0 = rpq), 16 * (sing_cop d0 m) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
        have hs := hsum_k_sing (p * q) hpq1 hcop_pq rpq hrpq
        have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pr.ne_zero
        have hcomb : ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => n % d0 = r0)).filter (fun n => p * q ∣ n), (sing_cop d0 n) ^ 2 ≤
            16 * Real.exp 18 * ((B : ℝ) / (((p * q : ℕ) : ℝ) * (d0 : ℝ))) + 16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) := by
          linarith
        calc (1 / ((p : ℝ) * (q : ℝ))) * _
            ≤ (1 / ((p : ℝ) * (q : ℝ))) *
                (16 * Real.exp 18 * ((B : ℝ) / (((p * q : ℕ) : ℝ) * (d0 : ℝ))) +
                 16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left hcomb (by positivity)
          _ = 16 * Real.exp 18 * ((B : ℝ) / (d0 : ℝ)) * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) +
                16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
              push_cast; field_simp [hpne, hqne, hd0pos.ne']
      calc _ ≤ ∑ p ∈ Pz, ∑ q ∈ Pz.erase p,
              (16 * Real.exp 18 * ((B : ℝ) / (d0 : ℝ)) * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) +
               16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ))) :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum (hper_pq p hp)
        _ ≤ ∑ p ∈ Pz, ∑ q ∈ Pz,
              (16 * Real.exp 18 * ((B : ℝ) / (d0 : ℝ)) * (1 / (p : ℝ) ^ 2) * (1 / (q : ℝ) ^ 2) +
               16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ))) :=
            Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Pz)
              fun _ _ _ => by positivity
        _ = 16 * Real.exp 18 * ((B : ℝ) / (d0 : ℝ)) * (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 +
            16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ^ 2 := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
            · simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
        _ ≤ 16 * Real.exp 18 * (2 * N / (d0 : ℝ)) * (2 / (z : ℝ)) ^ 2 +
            16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 := by
            have h1 : (B : ℝ) / (d0 : ℝ) ≤ 2 * N / (d0 : ℝ) := div_le_div_of_nonneg_right hB_le hd0pos.le
            have h2 : (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ^ 2) ^ 2 ≤ (2 / (z : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hPz_inv_sq 2
            have h3 : (∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) ^ 2 ≤ (1 + Real.log (2 * N)) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hPz_inv 2
            have ha := mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * Real.exp 18)) h2 (sq_nonneg _) (by positivity)
            have hb := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ))
            exact add_le_add ha hb
        _ ≤ 380 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
            have h1 : 16 * Real.exp 18 * (2 * N / (d0 : ℝ)) * (2 / (z : ℝ)) ^ 2 =
                128 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by ring
            have h2 : 16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2 ≤
                16 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left htail_err (by norm_num : (0 : ℝ) ≤ 16)
              linarith
            have he1 : (1 : ℝ) ≤ Real.exp 18 := Real.one_le_exp (by norm_num)
            have h3 : 16 * ((N / (d0 : ℝ)) / (z : ℝ) ^ 2) ≤ 16 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by
              rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            have hnn : 0 ≤ Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by positivity
            calc 16 * Real.exp 18 * (2 * N / (d0 : ℝ)) * (2 / (z : ℝ)) ^ 2 +
                  16 * Real.exp 1629 * (B : ℝ) ^ (1 / 10 : ℝ) * (1 + Real.log (2 * N)) ^ 2
                ≤ 128 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 +
                  16 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := add_le_add h1.le (h2.trans h3)
              _ = 144 * (Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2) := by ring
              _ ≤ 380 * (Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_right (by norm_num) hnn
              _ = 380 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by ring
    calc _ ≤ _ := hstep1
      _ = _ := hstep2
      _ ≤ 20 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 +
            380 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := add_le_add hdiag hoff
      _ = 400 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2 := by ring
  -- Final assembly of Piece 3
  calc ∑ n ∈ NS, (S n - SD_fn D (n : ℤ)) ^ 2
      ≤ ∑ n ∈ NS, (SD_fn d0 (r0 : ℤ)) ^ 2 *
          (32 * (sing_cop d0 n) ^ 2 * (sigmaD D n) ^ 2 +
           128 * (sing_cop d0 n) ^ 2 / (z : ℝ) ^ 2) := Finset.sum_le_sum hpt
    _ = (SD_fn d0 (r0 : ℤ)) ^ 2 *
          (32 * (∑ n ∈ NS, (sing_cop d0 n) ^ 2 * (sigmaD D n) ^ 2) +
           128 * (∑ n ∈ NS, (sing_cop d0 n) ^ 2) / (z : ℝ) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
        congr 1; congr 1
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        · rw [Finset.mul_sum]
    _ ≤ (SD_fn d0 (r0 : ℤ)) ^ 2 *
          (32 * (∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0), (sing_cop d0 n) ^ 2 * (sigmaD D n) ^ 2) +
           128 * (∑ n ∈ (Finset.Icc 1 B).filter (fun n => n % d0 = r0), (sing_cop d0 n) ^ 2) / (z : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hNS_sub
          (fun n _ _ => mul_nonneg (sq_nonneg (sing_cop d0 n)) (sq_nonneg (sigmaD D n)))
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hNS_sub (fun n _ _ => sq_nonneg (sing_cop d0 n))
        have h2' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 128)) (sq_nonneg (z : ℝ))
        linarith
    _ ≤ (SD_fn d0 (r0 : ℤ)) ^ 2 *
          (32 * (400 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2) +
           128 * (3 * Real.exp 18 * (N / (d0 : ℝ))) / (z : ℝ) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h2' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sing (by norm_num : (0 : ℝ) ≤ 128)) (sq_nonneg (z : ℝ))
        linarith [hsum_sig, h2']
    _ ≤ 200000 * Real.exp 18 * (N / (d0 : ℝ)) * (SD_fn d0 (r0 : ℤ)) ^ 2 / (z : ℝ) ^ 2 := by
        have hnn : 0 ≤ Real.exp 18 * (N / (d0 : ℝ)) * (SD_fn d0 (r0 : ℤ)) ^ 2 / (z : ℝ) ^ 2 := by positivity
        have heq : (SD_fn d0 (r0 : ℤ)) ^ 2 *
            (32 * (400 * Real.exp 18 * (N / (d0 : ℝ)) / (z : ℝ) ^ 2) +
             128 * (3 * Real.exp 18 * (N / (d0 : ℝ))) / (z : ℝ) ^ 2) =
            13184 * (Real.exp 18 * (N / (d0 : ℝ)) * (SD_fn d0 (r0 : ℤ)) ^ 2 / (z : ℝ) ^ 2) := by ring
        rw [heq]
        have hrhs : 200000 * Real.exp 18 * (N / (d0 : ℝ)) * (SD_fn d0 (r0 : ℤ)) ^ 2 / (z : ℝ) ^ 2 =
            200000 * (Real.exp 18 * (N / (d0 : ℝ)) * (SD_fn d0 (r0 : ℤ)) ^ 2 / (z : ℝ) ^ 2) := by ring
        rw [hrhs]
        linarith

end

end KcProgGrh
