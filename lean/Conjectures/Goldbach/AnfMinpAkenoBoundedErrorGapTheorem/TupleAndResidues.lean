import Mathlib
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardSieveBase
import Conjectures.Goldbach.Mertens1874ThreePrimeTheorems

open Finset BigOperators

namespace AkenoGap

/-!
Admissible even 3000-tuple inside `[0, 56250000]` via `h(i) = 6 * i^2`,
local and CRT residue counts for `VSet D` and `VGood D n`, exact Ramanujan-sum
identity over divisors of `primorial D`, and Mertens upper bound on `W / phi(W)`.
-/

def akenoHConst : ℕ := 56250000

def akenoK : ℕ := 3000

def akenoH (i : Fin akenoK) : ℕ := 6 * i.val ^ 2

lemma akenoH_strictMono : StrictMono akenoH := by
  intro i j hij
  unfold akenoH
  have h1 : i.val < j.val := hij
  nlinarith

lemma akenoH_injective : Function.Injective akenoH := akenoH_strictMono.injective

lemma akenoH_le (i : Fin akenoK) : akenoH i ≤ akenoHConst := by
  unfold akenoH akenoHConst
  have hi : i.val < 3000 := i.isLt
  nlinarith

lemma akenoH_even (i : Fin akenoK) : Even (akenoH i) := by
  refine ⟨3 * i.val ^ 2, ?_⟩
  unfold akenoH; ring

/-- Local admissible residues mod `p`: `v ∈ [0, p)` avoiding `-h(i) mod p` for all `i`. -/
def localV (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun v => ∀ i : Fin akenoK, ¬ (p ∣ v + akenoH i))

/-- Local admissible residues mod `p` that also avoid `2n mod p`. -/
def localVGood (p n : ℕ) : Finset ℕ :=
  (localV p).filter (fun v => v ≠ (2 * n) % p)

/-- Forbidden residue classes `-h(i) mod p`. -/
def localBadH (p : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin akenoK)).image (fun i => (p - akenoH i % p) % p)

private lemma mem_localBadH_iff {p v : ℕ} (hp : 0 < p) (hv : v < p) :
    v ∈ localBadH p ↔ ∃ i : Fin akenoK, p ∣ v + akenoH i := by
  unfold localBadH
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    have hlt := Nat.mod_lt (akenoH i) hp
    by_cases h0 : akenoH i % p = 0
    · simp only [h0, Nat.sub_zero, Nat.mod_self, zero_add]
      exact Nat.dvd_of_mod_eq_zero h0
    · have hsub : p - akenoH i % p < p := by omega
      rw [Nat.mod_eq_of_lt hsub]
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hsub]
      have heq : p - akenoH i % p + akenoH i % p = p := by omega
      rw [heq, Nat.mod_self]
  · rintro ⟨i, hdvd⟩
    refine ⟨i, ?_⟩
    have hlt := Nat.mod_lt (akenoH i) hp
    have hmod : (v + akenoH i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.add_mod, Nat.mod_eq_of_lt hv] at hmod
    by_cases h0 : akenoH i % p = 0
    · rw [h0, add_zero, Nat.mod_eq_of_lt hv] at hmod
      simp [h0, hmod]
    · have hsub : p - akenoH i % p < p := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have hge : v + akenoH i % p = p := by
        have hlt2 : v + akenoH i % p < 2 * p := by omega
        have hpos : 0 < v + akenoH i % p := by omega
        have h1 := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨k, hk⟩ := h1
        have hk1 : k = 1 := by nlinarith
        rw [hk1, mul_one] at hk
        omega
      omega

private lemma localV_eq_sdiff {p : ℕ} (hp : 0 < p) :
    localV p = Finset.range p \ localBadH p := by
  ext v
  simp only [localV, mem_filter, mem_sdiff, mem_range]
  constructor
  · rintro ⟨hv, hnd⟩
    exact ⟨hv, fun hmem => by
      obtain ⟨i, hi⟩ := (mem_localBadH_iff hp hv).mp hmem
      exact hnd i hi⟩
  · rintro ⟨hv, hnb⟩
    refine ⟨hv, fun i hi => hnb ((mem_localBadH_iff hp hv).mpr ⟨i, hi⟩)⟩

private lemma localBadH_subset_range {p : ℕ} (hp : 0 < p) : localBadH p ⊆ Finset.range p := by
  intro v hv
  obtain ⟨i, _, rfl⟩ := mem_image.mp hv
  exact mem_range.mpr (Nat.mod_lt _ hp)

private lemma localV_card_eq {p : ℕ} (hp : 0 < p) :
    (localV p).card = p - (localBadH p).card := by
  rw [localV_eq_sdiff hp, Finset.card_sdiff, Finset.inter_eq_left.mpr (localBadH_subset_range hp),
      Finset.card_range]

private lemma localVGood_card_ge (p n : ℕ) :
    (localV p).card - 1 ≤ (localVGood p n).card := by
  unfold localVGood
  have h1 : (localV p).filter (fun v => v ≠ (2 * n) % p) = (localV p).erase ((2 * n) % p) := by
    ext v; simp [Finset.mem_erase, and_comm]
  rw [h1]
  have h2 := Finset.pred_card_le_card_erase (s := localV p) (a := (2 * n) % p)
  omega

private lemma localVGood_card_le (p n : ℕ) :
    (localVGood p n).card ≤ (localV p).card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma localV_two : localV 2 = {1} := by
  ext v
  simp only [localV, mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hv, hnd⟩
    have h0 := hnd ⟨0, by decide⟩
    have : akenoH ⟨0, by decide⟩ = 0 := rfl
    rw [this, add_zero] at h0
    omega
  · rintro rfl
    refine ⟨by omega, fun i hd => ?_⟩
    obtain ⟨k, hk⟩ := akenoH_even i
    omega

lemma localVGood_two (n : ℕ) : localVGood 2 n = {1} := by
  unfold localVGood
  rw [localV_two]
  ext v
  simp only [mem_filter, mem_singleton]
  constructor
  · intro h; exact h.1
  · rintro rfl; exact ⟨rfl, by omega⟩

lemma localV_three : localV 3 = {1, 2} := by
  ext v
  simp only [localV, mem_filter, mem_range, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hv, hnd⟩
    have h0 := hnd ⟨0, by decide⟩
    have : akenoH ⟨0, by decide⟩ = 0 := rfl
    rw [this, add_zero] at h0
    omega
  · rintro (rfl | rfl)
    · refine ⟨by omega, fun i hd => ?_⟩
      have h3 : 3 ∣ akenoH i := ⟨2 * i.val ^ 2, by unfold akenoH; ring⟩
      have : 3 ∣ 1 := (Nat.dvd_add_left h3).mp hd
      omega
    · refine ⟨by omega, fun i hd => ?_⟩
      have h3 : 3 ∣ akenoH i := ⟨2 * i.val ^ 2, by unfold akenoH; ring⟩
      have : 3 ∣ 2 := (Nat.dvd_add_left h3).mp hd
      omega

lemma localVGood_three_pos (n : ℕ) : 1 ≤ (localVGood 3 n).card := by
  have h1 := localVGood_card_ge 3 n
  have h2 : (localV 3).card = 2 := by rw [localV_three]; decide
  omega

/-- For any odd prime `p`, at most `(p + 1) / 2` residues mod `p` are squares. -/
private lemma card_squares_mod_prime_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((Finset.range p).image (fun x => (x * x) % p)).card ≤ (p + 1) / 2 := by
  have hsub : (Finset.range p).image (fun x => (x * x) % p) ⊆
      (Finset.range ((p + 1) / 2)).image (fun x => (x * x) % p) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxp : x < p := mem_range.mp hx
    by_cases hle : x < (p + 1) / 2
    · exact mem_image.mpr ⟨x, mem_range.mpr hle, rfl⟩
    · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      refine mem_image.mpr ⟨p - x, mem_range.mpr (by omega), ?_⟩
      have heq : (p - x) * (p - x) + 2 * p * x = p * p + x * x := by
        zify [hxp.le]; ring
      have hmod1 : ((p - x) * (p - x) + 2 * p * x) % p = ((p - x) * (p - x)) % p := by
        rw [Nat.add_mod, show 2 * p * x = p * (2 * x) by ring, Nat.mul_mod_right, add_zero, Nat.mod_mod]
      have hmod2 : (p * p + x * x) % p = (x * x) % p := by
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
      rw [← hmod1, heq, hmod2]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

private lemma card_localBadH_le_half {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (localBadH p).card ≤ (p + 1) / 2 := by
  have hsub : localBadH p ⊆
      ((Finset.range p).image (fun x => (x * x) % p)).image (fun s => (p - (6 * s) % p) % p) := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨((i.val % p) * (i.val % p)) % p, ?_, ?_⟩
    · exact mem_image.mpr ⟨i.val % p, mem_range.mpr (Nat.mod_lt _ hp.pos), rfl⟩
    · congr 2
      unfold akenoH
      rw [sq, Nat.mul_mod 6, Nat.mul_mod 6 (i.val * i.val), Nat.mod_mod, Nat.mul_mod i.val i.val]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (card_squares_mod_prime_le hp (by omega)))

lemma localV_card_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p - 1) / 2 ≤ (localV p).card := by
  rw [localV_card_eq hp.pos]
  have h := card_localBadH_le_half hp hp5
  omega

lemma localVGood_card_pos {p : ℕ} (hp : p.Prime) (n : ℕ) :
    1 ≤ (localVGood p n).card := by
  by_cases h2 : p = 2
  · subst h2; rw [localVGood_two]; decide
  · by_cases h3 : p = 3
    · subst h3; exact localVGood_three_pos n
    · have hp5 : 5 ≤ p := by
        have := hp.two_le
        have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp
        omega
      have h1 := localV_card_ge_five hp hp5
      have h2 := localVGood_card_ge p n
      omega

lemma akenoH_admissible : TZPS.Admissible akenoH := by
  intro p hp
  have hpos := localVGood_card_pos hp 0
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (localVGood p 0).card)
  exact ⟨v, (mem_filter.mp (mem_filter.mp hv).1).2⟩

private lemma card_localBadH_le_K (p : ℕ) : (localBadH p).card ≤ akenoK := by
  unfold localBadH
  exact Finset.card_image_le.trans (by simp)

lemma localV_div_localVGood_le_large {p : ℕ} (hp : p.Prime) (hbig : 2 * akenoK + 2 < p) (n : ℕ) :
    ((localV p).card : ℝ) / ((localVGood p n).card : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
  have hV_ge : p - akenoK ≤ (localV p).card := by
    rw [localV_card_eq hp.pos]
    have := card_localBadH_le_K p; omega
  have hVG_ge : (localV p).card - 1 ≤ (localVGood p n).card := localVGood_card_ge p n
  have hVG_pos : 1 ≤ (localVGood p n).card := localVGood_card_pos hp n
  have hV_ge2 : p - akenoK - 1 ≤ (localVGood p n).card := by omega
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hVG_posR : (0 : ℝ) < ((localVGood p n).card : ℝ) := by exact_mod_cast hVG_pos
  have hstep1 : ((localV p).card : ℝ) / ((localVGood p n).card : ℝ) ≤
      1 + 1 / ((localVGood p n).card : ℝ) := by
    rw [one_add_div hVG_posR.ne', add_comm]
    refine div_le_div_of_nonneg_right ?_ hVG_posR.le
    have : (localV p).card ≤ 1 + (localVGood p n).card := by omega
    exact_mod_cast this
  have hstep2 : 1 / ((localVGood p n).card : ℝ) ≤ 2 / (p : ℝ) := by
    rw [div_le_div_iff₀ hVG_posR (by positivity)]
    have h2 : p ≤ 2 * (localVGood p n).card := by omega
    have h2r : (p : ℝ) ≤ 2 * ((localVGood p n).card : ℝ) := by exact_mod_cast h2
    linarith
  have hstep3 : 1 + 2 / (p : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
    rw [div_pow, one_add_div (by positivity : (p : ℝ) ≠ 0),
        div_le_div_iff₀ (by positivity) (sq_pos_of_pos hpm1_pos)]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    nlinarith only [hp2, sq_nonneg ((p : ℝ) - 2)]
  linarith

/-- Global admissible residue classes modulo `W = primorial D`. -/
def VSet (D : ℕ) : Finset ℕ :=
  (Finset.range (TZPS.primorial D)).filter
    (fun v => ∀ i : Fin akenoK, Nat.Coprime (v + akenoH i) (TZPS.primorial D))

/-- Global admissible residue classes modulo `W` that also satisfy `Coprime (2n + W - v) W`. -/
def VGood (D n : ℕ) : Finset ℕ :=
  (VSet D).filter (fun v => Nat.Coprime (2 * n + TZPS.primorial D - v) (TZPS.primorial D))

lemma mem_VSet_iff {D v : ℕ} :
    v ∈ VSet D ↔
      v < TZPS.primorial D ∧
        ∀ p ∈ (Finset.Icc 2 D).filter Nat.Prime, v % p ∈ localV p := by
  unfold VSet
  rw [mem_filter, mem_range]
  constructor
  · rintro ⟨hv, hcop⟩
    refine ⟨hv, fun p hp => ?_⟩
    have hpp : p.Prime := (mem_filter.mp hp).2
    have hpD : p ≤ D := (mem_Icc.mp (mem_filter.mp hp).1).2
    unfold localV
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt v hpp.pos), fun i hdvd => ?_⟩
    have hmod : v % p + akenoH i ≡ v + akenoH i [MOD p] := (Nat.mod_modEq v p).add_right (akenoH i)
    have hpd : p ∣ v + akenoH i := (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mp hdvd
    have hpW : p ∣ TZPS.primorial D := (TZPS.prime_dvd_primorial_iff hpp).mpr hpD
    exact hpp.not_dvd_one ((hcop i).gcd_eq_one ▸ Nat.dvd_gcd hpd hpW)
  · rintro ⟨hv, hall⟩
    refine ⟨hv, fun i => ?_⟩
    rw [TZPS.coprime_primorial_iff]
    intro p hpp hpd
    by_contra hle
    push Not at hle
    have hp_mem : p ∈ (Finset.Icc 2 D).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le, hle⟩, hpp⟩
    have hmod : v % p + akenoH i ≡ v + akenoH i [MOD p] := (Nat.mod_modEq v p).add_right (akenoH i)
    have hpd2 : p ∣ v % p + akenoH i := (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mpr hpd
    exact (mem_filter.mp (hall p hp_mem)).2 i hpd2

lemma mem_VGood_iff {D n v : ℕ} :
    v ∈ VGood D n ↔
      v < TZPS.primorial D ∧
        ∀ p ∈ (Finset.Icc 2 D).filter Nat.Prime, v % p ∈ localVGood p n := by
  unfold VGood
  rw [mem_filter, mem_VSet_iff]
  constructor
  · rintro ⟨⟨hv, hV⟩, hcop⟩
    refine ⟨hv, fun p hp => mem_filter.mpr ⟨hV p hp, ?_⟩⟩
    have hpp : p.Prime := (mem_filter.mp hp).2
    have hpD : p ≤ D := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hpW : p ∣ TZPS.primorial D := (TZPS.prime_dvd_primorial_iff hpp).mpr hpD
    intro heq
    have hadd : (2 * n + TZPS.primorial D - v) + v = 2 * n + TZPS.primorial D := by omega
    have hmod : (2 * n + TZPS.primorial D - v) % p = 0 := by
      have h1 : ((2 * n + TZPS.primorial D - v) + v) % p = (2 * n + TZPS.primorial D) % p := by rw [hadd]
      have h1L : ((2 * n + TZPS.primorial D - v) + v) % p = ((2 * n + TZPS.primorial D - v) % p + v % p) % p :=
        Nat.add_mod _ _ _
      have h1R : (2 * n + TZPS.primorial D) % p = (2 * n) % p := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpW, add_zero, Nat.mod_mod]
      rw [h1L, h1R, heq] at h1
      have hlt1 := Nat.mod_lt (2 * n + TZPS.primorial D - v) hpp.pos
      have hlt2 := Nat.mod_lt (2 * n) hpp.pos
      by_contra hne
      by_cases hsum : (2 * n + TZPS.primorial D - v) % p + (2 * n) % p < p
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · have : ((2 * n + TZPS.primorial D - v) % p + (2 * n) % p) % p =
            (2 * n + TZPS.primorial D - v) % p + (2 * n) % p - p := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [this] at h1; omega
    have hpd : p ∣ 2 * n + TZPS.primorial D - v := Nat.dvd_of_mod_eq_zero hmod
    exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpW)
  · rintro ⟨hv, hall⟩
    refine ⟨⟨hv, fun p hp => (mem_filter.mp (hall p hp)).1⟩, ?_⟩
    rw [TZPS.coprime_primorial_iff]
    intro p hpp hpd
    by_contra hle
    push Not at hle
    have hp_mem : p ∈ (Finset.Icc 2 D).filter Nat.Prime :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp.two_le, hle⟩, hpp⟩
    have hpW : p ∣ TZPS.primorial D := (TZPS.prime_dvd_primorial_iff hpp).mpr hle
    have hadd : (2 * n + TZPS.primorial D - v) + v = 2 * n + TZPS.primorial D := by omega
    have h1 : ((2 * n + TZPS.primorial D - v) + v) % p = (2 * n + TZPS.primorial D) % p := by rw [hadd]
    have h1L : ((2 * n + TZPS.primorial D - v) + v) % p = v % p := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpd, zero_add, Nat.mod_mod]
    have h1R : (2 * n + TZPS.primorial D) % p = (2 * n) % p := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpW, add_zero, Nat.mod_mod]
    rw [h1L, h1R] at h1
    exact (mem_filter.mp (hall p hp_mem)).2 h1

/-- General CRT cardinality formula over a finite set of distinct primes. -/
private lemma crt_filter_card (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (S : ℕ → Finset ℕ) (hS : ∀ p ∈ P, S p ⊆ Finset.range p) :
    ((Finset.range (∏ p ∈ P, p)).filter (fun v => ∀ p ∈ P, v % p ∈ S p)).card =
      ∏ p ∈ P, (S p).card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp
  | insert q P hq ih =>
    have hqp : q.Prime := hP q (mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
    have hS' : ∀ p ∈ P, S p ⊆ Finset.range p := fun p hp => hS p (mem_insert_of_mem hp)
    set M := ∏ p ∈ P, p
    have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP' p hp).pos
    have hcop : Nat.Coprime q M :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hqp (hP' p hp)).mpr (fun heq => hq (heq ▸ hp))
    set A := (Finset.range (∏ p ∈ insert q P, p)).filter (fun v => ∀ p ∈ insert q P, v % p ∈ S p)
    set B := (Finset.range M).filter (fun v => ∀ p ∈ P, v % p ∈ S p)
    have hbij : A.card = (S q ×ˢ B).card := by
      refine Finset.card_bij (fun v _ => (v % q, v % M)) ?_ ?_ ?_
      · intro v hv
        have hv' := mem_filter.mp hv
        refine mem_product.mpr ⟨hv'.2 q (mem_insert_self q P), mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt v hM_pos), fun p hp => ?_⟩⟩
        have hpM : p ∣ M := Finset.dvd_prod_of_mem id hp
        have hmod : (v % M) % p = v % p := Nat.mod_mod_of_dvd v hpM
        rw [hmod]
        exact hv'.2 p (mem_insert_of_mem hp)
      · intro v1 hv1 v2 hv2 heq
        have h1 : v1 < q * M := by
          have h1' : v1 < ∏ p ∈ insert q P, p := mem_range.mp (mem_filter.mp hv1).1
          rwa [Finset.prod_insert hq] at h1'
        have h2 : v2 < q * M := by
          have h2' : v2 < ∏ p ∈ insert q P, p := mem_range.mp (mem_filter.mp hv2).1
          rwa [Finset.prod_insert hq] at h2'
        have hmq : v1 ≡ v2 [MOD q] := congrArg Prod.fst heq
        have hmM : v1 ≡ v2 [MOD M] := congrArg Prod.snd heq
        have hqM : v1 ≡ v2 [MOD q * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmq, hmM⟩
        change v1 % (q * M) = v2 % (q * M) at hqM
        rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hqM
      · intro ab hab
        obtain ⟨ha, hb⟩ := mem_product.mp hab
        have ha_lt : ab.1 < q := mem_range.mp (hS q (mem_insert_self q P) ha)
        have hb_lt : ab.2 < M := mem_range.mp (mem_filter.mp hb).1
        let res := Nat.chineseRemainder hcop ab.1 ab.2
        set v := res.val % (q * M)
        have hv_lt : v < q * M := Nat.mod_lt _ (Nat.mul_pos hqp.pos hM_pos)
        have hvq : v % q = ab.1 := by
          have h1 : v ≡ res.val [MOD q] := (Nat.mod_modEq res.val (q * M)).of_dvd (dvd_mul_right q M)
          have h2 : v ≡ ab.1 [MOD q] := h1.trans res.property.1
          change v % q = ab.1 % q at h2
          rwa [Nat.mod_eq_of_lt ha_lt] at h2
        have hvM : v % M = ab.2 := by
          have h1 : v ≡ res.val [MOD M] := (Nat.mod_modEq res.val (q * M)).of_dvd (dvd_mul_left M q)
          have h2 : v ≡ ab.2 [MOD M] := h1.trans res.property.2
          change v % M = ab.2 % M at h2
          rwa [Nat.mod_eq_of_lt hb_lt] at h2
        refine ⟨v, mem_filter.mpr ⟨mem_range.mpr (by rw [Finset.prod_insert hq]; exact hv_lt), fun p hp => ?_⟩,
          Prod.ext hvq hvM⟩
        rcases mem_insert.mp hp with rfl | hpP
        · rw [hvq]; exact ha
        · have hpM : p ∣ M := Finset.dvd_prod_of_mem id hpP
          rw [← Nat.mod_mod_of_dvd v hpM, hvM]
          exact (mem_filter.mp hb).2 p hpP
    rw [Finset.prod_insert hq, ← ih hP' hS']
    simpa only [Finset.card_product] using hbij

lemma VSet_card_eq (D : ℕ) :
    (VSet D).card = ∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (localV p).card := by
  have hfeq : VSet D = (Finset.range (∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, p)).filter
      (fun v => ∀ p ∈ (Finset.Icc 2 D).filter Nat.Prime, v % p ∈ localV p) := by
    ext v; rw [mem_VSet_iff, mem_filter, mem_range]; rfl
  rw [hfeq]
  exact crt_filter_card _ (fun p hp => (mem_filter.mp hp).2) localV (fun _ _ => Finset.filter_subset _ _)

lemma VGood_card_eq (D n : ℕ) :
    (VGood D n).card = ∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (localVGood p n).card := by
  have hfeq : VGood D n = (Finset.range (∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, p)).filter
      (fun v => ∀ p ∈ (Finset.Icc 2 D).filter Nat.Prime, v % p ∈ localVGood p n) := by
    ext v; rw [mem_VGood_iff, mem_filter, mem_range]; rfl
  rw [hfeq]
  exact crt_filter_card _ (fun p hp => (mem_filter.mp hp).2) (fun p => localVGood p n)
    (fun _ _ => (Finset.filter_subset _ _).trans (Finset.filter_subset _ _))

lemma VGood_card_pos (D n : ℕ) : 1 ≤ (VGood D n).card := by
  rw [VGood_card_eq]
  exact Finset.one_le_prod' fun p hp => localVGood_card_pos (mem_filter.mp hp).2 n

lemma VSet_card_pos (D : ℕ) : 1 ≤ (VSet D).card :=
  (VGood_card_pos D 0).trans (Finset.card_le_card (Finset.filter_subset _ _))

lemma VSet_card_le (D : ℕ) : (VSet D).card ≤ TZPS.primorial D :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])

lemma primorial_squarefree (D : ℕ) : Squarefree (TZPS.primorial D) := by
  unfold TZPS.primorial
  have hgen : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → Squarefree (∏ p ∈ P, p) := by
    intro P hP
    induction P using Finset.induction_on with
    | empty => simp
    | insert q P hq ih =>
      have hqp := hP q (mem_insert_self q P)
      have hP' := fun p hp => hP p (mem_insert_of_mem hp)
      rw [Finset.prod_insert hq, Nat.squarefree_mul_iff]
      refine ⟨Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hqp (hP' p hp)).mpr (fun heq => hq (heq ▸ hp)), hqp.squarefree, ih hP'⟩
  exact hgen _ (fun p hp => (mem_filter.mp hp).2)

lemma primorial_primeFactors (D : ℕ) :
    (TZPS.primorial D).primeFactors = (Finset.Icc 2 D).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨⟨hp.two_le, (TZPS.prime_dvd_primorial_iff hp).mp hdvd⟩, hp⟩
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨hp, (TZPS.prime_dvd_primorial_iff hp).mpr hle, (TZPS.primorial_pos D).ne'⟩

lemma primorial_div_totient_eq_prod (D : ℕ) :
    (TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ) =
      ∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1) := by
  have hsq := primorial_squarefree D
  have hpos := TZPS.primorial_pos D
  have htot := TZPS.totient_eq_prod_primeFactors hsq hpos.ne'
  rw [primorial_primeFactors] at htot
  rw [htot, TZPS.primorial, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (mem_filter.mp hp).2.one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]

private lemma VSet_div_VGood_le_aux (M : ℕ) (hM : 2 * akenoK + 2 ≤ M) :
    ∃ C_V : ℝ, 0 < C_V ∧ ∀ D n : ℕ,
      ((VSet D).card : ℝ) / ((VGood D n).card : ℝ) ≤
        C_V * ((TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ)) ^ 2 := by
  set SmallP := (Finset.Icc 2 M).filter Nat.Prime
  set C_V : ℝ := ∏ p ∈ SmallP, (p : ℝ)
  have hCV_pos : 0 < C_V := Finset.prod_pos fun p hp => by exact_mod_cast (mem_filter.mp hp).2.pos
  refine ⟨C_V, hCV_pos, fun D n => ?_⟩
  set P := (Finset.Icc 2 D).filter Nat.Prime
  rw [VSet_card_eq, VGood_card_eq, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
      primorial_div_totient_eq_prod, ← Finset.prod_pow]
  have hsplit := Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ M)
    (fun p => ((localV p).card : ℝ) / ((localVGood p n).card : ℝ))
  rw [← hsplit]
  have hsmall_le : (∏ p ∈ P.filter (fun p => p ≤ M),
        ((localV p).card : ℝ) / ((localVGood p n).card : ℝ)) ≤ C_V := by
    have h1 : (∏ p ∈ P.filter (fun p => p ≤ M),
          ((localV p).card : ℝ) / ((localVGood p n).card : ℝ)) ≤
        ∏ p ∈ P.filter (fun p => p ≤ M), (p : ℝ) := by
      refine TZPS.prod_le_prod_nonneg (fun _ _ => by positivity) fun p hp => ?_
      have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
      have hVle : (localV p).card ≤ p :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_range])
      have hVG1 : 1 ≤ (localVGood p n).card := localVGood_card_pos hpp n
      rw [div_le_iff₀ (by exact_mod_cast hVG1)]
      have h1r : (1 : ℝ) ≤ ((localVGood p n).card : ℝ) := by exact_mod_cast hVG1
      have hVr : ((localV p).card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hVle
      nlinarith
    have hsub : P.filter (fun p => p ≤ M) ⊆ SmallP := by
      intro p hp
      have h1 := mem_filter.mp hp
      have h2 := mem_filter.mp h1.1
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h2.1).1, h1.2⟩, h2.2⟩
    refine h1.trans ?_
    have hge1 : ∀ p ∈ SmallP, (1 : ℝ) ≤ (p : ℝ) := fun p hp => by exact_mod_cast (mem_filter.mp hp).2.one_le
    have hmul := Finset.prod_sdiff hsub (f := fun p : ℕ => (p : ℝ))
    have hsdiff_ge1 : (1 : ℝ) ≤ ∏ p ∈ SmallP \ P.filter (fun p => p ≤ M), (p : ℝ) := by
      simpa only [Finset.prod_const_one] using
        TZPS.prod_le_prod_nonneg (s := SmallP \ P.filter (fun p => p ≤ M)) (f := fun _ => (1 : ℝ))
          (fun _ _ => zero_le_one) (fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1)
    have hpf_nn : 0 ≤ ∏ p ∈ P.filter (fun p => p ≤ M), (p : ℝ) :=
      Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    dsimp only [C_V]; rw [← hmul]
    nlinarith
  have hbig_le : (∏ p ∈ P.filter (fun p => ¬ p ≤ M),
        ((localV p).card : ℝ) / ((localVGood p n).card : ℝ)) ≤
      ∏ p ∈ P, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
    have h1 : (∏ p ∈ P.filter (fun p => ¬ p ≤ M),
          ((localV p).card : ℝ) / ((localVGood p n).card : ℝ)) ≤
        ∏ p ∈ P.filter (fun p => ¬ p ≤ M), ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
      refine TZPS.prod_le_prod_nonneg (fun _ _ => by positivity) fun p hp => ?_
      have h1 := mem_filter.mp hp
      have hpp := (mem_filter.mp h1.1).2
      exact localV_div_localVGood_le_large hpp (by omega) n
    refine h1.trans ?_
    have hsub := Finset.filter_subset (fun p : ℕ => ¬ p ≤ M) P
    have hmul := Finset.prod_sdiff hsub (f := fun p : ℕ => ((p : ℝ) / ((p : ℝ) - 1)) ^ 2)
    have hge1 : ∀ p ∈ P, (1 : ℝ) ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
      have h1 : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by rw [one_le_div (by linarith)]; linarith
      exact one_le_pow₀ h1
    have hsdiff_ge1 : (1 : ℝ) ≤ ∏ p ∈ P \ P.filter (fun p => ¬ p ≤ M), ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
      simpa only [Finset.prod_const_one] using
        TZPS.prod_le_prod_nonneg (s := P \ P.filter (fun p => ¬ p ≤ M)) (f := fun _ => (1 : ℝ))
          (fun _ _ => zero_le_one) (fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1)
    have hpf_nn : 0 ≤ ∏ p ∈ P.filter (fun p => ¬ p ≤ M), ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
      Finset.prod_nonneg fun _ _ => sq_nonneg _
    rw [← hmul]; nlinarith
  exact mul_le_mul hsmall_le hbig_le (Finset.prod_nonneg fun _ _ => by positivity) hCV_pos.le

/-- Uniform ratio bound: `|VSet D| / |VGood D n| ≤ C_V * (W / phi(W))^2` independent of `D, n`. -/
lemma VSet_div_VGood_le :
    ∃ C_V : ℝ, 0 < C_V ∧ ∀ D n : ℕ,
      ((VSet D).card : ℝ) / ((VGood D n).card : ℝ) ≤
        C_V * ((TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ)) ^ 2 :=
  VSet_div_VGood_le_aux (2 * akenoK + 2) le_rfl

/-! ### Additive character `ee` and exact Ramanujan-sum identity over `W.divisors` -/

noncomputable def ee (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_neg (x : ℝ) : ee (-x) = (ee x)⁻¹ := by
  unfold ee; rw [← Complex.exp_neg]; congr 1; push_cast; ring

lemma ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma ee_add_int (x : ℝ) (k : ℤ) : ee (x + (k : ℝ)) = ee x := by
  rw [ee_add, ee_int, mul_one]

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee; exact Complex.norm_exp_ofReal_mul_I _

lemma ee_continuous : Continuous ee := by
  unfold ee; fun_prop

/-- Sum of `ee(a * k / p)` over `a ∈ [1, p - 1]` for a prime `p`. -/
lemma ramanujan_prime (p : ℕ) (hp : p.Prime) (k : ℤ) :
    (∑ a ∈ (Finset.Icc 1 p).filter (fun a => Nat.Coprime a p), ee (((a : ℝ) * (k : ℝ)) / (p : ℝ))) =
      if (p : ℤ) ∣ k then ((p : ℂ) - 1) else -1 := by
  have hset : (Finset.Icc 1 p).filter (fun a => Nat.Coprime a p) = Finset.Ico 1 p := by
    ext a
    simp only [mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨ha1, hap⟩, hcop⟩
      refine ⟨ha1, lt_of_le_of_ne hap fun heq => ?_⟩
      subst heq
      have := hcop.gcd_eq_one
      rw [Nat.gcd_self] at this
      exact hp.ne_one this
    · rintro ⟨ha1, hap⟩
      refine ⟨⟨ha1, hap.le⟩, (hp.coprime_iff_not_dvd.mpr fun hd => ?_).symm⟩
      have hle := Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one ha1) hd
      omega
  rw [hset]
  have hrange : (∑ a ∈ Finset.range p, ee (((a : ℝ) * (k : ℝ)) / (p : ℝ))) =
      1 + ∑ a ∈ Finset.Ico 1 p, ee (((a : ℝ) * (k : ℝ)) / (p : ℝ)) := by
    have h0 : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      have hp0 : 0 < p := hp.pos
      ext a; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp [ee_zero]
  set z : ℂ := ee ((k : ℝ) / (p : ℝ))
  have hpow : ∀ a : ℕ, ee (((a : ℝ) * (k : ℝ)) / (p : ℝ)) = z ^ a := fun a => by
    unfold z ee
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hsum_range : (∑ a ∈ Finset.range p, ee (((a : ℝ) * (k : ℝ)) / (p : ℝ))) = ∑ a ∈ Finset.range p, z ^ a :=
    Finset.sum_congr rfl fun a _ => hpow a
  by_cases hdiv : (p : ℤ) ∣ k
  · rw [if_pos hdiv]
    obtain ⟨m, rfl⟩ := hdiv
    have hz1 : z = 1 := by
      unfold z
      have h1 : (((p : ℤ) * m : ℤ) : ℝ) / (p : ℝ) = (m : ℝ) := by
        push_cast; field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
      rw [h1, ee_int]
    rw [hz1] at hsum_range
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_range
    rw [hsum_range] at hrange
    have : (∑ a ∈ Finset.Ico 1 p, ee (((a : ℝ) * (((p : ℤ) * m : ℤ) : ℝ)) / (p : ℝ))) = (p : ℂ) - 1 := by
      linear_combination -hrange
    exact this
  · rw [if_neg hdiv]
    have hzp : z ^ p = 1 := by
      rw [← hpow p]
      have h1 : ((p : ℝ) * (k : ℝ)) / (p : ℝ) = (k : ℝ) := by
        field_simp [show (p : ℝ) ≠ 0 by exact_mod_cast hp.ne_zero]
      rw [h1, ee_int]
    have hzne1 : z ≠ 1 := by
      intro hz1
      unfold z ee at hz1
      rw [Complex.exp_eq_one_iff] at hz1
      obtain ⟨m, hm⟩ := hz1
      have hre : 2 * Real.pi * ((k : ℝ) / (p : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg Complex.im hm
        have hlhs : ((((2 * Real.pi * ((k : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I)).im =
            2 * Real.pi * ((k : ℝ) / (p : ℝ)) := by simp
        have hrhs : ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
          have : (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
              (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this]; simp
        rw [hlhs, hrhs] at h1
        exact h1
      have hdiv2 : (k : ℝ) / (p : ℝ) = (m : ℝ) := by
        have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        exact mul_left_cancel₀ hpi (by linarith)
      have hk_eq : (k : ℝ) = (p : ℝ) * (m : ℝ) := by
        have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        exact (div_eq_iff hp0).mp hdiv2 |>.trans (mul_comm _ _)
      have hk_int : k = (p : ℤ) * m := by exact_mod_cast hk_eq
      exact hdiv ⟨m, hk_int⟩
    have hgeom : (∑ a ∈ Finset.range p, z ^ a) = 0 := by
      rw [geom_sum_eq hzne1, hzp, sub_self, zero_div]
    rw [hgeom] at hsum_range
    rw [hsum_range] at hrange
    linear_combination -hrange

/-- Multiplicativity of the Ramanujan sum `c_r(k)` for coprime `r1, r2`. -/
lemma ramanujan_mul_coprime {r1 r2 : ℕ} (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2) (hcop : Nat.Coprime r1 r2) (k : ℤ) :
    (∑ a ∈ (Finset.Icc 1 (r1 * r2)).filter (fun a => Nat.Coprime a (r1 * r2)),
        ee (((a : ℝ) * (k : ℝ)) / ((r1 * r2 : ℕ) : ℝ))) =
      (∑ a1 ∈ (Finset.Icc 1 r1).filter (fun a => Nat.Coprime a r1), ee (((a1 : ℝ) * (k : ℝ)) / (r1 : ℝ))) *
      (∑ a2 ∈ (Finset.Icc 1 r2).filter (fun a => Nat.Coprime a r2), ee (((a2 : ℝ) * (k : ℝ)) / (r2 : ℝ))) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmap : ∀ (p : ℕ × ℕ), p ∈ ((Finset.Icc 1 r1).filter (fun a => Nat.Coprime a r1)) ×ˢ
      ((Finset.Icc 1 r2).filter (fun a => Nat.Coprime a r2)) →
      let b := (p.1 * r2 + p.2 * r1 - 1) % (r1 * r2) + 1
      b ∈ (Finset.Icc 1 (r1 * r2)).filter (fun a => Nat.Coprime a (r1 * r2)) ∧
        ee (((b : ℝ) * (k : ℝ)) / ((r1 * r2 : ℕ) : ℝ)) =
          ee (((p.1 : ℝ) * (k : ℝ)) / (r1 : ℝ)) * ee (((p.2 : ℝ) * (k : ℝ)) / (r2 : ℝ)) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hp
    have h1 := mem_filter.mp hp1
    have h2 := mem_filter.mp hp2
    have ha1 : 1 ≤ p.1 := (mem_Icc.mp h1.1).1
    have ha2 : 1 ≤ p.2 := (mem_Icc.mp h2.1).1
    have hpos : 0 < r1 * r2 := Nat.mul_pos hr1 hr2
    have hsum_pos : 1 ≤ p.1 * r2 + p.2 * r1 := by nlinarith
    set b := (p.1 * r2 + p.2 * r1 - 1) % (r1 * r2) + 1
    have hb_mod : b ≡ p.1 * r2 + p.2 * r1 [MOD r1 * r2] := by
      dsimp only [b]
      have h1' : (p.1 * r2 + p.2 * r1 - 1) % (r1 * r2) + 1 ≡ (p.1 * r2 + p.2 * r1 - 1) + 1 [MOD r1 * r2] :=
        (Nat.mod_modEq _ _).add_right 1
      rwa [Nat.sub_add_cancel hsum_pos] at h1'
    have hcop_b : Nat.Coprime b (r1 * r2) := by
      rw [Nat.coprime_mul_iff_right]
      constructor
      · have hmod1 : b ≡ p.1 * r2 [MOD r1] := by
          have h' := hb_mod.of_dvd (dvd_mul_right r1 r2)
          have h2' : p.1 * r2 + p.2 * r1 ≡ p.1 * r2 [MOD r1] := by
            change (p.1 * r2 + p.2 * r1) % r1 = (p.1 * r2) % r1
            rw [Nat.add_mul_mod_self_right]
          exact h'.trans h2'
        rw [Nat.coprime_iff_gcd_eq_one, hmod1.gcd_eq]
        exact (h1.2.mul_left hcop.symm).gcd_eq_one
      · have hmod2 : b ≡ p.2 * r1 [MOD r2] := by
          have h' := hb_mod.of_dvd (dvd_mul_left r2 r1)
          have h2' : p.1 * r2 + p.2 * r1 ≡ p.2 * r1 [MOD r2] := by
            change (p.1 * r2 + p.2 * r1) % r2 = (p.2 * r1) % r2
            rw [add_comm, Nat.add_mul_mod_self_right]
          exact h'.trans h2'
        rw [Nat.coprime_iff_gcd_eq_one, hmod2.gcd_eq]
        exact (h2.2.mul_left hcop).gcd_eq_one
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (p.1 * r2 + p.2 * r1 - 1) hpos; omega⟩, hcop_b⟩, ?_⟩
    rw [← ee_add]
    have hdiff : ((r1 * r2 : ℕ) : ℤ) ∣ ((b : ℤ) - ((p.1 * r2 + p.2 * r1 : ℕ) : ℤ)) :=
      (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hb_mod.symm))
    obtain ⟨m, hm⟩ := hdiff
    have hr10 : (r1 : ℝ) ≠ 0 := by exact_mod_cast (show r1 ≠ 0 by omega)
    have hr20 : (r2 : ℝ) ≠ 0 := by exact_mod_cast (show r2 ≠ 0 by omega)
    have harg : ((b : ℝ) * (k : ℝ)) / ((r1 * r2 : ℕ) : ℝ) =
        ((p.1 : ℝ) * (k : ℝ)) / (r1 : ℝ) + ((p.2 : ℝ) * (k : ℝ)) / (r2 : ℝ) + ((m * k : ℤ) : ℝ) := by
      have hmR : (b : ℝ) = (p.1 : ℝ) * (r2 : ℝ) + (p.2 : ℝ) * (r1 : ℝ) + (r1 : ℝ) * (r2 : ℝ) * (m : ℝ) := by
        have h1' : (b : ℤ) = (p.1 : ℤ) * (r2 : ℤ) + (p.2 : ℤ) * (r1 : ℤ) + (r1 : ℤ) * (r2 : ℤ) * m := by
          push_cast at hm; linarith
        exact_mod_cast h1'
      rw [hmR, Nat.cast_mul]; push_cast; field_simp [hr10, hr20]
    rw [harg, ee_add_int]
  symm
  refine Finset.sum_bij (fun p _ => (p.1 * r2 + p.2 * r1 - 1) % (r1 * r2) + 1) ?_ ?_ ?_ ?_
  · intro p hp; exact (hmap p hp).1
  · intro p1 hp1 p2 hp2 heq
    obtain ⟨h11, h12⟩ := mem_product.mp hp1
    obtain ⟨h21, h22⟩ := mem_product.mp hp2
    have h1a := mem_Icc.mp (mem_filter.mp h11).1
    have h1b := mem_Icc.mp (mem_filter.mp h12).1
    have h2a := mem_Icc.mp (mem_filter.mp h21).1
    have h2b := mem_Icc.mp (mem_filter.mp h22).1
    have hpos1 : 1 ≤ p1.1 * r2 + p1.2 * r1 := by nlinarith
    have hpos2 : 1 ≤ p2.1 * r2 + p2.2 * r1 := by nlinarith
    have hmod_eq : p1.1 * r2 + p1.2 * r1 ≡ p2.1 * r2 + p2.2 * r1 [MOD r1 * r2] := by
      have h1' : (p1.1 * r2 + p1.2 * r1 - 1) % (r1 * r2) + 1 ≡ p1.1 * r2 + p1.2 * r1 [MOD r1 * r2] := by
        have := (Nat.mod_modEq (p1.1 * r2 + p1.2 * r1 - 1) (r1 * r2)).add_right 1
        rwa [Nat.sub_add_cancel hpos1] at this
      have h2' : (p2.1 * r2 + p2.2 * r1 - 1) % (r1 * r2) + 1 ≡ p2.1 * r2 + p2.2 * r1 [MOD r1 * r2] := by
        have := (Nat.mod_modEq (p2.1 * r2 + p2.2 * r1 - 1) (r1 * r2)).add_right 1
        rwa [Nat.sub_add_cancel hpos2] at this
      exact h1'.symm.trans (heq ▸ h2')
    have hm1 : p1.1 * r2 ≡ p2.1 * r2 [MOD r1] := by
      have h' := hmod_eq.of_dvd (dvd_mul_right r1 r2)
      change (p1.1 * r2 + p1.2 * r1) % r1 = (p2.1 * r2 + p2.2 * r1) % r1 at h'
      rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h'
    have hm2 : p1.2 * r1 ≡ p2.2 * r1 [MOD r2] := by
      have h' := hmod_eq.of_dvd (dvd_mul_left r2 r1)
      change (p1.1 * r2 + p1.2 * r1) % r2 = (p2.1 * r2 + p2.2 * r1) % r2 at h'
      rw [add_comm (p1.1 * r2), add_comm (p2.1 * r2), Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at h'
      exact h'
    have hp1_mod : p1.1 ≡ p2.1 [MOD r1] := Nat.ModEq.cancel_right_of_coprime hcop hm1
    have hp2_mod : p1.2 ≡ p2.2 [MOD r2] := Nat.ModEq.cancel_right_of_coprime hcop.symm hm2
    have h1_eq : p1.1 = p2.1 := by
      rcases eq_or_lt_of_le h1a.2 with he1 | hlt1
      · rcases eq_or_lt_of_le h2a.2 with he2 | hlt2
        · omega
        · change p1.1 % r1 = p2.1 % r1 at hp1_mod
          rw [he1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hp1_mod; omega
      · rcases eq_or_lt_of_le h2a.2 with he2 | hlt2
        · change p1.1 % r1 = p2.1 % r1 at hp1_mod
          rw [he2, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hp1_mod; omega
        · change p1.1 % r1 = p2.1 % r1 at hp1_mod
          rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hp1_mod
    have h2_eq : p1.2 = p2.2 := by
      rcases eq_or_lt_of_le h1b.2 with he1 | hlt1
      · rcases eq_or_lt_of_le h2b.2 with he2 | hlt2
        · omega
        · change p1.2 % r2 = p2.2 % r2 at hp2_mod
          rw [he1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hp2_mod; omega
      · rcases eq_or_lt_of_le h2b.2 with he2 | hlt2
        · change p1.2 % r2 = p2.2 % r2 at hp2_mod
          rw [he2, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hp2_mod; omega
        · change p1.2 % r2 = p2.2 % r2 at hp2_mod
          rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hp2_mod
    exact Prod.ext h1_eq h2_eq
  · intro b hb
    have hbc := (mem_filter.mp hb).2
    have hbI := mem_Icc.mp (mem_filter.mp hb).1
    have hbc1 : Nat.Coprime b r1 := (Nat.coprime_mul_iff_right.mp hbc).1
    have hbc2 : Nat.Coprime b r2 := (Nat.coprime_mul_iff_right.mp hbc).2
    -- Find inverse of r2 mod r1 and r1 mod r2 via gcdA/gcdB or Nat.chineseRemainder
    let inv2 := Nat.chineseRemainder hcop 1 0
    let inv1 := Nat.chineseRemainder hcop 0 1
    -- Wait: simpler: `a1 = (b * r2^(r1.totient - 1) - 1) % r1 + 1`? Or just use `ZMod.inv` / `Nat.chineseRemainder`!
    have hinv2 : ∃ u : ℕ, u * r2 ≡ 1 [MOD r1] := by
      refine ⟨(r2 : ZMod r1)⁻¹.val, ?_⟩
      have : NeZero r1 := ⟨by omega⟩
      have hu : ((r2 : ZMod r1)⁻¹ * (r2 : ZMod r1)) = 1 :=
        ZMod.inv_mul_of_unit _ (ZMod.unitOfCoprime r2 hcop.symm).isUnit
      have hcast : (((r2 : ZMod r1)⁻¹.val * r2 : ℕ) : ZMod r1) = ((1 : ℕ) : ZMod r1) := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hu
      exact (ZMod.natCast_eq_natCast_iff _ _ r1).mp hcast
    have hinv1 : ∃ v : ℕ, v * r1 ≡ 1 [MOD r2] := by
      refine ⟨(r1 : ZMod r2)⁻¹.val, ?_⟩
      have : NeZero r2 := ⟨by omega⟩
      have hv : ((r1 : ZMod r2)⁻¹ * (r1 : ZMod r2)) = 1 :=
        ZMod.inv_mul_of_unit _ (ZMod.unitOfCoprime r1 hcop).isUnit
      have hcast : (((r1 : ZMod r2)⁻¹.val * r1 : ℕ) : ZMod r2) = ((1 : ℕ) : ZMod r2) := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hv
      exact (ZMod.natCast_eq_natCast_iff _ _ r2).mp hcast
    obtain ⟨u, hu⟩ := hinv2
    obtain ⟨v, hv⟩ := hinv1
    set a1 := (b * u + r1 - 1) % r1 + 1
    set a2 := (b * v + r2 - 1) % r2 + 1
    have ha1_mod : a1 ≡ b * u [MOD r1] := by
      dsimp only [a1]
      have h1' : (b * u + r1 - 1) % r1 + 1 ≡ (b * u + r1 - 1) + 1 [MOD r1] := (Nat.mod_modEq _ _).add_right 1
      rw [Nat.sub_add_cancel (by omega)] at h1'
      exact h1'.trans (by change (b * u + r1) % r1 = (b * u) % r1; rw [Nat.add_mod_right])
    have ha2_mod : a2 ≡ b * v [MOD r2] := by
      dsimp only [a2]
      have h1' : (b * v + r2 - 1) % r2 + 1 ≡ (b * v + r2 - 1) + 1 [MOD r2] := (Nat.mod_modEq _ _).add_right 1
      rw [Nat.sub_add_cancel (by omega)] at h1'
      exact h1'.trans (by change (b * v + r2) % r2 = (b * v) % r2; rw [Nat.add_mod_right])
    have ha1_cop : Nat.Coprime a1 r1 := by
      rw [Nat.coprime_iff_gcd_eq_one, ha1_mod.gcd_eq]
      have hu_cop : Nat.Coprime u r1 := by
        have := (hu.gcd_eq)
        rw [Nat.gcd_one_left] at this
        exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_iff_gcd_eq_one.mpr this)).1
      exact (hbc1.mul_left hu_cop).gcd_eq_one
    have ha2_cop : Nat.Coprime a2 r2 := by
      rw [Nat.coprime_iff_gcd_eq_one, ha2_mod.gcd_eq]
      have hv_cop : Nat.Coprime v r2 := by
        have := (hv.gcd_eq)
        rw [Nat.gcd_one_left] at this
        exact (Nat.coprime_mul_iff_left.mp (Nat.coprime_iff_gcd_eq_one.mpr this)).1
      exact (hbc2.mul_left hv_cop).gcd_eq_one
    have ha1_mem : a1 ∈ (Finset.Icc 1 r1).filter (fun a => Nat.Coprime a r1) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (b * u + r1 - 1) hr1; omega⟩, ha1_cop⟩
    have ha2_mem : a2 ∈ (Finset.Icc 1 r2).filter (fun a => Nat.Coprime a r2) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (b * v + r2 - 1) hr2; omega⟩, ha2_cop⟩
    refine ⟨(a1, a2), mem_product.mpr ⟨ha1_mem, ha2_mem⟩, ?_⟩
    have ha1_pos : 1 ≤ a1 := by dsimp only [a1]; omega
    have ha2_pos : 1 ≤ a2 := by dsimp only [a2]; omega
    have hpos_sum : 1 ≤ a1 * r2 + a2 * r1 := by nlinarith
    have hmod_r1 : a1 * r2 + a2 * r1 ≡ b [MOD r1] := by
      have h1 : a1 * r2 + a2 * r1 ≡ a1 * r2 [MOD r1] := by
        change (a1 * r2 + a2 * r1) % r1 = (a1 * r2) % r1; rw [Nat.add_mul_mod_self_right]
      have h2 : a1 * r2 ≡ b * (u * r2) [MOD r1] := by
        simpa [mul_assoc] using ha1_mod.mul_right r2
      have h3 : b * (u * r2) ≡ b * 1 [MOD r1] := hu.mul_left b
      simpa using h1.trans (h2.trans h3)
    have hmod_r2 : a1 * r2 + a2 * r1 ≡ b [MOD r2] := by
      have h1 : a1 * r2 + a2 * r1 ≡ a2 * r1 [MOD r2] := by
        change (a1 * r2 + a2 * r1) % r2 = (a2 * r1) % r2; rw [add_comm, Nat.add_mul_mod_self_right]
      have h2 : a2 * r1 ≡ b * (v * r1) [MOD r2] := by
        simpa [mul_assoc] using ha2_mod.mul_right r1
      have h3 : b * (v * r1) ≡ b * 1 [MOD r2] := hv.mul_left b
      simpa using h1.trans (h2.trans h3)
    have hmod_mul : a1 * r2 + a2 * r1 ≡ b [MOD r1 * r2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_r1, hmod_r2⟩
    have hres_mod : (a1 * r2 + a2 * r1 - 1) % (r1 * r2) + 1 ≡ b [MOD r1 * r2] := by
      have h1' : (a1 * r2 + a2 * r1 - 1) % (r1 * r2) + 1 ≡ (a1 * r2 + a2 * r1 - 1) + 1 [MOD r1 * r2] :=
        (Nat.mod_modEq _ _).add_right 1
      rw [Nat.sub_add_cancel hpos_sum] at h1'
      exact h1'.trans hmod_mul
    have hres_lt : (a1 * r2 + a2 * r1 - 1) % (r1 * r2) + 1 ≤ r1 * r2 := by
      have := Nat.mod_lt (a1 * r2 + a2 * r1 - 1) (Nat.mul_pos hr1 hr2); omega
    dsimp only
    rcases eq_or_lt_of_le hres_lt with he1 | hlt1
    · rcases eq_or_lt_of_le hbI.2 with he2 | hlt2
      · omega
      · change _ % (r1 * r2) = b % (r1 * r2) at hres_mod
        rw [he1, Nat.mod_self, Nat.mod_eq_of_lt hlt2] at hres_mod; omega
    · rcases eq_or_lt_of_le hbI.2 with he2 | hlt2
      · change _ % (r1 * r2) = b % (r1 * r2) at hres_mod
        rw [he2, Nat.mod_self, Nat.mod_eq_of_lt hlt1] at hres_mod; omega
      · change _ % (r1 * r2) = b % (r1 * r2) at hres_mod
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hres_mod
  · intro p hp; exact (hmap p hp).2.symm

/-- Exact finite Ramanujan-sum identity over divisors of `W = primorial D` for a single integer `k`. -/
lemma ramanujan_divisors_primorial (D : ℕ) (k : ℤ) :
    (∑ r ∈ (TZPS.primorial D).divisors,
      (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
        ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r), ee (((a : ℝ) * (k : ℝ)) / (r : ℝ))) =
    ∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime,
      if (p : ℤ) ∣ k then (0 : ℂ) else (p : ℂ) / ((p : ℂ) - 1) := by
  let f : ℕ → ℂ := fun r =>
    (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
      ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r), ee (((a : ℝ) * (k : ℝ)) / (r : ℝ))
  have hf1 : f 1 = 1 := by
    dsimp only [f]
    have hset : (Finset.Icc 1 1).filter (fun a => Nat.Coprime a 1) = {1} := by ext a; simp
    rw [hset, Finset.sum_singleton]
    have harg : (((1 : ℕ) : ℝ) * (k : ℝ)) / ((1 : ℕ) : ℝ) = (k : ℝ) := by simp
    rw [harg, ee_int]; simp
  have hfmul : ∀ {r1 r2 : ℕ}, 1 ≤ r1 → 1 ≤ r2 → Nat.Coprime r1 r2 → f (r1 * r2) = f r1 * f r2 := by
    intro r1 r2 hr1 hr2 hcop
    dsimp only [f]
    rw [ramanujan_mul_coprime hr1 hr2 hcop k, Nat.totient_mul hcop,
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
    push_cast; ring
  have hgen : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      (∑ r ∈ (∏ p ∈ P, p).divisors, f r) =
        ∏ p ∈ P, if (p : ℤ) ∣ k then (0 : ℂ) else (p : ℂ) / ((p : ℂ) - 1) := by
    intro P hP
    induction P using Finset.induction_on with
    | empty => simp [hf1]
    | insert q P hq ih =>
      have hqp := hP q (mem_insert_self q P)
      have hP' := fun p hp => hP p (mem_insert_of_mem hp)
      set M := ∏ p ∈ P, p
      have hM_pos : 1 ≤ M := Finset.prod_pos fun p hp => (hP' p hp).pos
      have hcop : Nat.Coprime q M :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hqp (hP' p hp)).mpr (fun heq => hq (heq ▸ hp))
      rw [Finset.prod_insert hq, Finset.prod_insert hq]
      have hdiv_eq : (q * M).divisors = (q.divisors ×ˢ M.divisors).image (fun p => p.1 * p.2) := by
        ext r
        simp only [Nat.mem_divisors, mem_image, mem_product]
        constructor
        · rintro ⟨hr, _⟩
          refine ⟨(Nat.gcd r q, Nat.gcd r M), ⟨⟨Nat.gcd_dvd_right _ _, hqp.ne_zero⟩,
            ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩, ?_⟩
          have h1 : Nat.gcd r (q * M) = r := Nat.gcd_eq_left hr
          dsimp only
          rw [← hcop.gcd_mul r, h1]
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, _⟩, ⟨hb, _⟩⟩, rfl⟩
          exact ⟨Nat.mul_dvd_mul ha hb, Nat.mul_ne_zero hqp.ne_zero (by omega)⟩
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (((q.divisors ×ˢ M.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))) := by
        intro p1 hp1 p2 hp2 heq
        obtain ⟨h1a, h1b⟩ := mem_product.mp (Finset.mem_coe.mp hp1)
        obtain ⟨h2a, h2b⟩ := mem_product.mp (Finset.mem_coe.mp hp2)
        have hc1 : Nat.Coprime p1.1 p2.2 := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h1a) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors h2b)
        have hc2 : Nat.Coprime p2.1 p1.2 := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors h2a) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors h1b)
        have hd1 : p1.1 ∣ p2.1 := hc1.dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
        have hd2 : p2.1 ∣ p1.1 := hc2.dvd_of_dvd_mul_right ⟨p2.2, heq⟩
        have ha_eq : p1.1 = p2.1 := Nat.dvd_antisymm hd1 hd2
        have hp1_ne : p1.1 ≠ 0 := (Nat.pos_of_mem_divisors h1a).ne'
        dsimp only at heq
        have hb_eq : p1.2 = p2.2 := mul_left_cancel₀ hp1_ne (by rw [heq, ha_eq])
        exact Prod.ext ha_eq hb_eq
      rw [hdiv_eq, Finset.sum_image hinj, Finset.sum_product]
      have hterm : ∀ a ∈ q.divisors, ∀ b ∈ M.divisors, f (a * b) = f a * f b := fun a ha b hb =>
        hfmul (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha) |>.coprime_dvd_right (Nat.dvd_of_mem_divisors hb))
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
      rw [← Finset.sum_mul_sum, ih hP']
      congr 1
      rw [Nat.Prime.divisors hqp, Finset.sum_pair hqp.ne_one.symm, hf1]
      dsimp only [f]
      rw [ArithmeticFunction.moebius_apply_prime hqp, Nat.totient_prime hqp, ramanujan_prime q hqp k]
      have hq1 : (q : ℂ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith
      have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hqp.one_le, Nat.cast_one]
      rw [hsub]
      split_ifs with hdiv
      · push_cast; field_simp [hq1]; ring
      · push_cast; field_simp [hq1]; ring
  exact hgen _ (fun p hp => (mem_filter.mp hp).2)

private lemma sum_swap_V (S : Finset ℕ) (V : Finset ℕ) (n : ℕ) :
    (∑ r ∈ S,
        (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
          ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
            ∑ v ∈ V, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) =
      ∑ v ∈ V, ∑ r ∈ S,
        (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
          ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
            ee (((a : ℝ) * (((v : ℤ) - 2 * (n : ℤ) : ℤ) : ℝ)) / (r : ℝ)) := by
  have h1 : ∀ r ∈ S,
      (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
        (∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
          ∑ v ∈ V, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) =
      ∑ v ∈ V, (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
        ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
          ee (((a : ℝ) * (((v : ℤ) - 2 * (n : ℤ) : ℤ) : ℝ)) / (r : ℝ)) := by
    intro r _
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    refine congrArg ((((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    refine congrArg ee ?_
    push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]

/-- Exact finite Ramanujan-sum identity summed over `v ∈ VSet D`: equals `(W / φ(W)) * |VGood D n|`. -/
lemma ramanujan_VSet_sum (D n : ℕ) :
    (∑ r ∈ (TZPS.primorial D).divisors,
      (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
        ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
          ∑ v ∈ VSet D, ee (((a : ℝ) * ((v : ℝ) - 2 * (n : ℝ))) / (r : ℝ))) =
    (((TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ) * ((VGood D n).card : ℝ)) : ℂ) := by
  classical
  rw [sum_swap_V (TZPS.primorial D).divisors (VSet D) n]
  have hinner : ∀ v ∈ VSet D,
      (∑ r ∈ (TZPS.primorial D).divisors,
        (((ArithmeticFunction.moebius r : ℝ) / (r.totient : ℝ) : ℝ) : ℂ) *
          ∑ a ∈ (Finset.Icc 1 r).filter (fun a => Nat.Coprime a r),
            ee (((a : ℝ) * (((v : ℤ) - 2 * (n : ℤ) : ℤ) : ℝ)) / (r : ℝ))) =
      if v ∈ VGood D n then (((TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ)) : ℂ) else 0 := by
    intro v hv
    rw [ramanujan_divisors_primorial D ((v : ℤ) - 2 * (n : ℤ))]
    have hv_lt : v < TZPS.primorial D := (mem_VSet_iff.mp hv).1
    have hV_all := (mem_VSet_iff.mp hv).2
    by_cases hvg : v ∈ VGood D n
    · rw [if_pos hvg]
      have hG_all := (mem_VGood_iff.mp hvg).2
      have hnd : ∀ p ∈ (Finset.Icc 2 D).filter Nat.Prime, ¬ ((p : ℤ) ∣ (v : ℤ) - 2 * (n : ℤ)) := by
        intro p hp hdiv
        have hneq : v % p ≠ (2 * n) % p := (mem_filter.mp (hG_all p hp)).2
        have hmod : (v : ℤ) ≡ (2 * n : ℕ) [ZMOD (p : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          have : (2 * n : ℕ) - (v : ℤ) = -((v : ℤ) - 2 * (n : ℤ)) := by push_cast; ring
          rw [this]; exact dvd_neg.mpr hdiv
        exact hneq (Int.natCast_modEq_iff.mp hmod)
      rw [Finset.prod_congr rfl fun p hp => if_neg (hnd p hp)]
      have hcast_prod : (∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (p : ℂ) / ((p : ℂ) - 1)) =
          (((∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun _ _ => ?_
        push_cast; rfl
      rw [hcast_prod, ← primorial_div_totient_eq_prod]
      push_cast; rfl
    · rw [if_neg hvg]
      have hex : ∃ p ∈ (Finset.Icc 2 D).filter Nat.Prime, (p : ℤ) ∣ (v : ℤ) - 2 * (n : ℤ) := by
        by_contra hall
        push Not at hall
        apply hvg
        rw [mem_VGood_iff]
        refine ⟨hv_lt, fun p hp => mem_filter.mpr ⟨hV_all p hp, fun heq => ?_⟩⟩
        have hmod : (v : ℤ) ≡ (2 * n : ℕ) [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr heq
        have hdvd := Int.modEq_iff_dvd.mp hmod
        have hneg : (v : ℤ) - 2 * (n : ℤ) = -(((2 * n : ℕ) : ℤ) - (v : ℤ)) := by push_cast; ring
        exact hall p hp (hneg ▸ dvd_neg.mpr hdvd)
      obtain ⟨p, hp, hdvd⟩ := hex
      exact Finset.prod_eq_zero hp (if_pos hdvd)
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (VSet D).filter (fun v => v ∈ VGood D n) = VGood D n := by
    ext v
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.filter_subset _ _ h, h⟩⟩
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  push_cast; rfl

/-- Mertens upper bound on `primorial D / phi(primorial D)` from `Mertens1874ThreePrimeTheorems`. -/
lemma primorial_div_totient_mertens :
    ∃ C_M : ℝ, 0 < C_M ∧ ∃ D_M : ℕ, 4 ≤ D_M ∧ ∀ D : ℕ, D_M ≤ D →
      (TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ) ≤ C_M * Real.log (D : ℝ) := by
  obtain ⟨_, γ, C, hC, _, hMert⟩ := Conjectures.Goldbach.Mertens1874ThreePrimeTheorems
  set eg : ℝ := Real.exp (-γ)
  have heg_pos : 0 < eg := Real.exp_pos _
  obtain ⟨D0, hD0⟩ := exists_nat_gt (Real.exp (2 * C / eg))
  refine ⟨2 / eg, by positivity, max D0 4, le_max_right _ _, fun D hD => ?_⟩
  have hD4 : 4 ≤ D := le_trans (le_max_right _ _) hD
  have hD0_le : D0 ≤ D := le_trans (le_max_left _ _) hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlog_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
  have hlog_gt : 2 * C / eg < Real.log (D : ℝ) := by
    have h1 : Real.exp (2 * C / eg) < (D : ℝ) := lt_of_lt_of_le hD0 (by exact_mod_cast hD0_le)
    exact (Real.lt_log_iff_exp_lt hD_pos).mpr h1
  have h3 := (hMert D (by omega)).2.2
  have hprod_eq : (∏ p ∈ (Finset.Icc 2 D).filter Nat.Prime, ((1 : ℝ) - 1 / (p : ℝ))) =
      ((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ) := by
    have h1 := primorial_div_totient_eq_prod D
    have hinv : ((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ) =
        ((TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ))⁻¹ := (inv_div _ _).symm
    rw [hinv, h1, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
    rw [inv_div]; field_simp [hp0]
  have hlo : eg / (2 * Real.log (D : ℝ)) ≤ ((TZPS.primorial D).totient : ℝ) / (TZPS.primorial D : ℝ) := by
    have habs := (abs_le.mp h3).1
    have hfilt_eq : @Finset.filter ℕ Nat.Prime (fun x => Classical.propDecidable (Nat.Prime x)) (Finset.Icc 2 D) =
        (Finset.Icc 2 D).filter Nat.Prime := by
      ext p; simp only [mem_filter]
    rw [hfilt_eq, hprod_eq] at habs
    have hC_le : C / (Real.log (D : ℝ)) ^ 2 ≤ eg / (2 * Real.log (D : ℝ)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlog_pos) (by positivity)]
      have hm := mul_le_mul_of_nonneg_left hlog_gt.le heg_pos.le
      have hcan : eg * (2 * C / eg) = 2 * C := by field_simp [heg_pos.ne']
      rw [hcan] at hm
      nlinarith [hlog_pos]
    dsimp only [eg] at hC_le ⊢
    have hhalf : Real.exp (-γ) / Real.log (D : ℝ) - Real.exp (-γ) / (2 * Real.log (D : ℝ)) =
        Real.exp (-γ) / (2 * Real.log (D : ℝ)) := by field_simp [hlog_pos.ne']; ring
    linarith
  have hphi_pos : (0 : ℝ) < ((TZPS.primorial D).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (TZPS.primorial_pos D)
  have hW_pos : (0 : ℝ) < (TZPS.primorial D : ℝ) := by exact_mod_cast TZPS.primorial_pos D
  rw [div_le_iff₀ hphi_pos]
  have hlo2 := (div_le_div_iff₀ (by positivity) hW_pos).mp hlo
  have hre : (2 / eg) * Real.log (D : ℝ) * ((TZPS.primorial D).totient : ℝ) =
      (2 * Real.log (D : ℝ) * ((TZPS.primorial D).totient : ℝ)) / eg := by ring
  rw [hre, le_div_iff₀ heg_pos]
  linarith

end AkenoGap
