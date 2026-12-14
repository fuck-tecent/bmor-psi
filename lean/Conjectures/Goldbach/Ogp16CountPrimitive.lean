import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.SplitRad
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card

/-
Uniform counting bound for fixed non-exceptional hyperbolic signatures with
primitive bases (Ogp16CountPrimitive). Uses the local comparison and one-charge-per-prime
argument of OurGoldbachProofs/anon-manuscript (project 16, Section 6,
Uniform counts on products of projective lines) combined with the verified
uniform linear forms theorem OAI.NumberTheory.Vojta.Unbounded.LinearForms.uniformFormsBound
from Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part181Bounds.
-/

noncomputable section

namespace Ogp16CountPrimitiveAux

open Filter Real MvPolynomial NumberField
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Goldbach.Splits

/-! ### Section 1: Minimal hyperbolic weights -/

def minWeightSorted (i j : ℕ) : ℕ × ℕ × ℕ :=
  if i = 2 then
    if j = 3 then (2, 3, 7)
    else if j = 4 then (2, 4, 5)
    else (2, 5, 5)
  else if i = 3 then
    if j = 3 then (3, 3, 4)
    else (3, 4, 4)
  else (4, 4, 4)

lemma minWeightSorted_spec {i j k : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hhyp : i * j + j * k + i * k < i * j * k) :
    let w := minWeightSorted i j
    w.1 ≤ i ∧ w.2.1 ≤ j ∧ w.2.2 ≤ k ∧
    w.1 ∣ 420 ∧ w.2.1 ∣ 420 ∧ w.2.2 ∣ 420 ∧
    2 ≤ w.1 ∧ w.1 ≤ 7 ∧ 2 ≤ w.2.1 ∧ w.2.1 ≤ 7 ∧ 2 ≤ w.2.2 ∧ w.2.2 ≤ 7 ∧
    420 / w.1 + 420 / w.2.1 + 420 / w.2.2 ≤ 410 := by
  dsimp only [minWeightSorted]
  split_ifs with h1 h2 h3 h4 h5
  · subst h1; subst h2
    have hk : 7 ≤ k := by nlinarith
    dsimp only
    exact ⟨by omega, by omega, hk, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · subst h1; subst h3
    have hk : 5 ≤ k := by nlinarith
    dsimp only
    exact ⟨by omega, by omega, hk, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · subst h1
    have hj : 5 ≤ j := by
      have : j ≠ 2 := by intro hj2; subst hj2; nlinarith
      omega
    have hk : 5 ≤ k := by omega
    dsimp only
    exact ⟨by omega, hj, hk, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · subst h4; subst h5
    have hk : 4 ≤ k := by nlinarith
    dsimp only
    exact ⟨by omega, by omega, hk, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · subst h4
    have hj : 4 ≤ j := by omega
    have hk : 4 ≤ k := by omega
    dsimp only
    exact ⟨by omega, hj, hk, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · have hi4 : 4 ≤ i := by omega
    dsimp only
    exact ⟨hi4, by omega, by omega, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

def minWeight (i j k : ℕ) : ℕ × ℕ × ℕ :=
  if i ≤ j then
    if j ≤ k then minWeightSorted i j
    else if i ≤ k then
      let w := minWeightSorted i k
      (w.1, w.2.2, w.2.1)
    else
      let w := minWeightSorted k i
      (w.2.1, w.2.2, w.1)
  else
    if i ≤ k then
      let w := minWeightSorted j i
      (w.2.1, w.1, w.2.2)
    else if j ≤ k then
      let w := minWeightSorted j k
      (w.2.2, w.1, w.2.1)
    else
      let w := minWeightSorted k j
      (w.2.2, w.2.1, w.1)

lemma minWeight_spec {i j k : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hhyp : i * j + j * k + i * k < i * j * k) :
    let w := minWeight i j k
    w.1 ≤ i ∧ w.2.1 ≤ j ∧ w.2.2 ≤ k ∧
    w.1 ∣ 420 ∧ w.2.1 ∣ 420 ∧ w.2.2 ∣ 420 ∧
    2 ≤ w.1 ∧ w.1 ≤ 7 ∧ 2 ≤ w.2.1 ∧ w.2.1 ≤ 7 ∧ 2 ≤ w.2.2 ∧ w.2.2 ≤ 7 ∧
    420 / w.1 + 420 / w.2.1 + 420 / w.2.2 ≤ 410 := by
  dsimp only [minWeight]
  split_ifs with h1 h2 h3 h4 h5
  · exact minWeightSorted_spec hi h1 h2 hhyp
  · have hs := minWeightSorted_spec hi h3 (le_of_not_ge h2) (by linarith)
    dsimp only
    exact ⟨hs.1, hs.2.2.1, hs.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.1,
      hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, by omega⟩
  · have hs := minWeightSorted_spec hk (le_of_not_ge h3) h1 (by linarith)
    dsimp only
    exact ⟨hs.2.1, hs.2.2.1, hs.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, by omega⟩
  · have hs := minWeightSorted_spec hj (le_of_not_ge h1) h4 (by linarith)
    dsimp only
    exact ⟨hs.2.1, hs.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, by omega⟩
  · have hs := minWeightSorted_spec hj h5 (le_of_not_ge h4) (by linarith)
    dsimp only
    exact ⟨hs.2.2.1, hs.1, hs.2.1, hs.2.2.2.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1, by omega⟩
  · have hs := minWeightSorted_spec hk (le_of_not_ge h5) (le_of_not_ge h1) (by linarith)
    dsimp only
    exact ⟨hs.2.2.1, hs.2.1, hs.1, hs.2.2.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, by omega⟩

lemma exists_minWeight {i j k : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hhyp : i * j + j * k + i * k < i * j * k) :
    ∃ b1 b2 b3 : ℕ,
      b1 ≤ i ∧ b2 ≤ j ∧ b3 ≤ k ∧
      b1 ∣ 420 ∧ b2 ∣ 420 ∧ b3 ∣ 420 ∧
      2 ≤ b1 ∧ b1 ≤ 7 ∧ 2 ≤ b2 ∧ b2 ≤ 7 ∧ 2 ≤ b3 ∧ b3 ≤ 7 ∧
      420 / b1 + 420 / b2 + 420 / b3 ≤ 410 :=
  ⟨_, _, _, minWeight_spec hi hj hk hhyp⟩

/-! ### Section 2: Weighted reduced triples and one-charge-per-prime -/

structure WTriple where
  u1 : ℕ
  u2 : ℕ
  u3 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  pos1 : 0 < u1
  pos2 : 0 < u2
  sum_eq : u1 + u2 = u3
  cop12 : u1.Coprime u2
  b1_dvd : b1 ∣ 420
  b2_dvd : b2 ∣ 420
  b3_dvd : b3 ∣ 420
  b1_lo : 2 ≤ b1
  b1_hi : b1 ≤ 7
  b2_lo : 2 ≤ b2
  b2_hi : b2 ≤ 7
  b3_lo : 2 ≤ b3
  b3_hi : b3 ≤ 7
  wt_sum : 420 / b1 + 420 / b2 + 420 / b3 ≤ 410

lemma WTriple.pos3 (t : WTriple) : 0 < t.u3 := by
  have := t.pos1; have := t.sum_eq; omega

lemma WTriple.prod_pos (t : WTriple) : 0 < t.u1 * t.u2 * t.u3 :=
  Nat.mul_pos (Nat.mul_pos t.pos1 t.pos2) t.pos3

lemma WTriple.u1_le (t : WTriple) : t.u1 ≤ t.u3 := by
  have := t.sum_eq; omega

lemma WTriple.u2_le (t : WTriple) : t.u2 ≤ t.u3 := by
  have := t.sum_eq; omega

lemma WTriple.cop13 (t : WTriple) : t.u1.Coprime t.u3 := by
  rw [← t.sum_eq]; exact Nat.coprime_self_add_right.mpr t.cop12

lemma WTriple.cop23 (t : WTriple) : t.u2.Coprime t.u3 := by
  rw [← t.sum_eq, add_comm]; exact Nat.coprime_self_add_right.mpr t.cop12.symm

def LocalCharge (u : Fin 7 → WTriple) : Prop :=
  ∀ p : ℕ, p.Prime →
    (∃ j0 : Fin 7, ¬ p ∣ (u j0).u1 * (u j0).u2 * (u j0).u3) →
    ∀ j : Fin 7,
      (p ∣ (u j).u1 → (u j).b1 ≤ (u j).u1.factorization p) ∧
      (p ∣ (u j).u2 → (u j).b2 ≤ (u j).u2.factorization p) ∧
      (p ∣ (u j).u3 → (u j).b3 ≤ (u j).u3.factorization p)

lemma div_420_ge_60 {b : ℕ} (hb_lo : 2 ≤ b) (hb_hi : b ≤ 7) : 60 ≤ 420 / b := by
  have h1 : 60 * b ≤ 420 := by omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr h1

lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {p : ℕ}
    (hp : p.Prime) (hd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hd; exact (hp.ne_one hd).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hdi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

lemma finsupp_sum_apply_nat {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ →₀ ℕ) (p : ℕ) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]

lemma rad_factorization_eq_one {M p : ℕ} (hM : 0 < M) (hp : p.Prime) (hd : p ∣ M) :
    (rad M).factorization p = 1 := by
  have hsq : Squarefree (rad M) := by
    unfold rad
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hq2
    have hmem : q ∈ M.primeFactors := by
      have hqd : q ∣ ∏ r ∈ M.primeFactors, r := dvd_trans (dvd_mul_left q q) hq2
      obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod hq hqd
      have hrp := Nat.prime_of_mem_primeFactors hr
      have : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr
      rwa [this]
    have hsplit : (∏ r ∈ M.primeFactors, r) = q * ∏ r ∈ M.primeFactors.erase q, r :=
      (Finset.mul_prod_erase M.primeFactors id hmem).symm
    rw [hsplit] at hq2
    have hqd2 : q ∣ ∏ r ∈ M.primeFactors.erase q, r := (mul_dvd_mul_iff_left hq.ne_zero).mp hq2
    obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod hq hqd2
    have hne : r ≠ q := (Finset.mem_erase.mp hr).1
    have hrp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hr).2
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hrp).mp hqr).symm
  have hpos : 0 < rad M := rad_pos hM
  have hd_rad : p ∣ rad M := dvd_rad hp hM hd
  have hge1 : 1 ≤ (rad M).factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (Nat.support_factorization (rad M) ▸ Nat.mem_primeFactors.mpr ⟨hp, hd_rad, hpos.ne'⟩))
  have hle1 : (rad M).factorization p ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hp2 : p * p ∣ rad M := by
      have hpow : p ^ 2 ∣ rad M := (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hgt
      simpa [sq] using hpow
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) hp2
  omega

lemma rad_pow_le (u : Fin 7 → WTriple) (hch : LocalCharge u) :
    let M := ∏ j : Fin 7, ((u j).u1 * (u j).u2 * (u j).u3)
    (rad M) ^ 420 ≤ (∏ j : Fin 7, (u j).u3) ^ 410 := by
  intro M
  have hMpos : 0 < M := Finset.prod_pos fun j _ => (u j).prod_pos
  let W : ℕ := ∏ j : Fin 7,
    ((u j).u1 ^ (420 / (u j).b1) * (u j).u2 ^ (420 / (u j).b2) * (u j).u3 ^ (420 / (u j).b3))
  have hWpos : 0 < W := Finset.prod_pos fun j _ =>
    Nat.mul_pos (Nat.mul_pos (pow_pos (u j).pos1 _) (pow_pos (u j).pos2 _)) (pow_pos (u j).pos3 _)
  have hrad_pos : 0 < (rad M) ^ 420 := pow_pos (rad_pos hMpos) 420
  have hdvd : (rad M) ^ 420 ∣ W := by
    rw [← Nat.factorization_le_iff_dvd hrad_pos.ne' hWpos.ne']
    intro p
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hpm : p ∈ M.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hdM : p ∣ M := Nat.dvd_of_mem_primeFactors hpm
      rw [rad_factorization_eq_one hMpos hp hdM, mul_one]
      have hWfac : W.factorization p = ∑ j : Fin 7,
          ((420 / (u j).b1) * (u j).u1.factorization p +
           (420 / (u j).b2) * (u j).u2.factorization p +
           (420 / (u j).b3) * (u j).u3.factorization p) := by
        dsimp only [W]
        rw [Nat.factorization_prod (fun j _ =>
          (Nat.mul_pos (Nat.mul_pos (pow_pos (u j).pos1 _) (pow_pos (u j).pos2 _))
            (pow_pos (u j).pos3 _)).ne'), finsupp_sum_apply_nat]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.factorization_mul (Nat.mul_pos (pow_pos (u j).pos1 _) (pow_pos (u j).pos2 _)).ne'
            (pow_pos (u j).pos3 _).ne',
          Nat.factorization_mul (pow_pos (u j).pos1 _).ne' (pow_pos (u j).pos2 _).ne',
          Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow]
        simp [Finsupp.coe_add, Finsupp.coe_smul]
      rw [hWfac]
      by_cases hmiss : ∃ j0 : Fin 7, ¬ p ∣ (u j0).u1 * (u j0).u2 * (u j0).u3
      · obtain ⟨j, _, hdj⟩ := prime_dvd_finset_prod hp hdM
        have hloc := hch p hp hmiss j
        have hsingle : 420 ≤
            (420 / (u j).b1) * (u j).u1.factorization p +
            (420 / (u j).b2) * (u j).u2.factorization p +
            (420 / (u j).b3) * (u j).u3.factorization p := by
          rcases hp.dvd_mul.mp hdj with h12 | h3
          · rcases hp.dvd_mul.mp h12 with h1 | h2
            · have hb := hloc.1 h1
              have hmul : 420 ≤ (420 / (u j).b1) * (u j).u1.factorization p := by
                calc 420 = (420 / (u j).b1) * (u j).b1 := (Nat.div_mul_cancel (u j).b1_dvd).symm
                  _ ≤ (420 / (u j).b1) * (u j).u1.factorization p := Nat.mul_le_mul_left _ hb
              omega
            · have hb := hloc.2.1 h2
              have hmul : 420 ≤ (420 / (u j).b2) * (u j).u2.factorization p := by
                calc 420 = (420 / (u j).b2) * (u j).b2 := (Nat.div_mul_cancel (u j).b2_dvd).symm
                  _ ≤ (420 / (u j).b2) * (u j).u2.factorization p := Nat.mul_le_mul_left _ hb
              omega
          · have hb := hloc.2.2 h3
            have hmul : 420 ≤ (420 / (u j).b3) * (u j).u3.factorization p := by
              calc 420 = (420 / (u j).b3) * (u j).b3 := (Nat.div_mul_cancel (u j).b3_dvd).symm
                _ ≤ (420 / (u j).b3) * (u j).u3.factorization p := Nat.mul_le_mul_left _ hb
            omega
        exact hsingle.trans (Finset.single_le_sum
          (f := fun r : Fin 7 =>
            (420 / (u r).b1) * (u r).u1.factorization p +
            (420 / (u r).b2) * (u r).u2.factorization p +
            (420 / (u r).b3) * (u r).u3.factorization p)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      · push Not at hmiss
        have heach : ∀ j : Fin 7, 60 ≤
            (420 / (u j).b1) * (u j).u1.factorization p +
            (420 / (u j).b2) * (u j).u2.factorization p +
            (420 / (u j).b3) * (u j).u3.factorization p := by
          intro j
          rcases hp.dvd_mul.mp (hmiss j) with h12 | h3
          · rcases hp.dvd_mul.mp h12 with h1 | h2
            · have hpos : 1 ≤ (u j).u1.factorization p :=
                (hp.pow_dvd_iff_le_factorization (u j).pos1.ne').mp (by simpa using h1)
              have h60 := div_420_ge_60 (u j).b1_lo (u j).b1_hi
              have : 60 ≤ (420 / (u j).b1) * (u j).u1.factorization p := by nlinarith
              omega
            · have hpos : 1 ≤ (u j).u2.factorization p :=
                (hp.pow_dvd_iff_le_factorization (u j).pos2.ne').mp (by simpa using h2)
              have h60 := div_420_ge_60 (u j).b2_lo (u j).b2_hi
              have : 60 ≤ (420 / (u j).b2) * (u j).u2.factorization p := by nlinarith
              omega
          · have hpos : 1 ≤ (u j).u3.factorization p :=
              (hp.pow_dvd_iff_le_factorization (u j).pos3.ne').mp (by simpa using h3)
            have h60 := div_420_ge_60 (u j).b3_lo (u j).b3_hi
            have : 60 ≤ (420 / (u j).b3) * (u j).u3.factorization p := by nlinarith
            omega
        calc 420 = ∑ _j : Fin 7, 60 := by decide
          _ ≤ _ := Finset.sum_le_sum fun j _ => heach j
    · have h0 : (rad M).factorization p = 0 := by
        by_contra hne
        have hp : p.Prime := Nat.prime_of_mem_primeFactors
          (Nat.support_factorization (rad M) ▸ Finsupp.mem_support_iff.mpr hne)
        have hpd : p ∣ rad M := Nat.dvd_of_mem_primeFactors
          (Nat.support_factorization (rad M) ▸ Finsupp.mem_support_iff.mpr hne)
        have hdM : p ∣ M := dvd_trans hpd (Nat.prod_primeFactors_dvd M)
        exact hpm (Nat.mem_primeFactors.mpr ⟨hp, hdM, hMpos.ne'⟩)
      rw [h0, mul_zero]
      exact Nat.zero_le _
  have hWle : W ≤ (∏ j : Fin 7, (u j).u3) ^ 410 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun j _ => ?_
    calc (u j).u1 ^ (420 / (u j).b1) * (u j).u2 ^ (420 / (u j).b2) * (u j).u3 ^ (420 / (u j).b3)
        ≤ (u j).u3 ^ (420 / (u j).b1) * (u j).u3 ^ (420 / (u j).b2) * (u j).u3 ^ (420 / (u j).b3) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (u j).u1_le _)
            (Nat.pow_le_pow_left (u j).u2_le _)) le_rfl
      _ = (u j).u3 ^ (420 / (u j).b1 + 420 / (u j).b2 + 420 / (u j).b3) := by
          rw [← pow_add, ← pow_add]
      _ ≤ (u j).u3 ^ 410 := Nat.pow_le_pow_right (u j).pos3 (u j).wt_sum
  exact (Nat.le_of_dvd hWpos hdvd).trans hWle

/-! ### Section 3: Linear forms setup on Option (Fin 7) -/

abbrev Alpha := Option (Fin 7)
abbrev Beta := Fin 7 → Bool
abbrev Gamma := Option (Fin 7 × Bool)

def idx (b : Beta) : Alpha → Gamma
  | none => none
  | some j => some (j, b j)

def baseBeta : Beta := fun _ => false

def mat (b : Beta) : Matrix Alpha Alpha ℤ :=
  Matrix.of fun i k =>
    match i with
    | none => if k = none then 1 else 0
    | some j =>
      if b j then
        if k = none then 1 else if k = some j then -1 else 0
      else
        if k = some j then 1 else 0

lemma mat_mul_self (b : Beta) : mat b * mat b = 1 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  cases i with
  | none =>
    cases k <;> simp [mat]
  | some j =>
    by_cases hbj : b j = true
    · have hsum : (∑ x : Alpha, mat b (some j) x * mat b x k) =
          mat b (some j) none * mat b none k + mat b (some j) (some j) * mat b (some j) k := by
        rw [Finset.sum_eq_add none (some j) (by simp)]
        · intro x _ hx
          simp [mat, hbj, hx.1, hx.2]
        · simp
        · simp
      rw [hsum]
      cases k with
      | none => simp [mat, hbj]
      | some r =>
        by_cases hr : r = j
        · subst hr; simp [mat, hbj]
        · simp [mat, hbj, hr, Ne.symm hr]
    · simp only [Bool.not_eq_true] at hbj
      have hsum : (∑ x : Alpha, mat b (some j) x * mat b x k) =
          mat b (some j) (some j) * mat b (some j) k := by
        rw [Finset.sum_eq_single (some j)]
        · intro x _ hx
          simp [mat, hbj, hx]
        · simp
      rw [hsum]
      cases k with
      | none => simp [mat, hbj]
      | some r =>
        by_cases hr : r = j
        · subst hr; simp [mat, hbj]
        · simp [mat, hbj, hr, Ne.symm hr]

def units (b : Beta) : (Matrix Alpha Alpha ℤ)ˣ :=
  ⟨mat b, mat b, mat_mul_self b, mat_mul_self b⟩

def prodOther (u : Fin 7 → WTriple) (j : Fin 7) : ℕ :=
  ∏ r ∈ Finset.univ.erase j, (u r).u3

def prodAll (u : Fin 7 → WTriple) : ℕ :=
  ∏ r : Fin 7, (u r).u3

lemma prodAll_eq_mul (u : Fin 7 → WTriple) (j : Fin 7) :
    prodAll u = (u j).u3 * prodOther u j :=
  (Finset.mul_prod_erase Finset.univ (fun r => (u r).u3) (Finset.mem_univ j)).symm

lemma prodAll_pos (u : Fin 7 → WTriple) : 0 < prodAll u :=
  Finset.prod_pos fun r _ => (u r).pos3

lemma prodOther_pos (u : Fin 7 → WTriple) (j : Fin 7) : 0 < prodOther u j :=
  Finset.prod_pos fun r _ => (u r).pos3

def forms (u : Fin 7 → WTriple) : Gamma → ℕ
  | none => prodAll u
  | some (j, false) => (u j).u1 * prodOther u j
  | some (j, true) => (u j).u2 * prodOther u j

def point (u : Fin 7 → WTriple) (i : Gamma) : ℚ := (forms u i : ℚ)

lemma forms_pos (u : Fin 7 → WTriple) (i : Gamma) : 0 < forms u i := by
  rcases i with _ | ⟨j, b⟩
  · exact prodAll_pos u
  · cases b
    · exact Nat.mul_pos (u j).pos1 (prodOther_pos u j)
    · exact Nat.mul_pos (u j).pos2 (prodOther_pos u j)

lemma forms_le (u : Fin 7 → WTriple) (i : Gamma) : forms u i ≤ prodAll u := by
  rcases i with _ | ⟨j, b⟩
  · exact le_rfl
  · cases b
    · rw [prodAll_eq_mul u j]
      exact Nat.mul_le_mul_right _ (u j).u1_le
    · rw [prodAll_eq_mul u j]
      exact Nat.mul_le_mul_right _ (u j).u2_le

lemma forms_add (u : Fin 7 → WTriple) (j : Fin 7) :
    forms u (some (j, false)) + forms u (some (j, true)) = prodAll u := by
  dsimp only [forms]
  rw [← add_mul, (u j).sum_eq, ← prodAll_eq_mul u j]

lemma basis_eq (u : Fin 7 → WTriple) (b : Beta) :
    ((units b).val.map (Int.castRingHom ℚ)).mulVec (point u ∘ idx b) =
      point u ∘ idx baseBeta := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, units]
  cases i with
  | none =>
    rw [Finset.sum_eq_single none]
    · simp [mat, idx]
    · intro x _ hx; simp [mat, hx]
    · simp
  | some j =>
    by_cases hbj : b j = true
    · rw [Finset.sum_eq_add none (some j) (by simp)]
      · have hadd : (forms u (some (j, false)) : ℚ) + (forms u (some (j, true)) : ℚ) =
            (forms u none : ℚ) := by
          exact_mod_cast forms_add u j
        simp only [mat, idx, baseBeta, point]
        simp [hbj]
        linarith
      · intro x _ hx; simp [mat, hbj, hx.1, hx.2]
      · simp
      · simp
    · simp only [Bool.not_eq_true] at hbj
      rw [Finset.sum_eq_single (some j)]
      · simp [mat, hbj, idx, baseBeta]
      · intro x _ hx; simp [mat, hbj, hx]
      · simp

def chooseBasis (u : Fin 7 → WTriple) : Place ℚ → Beta
  | .inf _ => fun j => decide ((u j).u2 < (u j).u1)
  | .fin v => fun j => decide (v.resPrime.val ∣ (u j).u2)

lemma inf_max_eq (v : InfinitePlace ℚ) (u : Fin 7 → WTriple) :
    (Place.inf v).abvMax (point u) = (prodAll u : ℝ) := by
  refine le_antisymm ((Place.inf v).abvMax_le (Nat.cast_nonneg _) fun i => ?_) ?_
  · change v (forms u i : ℚ) ≤ (prodAll u : ℝ)
    rw [InfinitePlace.map_natCast]
    exact_mod_cast forms_le u i
  · have h := (Place.inf v).le_abvMax (Set.finite_range (point u)) none
    change v (prodAll u : ℚ) ≤ _ at h
    rwa [InfinitePlace.map_natCast] at h

lemma height_le_sum (u : Fin 7 → WTriple) :
    projectiveHeight (point u) ≤ ∑ j : Fin 7, log ((u j).u3 : ℝ) := by
  have hlogN : log (prodAll u : ℝ) = ∑ j : Fin 7, log ((u j).u3 : ℝ) := by
    dsimp only [prodAll]
    rw [Nat.cast_prod, Real.log_prod fun j _ => by exact_mod_cast (u j).pos3.ne']
  rw [← hlogN]
  have hm := OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (point u))
  refine hm.le (Gauge.hasMean_arch (P := Place ℚ) (log (prodAll u : ℝ))) fun v => ?_
  cases v with
  | fin v =>
    rw [Gauge.arch_eq_zero (Place.not_isInf_fin v)]
    have hle1 : v.place.abvMax (point u) ≤ 1 :=
      v.place.abvMax_le zero_le_one fun i => fin_le v (forms u i)
    have hpos : 0 < v.place.abvMax (point u) :=
      lt_of_lt_of_le (v.abv.pos (by unfold point; exact_mod_cast (forms_pos u none).ne'))
        (v.place.le_abvMax (Set.finite_range (point u)) none)
    exact Real.log_nonpos hpos.le hle1
  | inf v =>
    rw [Gauge.arch_eq (Place.isInf_inf v), inf_max_eq v u]

lemma radical_le_41_42 (u : Fin 7 → WTriple) (hch : LocalCharge u) :
    radical (point u) ≤ (41 / 42 : ℝ) * ∑ j : Fin 7, log ((u j).u3 : ℝ) := by
  let M := ∏ j : Fin 7, ((u j).u1 * (u j).u2 * (u j).u3)
  have hMpos : 0 < M := Finset.prod_pos fun j _ => (u j).prod_pos
  have hcov : radical (point u) ≤ log (rad M : ℝ) := by
    refine rad_cover (rad_pos hMpos) (forms_pos u) fun p hp i hi => ?_
    have hsub : p ∣ M := by
      rcases i with _ | ⟨j, b⟩
      · dsimp only [forms, prodAll] at hi
        obtain ⟨r, _, hr⟩ := prime_dvd_finset_prod hp hi
        exact dvd_trans (dvd_mul_of_dvd_right hr _)
          (Finset.dvd_prod_of_mem (fun s : Fin 7 => (u s).u1 * (u s).u2 * (u s).u3)
            (Finset.mem_univ r))
      · cases b
        · rcases hp.dvd_mul.mp hi with h1 | h2
          · exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _)
              (Finset.dvd_prod_of_mem (fun s : Fin 7 => (u s).u1 * (u s).u2 * (u s).u3)
                (Finset.mem_univ j))
          · obtain ⟨r, _, hr⟩ := prime_dvd_finset_prod hp h2
            exact dvd_trans (dvd_mul_of_dvd_right hr _)
              (Finset.dvd_prod_of_mem (fun s : Fin 7 => (u s).u1 * (u s).u2 * (u s).u3)
                (Finset.mem_univ r))
        · rcases hp.dvd_mul.mp hi with h1 | h2
          · exact dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _)
              (Finset.dvd_prod_of_mem (fun s : Fin 7 => (u s).u1 * (u s).u2 * (u s).u3)
                (Finset.mem_univ j))
          · obtain ⟨r, _, hr⟩ := prime_dvd_finset_prod hp h2
            exact dvd_trans (dvd_mul_of_dvd_right hr _)
              (Finset.dvd_prod_of_mem (fun s : Fin 7 => (u s).u1 * (u s).u2 * (u s).u3)
                (Finset.mem_univ r))
    exact dvd_rad hp hMpos hsub
  have hpow := rad_pow_le u hch
  have hlog : log (((rad M ^ 420 : ℕ) : ℝ)) ≤ log ((((∏ j : Fin 7, (u j).u3) ^ 410 : ℕ) : ℝ)) := by
    refine Real.log_le_log (Nat.cast_pos.mpr (pow_pos (rad_pos hMpos) 420)) ?_
    exact_mod_cast hpow
  rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_prod,
    Real.log_prod fun j _ => by exact_mod_cast (u j).pos3.ne'] at hlog
  push_cast at hlog
  linarith

lemma fin_log_abv_choose (v : FinPlace ℚ) (u : Fin 7 → WTriple) (j : Fin 7) :
    log (v.abv (forms u (some (j, decide (v.resPrime.val ∣ (u j).u2))) : ℚ)) =
      log (v.abv ((u j).u1 : ℚ)) + log (v.abv ((u j).u2 : ℚ)) +
        log (v.abv (prodAll u : ℚ)) - log (v.abv ((u j).u3 : ℚ)) := by
  have hprod : log (v.abv (prodOther u j : ℚ)) =
      log (v.abv (prodAll u : ℚ)) - log (v.abv ((u j).u3 : ℚ)) := by
    have hmul : v.abv (prodAll u : ℚ) = v.abv ((u j).u3 : ℚ) * v.abv (prodOther u j : ℚ) := by
      rw [prodAll_eq_mul u j, Nat.cast_mul, map_mul]
    rw [hmul, Real.log_mul (v.abv.pos (by exact_mod_cast (u j).pos3.ne')).ne'
      (v.abv.pos (by exact_mod_cast (prodOther_pos u j).ne')).ne']
    ring
  by_cases hd : v.resPrime.val ∣ (u j).u2
  · simp only [hd, decide_true, forms]
    have hnd1 : ¬ v.resPrime.val ∣ (u j).u1 := fun h1 =>
      v.resPrime.property.not_dvd_one ((u j).cop12 ▸ Nat.dvd_gcd h1 hd)
    rw [Nat.cast_mul, map_mul,
      Real.log_mul (v.abv.pos (by exact_mod_cast (u j).pos2.ne')).ne'
        (v.abv.pos (by exact_mod_cast (prodOther_pos u j).ne')).ne',
      hprod, fin_one v hnd1, Real.log_one, zero_add]
    ring
  · simp only [hd, decide_false, forms]
    rw [Nat.cast_mul, map_mul,
      Real.log_mul (v.abv.pos (by exact_mod_cast (u j).pos1.ne')).ne'
        (v.abv.pos (by exact_mod_cast (prodOther_pos u j).ne')).ne',
      hprod, fin_one v hd, Real.log_one, add_zero]
    ring

lemma total_mean (u : Fin 7 → WTriple) :
    8 * projectiveHeight (point u) + (∑ j : Fin 7, log ((u j).u3 : ℝ)) - 7 * log 2 ≤
      Gauge.mean (fun v => ∑ i : Alpha, lam (point u) v (idx (chooseBasis u v) i)) := by
  let Smax : ℝ := ∑ j : Fin 7, log (max ((u j).u1 : ℝ) ((u j).u2 : ℝ))
  let F : Place ℚ → ℝ := fun v =>
    8 * log (v.abvMax (point u)) - 8 * log (v.abv (prodAll u : ℚ)) +
      (∑ j : Fin 7, (-log (v.abv ((u j).u1 : ℚ)) - log (v.abv ((u j).u2 : ℚ)) +
        log (v.abv ((u j).u3 : ℚ)))) +
      Gauge.arch v Smax
  have hF : Gauge.HasMean F (8 * projectiveHeight (point u) + Smax) := by
    have h1 := (OAI.NumberTheory.ABC.hasMean_projectiveHeight (Set.finite_range (point u))).const_mul 8
    have h2 := (Gauge.hasMean_log (P := Place ℚ) (prodAll u : ℚ)).const_mul 8
    have h3 : Gauge.HasMean (fun v : Place ℚ => ∑ j : Fin 7,
        (-log (v.abv ((u j).u1 : ℚ)) - log (v.abv ((u j).u2 : ℚ)) +
          log (v.abv ((u j).u3 : ℚ)))) 0 := by
      have hs := Gauge.hasMean_sum (s := (Finset.univ : Finset (Fin 7)))
        (f := fun j (v : Place ℚ) =>
          -log (v.abv ((u j).u1 : ℚ)) - log (v.abv ((u j).u2 : ℚ)) +
            log (v.abv ((u j).u3 : ℚ)))
        (m := fun _ => (0 : ℝ))
        (fun j _ => by
          have ha := (Gauge.hasMean_log (P := Place ℚ) ((u j).u1 : ℚ)).neg
          have hb := (Gauge.hasMean_log (P := Place ℚ) ((u j).u2 : ℚ))
          have hc := (Gauge.hasMean_log (P := Place ℚ) ((u j).u3 : ℚ))
          simpa [Gauge.abv_place] using (ha.sub hb).add hc)
      simpa using hs
    have h4 := Gauge.hasMean_arch (P := Place ℚ) Smax
    have hall := (((h1.sub h2).add h3).add h4)
    simpa [F, Gauge.abv_place] using hall
  have hle : 8 * projectiveHeight (point u) + Smax ≤
      Gauge.mean (fun v => ∑ i : Alpha, lam (point u) v (idx (chooseBasis u v) i)) := by
    refine hF.le (light_sum_lam (point u) (fun v => idx (chooseBasis u v))).hasMean fun v => ?_
    have hopt : (∑ i : Alpha, lam (point u) v (idx (chooseBasis u v) i)) =
        lam (point u) v none + ∑ j : Fin 7, lam (point u) v (some (j, chooseBasis u v j)) := by
      rw [Fintype.sum_option]
      rfl
    rw [hopt]
    cases v with
    | fin w =>
      dsimp only [F]
      rw [Gauge.arch_eq_zero (Place.not_isInf_fin w), add_zero]
      have hlam0 : lam (point u) (Place.fin w) none =
          log (w.place.abvMax (point u)) - log (w.abv (prodAll u : ℚ)) := rfl
      have hterm : ∀ j : Fin 7,
          lam (point u) (Place.fin w) (some (j, chooseBasis u (Place.fin w) j)) =
          (log (w.place.abvMax (point u)) - log (w.abv (prodAll u : ℚ))) +
            (-log (w.abv ((u j).u1 : ℚ)) - log (w.abv ((u j).u2 : ℚ)) +
              log (w.abv ((u j).u3 : ℚ))) := by
        intro j
        change log (w.place.abvMax (point u)) -
            log (w.abv (forms u (some (j, decide (w.resPrime.val ∣ (u j).u2))) : ℚ)) = _
        rw [fin_log_abv_choose w u j]
        ring
      have hsum : (∑ j : Fin 7,
          lam (point u) (Place.fin w) (some (j, chooseBasis u (Place.fin w) j))) =
          7 * (log (w.place.abvMax (point u)) - log (w.abv (prodAll u : ℚ))) +
          ∑ j : Fin 7, (-log (w.abv ((u j).u1 : ℚ)) - log (w.abv ((u j).u2 : ℚ)) +
            log (w.abv ((u j).u3 : ℚ))) := by
        calc _ = ∑ j : Fin 7, ((log (w.place.abvMax (point u)) - log (w.abv (prodAll u : ℚ))) +
              (-log (w.abv ((u j).u1 : ℚ)) - log (w.abv ((u j).u2 : ℚ)) +
                log (w.abv ((u j).u3 : ℚ)))) := Finset.sum_congr rfl fun j _ => hterm j
          _ = (∑ _j : Fin 7, (log (w.place.abvMax (point u)) - log (w.abv (prodAll u : ℚ)))) +
              ∑ j : Fin 7, (-log (w.abv ((u j).u1 : ℚ)) - log (w.abv ((u j).u2 : ℚ)) +
                log (w.abv ((u j).u3 : ℚ))) := Finset.sum_add_distrib
          _ = _ := by simp; ring
      rw [hlam0, hsum]
      change 8 * log (w.place.abvMax (point u)) - 8 * log (w.abv (prodAll u : ℚ)) +
          (∑ j : Fin 7, (-log (w.abv ((u j).u1 : ℚ)) - log (w.abv ((u j).u2 : ℚ)) +
            log (w.abv ((u j).u3 : ℚ)))) ≤ _
      linarith
    | inf w =>
      dsimp only [F, Smax]
      rw [Gauge.arch_eq (Place.isInf_inf w), inf_max_eq w u]
      have hmap : ∀ n : ℕ, (Place.inf w).abv (n : ℚ) = (n : ℝ) := fun n => by
        change w (n : ℚ) = (n : ℝ); exact InfinitePlace.map_natCast w n
      have hlam0 : lam (point u) (Place.inf w) none = 0 := by
        simp only [lam, point, inf_max_eq w u, hmap, forms, sub_self]
      have hterm : ∀ j : Fin 7,
          -log ((u j).u1 : ℝ) - log ((u j).u2 : ℝ) + log ((u j).u3 : ℝ) +
            log (max ((u j).u1 : ℝ) ((u j).u2 : ℝ)) =
          lam (point u) (Place.inf w) (some (j, chooseBasis u (Place.inf w) j)) := by
        intro j
        have hlamj : lam (point u) (Place.inf w) (some (j, chooseBasis u (Place.inf w) j)) =
            log (prodAll u : ℝ) -
              log ((forms u (some (j, decide ((u j).u2 < (u j).u1))) : ℕ) : ℝ) := by
          simp only [lam, chooseBasis, point, inf_max_eq w u, hmap]
        rw [hlamj]
        have hN : log (prodAll u : ℝ) = log ((u j).u3 : ℝ) + log (prodOther u j : ℝ) := by
          rw [prodAll_eq_mul u j, Nat.cast_mul,
            Real.log_mul (by exact_mod_cast (u j).pos3.ne') (by exact_mod_cast (prodOther_pos u j).ne')]
        by_cases hlt : (u j).u2 < (u j).u1
        · simp only [hlt, decide_true, forms, Nat.cast_mul]
          have hmax : max ((u j).u1 : ℝ) ((u j).u2 : ℝ) = ((u j).u1 : ℝ) :=
            max_eq_left (by exact_mod_cast hlt.le)
          rw [hmax, hN, Real.log_mul (by exact_mod_cast (u j).pos2.ne')
            (by exact_mod_cast (prodOther_pos u j).ne')]
          ring
        · simp only [hlt, decide_false, forms, Nat.cast_mul]
          have hmax : max ((u j).u1 : ℝ) ((u j).u2 : ℝ) = ((u j).u2 : ℝ) :=
            max_eq_right (by exact_mod_cast le_of_not_gt hlt)
          rw [hmax, hN, Real.log_mul (by exact_mod_cast (u j).pos1.ne')
            (by exact_mod_cast (prodOther_pos u j).ne')]
          ring
      have hsum : (∑ j : Fin 7, (-log ((u j).u1 : ℝ) - log ((u j).u2 : ℝ) + log ((u j).u3 : ℝ))) +
          ∑ j : Fin 7, log (max ((u j).u1 : ℝ) ((u j).u2 : ℝ)) =
          ∑ j : Fin 7, lam (point u) (Place.inf w) (some (j, chooseBasis u (Place.inf w) j)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => hterm j
      rw [hlam0, zero_add]
      simp only [hmap]
      linarith [hsum]
  have hSmax : (∑ j : Fin 7, log ((u j).u3 : ℝ)) - 7 * log 2 ≤ Smax := by
    dsimp only [Smax]
    have h7 : (7 : ℝ) * log 2 = ∑ _j : Fin 7, log 2 := by simp
    rw [h7, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpos : (0 : ℝ) < max ((u j).u1 : ℝ) ((u j).u2 : ℝ) :=
      lt_of_lt_of_le (by exact_mod_cast (u j).pos1) (le_max_left _ _)
    have h2 : ((u j).u3 : ℝ) ≤ 2 * max ((u j).u1 : ℝ) ((u j).u2 : ℝ) := by
      have hsum : ((u j).u1 : ℝ) + ((u j).u2 : ℝ) = ((u j).u3 : ℝ) := by exact_mod_cast (u j).sum_eq
      linarith [le_max_left ((u j).u1 : ℝ) ((u j).u2 : ℝ),
        le_max_right ((u j).u1 : ℝ) ((u j).u2 : ℝ)]
    have hlg := Real.log_le_log (by exact_mod_cast (u j).pos3) h2
    rw [Real.log_mul (by norm_num) hpos.ne'] at hlg
    linarith
  linarith

def optionRat (t : Fin 7 → ℚ) : Alpha → ℚ
  | none => 1
  | some j => t j

lemma uniform_poly_bound :
    ∃ (P : MvPolynomial Alpha ℚ) (d M₀ : ℕ), P ≠ 0 ∧ P.IsHomogeneous d ∧
      ∀ u : Fin 7 → WTriple, LocalCharge u →
        eval (optionRat (fun j => ((u j).u1 : ℚ) / ((u j).u3 : ℚ))) P ≠ 0 →
        ∀ j : Fin 7, (u j).u3 ≤ M₀ := by
  have hE : 10 * Fintype.card Alpha ≤ 8064000 := by decide
  obtain ⟨P, hp, hom, hbound⟩ :=
    (uniformFormsBound Alpha Beta).2 Gamma idx baseBeta units 8064000 hE
  obtain ⟨C, hC⟩ := hbound 1 one_pos
  have hfac : factor Alpha Gamma 8064000 = 8 + 1 / 84 := by
    have hca : (Fintype.card Alpha : ℝ) = 8 := by
      exact_mod_cast (show Fintype.card Alpha = 8 by decide)
    have hcg : (Fintype.card Gamma : ℝ) = 15 := by
      exact_mod_cast (show Fintype.card Gamma = 15 by decide)
    unfold factor
    rw [hca, hcg]
    norm_num
  let K : ℝ := 84 * (C * cost 1 ℚ + 7 * log 2)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.exp K)
  refine ⟨P, _, M₀, hp, hom, ?_⟩
  intro u hch heval j0
  have hNpos : (prodAll u : ℚ) ≠ 0 := by exact_mod_cast (prodAll_pos u).ne'
  have hscale : point u ∘ idx baseBeta = (prodAll u : ℚ) •
      optionRat (fun j => ((u j).u1 : ℚ) / ((u j).u3 : ℚ)) := by
    funext i
    cases i with
    | none => simp [point, idx, forms, optionRat]
    | some j =>
      simp only [Function.comp_apply, point, idx, baseBeta, forms, Pi.smul_apply, smul_eq_mul,
        optionRat]
      have h3 : ((u j).u3 : ℚ) ≠ 0 := by exact_mod_cast (u j).pos3.ne'
      have hN : (prodAll u : ℚ) = ((u j).u3 : ℚ) * (prodOther u j : ℚ) := by
        exact_mod_cast prodAll_eq_mul u j
      rw [Nat.cast_mul, hN]
      field_simp [h3]
  have hv : aeval (point u ∘ idx baseBeta) P ≠ 0 := by
    rw [aeval_eq_eval, hscale, hom.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ hNpos) heval
  have ha : ∀ i, point u i ≠ 0 := fun i => by
    unfold point; exact_mod_cast (forms_pos u i).ne'
  have hs := (total_mean u).trans (hC ℚ (point u) hv ha (basis_eq u) (chooseBasis u))
  rw [hfac] at hs
  have hrad := radical_le_41_42 u hch
  have hht := height_le_sum u
  have hsum_le : ∑ j : Fin 7, log ((u j).u3 : ℝ) ≤ K := by
    dsimp only [K]
    linarith
  have hj0_le : log ((u j0).u3 : ℝ) ≤ ∑ j : Fin 7, log ((u j).u3 : ℝ) :=
    Finset.single_le_sum (fun j _ => Real.log_nonneg (by exact_mod_cast (u j).pos3))
      (Finset.mem_univ j0)
  have hexp : ((u j0).u3 : ℝ) ≤ Real.exp K := by
    rw [← Real.exp_log (show (0 : ℝ) < ((u j0).u3 : ℝ) by exact_mod_cast (u j0).pos3)]
    exact Real.exp_le_exp.mpr (hj0_le.trans hsum_le)
  have hlt : ((u j0).u3 : ℝ) < (M₀ : ℝ) := lt_of_le_of_lt hexp hM₀
  exact Nat.le_of_lt (by exact_mod_cast hlt)

/-! ### Section 4: 7-variable polynomial interpolation -/

def line8 (f : Alpha → Polynomial ℚ) :=
  eval₂Hom Polynomial.C f

lemma line8_eval (P : MvPolynomial Alpha ℚ) (f : Alpha → Polynomial ℚ) (r : ℚ) :
    Polynomial.eval r (line8 f P) = eval (fun i => Polynomial.eval r (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [line8]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i h => rw [map_mul, Polynomial.eval_mul, h, map_mul, eval_X]; simp [line8]

lemma line8_bound (P : MvPolynomial Alpha ℚ) :
    ∃ k : ℕ, ∀ f : Alpha → Polynomial ℚ,
      (∀ i, (f i).natDegree ≤ 1) → (line8 f P).natDegree ≤ k := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun f _ => by simp [line8]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b, fun f hf => ?_⟩
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (ha f hf) (hb f hf))
  | mul_X p i h =>
    obtain ⟨a, ha⟩ := h
    refine ⟨a + 1, fun f hf => ?_⟩
    rw [map_mul, show line8 f (X i) = f i by simp [line8]]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ha f hf) (hf i))

lemma exists_nonzero_at_one {P : MvPolynomial Alpha ℚ} {d : ℕ}
    (hp : P ≠ 0) (hom : P.IsHomogeneous d) :
    ∃ w : Fin 7 → ℚ, eval (optionRat w) P ≠ 0 := by
  have hX : (X (none : Alpha) : MvPolynomial Alpha ℚ) ≠ 0 := by
    intro h0
    have hc := congr_arg (eval (optionRat (fun _ => 0))) h0
    simp [optionRat] at hc
  have hne : P * X none ≠ 0 := mul_ne_zero hp hX
  obtain ⟨v, hv⟩ : ∃ v : Alpha → ℚ, eval v (P * X none) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (MvPolynomial.funext fun v => by rw [h, map_zero])
  rw [map_mul, eval_X] at hv
  have hv0 : v none ≠ 0 := right_ne_zero_of_mul hv
  let c : ℚ := (v none)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hv0
  refine ⟨fun j => c * v (some j), ?_⟩
  have heq : optionRat (fun j => c * v (some j)) = c • v := by
    funext i
    cases i with
    | none => simp [optionRat, c, inv_mul_cancel₀ hv0]
    | some j => simp [optionRat]
  rw [heq, hom.eval_smul]
  exact mul_ne_zero (pow_ne_zero d hc) (left_ne_zero_of_mul hv)

lemma grid7_card_le {P : MvPolynomial Alpha ℚ} {d k : ℕ}
    (hp : P ≠ 0) (hom : P.IsHomogeneous d)
    (hk : ∀ f : Alpha → Polynomial ℚ, (∀ i, (f i).natDegree ≤ 1) → (line8 f P).natDegree ≤ k)
    (S : Finset ℚ)
    (hzero : ∀ t : Fin 7 → ℚ, (∀ j, t j ∈ S) → eval (optionRat t) P = 0) :
    S.card ≤ k := by
  by_contra hgt
  push Not at hgt
  obtain ⟨w, hw⟩ := exists_nonzero_at_one hp hom
  have hstep : ∀ n : ℕ, n ≤ 7 →
      ∀ t : Fin 7 → ℚ, (∀ j : Fin 7, n ≤ j.val → t j ∈ S) →
        eval (optionRat t) P = 0 := by
    intro n
    induction n with
    | zero =>
      intro _ t ht
      exact hzero t fun j => ht j (Nat.zero_le _)
    | succ n ih =>
      intro hn t ht
      let j0 : Fin 7 := ⟨n, by omega⟩
      let f : Alpha → Polynomial ℚ := fun i =>
        match i with
        | none => Polynomial.C 1
        | some j => if j = j0 then Polynomial.X else Polynomial.C (t j)
      have hf_deg : ∀ i, (f i).natDegree ≤ 1 := by
        intro i
        cases i with
        | none => simp [f]
        | some j =>
          dsimp only [f]
          split_ifs
          · simp
          · simp
      have hpoly : line8 f P = 0 := by
        apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (line8 f P)
          (f := fun q : S => q.val)
        · exact Subtype.val_injective
        · intro q
          rw [line8_eval]
          let t' : Fin 7 → ℚ := Function.update t j0 q.val
          have heval_eq : (fun i => Polynomial.eval q.val (f i)) = optionRat t' := by
            funext i
            cases i with
            | none => simp [f, optionRat]
            | some j =>
              dsimp only [f, optionRat, t']
              by_cases hj : j = j0
              · subst hj; simp
              · simp [hj]
          rw [heval_eq]
          refine ih (by omega) t' fun j hj => ?_
          by_cases hjeq : j = j0
          · subst hjeq; simp [t']
          · have hjgt : n + 1 ≤ j.val := by
              have hne : j.val ≠ n := fun h => hjeq (Fin.ext h)
              omega
            simpa [t', Function.update_of_ne hjeq] using ht j hjgt
        · exact lt_of_le_of_lt (hk f hf_deg) (by simpa using hgt)
      have heval_t : (fun i => Polynomial.eval (t j0) (f i)) = optionRat t := by
        funext i
        cases i with
        | none => simp [f, optionRat]
        | some j =>
          dsimp only [f, optionRat]
          by_cases hj : j = j0
          · subst hj; simp
          · simp [hj]
      rw [← heval_t, ← line8_eval, hpoly, Polynomial.eval_zero]
  exact hw (hstep 7 le_rfl w fun j hj => by omega)

/-! ### Section 5: Abstract uniform cardinality bound for any charged family -/

lemma uniform_count_of_charged_family :
    ∃ D : ℕ, ∀ (T : Set (ℕ × ℕ × ℕ)) (toW : ∀ u ∈ T, WTriple),
      (∀ u (hu : u ∈ T), ∀ v (hv : v ∈ T),
        ((toW u hu).u1 : ℚ) / ((toW u hu).u3 : ℚ) =
        ((toW v hv).u1 : ℚ) / ((toW v hv).u3 : ℚ) → u = v) →
      (∀ (f : Fin 7 → ℕ × ℕ × ℕ) (hf : ∀ j, f j ∈ T),
        LocalCharge (fun j => toW (f j) (hf j))) →
      Set.encard T ≤ (D : ENat) := by
  obtain ⟨P, d, M₀, hp, hom, hbound⟩ := uniform_poly_bound
  obtain ⟨k, hk⟩ := line8_bound P
  refine ⟨(M₀ + 1) * (M₀ + 1) + k, fun T toW hinj hcharge => ?_⟩
  classical
  let ratio : ∀ u ∈ T, ℚ := fun u hu => ((toW u hu).u1 : ℚ) / ((toW u hu).u3 : ℚ)
  let Tsmall : Set (ℕ × ℕ × ℕ) := {u ∈ T | ∃ hu : u ∈ T, (toW u hu).u3 ≤ M₀}
  let Tbig : Set (ℕ × ℕ × ℕ) := {u ∈ T | ∃ hu : u ∈ T, M₀ < (toW u hu).u3}
  have hTsub : T ⊆ Tsmall ∪ Tbig := by
    intro u hu
    by_cases hle : (toW u hu).u3 ≤ M₀
    · exact Or.inl ⟨hu, hu, hle⟩
    · exact Or.inr ⟨hu, hu, Nat.lt_of_not_ge hle⟩
  have hsmall_le : Set.encard Tsmall ≤ (((M₀ + 1) * (M₀ + 1) : ℕ) : ENat) := by
    let box : Finset (ℕ × ℕ) := Finset.range (M₀ + 1) ×ˢ Finset.range (M₀ + 1)
    let g : ℕ × ℕ × ℕ → ℕ × ℕ := fun u =>
      if hu : u ∈ T then ((toW u hu).u1, (toW u hu).u3) else (0, 0)
    have hginj : Set.InjOn g Tsmall := by
      intro u hu v hv huv
      simp only [g, hu.1, hv.1, ↓reduceDIte] at huv
      have hu1 : (toW u hu.1).u1 = (toW v hv.1).u1 := congrArg Prod.fst huv
      have hu3 : (toW u hu.1).u3 = (toW v hv.1).u3 := congrArg Prod.snd huv
      exact hinj u hu.1 v hv.1 (by rw [hu1, hu3])
    have hcard : Set.encard Tsmall ≤ Set.encard (box : Set (ℕ × ℕ)) := by
      rw [← hginj.encard_image]
      refine Set.encard_le_encard ?_
      rintro _ ⟨u, hu, rfl⟩
      rcases hu with ⟨huT, _, hle⟩
      have h1 : (toW u huT).u1 ≤ M₀ := (toW u huT).u1_le.trans hle
      simp only [g, huT, ↓reduceDIte, Finset.mem_coe, box, Finset.mem_product, Finset.mem_range]
      exact ⟨by omega, by omega⟩
    rw [Set.encard_coe_eq_coe_finsetCard] at hcard
    have hbox_card : box.card = (M₀ + 1) * (M₀ + 1) := by
      simp [box, Finset.card_product]
    rwa [hbox_card] at hcard
  have hbig_le : Set.encard Tbig ≤ (k : ENat) := by
    by_contra hgt
    push Not at hgt
    have hge : ((k + 1 : ℕ) : ENat) ≤ Set.encard Tbig := by
      have : (k : ENat) + 1 ≤ Set.encard Tbig := Order.add_one_le_of_lt hgt
      simpa using this
    obtain ⟨Fset, hFset_sub, hFset_card⟩ := Set.exists_subset_encard_eq hge
    have hFfin : Fset.Finite := Set.finite_of_encard_eq_coe hFset_card
    let F : Finset (ℕ × ℕ × ℕ) := hFfin.toFinset
    have hFsub : ∀ x ∈ F, x ∈ Tbig := fun x hx => hFset_sub (hFfin.mem_toFinset.mp hx)
    have hFcard : F.card = k + 1 := by
      have h1 : (F.card : ENat) = ((k + 1 : ℕ) : ENat) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hFfin.coe_toFinset]
        exact hFset_card
      exact_mod_cast h1
    let S : Finset ℚ := F.attach.image fun x => ratio x.1 (hFsub x.1 x.2).1
    have hSinj : Set.InjOn (fun x : {x // x ∈ F} => ratio x.1 (hFsub x.1 x.2).1)
        (F.attach : Set {x // x ∈ F}) := by
      intro x _ y _ hxy
      exact Subtype.ext (hinj x.1 (hFsub x.1 x.2).1 y.1 (hFsub y.1 y.2).1 hxy)
    have hScard : S.card = k + 1 := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn hSinj, Finset.card_attach, hFcard]
    have hzero : ∀ t : Fin 7 → ℚ, (∀ j, t j ∈ S) → eval (optionRat t) P = 0 := by
      intro t ht
      have hpick : ∀ j : Fin 7, ∃ x : ℕ × ℕ × ℕ, ∃ hx : x ∈ Tbig,
          ratio x hx.1 = t j := by
        intro j
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (ht j)
        exact ⟨y.1, hFsub y.1 y.2, hy⟩
      choose fx hfx hrat using hpick
      by_contra hne
      have hle := hbound (fun j => toW (fx j) (hfx j).1)
        (hcharge fx fun j => (hfx j).1)
        (by
          have heq : (fun j => ((toW (fx j) (hfx j).1).u1 : ℚ) / ((toW (fx j) (hfx j).1).u3 : ℚ)) = t := by
            funext j; exact hrat j
          rwa [heq])
        0
      obtain ⟨_, hgt0⟩ := (hfx 0).2
      omega
    have hle_k := grid7_card_le hp hom hk S hzero
    omega
  calc Set.encard T
      ≤ Set.encard (Tsmall ∪ Tbig) := Set.encard_le_encard hTsub
    _ ≤ Set.encard Tsmall + Set.encard Tbig := Set.encard_union_le Tsmall Tbig
    _ ≤ (((M₀ + 1) * (M₀ + 1) : ℕ) : ENat) + (k : ENat) := add_le_add hsmall_le hbig_le
    _ = (((M₀ + 1) * (M₀ + 1) + k : ℕ) : ENat) := by norm_cast

/-! ### Section 6: Local comparison for Ogp16CountPrimitive -/

lemma hyp_min_lcm_sorted {i j k : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hjk : j ≤ k)
    (hhyp : i * j + j * k + i * k < i * j * k)
    (hnot23 : ¬ (i = 2 ∧ j = 3 ∧ 7 ≤ k))
    (hnot24 : ¬ (i = 2 ∧ j = 4 ∧ 5 ≤ k))
    (hnot33 : ¬ (i = 3 ∧ j = 3 ∧ 4 ≤ k)) :
    let i' := min i (Nat.lcm j k)
    let j' := min j (Nat.lcm i k)
    let k' := min k (Nat.lcm i j)
    2 ≤ i' ∧ 2 ≤ j' ∧ 2 ≤ k' ∧ i' * j' + j' * k' + i' * k' < i' * j' * k' := by
  intro i' j' k'
  have hjpos : 0 < j := by omega
  have hkpos : 0 < k := by omega
  have hipos : 0 < i := by omega
  have hljk : j ≤ Nat.lcm j k := Nat.le_of_dvd (Nat.lcm_pos hjpos hkpos) (Nat.dvd_lcm_left j k)
  have hlik : k ≤ Nat.lcm i k := Nat.le_of_dvd (Nat.lcm_pos hipos hkpos) (Nat.dvd_lcm_right i k)
  have hlij : j ≤ Nat.lcm i j := Nat.le_of_dvd (Nat.lcm_pos hipos hjpos) (Nat.dvd_lcm_right i j)
  have hi' : i' = i := min_eq_left (hij.trans hljk)
  have hj' : j' = j := min_eq_left (hjk.trans hlik)
  have hk'_ge_j : j ≤ k' := le_min hjk hlij
  by_cases hi2 : i = 2
  · have hj_ne2 : j ≠ 2 := by intro hj2; subst hi2; subst hj2; nlinarith
    have hj_ne3 : j ≠ 3 := by intro hj3; subst hi2; subst hj3; exact hnot23 ⟨rfl, rfl, by nlinarith⟩
    have hj_ne4 : j ≠ 4 := by intro hj4; subst hi2; subst hj4; exact hnot24 ⟨rfl, rfl, by nlinarith⟩
    have hj5 : 5 ≤ j := by omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    rw [hi', hj', hi2]
    nlinarith
  · by_cases hi3 : i = 3
    · have hj_ne3 : j ≠ 3 := by intro hj3; subst hi3; subst hj3; exact hnot33 ⟨rfl, rfl, by nlinarith⟩
      have hj4 : 4 ≤ j := by omega
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hi', hj', hi3]
      nlinarith
    · have hi4 : 4 ≤ i := by omega
      have h1 : i * j ≤ j * k' := by
        rw [mul_comm j k']; exact Nat.mul_le_mul_right j (hij.trans hk'_ge_j)
      have h2 : i * k' ≤ j * k' := Nat.mul_le_mul_right k' hij
      have h3 : 4 * (j * k') ≤ i * (j * k') := Nat.mul_le_mul_right (j * k') hi4
      have hjk'_pos : 0 < j * k' := Nat.mul_pos (by omega) (by omega)
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [hi', hj', mul_assoc]
      omega

lemma hyp_min_lcm {i j k : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) (hk : 2 ≤ k)
    (hhyp : i * j + j * k + i * k < i * j * k)
    (hnotexc : ¬ (
      ((i = 2 ∧ j = 3 ∧ 7 ≤ k) ∨ (i = 2 ∧ j = 4 ∧ 5 ≤ k) ∨ (i = 3 ∧ j = 3 ∧ 4 ≤ k)) ∨
      ((i = 2 ∧ k = 3 ∧ 7 ≤ j) ∨ (i = 2 ∧ k = 4 ∧ 5 ≤ j) ∨ (i = 3 ∧ k = 3 ∧ 4 ≤ j)) ∨
      ((j = 2 ∧ i = 3 ∧ 7 ≤ k) ∨ (j = 2 ∧ i = 4 ∧ 5 ≤ k) ∨ (j = 3 ∧ i = 3 ∧ 4 ≤ k)) ∨
      ((j = 2 ∧ k = 3 ∧ 7 ≤ i) ∨ (j = 2 ∧ k = 4 ∧ 5 ≤ i) ∨ (j = 3 ∧ k = 3 ∧ 4 ≤ i)) ∨
      ((k = 2 ∧ i = 3 ∧ 7 ≤ j) ∨ (k = 2 ∧ i = 4 ∧ 5 ≤ j) ∨ (k = 3 ∧ i = 3 ∧ 4 ≤ j)) ∨
      ((k = 2 ∧ j = 3 ∧ 7 ≤ i) ∨ (k = 2 ∧ j = 4 ∧ 5 ≤ i) ∨ (k = 3 ∧ j = 3 ∧ 4 ≤ i)))) :
    let i' := min i (Nat.lcm j k)
    let j' := min j (Nat.lcm i k)
    let k' := min k (Nat.lcm i j)
    2 ≤ i' ∧ 2 ≤ j' ∧ 2 ≤ k' ∧ i' * j' + j' * k' + i' * k' < i' * j' * k' := by
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ k
    · exact hyp_min_lcm_sorted hi h1 h2 hhyp
        (fun h => hnotexc (Or.inl (Or.inl h)))
        (fun h => hnotexc (Or.inl (Or.inr (Or.inl h))))
        (fun h => hnotexc (Or.inl (Or.inr (Or.inr h))))
    · by_cases h3 : i ≤ k
      · have hs := hyp_min_lcm_sorted hi h3 (le_of_not_ge h2) (by linarith)
          (fun h => hnotexc (Or.inr (Or.inl (Or.inl h))))
          (fun h => hnotexc (Or.inr (Or.inl (Or.inr (Or.inl h)))))
          (fun h => hnotexc (Or.inr (Or.inl (Or.inr (Or.inr h)))))
        dsimp only at hs ⊢
        rw [Nat.lcm_comm k j] at hs
        exact ⟨hs.1, hs.2.2.1, hs.2.1, by linarith [hs.2.2.2]⟩
      · have hs := hyp_min_lcm_sorted hk (le_of_not_ge h3) h1 (by linarith)
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h)))))))
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))))))
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))))))
        dsimp only at hs ⊢
        rw [Nat.lcm_comm k j, Nat.lcm_comm k i] at hs
        exact ⟨hs.2.1, hs.2.2.1, hs.1, by linarith [hs.2.2.2]⟩
  · by_cases h2 : i ≤ k
    · have hs := hyp_min_lcm_sorted hj (le_of_not_ge h1) h2 (by linarith)
        (fun h => hnotexc (Or.inr (Or.inr (Or.inl (Or.inl h)))))
        (fun h => hnotexc (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))))
        (fun h => hnotexc (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h))))))
      dsimp only at hs ⊢
      rw [Nat.lcm_comm j i] at hs
      exact ⟨hs.2.1, hs.1, hs.2.2.1, by linarith [hs.2.2.2]⟩
    · by_cases h3 : j ≤ k
      · have hs := hyp_min_lcm_sorted hj h3 (le_of_not_ge h2) (by linarith)
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))))
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h)))))))
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h)))))))
        dsimp only at hs ⊢
        rw [Nat.lcm_comm k i, Nat.lcm_comm j i] at hs
        exact ⟨hs.2.2.1, hs.1, hs.2.1, by linarith [hs.2.2.2]⟩
      · have hs := hyp_min_lcm_sorted hk (le_of_not_ge h3) (le_of_not_ge h1) (by linarith)
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          (fun h => hnotexc (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
        dsimp only at hs ⊢
        rw [Nat.lcm_comm j i, Nat.lcm_comm k i, Nat.lcm_comm k j] at hs
        exact ⟨hs.2.2.1, hs.2.1, hs.1, by linarith [hs.2.2.2]⟩

lemma primitive_local_comparison {a b c i j k x0 y0 z0 x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx0 : 0 < x0) (hy0 : 0 < y0) (hz0 : 0 < z0)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq0 : a * x0 ^ i + b * y0 ^ j = c * z0 ^ k)
    (heq : a * x ^ i + b * y ^ j = c * z ^ k)
    (hprim0 : Nat.gcd (Nat.gcd x0 y0) z0 = 1)
    (hprim : Nat.gcd (Nat.gcd x y) z = 1)
    (p : ℕ) (hp : p.Prime) :
    let g0 := Nat.gcd (a * x0 ^ i) (b * y0 ^ j)
    let g := Nat.gcd (a * x ^ i) (b * y ^ j)
    let u10 := a * x0 ^ i / g0; let u20 := b * y0 ^ j / g0; let u30 := c * z0 ^ k / g0
    let u1 := a * x ^ i / g; let u2 := b * y ^ j / g; let u3 := c * z ^ k / g
    (¬ p ∣ u10 * u20 * u30) →
    (p ∣ u1 → min i (Nat.lcm j k) ≤ u1.factorization p) ∧
    (p ∣ u2 → min j (Nat.lcm i k) ≤ u2.factorization p) ∧
    (p ∣ u3 → min k (Nat.lcm i j) ≤ u3.factorization p) := by
  intro g0 g u10 u20 u30 u1 u2 u3 hmiss
  have ha0p : 0 < a * x0 ^ i := Nat.mul_pos ha (pow_pos hx0 _)
  have hb0p : 0 < b * y0 ^ j := Nat.mul_pos hb (pow_pos hy0 _)
  have hc0p : 0 < c * z0 ^ k := Nat.mul_pos hc (pow_pos hz0 _)
  have hap : 0 < a * x ^ i := Nat.mul_pos ha (pow_pos hx _)
  have hbp : 0 < b * y ^ j := Nat.mul_pos hb (pow_pos hy _)
  have hcp : 0 < c * z ^ k := Nat.mul_pos hc (pow_pos hz _)
  have hg0p : 0 < g0 := Nat.gcd_pos_of_pos_left _ ha0p
  have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hap
  have hg0_1 : g0 ∣ a * x0 ^ i := Nat.gcd_dvd_left _ _
  have hg0_2 : g0 ∣ b * y0 ^ j := Nat.gcd_dvd_right _ _
  have hg0_3 : g0 ∣ c * z0 ^ k := heq0 ▸ dvd_add hg0_1 hg0_2
  have hg_1 : g ∣ a * x ^ i := Nat.gcd_dvd_left _ _
  have hg_2 : g ∣ b * y ^ j := Nat.gcd_dvd_right _ _
  have hg_3 : g ∣ c * z ^ k := heq ▸ dvd_add hg_1 hg_2
  have hu10p : 0 < u10 := Nat.div_pos (Nat.le_of_dvd ha0p hg0_1) hg0p
  have hu20p : 0 < u20 := Nat.div_pos (Nat.le_of_dvd hb0p hg0_2) hg0p
  have hu30p : 0 < u30 := Nat.div_pos (Nat.le_of_dvd hc0p hg0_3) hg0p
  have hu1p : 0 < u1 := Nat.div_pos (Nat.le_of_dvd hap hg_1) hgp
  have hu2p : 0 < u2 := Nat.div_pos (Nat.le_of_dvd hbp hg_2) hgp
  have hu3p : 0 < u3 := Nat.div_pos (Nat.le_of_dvd hcp hg_3) hgp
  have hm10 : u10.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => hmiss (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hm20 : u20.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => hmiss (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hm30 : u30.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h => hmiss (dvd_mul_of_dvd_right h _)
  have hv10 : a.factorization p + i * x0.factorization p = g0.factorization p := by
    have h := congrArg (fun n => n.factorization p) (Nat.mul_div_cancel' hg0_1)
    rw [Nat.factorization_mul hg0p.ne' hu10p.ne', Nat.factorization_mul ha.ne' (pow_pos hx0 _).ne',
      Nat.factorization_pow] at h
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hm10, add_zero] at h
    exact h.symm
  have hv20 : b.factorization p + j * y0.factorization p = g0.factorization p := by
    have h := congrArg (fun n => n.factorization p) (Nat.mul_div_cancel' hg0_2)
    rw [Nat.factorization_mul hg0p.ne' hu20p.ne', Nat.factorization_mul hb.ne' (pow_pos hy0 _).ne',
      Nat.factorization_pow] at h
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hm20, add_zero] at h
    exact h.symm
  have hv30 : c.factorization p + k * z0.factorization p = g0.factorization p := by
    have h := congrArg (fun n => n.factorization p) (Nat.mul_div_cancel' hg0_3)
    rw [Nat.factorization_mul hg0p.ne' hu30p.ne', Nat.factorization_mul hc.ne' (pow_pos hz0 _).ne',
      Nat.factorization_pow] at h
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hm30, add_zero] at h
    exact h.symm
  have hv1 : a.factorization p + i * x.factorization p = g.factorization p + u1.factorization p := by
    have h := congrArg (fun n => n.factorization p) (Nat.mul_div_cancel' hg_1)
    rw [Nat.factorization_mul hgp.ne' hu1p.ne', Nat.factorization_mul ha.ne' (pow_pos hx _).ne',
      Nat.factorization_pow] at h
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hv2 : b.factorization p + j * y.factorization p = g.factorization p + u2.factorization p := by
    have h := congrArg (fun n => n.factorization p) (Nat.mul_div_cancel' hg_2)
    rw [Nat.factorization_mul hgp.ne' hu2p.ne', Nat.factorization_mul hb.ne' (pow_pos hy _).ne',
      Nat.factorization_pow] at h
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hv3 : c.factorization p + k * z.factorization p = g.factorization p + u3.factorization p := by
    have h := congrArg (fun n => n.factorization p) (Nat.mul_div_cancel' hg_3)
    rw [Nat.factorization_mul hgp.ne' hu3p.ne', Nat.factorization_mul hc.ne' (pow_pos hz _).ne',
      Nat.factorization_pow] at h
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hcop12 : u1.Coprime u2 := Nat.coprime_div_gcd_div_gcd hgp
  have hadd_u : u1 + u2 = u3 := Nat.eq_of_mul_eq_mul_left hgp (by
    rw [mul_add, Nat.mul_div_cancel' hg_1, Nat.mul_div_cancel' hg_2, Nat.mul_div_cancel' hg_3, heq])
  have hcop13 : u1.Coprime u3 := hadd_u ▸ Nat.coprime_self_add_right.mpr hcop12
  have hcop23 : u2.Coprime u3 := by
    rw [← hadd_u, add_comm]; exact Nat.coprime_self_add_right.mpr hcop12.symm
  have hzero0 : x0.factorization p = 0 ∨ y0.factorization p = 0 ∨ z0.factorization p = 0 := by
    by_contra hall
    push Not at hall
    have hpx : p ∣ x0 := Nat.dvd_of_mem_primeFactors
      (Nat.support_factorization x0 ▸ Finsupp.mem_support_iff.mpr hall.1)
    have hpy : p ∣ y0 := Nat.dvd_of_mem_primeFactors
      (Nat.support_factorization y0 ▸ Finsupp.mem_support_iff.mpr hall.2.1)
    have hpz : p ∣ z0 := Nat.dvd_of_mem_primeFactors
      (Nat.support_factorization z0 ▸ Finsupp.mem_support_iff.mpr hall.2.2)
    exact hp.not_dvd_one (hprim0 ▸ Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) hpz)
  have hzero : x.factorization p = 0 ∨ y.factorization p = 0 ∨ z.factorization p = 0 := by
    by_contra hall
    push Not at hall
    have hpx : p ∣ x := Nat.dvd_of_mem_primeFactors
      (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hall.1)
    have hpy : p ∣ y := Nat.dvd_of_mem_primeFactors
      (Nat.support_factorization y ▸ Finsupp.mem_support_iff.mpr hall.2.1)
    have hpz : p ∣ z := Nat.dvd_of_mem_primeFactors
      (Nat.support_factorization z ▸ Finsupp.mem_support_iff.mpr hall.2.2)
    exact hp.not_dvd_one (hprim ▸ Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) hpz)
  have hg_le : g.factorization p ≤ g0.factorization p := by
    rcases hzero with hxz | hyz | hzz
    · rw [hxz, mul_zero, add_zero] at hv1; omega
    · rw [hyz, mul_zero, add_zero] at hv2; omega
    · rw [hzz, mul_zero, add_zero] at hv3; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hp1
    have hm1_pos : 0 < u1.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.support_factorization u1 ▸ Nat.mem_primeFactors.mpr ⟨hp, hp1, hu1p.ne'⟩))
    have hm2 : u2.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2 =>
      hp.not_dvd_one (hcop12 ▸ Nat.dvd_gcd hp1 h2)
    have hm3 : u3.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h3 =>
      hp.not_dvd_one (hcop13 ▸ Nat.dvd_gcd hp1 h3)
    rcases eq_or_lt_of_le hg_le with hgeq | hglt
    · have hdiff : i * x.factorization p = i * x0.factorization p + u1.factorization p := by omega
      have hlt : x0.factorization p < x.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left i hle; omega
      have hsub : u1.factorization p = i * (x.factorization p - x0.factorization p) := by
        have : x.factorization p = x0.factorization p + (x.factorization p - x0.factorization p) := by omega
        rw [this, mul_add] at hdiff; omega
      exact (min_le_left _ _).trans (by rw [hsub]; exact Nat.le_mul_of_pos_right i (by omega))
    · set d := g0.factorization p - g.factorization p
      have hdpos : 0 < d := by omega
      have hdy : j * y0.factorization p = j * y.factorization p + d := by omega
      have hdz : k * z0.factorization p = k * z.factorization p + d := by omega
      have hylt : y.factorization p < y0.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left j hle; omega
      have hzlt : z.factorization p < z0.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left k hle; omega
      have hy0_pos : 0 < y0.factorization p := by omega
      have hz0_pos : 0 < z0.factorization p := by omega
      have hjd : j ∣ d := ⟨y0.factorization p - y.factorization p, by
        have : y0.factorization p = y.factorization p + (y0.factorization p - y.factorization p) := by omega
        rw [this, mul_add] at hdy; omega⟩
      have hkd : k ∣ d := ⟨z0.factorization p - z.factorization p, by
        have : z0.factorization p = z.factorization p + (z0.factorization p - z.factorization p) := by omega
        rw [this, mul_add] at hdz; omega⟩
      have hx0_z : x0.factorization p = 0 := by rcases hzero0 with h | h | h <;> omega
      rw [hx0_z, mul_zero, add_zero] at hv10
      have hd_le_u1 : d ≤ u1.factorization p := by omega
      have hlcm_le : Nat.lcm j k ≤ d := Nat.le_of_dvd hdpos (Nat.lcm_dvd hjd hkd)
      exact (min_le_right _ _).trans (hlcm_le.trans hd_le_u1)
  · intro hp2
    have hm2_pos : 0 < u2.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.support_factorization u2 ▸ Nat.mem_primeFactors.mpr ⟨hp, hp2, hu2p.ne'⟩))
    have hm1 : u1.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h1 =>
      hp.not_dvd_one (hcop12 ▸ Nat.dvd_gcd h1 hp2)
    have hm3 : u3.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h3 =>
      hp.not_dvd_one (hcop23 ▸ Nat.dvd_gcd hp2 h3)
    rcases eq_or_lt_of_le hg_le with hgeq | hglt
    · have hdiff : j * y.factorization p = j * y0.factorization p + u2.factorization p := by omega
      have hlt : y0.factorization p < y.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left j hle; omega
      have hsub : u2.factorization p = j * (y.factorization p - y0.factorization p) := by
        have : y.factorization p = y0.factorization p + (y.factorization p - y0.factorization p) := by omega
        rw [this, mul_add] at hdiff; omega
      exact (min_le_left _ _).trans (by rw [hsub]; exact Nat.le_mul_of_pos_right j (by omega))
    · set d := g0.factorization p - g.factorization p
      have hdpos : 0 < d := by omega
      have hdx : i * x0.factorization p = i * x.factorization p + d := by omega
      have hdz : k * z0.factorization p = k * z.factorization p + d := by omega
      have hxlt : x.factorization p < x0.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left i hle; omega
      have hzlt : z.factorization p < z0.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left k hle; omega
      have hx0_pos : 0 < x0.factorization p := by omega
      have hz0_pos : 0 < z0.factorization p := by omega
      have hid : i ∣ d := ⟨x0.factorization p - x.factorization p, by
        have : x0.factorization p = x.factorization p + (x0.factorization p - x.factorization p) := by omega
        rw [this, mul_add] at hdx; omega⟩
      have hkd : k ∣ d := ⟨z0.factorization p - z.factorization p, by
        have : z0.factorization p = z.factorization p + (z0.factorization p - z.factorization p) := by omega
        rw [this, mul_add] at hdz; omega⟩
      have hy0_z : y0.factorization p = 0 := by rcases hzero0 with h | h | h <;> omega
      rw [hy0_z, mul_zero, add_zero] at hv20
      have hd_le_u2 : d ≤ u2.factorization p := by omega
      have hlcm_le : Nat.lcm i k ≤ d := Nat.le_of_dvd hdpos (Nat.lcm_dvd hid hkd)
      exact (min_le_right _ _).trans (hlcm_le.trans hd_le_u2)
  · intro hp3
    have hm3_pos : 0 < u3.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.support_factorization u3 ▸ Nat.mem_primeFactors.mpr ⟨hp, hp3, hu3p.ne'⟩))
    have hm1 : u1.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h1 =>
      hp.not_dvd_one (hcop13 ▸ Nat.dvd_gcd h1 hp3)
    have hm2 : u2.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd fun h2 =>
      hp.not_dvd_one (hcop23 ▸ Nat.dvd_gcd h2 hp3)
    rcases eq_or_lt_of_le hg_le with hgeq | hglt
    · have hdiff : k * z.factorization p = k * z0.factorization p + u3.factorization p := by omega
      have hlt : z0.factorization p < z.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left k hle; omega
      have hsub : u3.factorization p = k * (z.factorization p - z0.factorization p) := by
        have : z.factorization p = z0.factorization p + (z.factorization p - z0.factorization p) := by omega
        rw [this, mul_add] at hdiff; omega
      exact (min_le_left _ _).trans (by rw [hsub]; exact Nat.le_mul_of_pos_right k (by omega))
    · set d := g0.factorization p - g.factorization p
      have hdpos : 0 < d := by omega
      have hdx : i * x0.factorization p = i * x.factorization p + d := by omega
      have hdy : j * y0.factorization p = j * y.factorization p + d := by omega
      have hxlt : x.factorization p < x0.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left i hle; omega
      have hylt : y.factorization p < y0.factorization p := by
        by_contra hle; push Not at hle
        have := Nat.mul_le_mul_left j hle; omega
      have hx0_pos : 0 < x0.factorization p := by omega
      have hy0_pos : 0 < y0.factorization p := by omega
      have hid : i ∣ d := ⟨x0.factorization p - x.factorization p, by
        have : x0.factorization p = x.factorization p + (x0.factorization p - x.factorization p) := by omega
        rw [this, mul_add] at hdx; omega⟩
      have hjd : j ∣ d := ⟨y0.factorization p - y.factorization p, by
        have : y0.factorization p = y.factorization p + (y0.factorization p - y.factorization p) := by omega
        rw [this, mul_add] at hdy; omega⟩
      have hz0_z : z0.factorization p = 0 := by rcases hzero0 with h | h | h <;> omega
      rw [hz0_z, mul_zero, add_zero] at hv30
      have hd_le_u3 : d ≤ u3.factorization p := by omega
      have hlcm_le : Nat.lcm i j ≤ d := Nat.le_of_dvd hdpos (Nat.lcm_dvd hid hjd)
      exact (min_le_right _ _).trans (hlcm_le.trans hd_le_u3)

lemma orig_eq_of_reduced_eq {a b c i1 j1 k1 i2 j2 k2 x1 y1 z1 x2 y2 z2 : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx1 : 0 < x1) (hy1 : 0 < y1) (hz1 : 0 < z1)
    (hx2 : 0 < x2) (hy2 : 0 < y2) (hz2 : 0 < z2)
    (heq1 : a * x1 ^ i1 + b * y1 ^ j1 = c * z1 ^ k1)
    (heq2 : a * x2 ^ i2 + b * y2 ^ j2 = c * z2 ^ k2)
    (hprim1 : Nat.gcd (Nat.gcd x1 y1) z1 = 1)
    (hprim2 : Nat.gcd (Nat.gcd x2 y2) z2 = 1)
    (hrat : ((a * x1 ^ i1 / Nat.gcd (a * x1 ^ i1) (b * y1 ^ j1) : ℕ) : ℚ) /
            ((c * z1 ^ k1 / Nat.gcd (a * x1 ^ i1) (b * y1 ^ j1) : ℕ) : ℚ) =
            ((a * x2 ^ i2 / Nat.gcd (a * x2 ^ i2) (b * y2 ^ j2) : ℕ) : ℚ) /
            ((c * z2 ^ k2 / Nat.gcd (a * x2 ^ i2) (b * y2 ^ j2) : ℕ) : ℚ)) :
    (a * x1 ^ i1, b * y1 ^ j1, c * z1 ^ k1) = (a * x2 ^ i2, b * y2 ^ j2, c * z2 ^ k2) := by
  set g1 := Nat.gcd (a * x1 ^ i1) (b * y1 ^ j1)
  set g2 := Nat.gcd (a * x2 ^ i2) (b * y2 ^ j2)
  have ha1p : 0 < a * x1 ^ i1 := Nat.mul_pos ha (pow_pos hx1 _)
  have hb1p : 0 < b * y1 ^ j1 := Nat.mul_pos hb (pow_pos hy1 _)
  have hc1p : 0 < c * z1 ^ k1 := Nat.mul_pos hc (pow_pos hz1 _)
  have ha2p : 0 < a * x2 ^ i2 := Nat.mul_pos ha (pow_pos hx2 _)
  have hb2p : 0 < b * y2 ^ j2 := Nat.mul_pos hb (pow_pos hy2 _)
  have hc2p : 0 < c * z2 ^ k2 := Nat.mul_pos hc (pow_pos hz2 _)
  have hg1p : 0 < g1 := Nat.gcd_pos_of_pos_left _ ha1p
  have hg2p : 0 < g2 := Nat.gcd_pos_of_pos_left _ ha2p
  have hg1_1 : g1 ∣ a * x1 ^ i1 := Nat.gcd_dvd_left _ _
  have hg1_2 : g1 ∣ b * y1 ^ j1 := Nat.gcd_dvd_right _ _
  have hg1_3 : g1 ∣ c * z1 ^ k1 := heq1 ▸ dvd_add hg1_1 hg1_2
  have hg2_1 : g2 ∣ a * x2 ^ i2 := Nat.gcd_dvd_left _ _
  have hg2_2 : g2 ∣ b * y2 ^ j2 := Nat.gcd_dvd_right _ _
  have hg2_3 : g2 ∣ c * z2 ^ k2 := heq2 ▸ dvd_add hg2_1 hg2_2
  set u11 := a * x1 ^ i1 / g1; set u21 := b * y1 ^ j1 / g1; set u31 := c * z1 ^ k1 / g1
  set u12 := a * x2 ^ i2 / g2; set u22 := b * y2 ^ j2 / g2; set u32 := c * z2 ^ k2 / g2
  have hu11p : 0 < u11 := Nat.div_pos (Nat.le_of_dvd ha1p hg1_1) hg1p
  have hu21p : 0 < u21 := Nat.div_pos (Nat.le_of_dvd hb1p hg1_2) hg1p
  have hu31p : 0 < u31 := Nat.div_pos (Nat.le_of_dvd hc1p hg1_3) hg1p
  have hu12p : 0 < u12 := Nat.div_pos (Nat.le_of_dvd ha2p hg2_1) hg2p
  have hu22p : 0 < u22 := Nat.div_pos (Nat.le_of_dvd hb2p hg2_2) hg2p
  have hu32p : 0 < u32 := Nat.div_pos (Nat.le_of_dvd hc2p hg2_3) hg2p
  have hadd1 : u11 + u21 = u31 := Nat.eq_of_mul_eq_mul_left hg1p (by
    rw [mul_add, Nat.mul_div_cancel' hg1_1, Nat.mul_div_cancel' hg1_2, Nat.mul_div_cancel' hg1_3, heq1])
  have hadd2 : u12 + u22 = u32 := Nat.eq_of_mul_eq_mul_left hg2p (by
    rw [mul_add, Nat.mul_div_cancel' hg2_1, Nat.mul_div_cancel' hg2_2, Nat.mul_div_cancel' hg2_3, heq2])
  have hcop1 : u11.Coprime u31 := hadd1 ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_div_gcd_div_gcd hg1p)
  have hcop2 : u12.Coprime u32 := hadd2 ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_div_gcd_div_gcd hg2p)
  have hcross : u11 * u32 = u12 * u31 := by
    have hq : (u11 : ℚ) * (u32 : ℚ) = (u12 : ℚ) * (u31 : ℚ) := by
      have h31 : (u31 : ℚ) ≠ 0 := by exact_mod_cast hu31p.ne'
      have h32 : (u32 : ℚ) ≠ 0 := by exact_mod_cast hu32p.ne'
      exact (div_eq_div_iff h31 h32).mp hrat
    exact_mod_cast hq
  have hu1_eq : u11 = u12 := by
    have h1 : u11 ∣ u12 := hcop1.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right u11 u32)
    have h2 : u12 ∣ u11 := hcop2.dvd_of_dvd_mul_right (hcross.symm ▸ dvd_mul_right u12 u31)
    exact Nat.dvd_antisymm h1 h2
  have hu3_eq : u31 = u32 := by
    rw [hu1_eq] at hcross
    exact (Nat.eq_of_mul_eq_mul_left hu12p hcross).symm
  have hu2_eq : u21 = u22 := by omega
  have hg_eq : g1 = g2 := by
    apply Nat.eq_of_factorization_eq hg1p.ne' hg2p.ne'
    intro p
    by_cases hp : p.Prime
    · have hval : ∀ {x y z i j k g u1 u2 u3 : ℕ},
          0 < x → 0 < y → 0 < z → 0 < g → 0 < u1 → 0 < u2 → 0 < u3 →
          g * u1 = a * x ^ i → g * u2 = b * y ^ j → g * u3 = c * z ^ k →
          Nat.gcd (Nat.gcd x y) z = 1 →
          (g.factorization p : ℤ) =
            max ((a.factorization p : ℤ) - (u1.factorization p : ℤ))
              (max ((b.factorization p : ℤ) - (u2.factorization p : ℤ))
                   ((c.factorization p : ℤ) - (u3.factorization p : ℤ))) := by
        intro x y z i j k g u1 u2 u3 hx hy hz hg hu1 hu2 hu3 hm1 hm2 hm3 hprim
        have h1 : g.factorization p + u1.factorization p = a.factorization p + i * x.factorization p := by
          have h := congrArg (fun n => n.factorization p) hm1
          rw [Nat.factorization_mul hg.ne' hu1.ne', Nat.factorization_mul ha.ne' (pow_pos hx _).ne',
            Nat.factorization_pow] at h
          simpa [Finsupp.coe_add, Finsupp.coe_smul] using h
        have h2 : g.factorization p + u2.factorization p = b.factorization p + j * y.factorization p := by
          have h := congrArg (fun n => n.factorization p) hm2
          rw [Nat.factorization_mul hg.ne' hu2.ne', Nat.factorization_mul hb.ne' (pow_pos hy _).ne',
            Nat.factorization_pow] at h
          simpa [Finsupp.coe_add, Finsupp.coe_smul] using h
        have h3 : g.factorization p + u3.factorization p = c.factorization p + k * z.factorization p := by
          have h := congrArg (fun n => n.factorization p) hm3
          rw [Nat.factorization_mul hg.ne' hu3.ne', Nat.factorization_mul hc.ne' (pow_pos hz _).ne',
            Nat.factorization_pow] at h
          simpa [Finsupp.coe_add, Finsupp.coe_smul] using h
        have hzero : x.factorization p = 0 ∨ y.factorization p = 0 ∨ z.factorization p = 0 := by
          by_contra hall
          push Not at hall
          have hpx : p ∣ x := Nat.dvd_of_mem_primeFactors
            (Nat.support_factorization x ▸ Finsupp.mem_support_iff.mpr hall.1)
          have hpy : p ∣ y := Nat.dvd_of_mem_primeFactors
            (Nat.support_factorization y ▸ Finsupp.mem_support_iff.mpr hall.2.1)
          have hpz : p ∣ z := Nat.dvd_of_mem_primeFactors
            (Nat.support_factorization z ▸ Finsupp.mem_support_iff.mpr hall.2.2)
          exact hp.not_dvd_one (hprim ▸ Nat.dvd_gcd (Nat.dvd_gcd hpx hpy) hpz)
        rcases hzero with hxz | hyz | hzz
        · rw [hxz, mul_zero, add_zero] at h1; omega
        · rw [hyz, mul_zero, add_zero] at h2; omega
        · rw [hzz, mul_zero, add_zero] at h3; omega
      have hv1 := hval hx1 hy1 hz1 hg1p hu11p hu21p hu31p
        (Nat.mul_div_cancel' hg1_1) (Nat.mul_div_cancel' hg1_2) (Nat.mul_div_cancel' hg1_3) hprim1
      have hv2 := hval hx2 hy2 hz2 hg2p hu12p hu22p hu32p
        (Nat.mul_div_cancel' hg2_1) (Nat.mul_div_cancel' hg2_2) (Nat.mul_div_cancel' hg2_3) hprim2
      rw [hu1_eq, hu2_eq, hu3_eq] at hv1
      exact_mod_cast (hv1.trans hv2.symm)
    · rw [Nat.factorization_eq_zero_of_not_prime g1 hp, Nat.factorization_eq_zero_of_not_prime g2 hp]
  have h1 : a * x1 ^ i1 = a * x2 ^ i2 := by
    rw [← Nat.mul_div_cancel' hg1_1, ← Nat.mul_div_cancel' hg2_1]
    change g1 * u11 = g2 * u12
    rw [hg_eq, hu1_eq]
  have h2 : b * y1 ^ j1 = b * y2 ^ j2 := by
    rw [← Nat.mul_div_cancel' hg1_2, ← Nat.mul_div_cancel' hg2_2]
    change g1 * u21 = g2 * u22
    rw [hg_eq, hu2_eq]
  have h3 : c * z1 ^ k1 = c * z2 ^ k2 := by
    rw [← Nat.mul_div_cancel' hg1_3, ← Nat.mul_div_cancel' hg2_3]
    change g1 * u31 = g2 * u32
    rw [hg_eq, hu3_eq]
  exact Prod.ext h1 (Prod.ext h2 h3)

end Ogp16CountPrimitiveAux

end

theorem Conjectures.Goldbach.Ogp16CountPrimitive : (by
  classical
  exact
    let hyp := fun i j k : ℕ => 2 ≤ i ∧ 2 ≤ j ∧ 2 ≤ k ∧ i*j+j*k+i*k < i*j*k
    let pair := fun a b c : ℕ => Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c
    let ex := fun i j k : ℕ => (i = 2 ∧ j = 3 ∧ 7 ≤ k) ∨ (i = 2 ∧ j = 4 ∧ 5 ≤ k) ∨ (i = 3 ∧ j = 3 ∧ 4 ≤ k)
    let exc := fun i j k => ex i j k ∨ ex i k j ∨ ex j i k ∨ ex j k i ∨ ex k i j ∨ ex k j i
    ∃ D : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ i j k : ℕ, hyp i j k → ¬ exc i j k → Set.encard {u : ℕ × ℕ × ℕ | u.1+u.2.1=u.2.2 ∧ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ u = (a*x^i,b*y^j,c*z^k) ∧ Nat.gcd (Nat.gcd x y) z = 1} ≤ (D : ENat)) := by
  classical
  obtain ⟨D, hD⟩ := Ogp16CountPrimitiveAux.uniform_count_of_charged_family
  refine ⟨D, fun a b c ha hb hc i j k hhyp hnotexc => ?_⟩
  have hhyp' := Ogp16CountPrimitiveAux.hyp_min_lcm hhyp.1 hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2 hnotexc
  obtain ⟨b1, b2, b3, hb1_le, hb2_le, hb3_le, hb1_d, hb2_d, hb3_d,
    hb1_lo, hb1_hi, hb2_lo, hb2_hi, hb3_lo, hb3_hi, hwt⟩ :=
    Ogp16CountPrimitiveAux.exists_minWeight hhyp'.1 hhyp'.2.1 hhyp'.2.2.1 hhyp'.2.2.2
  let T : Set (ℕ × ℕ × ℕ) :=
    {u : ℕ × ℕ × ℕ | u.1 + u.2.1 = u.2.2 ∧
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ u = (a * x ^ i, b * y ^ j, c * z ^ k) ∧
        Nat.gcd (Nat.gcd x y) z = 1}
  let toW : ∀ u ∈ T, Ogp16CountPrimitiveAux.WTriple := fun u hu =>
    let g := Nat.gcd u.1 u.2.1
    have hu1p : 0 < u.1 := by
      rcases hu.2 with ⟨x, _, _, hx, _, _, rfl, _⟩; exact Nat.mul_pos ha (pow_pos hx _)
    have hu2p : 0 < u.2.1 := by
      rcases hu.2 with ⟨_, y, _, _, hy, _, rfl, _⟩; exact Nat.mul_pos hb (pow_pos hy _)
    have hu3p : 0 < u.2.2 := by
      rcases hu.2 with ⟨_, _, z, _, _, hz, rfl, _⟩; exact Nat.mul_pos hc (pow_pos hz _)
    have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hu1p
    have hg1 : g ∣ u.1 := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ u.2.1 := Nat.gcd_dvd_right _ _
    have hg3 : g ∣ u.2.2 := hu.1 ▸ dvd_add hg1 hg2
    { u1 := u.1 / g
      u2 := u.2.1 / g
      u3 := u.2.2 / g
      b1 := b1
      b2 := b2
      b3 := b3
      pos1 := Nat.div_pos (Nat.le_of_dvd hu1p hg1) hgp
      pos2 := Nat.div_pos (Nat.le_of_dvd hu2p hg2) hgp
      sum_eq := Nat.eq_of_mul_eq_mul_left hgp (by
        rw [mul_add, Nat.mul_div_cancel' hg1, Nat.mul_div_cancel' hg2,
          Nat.mul_div_cancel' hg3, hu.1])
      cop12 := Nat.coprime_div_gcd_div_gcd hgp
      b1_dvd := hb1_d
      b2_dvd := hb2_d
      b3_dvd := hb3_d
      b1_lo := hb1_lo
      b1_hi := hb1_hi
      b2_lo := hb2_lo
      b2_hi := hb2_hi
      b3_lo := hb3_lo
      b3_hi := hb3_hi
      wt_sum := hwt }
  refine hD T toW ?_ ?_
  · intro u hu v hv hrat
    rcases hu with ⟨hequ, x1, y1, z1, hx1, hy1, hz1, rfl, hprim1⟩
    rcases hv with ⟨heqv, x2, y2, z2, hx2, hy2, hz2, rfl, hprim2⟩
    exact Ogp16CountPrimitiveAux.orig_eq_of_reduced_eq ha hb hc hx1 hy1 hz1 hx2 hy2 hz2
      hequ heqv hprim1 hprim2 hrat
  · intro f hf p hp hmiss r
    obtain ⟨r0, hr0⟩ := hmiss
    rcases hf r0 with ⟨heq0, x0, y0, z0, hx0, hy0, hz0, hfr0, hprim0⟩
    rcases hf r with ⟨heqr, xr, yr, zr, hxr, hyr, hzr, hfr, hprimr⟩
    have hcmp := Ogp16CountPrimitiveAux.primitive_local_comparison ha hb hc
      hx0 hy0 hz0 hxr hyr hzr
      (by simpa [hfr0] using heq0) (by simpa [hfr] using heqr) hprim0 hprimr p hp
    have hmiss' : ¬ p ∣ (a * x0 ^ i / Nat.gcd (a * x0 ^ i) (b * y0 ^ j)) *
        (b * y0 ^ j / Nat.gcd (a * x0 ^ i) (b * y0 ^ j)) *
        (c * z0 ^ k / Nat.gcd (a * x0 ^ i) (b * y0 ^ j)) := by
      simpa [toW, hfr0] using hr0
    have hres := hcmp hmiss'
    have hu1 : (toW (f r) (hf r)).u1 = a * xr ^ i / Nat.gcd (a * xr ^ i) (b * yr ^ j) := by
      simp [toW, hfr]
    have hu2 : (toW (f r) (hf r)).u2 = b * yr ^ j / Nat.gcd (a * xr ^ i) (b * yr ^ j) := by
      simp [toW, hfr]
    have hu3 : (toW (f r) (hf r)).u3 = c * zr ^ k / Nat.gcd (a * xr ^ i) (b * yr ^ j) := by
      simp [toW, hfr]
    refine ⟨fun h1 => hb1_le.trans (by rw [hu1] at h1 ⊢; exact hres.1 h1),
      fun h2 => hb2_le.trans (by rw [hu2] at h2 ⊢; exact hres.2.1 h2),
      fun h3 => hb3_le.trans (by rw [hu3] at h3 ⊢; exact hres.2.2 h3)⟩
