import Mathlib
import Conjectures.Goldbach.KcOmegaTwoLinearSieve
import Conjectures.Goldbach.KcOmegaWeightTail
import Conjectures.Goldbach.KcOmegaMertensSmooth
import Conjectures.Goldbach.KcOmegaBeyondPbClt.Common

/-!
# Uniform Slice Sieve Upper Bound (`SliceSieveTail`)

Proves `KcBeyondPbClt.sliceTail_core` (and exports `KcBeyondPbClt.sliceTail_proof`) via:
1. Lifting the shift to `b' = b * P_b` with sieve radius `R = P_b + 3 / 2` (since `P_b + 1 < P_{b'}`).
2. Mapping each slice prime `p ≤ x` with `v_{P_b}(|p - b|) = h`, `Ω(|p - b|) = h + i + 1`
   injectively into largest-prime-factor pairs `(d, q)` with `|p - b| = P_b^h * d * q`.
3. Applying `KcOmegaTwoLinearSieve` to good `d`, a 1-element fiber bound to bad `d`,
   and `KcOmegaWeightTail` + `KcOmegaMertensSmooth` at `(b', R)` to control the `d`-sum.
-/

namespace KcBeyondPbClt

namespace SliceSieveTailAux

open Finset Real
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Arithmetic weights and pair bounds -/

private def rhoLoc (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

private lemma rhoLoc_nonneg (d : ℕ) : 0 ≤ rhoLoc d := by
  unfold rhoLoc
  refine Finset.prod_nonneg fun p hp => ?_
  have h3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

private lemma rhoLoc_pow_mul_le {P h d : ℕ} (hP : Nat.Prime P) (hP2 : 2 < P)
    (hndvd : ¬ P ∣ d) (hd : 1 ≤ d) :
    rhoLoc (P ^ h * d) ≤ ((P : ℝ) - 1) / ((P : ℝ) - 2) * rhoLoc d := by
  by_cases hh : h = 0
  · subst hh
    rw [pow_zero, one_mul]
    have hP3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
    have hge1 : (1 : ℝ) ≤ ((P : ℝ) - 1) / ((P : ℝ) - 2) := by
      rw [one_le_div (by linarith)]; linarith
    simpa [one_mul] using mul_le_mul_of_nonneg_right hge1 (rhoLoc_nonneg d)
  · have hcop : Nat.Coprime (P ^ h) d := (hP.coprime_iff_not_dvd.mpr hndvd).pow_left h
    have hPh_ne : P ^ h ≠ 0 := pow_ne_zero h hP.ne_zero
    have hd_ne : d ≠ 0 := by omega
    have hpf_Ph : (P ^ h).primeFactors = {P} := by
      rw [Nat.primeFactors_pow P hh, hP.primeFactors]
    have hpf : (P ^ h * d).primeFactors.filter (fun p => 2 < p) =
        insert P (d.primeFactors.filter (fun p => 2 < p)) := by
      rw [Nat.primeFactors_mul hPh_ne hd_ne, hpf_Ph]
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hp, hgt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hp, hgt⟩
      · rintro (rfl | ⟨hp, hgt⟩)
        · exact ⟨Or.inl rfl, hP2⟩
        · exact ⟨Or.inr hp, hgt⟩
    have hP_notmem : P ∉ d.primeFactors.filter (fun p => 2 < p) := by
      intro hmem
      exact hndvd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hmem).1)
    unfold rhoLoc
    rw [hpf, Finset.prod_insert hP_notmem]

private lemma coprime_bShift_iff {b : ℤ} (hb : b ≠ 0) {d : ℕ} :
    Nat.Coprime d (Int.natAbs (bShift b)) ↔
      Nat.Coprime d (Int.natAbs b) ∧ ¬ KcSatheShift.Pb b ∣ d := by
  unfold bShift
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.coprime_mul_iff_right]
  exact and_congr_right fun _ => by rw [Nat.coprime_comm, (Pb_prime hb).coprime_iff_not_dvd]

private lemma Sb_nonneg (b : ℤ) : 0 ≤ KcSatheShift.Sb b := by
  unfold KcSatheShift.Sb KcSatheShift.C2
  have hC2 : 0 ≤ ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1 := by
    refine tprod_nonneg fun p => ?_
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by nlinarith)]; nlinarith
      linarith
    · norm_num
  have hprod : 0 ≤ ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := rhoLoc_nonneg (Int.natAbs b)
  positivity

private lemma le_pow_cardFactors {d q : ℕ} (hd : d ≠ 0) (hq : d.primeFactors.sup id ≤ q) :
    d ≤ q ^ ArithmeticFunction.cardFactors d := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_lhs => rw [← Nat.prod_primeFactorsList hd]
  apply List.prod_le_pow_length
  intro p hp
  have hp' : p ∈ d.primeFactors := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp
  exact le_trans (Finset.le_sup (f := id) hp') hq

private lemma le_rpow_of_pair {d q i : ℕ} {X1 : ℝ} (hd : 1 ≤ d)
    (hdq : (d : ℝ) ≤ (q : ℝ) ^ i) (hX : (d : ℝ) * (q : ℝ) ≤ X1) :
    (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hX0 : 0 ≤ X1 := le_trans (mul_nonneg hd0 hq0) hX
  have h1 : (d : ℝ) ^ (i + 1) ≤ X1 ^ i := by
    calc (d : ℝ) ^ (i + 1) = (d : ℝ) ^ i * (d : ℝ) := pow_succ _ _
      _ ≤ (d : ℝ) ^ i * (q : ℝ) ^ i := mul_le_mul_of_nonneg_left hdq (by positivity)
      _ = ((d : ℝ) * (q : ℝ)) ^ i := (mul_pow _ _ _).symm
      _ ≤ X1 ^ i := pow_le_pow_left₀ (mul_nonneg hd0 hq0) hX i
  have hne : i + 1 ≠ 0 := Nat.succ_ne_zero i
  have h2 : (d : ℝ) = ((d : ℝ) ^ (i + 1)) ^ (((i + 1 : ℕ) : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast hd0 hne).symm
  have h3 : ((d : ℝ) ^ (i + 1)) ^ (((i + 1 : ℕ) : ℝ)⁻¹) ≤
      (X1 ^ i) ^ (((i + 1 : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have h4 : (X1 ^ i) ^ (((i + 1 : ℕ) : ℝ)⁻¹) = X1 ^ (1 - 1 / ((i : ℝ) + 1)) := by
    rw [← Real.rpow_natCast X1 i, ← Real.rpow_mul hX0]
    congr 1
    push_cast
    have hpos : (i : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
    ring
  rw [h2]
  exact h3.trans_eq h4

/-! ### 2. Injection from slice primes to largest-prime-factor pairs -/

private def SlicePair (X1 : ℝ) (i : ℕ) (b : ℤ) (P h : ℕ) (σ : ℤ) (d q : ℕ) : Prop :=
  1 ≤ d ∧ Nat.Prime q ∧ d.primeFactors.sup id ≤ q ∧ (d : ℝ) * (q : ℝ) ≤ X1 ∧
    ArithmeticFunction.cardFactors d = i ∧ ¬ P ∣ d ∧ ¬ P ∣ q ∧
    Nat.Prime (Int.toNat (b + σ * ((P ^ h * d : ℕ) : ℤ) * (q : ℤ)))

private lemma sliceSign_card_le {b σ : ℤ} (hb : b ≠ 0) (hσ : σ = 1 ∨ σ = -1) (h i x : ℕ) :
    let P := KcSatheShift.Pb b
    let X1 : ℝ := ((x + Int.natAbs b : ℕ) : ℝ) / (P : ℝ) ^ h
    let M : ℕ := Nat.floor X1
    (((Finset.range (x + 1)).filter (fun p =>
        Nat.Prime p ∧
          (KcSatheShift.shiftNat b p).factorization P = h ∧
          ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = h + i + 1 ∧
          σ * ((p : ℤ) - b) = (KcSatheShift.shiftNat b p : ℤ))).card) ≤
      (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
        (fun dq : ℕ × ℕ => SlicePair X1 i b P h σ dq.1 dq.2)).card := by
  intro P X1 M
  have hP_pr : Nat.Prime P := Pb_prime hb
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pr.pos
  have hPh_pos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos hP_pos h
  have hPh_ne : P ^ h ≠ 0 := pow_ne_zero h hP_pr.ne_zero
  let S_σ : Finset ℕ := (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧
      (KcSatheShift.shiftNat b p).factorization P = h ∧
      ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = h + i + 1 ∧
      σ * ((p : ℤ) - b) = (KcSatheShift.shiftNat b p : ℤ))
  let T_σ : Finset (ℕ × ℕ) := ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
    (fun dq : ℕ × ℕ => SlicePair X1 i b P h σ dq.1 dq.2)
  let φ : ℕ → ℕ × ℕ := fun p =>
    let m := KcSatheShift.shiftNat b p / P ^ h
    let q := m.primeFactors.sup id
    (m / q, q)
  have hmaps_and_left : ∀ p ∈ S_σ,
      φ p ∈ T_σ ∧ Int.toNat (b + σ * ((P ^ h * (φ p).1 : ℕ) : ℤ) * ((φ p).2 : ℤ)) = p := by
    intro p hp
    obtain ⟨hprng, hp_pr, hval, hcf, hsign⟩ := Finset.mem_filter.mp hp
    have hpx : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hprng)
    set n := KcSatheShift.shiftNat b p
    have hn_ne : n ≠ 0 := by
      intro h0
      rw [h0, ArithmeticFunction.cardFactors_zero] at hcf
      omega
    have hPh_dvd : P ^ h ∣ n := by
      have := Nat.ordProj_dvd n P
      rwa [hval] at this
    set m := n / P ^ h
    have hPhm : P ^ h * m = n := Nat.mul_div_cancel' hPh_dvd
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero] at hPhm
      exact hn_ne hPhm.symm
    have hP_ndvd_m : ¬ P ∣ m := by
      intro hdvd
      have hdvd1 : P ^ (h + 1) ∣ n := by
        rw [← hPhm, pow_succ]
        exact mul_dvd_mul_left (P ^ h) hdvd
      have hle : h + 1 ≤ n.factorization P :=
        (hP_pr.pow_dvd_iff_le_factorization hn_ne).mp hdvd1
      omega
    have hcf_Ph : ArithmeticFunction.cardFactors (P ^ h) = h := by
      rw [ArithmeticFunction.cardFactors_pow, ArithmeticFunction.cardFactors_apply_prime hP_pr,
        mul_one]
    have hcf_m : ArithmeticFunction.cardFactors m = i + 1 := by
      have hmul := ArithmeticFunction.cardFactors_mul hPh_ne hm_ne
      rw [hPhm, hcf, hcf_Ph] at hmul
      omega
    have hm_ne1 : m ≠ 1 := by
      intro hm1
      rw [hm1, ArithmeticFunction.cardFactors_one] at hcf_m
      omega
    have hm_pf_ne : m.primeFactors.Nonempty := by
      refine ⟨m.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm_ne1, Nat.minFac_dvd m, hm_ne⟩⟩
    set q := m.primeFactors.sup id
    obtain ⟨q', hq'_mem, hq'_eq⟩ := Finset.exists_mem_eq_sup m.primeFactors hm_pf_ne id
    have hq_mem : q ∈ m.primeFactors := by
      have : q = q' := hq'_eq
      rwa [this]
    have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ m := Nat.dvd_of_mem_primeFactors hq_mem
    set d := m / q
    have hdq : d * q = m := Nat.div_mul_cancel hq_dvd
    have hd_ne : d ≠ 0 := by
      intro hd0
      rw [hd0, zero_mul] at hdq
      exact hm_ne hdq.symm
    have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd_ne
    have hP_ndvd_d : ¬ P ∣ d := fun hdvd => hP_ndvd_m (dvd_trans hdvd ⟨q, hdq.symm⟩)
    have hP_ndvd_q : ¬ P ∣ q := fun hdvd => hP_ndvd_m (dvd_trans hdvd hq_dvd)
    have hsup : d.primeFactors.sup id ≤ q := by
      have hsub : d.primeFactors ⊆ m.primeFactors :=
        Nat.primeFactors_mono ⟨q, hdq.symm⟩ hm_ne
      exact Finset.sup_mono hsub
    have hcf_d : ArithmeticFunction.cardFactors d = i := by
      have hmul := ArithmeticFunction.cardFactors_mul hd_ne hq_pr.ne_zero
      rw [hdq, hcf_m, ArithmeticFunction.cardFactors_apply_prime hq_pr] at hmul
      omega
    have hn_le : n ≤ x + Int.natAbs b := by
      have h1 : Int.natAbs ((p : ℤ) - b) ≤ Int.natAbs (p : ℤ) + Int.natAbs b := by
        simpa [sub_eq_add_neg, Int.natAbs_neg] using Int.natAbs_add_le (p : ℤ) (-b)
      simpa [n, KcSatheShift.shiftNat] using h1.trans (Nat.add_le_add_right hpx (Int.natAbs b))
    have hdq_le_X1 : (d : ℝ) * (q : ℝ) ≤ X1 := by
      have hm_eq_div : (m : ℝ) = (n : ℝ) / (P : ℝ) ^ h := by
        rw [eq_div_iff hPh_pos.ne']
        exact_mod_cast (by rw [mul_comm]; exact hPhm : m * P ^ h = n)
      have hcast : (d : ℝ) * (q : ℝ) = (m : ℝ) := by exact_mod_cast hdq
      rw [hcast, hm_eq_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hn_le) hPh_pos.le
    have hm_le_M : m ≤ M := by
      apply Nat.le_floor
      have hcast : (m : ℝ) = (d : ℝ) * (q : ℝ) := by exact_mod_cast hdq.symm
      rw [hcast]
      exact hdq_le_X1
    have hd_le_M : d ≤ M := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) ⟨q, hdq.symm⟩) hm_le_M
    have hq_le_M : q ≤ M := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hq_dvd) hm_le_M
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hlin : b + σ * ((P ^ h * d : ℕ) : ℤ) * (q : ℤ) = (p : ℤ) := by
      have hprod_eq : ((P ^ h * d : ℕ) : ℤ) * (q : ℤ) = (n : ℤ) := by
        have hnat : (P ^ h * d) * q = n := by rw [mul_assoc, hdq, hPhm]
        exact_mod_cast hnat
      calc b + σ * ((P ^ h * d : ℕ) : ℤ) * (q : ℤ)
          = b + σ * (((P ^ h * d : ℕ) : ℤ) * (q : ℤ)) := by ring
        _ = b + σ * (n : ℤ) := by rw [hprod_eq]
        _ = b + σ * (σ * ((p : ℤ) - b)) := by rw [← hsign]
        _ = b + (σ * σ) * ((p : ℤ) - b) := by ring
        _ = (p : ℤ) := by rw [hσ_sq]; ring
    have htoNat : Int.toNat (b + σ * ((P ^ h * d : ℕ) : ℤ) * (q : ℤ)) = p := by
      rw [hlin, Int.toNat_natCast]
    have hpair : SlicePair X1 i b P h σ d q :=
      ⟨hd1, hq_pr, hsup, hdq_le_X1, hcf_d, hP_ndvd_d, hP_ndvd_q, htoNat ▸ hp_pr⟩
    have hmem_T : (d, q) ∈ T_σ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hpair⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hd_le_M)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hq_le_M)
    exact ⟨hmem_T, htoNat⟩
  refine Finset.card_le_card_of_injOn φ (fun p hp => (hmaps_and_left p hp).1) ?_
  intro p₁ hp₁ p₂ hp₂ heq
  have h1 := (hmaps_and_left p₁ (Finset.mem_coe.mp hp₁)).2
  have h2 := (hmaps_and_left p₂ (Finset.mem_coe.mp hp₂)).2
  rw [← h1, ← h2, heq]

private lemma sliceCount_le_sum_pairs {b : ℤ} (hb : b ≠ 0) (h i x : ℕ) :
    let P := KcSatheShift.Pb b
    let X1 : ℝ := ((x + Int.natAbs b : ℕ) : ℝ) / (P : ℝ) ^ h
    let M : ℕ := Nat.floor X1
    sliceCount b h i x ≤
      (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
        (fun dq : ℕ × ℕ => SlicePair X1 i b P h 1 dq.1 dq.2)).card +
      (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
        (fun dq : ℕ × ℕ => SlicePair X1 i b P h (-1) dq.1 dq.2)).card := by
  intro P X1 M
  let S_pos := (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ (KcSatheShift.shiftNat b p).factorization P = h ∧
      ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = h + i + 1 ∧
      (1 : ℤ) * ((p : ℤ) - b) = (KcSatheShift.shiftNat b p : ℤ))
  let S_neg := (Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ (KcSatheShift.shiftNat b p).factorization P = h ∧
      ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = h + i + 1 ∧
      (-1 : ℤ) * ((p : ℤ) - b) = (KcSatheShift.shiftNat b p : ℤ))
  have hsub : (Finset.range (x + 1)).filter (fun p =>
      Nat.Prime p ∧ (KcSatheShift.shiftNat b p).factorization P = h ∧
        ArithmeticFunction.cardFactors (KcSatheShift.shiftNat b p) = h + i + 1) ⊆
      S_pos ∪ S_neg := by
    intro p hp
    obtain ⟨hprng, hpr, hval, hcf⟩ := Finset.mem_filter.mp hp
    rcases Int.natAbs_eq ((p : ℤ) - b) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hprng, hpr, hval, hcf, by change (1 : ℤ) * ((p : ℤ) - b) = (Int.natAbs ((p : ℤ) - b) : ℤ); linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hprng, hpr, hval, hcf, by change (-1 : ℤ) * ((p : ℤ) - b) = (Int.natAbs ((p : ℤ) - b) : ℤ); linarith⟩)
  calc sliceCount b h i x
      ≤ (S_pos ∪ S_neg).card := Finset.card_le_card hsub
    _ ≤ S_pos.card + S_neg.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add
        (sliceSign_card_le hb (Or.inl rfl) h i x)
        (sliceSign_card_le hb (Or.inr rfl) h i x)

/-! ### 3. Bad fiber bound and fiberwise sieve summation -/

private lemma pos_of_prime_toNat {z : ℤ} (h : Nat.Prime (Int.toNat z)) : 0 < z := by
  by_contra hle
  push Not at hle
  rw [Int.toNat_of_nonpos hle] at h
  exact Nat.not_prime_zero h

private lemma bad_fiber_le_one {b σ : ℤ} {P h d : ℕ} (hσ : σ = 1 ∨ σ = -1)
    (hP : Nat.Prime P) (hd : 1 ≤ d) (hbad : ¬ Nat.Coprime d (Int.natAbs b))
    (F : Finset ℕ)
    (hF : ∀ q ∈ F, Nat.Prime (Int.toNat (b + σ * ((P ^ h * d : ℕ) : ℤ) * (q : ℤ)))) :
    F.card ≤ 1 := by
  let e := P ^ h * d
  have he_ne : e ≠ 0 := mul_ne_zero (pow_ne_zero h hP.ne_zero) (by omega)
  let φ : ℕ → ℕ := fun q => Int.toNat (b + σ * (e : ℤ) * (q : ℤ))
  have hinj : Set.InjOn φ (F : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hp₁ := hF q₁ (Finset.mem_coe.mp hq₁)
    have hp₂ := hF q₂ (Finset.mem_coe.mp hq₂)
    have hpos₁ := pos_of_prime_toNat hp₁
    have hpos₂ := pos_of_prime_toNat hp₂
    have heqZ : b + σ * (e : ℤ) * (q₁ : ℤ) = b + σ * (e : ℤ) * (q₂ : ℤ) := by
      rw [← Int.toNat_of_nonneg hpos₁.le, ← Int.toNat_of_nonneg hpos₂.le]
      exact congr_arg (fun n : ℕ => (n : ℤ)) heq
    have hse_ne : σ * (e : ℤ) ≠ 0 :=
      mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) (Int.natCast_ne_zero.mpr he_ne)
    have hqZ : (q₁ : ℤ) = (q₂ : ℤ) := mul_left_cancel₀ hse_ne (add_left_cancel heqZ)
    exact_mod_cast hqZ
  obtain ⟨l, hl, hld, hlb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
  have hmaps : ∀ q ∈ F, φ q ∈ ({l} : Finset ℕ) := by
    intro q hq
    have hp := hF q hq
    have hpos := pos_of_prime_toNat hp
    have hlZ : (l : ℤ) ∣ b + σ * (e : ℤ) * (q : ℤ) := by
      have h1 : (l : ℤ) ∣ b := Int.natCast_dvd.mpr hlb
      have h2 : (l : ℤ) ∣ (e : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hld _)
      exact dvd_add h1 (Dvd.dvd.mul_right (Dvd.dvd.mul_left h2 σ) _)
    have hl' : l ∣ φ q := by
      rw [← Int.natCast_dvd_natCast]
      simp only [φ]
      rw [Int.toNat_of_nonneg hpos.le]
      exact hlZ
    rcases hp.eq_one_or_self_of_dvd l hl' with h1 | hself
    · exact absurd h1 hl.one_lt.ne'
    · simp only [Finset.mem_singleton]
      exact hself.symm
  have h1 : F.card ≤ ({l} : Finset ℕ).card :=
    Finset.card_le_card_of_injOn φ (fun q hq => hmaps q (Finset.mem_coe.mp hq)) hinj
  simpa using h1

private def ysumB (b' : ℤ) (X1 : ℝ) (i : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (Nat.floor X1 + 1),
    if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i ∧
        (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
        1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
    then (if Nat.Coprime d (Int.natAbs b') ∧ Even (b' * (d : ℤ)) then rhoLoc d else 0) *
      (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ) else 0

private lemma pairCard_le_ysumB {b σ : ℤ} (hb : b ≠ 0) (heven : Even b)
    (hσ : σ = 1 ∨ σ = -1) {X1 : ℝ} (hX1 : 1 < X1) (h i : ℕ)
    {Ksv : ℝ} (hKsv : 0 ≤ Ksv)
    (hsieve : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      Nat.Coprime d (Int.natAbs b) → ¬ KcSatheShift.Pb b ∣ d →
      (((Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
        Nat.Prime (Int.toNat (b + σ * ((KcSatheShift.Pb b ^ h * d : ℕ) : ℤ) * (q : ℤ))))).card : ℝ) ≤
        Ksv * rhoLoc d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2)
    (hlogpos : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      0 < Real.log (X1 / (d : ℝ))) :
    let P := KcSatheShift.Pb b
    let M := Nat.floor X1
    ((((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
        (fun dq : ℕ × ℕ => SlicePair X1 i b P h σ dq.1 dq.2)).card : ℝ) ≤
      Ksv / (Real.log X1) ^ 2 * X1 * ysumB (bShift b) X1 i + X1 ^ (1 - 1 / ((i : ℝ) + 1)) := by
  intro P M
  set Y : ℝ := X1 ^ (1 - 1 / ((i : ℝ) + 1))
  set L1 : ℝ := Real.log X1
  have hX1pos : 0 < X1 := by linarith
  have hL1 : 0 < L1 := Real.log_pos hX1
  have hP_pr : Nat.Prime P := Pb_prime hb
  let fib : ℕ → Finset ℕ := fun d =>
    (Finset.range (M + 1)).filter (fun q => SlicePair X1 i b P h σ d q)
  have hcard : (((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
      (fun dq : ℕ × ℕ => SlicePair X1 i b P h σ dq.1 dq.2)).card =
      ∑ d ∈ Finset.range (M + 1), (fib d).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_filter]
  let cond : ℕ → Prop := fun d =>
    1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i ∧
      (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
      1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
  let rfun' : ℕ → ℝ := fun d =>
    if Nat.Coprime d (Int.natAbs (bShift b)) ∧ Even (bShift b * (d : ℤ)) then rhoLoc d else 0
  let term : ℕ → ℝ := fun d => rfun' d * (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ)
  have hrf_nn : ∀ d, 0 ≤ rfun' d := fun d => by
    dsimp only [rfun']
    split_ifs
    · exact rhoLoc_nonneg d
    · exact le_rfl
  have hterm_nn : ∀ d, 0 ≤ term d := fun d =>
    div_nonneg (mul_nonneg (hrf_nn d) (sq_nonneg _)) (Nat.cast_nonneg d)
  have hfac_nn : 0 ≤ Ksv / L1 ^ 2 * X1 := by positivity
  have hper : ∀ d ∈ Finset.range (M + 1), ((fib d).card : ℝ) ≤
      Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) +
        (if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0) := by
    intro d _
    by_cases hne : (fib d).Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      obtain ⟨hd1, _, hsup, hdq, hΩ, hndvd, _, _⟩ := (Finset.mem_filter.mp hq0).2
      have hdpow : (d : ℝ) ≤ (q0 : ℝ) ^ i := by
        have h1 := le_pow_cardFactors (by omega) hsup
        rw [hΩ] at h1
        exact_mod_cast h1
      have hdY : (d : ℝ) ≤ Y := le_rpow_of_pair hd1 hdpow hdq
      have hlg : 0 < Real.log (X1 / (d : ℝ)) := hlogpos d hd1 hdY
      have hsupR : (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 :=
        le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsup) (Nat.cast_nonneg _)) hdq
      have h1_le_v : 1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ)) := by
        rw [le_div_iff₀ hlg, one_mul]
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        rw [Real.log_div hX1pos.ne' hdpos.ne']
        have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
        linarith
      have hcond : cond d := ⟨hd1, trivial, hΩ, hsupR, h1_le_v⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond),
        ite_eq_left_of_eq_true _ _ (eq_true (show 1 ≤ d ∧ (d : ℝ) ≤ Y from ⟨hd1, hdY⟩))]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      by_cases hcop : Nat.Coprime d (Int.natAbs b)
      · have hrf_eq : rfun' d = rhoLoc d := by
          dsimp only [rfun']
          have hcop' : Nat.Coprime d (Int.natAbs (bShift b)) :=
            (coprime_bShift_iff hb).mpr ⟨hcop, hndvd⟩
          have hev' : Even (bShift b * (d : ℤ)) := (bShift_even heven).mul_right _
          rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcop', hev'⟩)]
        have hsub : fib d ⊆ (Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q =>
            Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * ((P ^ h * d : ℕ) : ℤ) * (q : ℤ)))) := by
          intro q hq
          obtain ⟨_, _, hqp, _, hdq', _, _, _, hpp⟩ := Finset.mem_filter.mp hq
          refine Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), hqp, hpp⟩
          rw [le_div_iff₀ hdpos]
          linarith [mul_comm (d : ℝ) (q : ℝ)]
        have h1 : ((fib d).card : ℝ) ≤ Ksv * rhoLoc d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub) (hsieve d hd1 hdY hcop hndvd)
        have heq : Ksv * rhoLoc d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 =
            Ksv / L1 ^ 2 * X1 * term d := by
          dsimp only [term, L1]
          rw [hrf_eq]
          have hL1' : Real.log X1 ≠ 0 := hL1.ne'
          field_simp [hlg.ne', hdpos.ne', hL1']
        linarith
      · have hle1 : (fib d).card ≤ 1 := bad_fiber_le_one hσ hP_pr hd1 hcop (fib d) (fun q hq =>
          (Finset.mem_filter.mp hq).2.2.2.2.2.2.2.2)
        have hle1R : ((fib d).card : ℝ) ≤ 1 := by exact_mod_cast hle1
        have := mul_nonneg hfac_nn (hterm_nn d)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      have h1 : 0 ≤ Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) := by
        split_ifs
        · exact mul_nonneg hfac_nn (hterm_nn d)
        · simp
      have h2 : 0 ≤ if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0 := by
        split_ifs <;> norm_num
      linarith
  have hY0 : 0 ≤ Y := by positivity
  have hcardD : (((Finset.range (M + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y)).card : ℝ) ≤ Y := by
    have hsub : (Finset.range (M + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y) ⊆
        Finset.Icc 1 (Nat.floor Y) := by
      intro d hd
      obtain ⟨_, hd1, hdY⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hdY⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hY0)
  have hys : ysumB (bShift b) X1 i = ∑ d ∈ Finset.range (M + 1), (if cond d then term d else 0) := by
    rfl
  calc ((((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter
          (fun dq : ℕ × ℕ => SlicePair X1 i b P h σ dq.1 dq.2)).card : ℝ)
      = ∑ d ∈ Finset.range (M + 1), ((fib d).card : ℝ) := by rw [hcard]; push_cast; rfl
    _ ≤ ∑ d ∈ Finset.range (M + 1), (Ksv / L1 ^ 2 * X1 * (if cond d then term d else 0) +
          (if 1 ≤ d ∧ (d : ℝ) ≤ Y then (1 : ℝ) else 0)) := Finset.sum_le_sum hper
    _ = Ksv / L1 ^ 2 * X1 * ysumB (bShift b) X1 i +
          (((Finset.range (M + 1)).filter (fun d : ℕ => 1 ≤ d ∧ (d : ℝ) ≤ Y)).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, hys]
    _ ≤ Ksv / L1 ^ 2 * X1 * ysumB (bShift b) X1 i + Y := by linarith

/-! ### 4. Elementary log-log domination helper -/

private lemma log_le_four_rpow_quarter {L : ℝ} (hL : 0 < L) :
    Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (L ^ (1 / 4 : ℝ)) ≤ L ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL (1 / 4 : ℝ))
    linarith
  rw [Real.log_rpow hL] at h1
  linarith

private lemma exists_log_dom_poly (C0 : ℝ) (hC0 : 0 < C0) :
    ∃ L0 : ℝ, 16 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L →
      C0 * (Real.log L) ^ 3 ≤ L ∧ 2 ≤ Real.log L ∧ 4 ≤ L ^ (1 / 2 : ℝ) := by
  let L0 : ℝ := max 16 ((64 * C0) ^ 4 + 1)
  refine ⟨L0, le_max_left _ _, fun L hL => ?_⟩
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hL_ge_c : (64 * C0) ^ 4 ≤ L := by
    have := le_trans (le_max_right 16 ((64 * C0) ^ 4 + 1)) hL
    linarith
  have hL14 : 64 * C0 ≤ L ^ (1 / 4 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hL_ge_c (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have h2 : ((64 * C0) ^ 4) ^ (1 / 4 : ℝ) = 64 * C0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2] at h1
    exact h1
  have hlog_ge2 : 2 ≤ Real.log L := by
    have hexp2 : Real.exp 2 ≤ L := by
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [he2]; nlinarith [Real.exp_pos 1]
    have h1 := Real.log_le_log (Real.exp_pos 2) hexp2
    rwa [Real.log_exp] at h1
  have hL12 : 4 ≤ L ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by norm_num) hL16 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h2 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h2] at h1
    exact h1
  have hlog3 : C0 * (Real.log L) ^ 3 ≤ L := by
    have hlog_nn : 0 ≤ Real.log L := by linarith
    have hlog_bd : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hLpos
    have hpow3 : (Real.log L) ^ 3 ≤ 64 * L ^ (3 / 4 : ℝ) := by
      have h1 := pow_le_pow_left₀ hlog_nn hlog_bd 3
      have h2 : (4 * L ^ (1 / 4 : ℝ)) ^ 3 = 64 * L ^ (3 / 4 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 4 : ℝ)) 3, ← Real.rpow_mul hLpos.le]
        norm_num
      rw [h2] at h1
      exact h1
    have hmul : C0 * (Real.log L) ^ 3 ≤ (64 * C0) * L ^ (3 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpow3 hC0.le
      linarith
    have hprod : (64 * C0) * L ^ (3 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hL14 (by positivity)
    have hadd : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by
      rw [← Real.rpow_add hLpos]; norm_num
    linarith
  exact ⟨hlog3, hlog_ge2, hL12⟩

/-! ### 5. Isolated Wrappers for `WeightTail` + `MertensSmooth` and Bad-Fiber Absorption -/

private lemma ysumB_wt_ms_exists (R : ℝ) (hR : 0 < R) :
    ∃ K3 K4 x0_w x0_m : ℝ, 1 ≤ K3 ∧ 1 ≤ K4 ∧
      ∀ (x : ℕ), 0 < x → x0_w ≤ (x : ℝ) → x0_m ≤ (x : ℝ) →
      ∀ (b' : ℤ), b' ≠ 0 → Even b' → (Int.natAbs b' : ℝ) ≤ (x : ℝ) →
      (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b') →
      let L : ℝ := Real.log (x : ℝ)
      let L2 : ℝ := Real.log L
      let sb' : ℝ := ∑ p ∈ (Int.natAbs b').primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)
      let m' : ℝ := L2 - sb'
      0 < m' → 2 ≤ L ^ (1 / 2 : ℝ) →
      ∀ i : ℕ, (i : ℝ) ≤ R * m' →
      ∀ X1 : ℝ, (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 → X1 ≤ 3 * (x : ℝ) →
        ysumB b' X1 i ≤ (4 * K3 + 4 * K4) * (L2 ^ i / (Nat.factorial i : ℝ)) := by
  obtain ⟨K4, hK4_ge1, x0_wt, hWT⟩ := Conjectures.Goldbach.KcOmegaWeightTail R hR
  obtain ⟨K3, hK3_ge1, x0_ms, hMS⟩ := Conjectures.Goldbach.KcOmegaMertensSmooth R hR
  refine ⟨K3, K4, x0_wt, x0_ms, hK3_ge1, hK4_ge1, ?_⟩
  intro x hxposN hx_wt hx_ms b' hb'_ne hb'_ev hxb' hdiv_b' L L2 sb' m' hm'_pos hL12 i hi_le_Rm'
    X1 hX1_lo hX1_hi
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hxposN
  have hsb'_nn : 0 ≤ sb' := Finset.sum_nonneg fun p _ => by positivity
  have hm'_le_L2 : m' ≤ L2 := by dsimp only [m']; linarith
  have hWT_rfun := ((hWT (x : ℝ) hx_wt b' hb'_ne hxb' i hi_le_Rm'
    X1 2 hX1_lo hX1_hi le_rfl hL12 (fun _ => True) 2 (Or.inr rfl)).2 hdiv_b').2
  have hMS_rfun := ((hMS (x : ℝ) hx_ms b' hb'_ne hxb' i hi_le_Rm').2.2.2 hdiv_b').1
  dsimp only at hWT_rfun hMS_rfun
  clear hWT hMS
  have hvp_b' : (if Even b' then (0 : ℕ) else 1) = 0 :=
    ite_eq_left_of_eq_true _ _ (eq_true hb'_ev)
  have hT_le : m' ^ i / (Nat.factorial i : ℝ) ≤ L2 ^ i / (Nat.factorial i : ℝ) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hm'_pos.le hm'_le_L2 i) (Nat.cast_nonneg _)
  have hMx_le_Mr :
      (∑ d ∈ Finset.range (Nat.floor ((x : ℝ) ^ ((i + (if Even b' then 0 else 1) : ℕ) : ℝ)) + 1),
        if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1) ∧
            (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))
        then (if Nat.Coprime d (Int.natAbs b') ∧ Even (b' * (d : ℤ)) then rhoLoc d else 0) / (d : ℝ) else 0) ≤
      (∑ d ∈ (Finset.range (Nat.floor ((3 * (x : ℝ)) ^ ((i + (if Even b' then 0 else 1) : ℕ) : ℝ)) + 1)).filter
          (fun e : ℕ => ∀ p ∈ e.primeFactors, (p : ℝ) ≤ (x : ℝ)),
        if 1 ≤ d ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1)
        then (if Nat.Coprime d (Int.natAbs b') ∧ Even (b' * (d : ℤ)) then rhoLoc d else 0) / (d : ℝ) else 0) := by
    rw [Finset.sum_filter]
    have hsub : Finset.range (Nat.floor ((x : ℝ) ^ ((i + (if Even b' then 0 else 1) : ℕ) : ℝ)) + 1) ⊆
        Finset.range (Nat.floor ((3 * (x : ℝ)) ^ ((i + (if Even b' then 0 else 1) : ℕ) : ℝ)) + 1) := by
      refine Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono ?_))
      exact Real.rpow_le_rpow hxpos.le (by linarith) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => ?_)
    · by_cases h1 : 1 ≤ d ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1)
      · by_cases h2 : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)
        · have hA : 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1) ∧
              (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)) := ⟨h1.1, trivial, h1.2, h2⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hA),
            ite_eq_left_of_eq_true _ _ (eq_true h2),
            ite_eq_left_of_eq_true _ _ (eq_true h1)]
        · have hA : ¬ (1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1) ∧
              (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))) := fun h => h2 h.2.2.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hA),
            ite_eq_right_of_eq_false _ _ (eq_false h2)]
      · have hA : ¬ (1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1) ∧
            (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))) := fun h => h1 ⟨h.1, h.2.2.1⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hA)]
        by_cases h2 : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
            ite_eq_right_of_eq_false _ _ (eq_false h1)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
    · split_ifs
      · exact div_nonneg (rhoLoc_nonneg d) (Nat.cast_nonneg d)
      · exact div_nonneg le_rfl (Nat.cast_nonneg d)
      · exact le_rfl
      · exact le_rfl
  have hys_eq : ysumB b' X1 i =
      ∑ d ∈ Finset.range (Nat.floor X1 + 1),
        if 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1) ∧
            (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
            1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
        then (if Nat.Coprime d (Int.natAbs b') ∧ Even (b' * (d : ℤ)) then rhoLoc d else 0) *
          (Real.log X1 / Real.log (X1 / (d : ℝ))) ^ 2 / (d : ℝ) else 0 := by
    unfold ysumB
    rw [hvp_b', add_zero]
  have hWT' : ysumB b' X1 i ≤
      (2 : ℝ) ^ (2 : ℕ) * (K3 * (m' ^ i / (Nat.factorial i : ℝ))) +
      K4 * (2 : ℝ) ^ (2 : ℕ) * Real.exp (-2) * (m' ^ i / (Nat.factorial i : ℝ)) := by
    refine le_trans (le_of_eq ?_)
      (hWT_rfun.trans (add_le_add
        (mul_le_mul_of_nonneg_left
          (le_trans (le_of_eq ?_) (hMx_le_Mr.trans hMS_rfun)) (by positivity))
        le_rfl))
    · rw [hys_eq]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hc : 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1) ∧
          (d : ℝ) * ((d.primeFactors.sup id : ℕ) : ℝ) ≤ X1 ∧
          1 ≤ Real.log X1 / Real.log (X1 / (d : ℝ))
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        unfold rhoLoc
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
    · refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hc : 1 ≤ d ∧ True ∧ ArithmeticFunction.cardFactors d = i + (if Even b' then 0 else 1) ∧
          (∀ p ∈ d.primeFactors, (p : ℝ) ≤ (x : ℝ))
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        unfold rhoLoc
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
  have hexp_le1 : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hT_nn : 0 ≤ m' ^ i / (Nat.factorial i : ℝ) := by positivity
  have h2 : K4 * (2 : ℝ) ^ (2 : ℕ) * Real.exp (-2) * (m' ^ i / (Nat.factorial i : ℝ)) ≤
      4 * K4 * (m' ^ i / (Nat.factorial i : ℝ)) := by
    have h3 : K4 * 4 * Real.exp (-2) ≤ 4 * K4 := by nlinarith only [hK4_ge1, hexp_le1]
    have h4 : (2 : ℝ) ^ (2 : ℕ) = 4 := by norm_num
    rw [h4]
    exact mul_le_mul_of_nonneg_right h3 hT_nn
  have h5 : (2 : ℝ) ^ (2 : ℕ) * (K3 * (m' ^ i / (Nat.factorial i : ℝ))) +
      4 * K4 * (m' ^ i / (Nat.factorial i : ℝ)) =
      (4 * K3 + 4 * K4) * (m' ^ i / (Nat.factorial i : ℝ)) := by ring
  calc ysumB b' X1 i
      ≤ (4 * K3 + 4 * K4) * (m' ^ i / (Nat.factorial i : ℝ)) := by linarith only [hWT', h2, h5]
    _ ≤ (4 * K3 + 4 * K4) * (L2 ^ i / (Nat.factorial i : ℝ)) :=
        mul_le_mul_of_nonneg_left hT_le (by positivity)

private lemma bad_absorb_bound {x P h i : ℕ} {X1 L L2 B C0 : ℝ}
    (hxpos : (0 : ℝ) < (x : ℝ)) (hP_pr : Nat.Prime P) (hX1_pos : 0 < X1)
    (hX1_le2x : X1 ≤ 2 * (x : ℝ)) (hLpos : 0 < L) (hL2_def : L2 = Real.log L)
    (hL2_ge2 : 2 ≤ L2) (hL1_ge : L / 2 ≤ Real.log X1)
    (hB_def : B = (P : ℝ) + 1) (hB_ge4 : 4 ≤ B)
    (hC0_L : C0 * L2 ^ 3 ≤ L) (hC0_ge : 16 * B ^ 3 ≤ C0)
    (hh_le : (h : ℝ) ≤ B * L2) (hi_le : (i : ℝ) ≤ B * L2) :
    2 * X1 ^ (1 - 1 / ((i : ℝ) + 1)) ≤
      (x : ℝ) * L2 ^ i / ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pr.pos
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP_pr.one_lt)
  have hden_pos : 0 < (P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2 := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial i : ℝ) := by exact_mod_cast Nat.factorial_pos i
    positivity
  rw [le_div_iff₀ hden_pos]
  have hY_eq : X1 ^ (1 - 1 / ((i : ℝ) + 1)) = X1 * Real.exp (-(Real.log X1 / ((i : ℝ) + 1))) := by
    rw [Real.rpow_def_of_pos hX1_pos]
    have h1 : Real.log X1 * (1 - 1 / ((i : ℝ) + 1)) =
        Real.log X1 + -(Real.log X1 / ((i : ℝ) + 1)) := by ring
    rw [h1, Real.exp_add, Real.exp_log hX1_pos]
  have hL2i_ge1 : (1 : ℝ) ≤ L2 ^ i := one_le_pow₀ (by linarith only [hL2_ge2])
  have hPh_exp : (P : ℝ) ^ h ≤ Real.exp (B * Real.log (P : ℝ) * L2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hP_pos]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hh_le hlogP_pos.le
    linarith only [this]
  have hfac_exp : (Nat.factorial i : ℝ) ≤ Real.exp ((B * L2) ^ 2) := by
    have h1 : (Nat.factorial i : ℝ) ≤ (i : ℝ) ^ i := by exact_mod_cast Nat.factorial_le_pow i
    have h2 : (i : ℝ) ^ i ≤ (B * L2) ^ i := pow_le_pow_left₀ (Nat.cast_nonneg i) hi_le i
    have hBL2_le_exp : B * L2 ≤ Real.exp (B * L2) := by linarith only [Real.add_one_le_exp (B * L2)]
    have h3 : (B * L2) ^ i ≤ Real.exp ((i : ℝ) * (B * L2)) := by
      calc (B * L2) ^ i ≤ (Real.exp (B * L2)) ^ i := pow_le_pow_left₀ (by positivity) hBL2_le_exp i
        _ = Real.exp ((i : ℝ) * (B * L2)) := (Real.exp_nat_mul (B * L2) i).symm
    have h4 : (i : ℝ) * (B * L2) ≤ (B * L2) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hi_le (by positivity)
    exact h1.trans (h2.trans (h3.trans (Real.exp_le_exp.mpr h4)))
  have hLsq_exp : L ^ 2 = Real.exp (2 * L2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLpos, hL2_def]; congr 1; ring
  have h4_exp : (4 : ℝ) ≤ Real.exp 2 := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [he2]; nlinarith only [h2_le_e]
  have hexp_sum_le :
      2 + B * Real.log (P : ℝ) * L2 + (B * L2) ^ 2 + 2 * L2 ≤
      Real.log X1 / ((i : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hi1_le : (i : ℝ) + 1 ≤ 2 * B * L2 := by
      have : (1 : ℝ) ≤ B * L2 := by nlinarith only [hB_ge4, hL2_ge2]
      linarith only [hi_le, this]
    have hsum_le : 2 + B * Real.log (P : ℝ) * L2 + (B * L2) ^ 2 + 2 * L2 ≤
        (B * Real.log (P : ℝ) + B ^ 2 + 4) * L2 ^ 2 := by
      have h1 : (2 : ℝ) ≤ 2 * L2 ^ 2 := by nlinarith only [hL2_ge2]
      have h2 : 2 * L2 ≤ 2 * L2 ^ 2 := by nlinarith only [hL2_ge2]
      have h3 : B * Real.log (P : ℝ) * L2 ≤ B * Real.log (P : ℝ) * L2 ^ 2 := by
        have : L2 ≤ L2 ^ 2 := by nlinarith only [hL2_ge2]
        exact mul_le_mul_of_nonneg_left this (by positivity)
      nlinarith only [h1, h2, h3]
    have hprod_le : (2 + B * Real.log (P : ℝ) * L2 + (B * L2) ^ 2 + 2 * L2) * ((i : ℝ) + 1) ≤
        (2 * B * (B * Real.log (P : ℝ) + B ^ 2 + 4)) * L2 ^ 3 := by
      have h1 := mul_le_mul hsum_le hi1_le (by positivity) (by positivity)
      linarith only [h1]
    have hcoef : 2 * B * (B * Real.log (P : ℝ) + B ^ 2 + 4) ≤ C0 / 2 := by
      have hlogP_le_B : Real.log (P : ℝ) ≤ B := by
        have h1 : Real.log (P : ℝ) ≤ (P : ℝ) := by linarith only [Real.log_le_sub_one_of_pos hP_pos]
        linarith only [h1, hB_def]
      have hB2_logP : 2 * B ^ 2 * Real.log (P : ℝ) ≤ 2 * B ^ 3 := by
        have := mul_le_mul_of_nonneg_left hlogP_le_B (show 0 ≤ 2 * B ^ 2 by positivity)
        linarith only [this]
      have hB2_ge : 16 ≤ B ^ 2 := by nlinarith only [hB_ge4]
      have h8B : 8 * B ≤ 2 * B ^ 3 := by nlinarith only [hB_ge4, hB2_ge]
      have hB3_nn : 0 ≤ B ^ 3 := by positivity
      have hexp : 2 * B * (B * Real.log (P : ℝ) + B ^ 2 + 4) =
          2 * B ^ 2 * Real.log (P : ℝ) + 2 * B ^ 3 + 8 * B := by ring
      linarith only [hexp, hB2_logP, h8B, hC0_ge, hB3_nn]
    have hC0_half : (2 * B * (B * Real.log (P : ℝ) + B ^ 2 + 4)) * L2 ^ 3 ≤ L / 2 := by
      have := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ L2 ^ 3)
      linarith only [this, hC0_L]
    linarith only [hprod_le, hC0_half, hL1_ge]
  have hprod_exp :
      4 * ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) * Real.exp (-(Real.log X1 / ((i : ℝ) + 1))) ≤ 1 := by
    have h1 : 4 * ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) ≤
        Real.exp (2 + B * Real.log (P : ℝ) * L2 + (B * L2) ^ 2 + 2 * L2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add, ← hLsq_exp]
      have ha : (P : ℝ) ^ h * (Nat.factorial i : ℝ) ≤
          Real.exp (B * Real.log (P : ℝ) * L2) * Real.exp ((B * L2) ^ 2) :=
        mul_le_mul hPh_exp hfac_exp (Nat.cast_nonneg _) (Real.exp_pos _).le
      have hb' : (P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2 ≤
          Real.exp (B * Real.log (P : ℝ) * L2) * Real.exp ((B * L2) ^ 2) * L ^ 2 :=
        mul_le_mul_of_nonneg_right ha (sq_nonneg L)
      have hc := mul_le_mul h4_exp hb' (by positivity) (Real.exp_pos _).le
      linarith only [hc]
    calc 4 * ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) * Real.exp (-(Real.log X1 / ((i : ℝ) + 1)))
        ≤ Real.exp (2 + B * Real.log (P : ℝ) * L2 + (B * L2) ^ 2 + 2 * L2) *
            Real.exp (-(Real.log X1 / ((i : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp ((2 + B * Real.log (P : ℝ) * L2 + (B * L2) ^ 2 + 2 * L2) +
            -(Real.log X1 / ((i : ℝ) + 1))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith only [hexp_sum_le])
      _ = 1 := Real.exp_zero
  calc 2 * X1 ^ (1 - 1 / ((i : ℝ) + 1)) * ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2)
      = 2 * (X1 * Real.exp (-(Real.log X1 / ((i : ℝ) + 1)))) *
          ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) := by rw [hY_eq]
    _ ≤ 2 * ((2 * (x : ℝ)) * Real.exp (-(Real.log X1 / ((i : ℝ) + 1)))) *
          ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hX1_le2x (Real.exp_pos _).le) (by norm_num : (0 : ℝ) ≤ 2))
          hden_pos.le
    _ = (x : ℝ) * (4 * ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) *
          Real.exp (-(Real.log X1 / ((i : ℝ) + 1)))) := by ring
    _ ≤ (x : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod_exp hxpos.le
    _ ≤ (x : ℝ) * L2 ^ i := mul_le_mul_of_nonneg_left hL2i_ge1 hxpos.le

/-! ### 6. Main Uniform Slice Sieve Upper Bound -/

theorem sliceTail_core :
    ∀ b : ℤ, b ≠ 0 → Even b →
      ∃ K0 : ℝ, 0 < K0 ∧ ∃ x0 : ℕ, 16 ≤ x0 ∧
        ∀ x : ℕ, x0 ≤ x →
        ∀ h i : ℕ,
          (h : ℝ) ≤ ((KcSatheShift.Pb b : ℝ) + 1) * Real.log (Real.log (x : ℝ)) →
          (i : ℝ) ≤ ((KcSatheShift.Pb b : ℝ) + 1) * Real.log (Real.log (x : ℝ)) →
          (sliceCount b h i x : ℝ) ≤
            K0 * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ i /
              ((KcSatheShift.Pb b : ℝ) ^ h * (Nat.factorial i : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
  intro b hb heven
  let P : ℕ := KcSatheShift.Pb b
  let b' : ℤ := bShift b
  have hP_pr : Nat.Prime P := Pb_prime hb
  have hP_gt2 : 2 < P := Pb_gt_two hb heven
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_pr.pos
  have hb'_ne : b' ≠ 0 := bShift_ne_zero hb
  have hb'_ev : Even b' := bShift_even heven
  have hgP_pos : 0 < gP b := gP_pos hb heven
  set R : ℝ := (P : ℝ) + 3 / 2
  have hR_pos : 0 < R := by positivity
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith
  have hdiv_b' : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b' := by
    intro p hp hpR
    have hlt_Pb' : p < KcSatheShift.Pb b' := by
      have h1 := Pb_add_one_lt_Pb_bShift hb heven
      have h2 : p ≤ P + 1 := by
        have h3 : (p : ℝ) < ((P + 2 : ℕ) : ℝ) := by
          dsimp only [R] at hpR; push_cast; linarith
        have h4 : p < P + 2 := by exact_mod_cast h3
        omega
      change p < KcSatheShift.Pb (bShift b)
      omega
    exact dvd_of_lt_Pb hp hlt_Pb'
  obtain ⟨X0_sv, hX0_sv⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve 1 one_pos
  obtain ⟨K3, K4, x0_wt, x0_ms, hK3_ge1, hK4_ge1, hWTMS⟩ := ysumB_wt_ms_exists R hR_pos
  set sb' : ℝ := ∑ p ∈ (Int.natAbs b').primeFactors.filter (fun p => 2 < p), 1 / (p : ℝ)
  have hsb'_nn : 0 ≤ sb' := Finset.sum_nonneg fun p _ => by positivity
  set A : ℝ := Real.log (max X0_sv 2)
  have hA_pos : 0 < A := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  set B : ℝ := (P : ℝ) + 1 with hB_def
  have hB_ge4 : 4 ≤ B := by
    have : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP_gt2
    dsimp only [B]; linarith
  set C0 : ℝ := 4 * B * Real.log (P : ℝ) + 8 * A * B + 16 * B ^ 3 + 16 * R * sb' + 64
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast hP_pr.one_lt)
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  have hC0_ge_16B3 : 16 * B ^ 3 ≤ C0 := by
    dsimp only [C0]
    have : 0 ≤ 4 * B * Real.log (P : ℝ) + 8 * A * B + 16 * R * sb' + 64 := by positivity
    linarith only [this]
  obtain ⟨L0, hL0_16, hLdom⟩ := exists_log_dom_poly C0 hC0_pos
  let x_th : ℕ := max 16 (max (Int.natAbs b) (max (Int.natAbs b')
    (max (Nat.ceil x0_wt) (max (Nat.ceil x0_ms)
      (max (Nat.ceil (Real.exp L0)) (Nat.ceil (Real.exp (Real.exp (2 * R * sb' + 2)))))))))
  let K0 : ℝ := 320 * KcSatheShift.Sb b * gP b * (K3 + K4) + 1
  have hK0_pos : 0 < K0 := by
    have hSb_nn := Sb_nonneg b
    dsimp only [K0]
    have : 0 ≤ 320 * KcSatheShift.Sb b * gP b * (K3 + K4) := by positivity
    linarith only [this]
  refine ⟨K0, hK0_pos, x_th, le_max_left _ _, fun x hx h i hh_le hi_le => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxb : Int.natAbs b ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxb' : Int.natAbs b' ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx_wt : x0_wt ≤ (x : ℝ) := by
    have h1 : Nat.ceil x0_wt ≤ x :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hx
    exact (Nat.le_ceil x0_wt).trans (by exact_mod_cast h1)
  have hx_ms : x0_ms ≤ (x : ℝ) := by
    have h1 : Nat.ceil x0_ms ≤ x :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hx
    exact (Nat.le_ceil x0_ms).trans (by exact_mod_cast h1)
  have hx_L0 : Real.exp L0 ≤ (x : ℝ) := by
    have h1 : Nat.ceil (Real.exp L0) ≤ x :=
      le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hx
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hx_sb : Real.exp (Real.exp (2 * R * sb' + 2)) ≤ (x : ℝ) := by
    have h1 : Nat.ceil (Real.exp (Real.exp (2 * R * sb' + 2))) ≤ x :=
      le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hx
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  set L : ℝ := Real.log (x : ℝ)
  set L2 : ℝ := Real.log L with hL2_def
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL_ge_L0 : L0 ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos L0) hx_L0
    rwa [Real.log_exp] at h1
  obtain ⟨hC0_L, hL2_ge2, hL12_ge4⟩ := hLdom L hL_ge_L0
  have hL_ge16 : 16 ≤ L := hL0_16.trans hL_ge_L0
  have hLpos : 0 < L := by linarith only [hL_ge16]
  have hL2_sq : L2 ≤ L2 ^ 2 := by nlinarith only [hL2_ge2]
  have hL2_cub : L2 ≤ L2 ^ 3 := by nlinarith only [hL2_ge2, hL2_sq]
  have hL2_ge_sb : 2 * R * sb' + 2 ≤ L2 := by
    have h1 := Real.log_le_log (Real.exp_pos _) hx_sb
    rw [Real.log_exp] at h1
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  set m' : ℝ := L2 - sb'
  have hm'_pos : 0 < m' := by dsimp only [m']; nlinarith only [hR_ge1, hsb'_nn, hL2_ge_sb]
  have hi_le_Rm' : (i : ℝ) ≤ R * m' := by
    have h1 : (i : ℝ) ≤ B * L2 := hi_le
    dsimp only [R, B, m'] at h1 hL2_ge_sb ⊢
    nlinarith only [h1, hL2_ge_sb]
  have hPh_le_x12 : (P : ℝ) ^ h ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
    have hPh_exp : (P : ℝ) ^ h = Real.exp ((h : ℝ) * Real.log (P : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hP_pos]; ring_nf
    have hx12_exp : (x : ℝ) ^ (1 / 2 : ℝ) = Real.exp (L / 2) := by
      rw [Real.rpow_def_of_pos hxpos]; congr 1; dsimp only [L]; ring
    rw [hPh_exp, hx12_exp]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (h : ℝ) * Real.log (P : ℝ) ≤ B * Real.log (P : ℝ) * L2 := by
      have := mul_le_mul_of_nonneg_right hh_le hlogP_pos.le
      linarith only [this]
    have h2 : B * Real.log (P : ℝ) * L2 ≤ C0 * L2 ^ 3 / 2 := by
      have hcoef : 2 * (B * Real.log (P : ℝ)) ≤ C0 := by
        dsimp only [C0]
        have : 0 ≤ 8 * A * B + 16 * B ^ 3 + 16 * R * sb' + 64 := by positivity
        nlinarith only [hB_ge4, hlogP_pos, this]
      have h3 : 2 * (B * Real.log (P : ℝ)) * L2 ≤ C0 * L2 ^ 3 :=
        mul_le_mul hcoef hL2_cub (by linarith only [hL2_ge2]) hC0_pos.le
      linarith only [h3]
    linarith only [h1, h2, hC0_L]
  set X1 : ℝ := ((x + Int.natAbs b : ℕ) : ℝ) / (P : ℝ) ^ h
  have hPh_pos : (0 : ℝ) < (P : ℝ) ^ h := pow_pos hP_pos h
  have hX1_lo : (x : ℝ) ^ (1 / 2 : ℝ) ≤ X1 := by
    dsimp only [X1]
    rw [le_div_iff₀ hPh_pos]
    calc (x : ℝ) ^ (1 / 2 : ℝ) * (P : ℝ) ^ h
        ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hPh_le_x12 (by positivity)
      _ = (x : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ ((x + Int.natAbs b : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right x (Int.natAbs b)
  have hX1_le_2x : X1 ≤ 2 * (x : ℝ) / (P : ℝ) ^ h := by
    dsimp only [X1]
    refine div_le_div_of_nonneg_right ?_ hPh_pos.le
    have h1 : ((x + Int.natAbs b : ℕ) : ℝ) ≤ (x : ℝ) + (x : ℝ) := by
      push_cast; linarith only [show (Int.natAbs b : ℝ) ≤ (x : ℝ) by exact_mod_cast hxb]
    linarith only [h1]
  have hX1_le2x_plain : X1 ≤ 2 * (x : ℝ) := by
    have hPh_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ h := one_le_pow₀ (by exact_mod_cast hP_pr.one_le)
    exact hX1_le_2x.trans (div_le_self (by positivity) hPh_ge1)
  have hX1_hi : X1 ≤ 3 * (x : ℝ) := by linarith only [hX1_le2x_plain, hxpos]
  have hX1_pos : 0 < X1 := lt_of_lt_of_le (by positivity) hX1_lo
  have hL1_ge : L / 2 ≤ Real.log X1 := by
    have h1 := Real.log_le_log (by positivity) hX1_lo
    rw [Real.log_rpow hxpos] at h1
    dsimp only [L]; linarith only [h1]
  have hL1_pos : 0 < Real.log X1 := by linarith only [hL1_ge, hLpos]
  have hX1_gt1 : 1 < X1 := (Real.log_pos_iff hX1_pos.le).mp hL1_pos
  have hAj : A ≤ Real.log X1 / ((i : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    have hi1 : (i : ℝ) + 1 ≤ 2 * B * L2 := by
      have : (1 : ℝ) ≤ B * L2 := by nlinarith only [hB_ge4, hL2_ge2]
      linarith only [hi_le, this]
    have h2 : A * (2 * B * L2) ≤ L / 2 := by
      have hcoef : 4 * A * B ≤ C0 := by
        dsimp only [C0]
        have : 0 ≤ 4 * B * Real.log (P : ℝ) + 16 * B ^ 3 + 16 * R * sb' + 64 := by positivity
        nlinarith only [hA_pos, hB_ge4, this]
      have h3 : (4 * A * B) * L2 ≤ C0 * L2 ^ 3 :=
        mul_le_mul hcoef hL2_cub (by linarith only [hL2_ge2]) hC0_pos.le
      linarith only [h3, hC0_L]
    have h3 : A * ((i : ℝ) + 1) ≤ A * (2 * B * L2) := mul_le_mul_of_nonneg_left hi1 hA_pos.le
    linarith only [h2, h3, hL1_ge]
  have hlogd : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      Real.log X1 / ((i : ℝ) + 1) ≤ Real.log (X1 / (d : ℝ)) := by
    intro d hd hdY
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have h1 := Real.log_le_log hdpos hdY
    rw [Real.log_rpow hX1_pos] at h1
    rw [Real.log_div hX1_pos.ne' hdpos.ne']
    have heq : Real.log X1 / ((i : ℝ) + 1) = Real.log X1 - (1 - 1 / ((i : ℝ) + 1)) * Real.log X1 := by
      have hne : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith only [h1, heq]
  have hlogpos : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      0 < Real.log (X1 / (d : ℝ)) := fun d hd hdY =>
    lt_of_lt_of_le hA_pos (le_trans hAj (hlogd d hd hdY))
  have hsieve : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X1 ^ (1 - 1 / ((i : ℝ) + 1)) →
      Nat.Coprime d (Int.natAbs b) → ¬ P ∣ d →
      (((Finset.range (Nat.floor (X1 / (d : ℝ)) + 1)).filter (fun q => Nat.Prime q ∧
        Nat.Prime (Int.toNat (b + σ * ((P ^ h * d : ℕ) : ℤ) * (q : ℤ))))).card : ℝ) ≤
        (5 * KcSatheShift.Sb b * gP b) * rhoLoc d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 := by
    intro σ hσ d hd hdY hcop hndvd
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlg := le_trans hAj (hlogd d hd hdY)
    have hXd : X0_sv ≤ X1 / (d : ℝ) := by
      have hmpos : 0 < max X0_sv 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have h1 := (Real.log_le_log_iff hmpos (by positivity)).mp hlg
      exact le_trans (le_max_left _ _) h1
    have he1 : 1 ≤ P ^ h * d := Nat.mul_pos (pow_pos hP_pr.pos h) (by omega)
    have hcop_e : Nat.Coprime (P ^ h * d) (Int.natAbs b) :=
      ((coprime_natAbs_Pb hb).symm.pow_left h).mul_left hcop
    have hev_e : Even (b * ((P ^ h * d : ℕ) : ℤ)) := heven.mul_right _
    have hsv := hX0_sv (X1 / (d : ℝ)) hXd (P ^ h * d) b σ he1 hb hcop_e hev_e hσ
    dsimp only at hsv
    have hrho_le : rhoLoc (P ^ h * d) ≤ gP b * rhoLoc d := rhoLoc_pow_mul_le hP_pr hP_gt2 hndvd hd
    have hSb_nn := Sb_nonneg b
    have hcoef_le : (4 + 1) * KcSatheShift.Sb b * rhoLoc (P ^ h * d) * (X1 / (d : ℝ)) /
        (Real.log (X1 / (d : ℝ))) ^ 2 ≤
        (5 * KcSatheShift.Sb b * gP b) * rhoLoc d * (X1 / (d : ℝ)) / (Real.log (X1 / (d : ℝ))) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : (4 + 1 : ℝ) * KcSatheShift.Sb b * rhoLoc (P ^ h * d) ≤
          5 * KcSatheShift.Sb b * gP b * rhoLoc d := by
        have h2 := mul_le_mul_of_nonneg_left hrho_le (show 0 ≤ 5 * KcSatheShift.Sb b by positivity)
        linarith only [h2]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    exact hsv.trans hcoef_le
  have hKsv_nn : 0 ≤ 5 * KcSatheShift.Sb b * gP b := by
    have := Sb_nonneg b; positivity
  have hpair_pos := pairCard_le_ysumB hb heven (Or.inl rfl) hX1_gt1 h i hKsv_nn
    (hsieve 1 (Or.inl rfl)) hlogpos
  have hpair_neg := pairCard_le_ysumB hb heven (Or.inr rfl) hX1_gt1 h i hKsv_nn
    (hsieve (-1) (Or.inr rfl)) hlogpos
  have hcnt_le : (sliceCount b h i x : ℝ) ≤
      2 * ((5 * KcSatheShift.Sb b * gP b) / (Real.log X1) ^ 2 * X1 * ysumB b' X1 i) +
      2 * X1 ^ (1 - 1 / ((i : ℝ) + 1)) := by
    have hnat := Nat.cast_le (α := ℝ).mpr (sliceCount_le_sum_pairs hb h i x)
    dsimp only at hnat hpair_pos hpair_neg
    rw [Nat.cast_add] at hnat
    have hsum_le : (sliceCount b h i x : ℝ) ≤
        (5 * KcSatheShift.Sb b * gP b / Real.log X1 ^ 2 * X1 * ysumB (bShift b) X1 i +
          X1 ^ (1 - 1 / ((i : ℝ) + 1))) +
        (5 * KcSatheShift.Sb b * gP b / Real.log X1 ^ 2 * X1 * ysumB (bShift b) X1 i +
          X1 ^ (1 - 1 / ((i : ℝ) + 1))) :=
      hnat.trans (add_le_add hpair_pos hpair_neg)
    change (sliceCount b h i x : ℝ) ≤
      2 * ((5 * KcSatheShift.Sb b * gP b) / (Real.log X1) ^ 2 * X1 * ysumB (bShift b) X1 i) +
      2 * X1 ^ (1 - 1 / ((i : ℝ) + 1))
    linarith only [hsum_le]
  have hysum_le_WT : ysumB b' X1 i ≤ (4 * K3 + 4 * K4) * (L2 ^ i / (Nat.factorial i : ℝ)) :=
    hWTMS x (by omega) hx_wt hx_ms b' hb'_ne hb'_ev (by exact_mod_cast hxb') hdiv_b'
      hm'_pos (by linarith only [hL12_ge4]) i hi_le_Rm' X1 hX1_lo hX1_hi
  have hmain_sieve :
      2 * ((5 * KcSatheShift.Sb b * gP b) / (Real.log X1) ^ 2 * X1 * ysumB b' X1 i) ≤
      (320 * KcSatheShift.Sb b * gP b * (K3 + K4)) * (x : ℝ) * L2 ^ i /
        ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) := by
    have hinv_L1 : 1 / (Real.log X1) ^ 2 ≤ 4 / L ^ 2 := by
      have h1 : L ^ 2 / 4 ≤ (Real.log X1) ^ 2 := by
        have := pow_le_pow_left₀ (by linarith only [hLpos]) hL1_ge 2
        linarith only [this]
      rw [div_le_div_iff₀ (sq_pos_of_pos hL1_pos) (sq_pos_of_pos hLpos)]
      linarith only [h1]
    have hys_nn : 0 ≤ ysumB b' X1 i := by
      unfold ysumB
      refine Finset.sum_nonneg fun d _ => ?_
      split_ifs
      · exact div_nonneg (mul_nonneg (rhoLoc_nonneg d) (sq_nonneg _)) (Nat.cast_nonneg d)
      · exact div_nonneg (mul_nonneg le_rfl (sq_nonneg _)) (Nat.cast_nonneg d)
      · exact le_rfl
    have h1 : 2 * ((5 * KcSatheShift.Sb b * gP b) / (Real.log X1) ^ 2 * X1 * ysumB b' X1 i) =
        (10 * KcSatheShift.Sb b * gP b) * (1 / (Real.log X1) ^ 2) * X1 * ysumB b' X1 i := by ring
    rw [h1]
    have hfac1 : (10 * KcSatheShift.Sb b * gP b) * (1 / (Real.log X1) ^ 2) ≤
        (10 * KcSatheShift.Sb b * gP b) * (4 / L ^ 2) :=
      mul_le_mul_of_nonneg_left hinv_L1 (by have := Sb_nonneg b; positivity)
    have hfac2 : (10 * KcSatheShift.Sb b * gP b) * (1 / (Real.log X1) ^ 2) * X1 ≤
        (10 * KcSatheShift.Sb b * gP b) * (4 / L ^ 2) * (2 * (x : ℝ) / (P : ℝ) ^ h) :=
      mul_le_mul hfac1 hX1_le_2x hX1_pos.le (by have := Sb_nonneg b; positivity)
    have hfac3 := mul_le_mul hfac2 hysum_le_WT hys_nn (by have := Sb_nonneg b; positivity)
    refine hfac3.trans_eq ?_
    ring
  have hbad_absorb :
      2 * X1 ^ (1 - 1 / ((i : ℝ) + 1)) ≤
      (x : ℝ) * L2 ^ i / ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) :=
    bad_absorb_bound hxpos hP_pr hX1_pos hX1_le2x_plain hLpos hL2_def hL2_ge2 hL1_ge
      hB_def hB_ge4 hC0_L hC0_ge_16B3 hh_le hi_le
  have hcombine :
      (320 * KcSatheShift.Sb b * gP b * (K3 + K4)) * (x : ℝ) * L2 ^ i /
        ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) +
      (x : ℝ) * L2 ^ i / ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) =
      K0 * (x : ℝ) * L2 ^ i / ((P : ℝ) ^ h * (Nat.factorial i : ℝ) * L ^ 2) := by
    dsimp only [K0]; ring
  linarith only [hcnt_le, hmain_sieve, hbad_absorb, hcombine]

end

end SliceSieveTailAux

/-- Main exported uniform slice sieve upper bound for `KcOmegaBeyondPbClt`. -/
theorem sliceTail_proof : SliceTailStmt :=
  SliceSieveTailAux.sliceTail_core

end KcBeyondPbClt
