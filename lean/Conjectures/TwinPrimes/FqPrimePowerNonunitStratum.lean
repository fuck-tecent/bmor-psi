import Mathlib

/-!
# Wave 147-B: mixed reducible prime-power and quadratic prime-power coset laws

Author: nap <249539153+CappuChira@users.noreply.github.com>

This file proves, with zero placeholders and only the standard axioms
`propext`, `Classical.choice`, `Quot.sound`, the six new `twin-primes` tasks of
`out/wave147b_pack.json`:

1. `L-twin-primes-fq-mixed-square-support-coset`
2. `L-twin-primes-fq-mixed-dilation-reduction`
3. `L-twin-primes-fq-mixed-t2-t1-coset-law`
4. `L-twin-primes-fq-prime-power-nonunit-stratum`
5. `L-twin-primes-f2t-quadratic-prime-power-nonunit-law`
6. `L-twin-primes-f2t-lambda-mu-prime-power-dichotomy`
-/

namespace Wave147B

open Polynomial
open Classical

section Basics

variable {F : Type*} [Field F]

/-- Monic polynomials of degree `n` over `F`, written from their coefficient vector. -/
noncomputable def polyOf (n : ℕ) (c : Fin n → F) : Polynomial F :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

theorem polyOf_coeff_lt (n : ℕ) (c : Fin n → F) (i : Fin n) :
    (polyOf n c).coeff (i : ℕ) = c i := by
  rw [polyOf, coeff_add, coeff_X_pow, if_neg (ne_of_lt (Fin.is_lt i)), zero_add,
    finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
  · intro j _ hji
    rw [coeff_C_mul, coeff_X_pow, if_neg (Fin.val_ne_of_ne hji.symm), mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem tail_natDegree_le (n : ℕ) (c : Fin n → F) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree ≤ n - 1 := by
  refine natDegree_sum_le_of_forall_le Finset.univ (fun i : Fin n => C (c i) * X ^ (i : ℕ))
    (n := n - 1) fun i _ => ?_
  exact le_trans (natDegree_C_mul_X_pow_le (c i) (i : ℕ)) (Nat.le_sub_one_of_lt (Fin.is_lt i))

theorem tail_natDegree_lt (n : ℕ) (hn : 0 < n) (c : Fin n → F) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree < n := by
  have h := tail_natDegree_le n c
  omega

theorem polyOf_monic (n : ℕ) (c : Fin n → F) : (polyOf n c).Monic := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [polyOf]
  · refine monic_X_pow_add ?_
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    exact WithBot.coe_lt_coe.mpr (tail_natDegree_lt n hn c)

theorem polyOf_natDegree (n : ℕ) (c : Fin n → F) : (polyOf n c).natDegree = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [polyOf]
  · have hlt : (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).natDegree <
        (X ^ n : Polynomial F).natDegree := by
      rw [natDegree_X_pow]; exact tail_natDegree_lt n hn c
    rw [polyOf]
    exact (natDegree_add_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow n)

theorem polyOf_ne_zero (n : ℕ) (c : Fin n → F) : polyOf n c ≠ 0 :=
  (polyOf_monic n c).ne_zero

theorem polyOf_injective (n : ℕ) : Function.Injective (polyOf (F := F) n) := by
  intro c₁ c₂ h
  ext i
  have := congr_arg (fun p : Polynomial F => p.coeff (i : ℕ)) h
  simpa [polyOf_coeff_lt] using this

theorem polyOf_of_monic (n : ℕ) {p : Polynomial F} (hp : p.Monic) (hdeg : p.natDegree = n) :
    polyOf n (fun i => p.coeff (i : ℕ)) = p := by
  ext k
  rw [polyOf, coeff_add, coeff_X_pow, finsetSum_coeff]
  by_cases hk : k < n
  · rw [if_neg (ne_of_lt hk), zero_add, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · rw [coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one]
    · intro j _ hjk
      rw [coeff_C_mul, coeff_X_pow, if_neg (Fin.val_ne_of_ne hjk.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin n)) h
  · by_cases hkn : k = n
    · subst hkn
      have hsum : (∑ i : Fin k, (C (p.coeff (i : ℕ)) * X ^ (i : ℕ)).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt (Fin.is_lt i)), mul_zero]
      rw [hsum, if_pos rfl, add_zero, ← hdeg]
      exact hp.leadingCoeff.symm
    · have hgt : n < k := lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hkn)
      have hsum : (∑ i : Fin n, (C (p.coeff (i : ℕ)) * X ^ (i : ℕ)).coeff k) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [coeff_C_mul, coeff_X_pow, if_neg (ne_of_gt (lt_trans (Fin.is_lt i) hgt)), mul_zero]
      rw [if_neg hkn, hsum, add_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem polyOf_eval_zero (n : ℕ) (hn : 1 ≤ n) (c : Fin n → F) :
    (polyOf n c).eval 0 = c ⟨0, hn⟩ := by
  rw [polyOf, eval_add, eval_pow, eval_X, zero_pow (by omega), zero_add]
  have hsum : eval 0 (∑ i : Fin n, C (c i) * X ^ (i : ℕ))
      = ∑ i : Fin n, eval 0 (C (c i) * X ^ (i : ℕ)) := map_sum (evalRingHom 0) _ _
  rw [hsum, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro i _ hi0
    rw [eval_mul, eval_C, eval_pow, eval_X,
      zero_pow (Fin.val_ne_of_ne hi0), mul_zero]
  · intro h; exact absurd (Finset.mem_univ (⟨0, hn⟩ : Fin n)) h

end Basics

section MonicDeg

variable {F : Type*} [Field F] [Fintype F]

/-- The `Finset` of monic polynomials of degree `n`. -/
noncomputable def MD (n : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (polyOf n)

theorem mem_MD {n : ℕ} {p : Polynomial F} : p ∈ MD n ↔ p.Monic ∧ p.natDegree = n := by
  simp only [MD, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨polyOf_monic n c, polyOf_natDegree n c⟩
  · rintro ⟨hm, hd⟩
    exact ⟨fun i => p.coeff (i : ℕ), polyOf_of_monic n hm hd⟩

theorem MD_zero : MD (F := F) 0 = {1} := by
  ext p
  simp only [mem_MD, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    exact Polynomial.eq_one_of_monic_natDegree_zero hm hd
  · rintro rfl; simp [Polynomial.monic_one, Polynomial.natDegree_one]

theorem card_MD (n : ℕ) : (MD (F := F) n).card = (Fintype.card F) ^ n := by
  rw [MD, Finset.card_image_of_injective _ (polyOf_injective n), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-- Monic polynomials of degree `≤ n`. -/
noncomputable def MDle (n : ℕ) : Finset (Polynomial F) :=
  (Finset.range (n + 1)).biUnion MD

theorem mem_MDle {n : ℕ} {p : Polynomial F} : p ∈ MDle n ↔ p.Monic ∧ p.natDegree ≤ n := by
  simp only [MDle, Finset.mem_biUnion, Finset.mem_range, mem_MD]
  constructor
  · rintro ⟨k, hk, hm, hd⟩; exact ⟨hm, by omega⟩
  · rintro ⟨hm, hd⟩; exact ⟨p.natDegree, Nat.lt_succ_of_le hd, hm, rfl⟩

theorem MDle_mono {m n : ℕ} (h : m ≤ n) : MDle (F := F) m ⊆ MDle n := by
  intro p hp
  rw [mem_MDle] at hp ⊢
  exact ⟨hp.1, le_trans hp.2 h⟩

theorem sum_MDle (n : ℕ) (g : Polynomial F → ℤ) :
    (∑ d ∈ MDle n, g d) = ∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD k, g d := by
  refine Finset.sum_biUnion ?_
  intro i _ j _ hij
  change Disjoint (MD i) (MD j)
  rw [Finset.disjoint_left]
  intro d hdi hdj
  rw [mem_MD] at hdi hdj
  exact hij (hdi.2.symm.trans hdj.2)

theorem MDle_zero : MDle (F := F) 0 = {1} := by
  simp [MDle, MD_zero]

end MonicDeg

section Moebius

variable {F : Type*} [Field F] [Fintype F]

/-- The Möbius function of the polynomial UFD `F[X]`. -/
private noncomputable def moeb (p : Polynomial F) : ℤ :=
  @UniqueFactorizationMonoid.moebius (Polynomial F) _ _ p

theorem moeb_one : moeb (F := F) 1 = 1 :=
  UniqueFactorizationMonoid.moebius_one

theorem moeb_mul_irreducible {P d : Polynomial F} (hP : Irreducible P) :
    moeb (P * d) = if P ∣ d then 0 else - moeb d := by
  split_ifs with h
  · obtain ⟨e, rfl⟩ := h
    have hsq : ¬ Squarefree (P * (P * e)) := fun hsf => hP.not_isUnit (hsf P ⟨e, by ring⟩)
    exact UniqueFactorizationMonoid.moebius_of_not_squarefree hsq
  · have hrel : IsRelPrime P d := hP.isRelPrime_iff_not_dvd.mpr h
    simp only [moeb]
    rw [hrel.moebius_mul, hP.moebius_eq]
    ring

/-- A monic polynomial of positive degree has a monic irreducible factor. -/
theorem exists_monic_irreducible_dvd {p : Polynomial F} (hp : p.Monic) (hdeg : 0 < p.natDegree) :
    ∃ P : Polynomial F, P.Monic ∧ Irreducible P ∧ P ∣ p := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hnu : ¬ IsUnit p := by
    intro hu
    have h1 : p = 1 := hp.isUnit_iff.mp hu
    rw [h1, Polynomial.natDegree_one] at hdeg
    omega
  obtain ⟨q, hq_mem⟩ := UniqueFactorizationMonoid.exists_mem_factors hp0 hnu
  have hqi : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
  have hqd : q ∣ p := UniqueFactorizationMonoid.dvd_of_mem_factors hq_mem
  have hq0 : q ≠ 0 := hqi.ne_zero
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hu : IsUnit (C q.leadingCoeff) := IsUnit.map C (IsUnit.mk0 q.leadingCoeff hlc)
  have hassoc : Associated (q * C q.leadingCoeff⁻¹) q := by
    refine ⟨hu.unit, ?_⟩
    have hspec : (hu.unit : Polynomial F) = C q.leadingCoeff := hu.unit_spec
    rw [hspec]
    calc q * C q.leadingCoeff⁻¹ * C q.leadingCoeff
        = q * (C q.leadingCoeff⁻¹ * C q.leadingCoeff) := by ring
      _ = q * C (q.leadingCoeff⁻¹ * q.leadingCoeff) := by rw [← C_mul]
      _ = q * 1 := by rw [inv_mul_cancel₀ hlc, C_1]
      _ = q := mul_one q
  refine ⟨q * C q.leadingCoeff⁻¹, monic_mul_leadingCoeff_inv hq0, hassoc.symm.irreducible hqi, ?_⟩
  exact dvd_trans hassoc.dvd hqd

theorem monic_irreducible_natDegree_pos {P : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic) :
    1 ≤ P.natDegree := by
  by_contra h
  have h0 : P.natDegree = 0 := by omega
  have h1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm h0
  exact hPi.not_isUnit (h1 ▸ isUnit_one)

/-- Reindexing the monic multiples of `P` of degree `≤ m + deg P` by their cofactor. -/
theorem sum_filter_dvd_eq {m n : ℕ} {P : Polynomial F} (hn : n = m + P.natDegree)
    (hPm : P.Monic) (hP0 : P ≠ 0) (g : Polynomial F → ℤ) :
    (∑ d ∈ (MDle n).filter (fun d => P ∣ d), g d) = ∑ e ∈ MDle m, g (P * e) := by
  refine (Finset.sum_bij (fun e _ => P * e) ?_ ?_ ?_ ?_).symm
  · intro e he
    rw [mem_MDle] at he
    rw [Finset.mem_filter, mem_MDle]
    obtain ⟨hem, hed⟩ := he
    refine ⟨⟨hPm.mul hem, ?_⟩, ⟨e, rfl⟩⟩
    rw [natDegree_mul hP0 hem.ne_zero]
    omega
  · intro e₁ _ e₂ _ h
    exact mul_left_cancel₀ hP0 h
  · intro d hd
    rw [Finset.mem_filter, mem_MDle] at hd
    obtain ⟨⟨hdm, hdd⟩, hPd⟩ := hd
    obtain ⟨e, rfl⟩ := hPd
    have hem : e.Monic := hPm.of_mul_monic_left hdm
    refine ⟨e, ?_, rfl⟩
    rw [mem_MDle]
    refine ⟨hem, ?_⟩
    have hnd := natDegree_mul hP0 hem.ne_zero
    omega
  · intro e _; rfl

/-- **Peeling step**: for a monic irreducible `P` and monic `G`,
`∑_{d monic, deg d ≤ deg G + deg P, d | P·G} μ(d) = 0`. -/
theorem sum_moebius_peel {P G : Polynomial F} (hP : Irreducible P) (hPm : P.Monic)
    (hG : G.Monic) :
    (∑ d ∈ MDle (G.natDegree + P.natDegree), if d ∣ P * G then moeb d else 0) = 0 := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hPpos : 1 ≤ P.natDegree := monic_irreducible_natDegree_pos hP hPm
  set m := G.natDegree
  set n := m + P.natDegree
  set f : Polynomial F → ℤ := fun d => if d ∣ P * G then moeb d else 0
  -- split the sum according to `P ∣ d`
  have hsplit := (Finset.sum_filter_add_sum_filter_not (MDle n) f (p := fun d => P ∣ d)).symm
  rw [hsplit]
  -- part A: `d` divisible by `P`
  have hA : (∑ d ∈ (MDle n).filter (fun d => P ∣ d), f d)
      = -(∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0) := by
    rw [sum_filter_dvd_eq (m := m) (n := n) rfl hPm hP0 f]
    have hrew : (∑ e ∈ MDle m, f (P * e))
        = ∑ e ∈ MDle m, (if P ∣ e then (0 : ℤ) else if e ∣ G then - moeb e else 0) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have hcancel : P * e ∣ P * G ↔ e ∣ G := mul_dvd_mul_iff_left hP0
      simp only [f, hcancel, moeb_mul_irreducible hP]
      split_ifs <;> simp
    rw [hrew]
    have hpart : (∑ e ∈ MDle m, (if P ∣ e then (0 : ℤ) else if e ∣ G then - moeb e else 0))
        = -(∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0) := by
      rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : P ∣ e <;> by_cases h2 : e ∣ G <;> simp [h1, h2]
    exact hpart
  -- part B: `d` not divisible by `P`
  have hB : (∑ d ∈ (MDle n).filter (fun d => ¬ P ∣ d), f d)
      = ∑ e ∈ (MDle m).filter (fun e => ¬ P ∣ e), if e ∣ G then moeb e else 0 := by
    have hsub : (MDle m).filter (fun d => ¬ P ∣ d) ⊆ (MDle n).filter (fun d => ¬ P ∣ d) :=
      Finset.filter_subset_filter _ (MDle_mono (by omega))
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hnd : ¬ P ∣ d := (Finset.mem_filter.mp hd).2
      have hiff : d ∣ P * G ↔ d ∣ G := by
        constructor
        · intro hdvd
          have hrel : IsRelPrime d P := (hP.isRelPrime_iff_not_dvd.mpr hnd).symm
          exact hrel.dvd_of_dvd_mul_left hdvd
        · exact fun h => dvd_mul_of_dvd_right h P
      simp only [f, hiff]
    · intro d hd hnot
      rw [Finset.mem_filter] at hd hnot
      obtain ⟨hdmem, hnd⟩ := hd
      have hdnot : d ∉ MDle m := fun h => hnot ⟨h, hnd⟩
      rw [mem_MDle] at hdmem hdnot
      have hG0 : G ≠ 0 := hG.ne_zero
      have hdvd : ¬ d ∣ P * G := by
        intro hdvd
        have hrel : IsRelPrime d P := (hP.isRelPrime_iff_not_dvd.mpr hnd).symm
        have hdG : d ∣ G := hrel.dvd_of_dvd_mul_left hdvd
        have hle : d.natDegree ≤ m := natDegree_le_of_dvd hdG hG0
        have hgt : ¬ d.natDegree ≤ m := fun h => hdnot ⟨hdmem.1, h⟩
        omega
      simp [f, hdvd]
  rw [hA, hB]
  ring

/-- **Divisor identity**: for monic `p`, `∑_{d monic, d | p} μ(d) = [p = 1]`. -/
theorem sum_moebius_divisors {p : Polynomial F} (hp : p.Monic) :
    (∑ d ∈ MDle p.natDegree, if d ∣ p then moeb d else 0) = if p = 1 then 1 else 0 := by
  by_cases hp1 : p = 1
  · subst hp1
    rw [Polynomial.natDegree_one, MDle_zero, Finset.sum_singleton, if_pos dvd_rfl,
      moeb_one, if_pos rfl]
  · rw [if_neg hp1]
    have hp0 : p ≠ 0 := hp.ne_zero
    have hdeg : 0 < p.natDegree := by
      by_contra h
      have h0 : p.natDegree = 0 := by omega
      exact hp1 (Polynomial.eq_one_of_monic_natDegree_zero hp h0)
    obtain ⟨P, hPm, hPi, hPd⟩ := exists_monic_irreducible_dvd hp hdeg
    obtain ⟨G, rfl⟩ := hPd
    have hG : G.Monic := hPm.of_mul_monic_left hp
    rw [natDegree_mul hPi.ne_zero hG.ne_zero, add_comm]
    exact sum_moebius_peel hPi hPm hG

/-- The main double-counting identity: for every predicate `Q` on monic polynomials and
every `n ≥ 1`,
`0 = ∑_{k ≤ n} ∑_{d ∈ MD k} μ(d) · #{G ∈ MD (n-k) : Q(d·G)}`. -/
theorem sum_moebius_main (n : ℕ) (hn : 1 ≤ n) (Q : Polynomial F → Prop) :
    (∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD k, moeb d *
      (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0)) = 0 := by
  have hkey : (∑ F ∈ MD n, (if Q F then (1 : ℤ) else 0) *
      (∑ d ∈ MDle n, if d ∣ F then moeb d else 0)) = 0 := by
    refine Finset.sum_eq_zero fun F hF => ?_
    rw [mem_MD] at hF
    have hF1 : F ≠ 1 := by
      intro h1
      rw [h1, Polynomial.natDegree_one] at hF
      omega
    rw [← hF.2, sum_moebius_divisors hF.1, if_neg hF1, mul_zero]
  have hswap : (∑ F ∈ MD n, (if Q F then (1 : ℤ) else 0) *
      (∑ d ∈ MDle n, if d ∣ F then moeb d else 0))
      = ∑ d ∈ MDle n, moeb d * (∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun F _ => ?_
    by_cases h1 : Q F <;> by_cases h2 : d ∣ F <;> simp [h1, h2]
  rw [sum_MDle] at hswap
  -- reindex the inner sum by `G ↦ d·G`
  have hinner : ∀ k ∈ Finset.range (n + 1), ∀ d ∈ MD k,
      (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0)
        = ∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0 := by
    intro k hk d hd
    rw [mem_MD] at hd
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfilter : (∑ F ∈ MD n, if d ∣ F then (if Q F then (1 : ℤ) else 0) else 0)
        = ∑ F ∈ (MD n).filter (fun F => d ∣ F), (if Q F then (1 : ℤ) else 0) :=
      (Finset.sum_filter (fun F : Polynomial F => d ∣ F)
        (fun F => if Q F then (1 : ℤ) else 0)).symm
    rw [hfilter]
    refine Finset.sum_bij (fun G _ => d * G) ?_ ?_ ?_ ?_
    · intro G hG
      rw [mem_MD] at hG
      rw [Finset.mem_filter, mem_MD]
      refine ⟨⟨hd.1.mul hG.1, ?_⟩, ⟨G, rfl⟩⟩
      rw [natDegree_mul hd.1.ne_zero hG.1.ne_zero, hd.2, hG.2]
      omega
    · intro G₁ _ G₂ _ h
      exact mul_left_cancel₀ hd.1.ne_zero h
    · intro F hF
      obtain ⟨hFm, hFd⟩ := Finset.mem_filter.mp hF
      rw [mem_MD] at hFm
      obtain ⟨G, rfl⟩ := hFd
      have hGm : G.Monic := hd.1.of_mul_monic_left hFm.1
      refine ⟨G, ?_, rfl⟩
      rw [mem_MD]
      refine ⟨hGm, ?_⟩
      have hnd := natDegree_mul hd.1.ne_zero hGm.ne_zero
      rw [hd.2, hFm.2] at hnd
      omega
    · intro G _; rfl
  have hgoal : (∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD k, moeb d *
      (∑ G ∈ MD (n - k), if Q (d * G) then (1 : ℤ) else 0))
      = ∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD k, moeb d *
      (∑ F ∈ MD n, if d ∣ F then (if Q F then 1 else 0) else 0) := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun d hd => ?_
    rw [hinner k hk d hd]
  rw [hgoal, ← hswap, hkey]

end Moebius

section Cosets

variable {F : Type*} [Field F] [Fintype F]

/-- The Möbius sum over the constant-term coset `a` in degree `n`. -/
noncomputable def cosetSum (n : ℕ) (a : F) : ℤ :=
  ∑ d ∈ MD (F := F) n, if d.eval 0 = a then moeb d else 0

/-- The Möbius sum over all monic polynomials of degree `n` with nonzero constant term. -/
noncomputable def nonZeroSum (n : ℕ) : ℤ :=
  ∑ d ∈ MD (F := F) n, if d.eval 0 = 0 then 0 else moeb d

/-- The Möbius sum over all monic polynomials of degree `n`. -/
noncomputable def totalSum (n : ℕ) : ℤ :=
  ∑ d ∈ MD (F := F) n, moeb d

/-- The number of monic degree-`m` polynomials with constant term `b`. -/
theorem sum_MD_eval (m : ℕ) (b : F) :
    (∑ G ∈ MD m, if G.eval 0 = b then (1 : ℤ) else 0)
      = if m = 0 then (if b = 1 then (1 : ℤ) else 0) else (Fintype.card F : ℤ) ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [MD_zero, Finset.sum_singleton, eval_one, if_pos rfl]
    by_cases hb : (1 : F) = b
    · rw [if_pos hb, if_pos hb.symm]
    · rw [if_neg hb, if_neg (Ne.symm hb)]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [if_neg (Nat.succ_ne_zero t)]
    have himg : (∑ G ∈ MD (t + 1), if G.eval 0 = b then (1 : ℤ) else 0)
        = ∑ c : Fin (t + 1) → F, if (polyOf (t + 1) c).eval 0 = b then (1 : ℤ) else 0 := by
      rw [MD, Finset.sum_image (fun _ _ _ _ h => polyOf_injective (t + 1) h)]
    rw [himg]
    have hev : (∑ c : Fin (t + 1) → F, if (polyOf (t + 1) c).eval 0 = b then (1 : ℤ) else 0)
        = ∑ c : Fin (t + 1) → F, if c 0 = b then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hzero : c ⟨0, Nat.succ_pos t⟩ = c 0 := by congr 1
      rw [polyOf_eval_zero (t + 1) (Nat.succ_pos t) c, hzero]
    rw [hev, ← Finset.sum_filter]
    have hcard : (∑ _c ∈ Finset.univ.filter (fun c : Fin (t + 1) → F => c 0 = b), (1 : ℤ))
        = ((Fintype.card F : ℤ) ^ t) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hbi : (Finset.univ.filter (fun c : Fin (t + 1) → F => c 0 = b)).card
          = (Finset.univ : Finset (Fin t → F)).card := by
        refine Finset.card_bij (fun c _ => Fin.tail c) ?_ ?_ ?_
        · intro c _; exact Finset.mem_univ _
        · intro c₁ hc₁ c₂ hc₂ h
          have h1 : c₁ 0 = b := (Finset.mem_filter.mp hc₁).2
          have h2 : c₂ 0 = b := (Finset.mem_filter.mp hc₂).2
          have h3 : c₁ = Fin.cons b (Fin.tail c₁) := by
            have h0 := Fin.cons_self_tail c₁
            rw [h1] at h0
            exact h0.symm
          have h4 : c₂ = Fin.cons b (Fin.tail c₂) := by
            have h0 := Fin.cons_self_tail c₂
            rw [h2] at h0
            exact h0.symm
          rw [h3, h4, h]
        · intro c' _
          refine ⟨Fin.cons b c', ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simp⟩
          · ext i; simp
      rw [hbi, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      push_cast
      rfl
    exact hcard

/-- The number of monic degree-`m` polynomials `G` with `(d·G)(0) = a`, for `a ≠ 0`. -/
theorem sum_MD_eval_mul (m : ℕ) (d : Polynomial F) (a : F) (ha : a ≠ 0) :
    (∑ G ∈ MD m, if (d * G).eval 0 = a then (1 : ℤ) else 0)
      = if m = 0 then (if d.eval 0 = a then 1 else 0)
        else if d.eval 0 = 0 then 0 else (Fintype.card F : ℤ) ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [MD_zero, Finset.sum_singleton, mul_one, if_pos rfl]
  · rw [if_neg (by omega)]
    by_cases hd0 : d.eval 0 = 0
    · rw [if_pos hd0]
      refine Finset.sum_eq_zero fun G _ => ?_
      rw [eval_mul, hd0, zero_mul, if_neg (Ne.symm ha)]
    · rw [if_neg hd0]
      have hcongr : (∑ G ∈ MD m, if (d * G).eval 0 = a then (1 : ℤ) else 0)
          = ∑ G ∈ MD m, if G.eval 0 = a / d.eval 0 then (1 : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [eval_mul]
        have hiff : d.eval 0 * G.eval 0 = a ↔ G.eval 0 = a / d.eval 0 := by
          constructor
          · intro h
            rw [eq_div_iff hd0, mul_comm]
            exact h
          · intro h
            rw [h, mul_div_cancel₀ _ hd0]
        rw [hiff]
      rw [hcongr, sum_MD_eval m (a / d.eval 0), if_neg (by omega)]

/-- The recursion for the constant-term coset sums. -/
theorem cosetSum_recursion (n : ℕ) (hn : 1 ≤ n) (a : F) (ha : a ≠ 0) :
    cosetSum n a + ∑ k ∈ Finset.range n, (Fintype.card F : ℤ) ^ (n - 1 - k) * nonZeroSum (F := F) k = 0 := by
  have hmain := sum_moebius_main n hn (fun F => F.eval 0 = a)
  have hinner : ∀ k ∈ Finset.range n, ∀ d ∈ MD (F := F) k,
      moeb d * (∑ G ∈ MD (n - k), if (d * G).eval 0 = a then (1 : ℤ) else 0)
        = (Fintype.card F : ℤ) ^ (n - 1 - k) * (if d.eval 0 = 0 then 0 else moeb d) := by
    intro k hk d _
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hpos : n - k ≠ 0 := by omega
    rw [sum_MD_eval_mul (n - k) d a ha, if_neg hpos]
    by_cases hd0 : d.eval 0 = 0
    · rw [if_pos hd0, if_pos hd0, mul_zero, mul_zero]
    · rw [if_neg hd0, if_neg hd0, mul_comm]
      have hexp : n - k - 1 = n - 1 - k := by omega
      rw [hexp]
  have hlast : (∑ d ∈ MD (F := F) n, moeb d *
      (∑ G ∈ MD (n - n), if (d * G).eval 0 = a then (1 : ℤ) else 0)) = cosetSum n a := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.sub_self, sum_MD_eval_mul 0 d a ha, if_pos rfl]
    by_cases h : d.eval 0 = a
    · rw [if_pos h, if_pos h, mul_one]
    · rw [if_neg h, if_neg h, mul_zero]
  have hsum : (∑ k ∈ Finset.range n, ∑ d ∈ MD k, moeb d *
      (∑ G ∈ MD (n - k), if (d * G).eval 0 = a then (1 : ℤ) else 0))
      = ∑ k ∈ Finset.range n, (Fintype.card F : ℤ) ^ (n - 1 - k) * nonZeroSum (F := F) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [nonZeroSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => hinner k hk d hd
  rw [Finset.sum_range_succ] at hmain
  rw [hlast, hsum] at hmain
  rw [add_comm]
  exact hmain

theorem nonZeroSum_eq_sum_coset (k : ℕ) :
    nonZeroSum (F := F) k = ∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0), cosetSum k b := by
  have hsplit : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0), cosetSum k b)
      = ∑ b : F, ∑ d ∈ MD (F := F) k,
          (if b ≠ 0 then (if d.eval 0 = b then moeb d else 0) else 0) := by
    unfold cosetSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · rfl
    · simp
  unfold nonZeroSum
  rw [hsplit, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h0 : d.eval 0 = 0
  · rw [if_pos h0]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = 0
    · rw [hb, if_neg (not_not.mpr rfl)]
    · rw [if_pos hb, if_neg (by rw [h0]; exact Ne.symm hb)]
  · rw [if_neg h0]
    rw [Finset.sum_eq_single (d.eval 0)]
    · rw [if_pos h0, if_pos rfl]
    · intro b _ hb
      rw [if_neg (Ne.symm hb)]
      split_ifs <;> rfl
    · intro h; exact absurd (Finset.mem_univ _) h

theorem nonZeroSum_zero : nonZeroSum (F := F) 0 = 1 := by
  unfold nonZeroSum
  rw [MD_zero, Finset.sum_singleton, eval_one, if_neg one_ne_zero]
  exact moeb_one

theorem nonZeroSum_of_coset (k : ℕ) (ih : ∀ b : F, b ≠ 0 → cosetSum k b = -1) :
    nonZeroSum (F := F) k = -((Fintype.card F : ℤ) - 1) := by
  rw [nonZeroSum_eq_sum_coset]
  have h1 : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0), cosetSum k b)
      = ∑ _b ∈ Finset.univ.filter (fun b : F => b ≠ 0), (-1 : ℤ) := by
    refine Finset.sum_congr rfl fun b hb => ih b (Finset.mem_filter.mp hb).2
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun b : F => b ≠ 0)).card = Fintype.card F - 1 := by
    have h2 : (Finset.univ.filter (fun b : F => b ≠ 0)) = Finset.univ.erase 0 := by
      ext b; simp
    rw [h2, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  rw [hcard, Nat.cast_sub (Fintype.card_pos)]
  ring

/-- **Theorem B**: the constant-term coset sums are `-1` for every nonzero constant term. -/
theorem cosetSum_eq_neg_one : ∀ (n : ℕ), 1 ≤ n → ∀ (a : F), a ≠ 0 → cosetSum n a = -1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn a ha
    have hrec := cosetSum_recursion n hn a ha
    set q : ℤ := (Fintype.card F : ℤ)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hsplit : (∑ k ∈ Finset.range (m + 1), q ^ (m + 1 - 1 - k) * nonZeroSum (F := F) k)
        = q ^ m + ∑ j ∈ Finset.range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1) := by
      rw [Finset.sum_range_succ']
      have h0 : q ^ (m + 1 - 1 - 0) * nonZeroSum (F := F) 0 = q ^ m := by
        rw [Nat.sub_zero, Nat.add_sub_cancel, nonZeroSum_zero, mul_one]
      rw [h0, add_comm, add_right_inj]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : m + 1 - 1 - (j + 1) = m - 1 - j := by omega
      rw [hexp]
    have hrest : (∑ j ∈ Finset.range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1))
        = -(q - 1) * ∑ j ∈ Finset.range m, q ^ j := by
      have h1 : (∑ j ∈ Finset.range m, q ^ (m - 1 - j) * nonZeroSum (F := F) (j + 1))
          = ∑ j ∈ Finset.range m, q ^ (m - 1 - j) * (-(q - 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hnz : nonZeroSum (F := F) (j + 1) = -(q - 1) :=
          nonZeroSum_of_coset (j + 1) (fun b hb => ih (j + 1) (by omega) (by omega) b hb)
        rw [hnz]
      rw [h1]
      have h2 : (∑ j ∈ Finset.range m, q ^ (m - 1 - j) * (-(q - 1)))
          = (-(q - 1)) * ∑ j ∈ Finset.range m, q ^ (m - 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h2, Finset.sum_range_reflect (fun j => q ^ j) m]
    rw [hsplit, hrest] at hrec
    have hg : (∑ j ∈ Finset.range m, q ^ j) * (1 - q) = 1 - q ^ m := geom_sum_mul_neg q m
    linear_combination hrec - hg

theorem totalSum_recursion (n : ℕ) (hn : 1 ≤ n) :
    totalSum (F := F) n + ∑ k ∈ Finset.range n, totalSum (F := F) k * (Fintype.card F : ℤ) ^ (n - k) = 0 := by
  have hmain := sum_moebius_main (F := F) n hn (fun G : Polynomial F => G.eval 0 = G.eval 0)
  have hinner : ∀ k ∈ Finset.range (n + 1), ∀ d ∈ MD (F := F) k,
      moeb d * (∑ G ∈ MD (F := F) (n - k),
        if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0)
        = moeb d * (Fintype.card F : ℤ) ^ (n - k) := by
    intro k _ d _
    have h1 : (∑ G ∈ MD (F := F) (n - k),
        if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0)
        = (MD (F := F) (n - k)).card := by
      simp
    rw [h1, card_MD]
    push_cast
    rfl
  have hsum : (∑ k ∈ Finset.range (n + 1), ∑ d ∈ MD (F := F) k, moeb d *
      (∑ G ∈ MD (F := F) (n - k),
        if (d * G).eval 0 = (d * G).eval 0 then (1 : ℤ) else 0))
      = ∑ k ∈ Finset.range (n + 1), totalSum (F := F) k * (Fintype.card F : ℤ) ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_congr rfl (fun d hd => hinner k hk d hd), ← Finset.sum_mul]
    rfl
  have hgoal : (∑ k ∈ Finset.range (n + 1),
      totalSum (F := F) k * (Fintype.card F : ℤ) ^ (n - k)) = 0 := by
    rw [← hsum]
    exact hmain
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hgoal
  rw [add_comm]
  exact hgoal

theorem totalSum_zero : totalSum (F := F) 0 = 1 := by
  unfold totalSum
  rw [MD_zero, Finset.sum_singleton]
  exact moeb_one

theorem totalSum_one : totalSum (F := F) 1 = -(Fintype.card F : ℤ) := by
  have h := totalSum_recursion (F := F) 1 (by omega)
  rw [Finset.sum_range_one, Nat.sub_zero, pow_one, totalSum_zero] at h
  linarith

/-- The total Möbius sum vanishes in degree `≥ 2`. -/
theorem totalSum_eq_zero (n : ℕ) (hn : 2 ≤ n) : totalSum (F := F) n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hrec := totalSum_recursion (F := F) n (by omega)
    set q : ℤ := (Fintype.card F : ℤ)
    have hsub : (∑ k ∈ Finset.range 2, totalSum (F := F) k * q ^ (n - k))
        = ∑ k ∈ Finset.range n, totalSum (F := F) k * q ^ (n - k) := by
      refine Finset.sum_subset (by
        intro k hk
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)) ?_
      intro k hk hk2
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hk_ge : 2 ≤ k := by
        by_contra h
        exact hk2 (Finset.mem_range.mpr (by omega))
      rw [ih k hk_lt hk_ge, zero_mul]
    have h2 : (∑ k ∈ Finset.range 2, totalSum (F := F) k * q ^ (n - k))
        = totalSum (F := F) 0 * q ^ n + totalSum (F := F) 1 * q ^ (n - 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero]
    rw [← hsub, h2, totalSum_zero, totalSum_one] at hrec
    have hpow : q * q ^ (n - 1) = q ^ n := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_rhs => rw [hn1, pow_succ']
    linarith

/-- **Theorem B, zero coset**: the zero-constant-term coset sum is `q - 1` for `n ≥ 2`. -/
theorem cosetSum_zero (n : ℕ) (hn : 2 ≤ n) :
    cosetSum n (0 : F) = (Fintype.card F : ℤ) - 1 := by
  have htot : totalSum (F := F) n = cosetSum n (0 : F) + nonZeroSum (F := F) n := by
    unfold totalSum cosetSum nonZeroSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h0 : d.eval 0 = 0 <;> simp [h0]
  have hnz : nonZeroSum (F := F) n = -((Fintype.card F : ℤ) - 1) :=
    nonZeroSum_of_coset n (fun b hb => cosetSum_eq_neg_one n (by omega) b hb)
  rw [totalSum_eq_zero n hn, hnz] at htot
  linarith


/-- Bridge between the internal coset sums and the published statement's filtered sums. -/
theorem cosetSum_eq_sum_filter (n : ℕ) (a : F) :
    cosetSum n a = ∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => (polyOf n c).eval 0 = a) (Classical.decPred _) Finset.univ,
      moeb (polyOf n c) := by
  unfold cosetSum
  rw [MD, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h), ← Finset.sum_filter]


end Cosets
/-! ## Task 1 - the square-support coset of a mixed modulus carries no Moebius mass -/

section MixedSquareSupport

variable {F : Type*} [Field F] [Fintype F]

/-- **Mixed square-support law.** If `P²` divides both the modulus `P²·R` and the
residue `y`, then every `F` in that coset is divisible by `P²`, hence not squarefree. -/
theorem sum_moebius_mixed_square_support (P R y : Polynomial F) (hPi : Irreducible P)
    (hy : P ^ 2 ∣ y) (n : ℕ) :
    (∑ d ∈ MD n, if P ^ 2 * R ∣ d - y then moeb d else 0) = 0 := by
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs with h
  · simp only [moeb]
    refine UniqueFactorizationMonoid.moebius_of_not_squarefree fun hsf => hPi.not_isUnit ?_
    have h1 : P ^ 2 ∣ d - y := dvd_trans (dvd_mul_right (P ^ 2) R) h
    have h2 : P ^ 2 ∣ d := by
      have h3 := dvd_add h1 hy
      rwa [sub_add_cancel] at h3
    have h4 : P * P ∣ P ^ 2 := by rw [sq]
    exact hsf P (dvd_trans h4 h2)
  · rfl

theorem sum_moebius_mixed_square_support_filter (P R y : Polynomial F) (hPi : Irreducible P)
    (hy : P ^ 2 ∣ y) (n : ℕ) :
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ 2 * R ∣ polyOf n c - y)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 0 := by
  have h := sum_moebius_mixed_square_support (F := F) P R y hPi hy n
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← Finset.sum_filter] at h
  exact h

/-- The published statement of `L-twin-primes-fq-mixed-square-support-coset`, verbatim. -/
theorem FqMixedSquareSupportCoset (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P R y : Polynomial F) (hP : Irreducible P) (hy : P ^ 2 ∣ y) (n : ℕ) :
    let polyOf' : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ 2 * R ∣ polyOf' c - y)
        (Classical.decPred _) Finset.univ, μ (polyOf' c)) = 0 := by
  intro polyOf' μ
  exact sum_moebius_mixed_square_support_filter (F := F) P R y hP hy n

end MixedSquareSupport

/-! ## Task 2 - the mixed reducible prime-power dilation / support-reduction law -/

section MixedDilation

variable {F : Type*} [Field F] [Fintype F]

theorem dvd_X_pow_one (P : Polynomial F) (e : ℕ) : P ∣ P ^ (e + 1) := by
  rw [pow_succ]
  exact dvd_mul_of_dvd_right (dvd_refl P) (P ^ e)

theorem dvd_X_pow_of_le (P : Polynomial F) (e : ℕ) (he : 1 ≤ e) : P ∣ P ^ e := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  exact dvd_X_pow_one P t

/-- Reindexing the monic multiples of `P` of degree `n = m + deg P` by their cofactor. -/
theorem sum_filter_dvd_MD_eq {m n : ℕ} {P : Polynomial F} (hn : n = m + P.natDegree)
    (hPm : P.Monic) (hP0 : P ≠ 0) (g : Polynomial F → ℤ) :
    (∑ d ∈ (MD n).filter (fun d => P ∣ d), g d) = ∑ e ∈ MD m, g (P * e) := by
  refine (Finset.sum_bij (fun e _ => P * e) ?_ ?_ ?_ ?_).symm
  · intro e he
    rw [mem_MD] at he
    rw [Finset.mem_filter, mem_MD]
    refine ⟨⟨hPm.mul he.1, ?_⟩, ⟨e, rfl⟩⟩
    rw [natDegree_mul hP0 he.1.ne_zero, he.2, hn]
    omega
  · intro e₁ _ e₂ _ h
    exact mul_left_cancel₀ hP0 h
  · intro d hd
    rw [Finset.mem_filter, mem_MD] at hd
    obtain ⟨⟨hdm, hdd⟩, hPd⟩ := hd
    obtain ⟨e, rfl⟩ := hPd
    have hem : e.Monic := hPm.of_mul_monic_left hdm
    refine ⟨e, ?_, rfl⟩
    rw [mem_MD]
    refine ⟨hem, ?_⟩
    have hnd := natDegree_mul hP0 hem.ne_zero
    rw [hdd, hn] at hnd
    omega
  · intro e _; rfl

/-- **Mixed dilation law.** For a monic irreducible `P`, an arbitrary cofactor `R`,
`e ≥ 2`, `P ∤ u` and `n ≥ deg P + 1`, the `P^e·R`-coset of `P·u` is the `P`-dilate of the
`P^(e-1)·R`-coset of `u`, and the extra factor `P` contributes exactly one sign. -/
theorem sum_moebius_mixed_dilation (P R : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
    (u : Polynomial F) (hu : ¬ P ∣ u) (e n : ℕ) (he : 2 ≤ e) (hn : P.natDegree + 1 ≤ n) :
    (∑ d ∈ MD n, if P ^ e * R ∣ d - P * u then moeb d else 0)
      = -(∑ g ∈ MD (n - P.natDegree), if P ^ (e - 1) * R ∣ g - u then moeb g else 0) := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  set m := n - P.natDegree
  have hn' : n = m + P.natDegree := by omega
  have hPdiv : P ∣ P ^ e * R :=
    dvd_mul_of_dvd_left (dvd_X_pow_of_le P e (by omega)) R
  have hkey : ∀ d : Polynomial F, P ^ e * R ∣ d - P * u → P ∣ d := by
    intro d h
    have h1 : P ∣ d - P * u := dvd_trans hPdiv h
    have h2 : P ∣ P * u := dvd_mul_right P u
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    refine ⟨k + l, ?_⟩
    calc d = (d - P * u) + P * u := by ring
      _ = P * k + P * l := by rw [hk, hl]
      _ = P * (k + l) := by ring
  have hA : (∑ d ∈ MD n, if P ^ e * R ∣ d - P * u then moeb d else 0)
      = ∑ d ∈ (MD n).filter (fun d => P ∣ d),
          (if P ^ e * R ∣ d - P * u then moeb d else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : P ∣ d
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey d) h)]
  have hB : (∑ d ∈ (MD n).filter (fun d => P ∣ d),
        (if P ^ e * R ∣ d - P * u then moeb d else 0))
      = ∑ g ∈ MD m, (if P ^ e * R ∣ P * g - P * u then moeb (P * g) else 0) :=
    sum_filter_dvd_MD_eq hn' hPm hP0 _
  have hC : (∑ g ∈ MD m, (if P ^ e * R ∣ P * g - P * u then moeb (P * g) else 0))
      = ∑ g ∈ MD m, (if P ^ (e - 1) * R ∣ g - u then moeb (P * g) else 0) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hiff : P ^ e * R ∣ P * g - P * u ↔ P ^ (e - 1) * R ∣ g - u := by
      have hsub : P * g - P * u = P * (g - u) := by ring
      have hpow : P ^ e * R = P * (P ^ (e - 1) * R) := by
        have hpe : P ^ e = P * P ^ (e - 1) := by
          conv_lhs => rw [show e = 1 + (e - 1) by omega]
          rw [pow_add, pow_one]
        rw [hpe]
        ring
      rw [hsub, hpow, mul_dvd_mul_iff_left hP0]
    rw [hiff]
  have hD : (∑ g ∈ MD m, (if P ^ (e - 1) * R ∣ g - u then moeb (P * g) else 0))
      = -(∑ g ∈ MD m, if P ^ (e - 1) * R ∣ g - u then moeb g else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · have hnd : ¬ P ∣ g := by
        intro hPg
        have h1 : P ∣ P ^ (e - 1) * R :=
          dvd_mul_of_dvd_left (dvd_X_pow_of_le P (e - 1) (by omega)) R
        have h2 : P ∣ g - u := dvd_trans h1 h
        obtain ⟨a, ha⟩ := hPg
        obtain ⟨b, hb⟩ := h2
        apply hu
        refine ⟨a - b, ?_⟩
        calc u = g - (g - u) := by ring
          _ = g - P * b := by rw [hb]
          _ = P * a - P * b := by rw [ha]
          _ = P * (a - b) := by ring
      rw [moeb_mul_irreducible hPi, if_neg hnd]
    · ring
  rw [hA, hB, hC, hD]

theorem sum_moebius_mixed_dilation_filter (P R : Polynomial F) (hPm : P.Monic)
    (hPi : Irreducible P) (u : Polynomial F) (hu : ¬ P ∣ u) (e n : ℕ) (he : 2 ≤ e)
    (hn : P.natDegree + 1 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ e * R ∣ polyOf n c - P * u)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) =
    -(∑ c ∈ @Finset.filter (Fin (n - P.natDegree) → F)
        (fun c : Fin (n - P.natDegree) → F => P ^ (e - 1) * R ∣ polyOf (n - P.natDegree) c - u)
        (Classical.decPred _) Finset.univ, moeb (polyOf (n - P.natDegree) c)) := by
  have h := sum_moebius_mixed_dilation (F := F) P R hPm hPi u hu e n he hn
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← Finset.sum_filter,
    MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective (n - P.natDegree) hh),
    ← Finset.sum_filter] at h
  exact h

/-- The published statement of `L-twin-primes-fq-mixed-dilation-reduction`, verbatim. -/
theorem FqMixedDilationReduction (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P R : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P) (u : Polynomial F) (hu : ¬ P ∣ u)
    (e n : ℕ) (he : 2 ≤ e) (hn : P.natDegree + 1 ≤ n) :
    let polyOf : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let polyOf' : (Fin (n - P.natDegree) → F) → Polynomial F := fun c =>
      Polynomial.X ^ (n - P.natDegree) +
        ∑ i : Fin (n - P.natDegree), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ e * R ∣ polyOf c - P * u)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    -(∑ c ∈ @Finset.filter (Fin (n - P.natDegree) → F)
        (fun c : Fin (n - P.natDegree) → F => P ^ (e - 1) * R ∣ polyOf' c - u)
        (Classical.decPred _) Finset.univ, μ (polyOf' c)) := by
  intro polyOf μ polyOf'
  exact sum_moebius_mixed_dilation_filter (F := F) P R hPm hPi u hu e n he hn

end MixedDilation

/-! ## Task 3 - the exact coset law of the mixed modulus `X^2 (X + 1)` -/

section MixedT2T1

variable {F : Type*} [Field F] [Fintype F]

theorem natDegree_X_add_one : (X + 1 : Polynomial F).natDegree = 1 := by
  rw [← C_1, natDegree_X_add_C]

theorem X_add_one_ne_zero : (X + 1 : Polynomial F) ≠ 0 := by
  intro h
  have h1 : (X + 1 : Polynomial F).natDegree = 1 := natDegree_X_add_one
  rw [h, natDegree_zero] at h1
  omega

theorem monic_X_add_one : (X + 1 : Polynomial F).Monic := by
  rw [← C_1]
  exact monic_X_add_C 1

theorem irreducible_X_add_one : Irreducible (X + 1 : Polynomial F) := by
  have hd : (X + 1 : Polynomial F).degree = 1 := by
    rw [degree_eq_natDegree X_add_one_ne_zero, natDegree_X_add_one]
    simp
  exact irreducible_of_degree_eq_one hd

theorem not_X_dvd_X_add_one : ¬ (X : Polynomial F) ∣ X + 1 := by
  intro h
  have h2 : (X : Polynomial F) ∣ (X + 1) - X := dvd_sub h (dvd_refl X)
  have h3 : (X : Polynomial F) ∣ (1 : Polynomial F) := by
    rwa [add_sub_cancel_left] at h2
  have h4 := natDegree_le_of_dvd h3 one_ne_zero
  rw [natDegree_X, natDegree_one] at h4
  omega

theorem not_X_add_one_dvd_one : ¬ (X + 1 : Polynomial F) ∣ 1 := by
  intro h
  have h4 := natDegree_le_of_dvd h one_ne_zero
  rw [natDegree_X_add_one, natDegree_one] at h4
  omega

/-- `X ∣ H - 1` is the constant-term condition `H(0) = 1`. -/
theorem X_dvd_sub_one_iff (H : Polynomial F) : X ∣ H - 1 ↔ H.eval 0 = 1 := by
  rw [X_dvd_iff, coeff_sub, coeff_one, coeff_zero_eq_eval_zero]
  simp [sub_eq_zero]

/-- The `X`-coset of `1` with the `X + 1`-multiples removed. -/
noncomputable def A2 (m : ℕ) : ℤ :=
  ∑ H ∈ MD (F := F) m, if X ∣ H - 1 ∧ ¬ (X + 1) ∣ H then moeb H else 0

theorem A2_zero : A2 (F := F) 0 = 1 := by
  unfold A2
  rw [MD_zero, Finset.sum_singleton]
  have h : (X : Polynomial F) ∣ (1 : Polynomial F) - 1 ∧
      ¬ (X + 1 : Polynomial F) ∣ (1 : Polynomial F) :=
    ⟨by simp, not_X_add_one_dvd_one⟩
  rw [if_pos h]
  exact moeb_one

/-- The `X`-coset sum of `1` with the `X + 1`-multiples removed satisfies the
one-step recursion `A2 (m+1) = cosetSum (m+1) 1 + A2 m`. -/
theorem A2_succ (m : ℕ) :
    A2 (F := F) (m + 1) = cosetSum (m + 1) (1 : F) + A2 (F := F) m := by
  have hsplit : A2 (F := F) (m + 1)
      = (∑ H ∈ MD (F := F) (m + 1), if X ∣ H - 1 then moeb H else 0)
        - (∑ H ∈ MD (F := F) (m + 1),
            if X ∣ H - 1 ∧ (X + 1) ∣ H then moeb H else 0) := by
    unfold A2
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases h1 : X ∣ H - 1 <;> by_cases h2 : (X + 1) ∣ H <;> simp [h1, h2]
  have hcos : (∑ H ∈ MD (F := F) (m + 1), if X ∣ H - 1 then moeb H else 0)
      = cosetSum (m + 1) (1 : F) := by
    unfold cosetSum
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [X_dvd_sub_one_iff]
  have hE : (∑ H ∈ MD (F := F) (m + 1),
        if X ∣ H - 1 ∧ (X + 1) ∣ H then moeb H else 0) = -A2 (F := F) m := by
    have hfilter : (∑ H ∈ MD (F := F) (m + 1),
          if X ∣ H - 1 ∧ (X + 1) ∣ H then moeb H else 0)
        = ∑ H ∈ (MD (F := F) (m + 1)).filter (fun H => (X + 1) ∣ H),
            (if X ∣ H - 1 then moeb H else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases h1 : X ∣ H - 1 <;> by_cases h2 : (X + 1) ∣ H <;> simp [h1, h2]
    have hre : (∑ H ∈ (MD (F := F) (m + 1)).filter (fun H => (X + 1) ∣ H),
          (if X ∣ H - 1 then moeb H else 0))
        = ∑ J ∈ MD (F := F) m,
            (if X ∣ (X + 1) * J - 1 then moeb ((X + 1) * J) else 0) := by
      have hn : m + 1 = m + (X + 1 : Polynomial F).natDegree := by
        rw [natDegree_X_add_one]
      exact sum_filter_dvd_MD_eq hn monic_X_add_one X_add_one_ne_zero _
    rw [hfilter, hre]
    unfold A2
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hiff : X ∣ (X + 1) * J - 1 ↔ X ∣ J - 1 := by
      have hrew : (X + 1) * J - 1 = X * J + (J - 1) := by ring
      rw [hrew]
      exact dvd_add_right (dvd_mul_right X J)
    rw [hiff, moeb_mul_irreducible irreducible_X_add_one]
    by_cases h1 : X ∣ J - 1 <;> by_cases h2 : (X + 1) ∣ J <;> simp [h1, h2]
  rw [hsplit, hcos, hE]
  ring

theorem A2_eq (m : ℕ) : A2 (F := F) m = 1 - (m : ℤ) := by
  induction m with
  | zero => simp [A2_zero]
  | succ m ih =>
    rw [A2_succ, ih, cosetSum_eq_neg_one (m + 1) (by omega) (1 : F) one_ne_zero]
    push_cast
    ring

theorem mixed_T2_T1_first_peel (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ MD (F := F) n, if X ^ 2 * (X + 1) ∣ d - X * (X + 1) then moeb d else 0)
      = -(∑ g ∈ MD (F := F) (n - 1), if X * (X + 1) ∣ g - (X + 1) then moeb g else 0) := by
  have h := sum_moebius_mixed_dilation (F := F) (X : Polynomial F) (X + 1 : Polynomial F)
    monic_X irreducible_X (X + 1 : Polynomial F) not_X_dvd_X_add_one 2 n (by omega)
    (by rw [natDegree_X]; omega)
  have h2 : n - (X : Polynomial F).natDegree = n - 1 := by rw [natDegree_X]
  rw [h2, pow_one] at h
  exact h

theorem mixed_T2_T1_second_peel (m : ℕ) (hm : 1 ≤ m) :
    (∑ g ∈ MD (F := F) m, if X * (X + 1) ∣ g - (X + 1) then moeb g else 0)
      = -A2 (F := F) (m - 1) := by
  have hkey : ∀ g : Polynomial F, X * (X + 1) ∣ g - (X + 1) → (X + 1) ∣ g := by
    intro g h
    have h1 : (X + 1 : Polynomial F) ∣ X * (X + 1) := by
      rw [mul_comm]
      exact dvd_mul_right (X + 1) X
    have h2 : (X + 1 : Polynomial F) ∣ g - (X + 1) := dvd_trans h1 h
    have h3 : (X + 1 : Polynomial F) ∣ (X + 1 : Polynomial F) := dvd_refl _
    have h4 := dvd_add h2 h3
    rwa [sub_add_cancel] at h4
  have hA : (∑ g ∈ MD (F := F) m, if X * (X + 1) ∣ g - (X + 1) then moeb g else 0)
      = ∑ g ∈ (MD (F := F) m).filter (fun g => (X + 1) ∣ g),
          (if X * (X + 1) ∣ g - (X + 1) then moeb g else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : (X + 1) ∣ g
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey g) h)]
  have hB : (∑ g ∈ (MD (F := F) m).filter (fun g => (X + 1) ∣ g),
        (if X * (X + 1) ∣ g - (X + 1) then moeb g else 0))
      = ∑ J ∈ MD (F := F) (m - 1),
          (if X * (X + 1) ∣ (X + 1) * J - (X + 1) then moeb ((X + 1) * J) else 0) := by
    have hn : m = (m - 1) + (X + 1 : Polynomial F).natDegree := by
      rw [natDegree_X_add_one]; omega
    exact sum_filter_dvd_MD_eq hn monic_X_add_one X_add_one_ne_zero _
  have hC : (∑ J ∈ MD (F := F) (m - 1),
        (if X * (X + 1) ∣ (X + 1) * J - (X + 1) then moeb ((X + 1) * J) else 0))
      = ∑ J ∈ MD (F := F) (m - 1),
          (if X ∣ J - 1 then moeb ((X + 1) * J) else 0) := by
    refine Finset.sum_congr rfl fun J _ => ?_
    have hiff : X * (X + 1) ∣ (X + 1) * J - (X + 1) ↔ X ∣ J - 1 := by
      have hrew : (X + 1) * J - (X + 1) = (X + 1) * (J - 1) := by ring
      have hrew2 : (X : Polynomial F) * (X + 1) = (X + 1) * X := by ring
      rw [hrew, hrew2, mul_dvd_mul_iff_left X_add_one_ne_zero]
    rw [hiff]
  rw [hA, hB, hC]
  unfold A2
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [moeb_mul_irreducible irreducible_X_add_one]
  by_cases h1 : X ∣ J - 1 <;> by_cases h2 : (X + 1) ∣ J <;> simp [h1, h2]

/-- **Mixed `X^2 (X + 1)` coset law.** The coset `X (X + 1)` of the mixed modulus
`X^2 (X + 1)` has Moebius sum `3 - n` in degree `n ≥ 2`. -/
theorem sum_moebius_mixed_T2_T1 (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ MD (F := F) n, if X ^ 2 * (X + 1) ∣ d - X * (X + 1) then moeb d else 0)
      = 3 - (n : ℤ) := by
  rw [mixed_T2_T1_first_peel n hn, mixed_T2_T1_second_peel (n - 1) (by omega)]
  rw [A2_eq (n - 1 - 1)]
  have hcast : ((n - 1 - 1 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [hcast]
  ring

theorem sum_moebius_mixed_T2_T1_filter (n : ℕ) (hn : 2 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => X ^ 2 * (X + 1) ∣ polyOf n c - X * (X + 1))
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 3 - (n : ℤ) := by
  have h := sum_moebius_mixed_T2_T1 (F := F) n hn
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← Finset.sum_filter] at h
  exact h

/-- The published statement of `L-twin-primes-fq-mixed-t2-t1-coset-law`, verbatim. -/
theorem FqMixedT2T1CosetLaw (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (n : ℕ) (hn : 2 ≤ n) :
    let polyOf : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => Polynomial.X ^ 2 * (Polynomial.X + 1) ∣
          polyOf c - Polynomial.X * (Polynomial.X + 1))
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 3 - (n : ℤ) := by
  intro polyOf μ
  exact sum_moebius_mixed_T2_T1_filter (F := F) n hn

end MixedT2T1

/-! ## Task 4 - the exact Moebius mass of the stratum `v_P(F) = 1` -/

section Stratum

variable {F : Type*} [Field F] [Fintype F]

/-- The Moebius sum over the monic polynomials of degree `m` that are coprime to `P`. -/
noncomputable def coprimeSum (P : Polynomial F) (m : ℕ) : ℤ :=
  ∑ G ∈ MD (F := F) m, if P ∣ G then 0 else moeb G

/-- Bridge between a filtered sum over `MD n` and the published coefficient-vector form. -/
theorem sum_MD_filter_bridge_gen (n : ℕ) (Q : Polynomial F → Prop) (f : Polynomial F → ℤ) :
    (∑ d ∈ MD (F := F) n, if Q d then f d else 0)
      = ∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => Q (polyOf n c))
          (Classical.decPred _) Finset.univ, f (polyOf n c) := by
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← Finset.sum_filter]

theorem sum_MD_filter_bridge (n : ℕ) (Q : Polynomial F → Prop) :
    (∑ d ∈ MD (F := F) n, if Q d then moeb d else 0)
      = ∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => Q (polyOf n c))
          (Classical.decPred _) Finset.univ, moeb (polyOf n c) :=
  sum_MD_filter_bridge_gen n Q moeb

theorem coprimeSum_of_lt (P : Polynomial F) (m : ℕ) (hm : m < P.natDegree) :
    coprimeSum P m = totalSum (F := F) m := by
  unfold coprimeSum totalSum
  refine Finset.sum_congr rfl fun G hG => ?_
  rw [mem_MD] at hG
  have hnd : ¬ P ∣ G := by
    intro h
    have h1 := natDegree_le_of_dvd h hG.1.ne_zero
    omega
  rw [if_neg hnd]

theorem coprimeSum_recursion (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
    (m : ℕ) (hm : P.natDegree ≤ m) :
    coprimeSum P m = totalSum (F := F) m + coprimeSum P (m - P.natDegree) := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hsplit : coprimeSum P m
      = totalSum (F := F) m - (∑ G ∈ MD (F := F) m, if P ∣ G then moeb G else 0) := by
    unfold coprimeSum totalSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases h : P ∣ G <;> simp [h]
  have hre : (∑ G ∈ MD (F := F) m, if P ∣ G then moeb G else 0)
      = -(coprimeSum P (m - P.natDegree)) := by
    have hfilter : (∑ G ∈ MD (F := F) m, if P ∣ G then moeb G else 0)
        = ∑ G ∈ (MD (F := F) m).filter (fun G => P ∣ G), moeb G := by
      rw [Finset.sum_filter]
    rw [hfilter]
    have hn : m = (m - P.natDegree) + P.natDegree := by omega
    rw [sum_filter_dvd_MD_eq hn hPm hP0 (fun G => moeb G)]
    unfold coprimeSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [moeb_mul_irreducible hPi]
    by_cases h : P ∣ J <;> simp [h]
  rw [hsplit, hre]
  ring

/-- **Coprime stratum law.** For `m ≥ 1` the Moebius sum over the monic polynomials of
degree `m` coprime to `P` equals `[d ∣ m] - q·[d ∣ m - 1]` where `d = deg P`. -/
theorem coprimeSum_eq (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (m : ℕ), 1 ≤ m →
      coprimeSum P m = (if P.natDegree ∣ m then (1 : ℤ) else 0) -
        (if P.natDegree ∣ m - 1 then (Fintype.card F : ℤ) else 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    set d := P.natDegree
    have hdpos : 1 ≤ d := monic_irreducible_natDegree_pos hPi hPm
    by_cases hlt : m < d
    · rw [coprimeSum_of_lt P m hlt]
      by_cases hm1 : m = 1
      · subst hm1
        rw [totalSum_one (F := F)]
        have h1 : ¬ d ∣ 1 := by
          intro h
          have h2 := Nat.le_of_dvd (by omega) h
          omega
        have h2 : d ∣ (1 - 1) := by simp
        rw [if_neg h1, if_pos h2]
        ring
      · have hm2 : 2 ≤ m := by omega
        rw [totalSum_eq_zero (F := F) m hm2]
        have h1 : ¬ d ∣ m := by
          intro h
          have h2 := Nat.le_of_dvd (by omega) h
          omega
        have h2 : ¬ d ∣ m - 1 := by
          intro h
          have h3 := Nat.le_of_dvd (by omega) h
          omega
        rw [if_neg h1, if_neg h2]
        ring
    · have hge : d ≤ m := by omega
      rw [coprimeSum_recursion P hPm hPi m hge]
      by_cases hmd : m = d
      · subst hmd
        have hc0 : coprimeSum P (d - d) = 1 := by
          have h1 : coprimeSum P 0 = totalSum (F := F) 0 := coprimeSum_of_lt P 0 (by omega)
          rw [Nat.sub_self, h1, totalSum_zero (F := F)]
        rw [hc0]
        have h1 : d ∣ d := dvd_refl d
        rw [if_pos h1]
        by_cases hd1 : d = 1
        · have h2 : d ∣ d - 1 := by rw [hd1]; simp
          rw [if_pos h2, hd1, totalSum_one (F := F)]
          ring
        · have hd2 : 2 ≤ d := by omega
          have h2 : ¬ d ∣ d - 1 := by
            intro h
            have h3 := Nat.le_of_dvd (by omega) h
            omega
          rw [if_neg h2, totalSum_eq_zero (F := F) d hd2]
          ring
      · have hgt : d < m := by omega
        have hmt : 2 ≤ m := by omega
        rw [totalSum_eq_zero (F := F) m hmt, zero_add]
        have hsub : 1 ≤ m - d := by omega
        rw [ih (m - d) (by omega) hsub]
        have h1 : d ∣ m ↔ d ∣ m - d := by
          have h2 : m = (m - d) + d := by omega
          constructor
          · intro h
            have h3 : d ∣ (m - d) + d := by rw [← h2]; exact h
            exact (Nat.dvd_add_left (Nat.dvd_refl d)).mp h3
          · intro h
            have h3 : d ∣ (m - d) + d := (Nat.dvd_add_left (Nat.dvd_refl d)).mpr h
            rw [← h2] at h3
            exact h3
        have h2 : d ∣ m - 1 ↔ d ∣ m - d - 1 := by
          have h3 : m - 1 = (m - d - 1) + d := by omega
          constructor
          · intro h
            have h4 : d ∣ (m - d - 1) + d := by rw [← h3]; exact h
            exact (Nat.dvd_add_left (Nat.dvd_refl d)).mp h4
          · intro h
            have h4 : d ∣ (m - d - 1) + d := (Nat.dvd_add_left (Nat.dvd_refl d)).mpr h
            rw [← h3] at h4
            exact h4
        by_cases a1 : d ∣ m <;> by_cases a2 : d ∣ m - 1
        · rw [if_pos a1, if_pos a2, if_pos (h1.mp a1), if_pos (h2.mp a2)]
        · rw [if_pos a1, if_neg a2, if_pos (h1.mp a1), if_neg (mt h2.mpr a2)]
        · rw [if_neg a1, if_pos a2, if_neg (mt h1.mpr a1), if_pos (h2.mp a2)]
        · rw [if_neg a1, if_neg a2, if_neg (mt h1.mpr a1), if_neg (mt h2.mpr a2)]

/-- **Prime-power non-unit stratum law.** The Moebius mass of the stratum `v_P(F) = 1`,
written as the difference of the `P`-multiple sum and the `P^2`-multiple sum, equals
`-( [d ∣ n-d] - q·[d ∣ n-d-1] )` where `d = deg P`. -/
theorem sum_moebius_prime_power_nonunit_stratum (P : Polynomial F) (hPm : P.Monic)
    (hPi : Irreducible P) (n : ℕ) (hn : P.natDegree + 1 ≤ n) :
    (∑ d ∈ MD (F := F) n, if P ∣ d then moeb d else 0)
      - (∑ d ∈ MD (F := F) n, if P ^ 2 ∣ d then moeb d else 0)
      = -((if P.natDegree ∣ n - P.natDegree then (1 : ℤ) else 0) -
          (if P.natDegree ∣ n - P.natDegree - 1 then (Fintype.card F : ℤ) else 0)) := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hA : (∑ d ∈ MD (F := F) n, if P ∣ d then moeb d else 0)
      = -(coprimeSum P (n - P.natDegree)) := by
    have hfilter : (∑ d ∈ MD (F := F) n, if P ∣ d then moeb d else 0)
        = ∑ d ∈ (MD (F := F) n).filter (fun d => P ∣ d), moeb d := by
      rw [Finset.sum_filter]
    have hn' : n = (n - P.natDegree) + P.natDegree := by omega
    rw [hfilter, sum_filter_dvd_MD_eq hn' hPm hP0 (fun G => moeb G)]
    unfold coprimeSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [moeb_mul_irreducible hPi]
    by_cases h : P ∣ J <;> simp [h]
  have hB : (∑ d ∈ MD (F := F) n, if P ^ 2 ∣ d then moeb d else 0) = 0 := by
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with h
    · simp only [moeb]
      refine UniqueFactorizationMonoid.moebius_of_not_squarefree fun hsf => hPi.not_isUnit ?_
      have h4 : P * P ∣ P ^ 2 := by rw [sq]
      exact hsf P (dvd_trans h4 h)
    · rfl
  rw [hA, hB, sub_zero, coprimeSum_eq P hPm hPi (n - P.natDegree) (by omega)]

theorem sum_moebius_prime_power_nonunit_stratum_filter (P : Polynomial F) (hPm : P.Monic)
    (hPi : Irreducible P) (n : ℕ) (hn : P.natDegree + 1 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      - (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ 2 ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      = -((if P.natDegree ∣ n - P.natDegree then (1 : ℤ) else 0) -
          (if P.natDegree ∣ n - P.natDegree - 1 then (Fintype.card F : ℤ) else 0)) := by
  rw [← sum_MD_filter_bridge n (fun d => P ∣ d), ← sum_MD_filter_bridge n (fun d => P ^ 2 ∣ d)]
  exact sum_moebius_prime_power_nonunit_stratum (F := F) P hPm hPi n hn

/-- The published statement of `L-twin-primes-fq-prime-power-nonunit-stratum`, verbatim. -/
theorem FqPrimePowerNonunitStratum (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P) (n : ℕ)
    (hn : P.natDegree + 1 ≤ n) :
    let polyOf : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ∣ polyOf c)
        (Classical.decPred _) Finset.univ, μ (polyOf c))
      - (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ 2 ∣ polyOf c)
        (Classical.decPred _) Finset.univ, μ (polyOf c))
      = -((if P.natDegree ∣ n - P.natDegree then (1 : ℤ) else 0) -
          (if P.natDegree ∣ n - P.natDegree - 1 then (Fintype.card F : ℤ) else 0)) := by
  intro polyOf μ
  exact sum_moebius_prime_power_nonunit_stratum_filter (F := F) P hPm hPi n hn

end Stratum

/-! ## Task 5 - the quadratic prime power `(X^2 + X + 1)^2` over `F_2[T]` -/

section QuadPrimePower

theorem natDegree_X_sq_add_X_add_one :
    (X ^ 2 + X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by compute_degree!

theorem monic_X_sq_add_X_add_one : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).Monic := by
  have h : (X ^ 2 + X + 1 : Polynomial (ZMod 2)) = X ^ 2 + (X + 1) := by ring
  rw [h]
  refine Monic.add_of_left (monic_X_pow 2) ?_
  rw [degree_eq_natDegree (X_add_one_ne_zero (F := ZMod 2)),
    natDegree_X_add_one (F := ZMod 2), degree_X_pow]
  simp

theorem irreducible_X_sq_add_X_add_one :
    Irreducible (X ^ 2 + X + 1 : Polynomial (ZMod 2)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [Finset.mem_Icc, natDegree_X_sq_add_X_add_one]
    omega
  · intro x
    have hx : x = 0 ∨ x = 1 := by decide +revert
    rcases hx with rfl | rfl
    · intro h
      have hev : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval 0 = 1 := by simp
      rw [IsRoot.def, hev] at h
      exact absurd h (by decide)
    · intro h
      have hev : (X ^ 2 + X + 1 : Polynomial (ZMod 2)).eval 1 = 1 := by simp; decide
      rw [IsRoot.def, hev] at h
      exact absurd h (by decide)

/-- **Quadratic prime-power non-unit law.** For a monic irreducible `P` of degree `2`
over `F_2` and `n ≥ 3`, the Moebius mass of the stratum `v_P(F) = 1` equals `-1` for
even `n` and `2` for odd `n`. -/
theorem sum_moebius_f2_quadratic_stratum (P : Polynomial (ZMod 2)) (hPm : P.Monic)
    (hPi : Irreducible P) (hd : P.natDegree = 2) (n : ℕ) (hn : 3 ≤ n) :
    (∑ d ∈ MD (F := ZMod 2) n, if P ∣ d then moeb d else 0)
      - (∑ d ∈ MD (F := ZMod 2) n, if P ^ 2 ∣ d then moeb d else 0)
      = if Even n then (-1 : ℤ) else 2 := by
  have h := sum_moebius_prime_power_nonunit_stratum (F := ZMod 2) P hPm hPi n (by omega)
  have hcard : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  rw [hd, hcard] at h
  rw [h]
  by_cases he : 2 ∣ n
  · have hev : Even n := Nat.even_iff.mpr (Nat.dvd_iff_mod_eq_zero.mp he)
    rw [if_pos hev]
    have ha : 2 ∣ n - 2 := by omega
    have hb : ¬ 2 ∣ n - 2 - 1 := by omega
    rw [if_pos ha, if_neg hb]
    ring
  · have hev : ¬ Even n := fun hh => he (Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp hh))
    rw [if_neg hev]
    have ha : ¬ 2 ∣ n - 2 := by omega
    have hb : 2 ∣ n - 2 - 1 := by omega
    rw [if_neg ha, if_pos hb]
    ring

theorem sum_moebius_f2_quadratic_stratum_filter (n : ℕ) (hn : 3 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      - (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ^ 2 ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      = if Even n then (-1 : ℤ) else 2 := by
  have h := sum_moebius_f2_quadratic_stratum (X ^ 2 + X + 1 : Polynomial (ZMod 2))
    monic_X_sq_add_X_add_one irreducible_X_sq_add_X_add_one natDegree_X_sq_add_X_add_one n hn
  rw [← sum_MD_filter_bridge n (fun d : Polynomial (ZMod 2) =>
        (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ∣ d),
    ← sum_MD_filter_bridge n (fun d : Polynomial (ZMod 2) =>
        (X ^ 2 + X + 1 : Polynomial (ZMod 2)) ^ 2 ∣ d)]
  exact h

/-- The published statement of `L-twin-primes-f2t-quadratic-prime-power-nonunit-law`, verbatim. -/
theorem F2tQuadraticPrimePowerNonunitLaw (n : ℕ) (hn : 3 ≤ n) :
    let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
    let P : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => P ∣ polyOf c)
        (Classical.decPred _) Finset.univ, μ (polyOf c))
      - (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => P ^ 2 ∣ polyOf c)
        (Classical.decPred _) Finset.univ, μ (polyOf c))
      = if Even n then (-1 : ℤ) else 2 := by
  intro polyOf μ P
  exact sum_moebius_f2_quadratic_stratum_filter n hn

end QuadPrimePower

/-! ## Task 6 - the Liouville / Moebius dichotomy on a prime-power coset over `F_2[T]` -/

section Lambda

/-- The Liouville function of the polynomial UFD, `(-1)` to the number of irreducible
factors counted with multiplicity. -/
noncomputable def liou (p : Polynomial (ZMod 2)) : ℤ :=
  (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card

theorem liou_mul_irreducible {P g : Polynomial (ZMod 2)} (hPi : Irreducible P) (hg : g ≠ 0) :
    liou (P * g) = -liou g := by
  unfold liou
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hPi.ne_zero hg,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hPi]
  simp only [Multiset.card_add, Multiset.card_singleton]
  rw [pow_add, pow_one]
  ring

/-- One peeling step for the Liouville coset sum: no coprimality condition is needed. -/
theorem sum_liou_peel (P : Polynomial (ZMod 2)) (hPm : P.Monic) (hPi : Irreducible P)
    (e n : ℕ) (u : Polynomial (ZMod 2)) (hn : P.natDegree ≤ n) :
    (∑ d ∈ MD (F := ZMod 2) n, if P ^ (e + 1) ∣ d - P * u then liou d else 0)
      = -(∑ g ∈ MD (F := ZMod 2) (n - P.natDegree), if P ^ e ∣ g - u then liou g else 0) := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hPdiv : P ∣ P ^ (e + 1) := dvd_X_pow_one P e
  have hkey : ∀ d : Polynomial (ZMod 2), P ^ (e + 1) ∣ d - P * u → P ∣ d := by
    intro d h
    have h1 : P ∣ d - P * u := dvd_trans hPdiv h
    have h2 : P ∣ P * u := dvd_mul_right P u
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    refine ⟨k + l, ?_⟩
    calc d = (d - P * u) + P * u := by ring
      _ = P * k + P * l := by rw [hk, hl]
      _ = P * (k + l) := by ring
  have hA : (∑ d ∈ MD (F := ZMod 2) n, if P ^ (e + 1) ∣ d - P * u then liou d else 0)
      = ∑ d ∈ (MD (F := ZMod 2) n).filter (fun d => P ∣ d),
          (if P ^ (e + 1) ∣ d - P * u then liou d else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : P ∣ d
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey d) h)]
  have hn' : n = (n - P.natDegree) + P.natDegree := by omega
  have hB : (∑ d ∈ (MD (F := ZMod 2) n).filter (fun d => P ∣ d),
        (if P ^ (e + 1) ∣ d - P * u then liou d else 0))
      = ∑ g ∈ MD (F := ZMod 2) (n - P.natDegree),
          (if P ^ (e + 1) ∣ P * g - P * u then liou (P * g) else 0) :=
    sum_filter_dvd_MD_eq hn' hPm hP0 _
  have hC : (∑ g ∈ MD (F := ZMod 2) (n - P.natDegree),
        (if P ^ (e + 1) ∣ P * g - P * u then liou (P * g) else 0))
      = ∑ g ∈ MD (F := ZMod 2) (n - P.natDegree),
          (if P ^ e ∣ g - u then liou (P * g) else 0) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hiff : P ^ (e + 1) ∣ P * g - P * u ↔ P ^ e ∣ g - u := by
      have hsub : P * g - P * u = P * (g - u) := by ring
      rw [hsub, pow_succ, mul_comm (P ^ e) P, mul_dvd_mul_iff_left hP0]
    rw [hiff]
  have hD : (∑ g ∈ MD (F := ZMod 2) (n - P.natDegree),
        (if P ^ e ∣ g - u then liou (P * g) else 0))
      = -(∑ g ∈ MD (F := ZMod 2) (n - P.natDegree), if P ^ e ∣ g - u then liou g else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg0 : g ≠ 0 := (mem_MD.mp hg).1.ne_zero
    rw [liou_mul_irreducible hPi hg0]
    by_cases h : P ^ e ∣ g - u <;> simp [h]
  rw [hA, hB, hC, hD]

/-- **Liouville dilation law.** For `0 ≤ k ≤ e` the `P^e`-coset of `P^k·u` transports the
Liouville sum of the `P^(e-k)`-coset of `u` with the sign `(-1)^k`. -/
theorem sum_liou_dilate (P : Polynomial (ZMod 2)) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (k : ℕ) (e n : ℕ) (u : Polynomial (ZMod 2)), k ≤ e → k * P.natDegree ≤ n →
      (∑ d ∈ MD (F := ZMod 2) n, if P ^ e ∣ d - P ^ k * u then liou d else 0)
        = (-1) ^ k * (∑ g ∈ MD (F := ZMod 2) (n - k * P.natDegree),
            if P ^ (e - k) ∣ g - u then liou g else 0) := by
  intro k
  induction k with
  | zero =>
    intro e n u _ _
    simp
  | succ k ih =>
    intro e n u hke hn
    have hmul : (k + 1) * P.natDegree = k * P.natDegree + P.natDegree := by ring
    have hn' : k * P.natDegree + P.natDegree ≤ n := by omega
    have hd1 : P.natDegree ≤ n := by omega
    have hpeel := sum_liou_peel P hPm hPi (e - 1) n (P ^ k * u) hd1
    have hrew : P * (P ^ k * u) = P ^ (k + 1) * u := by ring
    have heq : e - 1 + 1 = e := by omega
    rw [hrew, heq] at hpeel
    have hle : k * P.natDegree ≤ n - P.natDegree := by omega
    rw [hpeel, ih (e - 1) (n - P.natDegree) u (by omega) hle]
    have hidx : n - P.natDegree - k * P.natDegree = n - (k + 1) * P.natDegree := by omega
    have hexp : e - 1 - k = e - (k + 1) := by omega
    rw [hidx, hexp, pow_succ]
    ring

/-- The Moebius sum of a coset whose residue is divisible by `P^2` vanishes term by term. -/
theorem sum_moebius_prime_power_square_coset (P : Polynomial (ZMod 2)) (hPi : Irreducible P)
    (e k n : ℕ) (hk : 2 ≤ k) (hke : k ≤ e) (u : Polynomial (ZMod 2)) :
    (∑ d ∈ MD (F := ZMod 2) n, if P ^ e ∣ d - P ^ k * u then moeb d else 0) = 0 := by
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs with h
  · simp only [moeb]
    refine UniqueFactorizationMonoid.moebius_of_not_squarefree fun hsf => hPi.not_isUnit ?_
    have h1 : P ^ 2 ∣ d - P ^ k * u := dvd_trans (pow_dvd_pow P (by omega)) h
    have h2 : P ^ 2 ∣ P ^ k * u := dvd_mul_of_dvd_left (pow_dvd_pow P (by omega)) u
    have h3 : P ^ 2 ∣ d := by
      have h4 := dvd_add h1 h2
      rwa [sub_add_cancel] at h4
    have h5 : P * P ∣ P ^ 2 := by rw [sq]
    exact hsf P (dvd_trans h5 h3)
  · rfl

theorem lambda_mu_dichotomy (P : Polynomial (ZMod 2)) (hPm : P.Monic) (hPi : Irreducible P)
    (e k n : ℕ) (hk : 2 ≤ k) (hke : k ≤ e) (hn : k * P.natDegree ≤ n)
    (u : Polynomial (ZMod 2)) :
    (∑ d ∈ MD (F := ZMod 2) n, if P ^ e ∣ d - P ^ k * u then moeb d else 0) = 0 ∧
    (∑ d ∈ MD (F := ZMod 2) n, if P ^ e ∣ d - P ^ k * u then liou d else 0)
      = (-1) ^ k * (∑ g ∈ MD (F := ZMod 2) (n - k * P.natDegree),
          if P ^ (e - k) ∣ g - u then liou g else 0) :=
  ⟨sum_moebius_prime_power_square_coset P hPi e k n hk hke u,
   sum_liou_dilate P hPm hPi k e n u hke hn⟩

/-- The published statement of `L-twin-primes-f2t-lambda-mu-prime-power-dichotomy`, verbatim. -/
theorem F2tLambdaMuPrimePowerDichotomy (P : Polynomial (ZMod 2)) (hPm : P.Monic)
    (hPi : Irreducible P) (e k n : ℕ) (hk : 2 ≤ k) (hke : k ≤ e) (hn : k * P.natDegree ≤ n)
    (u : Polynomial (ZMod 2)) :
    let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let polyOf' : (Fin (n - k * P.natDegree) → ZMod 2) → Polynomial (ZMod 2) := fun c =>
      Polynomial.X ^ (n - k * P.natDegree) +
        ∑ i : Fin (n - k * P.natDegree), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
    let liouville : Polynomial (ZMod 2) → ℤ := fun p =>
      (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => P ^ e ∣ polyOf c - P ^ k * u)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => P ^ e ∣ polyOf c - P ^ k * u)
        (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
      (-1) ^ k * (∑ c ∈ @Finset.filter (Fin (n - k * P.natDegree) → ZMod 2)
        (fun c : Fin (n - k * P.natDegree) → ZMod 2 => P ^ (e - k) ∣ polyOf' c - u)
        (Classical.decPred _) Finset.univ, liouville (polyOf' c)) := by
  intro polyOf polyOf' μ liouville
  have h := lambda_mu_dichotomy P hPm hPi e k n hk hke hn u
  rw [sum_MD_filter_bridge_gen n (fun d : Polynomial (ZMod 2) => P ^ e ∣ d - P ^ k * u) moeb,
    sum_MD_filter_bridge_gen n (fun d : Polynomial (ZMod 2) => P ^ e ∣ d - P ^ k * u) liou,
    sum_MD_filter_bridge_gen (n - k * P.natDegree)
      (fun d : Polynomial (ZMod 2) => P ^ (e - k) ∣ d - u) liou] at h
  exact h

end Lambda

end Wave147B


namespace Conjectures.TwinPrimes

theorem FqMixedSquareSupportCoset : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (P R y : Polynomial F), Irreducible P → P ^ 2 ∣ y →
  ∀ (n : ℕ),
  let polyOf' : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ 2 * R ∣ polyOf' c - y)
      (Classical.decPred _) Finset.univ, μ (polyOf' c)) = 0 := Wave147B.FqMixedSquareSupportCoset

theorem FqMixedDilationReduction : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (P R : Polynomial F), P.Monic → Irreducible P →
  ∀ (u : Polynomial F), ¬ P ∣ u → ∀ (e n : ℕ), 2 ≤ e → P.natDegree + 1 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - P.natDegree) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - P.natDegree) +
      ∑ i : Fin (n - P.natDegree), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ e * R ∣ polyOf c - P * u)
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
  -(∑ c ∈ @Finset.filter (Fin (n - P.natDegree) → F)
      (fun c : Fin (n - P.natDegree) → F => P ^ (e - 1) * R ∣ polyOf' c - u)
      (Classical.decPred _) Finset.univ, μ (polyOf' c)) := Wave147B.FqMixedDilationReduction

theorem FqMixedT2T1CosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ), 2 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 * (Polynomial.X + 1) ∣
        polyOf c - Polynomial.X * (Polynomial.X + 1))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) = 3 - (n : ℤ) := Wave147B.FqMixedT2T1CosetLaw

theorem FqPrimePowerNonunitStratum : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (P : Polynomial F), P.Monic → Irreducible P →
  ∀ (n : ℕ), P.natDegree + 1 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c))
    - (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ 2 ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c))
    = -((if P.natDegree ∣ n - P.natDegree then (1 : ℤ) else 0) -
        (if P.natDegree ∣ n - P.natDegree - 1 then (Fintype.card F : ℤ) else 0)) := Wave147B.FqPrimePowerNonunitStratum

theorem F2tQuadraticPrimePowerNonunitLaw : ∀ (n : ℕ), 3 ≤ n →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
  let P : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => P ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c))
    - (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => P ^ 2 ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c))
    = if Even n then (-1 : ℤ) else 2 := Wave147B.F2tQuadraticPrimePowerNonunitLaw

theorem F2tLambdaMuPrimePowerDichotomy : ∀ (P : Polynomial (ZMod 2)), P.Monic → Irreducible P →
  ∀ (e k n : ℕ), 2 ≤ k → k ≤ e → k * P.natDegree ≤ n → ∀ (u : Polynomial (ZMod 2)),
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - k * P.natDegree) → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ (n - k * P.natDegree) +
      ∑ i : Fin (n - k * P.natDegree), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
  let liouville : Polynomial (ZMod 2) → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => P ^ e ∣ polyOf c - P ^ k * u)
      (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 ∧
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => P ^ e ∣ polyOf c - P ^ k * u)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    (-1) ^ k * (∑ c ∈ @Finset.filter (Fin (n - k * P.natDegree) → ZMod 2)
      (fun c : Fin (n - k * P.natDegree) → ZMod 2 => P ^ (e - k) ∣ polyOf' c - u)
      (Classical.decPred _) Finset.univ, liouville (polyOf' c)) := Wave147B.F2tLambdaMuPrimePowerDichotomy

end Conjectures.TwinPrimes
