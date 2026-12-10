import Mathlib

/-!
# Wave 149-A: the two-parameter mixed coset law, higher-multiplicity and multi-linear mixed
moduli, the cubic prime power over F_2[T] and the mixed Liouville/Moebius dichotomy

Author: nap <249539153+CappuChira@users.noreply.github.com>

This file proves, with zero placeholders and only the standard assumptions
`propext`, `Classical.choice`, `Quot.sound`, the six new `twin-primes` tasks of
`out/wave149a_pack.json`:

1. `L-twin-primes-fq-mixed-two-param-coset-law`
2. `L-twin-primes-fq-mixed-higher-mult-reduction`
3. `L-twin-primes-fq-mixed-multilinear-coset-law`
4. `L-twin-primes-f2t-cubic-prime-power-nonunit-law`
5. `L-twin-primes-f2t-mixed-lambda-mu-dichotomy`
6. `L-twin-primes-fq-mixed-two-param-liouville-law`
-/

open Polynomial
open Classical

namespace Wave149A

/-! ### machinery: Basics -/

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

/-! ### machinery: MonicDeg -/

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

/-! ### machinery: Moebius -/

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

/-! ### machinery: Cosets -/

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

/-! ### machinery: MixedDilation -/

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

end MixedDilation

/-! ### machinery: Stratum -/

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

end Stratum

/-! ## Shared peeling lemmas for the mixed modulus `X ^ e * (X - C a)` -/

section MixedPeel

variable {F : Type*} [Field F] [Fintype F]

theorem not_X_dvd_X_sub_C {a : F} (ha : a ≠ 0) : ¬ (X : Polynomial F) ∣ X - C a := by
  intro h
  have h1 : (X - C a : Polynomial F).coeff 0 = 0 := X_dvd_iff.mp h
  rw [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at h1
  exact ha (neg_eq_zero.mp h1)

theorem not_X_dvd_C_mul_X_sub_C {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ (X : Polynomial F) ∣ C b * (X - C a) := by
  intro h
  have h1 : (C b * (X - C a) : Polynomial F).coeff 0 = 0 := X_dvd_iff.mp h
  rw [mul_coeff_zero, coeff_C_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hb h2
  · exact ha (neg_eq_zero.mp h2)

/-- `X ∣ J - C b` is the constant-term condition `J(0) = b`. -/
theorem X_dvd_sub_C_iff (b : F) (J : Polynomial F) : X ∣ J - C b ↔ J.eval 0 = b := by
  rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_eq_zero]

/-- **Second peeling step.** On the coset of `C b * (X - C a)` modulo `X ^ k * (X - C a)` every
surviving polynomial is divisible by `X - C a`; peeling that factor off leaves the `X ^ k`-coset
of `C b` with the `(X - C a)`-multiples removed, and the extra factor contributes one sign. -/
theorem sum_moebius_second_peel (a b : F) (k m : ℕ) (hm : 1 ≤ m) :
    (∑ g ∈ MD m, if X ^ k * (X - C a) ∣ g - C b * (X - C a) then moeb g else 0)
      = -(∑ J ∈ MD (m - 1),
          if X ^ k ∣ J - C b then (if ¬ (X - C a) ∣ J then moeb J else 0) else 0) := by
  have hkey : ∀ g : Polynomial F, X ^ k * (X - C a) ∣ g - C b * (X - C a) → (X - C a) ∣ g := by
    intro g h
    have h1 : (X - C a : Polynomial F) ∣ X ^ k * (X - C a) := by
      rw [mul_comm]; exact dvd_mul_right (X - C a) (X ^ k)
    have h2 : (X - C a : Polynomial F) ∣ g - C b * (X - C a) := dvd_trans h1 h
    have h3 : (X - C a : Polynomial F) ∣ C b * (X - C a) := by
      rw [mul_comm]; exact dvd_mul_right (X - C a) (C b)
    have h4 := dvd_add h2 h3
    rwa [sub_add_cancel] at h4
  have hA : (∑ g ∈ MD m, if X ^ k * (X - C a) ∣ g - C b * (X - C a) then moeb g else 0)
      = ∑ g ∈ (MD m).filter (fun g => (X - C a) ∣ g),
          (if X ^ k * (X - C a) ∣ g - C b * (X - C a) then moeb g else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : (X - C a) ∣ g
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey g) h)]
  have hB : (∑ g ∈ (MD m).filter (fun g => (X - C a) ∣ g),
        (if X ^ k * (X - C a) ∣ g - C b * (X - C a) then moeb g else 0))
      = ∑ J ∈ MD (m - 1),
          (if X ^ k * (X - C a) ∣ (X - C a) * J - C b * (X - C a)
            then moeb ((X - C a) * J) else 0) := by
    have hn : m = (m - 1) + (X - C a : Polynomial F).natDegree := by
      rw [natDegree_X_sub_C]; omega
    exact sum_filter_dvd_MD_eq hn (monic_X_sub_C a) (X_sub_C_ne_zero a) _
  have hC : (∑ J ∈ MD (m - 1),
        (if X ^ k * (X - C a) ∣ (X - C a) * J - C b * (X - C a)
          then moeb ((X - C a) * J) else 0))
      = -(∑ J ∈ MD (m - 1),
          if X ^ k ∣ J - C b then (if ¬ (X - C a) ∣ J then moeb J else 0) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hiff : X ^ k * (X - C a) ∣ (X - C a) * J - C b * (X - C a) ↔ X ^ k ∣ J - C b := by
      have hrew : (X - C a) * J - C b * (X - C a) = (X - C a) * (J - C b) := by ring
      have hrew2 : (X ^ k : Polynomial F) * (X - C a) = (X - C a) * X ^ k := by ring
      rw [hrew, hrew2, mul_dvd_mul_iff_left (X_sub_C_ne_zero a)]
    rw [hiff, moeb_mul_irreducible (irreducible_X_sub_C a)]
    by_cases h1 : X ^ k ∣ J - C b <;> by_cases h2 : (X - C a) ∣ J <;> simp [h1, h2]
  rw [hA, hB, hC]

/-- The Moebius mass of the `X`-coset of `b` in degree `k` with the `(X - C a)`-multiples
removed. -/
noncomputable def AB (a b : F) (k : ℕ) : ℤ :=
  ∑ H ∈ MD k, if H.eval 0 = b ∧ ¬ (X - C a) ∣ H then moeb H else 0

/-- Peeling the `(X - C a)`-multiples out of a constant-term coset. -/
theorem sum_dvd_peel (a b : F) (ha : a ≠ 0) (m : ℕ) :
    (∑ J ∈ MD (m + 1), if J.eval 0 = b ∧ (X - C a) ∣ J then moeb J else 0)
      = -(AB a (b * (-a)⁻¹) m) := by
  have hfilter : (∑ J ∈ MD (m + 1), if J.eval 0 = b ∧ (X - C a) ∣ J then moeb J else 0)
      = ∑ J ∈ (MD (m + 1)).filter (fun J => (X - C a) ∣ J),
          (if J.eval 0 = b then moeb J else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h1 : J.eval 0 = b <;> by_cases h2 : (X - C a) ∣ J <;> simp [h1, h2]
  have hn : m + 1 = m + (X - C a : Polynomial F).natDegree := by rw [natDegree_X_sub_C]
  have hre : (∑ J ∈ (MD (m + 1)).filter (fun J => (X - C a) ∣ J),
        (if J.eval 0 = b then moeb J else 0))
      = ∑ K ∈ MD m, (if ((X - C a) * K).eval 0 = b then moeb ((X - C a) * K) else 0) :=
    sum_filter_dvd_MD_eq hn (monic_X_sub_C a) (X_sub_C_ne_zero a) _
  rw [hfilter, hre]
  unfold AB
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hne : -a ≠ 0 := neg_ne_zero.mpr ha
  have hiff : ((X - C a) * K).eval 0 = b ↔ K.eval 0 = b * (-a)⁻¹ := by
    rw [eval_mul, eval_sub, eval_X, eval_C, zero_sub]
    constructor
    · intro h
      calc K.eval 0 = (-a)⁻¹ * ((-a) * K.eval 0) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = (-a)⁻¹ * b := by rw [h]
        _ = b * (-a)⁻¹ := mul_comm _ _
    · intro h
      rw [h, mul_comm (-a), mul_assoc, inv_mul_cancel₀ hne, mul_one]
  rw [hiff, moeb_mul_irreducible (irreducible_X_sub_C a)]
  by_cases h1 : K.eval 0 = b * (-a)⁻¹
  · rw [if_pos h1]
    by_cases h2 : (X - C a) ∣ K
    · rw [if_pos h2, if_neg (fun h => h.2 h2), neg_zero]
    · rw [if_neg h2, if_pos ⟨h1, h2⟩]
  · rw [if_neg h1, if_neg (fun h => h1 h.1), neg_zero]

theorem AB_zero (a b : F) : AB a b 0 = if b = 1 then 1 else 0 := by
  unfold AB
  rw [MD_zero, Finset.sum_singleton, eval_one]
  have h1 : ¬ (X - C a : Polynomial F) ∣ 1 := by
    intro h
    have h2 := natDegree_le_of_dvd h one_ne_zero
    rw [natDegree_X_sub_C, natDegree_one] at h2
    omega
  by_cases hb : b = 1
  · rw [if_pos ⟨hb.symm, h1⟩, if_pos hb, moeb_one]
  · rw [if_neg (fun h => hb h.1.symm), if_neg hb]

/-- The one-step recursion of `AB`: the constant-term coset is peeled off and the
`(X - C a)`-multiples are transported to the constant term `b * (-a)⁻¹`. -/
theorem AB_succ (a b : F) (ha : a ≠ 0) (k : ℕ) :
    AB a b (k + 1) = cosetSum (k + 1) b + AB a (b * (-a)⁻¹) k := by
  have hsplit : AB a b (k + 1)
      = (∑ H ∈ MD (k + 1), if H.eval 0 = b then moeb H else 0)
        - (∑ H ∈ MD (k + 1), if H.eval 0 = b ∧ (X - C a) ∣ H then moeb H else 0) := by
    unfold AB
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases h1 : H.eval 0 = b <;> by_cases h2 : (X - C a) ∣ H <;> simp [h1, h2]
  have hcos : (∑ H ∈ MD (k + 1), if H.eval 0 = b then moeb H else 0) = cosetSum (k + 1) b := rfl
  rw [hsplit, hcos, sum_dvd_peel a b ha k]
  ring

/-- **Two-parameter closed form.** For `a ≠ 0` and `b ≠ 0` the `X`-coset of `b` in degree `k`
with the `(X - C a)`-multiples removed has Moebius mass `-k + [b = (-a) ^ k]`. -/
theorem AB_eq (a : F) (ha : a ≠ 0) :
    ∀ (k : ℕ) (b : F), b ≠ 0 → AB a b k = -(k : ℤ) + if b = (-a) ^ k then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro b hb
    rw [AB_zero]
    simp
  | succ k ih =>
    intro b hb
    have hb' : b * (-a)⁻¹ ≠ 0 := mul_ne_zero hb (inv_ne_zero (neg_ne_zero.mpr ha))
    have hne : -a ≠ 0 := neg_ne_zero.mpr ha
    rw [AB_succ a b ha k, cosetSum_eq_neg_one (k + 1) (by omega) b hb, ih (b * (-a)⁻¹) hb']
    have hkey : (b * (-a)⁻¹ = (-a) ^ k) ↔ (b = (-a) ^ (k + 1)) := by
      constructor
      · intro h
        have h2 : b = (-a) ^ k * (-a) := by
          calc b = b * (-a)⁻¹ * (-a) := by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
            _ = (-a) ^ k * (-a) := by rw [h]
        rw [h2, pow_succ]
      · intro h
        calc b * (-a)⁻¹ = ((-a) ^ k * (-a)) * (-a)⁻¹ := by rw [h, pow_succ]
          _ = (-a) ^ k * ((-a) * (-a)⁻¹) := by rw [mul_assoc]
          _ = (-a) ^ k := by rw [mul_inv_cancel₀ hne, mul_one]
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    by_cases h : b = (-a) ^ (k + 1)
    · rw [if_pos h, if_pos (hkey.mpr h), hcast]
      ring
    · rw [if_neg h, if_neg (mt hkey.mp h), hcast]
      ring

/-- First peeling step for the two-parameter coset: the mixed dilation law with `P = X`,
`R = X - C a`, `e = 2` and `u = C b * (X - C a)`. -/
theorem twoParam_first_peel (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ MD n, if X ^ 2 * (X - C a) ∣ d - C b * X * (X - C a) then moeb d else 0)
      = -(∑ g ∈ MD (n - 1), if X * (X - C a) ∣ g - C b * (X - C a) then moeb g else 0) := by
  have h := sum_moebius_mixed_dilation (F := F) (X : Polynomial F) (X - C a) monic_X irreducible_X
    (C b * (X - C a)) (not_X_dvd_C_mul_X_sub_C ha hb) 2 n (by omega) (by rw [natDegree_X]; omega)
  have h2 : n - (X : Polynomial F).natDegree = n - 1 := by rw [natDegree_X]
  rw [h2] at h
  have h3 : X ^ (2 - 1) * (X - C a) = (X : Polynomial F) * (X - C a) := by
    rw [show 2 - 1 = 1 by rfl, pow_one]
  rw [h3] at h
  have h4 : C b * X * (X - C a) = (X : Polynomial F) * (C b * (X - C a)) := by ring
  rw [h4]
  exact h

/-- **Two-parameter mixed coset law.** For `a ≠ 0`, `b ≠ 0` and `n ≥ 2` the coset
`b * X * (X - a)` of the mixed modulus `X ^ 2 * (X - a)` has Moebius mass
`-(n - 2) + [b = (-a) ^ (n - 2)]`. -/
theorem sum_moebius_two_param (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ MD n, if X ^ 2 * (X - C a) ∣ d - C b * X * (X - C a) then moeb d else 0)
      = -((n : ℤ) - 2) + if b = (-a) ^ (n - 2) then 1 else 0 := by
  rw [twoParam_first_peel a b ha hb n hn]
  have hpeel := sum_moebius_second_peel a b 1 (n - 1) (by omega)
  have h3 : X ^ 1 * (X - C a) = (X : Polynomial F) * (X - C a) := by rw [pow_one]
  rw [h3] at hpeel
  rw [hpeel]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  have h2 : (∑ J ∈ MD (n - 2), if X ^ 1 ∣ J - C b then
        (if ¬ (X - C a) ∣ J then moeb J else 0) else 0) = AB a b (n - 2) := by
    unfold AB
    refine Finset.sum_congr rfl fun J _ => ?_
    have h1 : X ^ 1 ∣ J - C b ↔ J.eval 0 = b := by rw [pow_one]; exact X_dvd_sub_C_iff b J
    rw [h1]
    by_cases h4 : J.eval 0 = b <;> by_cases h5 : (X - C a) ∣ J <;> simp [h4, h5]
  rw [h2, AB_eq a ha (n - 2) b hb]
  have hcast : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  rw [hcast]
  ring

theorem sum_moebius_two_param_filter (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => X ^ 2 * (X - C a) ∣ polyOf n c - C b * X * (X - C a))
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      = -((n : ℤ) - 2) + if b = (-a) ^ (n - 2) then 1 else 0 := by
  rw [← sum_MD_filter_bridge n
    (fun d : Polynomial F => X ^ 2 * (X - C a) ∣ d - C b * X * (X - C a))]
  exact sum_moebius_two_param a b ha hb n hn

end MixedPeel

/-! ## Task 2 - the higher-multiplicity mixed coset reduction -/

section HigherMult

variable {F : Type*} [Field F] [Fintype F]

/-- **Higher-multiplicity reduction law.** For every `e ≥ 2`, `n ≥ 2`, `a ≠ 0` and `b ≠ 0`
the coset `b * X * (X - a)` of the modulus `X ^ e * (X - a)` is transported, by peeling `X`
once and `X - a` once, to the `X ^ (e - 1)`-coset of `b` with the `(X - a)`-multiples removed. -/
theorem sum_moebius_higher_mult (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (e n : ℕ)
    (he : 2 ≤ e) (hn : 2 ≤ n) :
    (∑ d ∈ MD n, if X ^ e * (X - C a) ∣ d - C b * X * (X - C a) then moeb d else 0)
      = ∑ J ∈ MD (n - 2),
          if X ^ (e - 1) ∣ J - C b then (if ¬ (X - C a) ∣ J then moeb J else 0) else 0 := by
  have h := sum_moebius_mixed_dilation (F := F) (X : Polynomial F) (X - C a) monic_X irreducible_X
    (C b * (X - C a)) (not_X_dvd_C_mul_X_sub_C ha hb) e n he (by rw [natDegree_X]; omega)
  have h2 : n - (X : Polynomial F).natDegree = n - 1 := by rw [natDegree_X]
  rw [h2] at h
  have h4 : C b * X * (X - C a) = (X : Polynomial F) * (C b * (X - C a)) := by ring
  rw [h4, h, sum_moebius_second_peel a b (e - 1) (n - 1) (by omega)]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  ring

/-- The published form of the higher-multiplicity reduction law: the reduced coset is written
as a single filter with an explicit `Classical.decPred` instance, so that the statement
typechecks without `open Classical`. -/
theorem sum_moebius_higher_mult_published (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (e n : ℕ)
    (he : 2 ≤ e) (hn : 2 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => X ^ e * (X - C a) ∣ polyOf n c - C b * X * (X - C a))
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      = ∑ c ∈ @Finset.filter (Fin (n - 2) → F)
          (fun c : Fin (n - 2) → F => X ^ (e - 1) ∣ polyOf (n - 2) c - C b ∧
            ¬ (X - C a) ∣ polyOf (n - 2) c)
          (Classical.decPred _) Finset.univ, moeb (polyOf (n - 2) c) := by
  rw [← sum_MD_filter_bridge n
      (fun d : Polynomial F => X ^ e * (X - C a) ∣ d - C b * X * (X - C a)),
    ← sum_MD_filter_bridge (n - 2)
      (fun d : Polynomial F => X ^ (e - 1) ∣ d - C b ∧ ¬ (X - C a) ∣ d)]
  have h := sum_moebius_higher_mult a b ha hb e n he hn
  rw [h]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases h1 : X ^ (e - 1) ∣ J - C b
  · by_cases h2 : (X - C a) ∣ J
    · rw [if_pos h1, if_neg (not_not.mpr h2), if_neg (fun h => h.2 h2)]
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

end HigherMult

/-! ## Task 3 - the multi-linear mixed modulus `X ^ 2 (X - C a₁) (X - C a₂)` -/

section MultiLinear

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem not_X_sub_C_dvd_X_sub_C {a1 a2 : F} (h : a1 ≠ a2) :
    ¬ (X - C a1 : Polynomial F) ∣ X - C a2 := by
  intro hdvd
  have hroot : (X - C a2 : Polynomial F).IsRoot a1 :=
    (dvd_iff_isRoot (a := a1) (p := X - C a2)).mp hdvd
  rw [IsRoot.def, eval_sub, eval_X, eval_C] at hroot
  exact h (sub_eq_zero.mp hroot)

/-- Two distinct linear factors contribute two signs to the Moebius function. -/
theorem moeb_mul_two_irreducible {P Q d : Polynomial F} (hP : Irreducible P) (hQ : Irreducible Q)
    (hPQ : ¬ P ∣ Q) : moeb (P * Q * d) = if P ∣ d ∨ Q ∣ d then 0 else moeb d := by
  have hrel : IsRelPrime P Q := hP.isRelPrime_iff_not_dvd.mpr hPQ
  have hiff : P ∣ Q * d ↔ P ∣ d :=
    ⟨fun h => hrel.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h Q⟩
  rw [mul_assoc, moeb_mul_irreducible hP, moeb_mul_irreducible hQ, hiff]
  by_cases h1 : P ∣ d <;> by_cases h2 : Q ∣ d <;> simp [h1, h2]

/-- The Moebius mass of the `X`-coset of `b` in degree `k` with the multiples of both
`X - C a₁` and `X - C a₂` removed. -/
noncomputable def E2 (a1 a2 b : F) (k : ℕ) : ℤ :=
  ∑ J ∈ MD k, if J.eval 0 = b ∧ ¬ (X - C a1) ∣ J ∧ ¬ (X - C a2) ∣ J then moeb J else 0

/-- Peeling both linear factors out of a constant-term coset. -/
theorem sum_dvd_peel_two (a1 a2 b : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (h12 : a1 ≠ a2)
    (m : ℕ) (hm : 1 ≤ m) :
    (∑ J ∈ MD (m + 1),
        if J.eval 0 = b ∧ (X - C a1) ∣ J ∧ (X - C a2) ∣ J then moeb J else 0)
      = E2 a1 a2 (b * (a1 * a2)⁻¹) (m - 1) := by
  have hfilter : (∑ J ∈ MD (m + 1),
        if J.eval 0 = b ∧ (X - C a1) ∣ J ∧ (X - C a2) ∣ J then moeb J else 0)
      = ∑ J ∈ (MD (m + 1)).filter (fun J => (X - C a1) ∣ J),
          (if J.eval 0 = b ∧ (X - C a2) ∣ J then moeb J else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h0 : J.eval 0 = b <;> by_cases h1 : (X - C a1) ∣ J <;>
      by_cases h2 : (X - C a2) ∣ J <;> simp [h0, h1, h2]
  have hn1 : m + 1 = m + (X - C a1 : Polynomial F).natDegree := by rw [natDegree_X_sub_C]
  have hstep1 : (∑ J ∈ (MD (m + 1)).filter (fun J => (X - C a1) ∣ J),
        (if J.eval 0 = b ∧ (X - C a2) ∣ J then moeb J else 0))
      = ∑ J1 ∈ MD m, (if ((X - C a1) * J1).eval 0 = b ∧ (X - C a2) ∣ (X - C a1) * J1
          then moeb ((X - C a1) * J1) else 0) :=
    sum_filter_dvd_MD_eq hn1 (monic_X_sub_C a1) (X_sub_C_ne_zero a1) _
  have hrel : IsRelPrime (X - C a2 : Polynomial F) (X - C a1) :=
    (irreducible_X_sub_C a2).isRelPrime_iff_not_dvd.mpr (not_X_sub_C_dvd_X_sub_C h12.symm)
  have hcond : ∀ J1 : Polynomial F,
      ((X - C a2 : Polynomial F) ∣ (X - C a1) * J1) ↔ (X - C a2) ∣ J1 := by
    intro J1
    exact ⟨fun h => hrel.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h (X - C a1)⟩
  have hrew : (∑ J1 ∈ MD m, (if ((X - C a1) * J1).eval 0 = b ∧ (X - C a2) ∣ (X - C a1) * J1
          then moeb ((X - C a1) * J1) else 0))
      = ∑ J1 ∈ MD m, (if ((X - C a1) * J1).eval 0 = b ∧ (X - C a2) ∣ J1
          then moeb ((X - C a1) * J1) else 0) := by
    refine Finset.sum_congr rfl fun J1 _ => ?_
    rw [hcond J1]
  have hstep2 : (∑ J1 ∈ MD m, (if ((X - C a1) * J1).eval 0 = b ∧ (X - C a2) ∣ J1
          then moeb ((X - C a1) * J1) else 0))
      = ∑ J1 ∈ (MD m).filter (fun J1 => (X - C a2) ∣ J1),
          (if ((X - C a1) * J1).eval 0 = b then moeb ((X - C a1) * J1) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J1 _ => ?_
    by_cases h0 : ((X - C a1) * J1).eval 0 = b <;> by_cases h2 : (X - C a2) ∣ J1 <;>
      simp [h0, h2]
  have hn2 : m = (m - 1) + (X - C a2 : Polynomial F).natDegree := by
    rw [natDegree_X_sub_C]; omega
  have hstep3 : (∑ J1 ∈ (MD m).filter (fun J1 => (X - C a2) ∣ J1),
        (if ((X - C a1) * J1).eval 0 = b then moeb ((X - C a1) * J1) else 0))
      = ∑ K ∈ MD (m - 1), (if ((X - C a1) * ((X - C a2) * K)).eval 0 = b
          then moeb ((X - C a1) * ((X - C a2) * K)) else 0) :=
    sum_filter_dvd_MD_eq hn2 (monic_X_sub_C a2) (X_sub_C_ne_zero a2) _
  rw [hfilter, hstep1, hrew, hstep2, hstep3]
  unfold E2
  refine Finset.sum_congr rfl fun K _ => ?_
  have hne : a1 * a2 ≠ 0 := mul_ne_zero ha1 ha2
  have hiff : ((X - C a1) * ((X - C a2) * K)).eval 0 = b ↔ K.eval 0 = b * (a1 * a2)⁻¹ := by
    rw [eval_mul, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, zero_sub, zero_sub]
    constructor
    · intro h
      calc K.eval 0 = (a1 * a2)⁻¹ * ((a1 * a2) * K.eval 0) := by
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        _ = (a1 * a2)⁻¹ * (-a1 * (-a2 * K.eval 0)) := by ring
        _ = (a1 * a2)⁻¹ * b := by rw [h]
        _ = b * (a1 * a2)⁻¹ := mul_comm _ _
    · intro h
      calc -a1 * (-a2 * K.eval 0) = (a1 * a2) * K.eval 0 := by ring
        _ = (a1 * a2) * (b * (a1 * a2)⁻¹) := by rw [h]
        _ = b * ((a1 * a2) * (a1 * a2)⁻¹) := by ring
        _ = b := by rw [mul_inv_cancel₀ hne, mul_one]
  by_cases h0 : ((X - C a1) * ((X - C a2) * K)).eval 0 = b
  · rw [if_pos h0]
    have hC2 : K.eval 0 = b * (a1 * a2)⁻¹ := hiff.mp h0
    rw [← mul_assoc, moeb_mul_two_irreducible (irreducible_X_sub_C a1) (irreducible_X_sub_C a2)
      (not_X_sub_C_dvd_X_sub_C h12)]
    by_cases h1 : (X - C a1) ∣ K <;> by_cases h2 : (X - C a2) ∣ K
    · rw [if_pos (Or.inl h1), if_neg (fun h => h.2.1 h1)]
    · rw [if_pos (Or.inl h1), if_neg (fun h => h.2.1 h1)]
    · rw [if_pos (Or.inr h2), if_neg (fun h => h.2.2 h2)]
    · rw [if_neg (fun h => h.elim h1 h2), if_pos ⟨hC2, h1, h2⟩]
  · rw [if_neg h0]
    have hC2 : ¬ K.eval 0 = b * (a1 * a2)⁻¹ := mt hiff.mpr h0
    rw [if_neg (fun h => hC2 h.1)]

/-- In degree `1` no polynomial is divisible by two distinct linear factors. -/
theorem sum_dvd_peel_two_zero (a1 a2 b : F) (h12 : a1 ≠ a2) :
    (∑ J ∈ MD 1, if J.eval 0 = b ∧ (X - C a1) ∣ J ∧ (X - C a2) ∣ J then moeb J else 0) = 0 := by
  have hfilter : (∑ J ∈ MD 1,
        if J.eval 0 = b ∧ (X - C a1) ∣ J ∧ (X - C a2) ∣ J then moeb J else 0)
      = ∑ J ∈ (MD 1).filter (fun J => (X - C a1) ∣ J),
          (if J.eval 0 = b ∧ (X - C a2) ∣ J then moeb J else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h0 : J.eval 0 = b <;> by_cases h1 : (X - C a1) ∣ J <;>
      by_cases h2 : (X - C a2) ∣ J <;> simp [h0, h1, h2]
  have hn : 1 = 0 + (X - C a1 : Polynomial F).natDegree := by rw [natDegree_X_sub_C]
  rw [hfilter, sum_filter_dvd_MD_eq hn (monic_X_sub_C a1) (X_sub_C_ne_zero a1) _]
  rw [MD_zero, Finset.sum_singleton]
  have hnot : ¬ ((X - C a2 : Polynomial F) ∣ (X - C a1) * 1) := by
    rw [mul_one]; exact fun h => not_X_sub_C_dvd_X_sub_C h12.symm h
  rw [if_neg (fun h => hnot h.2)]

/-- The one-step recursion of `E2`: inclusion-exclusion over the two linear factors. -/
theorem E2_succ (a1 a2 b : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (h12 : a1 ≠ a2)
    (k : ℕ) (hk : 1 ≤ k) :
    E2 a1 a2 b (k + 1) = cosetSum (k + 1) b + AB a1 (b * (-a1)⁻¹) k + AB a2 (b * (-a2)⁻¹) k
      + E2 a1 a2 (b * (a1 * a2)⁻¹) (k - 1) := by
  have hsplit : E2 a1 a2 b (k + 1)
      = (∑ J ∈ MD (k + 1), if J.eval 0 = b then moeb J else 0)
        - (∑ J ∈ MD (k + 1), if J.eval 0 = b ∧ (X - C a1) ∣ J then moeb J else 0)
        - (∑ J ∈ MD (k + 1), if J.eval 0 = b ∧ (X - C a2) ∣ J then moeb J else 0)
        + (∑ J ∈ MD (k + 1),
            if J.eval 0 = b ∧ (X - C a1) ∣ J ∧ (X - C a2) ∣ J then moeb J else 0) := by
    unfold E2
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h0 : J.eval 0 = b <;> by_cases h1 : (X - C a1) ∣ J <;>
      by_cases h2 : (X - C a2) ∣ J <;> simp [h0, h1, h2]
  have hcos : (∑ J ∈ MD (k + 1), if J.eval 0 = b then moeb J else 0) = cosetSum (k + 1) b := by
    unfold cosetSum
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J.eval 0 = b
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hA1 : (∑ J ∈ MD (k + 1), if J.eval 0 = b ∧ (X - C a1) ∣ J then moeb J else 0)
      = -(AB a1 (b * (-a1)⁻¹) k) := by
    rw [← sum_dvd_peel a1 b ha1 k]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J.eval 0 = b ∧ (X - C a1) ∣ J
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hA2 : (∑ J ∈ MD (k + 1), if J.eval 0 = b ∧ (X - C a2) ∣ J then moeb J else 0)
      = -(AB a2 (b * (-a2)⁻¹) k) := by
    rw [← sum_dvd_peel a2 b ha2 k]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J.eval 0 = b ∧ (X - C a2) ∣ J
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hB : (∑ J ∈ MD (k + 1),
        if J.eval 0 = b ∧ (X - C a1) ∣ J ∧ (X - C a2) ∣ J then moeb J else 0)
      = E2 a1 a2 (b * (a1 * a2)⁻¹) (k - 1) := sum_dvd_peel_two a1 a2 b ha1 ha2 h12 k hk
  rw [hsplit, hcos, hA1, hA2, hB]
  ring

theorem E2_one (a1 a2 b : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (h12 : a1 ≠ a2) :
    E2 a1 a2 b 1 = cosetSum 1 b + AB a1 (b * (-a1)⁻¹) 0 + AB a2 (b * (-a2)⁻¹) 0 := by
  have hsplit : E2 a1 a2 b 1
      = (∑ J ∈ MD 1, if J.eval 0 = b then moeb J else 0)
        - (∑ J ∈ MD 1, if J.eval 0 = b ∧ (X - C a1) ∣ J then moeb J else 0)
        - (∑ J ∈ MD 1, if J.eval 0 = b ∧ (X - C a2) ∣ J then moeb J else 0)
        + (∑ J ∈ MD 1,
            if J.eval 0 = b ∧ (X - C a1) ∣ J ∧ (X - C a2) ∣ J then moeb J else 0) := by
    unfold E2
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h0 : J.eval 0 = b <;> by_cases h1 : (X - C a1) ∣ J <;>
      by_cases h2 : (X - C a2) ∣ J <;> simp [h0, h1, h2]
  have hcos : (∑ J ∈ MD 1, if J.eval 0 = b then moeb J else 0) = cosetSum 1 b := by
    unfold cosetSum
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J.eval 0 = b
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hA1 : (∑ J ∈ MD 1, if J.eval 0 = b ∧ (X - C a1) ∣ J then moeb J else 0)
      = -(AB a1 (b * (-a1)⁻¹) 0) := by
    rw [← sum_dvd_peel a1 b ha1 0]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J.eval 0 = b ∧ (X - C a1) ∣ J
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hA2 : (∑ J ∈ MD 1, if J.eval 0 = b ∧ (X - C a2) ∣ J then moeb J else 0)
      = -(AB a2 (b * (-a2)⁻¹) 0) := by
    rw [← sum_dvd_peel a2 b ha2 0]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : J.eval 0 = b ∧ (X - C a2) ∣ J
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  have hB : (∑ J ∈ MD 1,
        if J.eval 0 = b ∧ (X - C a1) ∣ J ∧ (X - C a2) ∣ J then moeb J else 0) = 0 :=
    sum_dvd_peel_two_zero a1 a2 b h12
  rw [hsplit, hcos, hA1, hA2, hB]
  ring

/-- The correction term of the multi-linear law: the number of `j` in `0..k` with
`b = (-a₁) ^ (k - j) * (-a₂) ^ j`. -/
noncomputable def corr (a1 a2 b : F) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), if b = (-a1) ^ (k - j) * (-a2) ^ j then 1 else 0

theorem corr_step (a1 a2 b : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (k j : ℕ) (hk : 1 ≤ k) (hj : j < k) :
    (b = (-a1) ^ (k - j) * (-a2) ^ (j + 1)) ↔
      (b * (a1 * a2)⁻¹ = (-a1) ^ (k - 1 - j) * (-a2) ^ j) := by
  have hne : a1 * a2 ≠ 0 := mul_ne_zero ha1 ha2
  have hrew : (-a1 : F) ^ (k - j) * (-a2) ^ (j + 1)
      = (-a1) ^ (k - 1 - j) * (-a2) ^ j * (a1 * a2) := by
    have hk1 : k - j = (k - 1 - j) + 1 := by omega
    rw [hk1, pow_succ, pow_succ]
    ring
  rw [hrew]
  constructor
  · intro h
    calc b * (a1 * a2)⁻¹
        = ((-a1) ^ (k - 1 - j) * (-a2) ^ j * (a1 * a2)) * (a1 * a2)⁻¹ := by rw [← h]
      _ = ((-a1) ^ (k - 1 - j) * (-a2) ^ j) * ((a1 * a2) * (a1 * a2)⁻¹) := by ring
      _ = (-a1) ^ (k - 1 - j) * (-a2) ^ j := by rw [mul_inv_cancel₀ hne, mul_one]
  · intro h
    calc b = b * (a1 * a2)⁻¹ * (a1 * a2) := by
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = ((-a1) ^ (k - 1 - j) * (-a2) ^ j) * (a1 * a2) := by rw [h]

theorem corr_succ (a1 a2 b : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    corr a1 a2 b (k + 1) = (if b = (-a1) ^ (k + 1) then 1 else 0)
      + corr a1 a2 (b * (a1 * a2)⁻¹) (k - 1) + (if b = (-a2) ^ (k + 1) then 1 else 0) := by
  unfold corr
  have hsplit : (∑ j ∈ Finset.range (k + 2),
        if b = (-a1) ^ (k + 1 - j) * (-a2) ^ j then (1 : ℤ) else 0)
      = (∑ j ∈ Finset.range k, if b = (-a1) ^ (k + 1 - (j + 1)) * (-a2) ^ (j + 1)
          then (1 : ℤ) else 0)
        + (if b = (-a1) ^ (k + 1 - (k + 1)) * (-a2) ^ (k + 1) then (1 : ℤ) else 0)
        + (if b = (-a1) ^ (k + 1 - 0) * (-a2) ^ 0 then (1 : ℤ) else 0) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
  rw [hsplit]
  have hmid : (∑ j ∈ Finset.range k, if b = (-a1) ^ (k + 1 - (j + 1)) * (-a2) ^ (j + 1)
          then (1 : ℤ) else 0)
      = ∑ j ∈ Finset.range k,
          if b * (a1 * a2)⁻¹ = (-a1) ^ (k - 1 - j) * (-a2) ^ j then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hsub : k + 1 - (j + 1) = k - j := by omega
    rw [hsub]
    by_cases h : b = (-a1) ^ (k - j) * (-a2) ^ (j + 1)
    · rw [if_pos h, if_pos ((corr_step a1 a2 b ha1 ha2 k j hk hj_lt).mp h)]
    · rw [if_neg h, if_neg (mt (corr_step a1 a2 b ha1 ha2 k j hk hj_lt).mpr h)]
  have hend : (if b = (-a1) ^ (k + 1 - (k + 1)) * (-a2) ^ (k + 1) then (1 : ℤ) else 0)
      = if b = (-a2) ^ (k + 1) then 1 else 0 := by
    rw [Nat.sub_self, pow_zero, one_mul]
  have hbeg : (if b = (-a1) ^ (k + 1 - 0) * (-a2) ^ 0 then (1 : ℤ) else 0)
      = if b = (-a1) ^ (k + 1) then 1 else 0 := by
    rw [Nat.sub_zero, pow_zero, mul_one]
  rw [hmid, hend, hbeg]
  have hrange : Finset.range (k - 1 + 1) = Finset.range k := by
    have : k - 1 + 1 = k := by omega
    rw [this]
  rw [← hrange]
  ring

theorem tri_step (m : ℕ) : (m + 2) * (m + 3) / 2 = m * (m + 1) / 2 + (2 * m + 3) := by
  have hev : 2 ∣ m * (m + 1) :=
    Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp (Nat.even_mul_succ_self m))
  obtain ⟨q, hq⟩ := hev
  have h : (m + 2) * (m + 3) = 2 * (q + (2 * m + 3)) := by
    calc (m + 2) * (m + 3) = m * (m + 1) + 2 * (2 * m + 3) := by ring
      _ = 2 * q + 2 * (2 * m + 3) := by rw [hq]
      _ = 2 * (q + (2 * m + 3)) := by ring
  rw [h, Nat.mul_div_cancel_left _ (by omega), hq, Nat.mul_div_cancel_left _ (by omega)]

theorem mul_inv_neg_pow_iff (a b : F) (ha : a ≠ 0) (k : ℕ) :
    (b * (-a)⁻¹ = (-a) ^ k) ↔ (b = (-a) ^ (k + 1)) := by
  have hne : -a ≠ 0 := neg_ne_zero.mpr ha
  constructor
  · intro h
    calc b = b * (-a)⁻¹ * (-a) := by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = (-a) ^ k * (-a) := by rw [h]
      _ = (-a) ^ (k + 1) := (pow_succ (-a) k).symm
  · intro h
    calc b * (-a)⁻¹ = (-a) ^ (k + 1) * (-a)⁻¹ := by rw [← h]
      _ = (-a) ^ k * ((-a) * (-a)⁻¹) := by rw [pow_succ, mul_assoc]
      _ = (-a) ^ k := by rw [mul_inv_cancel₀ hne, mul_one]

/-- **Multi-linear closed form.** For `a₁ ≠ a₂`, `a₁, a₂, b ≠ 0` the `X`-coset of `b` in
degree `k` with both linear factors removed has Moebius mass
`-k (k + 1) / 2 + #{j ≤ k : b = (-a₁) ^ (k - j) (-a₂) ^ j}`. -/
theorem E2_eq (a1 a2 : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (h12 : a1 ≠ a2) :
    ∀ (k : ℕ) (b : F), b ≠ 0 →
      E2 a1 a2 b k = -(((k * (k + 1) / 2 : ℕ) : ℤ)) + corr a1 a2 b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro b hb
    have hnd1 : ¬ (X - C a1 : Polynomial F) ∣ 1 := by
      intro h
      have h2 := natDegree_le_of_dvd h one_ne_zero
      rw [natDegree_X_sub_C, natDegree_one] at h2
      omega
    have hnd2 : ¬ (X - C a2 : Polynomial F) ∣ 1 := by
      intro h
      have h3 := natDegree_le_of_dvd h one_ne_zero
      rw [natDegree_X_sub_C, natDegree_one] at h3
      omega
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · unfold E2 corr
      rw [MD_zero, Finset.sum_singleton, Finset.sum_range_one, eval_one]
      rw [Nat.sub_zero, pow_zero, pow_zero, mul_one, Nat.zero_mul, Nat.zero_div]
      by_cases hb1 : b = 1
      · rw [if_pos ⟨hb1.symm, hnd1, hnd2⟩, if_pos hb1, moeb_one]
        simp
      · rw [if_neg (fun h => hb1 h.1.symm), if_neg hb1]
        simp
    · by_cases hk1 : k = 1
      · subst hk1
        rw [E2_one a1 a2 b ha1 ha2 h12, cosetSum_eq_neg_one 1 (by omega) b hb,
          AB_eq a1 ha1 0 (b * (-a1)⁻¹) (mul_ne_zero hb (inv_ne_zero (neg_ne_zero.mpr ha1))),
          AB_eq a2 ha2 0 (b * (-a2)⁻¹) (mul_ne_zero hb (inv_ne_zero (neg_ne_zero.mpr ha2)))]
        unfold corr
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have hc1 : (if b = (-a1) ^ (1 - 0) * (-a2) ^ 0 then (1 : ℤ) else 0)
            = if b = -a1 then 1 else 0 := by
          rw [Nat.sub_zero, pow_one, pow_zero, mul_one]
        have hc2 : (if b = (-a1) ^ (1 - 1) * (-a2) ^ 1 then (1 : ℤ) else 0)
            = if b = -a2 then 1 else 0 := by
          rw [Nat.sub_self, pow_zero, one_mul, pow_one]
        rw [hc1, hc2]
        have k1 := mul_inv_neg_pow_iff a1 b ha1 0
        have k2 := mul_inv_neg_pow_iff a2 b ha2 0
        rw [Nat.zero_add, pow_one] at k1
        rw [Nat.zero_add, pow_one] at k2
        by_cases e1 : b = -a1 <;> by_cases e2 : b = -a2
        · rw [if_pos (k1.mpr e1), if_pos e1, if_pos (k2.mpr e2), if_pos e2]; omega
        · rw [if_pos (k1.mpr e1), if_pos e1, if_neg (mt k2.mp e2), if_neg e2]; omega
        · rw [if_neg (mt k1.mp e1), if_neg e1, if_pos (k2.mpr e2), if_pos e2]; omega
        · rw [if_neg (mt k1.mp e1), if_neg e1, if_neg (mt k2.mp e2), if_neg e2]; omega
      · have hk2 : 2 ≤ k := by omega
        have hrec := E2_succ a1 a2 b ha1 ha2 h12 (k - 1) (by omega)
        have hidx : k - 1 + 1 = k := by omega
        have hsub : k - 1 - 1 = k - 2 := by omega
        rw [hidx, hsub] at hrec
        rw [hrec, cosetSum_eq_neg_one k (by omega) b hb,
          AB_eq a1 ha1 (k - 1) (b * (-a1)⁻¹) (mul_ne_zero hb (inv_ne_zero (neg_ne_zero.mpr ha1))),
          AB_eq a2 ha2 (k - 1) (b * (-a2)⁻¹) (mul_ne_zero hb (inv_ne_zero (neg_ne_zero.mpr ha2))),
          ih (k - 2) (by omega) (b * (a1 * a2)⁻¹)
            (mul_ne_zero hb (inv_ne_zero (mul_ne_zero ha1 ha2)))]
        have hcs := corr_succ a1 a2 b ha1 ha2 (k - 1) (by omega)
        rw [hidx, hsub] at hcs
        rw [hcs]
        have k1 := mul_inv_neg_pow_iff a1 b ha1 (k - 1)
        have k2 := mul_inv_neg_pow_iff a2 b ha2 (k - 1)
        rw [hidx] at k1
        rw [hidx] at k2
        have htri : ((k - 2) * (k - 2 + 1) / 2 : ℕ) + (2 * (k - 2) + 3) = (k * (k + 1) / 2 : ℕ) := by
          have hstep := tri_step (k - 2)
          have hm : k * (k + 1) = ((k - 2) + 2) * ((k - 2) + 3) := by
            have hk : k = (k - 2) + 2 := by omega
            have hk1 : k + 1 = (k - 2) + 3 := by omega
            rw [hk1]
            exact congrArg (fun t => t * ((k - 2) + 3)) hk
          rw [hm]
          exact hstep.symm
        have hcast : (((k - 2) * (k - 2 + 1) / 2 : ℕ) : ℤ) + ((2 * (k - 2) + 3 : ℕ) : ℤ)
            = (((k * (k + 1) / 2 : ℕ)) : ℤ) := by
          rw [← Nat.cast_add, htri]
        have hz : ((2 * (k - 2) + 3 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        have hidx2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
        by_cases e1 : b = (-a1) ^ k <;> by_cases e2 : b = (-a2) ^ k
        · rw [if_pos (k1.mpr e1), if_pos e1, if_pos (k2.mpr e2), if_pos e2]; linarith
        · rw [if_pos (k1.mpr e1), if_pos e1, if_neg (mt k2.mp e2), if_neg e2]; linarith
        · rw [if_neg (mt k1.mp e1), if_neg e1, if_pos (k2.mpr e2), if_pos e2]; linarith
        · rw [if_neg (mt k1.mp e1), if_neg e1, if_neg (mt k2.mp e2), if_neg e2]; linarith

theorem not_X_dvd_C_mul_two (a1 a2 b : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hb : b ≠ 0) :
    ¬ (X : Polynomial F) ∣ C b * ((X - C a1) * (X - C a2)) := by
  intro h
  have h1 : (C b * ((X - C a1) * (X - C a2)) : Polynomial F).coeff 0 = 0 := X_dvd_iff.mp h
  rw [mul_coeff_zero, coeff_C_zero, mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero,
    coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, zero_sub] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact hb h2
  · rcases mul_eq_zero.mp h2 with h3 | h3
    · exact ha1 (neg_eq_zero.mp h3)
    · exact ha2 (neg_eq_zero.mp h3)

/-- **Double second peeling step** for the multi-linear modulus. -/
theorem sum_moebius_second_peel_two (a1 a2 b : F) (h12 : a1 ≠ a2) (m : ℕ) (hm : 2 ≤ m) :
    (∑ g ∈ MD m, if X * ((X - C a1) * (X - C a2)) ∣ g - C b * ((X - C a1) * (X - C a2))
        then moeb g else 0)
      = E2 a1 a2 b (m - 2) := by
  have hkey : ∀ g : Polynomial F,
      X * ((X - C a1) * (X - C a2)) ∣ g - C b * ((X - C a1) * (X - C a2)) → (X - C a1) ∣ g := by
    intro g h
    have h1 : (X - C a1 : Polynomial F) ∣ X * ((X - C a1) * (X - C a2)) := by
      have hr : (X : Polynomial F) * ((X - C a1) * (X - C a2))
          = (X - C a1) * (X * (X - C a2)) := by ring
      rw [hr]; exact dvd_mul_right _ _
    have h2 : (X - C a1 : Polynomial F) ∣ g - C b * ((X - C a1) * (X - C a2)) := dvd_trans h1 h
    have h3 : (X - C a1 : Polynomial F) ∣ C b * ((X - C a1) * (X - C a2)) := by
      have hr : C b * ((X - C a1) * (X - C a2)) = (X - C a1) * (C b * (X - C a2)) := by ring
      rw [hr]; exact dvd_mul_right _ _
    have h4 := dvd_add h2 h3
    rwa [sub_add_cancel] at h4
  have hA : (∑ g ∈ MD m,
        if X * ((X - C a1) * (X - C a2)) ∣ g - C b * ((X - C a1) * (X - C a2))
          then moeb g else 0)
      = ∑ g ∈ (MD m).filter (fun g => (X - C a1) ∣ g),
          (if X * ((X - C a1) * (X - C a2)) ∣ g - C b * ((X - C a1) * (X - C a2))
            then moeb g else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : (X - C a1) ∣ g
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey g) h)]
  have hn1 : m = (m - 1) + (X - C a1 : Polynomial F).natDegree := by
    rw [natDegree_X_sub_C]; omega
  have hB : (∑ g ∈ (MD m).filter (fun g => (X - C a1) ∣ g),
        (if X * ((X - C a1) * (X - C a2)) ∣ g - C b * ((X - C a1) * (X - C a2))
          then moeb g else 0))
      = ∑ J1 ∈ MD (m - 1),
          (if X * ((X - C a1) * (X - C a2)) ∣ (X - C a1) * J1 - C b * ((X - C a1) * (X - C a2))
            then moeb ((X - C a1) * J1) else 0) :=
    sum_filter_dvd_MD_eq hn1 (monic_X_sub_C a1) (X_sub_C_ne_zero a1) _
  have hC : (∑ J1 ∈ MD (m - 1),
        (if X * ((X - C a1) * (X - C a2)) ∣ (X - C a1) * J1 - C b * ((X - C a1) * (X - C a2))
          then moeb ((X - C a1) * J1) else 0))
      = ∑ J1 ∈ MD (m - 1),
          (if X * (X - C a2) ∣ J1 - C b * (X - C a2) then moeb ((X - C a1) * J1) else 0) := by
    refine Finset.sum_congr rfl fun J1 _ => ?_
    have hiff : X * ((X - C a1) * (X - C a2)) ∣ (X - C a1) * J1 - C b * ((X - C a1) * (X - C a2))
        ↔ X * (X - C a2) ∣ J1 - C b * (X - C a2) := by
      have hrew : (X - C a1) * J1 - C b * ((X - C a1) * (X - C a2))
          = (X - C a1) * (J1 - C b * (X - C a2)) := by ring
      have hrew2 : (X : Polynomial F) * ((X - C a1) * (X - C a2))
          = (X - C a1) * (X * (X - C a2)) := by ring
      rw [hrew, hrew2, mul_dvd_mul_iff_left (X_sub_C_ne_zero a1)]
    rw [hiff]
  have hkey2 : ∀ J1 : Polynomial F,
      X * (X - C a2) ∣ J1 - C b * (X - C a2) → (X - C a2) ∣ J1 := by
    intro J1 h
    have h1 : (X - C a2 : Polynomial F) ∣ X * (X - C a2) := by
      rw [mul_comm]; exact dvd_mul_right _ _
    have h2 : (X - C a2 : Polynomial F) ∣ J1 - C b * (X - C a2) := dvd_trans h1 h
    have h3 : (X - C a2 : Polynomial F) ∣ C b * (X - C a2) := by
      rw [mul_comm]; exact dvd_mul_right _ _
    have h4 := dvd_add h2 h3
    rwa [sub_add_cancel] at h4
  have hD : (∑ J1 ∈ MD (m - 1),
        (if X * (X - C a2) ∣ J1 - C b * (X - C a2) then moeb ((X - C a1) * J1) else 0))
      = ∑ J1 ∈ (MD (m - 1)).filter (fun J1 => (X - C a2) ∣ J1),
          (if X * (X - C a2) ∣ J1 - C b * (X - C a2) then moeb ((X - C a1) * J1) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun J1 _ => ?_
    by_cases h : (X - C a2) ∣ J1
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey2 J1) h)]
  have hn2 : m - 1 = (m - 2) + (X - C a2 : Polynomial F).natDegree := by
    rw [natDegree_X_sub_C]; omega
  have hE : (∑ J1 ∈ (MD (m - 1)).filter (fun J1 => (X - C a2) ∣ J1),
        (if X * (X - C a2) ∣ J1 - C b * (X - C a2) then moeb ((X - C a1) * J1) else 0))
      = ∑ K ∈ MD (m - 2),
          (if X * (X - C a2) ∣ (X - C a2) * K - C b * (X - C a2)
            then moeb ((X - C a1) * ((X - C a2) * K)) else 0) :=
    sum_filter_dvd_MD_eq hn2 (monic_X_sub_C a2) (X_sub_C_ne_zero a2) _
  rw [hA, hB, hC, hD, hE]
  unfold E2
  refine Finset.sum_congr rfl fun K _ => ?_
  have hiff : X * (X - C a2) ∣ (X - C a2) * K - C b * (X - C a2) ↔ X ∣ K - C b := by
    have hrew : (X - C a2) * K - C b * (X - C a2) = (X - C a2) * (K - C b) := by ring
    have hrew2 : (X : Polynomial F) * (X - C a2) = (X - C a2) * X := by ring
    rw [hrew, hrew2, mul_dvd_mul_iff_left (X_sub_C_ne_zero a2)]
  rw [hiff]
  by_cases h0 : X ∣ K - C b
  · rw [if_pos h0]
    have hC2 : K.eval 0 = b := (X_dvd_sub_C_iff b K).mp h0
    rw [← mul_assoc, moeb_mul_two_irreducible (irreducible_X_sub_C a1)
      (irreducible_X_sub_C a2) (not_X_sub_C_dvd_X_sub_C h12)]
    by_cases h1 : (X - C a1) ∣ K <;> by_cases h2 : (X - C a2) ∣ K
    · rw [if_pos (Or.inl h1), if_neg (fun h => h.2.1 h1)]
    · rw [if_pos (Or.inl h1), if_neg (fun h => h.2.1 h1)]
    · rw [if_pos (Or.inr h2), if_neg (fun h => h.2.2 h2)]
    · rw [if_neg (fun h => h.elim h1 h2), if_pos ⟨hC2, h1, h2⟩]
  · rw [if_neg h0]
    have hC2 : ¬ K.eval 0 = b := mt (X_dvd_sub_C_iff b K).mpr h0
    rw [if_neg (fun h => hC2 h.1)]

/-- **Multi-linear mixed coset law.** For `a₁ ≠ a₂`, `a₁, a₂, b ≠ 0` and `n ≥ 3` the coset
`b * X * (X - a₁) * (X - a₂)` of the modulus `X ^ 2 * (X - a₁) * (X - a₂)` has Moebius mass
`(n - 3)(n - 2) / 2 - #{j ≤ n - 3 : b = (-a₁) ^ (n - 3 - j) (-a₂) ^ j}`. -/
theorem sum_moebius_multilinear (a1 a2 b : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (h12 : a1 ≠ a2)
    (hb : b ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    (∑ d ∈ MD n, if X ^ 2 * ((X - C a1) * (X - C a2)) ∣
        d - C b * X * ((X - C a1) * (X - C a2)) then moeb d else 0)
      = -(E2 a1 a2 b (n - 3)) := by
  have h := sum_moebius_mixed_dilation (F := F) (X : Polynomial F) ((X - C a1) * (X - C a2))
    monic_X irreducible_X (C b * ((X - C a1) * (X - C a2)))
    (not_X_dvd_C_mul_two a1 a2 b ha1 ha2 hb) 2 n (by omega) (by rw [natDegree_X]; omega)
  have h2 : n - (X : Polynomial F).natDegree = n - 1 := by rw [natDegree_X]
  rw [h2] at h
  have h3 : X ^ (2 - 1) * ((X - C a1) * (X - C a2))
      = (X : Polynomial F) * ((X - C a1) * (X - C a2)) := by
    rw [show 2 - 1 = 1 by rfl, pow_one]
  rw [h3] at h
  have h4 : C b * X * ((X - C a1) * (X - C a2))
      = (X : Polynomial F) * (C b * ((X - C a1) * (X - C a2))) := by ring
  rw [h4, h]
  have hpeel := sum_moebius_second_peel_two a1 a2 b h12 (n - 1) (by omega)
  rw [hpeel]
  have hsub : n - 1 - 2 = n - 3 := by omega
  rw [hsub]

theorem sum_moebius_multilinear_filter (a1 a2 b : F) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (h12 : a1 ≠ a2) (hb : b ≠ 0) (n : ℕ) (hn : 3 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => X ^ 2 * ((X - C a1) * (X - C a2)) ∣
          polyOf n c - C b * X * ((X - C a1) * (X - C a2)))
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      = (((n - 3) * (n - 2) / 2 : ℕ) : ℤ) -
          ∑ j ∈ Finset.range (n - 2),
            (if b = (-a1) ^ (n - 3 - j) * (-a2) ^ j then (1 : ℤ) else 0) := by
  rw [← sum_MD_filter_bridge n (fun d : Polynomial F =>
      X ^ 2 * ((X - C a1) * (X - C a2)) ∣ d - C b * X * ((X - C a1) * (X - C a2)))]
  rw [sum_moebius_multilinear a1 a2 b ha1 ha2 h12 hb n hn,
    E2_eq a1 a2 ha1 ha2 h12 (n - 3) b hb]
  unfold corr
  have hsub : n - 3 + 1 = n - 2 := by omega
  rw [hsub]
  ring

end MultiLinear

/-! ## Task 4 - the cubic prime power `(X ^ 3 + X + 1) ^ 2` over `F_2[T]` -/

section CubicPrimePower

theorem natDegree_X_add_one : (X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by
  rw [← C_1, natDegree_X_add_C]

theorem X_add_one_ne_zero : (X + 1 : Polynomial (ZMod 2)) ≠ 0 := by
  intro h
  have h1 : (X + 1 : Polynomial (ZMod 2)).natDegree = 1 := natDegree_X_add_one
  rw [h, natDegree_zero] at h1
  omega

theorem natDegree_X_cube_add_X_add_one :
    (X ^ 3 + X + 1 : Polynomial (ZMod 2)).natDegree = 3 := by compute_degree!

theorem monic_X_cube_add_X_add_one : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).Monic := by
  have h : (X ^ 3 + X + 1 : Polynomial (ZMod 2)) = X ^ 3 + (X + 1) := by ring
  rw [h]
  refine Monic.add_of_left (monic_X_pow 3) ?_
  rw [degree_eq_natDegree X_add_one_ne_zero, natDegree_X_add_one, degree_X_pow]
  simp

theorem irreducible_X_cube_add_X_add_one :
    Irreducible (X ^ 3 + X + 1 : Polynomial (ZMod 2)) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [Finset.mem_Icc, natDegree_X_cube_add_X_add_one]
    omega
  · intro x
    have hx : x = 0 ∨ x = 1 := by decide +revert
    rcases hx with rfl | rfl
    · intro h
      have hev : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).eval 0 = 1 := by simp
      rw [IsRoot.def, hev] at h
      exact absurd h (by decide)
    · intro h
      have hev : (X ^ 3 + X + 1 : Polynomial (ZMod 2)).eval 1 = 1 := by simp; decide
      rw [IsRoot.def, hev] at h
      exact absurd h (by decide)

/-- **Cubic prime-power non-unit law.** For a monic irreducible `P` of degree `3` over `F_2`
and `n ≥ 4`, the Moebius mass of the stratum `v_P(F) = 1` equals `-1` for `n ≡ 0`, `2` for
`n ≡ 1` and `0` for `n ≡ 2` modulo `3`. -/
theorem sum_moebius_f2_cubic_stratum (P : Polynomial (ZMod 2)) (hPm : P.Monic)
    (hPi : Irreducible P) (hd : P.natDegree = 3) (n : ℕ) (hn : 4 ≤ n) :
    (∑ d ∈ MD (F := ZMod 2) n, if P ∣ d then moeb d else 0)
      - (∑ d ∈ MD (F := ZMod 2) n, if P ^ 2 ∣ d then moeb d else 0)
      = if 3 ∣ n then (-1 : ℤ) else if 3 ∣ n - 1 then 2 else 0 := by
  have h := sum_moebius_prime_power_nonunit_stratum (F := ZMod 2) P hPm hPi n
    (by rw [hd]; omega)
  have hcard : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  rw [hd, hcard] at h
  rw [h]
  by_cases h1 : 3 ∣ n
  · rw [if_pos h1]
    obtain ⟨t, ht⟩ := h1
    have ha : 3 ∣ n - 3 := ⟨t - 1, by omega⟩
    have hb : ¬ 3 ∣ n - 3 - 1 := by
      rintro ⟨s, hs⟩
      have hbad : (1 : ℕ) = 0 := by omega
      exact Nat.one_ne_zero hbad
    rw [if_pos ha, if_neg hb]
    ring
  · rw [if_neg h1]
    by_cases h2 : 3 ∣ n - 1
    · rw [if_pos h2]
      obtain ⟨t, ht⟩ := h2
      have ha : ¬ 3 ∣ n - 3 := by
        rintro ⟨s, hs⟩
        have hbad : (1 : ℕ) = 0 := by omega
        exact Nat.one_ne_zero hbad
      have hb : 3 ∣ n - 3 - 1 := ⟨t - 1, by omega⟩
      rw [if_neg ha, if_pos hb]
      ring
    · rw [if_neg h2]
      have ha : ¬ 3 ∣ n - 3 := by
        rintro ⟨s, hs⟩
        have hbad : (1 : ℕ) = 0 := by omega
        exact Nat.one_ne_zero hbad
      have hb : ¬ 3 ∣ n - 3 - 1 := by
        rintro ⟨s, hs⟩
        have hbad : (1 : ℕ) = 0 := by omega
        exact Nat.one_ne_zero hbad
      rw [if_neg ha, if_neg hb]
      ring

theorem sum_moebius_f2_cubic_stratum_filter (n : ℕ) (hn : 4 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => (X ^ 3 + X + 1 : Polynomial (ZMod 2)) ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      - (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => (X ^ 3 + X + 1 : Polynomial (ZMod 2)) ^ 2 ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      = if 3 ∣ n then (-1 : ℤ) else if 3 ∣ n - 1 then 2 else 0 := by
  have h := sum_moebius_f2_cubic_stratum (X ^ 3 + X + 1 : Polynomial (ZMod 2))
    monic_X_cube_add_X_add_one irreducible_X_cube_add_X_add_one natDegree_X_cube_add_X_add_one
    n hn
  rw [← sum_MD_filter_bridge n (fun d : Polynomial (ZMod 2) =>
        (X ^ 3 + X + 1 : Polynomial (ZMod 2)) ∣ d),
    ← sum_MD_filter_bridge n (fun d : Polynomial (ZMod 2) =>
        (X ^ 3 + X + 1 : Polynomial (ZMod 2)) ^ 2 ∣ d)]
  exact h

end CubicPrimePower

/-! ## Tasks 5 and 6 - the Liouville function on mixed prime-power cosets -/

section Lambda

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Liouville function of the polynomial UFD, `(-1)` to the number of irreducible
factors counted with multiplicity. -/
noncomputable def liou (p : Polynomial F) : ℤ :=
  (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card

theorem liou_mul_irreducible {P g : Polynomial F} (hPi : Irreducible P) (hg : g ≠ 0) :
    liou (P * g) = -liou g := by
  unfold liou
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hPi.ne_zero hg,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hPi]
  simp only [Multiset.card_add, Multiset.card_singleton]
  rw [pow_add, pow_one]
  ring

/-- One peeling step for the Liouville coset sum on a mixed modulus: no coprimality
condition is needed, the factor `P` simply contributes one sign. -/
theorem sum_liou_mixed_peel (P R : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
    (e n : ℕ) (u : Polynomial F) (hn : P.natDegree ≤ n) :
    (∑ d ∈ MD n, if P ^ (e + 1) * R ∣ d - P * u then liou d else 0)
      = -(∑ g ∈ MD (n - P.natDegree), if P ^ e * R ∣ g - u then liou g else 0) := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hPdiv : P ∣ P ^ (e + 1) * R := dvd_mul_of_dvd_left (dvd_X_pow_one P e) R
  have hkey : ∀ d : Polynomial F, P ^ (e + 1) * R ∣ d - P * u → P ∣ d := by
    intro d h
    have h1 : P ∣ d - P * u := dvd_trans hPdiv h
    have h2 : P ∣ P * u := dvd_mul_right P u
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    refine ⟨k + l, ?_⟩
    calc d = (d - P * u) + P * u := by ring
      _ = P * k + P * l := by rw [hk, hl]
      _ = P * (k + l) := by ring
  have hA : (∑ d ∈ MD n, if P ^ (e + 1) * R ∣ d - P * u then liou d else 0)
      = ∑ d ∈ (MD n).filter (fun d => P ∣ d),
          (if P ^ (e + 1) * R ∣ d - P * u then liou d else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : P ∣ d
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey d) h)]
  have hn' : n = (n - P.natDegree) + P.natDegree := by omega
  have hB : (∑ d ∈ (MD n).filter (fun d => P ∣ d),
        (if P ^ (e + 1) * R ∣ d - P * u then liou d else 0))
      = ∑ g ∈ MD (n - P.natDegree),
          (if P ^ (e + 1) * R ∣ P * g - P * u then liou (P * g) else 0) :=
    sum_filter_dvd_MD_eq hn' hPm hP0 _
  have hC : (∑ g ∈ MD (n - P.natDegree),
        (if P ^ (e + 1) * R ∣ P * g - P * u then liou (P * g) else 0))
      = ∑ g ∈ MD (n - P.natDegree),
          (if P ^ e * R ∣ g - u then liou (P * g) else 0) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hiff : P ^ (e + 1) * R ∣ P * g - P * u ↔ P ^ e * R ∣ g - u := by
      have hsub : P * g - P * u = P * (g - u) := by ring
      have hpow : P ^ (e + 1) * R = P * (P ^ e * R) := by
        rw [pow_succ]; ring
      rw [hsub, hpow, mul_dvd_mul_iff_left hP0]
    rw [hiff]
  have hD : (∑ g ∈ MD (n - P.natDegree),
        (if P ^ e * R ∣ g - u then liou (P * g) else 0))
      = -(∑ g ∈ MD (n - P.natDegree), if P ^ e * R ∣ g - u then liou g else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg0 : g ≠ 0 := (mem_MD.mp hg).1.ne_zero
    rw [liou_mul_irreducible hPi hg0]
    by_cases h : P ^ e * R ∣ g - u <;> simp [h]
  rw [hA, hB, hC, hD]

/-- **Mixed Liouville dilation law.** For `0 ≤ k ≤ e` the `P ^ e * R`-coset of `P ^ k * u`
transports the Liouville sum of the `P ^ (e - k) * R`-coset of `u` with the sign `(-1) ^ k`. -/
theorem sum_liou_mixed_dilate (P R : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (k : ℕ) (e n : ℕ) (u : Polynomial F), k ≤ e → k * P.natDegree ≤ n →
      (∑ d ∈ MD n, if P ^ e * R ∣ d - P ^ k * u then liou d else 0)
        = (-1) ^ k * (∑ g ∈ MD (n - k * P.natDegree),
            if P ^ (e - k) * R ∣ g - u then liou g else 0) := by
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
    have hpeel := sum_liou_mixed_peel P R hPm hPi (e - 1) n (P ^ k * u) hd1
    have hrew : P * (P ^ k * u) = P ^ (k + 1) * u := by ring
    have heq : e - 1 + 1 = e := by omega
    rw [hrew, heq] at hpeel
    have hle : k * P.natDegree ≤ n - P.natDegree := by omega
    rw [hpeel, ih (e - 1) (n - P.natDegree) u (by omega) hle]
    have hidx : n - P.natDegree - k * P.natDegree = n - (k + 1) * P.natDegree := by omega
    have hexp : e - 1 - k = e - (k + 1) := by omega
    rw [hidx, hexp, pow_succ]
    ring

/-- The Moebius sum of a coset whose residue is divisible by `P ^ 2` vanishes term by term. -/
theorem sum_moebius_mixed_square_coset (P R : Polynomial F) (hPi : Irreducible P)
    (e k n : ℕ) (hk : 2 ≤ k) (hke : k ≤ e) (u : Polynomial F) :
    (∑ d ∈ MD n, if P ^ e * R ∣ d - P ^ k * u then moeb d else 0) = 0 := by
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs with h
  · simp only [moeb]
    refine UniqueFactorizationMonoid.moebius_of_not_squarefree fun hsf => hPi.not_isUnit ?_
    have h1 : P ^ 2 ∣ d - P ^ k * u :=
      dvd_trans (dvd_mul_of_dvd_left (pow_dvd_pow P (by omega)) R) h
    have h2 : P ^ 2 ∣ P ^ k * u := dvd_mul_of_dvd_left (pow_dvd_pow P (by omega)) u
    have h3 : P ^ 2 ∣ d := by
      have h4 := dvd_add h1 h2
      rwa [sub_add_cancel] at h4
    have h5 : P * P ∣ P ^ 2 := by rw [sq]
    exact hsf P (dvd_trans h5 h3)
  · rfl

/-- **Mixed Liouville-Moebius dichotomy.** -/
theorem mixed_lambda_mu_dichotomy (P R : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
    (e k n : ℕ) (hk : 2 ≤ k) (hke : k ≤ e) (hn : k * P.natDegree ≤ n) (u : Polynomial F) :
    (∑ d ∈ MD n, if P ^ e * R ∣ d - P ^ k * u then moeb d else 0) = 0 ∧
    (∑ d ∈ MD n, if P ^ e * R ∣ d - P ^ k * u then liou d else 0)
      = (-1) ^ k * (∑ g ∈ MD (n - k * P.natDegree),
          if P ^ (e - k) * R ∣ g - u then liou g else 0) :=
  ⟨sum_moebius_mixed_square_coset P R hPi e k n hk hke u,
   sum_liou_mixed_dilate P R hPm hPi k e n u hke hn⟩

theorem mixed_lambda_mu_dichotomy_filter (P R : Polynomial (ZMod 2)) (hPm : P.Monic)
    (hPi : Irreducible P) (e k n : ℕ) (hk : 2 ≤ k) (hke : k ≤ e) (hn : k * P.natDegree ≤ n)
    (u : Polynomial (ZMod 2)) :
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => P ^ e * R ∣ polyOf n c - P ^ k * u)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 0 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => P ^ e * R ∣ polyOf n c - P ^ k * u)
        (Classical.decPred _) Finset.univ, liou (polyOf n c)) =
      (-1) ^ k * (∑ c ∈ @Finset.filter (Fin (n - k * P.natDegree) → ZMod 2)
        (fun c : Fin (n - k * P.natDegree) → ZMod 2 => P ^ (e - k) * R ∣
          polyOf (n - k * P.natDegree) c - u)
        (Classical.decPred _) Finset.univ, liou (polyOf (n - k * P.natDegree) c)) := by
  have h := mixed_lambda_mu_dichotomy P R hPm hPi e k n hk hke hn u
  rw [sum_MD_filter_bridge_gen n (fun d : Polynomial (ZMod 2) => P ^ e * R ∣ d - P ^ k * u) moeb,
    sum_MD_filter_bridge_gen n (fun d : Polynomial (ZMod 2) => P ^ e * R ∣ d - P ^ k * u) liou,
    sum_MD_filter_bridge_gen (n - k * P.natDegree)
      (fun d : Polynomial (ZMod 2) => P ^ (e - k) * R ∣ d - u) liou] at h
  exact h

/-- The Liouville second peeling step: on the coset of `C b * (X - C a)` modulo
`X ^ k * (X - C a)` the factor `X - C a` contributes exactly one sign. -/
theorem sum_liou_second_peel (a b : F) (k m : ℕ) (hm : 1 ≤ m) :
    (∑ g ∈ MD m, if X ^ k * (X - C a) ∣ g - C b * (X - C a) then liou g else 0)
      = -(∑ J ∈ MD (m - 1), if X ^ k ∣ J - C b then liou J else 0) := by
  have hkey : ∀ g : Polynomial F, X ^ k * (X - C a) ∣ g - C b * (X - C a) → (X - C a) ∣ g := by
    intro g h
    have h1 : (X - C a : Polynomial F) ∣ X ^ k * (X - C a) := by
      rw [mul_comm]; exact dvd_mul_right (X - C a) (X ^ k)
    have h2 : (X - C a : Polynomial F) ∣ g - C b * (X - C a) := dvd_trans h1 h
    have h3 : (X - C a : Polynomial F) ∣ C b * (X - C a) := by
      rw [mul_comm]; exact dvd_mul_right (X - C a) (C b)
    have h4 := dvd_add h2 h3
    rwa [sub_add_cancel] at h4
  have hA : (∑ g ∈ MD m, if X ^ k * (X - C a) ∣ g - C b * (X - C a) then liou g else 0)
      = ∑ g ∈ (MD m).filter (fun g => (X - C a) ∣ g),
          (if X ^ k * (X - C a) ∣ g - C b * (X - C a) then liou g else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : (X - C a) ∣ g
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey g) h)]
  have hB : (∑ g ∈ (MD m).filter (fun g => (X - C a) ∣ g),
        (if X ^ k * (X - C a) ∣ g - C b * (X - C a) then liou g else 0))
      = ∑ J ∈ MD (m - 1),
          (if X ^ k * (X - C a) ∣ (X - C a) * J - C b * (X - C a)
            then liou ((X - C a) * J) else 0) := by
    have hn : m = (m - 1) + (X - C a : Polynomial F).natDegree := by
      rw [natDegree_X_sub_C]; omega
    exact sum_filter_dvd_MD_eq hn (monic_X_sub_C a) (X_sub_C_ne_zero a) _
  have hC : (∑ J ∈ MD (m - 1),
        (if X ^ k * (X - C a) ∣ (X - C a) * J - C b * (X - C a) then liou ((X - C a) * J) else 0))
      = -(∑ J ∈ MD (m - 1), if X ^ k ∣ J - C b then liou J else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hiff : X ^ k * (X - C a) ∣ (X - C a) * J - C b * (X - C a) ↔ X ^ k ∣ J - C b := by
      have hrew : (X - C a) * J - C b * (X - C a) = (X - C a) * (J - C b) := by ring
      have hrew2 : (X ^ k : Polynomial F) * (X - C a) = (X - C a) * X ^ k := by ring
      rw [hrew, hrew2, mul_dvd_mul_iff_left (X_sub_C_ne_zero a)]
    rw [hiff]
    have hJ0 : J ≠ 0 := (mem_MD.mp hJ).1.ne_zero
    rw [liou_mul_irreducible (irreducible_X_sub_C a) hJ0]
    by_cases h : X ^ k ∣ J - C b <;> simp [h]
  rw [hA, hB, hC]

/-- **Two-parameter mixed Liouville law.** For `a ≠ 0`, `b ≠ 0` and `n ≥ 2` the coset
`b * X * (X - a)` of the mixed modulus `X ^ 2 * (X - a)` has Liouville sum equal to the
constant-term `b` Liouville coset sum in degree `n - 2`. -/
theorem sum_liou_two_param (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ MD n, if X ^ 2 * (X - C a) ∣ d - C b * X * (X - C a) then liou d else 0)
      = ∑ J ∈ MD (n - 2), if J.eval 0 = b then liou J else 0 := by
  have h := sum_liou_mixed_peel (F := F) (X : Polynomial F) (X - C a) monic_X irreducible_X
    1 n (C b * (X - C a)) (by rw [natDegree_X]; omega)
  have h2 : n - (X : Polynomial F).natDegree = n - 1 := by rw [natDegree_X]
  rw [h2] at h
  have h3 : X ^ (1 + 1) * (X - C a) = (X : Polynomial F) ^ 2 * (X - C a) := by norm_num
  have h4 : C b * X * (X - C a) = (X : Polynomial F) * (C b * (X - C a)) := by ring
  rw [h3] at h
  rw [h4, h]
  have hpeel := sum_liou_second_peel a b 1 (n - 1) (by omega)
  have h5 : X ^ 1 * (X - C a) = (X : Polynomial F) * (X - C a) := by rw [pow_one]
  rw [h5] at hpeel
  rw [h5]
  rw [hpeel]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  have h6 : (∑ J ∈ MD (n - 2), if X ^ 1 ∣ J - C b then liou J else 0)
      = ∑ J ∈ MD (n - 2), if J.eval 0 = b then liou J else 0 := by
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h1 : X ^ 1 ∣ J - C b
    · rw [if_pos h1, if_pos ((X_dvd_sub_C_iff b J).mp (by rw [pow_one] at h1; exact h1))]
    · rw [if_neg h1, if_neg (mt (X_dvd_sub_C_iff b J).mpr (by rw [pow_one] at h1; exact h1))]
  rw [h6]
  ring

theorem sum_liou_two_param_filter (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => X ^ 2 * (X - C a) ∣ polyOf n c - C b * X * (X - C a))
        (Classical.decPred _) Finset.univ, liou (polyOf n c))
      = ∑ c ∈ @Finset.filter (Fin (n - 2) → F)
          (fun c : Fin (n - 2) → F => (polyOf (n - 2) c).eval 0 = b)
          (Classical.decPred _) Finset.univ, liou (polyOf (n - 2) c) := by
  rw [← sum_MD_filter_bridge_gen n
      (fun d : Polynomial F => X ^ 2 * (X - C a) ∣ d - C b * X * (X - C a)) liou,
    ← sum_MD_filter_bridge_gen (n - 2) (fun d : Polynomial F => d.eval 0 = b) liou]
  have h := sum_liou_two_param a b ha hb n hn
  rw [h]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases he : J.eval 0 = b
  · rw [if_pos he, if_pos he]
  · rw [if_neg he, if_neg he]

end Lambda


/-! ## The six published statements, verbatim -/

theorem FqMixedTwoParamCosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (a b : F), a ≠ 0 → b ≠ 0 →
  ∀ (n : ℕ), 2 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C a) ∣
        polyOf c - Polynomial.C b * Polynomial.X * (Polynomial.X - Polynomial.C a))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    -((n : ℤ) - 2) + (if b = (-a) ^ (n - 2) then (1 : ℤ) else 0) := by
  intro F _ _ _ a b ha hb n hn polyOf μ
  have h := sum_moebius_two_param_filter a b ha hb n hn
  by_cases he : b = (-a) ^ (n - 2)
  · rw [if_pos he] at h ⊢; exact h
  · rw [if_neg he] at h ⊢; exact h

theorem FqMixedHigherMultReduction : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (a b : F), a ≠ 0 → b ≠ 0 →
  ∀ (e n : ℕ), 2 ≤ e → 2 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 2) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 2) + ∑ i : Fin (n - 2), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ e * (Polynomial.X - Polynomial.C a) ∣
        polyOf c - Polynomial.C b * Polynomial.X * (Polynomial.X - Polynomial.C a))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    ∑ c ∈ @Finset.filter (Fin (n - 2) → F)
      (fun c : Fin (n - 2) → F => Polynomial.X ^ (e - 1) ∣ polyOf' c - Polynomial.C b ∧
        ¬ (Polynomial.X - Polynomial.C a) ∣ polyOf' c)
      (Classical.decPred _) Finset.univ, μ (polyOf' c) := by
  intro F _ _ _ a b ha hb e n he hn polyOf polyOf' μ
  exact sum_moebius_higher_mult_published a b ha hb e n he hn

theorem FqMixedMultilinearCosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (a₁ a₂ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₁ ≠ a₂ → b ≠ 0 →
  ∀ (n : ℕ), 3 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 * ((Polynomial.X - Polynomial.C a₁) *
          (Polynomial.X - Polynomial.C a₂)) ∣
        polyOf c - Polynomial.C b * Polynomial.X * ((Polynomial.X - Polynomial.C a₁) *
          (Polynomial.X - Polynomial.C a₂)))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    (((n - 3) * (n - 2) / 2 : ℕ) : ℤ) -
      ∑ j ∈ Finset.range (n - 2),
        (if b = (-a₁) ^ (n - 3 - j) * (-a₂) ^ j then (1 : ℤ) else 0) := by
  intro F _ _ _ a₁ a₂ b ha₁ ha₂ h12 hb n hn polyOf μ
  exact sum_moebius_multilinear_filter a₁ a₂ b ha₁ ha₂ h12 hb n hn

theorem F2tCubicPrimePowerNonunitLaw : ∀ (n : ℕ), 4 ≤ n →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
  let P : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => P ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c))
    - (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => P ^ 2 ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c))
    = if 3 ∣ n then (-1 : ℤ) else if 3 ∣ n - 1 then 2 else 0 := by
  intro n hn polyOf μ P
  exact sum_moebius_f2_cubic_stratum_filter n hn

theorem F2tMixedLambdaMuDichotomy : ∀ (P R : Polynomial (ZMod 2)), P.Monic → Irreducible P →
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
      (fun c : Fin n → ZMod 2 => P ^ e * R ∣ polyOf c - P ^ k * u)
      (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 ∧
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => P ^ e * R ∣ polyOf c - P ^ k * u)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    (-1) ^ k * (∑ c ∈ @Finset.filter (Fin (n - k * P.natDegree) → ZMod 2)
      (fun c : Fin (n - k * P.natDegree) → ZMod 2 => P ^ (e - k) * R ∣ polyOf' c - u)
      (Classical.decPred _) Finset.univ, liouville (polyOf' c)) := by
  intro P R hPm hPi e k n hk hke hn u polyOf polyOf' μ liouville
  exact mixed_lambda_mu_dichotomy_filter P R hPm hPi e k n hk hke hn u

theorem FqMixedTwoParamLiouvilleLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (a b : F), a ≠ 0 → b ≠ 0 →
  ∀ (n : ℕ), 2 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 2) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 2) + ∑ i : Fin (n - 2), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C a) ∣
        polyOf c - Polynomial.C b * Polynomial.X * (Polynomial.X - Polynomial.C a))
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    ∑ c ∈ @Finset.filter (Fin (n - 2) → F)
      (fun c : Fin (n - 2) → F => (polyOf' c).eval 0 = b)
      (Classical.decPred _) Finset.univ, liouville (polyOf' c) := by
  intro F _ _ _ a b ha hb n hn polyOf polyOf' liouville
  exact sum_liou_two_param_filter a b ha hb n hn

end Wave149A

namespace Conjectures.TwinPrimes

theorem FqMixedTwoParamCosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (a b : F), a ≠ 0 → b ≠ 0 →
  ∀ (n : ℕ), 2 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C a) ∣
        polyOf c - Polynomial.C b * Polynomial.X * (Polynomial.X - Polynomial.C a))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    -((n : ℤ) - 2) + (if b = (-a) ^ (n - 2) then (1 : ℤ) else 0) := Wave149A.FqMixedTwoParamCosetLaw

theorem FqMixedHigherMultReduction : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (a b : F), a ≠ 0 → b ≠ 0 →
  ∀ (e n : ℕ), 2 ≤ e → 2 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 2) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 2) + ∑ i : Fin (n - 2), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ e * (Polynomial.X - Polynomial.C a) ∣
        polyOf c - Polynomial.C b * Polynomial.X * (Polynomial.X - Polynomial.C a))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    ∑ c ∈ @Finset.filter (Fin (n - 2) → F)
      (fun c : Fin (n - 2) → F => Polynomial.X ^ (e - 1) ∣ polyOf' c - Polynomial.C b ∧
        ¬ (Polynomial.X - Polynomial.C a) ∣ polyOf' c)
      (Classical.decPred _) Finset.univ, μ (polyOf' c) := Wave149A.FqMixedHigherMultReduction

theorem FqMixedMultilinearCosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (a₁ a₂ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₁ ≠ a₂ → b ≠ 0 →
  ∀ (n : ℕ), 3 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 * ((Polynomial.X - Polynomial.C a₁) *
          (Polynomial.X - Polynomial.C a₂)) ∣
        polyOf c - Polynomial.C b * Polynomial.X * ((Polynomial.X - Polynomial.C a₁) *
          (Polynomial.X - Polynomial.C a₂)))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    (((n - 3) * (n - 2) / 2 : ℕ) : ℤ) -
      ∑ j ∈ Finset.range (n - 2),
        (if b = (-a₁) ^ (n - 3 - j) * (-a₂) ^ j then (1 : ℤ) else 0) := Wave149A.FqMixedMultilinearCosetLaw

theorem F2tCubicPrimePowerNonunitLaw : ∀ (n : ℕ), 4 ≤ n →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
  let P : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => P ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c))
    - (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => P ^ 2 ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c))
    = if 3 ∣ n then (-1 : ℤ) else if 3 ∣ n - 1 then 2 else 0 := Wave149A.F2tCubicPrimePowerNonunitLaw

theorem F2tMixedLambdaMuDichotomy : ∀ (P R : Polynomial (ZMod 2)), P.Monic → Irreducible P →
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
      (fun c : Fin n → ZMod 2 => P ^ e * R ∣ polyOf c - P ^ k * u)
      (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 ∧
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => P ^ e * R ∣ polyOf c - P ^ k * u)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    (-1) ^ k * (∑ c ∈ @Finset.filter (Fin (n - k * P.natDegree) → ZMod 2)
      (fun c : Fin (n - k * P.natDegree) → ZMod 2 => P ^ (e - k) * R ∣ polyOf' c - u)
      (Classical.decPred _) Finset.univ, liouville (polyOf' c)) := Wave149A.F2tMixedLambdaMuDichotomy

theorem FqMixedTwoParamLiouvilleLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (a b : F), a ≠ 0 → b ≠ 0 →
  ∀ (n : ℕ), 2 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 2) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 2) + ∑ i : Fin (n - 2), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C a) ∣
        polyOf c - Polynomial.C b * Polynomial.X * (Polynomial.X - Polynomial.C a))
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    ∑ c ∈ @Finset.filter (Fin (n - 2) → F)
      (fun c : Fin (n - 2) → F => (polyOf' c).eval 0 = b)
      (Classical.decPred _) Finset.univ, liouville (polyOf' c) := Wave149A.FqMixedTwoParamLiouvilleLaw

end Conjectures.TwinPrimes

