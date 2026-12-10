import Mathlib

/-!
# Wave 150-A: the Liouville constant-term coset law, the Liouville degree-total law, the
# prime-power Liouville stratum law, the trilinear mixed Liouville law, the F_2[T] mixed
# Liouville reduction and the trilinear mixed Moebius reduction

Author: nap <249539153+CappuChira@users.noreply.github.com>

This file proves, with zero placeholders and only the standard assumptions
`propext`, `Classical.choice`, `Quot.sound`, the six new `twin-primes` tasks of
`out/wave150a_pack.json`:

1. `L-twin-primes-fq-liouville-constant-term-coset-law`
2. `L-twin-primes-fq-liouville-degree-total-law`
3. `L-twin-primes-fq-prime-power-liouville-stratum-law`
4. `L-twin-primes-fq-trilinear-mixed-liouville-law`
5. `L-twin-primes-f2t-mixed-lambda-constant-term-law`
6. `L-twin-primes-fq-trilinear-mixed-coset-law`
-/

open Polynomial
open Classical

namespace Wave150A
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

/-! ### machinery: shared divisibility and bridging helpers -/

section Helpers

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

end Helpers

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

/-! ### machinery: the square-divisor expansion of the Liouville function -/

section SqDiv

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Moebius mass of the square divisors of `p`: `∑_{d² ∣ p} μ(p / d²)`. -/
noncomputable def sqSum (p : Polynomial F) : ℤ :=
  ∑ d ∈ MDle (p.natDegree / 2), if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0

theorem liou_one : liou (F := F) 1 = 1 := by
  unfold liou
  rw [UniqueFactorizationMonoid.normalizedFactors_one]
  simp

/-- Two `Decidable` instances give the same `if`. -/
theorem ite_dec {P : Prop} (h1 h2 : Decidable P) (a b : ℤ) :
    @ite ℤ P h1 a b = @ite ℤ P h2 a b := by rw [Subsingleton.elim h1 h2]

theorem sum_MD_eval_dec (m : ℕ) (b : F) :
    (∑ d ∈ MD (F := F) m, if d.eval 0 = b then (1 : ℤ) else 0)
      = if m = 0 then @ite ℤ (b = 1) (Classical.propDecidable _) 1 0
        else (Fintype.card F : ℤ) ^ (m - 1) := by
  have h : (∑ d ∈ MD (F := F) m, if d.eval 0 = b then (1 : ℤ) else 0)
      = ∑ d ∈ MD (F := F) m, @ite ℤ (d.eval 0 = b) (Classical.propDecidable _) 1 0 := by
    refine Finset.sum_congr rfl fun d _ => ite_dec _ _ _ _
  rw [h]
  exact sum_MD_eval m b

theorem cosetSum_dec (m : ℕ) (b : F) :
    (∑ H ∈ MD (F := F) m, if H.eval 0 = b then moeb H else 0) = cosetSum m b := by
  unfold cosetSum
  refine Finset.sum_congr rfl fun H _ => ite_dec _ _ _ _

theorem sqSum_one : sqSum (F := F) 1 = 1 := by
  unfold sqSum
  rw [Polynomial.natDegree_one, MDle_zero, Finset.sum_singleton]
  simp [moeb_one]

/-- The index set of the square divisors is unchanged when an irreducible factor is
multiplied in, as long as that factor does not divide the polynomial. -/
theorem filter_sq_dvd_mul_irreducible {P p : Polynomial F} (hPi : Irreducible P) (hp : p.Monic)
    (hnd : ¬ P ∣ p) :
    (MDle ((P * p).natDegree / 2)).filter (fun d => d ^ 2 ∣ P * p)
      = (MDle (p.natDegree / 2)).filter (fun d => d ^ 2 ∣ p) := by
  ext d
  constructor
  · intro hd
    rw [Finset.mem_filter, mem_MDle] at hd
    obtain ⟨⟨hdm, hdd⟩, hdvd⟩ := hd
    have hP0 : P ≠ 0 := hPi.ne_zero
    have hd2 : d ^ 2 ∣ p := by
      have hnP : ¬ P ∣ d := by
        intro hPd
        have hP2 : P ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hPd 2
        have h1 : P ^ 2 ∣ P * p := dvd_trans hP2 hdvd
        obtain ⟨k, hk⟩ := h1
        apply hnd
        refine ⟨k, ?_⟩
        have h2 : P * p = P * (P * k) := by rw [hk]; ring
        exact mul_left_cancel₀ hP0 h2
      have hrel : IsRelPrime d P := (hPi.isRelPrime_iff_not_dvd.mpr hnP).symm
      exact hrel.pow_left.dvd_of_dvd_mul_left hdvd
    have hle : 2 * d.natDegree ≤ p.natDegree := by
      have h1 := natDegree_le_of_dvd hd2 hp.ne_zero
      rwa [natDegree_pow] at h1
    rw [Finset.mem_filter, mem_MDle]
    exact ⟨⟨hdm, by omega⟩, hd2⟩
  · intro hd
    rw [Finset.mem_filter, mem_MDle] at hd
    obtain ⟨⟨hdm, hdd⟩, hdvd⟩ := hd
    have hle : 2 * d.natDegree ≤ p.natDegree := by
      have h1 := natDegree_le_of_dvd hdvd hp.ne_zero
      rwa [natDegree_pow] at h1
    rw [Finset.mem_filter, mem_MDle]
    refine ⟨⟨hdm, ?_⟩, dvd_mul_of_dvd_right hdvd P⟩
    rw [natDegree_mul hPi.ne_zero hp.ne_zero]
    omega

theorem sqSum_mul_irreducible {P p : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic)
    (hp : p.Monic) (hnd : ¬ P ∣ p) : sqSum (P * p) = -sqSum p := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  unfold sqSum
  rw [← Finset.sum_filter, ← Finset.sum_filter, filter_sq_dvd_mul_irreducible hPi hp hnd,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hdmem, hdvd⟩ := Finset.mem_filter.mp hd
  rw [mem_MDle] at hdmem
  obtain ⟨hdm, hdd⟩ := hdmem
  have hd0 : d ≠ 0 := hdm.ne_zero
  have hd2 : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
  have hex : ∃ k, p = d ^ 2 * k := hdvd
  rcases hex with ⟨k, hk⟩
  have hk' : p / d ^ 2 = k := by
    rw [hk, mul_div_cancel_left₀ k hd2]
  have hdiv : P * p / d ^ 2 = P * k := by
    have h1 : P * p = d ^ 2 * (P * k) := by rw [hk]; ring
    rw [h1, mul_div_cancel_left₀ (P * k) hd2]
  rw [hdiv, hk', moeb_mul_irreducible hPi]
  have hnk : ¬ P ∣ k := by
    intro hPk
    apply hnd
    rcases hPk with ⟨l, hl⟩
    refine ⟨d ^ 2 * l, ?_⟩
    rw [hk, hl]
    ring
  rw [if_neg hnk]

theorem sqSum_mul_irreducible_sq {P p : Polynomial F} (hPi : Irreducible P) (hPm : P.Monic)
    (hp : p.Monic) : sqSum (P ^ 2 * p) = sqSum p := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hP2 : P ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hP0 hP0
  unfold sqSum
  set N := (P ^ 2 * p).natDegree / 2
  set g : Polynomial F → ℤ := fun d => if d ^ 2 ∣ P ^ 2 * p then moeb (P ^ 2 * p / d ^ 2) else 0
  have hsplit : (∑ d ∈ MDle N, g d)
      = (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
        + (∑ d ∈ (MDle N).filter (fun d => ¬ P ∣ d), g d) :=
    (Finset.sum_filter_add_sum_filter_not (MDle N) g (p := fun d => P ∣ d)).symm
  rw [hsplit]
  have hA : (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
      = ∑ e ∈ (MDle (p.natDegree / 2)).filter (fun e => e ^ 2 ∣ p), moeb (p / e ^ 2) := by
    have hfilt : (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
        = ∑ d ∈ (MDle N).filter (fun d => P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p), g d := by
      have hf1 : (∑ d ∈ (MDle N).filter (fun d => P ∣ d), g d)
          = ∑ d ∈ MDle N, if P ∣ d then g d else 0 := Finset.sum_filter _ _
      have hf2 : (∑ d ∈ (MDle N).filter (fun d => P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p), g d)
          = ∑ d ∈ MDle N, if P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p then g d else 0 := Finset.sum_filter _ _
      rw [hf1, hf2]
      refine Finset.sum_congr rfl fun d _ => ?_
      change (if P ∣ d then (if d ^ 2 ∣ P ^ 2 * p then moeb (P ^ 2 * p / d ^ 2) else 0) else 0)
        = (if P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p then
            (if d ^ 2 ∣ P ^ 2 * p then moeb (P ^ 2 * p / d ^ 2) else 0) else 0)
      by_cases h : P ∣ d ∧ d ^ 2 ∣ P ^ 2 * p
      · rw [if_pos h.1, if_pos h, if_pos h.2]
      · rw [if_neg h]
        by_cases h2 : P ∣ d
        · rw [if_pos h2, if_neg (fun h3 => h ⟨h2, h3⟩)]
        · rw [if_neg h2]
    rw [hfilt]
    refine (Finset.sum_bij (fun e _ => P * e) ?_ ?_ ?_ ?_).symm
    · intro e he
      obtain ⟨hemem, he2⟩ := Finset.mem_filter.mp he
      rw [mem_MDle] at hemem
      obtain ⟨hem, hed⟩ := hemem
      have he0 : e ≠ 0 := hem.ne_zero
      have hle : 2 * e.natDegree ≤ p.natDegree := by
        have h1 := natDegree_le_of_dvd he2 hp.ne_zero
        rwa [natDegree_pow] at h1
      rw [Finset.mem_filter, mem_MDle]
      refine ⟨⟨hPm.mul hem, ?_⟩, ⟨⟨e, rfl⟩, ?_⟩⟩
      · have hN : N = (P ^ 2 * p).natDegree / 2 := rfl
        rw [hN, natDegree_mul hP0 he0, natDegree_mul hP2 hp.ne_zero, natDegree_pow]
        omega
      · rw [mul_pow]
        have hex : ∃ c, p = e ^ 2 * c := he2
        rcases hex with ⟨c, hc⟩
        exact ⟨c, by rw [hc]; ring⟩
    · intro e₁ _ e₂ _ h
      exact mul_left_cancel₀ hP0 h
    · intro d hd
      obtain ⟨hdmem, ⟨hPd, hd2⟩⟩ := Finset.mem_filter.mp hd
      rw [mem_MDle] at hdmem
      obtain ⟨hdm, hdd⟩ := hdmem
      obtain ⟨e, rfl⟩ := hPd
      have hem : e.Monic := hPm.of_mul_monic_left hdm
      have he2 : e ^ 2 ∣ p := by
        rw [mul_pow] at hd2
        exact (mul_dvd_mul_iff_left hP2).mp hd2
      have hle : 2 * e.natDegree ≤ p.natDegree := by
        have h1 := natDegree_le_of_dvd he2 hp.ne_zero
        rwa [natDegree_pow] at h1
      refine ⟨e, ?_, rfl⟩
      rw [Finset.mem_filter, mem_MDle]
      exact ⟨⟨hem, by omega⟩, he2⟩
    · intro e he
      obtain ⟨hemem, he2⟩ := Finset.mem_filter.mp he
      rw [mem_MDle] at hemem
      obtain ⟨hem, hed⟩ := hemem
      have hdvd : (P * e) ^ 2 ∣ P ^ 2 * p := by
        rw [mul_pow]
        have hex : ∃ c, p = e ^ 2 * c := he2
        rcases hex with ⟨c, hc⟩
        exact ⟨c, by rw [hc]; ring⟩
      simp only [g]
      rw [if_pos hdvd, mul_pow]
      have he0 : e ≠ 0 := hem.ne_zero
      have he2' : e ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero he0 he0
      have hex : ∃ c, p = e ^ 2 * c := he2
      rcases hex with ⟨c, hc⟩
      have hd1 : P ^ 2 * p = (P ^ 2 * e ^ 2) * c := by rw [hc]; ring
      rw [hd1, hc, mul_div_cancel_left₀ c (mul_ne_zero hP2 he2'),
        mul_div_cancel_left₀ c he2']
  have hB : (∑ d ∈ (MDle N).filter (fun d => ¬ P ∣ d), g d) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hdmem, hnd⟩ := Finset.mem_filter.mp hd
    rw [mem_MDle] at hdmem
    obtain ⟨hdm, hdd⟩ := hdmem
    have hd0 : d ≠ 0 := hdm.ne_zero
    change (if d ^ 2 ∣ P ^ 2 * p then moeb (P ^ 2 * p / d ^ 2) else 0) = 0
    by_cases hdvd : d ^ 2 ∣ P ^ 2 * p
    · rw [if_pos hdvd]
      have hrel : IsRelPrime (d ^ 2) (P ^ 2) :=
        ((hPi.isRelPrime_iff_not_dvd.mpr hnd).symm.pow_left).pow_right
      have hd2 : d ^ 2 ∣ p := hrel.dvd_of_dvd_mul_left hdvd
      have hd2' : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
      have hex : ∃ k, p = d ^ 2 * k := hd2
      rcases hex with ⟨k, hk⟩
      have hdiv : P ^ 2 * p / d ^ 2 = P ^ 2 * k := by
        have h1 : P ^ 2 * p = d ^ 2 * (P ^ 2 * k) := by rw [hk]; ring
        rw [h1, mul_div_cancel_left₀ (P ^ 2 * k) hd2']
      rw [hdiv]
      simp only [moeb]
      refine UniqueFactorizationMonoid.moebius_of_not_squarefree fun hsf => hPi.not_isUnit ?_
      exact hsf P ⟨k, by ring⟩
    · rw [if_neg hdvd]
  rw [hA, hB, add_zero, Finset.sum_filter]

/-- **Square-divisor expansion**: for every monic polynomial `p`,
`∑_{d² ∣ p} μ(p / d²) = λ(p)`. -/
theorem sqSum_eq_liou : ∀ (n : ℕ) (p : Polynomial F), p.Monic → p.natDegree = n →
    sqSum p = liou p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp hdeg
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp (h0 ▸ hdeg)
      rw [hp1, sqSum_one, liou_one]
    · obtain ⟨P, hPm, hPi, hPd⟩ := exists_monic_irreducible_dvd hp (by omega)
      obtain ⟨p₁, rfl⟩ := hPd
      have hp₁ : p₁.Monic := hPm.of_mul_monic_left hp
      have hPpos : 1 ≤ P.natDegree := monic_irreducible_natDegree_pos hPi hPm
      have hd₁ : p₁.natDegree < n := by
        rw [← hdeg, natDegree_mul hPi.ne_zero hp₁.ne_zero]
        omega
      by_cases hP1 : P ∣ p₁
      · obtain ⟨p₂, rfl⟩ := hP1
        have hp₂ : p₂.Monic := hPm.of_mul_monic_left hp₁
        have hd₂ : p₂.natDegree < n := by
          rw [← hdeg, natDegree_mul hPi.ne_zero hp₁.ne_zero, natDegree_mul hPi.ne_zero hp₂.ne_zero]
          omega
        have heq : P * (P * p₂) = P ^ 2 * p₂ := by ring
        rw [heq, sqSum_mul_irreducible_sq hPi hPm hp₂]
        have hl : liou (P ^ 2 * p₂) = liou p₂ := by
          have h1 : P ^ 2 * p₂ = P * (P * p₂) := by ring
          rw [h1, liou_mul_irreducible hPi (hPm.mul hp₂).ne_zero,
            liou_mul_irreducible hPi hp₂.ne_zero]
          ring
        rw [hl, ih p₂.natDegree hd₂ p₂ hp₂ rfl]
      · rw [sqSum_mul_irreducible hPi hPm hp₁ hP1,
          ih p₁.natDegree hd₁ p₁ hp₁ rfl, liou_mul_irreducible hPi hp₁.ne_zero]

/-- Reindexing the Liouville sum of a constant-term coset by the square divisors. -/
theorem sum_liou_sq_coset (n : ℕ) (b : F) :
    (∑ F ∈ MD n, if F.eval 0 = b then liou F else 0)
      = ∑ j ∈ Finset.range (n / 2 + 1), ∑ d ∈ MD j,
          ∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then moeb H else 0 := by
  have h1 : (∑ F ∈ MD n, if F.eval 0 = b then liou F else 0)
      = ∑ F ∈ MD n, ∑ d ∈ MDle (n / 2),
          if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0 := by
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨hFm, hFd⟩ := mem_MD.mp hF
    have hsq := sqSum_eq_liou n F hFm hFd
    unfold sqSum at hsq
    rw [hFd] at hsq
    rw [← hsq]
    by_cases he : F.eval 0 = b
    · rw [if_pos he]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [if_pos he]
    · rw [if_neg he]
      symm
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [he]
  rw [h1]
  have h2 : (∑ F ∈ MD n, ∑ d ∈ MDle (n / 2),
        if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0)
      = ∑ d ∈ MDle (n / 2), ∑ F ∈ MD n,
          if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0 :=
    Finset.sum_comm
  rw [h2]
  have h3 : (∑ d ∈ MDle (n / 2), ∑ F ∈ MD n,
        if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0)
      = ∑ d ∈ MDle (n / 2), ∑ H ∈ MD (n - 2 * d.natDegree),
          if (d ^ 2 * H).eval 0 = b then moeb H else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdm, hdd⟩ := mem_MDle.mp hd
    have hd0 : d ≠ 0 := hdm.ne_zero
    have hd2 : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
    have hrew : (∑ F ∈ MD n, if d ^ 2 ∣ F then (if F.eval 0 = b then moeb (F / d ^ 2) else 0) else 0)
        = ∑ F ∈ (MD n).filter (fun F => d ^ 2 ∣ F),
            (if F.eval 0 = b then moeb (F / d ^ 2) else 0) := by
      rw [Finset.sum_filter]
    rw [hrew]
    have hn : n = (n - 2 * d.natDegree) + (d ^ 2).natDegree := by
      rw [natDegree_pow]
      omega
    rw [sum_filter_dvd_MD_eq hn (hdm.pow 2) hd2 _]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [mul_div_cancel_left₀ H hd2]
  rw [h3, sum_MDle (n / 2)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d hd => ?_
  rw [(mem_MD.mp hd).2]

theorem sum_liou_sq_total (n : ℕ) :
    (∑ p ∈ MD (F := F) n, liou p)
      = ∑ j ∈ Finset.range (n / 2 + 1),
          (Fintype.card F : ℤ) ^ j * totalSum (F := F) (n - 2 * j) := by
  have h1 : (∑ p ∈ MD (F := F) n, liou p)
      = ∑ p ∈ MD (F := F) n, ∑ d ∈ MDle (F := F) (n / 2),
          if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0 := by
    refine Finset.sum_congr rfl fun p hF => ?_
    obtain ⟨hFm, hFd⟩ := mem_MD.mp hF
    have hsq := sqSum_eq_liou n p hFm hFd
    unfold sqSum at hsq
    rw [hFd] at hsq
    exact hsq.symm
  rw [h1]
  have h2 : (∑ p ∈ MD (F := F) n, ∑ d ∈ MDle (F := F) (n / 2),
        if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0)
      = ∑ d ∈ MDle (F := F) (n / 2), ∑ p ∈ MD (F := F) n,
          if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0 :=
    Finset.sum_comm
  rw [h2]
  have h3 : (∑ d ∈ MDle (F := F) (n / 2), ∑ p ∈ MD (F := F) n,
        if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0)
      = ∑ d ∈ MDle (F := F) (n / 2), totalSum (F := F) (n - 2 * d.natDegree) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hdm, hdd⟩ := mem_MDle.mp hd
    have hd0 : d ≠ 0 := hdm.ne_zero
    have hd2 : d ^ 2 ≠ 0 := by rw [sq]; exact mul_ne_zero hd0 hd0
    have hrew : (∑ p ∈ MD (F := F) n, if d ^ 2 ∣ p then moeb (p / d ^ 2) else 0)
        = ∑ p ∈ (MD (F := F) n).filter (fun p => d ^ 2 ∣ p), moeb (p / d ^ 2) := by
      rw [Finset.sum_filter]
    rw [hrew]
    have hn : n = (n - 2 * d.natDegree) + (d ^ 2).natDegree := by
      rw [natDegree_pow]
      omega
    rw [sum_filter_dvd_MD_eq hn (hdm.pow 2) hd2 _]
    have h2' : (∑ e ∈ MD (F := F) (n - 2 * d.natDegree), moeb (d ^ 2 * e / d ^ 2))
        = ∑ e ∈ MD (F := F) (n - 2 * d.natDegree), moeb e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [mul_div_cancel_left₀ e hd2]
    rw [h2']
    rfl
  rw [h3, sum_MDle (n / 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : (∑ d ∈ MD (F := F) j, totalSum (F := F) (n - 2 * d.natDegree))
      = ∑ _d ∈ MD (F := F) j, totalSum (F := F) (n - 2 * j) :=
    Finset.sum_congr rfl fun d hd => by rw [(mem_MD.mp hd).2]
  rw [hc, Finset.sum_const, nsmul_eq_mul, card_MD]
  push_cast
  rfl

/-- The number of monic degree-`j` polynomials with nonzero constant term. -/
theorem sum_MD_eval_ne_zero (j : ℕ) :
    (∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
      = (Fintype.card F : ℤ) ^ j -
          (if j = 0 then 0 else (Fintype.card F : ℤ) ^ (j - 1)) := by
  have h : (∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
      = (∑ _d ∈ MD (F := F) j, (1 : ℤ)) -
          (∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then 1 else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.eval 0 = 0 <;> simp [hd]
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one, card_MD, sum_MD_eval_dec j 0,
    if_neg (zero_ne_one : (0 : F) ≠ 1)]
  push_cast
  rfl

theorem sum_range_eval_ne_zero (m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), ∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
      = (Fintype.card F : ℤ) ^ m := by
  induction m with
  | zero =>
    simp [sum_MD_eval_ne_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, sum_MD_eval_ne_zero (m + 1), if_neg (Nat.succ_ne_zero m),
      Nat.add_sub_cancel]
    ring

/-- The number of monic degree-`j` polynomials whose constant term is a square root of `b`. -/
theorem sum_MD_eval_sq (j : ℕ) (hj : 1 ≤ j) (b : F) :
    (∑ d ∈ MD (F := F) j, if b = d.eval 0 ^ 2 then (1 : ℤ) else 0)
      = (Fintype.card F : ℤ) ^ (j - 1) *
          ((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) := by
  have h1 : (∑ d ∈ MD (F := F) j, if b = d.eval 0 ^ 2 then (1 : ℤ) else 0)
      = ∑ d ∈ MD (F := F) j, ∑ c ∈ Finset.univ.filter (fun c : F => c ^ 2 = b),
          (if d.eval 0 = c then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_filter, Finset.sum_eq_single (d.eval 0)]
    · by_cases h : d.eval 0 ^ 2 = b
      · rw [if_pos h, if_pos h.symm, if_pos rfl]
      · rw [if_neg h, if_neg (Ne.symm h)]
    · intro c _ hc
      simp [hc, hc.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1, Finset.sum_comm]
  have h2 : (∑ c ∈ Finset.univ.filter (fun c : F => c ^ 2 = b),
        ∑ d ∈ MD (F := F) j, (if d.eval 0 = c then (1 : ℤ) else 0))
      = ∑ _c ∈ Finset.univ.filter (fun c : F => c ^ 2 = b), (Fintype.card F : ℤ) ^ (j - 1) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sum_MD_eval_dec j c, if_neg (by omega)]
  rw [h2, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The inner sum of the square-divisor reindexing, evaluated. -/
theorem sum_sq_mul_coset (m : ℕ) (d : Polynomial F) (b : F) (hb : b ≠ 0) :
    (∑ H ∈ MD m, if (d ^ 2 * H).eval 0 = b then moeb H else 0)
      = if m = 0 then (if b = d.eval 0 ^ 2 then 1 else 0)
        else if d.eval 0 = 0 then 0 else -1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [MD_zero, Finset.sum_singleton, mul_one, eval_pow, moeb_one, if_pos rfl]
    by_cases h : b = d.eval 0 ^ 2
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  · rw [if_neg (by omega)]
    by_cases hd0 : d.eval 0 = 0
    · rw [if_pos hd0]
      refine Finset.sum_eq_zero fun H _ => ?_
      rw [eval_mul, eval_pow, hd0, zero_pow (by norm_num), zero_mul, if_neg (Ne.symm hb)]
    · rw [if_neg hd0]
      have hrew : (∑ H ∈ MD m, if (d ^ 2 * H).eval 0 = b then moeb H else 0)
          = ∑ H ∈ MD m, if H.eval 0 = b / d.eval 0 ^ 2 then moeb H else 0 := by
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [eval_mul, eval_pow]
        have hiff : d.eval 0 ^ 2 * H.eval 0 = b ↔ H.eval 0 = b / d.eval 0 ^ 2 := by
          constructor
          · intro h
            rw [eq_div_iff (pow_ne_zero 2 hd0)]
            exact (mul_comm _ _).trans h
          · intro h
            rw [h, mul_div_cancel₀ _ (pow_ne_zero 2 hd0)]
        simp only [hiff]
      rw [hrew]
      have hd2 : d.eval 0 ^ 2 ≠ 0 := pow_ne_zero 2 hd0
      rw [cosetSum_dec m (b / d.eval 0 ^ 2),
        cosetSum_eq_neg_one m (by omega) _ (div_ne_zero hb hd2)]

/-- **Liouville constant-term coset law, odd degree.** -/
theorem liou_coset_odd (n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) (b : F) (hb : b ≠ 0) :
    (∑ F ∈ MD n, if F.eval 0 = b then liou F else 0)
      = -((Fintype.card F : ℤ) ^ ((n - 1) / 2)) := by
  rw [sum_liou_sq_coset n b]
  have hinner : ∀ j ∈ Finset.range (n / 2 + 1),
      (∑ d ∈ MD j, ∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then moeb H else 0)
        = -(∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1) := by
    intro j hj
    have hj_le : j ≤ n / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hm : n - 2 * j ≠ 0 := by omega
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sum_sq_mul_coset (n - 2 * j) d b hb, if_neg hm]
    by_cases hd0 : d.eval 0 = 0
    · rw [if_pos hd0, if_pos hd0]
      ring
    · rw [if_neg hd0, if_neg hd0]
  have hcongr : (∑ j ∈ Finset.range (n / 2 + 1),
        ∑ d ∈ MD (F := F) j, ∑ H ∈ MD (F := F) (n - 2 * j),
          if (d ^ 2 * H).eval 0 = b then moeb H else 0)
      = ∑ j ∈ Finset.range (n / 2 + 1),
          -(∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1) :=
    Finset.sum_congr rfl hinner
  rw [hcongr, Finset.sum_neg_distrib]
  have hsum : (∑ j ∈ Finset.range (n / 2 + 1),
        ∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
      = (Fintype.card F : ℤ) ^ ((n - 1) / 2) := by
    have h1 : n / 2 = (n - 1) / 2 := by omega
    rw [h1]
    exact sum_range_eval_ne_zero ((n - 1) / 2)
  rw [hsum]

/-- **Liouville constant-term coset law, even degree.** -/
theorem liou_coset_even (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0) (b : F) (hb : b ≠ 0) :
    (∑ F ∈ MD n, if F.eval 0 = b then liou F else 0)
      = (Fintype.card F : ℤ) ^ (n / 2 - 1) *
          (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) := by
  rw [sum_liou_sq_coset n b, Finset.sum_range_succ]
  have hinner : ∀ j ∈ Finset.range (n / 2),
      (∑ d ∈ MD j, ∑ H ∈ MD (n - 2 * j), if (d ^ 2 * H).eval 0 = b then moeb H else 0)
        = -(∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1) := by
    intro j hj
    have hj_lt : j < n / 2 := Finset.mem_range.mp hj
    have hm : n - 2 * j ≠ 0 := by omega
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sum_sq_mul_coset (n - 2 * j) d b hb, if_neg hm]
    by_cases hd0 : d.eval 0 = 0
    · rw [if_pos hd0, if_pos hd0]
      ring
    · rw [if_neg hd0, if_neg hd0]
  have hcongr : (∑ j ∈ Finset.range (n / 2),
        ∑ d ∈ MD (F := F) j, ∑ H ∈ MD (F := F) (n - 2 * j),
          if (d ^ 2 * H).eval 0 = b then moeb H else 0)
      = ∑ j ∈ Finset.range (n / 2),
          -(∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1) :=
    Finset.sum_congr rfl hinner
  rw [hcongr, Finset.sum_neg_distrib]
  have hsum : (∑ j ∈ Finset.range (n / 2),
        ∑ d ∈ MD (F := F) j, if d.eval 0 = 0 then (0 : ℤ) else 1)
      = (Fintype.card F : ℤ) ^ (n / 2 - 1) := by
    have h1 : n / 2 = (n / 2 - 1) + 1 := by omega
    rw [h1]
    exact sum_range_eval_ne_zero (n / 2 - 1)
  have hlast : (∑ d ∈ MD (F := F) (n / 2), ∑ H ∈ MD (F := F) (n - 2 * (n / 2)),
        if (d ^ 2 * H).eval 0 = b then moeb H else 0)
      = (Fintype.card F : ℤ) ^ (n / 2 - 1) *
          ((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) := by
    have h2 : n - 2 * (n / 2) = 0 := by omega
    rw [h2]
    have h3 : (∑ d ∈ MD (F := F) (n / 2), ∑ H ∈ MD (F := F) 0,
          if (d ^ 2 * H).eval 0 = b then moeb H else 0)
        = ∑ d ∈ MD (F := F) (n / 2), if b = d.eval 0 ^ 2 then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [sum_sq_mul_coset 0 d b hb, if_pos rfl]
    rw [h3, sum_MD_eval_sq (n / 2) (by omega) b]
  rw [hsum, hlast]
  ring

/-- **Liouville degree-total law**: `∑_{deg F = n} λ(F)`. -/
theorem liou_total (n : ℕ) :
    (∑ p ∈ MD (F := F) n, liou p)
      = if n % 2 = 0 then (Fintype.card F : ℤ) ^ (n / 2)
        else -((Fintype.card F : ℤ) ^ ((n + 1) / 2)) := by
  rw [sum_liou_sq_total n]
  by_cases h : n % 2 = 0
  · rw [if_pos h, Finset.sum_range_succ]
    have hzero : (∑ j ∈ Finset.range (n / 2),
        (Fintype.card F : ℤ) ^ j * totalSum (F := F) (n - 2 * j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < n / 2 := Finset.mem_range.mp hj
      have h2 : 2 ≤ n - 2 * j := by omega
      rw [totalSum_eq_zero (F := F) (n - 2 * j) h2, mul_zero]
    rw [hzero, zero_add, show n - 2 * (n / 2) = 0 by omega, totalSum_zero, mul_one]
  · rw [if_neg h, Finset.sum_range_succ]
    have hzero : (∑ j ∈ Finset.range (n / 2),
        (Fintype.card F : ℤ) ^ j * totalSum (F := F) (n - 2 * j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_lt : j < n / 2 := Finset.mem_range.mp hj
      have h2 : 2 ≤ n - 2 * j := by omega
      rw [totalSum_eq_zero (F := F) (n - 2 * j) h2, mul_zero]
    rw [hzero, zero_add, show n - 2 * (n / 2) = 1 by omega, totalSum_one]
    have hexp : (Fintype.card F : ℤ) ^ (n / 2) * (Fintype.card F : ℤ)
        = (Fintype.card F : ℤ) ^ ((n + 1) / 2) := by
      have h1 : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [h1, pow_succ]
    linarith

end SqDiv

/-! ### the Liouville prime-power stratum law -/

section LiouStratum

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The closed form of the Liouville degree-total sum. -/
noncomputable def liouTot (m : ℕ) : ℤ :=
  if m % 2 = 0 then (Fintype.card F : ℤ) ^ (m / 2) else -((Fintype.card F : ℤ) ^ ((m + 1) / 2))

theorem liou_total_eq (m : ℕ) : (∑ p ∈ MD (F := F) m, liou p) = liouTot (F := F) m := liou_total m

theorem sum_liou_prime_power (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (e n : ℕ), e * P.natDegree ≤ n →
      (∑ d ∈ MD (F := F) n, if P ^ e ∣ d then liou d else 0)
        = (-1) ^ e * (∑ g ∈ MD (F := F) (n - e * P.natDegree), liou g) := by
  intro e
  induction e with
  | zero =>
    intro n _
    simp
  | succ e ih =>
    intro n hn
    have hP0 : P ≠ 0 := hPi.ne_zero
    have hrew : (∑ d ∈ MD n, if P ^ (e + 1) ∣ d then liou d else 0)
        = ∑ d ∈ (MD n).filter (fun d => P ∣ d), (if P ^ (e + 1) ∣ d then liou d else 0) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases h : P ∣ d
      · rw [if_pos h]
      · rw [if_neg h, if_neg (fun h2 => h (dvd_trans (dvd_X_pow_one P e) h2))]
    rw [hrew]
    have hmul : (e + 1) * P.natDegree = e * P.natDegree + P.natDegree := by ring
    rw [hmul] at hn
    have hn' : n = (n - P.natDegree) + P.natDegree := by omega
    rw [sum_filter_dvd_MD_eq hn' hPm hP0 _]
    have h2 : (∑ g ∈ MD (n - P.natDegree), if P ^ (e + 1) ∣ P * g then liou (P * g) else 0)
        = -(∑ g ∈ MD (n - P.natDegree), if P ^ e ∣ g then liou g else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun g hg => ?_
      have hiff : P ^ (e + 1) ∣ P * g ↔ P ^ e ∣ g := by
        have hpe : P ^ (e + 1) = P * P ^ e := by rw [pow_succ]; ring
        rw [hpe, mul_dvd_mul_iff_left hP0]
      rw [hiff]
      have hg0 : g ≠ 0 := (mem_MD.mp hg).1.ne_zero
      rw [liou_mul_irreducible hPi hg0]
      by_cases h : P ^ e ∣ g <;> simp [h]
    rw [h2, ih (n - P.natDegree) (by omega)]
    have hidx : n - P.natDegree - e * P.natDegree = n - (e + 1) * P.natDegree := by
      rw [hmul]; omega
    rw [hidx, pow_succ]
    ring

/-- **Prime-power Liouville exact-stratum law.** -/
theorem sum_liou_prime_power_stratum (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
    (e n : ℕ) (hn : (e + 1) * P.natDegree ≤ n) :
    (∑ d ∈ MD (F := F) n, if P ^ e ∣ d then liou d else 0)
      - (∑ d ∈ MD (F := F) n, if P ^ (e + 1) ∣ d then liou d else 0)
      = (-1) ^ e * (liouTot (F := F) (n - e * P.natDegree)
          + liouTot (F := F) (n - (e + 1) * P.natDegree)) := by
  have hmul : (e + 1) * P.natDegree = e * P.natDegree + P.natDegree := by ring
  have hle : e * P.natDegree ≤ n := by rw [hmul] at hn; omega
  rw [sum_liou_prime_power P hPm hPi e n hle,
    sum_liou_prime_power P hPm hPi (e + 1) n hn, liou_total_eq, liou_total_eq]
  have hidx : n - (e + 1) * P.natDegree = n - P.natDegree - e * P.natDegree := by
    rw [hmul]; omega
  rw [hidx, pow_succ]
  ring

theorem sum_liou_prime_power_stratum_filter (P : Polynomial F) (hPm : P.Monic)
    (hPi : Irreducible P) (e n : ℕ) (hn : (e + 1) * P.natDegree ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ e ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, liou (polyOf n c))
      - (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ (e + 1) ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, liou (polyOf n c))
      = (-1) ^ e * (liouTot (F := F) (n - e * P.natDegree)
          + liouTot (F := F) (n - (e + 1) * P.natDegree)) := by
  rw [← sum_MD_filter_bridge_gen n (fun d : Polynomial F => P ^ e ∣ d) liou,
    ← sum_MD_filter_bridge_gen n (fun d : Polynomial F => P ^ (e + 1) ∣ d) liou]
  exact sum_liou_prime_power_stratum P hPm hPi e n hn

end LiouStratum

/-! ### the trilinear mixed Liouville law -/

section TrilinearLiou

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_liou_peel_one (P R : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
    (u : Polynomial F) (n : ℕ) (hn : P.natDegree ≤ n) :
    (∑ d ∈ MD n, if P * R ∣ d - P * u then liou d else 0)
      = -(∑ g ∈ MD (n - P.natDegree), if R ∣ g - u then liou g else 0) := by
  have h := sum_liou_mixed_peel P R hPm hPi 0 n u hn
  rw [pow_one, pow_zero, one_mul] at h
  exact h

theorem sum_liou_trilinear (a₁ a₂ a₃ b : F) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hb : b ≠ 0) (n : ℕ) (hn : 4 ≤ n) :
    (∑ d ∈ MD n, if X ^ 2 * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) ∣
        d - C b * X * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) then liou d else 0)
      = ∑ J ∈ MD (n - 4), if J.eval 0 = b then liou J else 0 := by
  set L₁ : Polynomial F := X - C a₁
  set L₂ : Polynomial F := X - C a₂
  set L₃ : Polynomial F := X - C a₃
  have hm₁ : L₁.Monic := monic_X_sub_C a₁
  have hm₂ : L₂.Monic := monic_X_sub_C a₂
  have hm₃ : L₃.Monic := monic_X_sub_C a₃
  have hi₁ : Irreducible L₁ := irreducible_X_sub_C a₁
  have hi₂ : Irreducible L₂ := irreducible_X_sub_C a₂
  have hi₃ : Irreducible L₃ := irreducible_X_sub_C a₃
  have s1 : (∑ d ∈ MD n, if X ^ 2 * (L₁ * (L₂ * L₃)) ∣ d - C b * X * (L₁ * (L₂ * L₃))
        then liou d else 0)
      = -(∑ g ∈ MD (n - 1), if X * (L₁ * (L₂ * L₃)) ∣ g - C b * (L₁ * (L₂ * L₃))
          then liou g else 0) := by
    have h1 := sum_liou_peel_one (X : Polynomial F) (X * (L₁ * (L₂ * L₃))) monic_X irreducible_X
      (C b * (L₁ * (L₂ * L₃))) n (by rw [natDegree_X]; omega)
    have e1 : X ^ 2 * (L₁ * (L₂ * L₃)) = X * (X * (L₁ * (L₂ * L₃))) := by ring
    have e2 : C b * X * (L₁ * (L₂ * L₃)) = X * (C b * (L₁ * (L₂ * L₃))) := by ring
    rw [e1, e2, h1, natDegree_X]
  have s2 : (∑ g ∈ MD (n - 1), if X * (L₁ * (L₂ * L₃)) ∣ g - C b * (L₁ * (L₂ * L₃))
        then liou g else 0)
      = -(∑ g ∈ MD (n - 2), if X * (L₂ * L₃) ∣ g - C b * (L₂ * L₃) then liou g else 0) := by
    have h2 := sum_liou_peel_one L₁ (X * (L₂ * L₃)) hm₁ hi₁ (C b * (L₂ * L₃)) (n - 1)
      (by rw [natDegree_X_sub_C]; omega)
    have e3 : X * (L₁ * (L₂ * L₃)) = L₁ * (X * (L₂ * L₃)) := by ring
    have e4 : C b * (L₁ * (L₂ * L₃)) = L₁ * (C b * (L₂ * L₃)) := by ring
    rw [e3, e4, h2, natDegree_X_sub_C]
    have hn2 : n - 1 - 1 = n - 2 := by omega
    rw [hn2]
  have s3 : (∑ g ∈ MD (n - 2), if X * (L₂ * L₃) ∣ g - C b * (L₂ * L₃) then liou g else 0)
      = -(∑ g ∈ MD (n - 3), if X * L₃ ∣ g - C b * L₃ then liou g else 0) := by
    have h3 := sum_liou_peel_one L₂ (X * L₃) hm₂ hi₂ (C b * L₃) (n - 2)
      (by rw [natDegree_X_sub_C]; omega)
    have e5 : X * (L₂ * L₃) = L₂ * (X * L₃) := by ring
    have e6 : C b * (L₂ * L₃) = L₂ * (C b * L₃) := by ring
    rw [e5, e6, h3, natDegree_X_sub_C]
    have hn3 : n - 2 - 1 = n - 3 := by omega
    rw [hn3]
  have s4 : (∑ g ∈ MD (n - 3), if X * L₃ ∣ g - C b * L₃ then liou g else 0)
      = -(∑ J ∈ MD (n - 4), if X ∣ J - C b then liou J else 0) := by
    have h4 := sum_liou_peel_one L₃ X hm₃ hi₃ (C b) (n - 3)
      (by rw [natDegree_X_sub_C]; omega)
    have e7 : X * L₃ = L₃ * X := by ring
    have e8 : C b * L₃ = L₃ * C b := by ring
    rw [e7, e8, h4, natDegree_X_sub_C]
    have hn4 : n - 3 - 1 = n - 4 := by omega
    rw [hn4]
  rw [s1, s2, s3, s4]
  simp only [neg_neg]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases h : X ∣ J - C b
  · rw [if_pos h, if_pos ((X_dvd_sub_C_iff b J).mp h)]
  · rw [if_neg h, if_neg (mt (X_dvd_sub_C_iff b J).mpr h)]

theorem sum_liou_trilinear_filter (a₁ a₂ a₃ b : F) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hb : b ≠ 0) (n : ℕ) (hn : 4 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => X ^ 2 * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) ∣
          polyOf n c - C b * X * ((X - C a₁) * ((X - C a₂) * (X - C a₃))))
        (Classical.decPred _) Finset.univ, liou (polyOf n c))
      = ∑ c ∈ @Finset.filter (Fin (n - 4) → F)
          (fun c : Fin (n - 4) → F => (polyOf (n - 4) c).eval 0 = b)
          (Classical.decPred _) Finset.univ, liou (polyOf (n - 4) c) := by
  have h := sum_liou_trilinear a₁ a₂ a₃ b ha₁ ha₂ ha₃ h12 h13 h23 hb n hn
  rw [sum_MD_filter_bridge_gen n
      (fun d : Polynomial F => X ^ 2 * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) ∣
        d - C b * X * ((X - C a₁) * ((X - C a₂) * (X - C a₃)))) liou] at h
  rw [h, ← sum_MD_filter_bridge_gen (n - 4) (fun d : Polynomial F => d.eval 0 = b) liou]
  refine Finset.sum_congr rfl fun d _ => ite_dec _ _ _ _

end TrilinearLiou

/-! ### the trilinear mixed Moebius reduction law -/

section TrilinearMoeb

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem not_dvd_mul_of_not_dvd (P L g : Polynomial F) (hPi : Irreducible P) (hL : Irreducible L)
    (hPL : ¬ P ∣ L) : ¬ P ∣ L * g ↔ ¬ P ∣ g := by
  constructor
  · intro h hPg
    exact h (dvd_mul_of_dvd_right hPg L)
  · intro h hP
    exact h ((hPi.isRelPrime_iff_not_dvd.mpr hPL).dvd_of_dvd_mul_left hP)

theorem sum_moebius_peel_one_gen (P R : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P)
    (u : Polynomial F) (n : ℕ) (hn : P.natDegree ≤ n) (Q : Polynomial F → Prop)
    [DecidablePred Q] (hQ : ∀ g : Polynomial F, Q (P * g) ↔ Q g) :
    (∑ d ∈ MD n, if P * R ∣ d - P * u then (if Q d then moeb d else 0) else 0)
      = -(∑ g ∈ MD (n - P.natDegree), if R ∣ g - u then
          (if ¬ P ∣ g then (if Q g then moeb g else 0) else 0) else 0) := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  have hkey : ∀ d : Polynomial F, P * R ∣ d - P * u → P ∣ d := by
    intro d h
    have h1 : P ∣ d - P * u := dvd_trans (dvd_mul_right P R) h
    have h2 : P ∣ P * u := dvd_mul_right P u
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    refine ⟨k + l, ?_⟩
    calc d = (d - P * u) + P * u := by ring
      _ = P * k + P * l := by rw [hk, hl]
      _ = P * (k + l) := by ring
  have hA : (∑ d ∈ MD n, if P * R ∣ d - P * u then (if Q d then moeb d else 0) else 0)
      = ∑ d ∈ (MD n).filter (fun d => P ∣ d),
          (if P * R ∣ d - P * u then (if Q d then moeb d else 0) else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : P ∣ d
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey d) h)]
  have hn' : n = (n - P.natDegree) + P.natDegree := by omega
  rw [hA, sum_filter_dvd_MD_eq hn' hPm hP0 _]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hiff : P * R ∣ P * g - P * u ↔ R ∣ g - u := by
    have hsub : P * g - P * u = P * (g - u) := by ring
    rw [hsub, mul_dvd_mul_iff_left hP0]
  rw [hiff, moeb_mul_irreducible hPi]
  by_cases h : R ∣ g - u <;> by_cases h2 : P ∣ g <;> by_cases h3 : Q g <;>
    simp [h, h2, h3, hQ g]

theorem sum_moebius_trilinear (a₁ a₂ a₃ b : F) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hb : b ≠ 0) (n : ℕ) (hn : 4 ≤ n) :
    (∑ d ∈ MD n, if X ^ 2 * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) ∣
        d - C b * X * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) then moeb d else 0)
      = ∑ J ∈ MD (n - 4),
          if J.eval 0 = b ∧ ¬ (X - C a₁) ∣ J ∧ ¬ (X - C a₂) ∣ J ∧ ¬ (X - C a₃) ∣ J
          then moeb J else 0 := by
  set L₁ : Polynomial F := X - C a₁
  set L₂ : Polynomial F := X - C a₂
  set L₃ : Polynomial F := X - C a₃
  have hm₁ : L₁.Monic := monic_X_sub_C a₁
  have hm₂ : L₂.Monic := monic_X_sub_C a₂
  have hm₃ : L₃.Monic := monic_X_sub_C a₃
  have hi₁ : Irreducible L₁ := irreducible_X_sub_C a₁
  have hi₂ : Irreducible L₂ := irreducible_X_sub_C a₂
  have hi₃ : Irreducible L₃ := irreducible_X_sub_C a₃
  have hnd12 : ¬ L₁ ∣ L₂ := by
    intro h
    have h2 : L₁ ∣ C (a₁ - a₂) := by
      have h3 : L₁ ∣ L₂ - L₁ := dvd_sub h (dvd_refl L₁)
      have h4 : L₂ - L₁ = C (a₁ - a₂) := by simp only [L₁, L₂, map_sub]; ring
      rwa [h4] at h3
    have hne : C (a₁ - a₂) ≠ 0 := by rw [C_ne_zero]; exact sub_ne_zero.mpr h12
    have h5 := natDegree_le_of_dvd h2 hne
    rw [natDegree_C, natDegree_X_sub_C] at h5
    omega
  have hnd13 : ¬ L₁ ∣ L₃ := by
    intro h
    have h2 : L₁ ∣ C (a₁ - a₃) := by
      have h3 : L₁ ∣ L₃ - L₁ := dvd_sub h (dvd_refl L₁)
      have h4 : L₃ - L₁ = C (a₁ - a₃) := by simp only [L₁, L₃, map_sub]; ring
      rwa [h4] at h3
    have hne : C (a₁ - a₃) ≠ 0 := by rw [C_ne_zero]; exact sub_ne_zero.mpr h13
    have h5 := natDegree_le_of_dvd h2 hne
    rw [natDegree_C, natDegree_X_sub_C] at h5
    omega
  have hnd23 : ¬ L₂ ∣ L₃ := by
    intro h
    have h2 : L₂ ∣ C (a₂ - a₃) := by
      have h3 : L₂ ∣ L₃ - L₂ := dvd_sub h (dvd_refl L₂)
      have h4 : L₃ - L₂ = C (a₂ - a₃) := by simp only [L₂, L₃, map_sub]; ring
      rwa [h4] at h3
    have hne : C (a₂ - a₃) ≠ 0 := by rw [C_ne_zero]; exact sub_ne_zero.mpr h23
    have h5 := natDegree_le_of_dvd h2 hne
    rw [natDegree_C, natDegree_X_sub_C] at h5
    omega
  have hX : ¬ (X : Polynomial F) ∣ C b * (L₁ * (L₂ * L₃)) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp only [L₁, L₂, L₃, eval_mul, eval_sub, eval_X, eval_C, sub_zero, zero_sub]
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hb h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact ha₁ (neg_eq_zero.mp h2)
      · rcases mul_eq_zero.mp h2 with h3 | h3
        · exact ha₂ (neg_eq_zero.mp h3)
        · exact ha₃ (neg_eq_zero.mp h3)
  have s1 : (∑ d ∈ MD n, if X ^ 2 * (L₁ * (L₂ * L₃)) ∣ d - C b * X * (L₁ * (L₂ * L₃))
        then moeb d else 0)
      = -(∑ g ∈ MD (n - 1), if X * (L₁ * (L₂ * L₃)) ∣ g - C b * (L₁ * (L₂ * L₃))
          then moeb g else 0) := by
    have h1 := sum_moebius_mixed_dilation (X : Polynomial F) (L₁ * (L₂ * L₃)) monic_X
      irreducible_X (C b * (L₁ * (L₂ * L₃))) hX 2 n (by omega) (by rw [natDegree_X]; omega)
    have e2 : C b * X * (L₁ * (L₂ * L₃)) = X * (C b * (L₁ * (L₂ * L₃))) := by ring
    rw [e2, h1, natDegree_X]
    have he : (2 - 1 : ℕ) = 1 := rfl
    rw [he, pow_one]
  have s2 : (∑ g ∈ MD (n - 1), if X * (L₁ * (L₂ * L₃)) ∣ g - C b * (L₁ * (L₂ * L₃))
        then moeb g else 0)
      = -(∑ g ∈ MD (n - 2), if X * (L₂ * L₃) ∣ g - C b * (L₂ * L₃)
          then (if ¬ L₁ ∣ g then moeb g else 0) else 0) := by
    have h2 := sum_moebius_peel_one_gen L₁ (X * (L₂ * L₃)) hm₁ hi₁ (C b * (L₂ * L₃)) (n - 1)
      (by rw [natDegree_X_sub_C]; omega) (fun _ => True) (fun _ => by simp)
    have e3 : X * (L₁ * (L₂ * L₃)) = L₁ * (X * (L₂ * L₃)) := by ring
    have e4 : C b * (L₁ * (L₂ * L₃)) = L₁ * (C b * (L₂ * L₃)) := by ring
    have c2 : (∑ g ∈ MD (n - 1), if X * (L₁ * (L₂ * L₃)) ∣ g - C b * (L₁ * (L₂ * L₃))
          then moeb g else 0)
        = ∑ g ∈ MD (n - 1), if L₁ * (X * (L₂ * L₃)) ∣ g - L₁ * (C b * (L₂ * L₃)) then
            (if (fun _ : Polynomial F => True) g then moeb g else 0) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [e3, e4]
      by_cases hh : L₁ * (X * (L₂ * L₃)) ∣ g - L₁ * (C b * (L₂ * L₃))
      · rw [if_pos hh, if_pos hh]
        simp
      · rw [if_neg hh, if_neg hh]
    rw [c2, h2, natDegree_X_sub_C]
    have hn2 : n - 1 - 1 = n - 2 := by omega
    rw [hn2]
    simp only [ite_true]
  have s3 : (∑ g ∈ MD (n - 2), if X * (L₂ * L₃) ∣ g - C b * (L₂ * L₃)
        then (if ¬ L₁ ∣ g then moeb g else 0) else 0)
      = -(∑ g ∈ MD (n - 3), if X * L₃ ∣ g - C b * L₃
          then (if ¬ L₂ ∣ g then (if ¬ L₁ ∣ g then moeb g else 0) else 0) else 0) := by
    have h3 := sum_moebius_peel_one_gen L₂ (X * L₃) hm₂ hi₂ (C b * L₃) (n - 2)
      (by rw [natDegree_X_sub_C]; omega) (fun d => ¬ L₁ ∣ d)
      (fun g => not_dvd_mul_of_not_dvd L₁ L₂ g hi₁ hi₂ hnd12)
    have e5 : X * (L₂ * L₃) = L₂ * (X * L₃) := by ring
    have e6 : C b * (L₂ * L₃) = L₂ * (C b * L₃) := by ring
    have c3 : (∑ g ∈ MD (n - 2), if X * (L₂ * L₃) ∣ g - C b * (L₂ * L₃)
          then (if ¬ L₁ ∣ g then moeb g else 0) else 0)
        = ∑ g ∈ MD (n - 2), if L₂ * (X * L₃) ∣ g - L₂ * (C b * L₃) then
            (if (fun d : Polynomial F => ¬ L₁ ∣ d) g then moeb g else 0) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [e5, e6]
    rw [c3, h3, natDegree_X_sub_C]
    have hn3 : n - 2 - 1 = n - 3 := by omega
    rw [hn3]
  have s4 : (∑ g ∈ MD (n - 3), if X * L₃ ∣ g - C b * L₃
        then (if ¬ L₂ ∣ g then (if ¬ L₁ ∣ g then moeb g else 0) else 0) else 0)
      = -(∑ J ∈ MD (n - 4), if X ∣ J - C b then
          (if ¬ L₃ ∣ J then (if ¬ L₂ ∣ J ∧ ¬ L₁ ∣ J then moeb J else 0) else 0) else 0) := by
    have h4 := sum_moebius_peel_one_gen L₃ X hm₃ hi₃ (C b) (n - 3)
      (by rw [natDegree_X_sub_C]; omega) (fun d => ¬ L₂ ∣ d ∧ ¬ L₁ ∣ d)
      (fun g => by
        rw [not_dvd_mul_of_not_dvd L₂ L₃ g hi₂ hi₃ hnd23,
          not_dvd_mul_of_not_dvd L₁ L₃ g hi₁ hi₃ hnd13])
    have e7 : X * L₃ = L₃ * X := by ring
    have e8 : C b * L₃ = L₃ * C b := by ring
    have c4 : (∑ g ∈ MD (n - 3), if X * L₃ ∣ g - C b * L₃
          then (if ¬ L₂ ∣ g then (if ¬ L₁ ∣ g then moeb g else 0) else 0) else 0)
        = ∑ g ∈ MD (n - 3), if L₃ * X ∣ g - L₃ * C b then
            (if (fun d : Polynomial F => ¬ L₂ ∣ d ∧ ¬ L₁ ∣ d) g then moeb g else 0) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [e7, e8]
      by_cases hh : L₃ * X ∣ g - L₃ * C b
      · rw [if_pos hh, if_pos hh]
        by_cases h1 : L₁ ∣ g <;> by_cases h2 : L₂ ∣ g <;> simp [h1, h2]
      · rw [if_neg hh, if_neg hh]
    rw [c4, h4, natDegree_X_sub_C]
    have hn4 : n - 3 - 1 = n - 4 := by omega
    rw [hn4]
  rw [s1, s2, s3, s4]
  simp only [neg_neg]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases h : X ∣ J - C b
  · rw [if_pos h]
    have h' : J.eval 0 = b := (X_dvd_sub_C_iff b J).mp h
    by_cases h1 : L₁ ∣ J <;> by_cases h2 : L₂ ∣ J <;> by_cases h3 : L₃ ∣ J <;>
      simp [h', h1, h2, h3]
  · rw [if_neg h]
    have h' : ¬ J.eval 0 = b := mt (X_dvd_sub_C_iff b J).mpr h
    simp [h']

theorem sum_moebius_trilinear_filter (a₁ a₂ a₃ b : F) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (ha₃ : a₃ ≠ 0) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) (hb : b ≠ 0) (n : ℕ)
    (hn : 4 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => X ^ 2 * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) ∣
          polyOf n c - C b * X * ((X - C a₁) * ((X - C a₂) * (X - C a₃))))
        (Classical.decPred _) Finset.univ, moeb (polyOf n c))
      = ∑ c ∈ @Finset.filter (Fin (n - 4) → F)
          (fun c : Fin (n - 4) → F => (polyOf (n - 4) c).eval 0 = b ∧
            ¬ (X - C a₁) ∣ polyOf (n - 4) c ∧ ¬ (X - C a₂) ∣ polyOf (n - 4) c ∧
            ¬ (X - C a₃) ∣ polyOf (n - 4) c)
          (Classical.decPred _) Finset.univ, moeb (polyOf (n - 4) c) := by
  have h := sum_moebius_trilinear a₁ a₂ a₃ b ha₁ ha₂ ha₃ h12 h13 h23 hb n hn
  rw [sum_MD_filter_bridge_gen n
      (fun d : Polynomial F => X ^ 2 * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) ∣
        d - C b * X * ((X - C a₁) * ((X - C a₂) * (X - C a₃)))) moeb] at h
  rw [h, ← sum_MD_filter_bridge_gen (n - 4)
      (fun d : Polynomial F => d.eval 0 = b ∧ ¬ (X - C a₁) ∣ d ∧ ¬ (X - C a₂) ∣ d ∧
        ¬ (X - C a₃) ∣ d) moeb]
  refine Finset.sum_congr rfl fun d _ => ite_dec _ _ _ _

end TrilinearMoeb

/-! ### the F_2[T] mixed Liouville reduction with exact evaluation -/

section F2Mixed

theorem f2_mixed_liou (n : ℕ) (hn : 3 ≤ n) :
    (∑ d ∈ MD (F := ZMod 2) n, if X ^ 2 * (X - C 1) ∣ d - X * (X - C 1) then liou d else 0)
      = if (n - 2) % 2 = 1 then -((2 : ℤ) ^ ((n - 3) / 2)) else 0 := by
  have h := sum_liou_two_param (F := ZMod 2) 1 1 one_ne_zero one_ne_zero n (by omega)
  have h2 : C (1 : ZMod 2) * X * (X - C 1) = X * (X - C 1) := by simp
  rw [h2] at h
  rw [h]
  have hcard : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  by_cases hodd : (n - 2) % 2 = 1
  · rw [if_pos hodd]
    have h3 := liou_coset_odd (F := ZMod 2) (n - 2) (by omega) hodd 1 one_ne_zero
    rw [h3, hcard]
    have hidx : (n - 2 - 1) / 2 = (n - 3) / 2 := by omega
    rw [hidx]
  · rw [if_neg hodd]
    have h3 := liou_coset_even (F := ZMod 2) (n - 2) (by omega) (by omega) 1 one_ne_zero
    rw [h3]
    have hsq : (Finset.univ.filter (fun c : ZMod 2 => c ^ 2 = 1)).card = 1 := by decide
    rw [hsq, hcard]
    norm_num

theorem f2_mixed_liou_filter (n : ℕ) (hn : 3 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => X ^ 2 * (X - C 1) ∣ polyOf n c - X * (X - C 1))
        (Classical.decPred _) Finset.univ, liou (polyOf n c))
      = if (n - 2) % 2 = 1 then -((2 : ℤ) ^ ((n - 3) / 2)) else 0 := by
  rw [← sum_MD_filter_bridge_gen n
    (fun d : Polynomial (ZMod 2) => X ^ 2 * (X - C 1) ∣ d - X * (X - C 1)) liou]
  exact f2_mixed_liou n hn

end F2Mixed

/-! ## The six published statements, verbatim -/

theorem FqLiouvilleConstantTermCosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (b : F), b ≠ 0 →
  ∀ (k : ℕ), 1 ≤ k →
  let polyOf : (Fin k → F) → Polynomial F := fun c =>
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin k → F)
      (fun c : Fin k → F => (polyOf c).eval 0 = b)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    if k % 2 = 1 then -((Fintype.card F : ℤ) ^ ((k - 1) / 2))
    else (Fintype.card F : ℤ) ^ (k / 2 - 1) *
      (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) := by
  intro F _ _ _ b hb k hk polyOf liouville
  change (∑ c ∈ @Finset.filter (Fin k → F) (fun c : Fin k → F => (Wave150A.polyOf k c).eval 0 = b)
      (Classical.decPred _) Finset.univ, liou (Wave150A.polyOf k c)) = _
  rw [← sum_MD_filter_bridge_gen k (fun d : Polynomial F => d.eval 0 = b) liou]
  have hc : (∑ d ∈ MD (F := F) k, @ite ℤ (d.eval 0 = b) (Classical.propDecidable _) (liou d) 0)
      = ∑ d ∈ MD (F := F) k, if d.eval 0 = b then liou d else 0 :=
    Finset.sum_congr rfl fun d _ => ite_dec _ _ _ _
  rw [hc]
  by_cases h : k % 2 = 1
  · rw [if_pos h]
    exact liou_coset_odd k hk h b hb
  · rw [if_neg h]
    exact liou_coset_even k (by omega) (by omega) b hb

theorem FqLiouvilleDegreeTotalLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ),
  let polyOf : (Fin k → F) → Polynomial F := fun c =>
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c : Fin k → F, liouville (polyOf c)) =
    if k % 2 = 0 then (Fintype.card F : ℤ) ^ (k / 2)
    else -((Fintype.card F : ℤ) ^ ((k + 1) / 2)) := by
  intro F _ _ _ k polyOf liouville
  change (∑ c : Fin k → F, liou (Wave150A.polyOf k c)) = _
  have h : (∑ c : Fin k → F, liou (Wave150A.polyOf k c)) = ∑ d ∈ MD (F := F) k, liou d := by
    refine Finset.sum_bij (fun c _ => Wave150A.polyOf k c) ?_ ?_ ?_ ?_
    · intro c _
      rw [mem_MD]
      exact ⟨polyOf_monic k c, polyOf_natDegree k c⟩
    · intro c₁ _ c₂ _ hh
      exact polyOf_injective k hh
    · intro d hd
      rw [mem_MD] at hd
      exact ⟨fun i => d.coeff (i : ℕ), Finset.mem_univ _,
        polyOf_of_monic k hd.1 hd.2⟩
    · intro c _
      rfl
  rw [h]
  exact liou_total k

theorem FqPrimePowerLiouvilleStratumLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P : Polynomial F), P.Monic → Irreducible P →
  ∀ (e n : ℕ), (e + 1) * P.natDegree ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => P ^ e ∣ polyOf c)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) -
    (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => P ^ (e + 1) ∣ polyOf c)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    (-1) ^ e *
      ((if (n - e * P.natDegree) % 2 = 0 then (Fintype.card F : ℤ) ^ ((n - e * P.natDegree) / 2)
        else -((Fintype.card F : ℤ) ^ ((n - e * P.natDegree + 1) / 2))) +
       (if (n - (e + 1) * P.natDegree) % 2 = 0 then
          (Fintype.card F : ℤ) ^ ((n - (e + 1) * P.natDegree) / 2)
        else -((Fintype.card F : ℤ) ^ ((n - (e + 1) * P.natDegree + 1) / 2)))) := by
  intro F _ _ _ P hPm hPi e n hn polyOf liouville
  exact sum_liou_prime_power_stratum_filter P hPm hPi e n hn

theorem FqTrilinearMixedLiouvilleLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ a₃ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b ≠ 0 →
  ∀ (n : ℕ), 5 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 4) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 4) + ∑ i : Fin (n - 4), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))) ∣
        polyOf c - Polynomial.C b * Polynomial.X *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))))
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    if (n - 4) % 2 = 1 then -((Fintype.card F : ℤ) ^ ((n - 5) / 2))
    else (Fintype.card F : ℤ) ^ ((n - 4) / 2 - 1) *
      (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) := by
  intro F _ _ _ a₁ a₂ a₃ b ha₁ ha₂ ha₃ h12 h13 h23 hb n hn polyOf polyOf' liouville
  change (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => X ^ 2 * ((X - C a₁) * ((X - C a₂) * (X - C a₃))) ∣
        Wave150A.polyOf n c - C b * X * ((X - C a₁) * ((X - C a₂) * (X - C a₃))))
      (Classical.decPred _) Finset.univ, liou (Wave150A.polyOf n c)) = _
  have h := sum_liou_trilinear_filter a₁ a₂ a₃ b ha₁ ha₂ ha₃ h12 h13 h23 hb n (by omega)
  rw [h, ← sum_MD_filter_bridge_gen (n - 4) (fun d : Polynomial F => d.eval 0 = b) liou]
  have hc : (∑ d ∈ MD (F := F) (n - 4),
        @ite ℤ (d.eval 0 = b) (Classical.propDecidable _) (liou d) 0)
      = ∑ d ∈ MD (F := F) (n - 4), if d.eval 0 = b then liou d else 0 :=
    Finset.sum_congr rfl fun d _ => ite_dec _ _ _ _
  rw [hc]
  by_cases h2 : (n - 4) % 2 = 1
  · rw [if_pos h2]
    exact liou_coset_odd (n - 4) (by omega) h2 b hb
  · rw [if_neg h2]
    exact liou_coset_even (n - 4) (by omega) (by omega) b hb

theorem F2tMixedLambdaConstantTermLaw : ∀ (n : ℕ), 3 ≤ n →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial (ZMod 2) → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) ∣
        polyOf c - Polynomial.X * (Polynomial.X - Polynomial.C 1))
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    if (n - 2) % 2 = 1 then -((2 : ℤ) ^ ((n - 3) / 2)) else 0 := by
  intro n hn polyOf liouville
  exact f2_mixed_liou_filter n hn

theorem FqTrilinearMixedCosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ a₃ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b ≠ 0 →
  ∀ (n : ℕ), 4 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 4) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 4) + ∑ i : Fin (n - 4), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))) ∣
        polyOf c - Polynomial.C b * Polynomial.X *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    ∑ c ∈ @Finset.filter (Fin (n - 4) → F)
      (fun c : Fin (n - 4) → F => (polyOf' c).eval 0 = b ∧
        ¬ (Polynomial.X - Polynomial.C a₁) ∣ polyOf' c ∧
        ¬ (Polynomial.X - Polynomial.C a₂) ∣ polyOf' c ∧
        ¬ (Polynomial.X - Polynomial.C a₃) ∣ polyOf' c)
      (Classical.decPred _) Finset.univ, μ (polyOf' c) := by
  intro F _ _ _ a₁ a₂ a₃ b ha₁ ha₂ ha₃ h12 h13 h23 hb n hn polyOf polyOf' μ
  exact sum_moebius_trilinear_filter a₁ a₂ a₃ b ha₁ ha₂ ha₃ h12 h13 h23 hb n hn

end Wave150A

namespace Conjectures.TwinPrimes

theorem FqLiouvilleConstantTermCosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (b : F), b ≠ 0 →
  ∀ (k : ℕ), 1 ≤ k →
  let polyOf : (Fin k → F) → Polynomial F := fun c =>
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin k → F)
      (fun c : Fin k → F => (polyOf c).eval 0 = b)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    if k % 2 = 1 then -((Fintype.card F : ℤ) ^ ((k - 1) / 2))
    else (Fintype.card F : ℤ) ^ (k / 2 - 1) *
      (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) :=
  Wave150A.FqLiouvilleConstantTermCosetLaw

theorem FqLiouvilleDegreeTotalLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ),
  let polyOf : (Fin k → F) → Polynomial F := fun c =>
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c : Fin k → F, liouville (polyOf c)) =
    if k % 2 = 0 then (Fintype.card F : ℤ) ^ (k / 2)
    else -((Fintype.card F : ℤ) ^ ((k + 1) / 2)) :=
  Wave150A.FqLiouvilleDegreeTotalLaw

theorem FqPrimePowerLiouvilleStratumLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P : Polynomial F), P.Monic → Irreducible P →
  ∀ (e n : ℕ), (e + 1) * P.natDegree ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => P ^ e ∣ polyOf c)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) -
    (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => P ^ (e + 1) ∣ polyOf c)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    (-1) ^ e *
      ((if (n - e * P.natDegree) % 2 = 0 then (Fintype.card F : ℤ) ^ ((n - e * P.natDegree) / 2)
        else -((Fintype.card F : ℤ) ^ ((n - e * P.natDegree + 1) / 2))) +
       (if (n - (e + 1) * P.natDegree) % 2 = 0 then
          (Fintype.card F : ℤ) ^ ((n - (e + 1) * P.natDegree) / 2)
        else -((Fintype.card F : ℤ) ^ ((n - (e + 1) * P.natDegree + 1) / 2)))) :=
  Wave150A.FqPrimePowerLiouvilleStratumLaw

theorem FqTrilinearMixedLiouvilleLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ a₃ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b ≠ 0 →
  ∀ (n : ℕ), 5 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 4) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 4) + ∑ i : Fin (n - 4), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))) ∣
        polyOf c - Polynomial.C b * Polynomial.X *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))))
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    if (n - 4) % 2 = 1 then -((Fintype.card F : ℤ) ^ ((n - 5) / 2))
    else (Fintype.card F : ℤ) ^ ((n - 4) / 2 - 1) *
      (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) :=
  Wave150A.FqTrilinearMixedLiouvilleLaw

theorem F2tMixedLambdaConstantTermLaw : ∀ (n : ℕ), 3 ≤ n →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial (ZMod 2) → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C 1) ∣
        polyOf c - Polynomial.X * (Polynomial.X - Polynomial.C 1))
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    if (n - 2) % 2 = 1 then -((2 : ℤ) ^ ((n - 3) / 2)) else 0 :=
  Wave150A.F2tMixedLambdaConstantTermLaw

theorem FqTrilinearMixedCosetLaw : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ a₃ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b ≠ 0 →
  ∀ (n : ℕ), 4 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 4) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 4) + ∑ i : Fin (n - 4), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))) ∣
        polyOf c - Polynomial.C b * Polynomial.X *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    ∑ c ∈ @Finset.filter (Fin (n - 4) → F)
      (fun c : Fin (n - 4) → F => (polyOf' c).eval 0 = b ∧
        ¬ (Polynomial.X - Polynomial.C a₁) ∣ polyOf' c ∧
        ¬ (Polynomial.X - Polynomial.C a₂) ∣ polyOf' c ∧
        ¬ (Polynomial.X - Polynomial.C a₃) ∣ polyOf' c)
      (Classical.decPred _) Finset.univ, μ (polyOf' c) :=
  Wave150A.FqTrilinearMixedCosetLaw

end Conjectures.TwinPrimes
