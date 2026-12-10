import Mathlib

/-!
# Wave 151-A: the trilinear closed form, the r-factor mixed reduction, the square-divisor
# expansion, the quadratic-residue cancellation, the Liouville coset variance and the
# F_2[T] quadratic/cubic prime-power Liouville laws

Author: nap <249539153+CappuChira@users.noreply.github.com>

This file proves, with zero placeholders and only the standard assumptions
`propext`, `Classical.choice`, `Quot.sound`, the six new `twin-primes` tasks of
`out/wave151a_pack.json`:

1. `L-twin-primes-fq-trilinear-mixed-closed-form`
2. `L-twin-primes-fq-quartilinear-mixed-reduction`
3. `L-twin-primes-fq-liouville-square-divisor-expansion`
4. `L-twin-primes-fq-quadratic-residue-cancellation`
5. `L-twin-primes-fq-liouville-coset-variance`
6. `L-twin-primes-f2t-prime-power-liouville-laws`

The polynomial machinery of sections `Basics`, `MonicDeg`, `Moebius`, `Cosets`, `Helpers`,
`Lambda`, `SqDiv` and `LiouStratum` is the Wave 150-A certified base, reproduced verbatim.
-/

open Polynomial
open Classical

namespace Wave151A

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


/-! ### machinery: the linear-factor product over a list -/

section LinProd

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The product of the linear factors `X - C a` over a list `as`. -/
noncomputable def linProd (as : List F) : Polynomial F :=
  (as.map (fun a => X - C a)).prod

theorem linProd_nil : linProd ([] : List F) = 1 := by
  simp [linProd]

theorem linProd_cons (a : F) (as : List F) :
    linProd (a :: as) = (X - C a) * linProd as := by
  simp [linProd]

theorem linProd_monic (as : List F) : (linProd as).Monic := by
  induction as with
  | nil => simp [linProd]
  | cons a as ih =>
    rw [linProd_cons]
    exact (monic_X_sub_C a).mul ih

theorem linProd_ne_zero (as : List F) : linProd as ≠ 0 :=
  (linProd_monic as).ne_zero

theorem linProd_natDegree (as : List F) : (linProd as).natDegree = as.length := by
  induction as with
  | nil => simp [linProd]
  | cons a as ih =>
    rw [linProd_cons, List.length_cons]
    have h1 : (X - C a : Polynomial F) ≠ 0 := (monic_X_sub_C a).ne_zero
    rw [natDegree_mul h1 (linProd_ne_zero as), natDegree_X_sub_C, ih]
    omega

theorem not_dvd_mul_of_not_dvd (P L g : Polynomial F) (hPi : Irreducible P) (hL : Irreducible L)
    (hPL : ¬ P ∣ L) : ¬ P ∣ L * g ↔ ¬ P ∣ g := by
  constructor
  · intro h hPg
    exact h (dvd_mul_of_dvd_right hPg L)
  · intro h hP
    exact h ((hPi.isRelPrime_iff_not_dvd.mpr hPL).dvd_of_dvd_mul_left hP)

theorem X_sub_C_dvd_iff (a : F) (g : Polynomial F) : (X - C a) ∣ g ↔ g.eval a = 0 := by
  rw [dvd_iff_isRoot, IsRoot.def]

theorem X_sub_C_not_dvd_X_sub_C {a a' : F} (h : a' ≠ a) : ¬ (X - C a') ∣ (X - C a) := by
  rw [X_sub_C_dvd_iff]
  simp [sub_ne_zero.mpr h]

theorem linProd_eval (as : List F) (x : F) :
    (linProd as).eval x = (as.map (fun a => x - a)).prod := by
  induction as with
  | nil => simp [linProd]
  | cons a as ih =>
    rw [linProd_cons, eval_mul, eval_sub, eval_X, eval_C, ih, List.map_cons, List.prod_cons]

theorem linProd_eval_ne_zero {as : List F} {x : F} (h : x ∉ as) :
    (linProd as).eval x ≠ 0 := by
  rw [linProd_eval]
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.prod_cons]
    have hne : x - a ≠ 0 := sub_ne_zero.mpr (fun h' => h (h' ▸ List.mem_cons_self))
    have hrest : (as.map (fun a => x - a)).prod ≠ 0 :=
      ih (fun h' => h (List.mem_cons_of_mem a h'))
    exact mul_ne_zero hne hrest

theorem X_sub_C_not_dvd_linProd {a : F} {as : List F} (h : a ∉ as) :
    ¬ (X - C a) ∣ linProd as := by
  rw [X_sub_C_dvd_iff]
  exact linProd_eval_ne_zero h

end LinProd

/-! ### machinery: the restricted constant-term Moebius sum -/

section RestrictedCoset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Moebius sum over the monic degree-`m` polynomials with constant term `c` that avoid
every linear factor `X - C a`, `a ∈ as`. -/
noncomputable def RS (as : List F) (m : ℕ) (c : F) : ℤ :=
  ∑ G ∈ MD m, if G.eval 0 = c ∧ (∀ a ∈ as, ¬ (X - C a) ∣ G) then moeb G else 0

theorem RS_nil (m : ℕ) (c : F) : RS (F := F) [] m c = cosetSum m c := by
  unfold RS cosetSum
  refine Finset.sum_congr rfl fun G _ => ?_
  simp

/-- The `E_r` recursion: peeling one linear factor. -/
theorem RS_cons (a : F) (as : List F) (ha0 : a ≠ 0) (ha : a ∉ as) (m : ℕ) (hm : 1 ≤ m)
    (c : F) :
    RS (a :: as) m c = RS as m c + RS (a :: as) (m - 1) (c / (-a)) := by
  set L : Polynomial F := X - C a
  have hLm : L.Monic := monic_X_sub_C a
  have hLi : Irreducible L := irreducible_X_sub_C a
  have hL0 : L ≠ 0 := hLi.ne_zero
  have hnd : L.natDegree = 1 := natDegree_X_sub_C a
  have hne : -a ≠ 0 := neg_ne_zero.mpr ha0
  set A : Polynomial F → Prop := fun G => G.eval 0 = c ∧ (∀ a' ∈ as, ¬ (X - C a') ∣ G)
  have hRSas : RS (F := F) as m c = ∑ G ∈ MD m, if A G then moeb G else 0 := by
    unfold RS
    rfl
  have hRScons : RS (F := F) (a :: as) m c =
      ∑ G ∈ MD m, if A G ∧ ¬ L ∣ G then moeb G else 0 := by
    unfold RS
    refine Finset.sum_congr rfl fun G _ => ?_
    have heq : (G.eval 0 = c ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ G)) ↔ (A G ∧ ¬ L ∣ G) := by
      simp only [A, L, List.forall_mem_cons]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨h1, h2, h3⟩
    by_cases h : G.eval 0 = c ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ G)
    · rw [if_pos h, if_pos (heq.mp h)]
    · rw [if_neg h, if_neg (mt heq.mpr h)]
  have hsplit : RS (F := F) as m c = RS (a :: as) m c +
      ∑ G ∈ MD m, if A G ∧ L ∣ G then moeb G else 0 := by
    rw [hRSas, hRScons, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun G _ => ?_
    by_cases hA : A G <;> by_cases hL : L ∣ G <;> simp [hA, hL]
  have hre : (∑ G ∈ MD m, if A G ∧ L ∣ G then moeb G else 0)
      = -(RS (F := F) (a :: as) (m - 1) (c / (-a))) := by
    have h1 : (∑ G ∈ MD m, if A G ∧ L ∣ G then moeb G else 0)
        = ∑ G ∈ ((MD m).filter (fun G => L ∣ G)).filter A, moeb G := by
      rw [← Finset.sum_filter]
      congr 1
      apply Finset.ext
      intro G
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h3⟩, h2⟩
      · rintro ⟨⟨h1, h3⟩, h2⟩
        exact ⟨h1, h2, h3⟩
    rw [h1, Finset.sum_filter]
    have hn : m = (m - 1) + L.natDegree := by rw [hnd]; omega
    rw [sum_filter_dvd_MD_eq hn hLm hL0 (fun G => if A G then moeb G else 0)]
    have hpt : ∀ H : Polynomial F, (if A (L * H) then moeb (L * H) else 0)
        = -(if H.eval 0 = c / (-a) ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ H)
            then moeb H else 0) := by
      intro H
      have hAiff : A (L * H) ↔ (H.eval 0 = c / (-a) ∧ ∀ a' ∈ as, ¬ (X - C a') ∣ H) := by
        simp only [A]
        constructor
        · rintro ⟨he, h1⟩
          refine ⟨?_, fun a' ha' => ?_⟩
          · rw [eval_mul, eval_sub, eval_X, eval_C, zero_sub] at he
            rw [eq_div_iff hne]
            linear_combination he
          · have hne' : a' ≠ a := fun h => ha (h ▸ ha')
            exact (not_dvd_mul_of_not_dvd (X - C a') L H (irreducible_X_sub_C a') hLi
              (X_sub_C_not_dvd_X_sub_C hne')).mp (h1 a' ha')
        · rintro ⟨he, h1⟩
          refine ⟨?_, fun a' ha' => ?_⟩
          · rw [eval_mul, eval_sub, eval_X, eval_C, zero_sub, he]
            rw [← mul_div_assoc, mul_div_cancel_left₀ _ hne]
          · have hne' : a' ≠ a := fun h => ha (h ▸ ha')
            exact (not_dvd_mul_of_not_dvd (X - C a') L H (irreducible_X_sub_C a') hLi
              (X_sub_C_not_dvd_X_sub_C hne')).mpr (h1 a' ha')
      by_cases hL : L ∣ H
      · have hnotB : ¬ (H.eval 0 = c / (-a) ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ H)) :=
          fun ⟨_, h2⟩ => h2 a List.mem_cons_self hL
        have hLHS : (if A (L * H) then moeb (L * H) else 0) = 0 := by
          rw [moeb_mul_irreducible hLi]
          by_cases hA' : A (L * H) <;> simp [hA', hL]
        rw [hLHS, if_neg hnotB]
        ring
      · by_cases hA' : A (L * H)
        · have hB' : H.eval 0 = c / (-a) ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ H) := by
            have hB := hAiff.mp hA'
            refine ⟨hB.1, ?_⟩
            intro a' ha'
            rcases List.mem_cons.mp ha' with hEq | hmem
            · rw [hEq]; exact hL
            · exact hB.2 a' hmem
          rw [if_pos hA', if_pos hB', moeb_mul_irreducible hLi, if_neg hL]
        · have hnotB : ¬ (H.eval 0 = c / (-a) ∧ (∀ a' ∈ a :: as, ¬ (X - C a') ∣ H)) := by
            rintro ⟨h1, h2⟩
            apply hA'
            exact hAiff.mpr ⟨h1, fun a' ha' => h2 a' (List.mem_cons_of_mem a ha')⟩
          rw [if_neg hA', if_neg hnotB]
          ring
    simp_rw [hpt]
    unfold RS
    rw [Finset.sum_neg_distrib]
  linear_combination -hsplit - hre

/-- The alternating monomial counts. -/
noncomputable def cnt1 (a₁ : F) (k : ℕ) (b : F) : ℤ :=
  ∑ e₁ ∈ Finset.range (k + 1), if e₁ = k ∧ b = (-a₁) ^ e₁ then 1 else 0

noncomputable def cnt2 (a₁ a₂ : F) (k : ℕ) (b : F) : ℤ :=
  ∑ e₁ ∈ Finset.range (k + 1), ∑ e₂ ∈ Finset.range (k + 1),
    if e₁ + e₂ = k ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ then 1 else 0

noncomputable def cnt3 (a₁ a₂ a₃ : F) (k : ℕ) (b : F) : ℤ :=
  ∑ e₁ ∈ Finset.range (k + 1), ∑ e₂ ∈ Finset.range (k + 1), ∑ e₃ ∈ Finset.range (k + 1),
    if e₁ + e₂ + e₃ = k ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃ then 1 else 0

theorem cnt1_eq (a₁ : F) (k : ℕ) (b : F) :
    cnt1 a₁ k b = if b = (-a₁) ^ k then 1 else 0 := by
  unfold cnt1
  rw [Finset.sum_eq_single k]
  · simp
  · intro e _ he
    rw [if_neg]
    rintro ⟨h, _⟩
    omega
  · intro hk
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

theorem cnt2_zero (a₁ a₂ : F) (b : F) :
    cnt2 a₁ a₂ 0 b = if b = 1 then 1 else 0 := by
  unfold cnt2
  rw [Finset.sum_range_one, Finset.sum_range_one]
  by_cases hb : b = 1 <;> simp [hb]

theorem cnt3_zero (a₁ a₂ a₃ : F) (b : F) :
    cnt3 a₁ a₂ a₃ 0 b = if b = 1 then 1 else 0 := by
  unfold cnt3
  rw [Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_one]
  by_cases hb : b = 1 <;> simp [hb]

theorem cnt2_succ (a₁ a₂ : F) (k : ℕ) (b : F) (ha₂ : a₂ ≠ 0) :
    cnt2 a₁ a₂ (k + 1) b = cnt1 a₁ (k + 1) b + cnt2 a₁ a₂ k (b / (-a₂)) := by
  have hne : -a₂ ≠ 0 := neg_ne_zero.mpr ha₂
  unfold cnt2 cnt1
  have hstep : (∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 2),
        if e₁ + e₂ = k + 1 ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ then (1 : ℤ) else 0)
      = (∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 1),
          if e₁ + e₂ = k ∧ b / (-a₂) = (-a₁) ^ e₁ * (-a₂) ^ e₂ then (1 : ℤ) else 0)
        + (∑ e₁ ∈ Finset.range (k + 2),
          if e₁ = k + 1 ∧ b = (-a₁) ^ e₁ then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun e₂ _ => ?_
      by_cases h : e₁ + (e₂ + 1) = k + 1 ∧ b = (-a₁) ^ e₁ * (-a₂) ^ (e₂ + 1)
      · rw [if_pos h, if_pos]
        refine ⟨by omega, ?_⟩
        rw [div_eq_iff hne]
        rw [pow_succ] at h
        linear_combination h.2
      · rw [if_neg h, if_neg]
        rintro ⟨h1, h2⟩
        apply h
        refine ⟨by omega, ?_⟩
        rw [div_eq_iff hne] at h2
        rw [pow_succ]
        linear_combination h2
    · by_cases h : e₁ + 0 = k + 1 ∧ b = (-a₁) ^ e₁ * (-a₂) ^ 0
      · rw [if_pos h, if_pos]
        exact ⟨by omega, by rw [h.2]; ring⟩
      · rw [if_neg h, if_neg]
        rintro ⟨h1, h2⟩
        apply h
        exact ⟨by omega, by rw [h2]; ring⟩
  have hshrink : (∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 1),
        if e₁ + e₂ = k ∧ b / (-a₂) = (-a₁) ^ e₁ * (-a₂) ^ e₂ then (1 : ℤ) else 0)
      = ∑ e₁ ∈ Finset.range (k + 1), ∑ e₂ ∈ Finset.range (k + 1),
        if e₁ + e₂ = k ∧ b / (-a₂) = (-a₁) ^ e₁ * (-a₂) ^ e₂ then (1 : ℤ) else 0 := by
    rw [Finset.sum_range_succ]
    have hlast : (∑ e₂ ∈ Finset.range (k + 1),
        if k + 1 + e₂ = k ∧ b / (-a₂) = (-a₁) ^ (k + 1) * (-a₂) ^ e₂
        then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e₂ _ => ?_
      rw [if_neg]
      rintro ⟨h, _⟩
      omega
    rw [hlast, add_zero]
  rw [hstep, hshrink, add_comm]

theorem cnt3_succ (a₁ a₂ a₃ : F) (k : ℕ) (b : F) (ha₃ : a₃ ≠ 0) :
    cnt3 a₁ a₂ a₃ (k + 1) b = cnt2 a₁ a₂ (k + 1) b + cnt3 a₁ a₂ a₃ k (b / (-a₃)) := by
  have hne : -a₃ ≠ 0 := neg_ne_zero.mpr ha₃
  unfold cnt3 cnt2
  have hstep : (∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 2),
        ∑ e₃ ∈ Finset.range (k + 2),
        if e₁ + e₂ + e₃ = k + 1 ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃ then (1 : ℤ) else 0)
      = (∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 2),
          ∑ e₃ ∈ Finset.range (k + 1),
          if e₁ + e₂ + e₃ = k ∧ b / (-a₃) = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃
          then (1 : ℤ) else 0)
        + (∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 2),
          if e₁ + e₂ = k + 1 ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_range_succ']
    congr 1
    · refine Finset.sum_congr rfl fun e₃ _ => ?_
      by_cases h : e₁ + e₂ + (e₃ + 1) = k + 1 ∧
          b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ (e₃ + 1)
      · rw [if_pos h, if_pos]
        refine ⟨by omega, ?_⟩
        rw [div_eq_iff hne]
        rw [pow_succ] at h
        linear_combination h.2
      · rw [if_neg h, if_neg]
        rintro ⟨h1, h2⟩
        apply h
        refine ⟨by omega, ?_⟩
        rw [div_eq_iff hne] at h2
        rw [pow_succ]
        linear_combination h2
    · by_cases h : e₁ + e₂ + 0 = k + 1 ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ 0
      · rw [if_pos h, if_pos]
        exact ⟨by omega, by rw [h.2]; ring⟩
      · rw [if_neg h, if_neg]
        rintro ⟨h1, h2⟩
        apply h
        exact ⟨by omega, by rw [h2]; ring⟩
  have hshrink : (∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 2),
        ∑ e₃ ∈ Finset.range (k + 1),
        if e₁ + e₂ + e₃ = k ∧ b / (-a₃) = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃
        then (1 : ℤ) else 0)
      = ∑ e₁ ∈ Finset.range (k + 1), ∑ e₂ ∈ Finset.range (k + 1),
        ∑ e₃ ∈ Finset.range (k + 1),
        if e₁ + e₂ + e₃ = k ∧ b / (-a₃) = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃
        then (1 : ℤ) else 0 := by
    have h2 : (∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 2),
          ∑ e₃ ∈ Finset.range (k + 1),
          if e₁ + e₂ + e₃ = k ∧ b / (-a₃) = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃
          then (1 : ℤ) else 0)
        = ∑ e₁ ∈ Finset.range (k + 2), ∑ e₂ ∈ Finset.range (k + 1),
          ∑ e₃ ∈ Finset.range (k + 1),
          if e₁ + e₂ + e₃ = k ∧ b / (-a₃) = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃
          then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.sum_range_succ]
      have hz : (∑ e₃ ∈ Finset.range (k + 1),
          if e₁ + (k + 1) + e₃ = k ∧ b / (-a₃) = (-a₁) ^ e₁ * (-a₂) ^ (k + 1) * (-a₃) ^ e₃
          then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e₃ _ => ?_
        rw [if_neg]
        rintro ⟨h, _⟩
        omega
      rw [hz, add_zero]
    rw [h2, Finset.sum_range_succ]
    have hz : (∑ e₂ ∈ Finset.range (k + 1), ∑ e₃ ∈ Finset.range (k + 1),
        if k + 1 + e₂ + e₃ = k ∧ b / (-a₃) = (-a₁) ^ (k + 1) * (-a₂) ^ e₂ * (-a₃) ^ e₃
        then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun e₂ _ => Finset.sum_eq_zero fun e₃ _ => ?_
      rw [if_neg]
      rintro ⟨h, _⟩
      omega
    rw [hz, add_zero]
  rw [hstep, hshrink, add_comm]

end RestrictedCoset


/-! ### the general Moebius peeling step with an extra coprimality predicate -/

section PeelGen

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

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

end PeelGen

/-! ### the exact closed forms for the restricted constant-term Moebius sums -/

section ClosedForm

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem RS_zero (as : List F) (c : F) : RS (F := F) as 0 c = if c = 1 then 1 else 0 := by
  unfold RS
  rw [MD_zero, Finset.sum_singleton]
  have hne : ∀ a : F, ¬ (X - C a) ∣ (1 : Polynomial F) := by
    intro a h
    have h1 := (X_sub_C_dvd_iff a 1).mp h
    rw [eval_one] at h1
    exact one_ne_zero h1
  by_cases hc : c = 1
  · have hcond : (1 : Polynomial F).eval 0 = c ∧
        (∀ a ∈ as, ¬ (X - C a) ∣ (1 : Polynomial F)) :=
      ⟨by rw [eval_one]; exact hc.symm, fun a _ => hne a⟩
    rw [if_pos hcond, if_pos hc, moeb_one]
  · have hnot : ¬ ((1 : Polynomial F).eval 0 = c ∧
        (∀ a ∈ as, ¬ (X - C a) ∣ (1 : Polynomial F))) := by
      rintro ⟨h1, _⟩
      rw [eval_one] at h1
      exact hc h1.symm
    rw [if_neg hnot, if_neg hc]

theorem cnt2_comm (a₁ a₂ : F) (k : ℕ) (b : F) : cnt2 a₁ a₂ k b = cnt2 a₂ a₁ k b := by
  unfold cnt2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun e₁ _ => ?_
  by_cases h : e₁ + e₂ = k ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂
  · rw [if_pos h, if_pos]
    exact ⟨by omega, by rw [h.2, mul_comm]⟩
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    apply h
    exact ⟨by omega, by rw [h2, mul_comm]⟩

theorem cnt3_cyc (a₁ a₂ a₃ : F) (k : ℕ) (b : F) :
    cnt3 a₁ a₂ a₃ k b = cnt3 a₂ a₃ a₁ k b := by
  unfold cnt3
  have hswap : (∑ e₁ ∈ Finset.range (k + 1), ∑ e₂ ∈ Finset.range (k + 1),
        ∑ e₃ ∈ Finset.range (k + 1),
        if e₁ + e₂ + e₃ = k ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃ then (1 : ℤ) else 0)
      = ∑ e₂ ∈ Finset.range (k + 1), ∑ e₃ ∈ Finset.range (k + 1),
        ∑ e₁ ∈ Finset.range (k + 1),
        if e₁ + e₂ + e₃ = k ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃ then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun e₃ _ =>
    Finset.sum_congr rfl fun e₁ _ => ?_
  by_cases h : e₁ + e₂ + e₃ = k ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃
  · rw [if_pos h, if_pos]
    exact ⟨by omega, by rw [h.2]; ring⟩
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    apply h
    exact ⟨by omega, by rw [h2]; ring⟩

theorem cnt2_succ' (a₁ a₂ : F) (k : ℕ) (b : F) (ha₁ : a₁ ≠ 0) :
    cnt2 a₁ a₂ (k + 1) b = cnt1 a₂ (k + 1) b + cnt2 a₁ a₂ k (b / (-a₁)) := by
  rw [cnt2_comm a₁ a₂ (k + 1) b, cnt2_succ a₂ a₁ k b ha₁, cnt2_comm a₂ a₁ k (b / (-a₁))]

theorem cnt3_succ' (a₁ a₂ a₃ : F) (k : ℕ) (b : F) (ha₁ : a₁ ≠ 0) :
    cnt3 a₁ a₂ a₃ (k + 1) b = cnt2 a₂ a₃ (k + 1) b + cnt3 a₁ a₂ a₃ k (b / (-a₁)) := by
  rw [cnt3_cyc a₁ a₂ a₃ (k + 1) b, cnt3_succ a₂ a₃ a₁ k b ha₁,
    ← cnt3_cyc a₁ a₂ a₃ k (b / (-a₁))]

theorem closed1 (a₁ : F) (ha₁ : a₁ ≠ 0) :
    ∀ (k : ℕ) (c : F), c ≠ 0 → RS [a₁] k c = cnt1 a₁ k c - (k.choose 1 : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [RS_zero, cnt1_eq, Nat.choose_one_right, Nat.cast_zero, sub_zero, pow_zero]
    · have hrec : RS (F := F) [a₁] k c =
          RS [] k c + RS [a₁] (k - 1) (c / (-a₁)) :=
        RS_cons a₁ [] ha₁ (by simp) k hk c
      rw [RS_nil, cosetSum_eq_neg_one k hk c hc] at hrec
      have hne' : c / (-a₁) ≠ 0 := div_ne_zero hc (neg_ne_zero.mpr ha₁)
      rw [ih (k - 1) (by omega) (c / (-a₁)) hne'] at hrec
      have hne2 : -a₁ ≠ 0 := neg_ne_zero.mpr ha₁
      have hcnt : cnt1 a₁ (k - 1) (c / (-a₁)) = cnt1 a₁ k c := by
        rw [cnt1_eq, cnt1_eq]
        have hpow : (-a₁) ^ k = (-a₁) ^ (k - 1) * (-a₁) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega]
          rw [pow_succ]
        by_cases h : c / (-a₁) = (-a₁) ^ (k - 1)
        · rw [if_pos h, if_pos]
          rw [div_eq_iff hne2] at h
          rw [hpow]
          linear_combination h
        · rw [if_neg h, if_neg]
          intro h2
          apply h
          rw [div_eq_iff hne2]
          rw [hpow] at h2
          linear_combination h2
      rw [hcnt] at hrec
      have hch : ((k - 1).choose 1 : ℤ) = (k : ℤ) - 1 := by
        rw [Nat.choose_one_right]; omega
      have hch2 : (k.choose 1 : ℤ) = (k : ℤ) := by rw [Nat.choose_one_right]
      rw [hch] at hrec
      rw [hch2]
      linarith

theorem closed2 (a₁ a₂ : F) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (h12 : a₁ ≠ a₂) :
    ∀ (k : ℕ) (c : F), c ≠ 0 →
      RS [a₁, a₂] k c = cnt2 a₁ a₂ k c - ((k + 1).choose 2 : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [RS_zero, cnt2_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, sub_zero]
    · have hrec : RS (F := F) [a₁, a₂] k c =
          RS [a₂] k c + RS [a₁, a₂] (k - 1) (c / (-a₁)) :=
        RS_cons a₁ [a₂] ha₁ (by simp [h12]) k hk c
      rw [closed1 a₂ ha₂ k c hc] at hrec
      have hne' : c / (-a₁) ≠ 0 := div_ne_zero hc (neg_ne_zero.mpr ha₁)
      rw [ih (k - 1) (by omega) (c / (-a₁)) hne'] at hrec
      have hcnt : cnt2 a₁ a₂ k c = cnt1 a₂ k c + cnt2 a₁ a₂ (k - 1) (c / (-a₁)) := by
        have h := cnt2_succ' a₁ a₂ (k - 1) c ha₁
        have hk' : k - 1 + 1 = k := by omega
        rw [hk'] at h
        exact h
      have hch : ((k - 1 + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) := by
        rw [show k - 1 + 1 = k by omega]
      rw [hch] at hrec
      have hpas : ((k + 1).choose 2 : ℤ) = (k.choose 2 : ℤ) + (k : ℤ) := by
        have h := Nat.choose_succ_succ k 1
        have h' : (k + 1).choose 2 = k + k.choose 2 := by simpa using h
        rw [h', Nat.cast_add]
        ring
      have hch2 : (k.choose 1 : ℤ) = (k : ℤ) := by rw [Nat.choose_one_right]
      rw [hch2] at hrec
      linarith

theorem closed3 (a₁ a₂ a₃ : F) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃) :
    ∀ (k : ℕ) (c : F), c ≠ 0 →
      RS [a₁, a₂, a₃] k c = cnt3 a₁ a₂ a₃ k c - ((k + 2).choose 3 : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c hc
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [RS_zero, cnt3_zero, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, sub_zero]
    · have hrec : RS (F := F) [a₁, a₂, a₃] k c =
          RS [a₂, a₃] k c + RS [a₁, a₂, a₃] (k - 1) (c / (-a₁)) :=
        RS_cons a₁ [a₂, a₃] ha₁ (by simp [h12, h13]) k hk c
      rw [closed2 a₂ a₃ ha₂ ha₃ h23 k c hc] at hrec
      have hne' : c / (-a₁) ≠ 0 := div_ne_zero hc (neg_ne_zero.mpr ha₁)
      rw [ih (k - 1) (by omega) (c / (-a₁)) hne'] at hrec
      have hcnt : cnt3 a₁ a₂ a₃ k c =
          cnt2 a₂ a₃ k c + cnt3 a₁ a₂ a₃ (k - 1) (c / (-a₁)) := by
        have h := cnt3_succ' a₁ a₂ a₃ (k - 1) c ha₁
        have hk' : k - 1 + 1 = k := by omega
        rw [hk'] at h
        exact h
      have hch : ((k - 1 + 2).choose 3 : ℤ) = ((k + 1).choose 3 : ℤ) := by
        rw [show k - 1 + 2 = k + 1 by omega]
      rw [hch] at hrec
      have hpas : ((k + 2).choose 3 : ℤ) = ((k + 1).choose 3 : ℤ) + ((k + 1).choose 2 : ℤ) := by
        have h := Nat.choose_succ_succ (k + 1) 2
        have h' : (k + 2).choose 3 = (k + 1).choose 2 + (k + 1).choose 3 := by simpa using h
        rw [h', Nat.cast_add]
        ring
      linarith

end ClosedForm

/-! ### the general r-factor mixed reduction -/

section RFactor

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem RF_gen : ∀ (as : List F), as.Nodup → (∀ a ∈ as, a ≠ 0) →
    ∀ (Q : Polynomial F → Prop) [DecidablePred Q],
      (∀ a ∈ as, ∀ g : Polynomial F, Q ((X - C a) * g) ↔ Q g) →
      ∀ (m : ℕ), as.length ≤ m → ∀ (b : F), b ≠ 0 →
        (∑ d ∈ MD m, if X * linProd as ∣ d - C b * linProd as then
            (if Q d then moeb d else 0) else 0)
          = (-1) ^ as.length * (∑ J ∈ MD (m - as.length), if X ∣ J - C b then
              (if (∀ a ∈ as, ¬ (X - C a) ∣ J) then (if Q J then moeb J else 0) else 0) else 0) := by
  intro as
  induction as with
  | nil =>
    intro _ _ Q _ _ m _ b _
    simp [linProd]
  | cons a as ih =>
    intro hnodup hne Q _ hQ m hm b hb
    have ha0 : a ≠ 0 := hne a List.mem_cons_self
    have ha : a ∉ as := (List.nodup_cons.mp hnodup).1
    have hnd' : as.Nodup := (List.nodup_cons.mp hnodup).2
    have hne' : ∀ a' ∈ as, a' ≠ 0 := fun a' h => hne a' (List.mem_cons_of_mem a h)
    have hQa : ∀ g : Polynomial F, Q ((X - C a) * g) ↔ Q g := hQ a List.mem_cons_self
    have hLi : Irreducible (X - C a) := irreducible_X_sub_C a
    have h1 : (∑ d ∈ MD m, if X * linProd (a :: as) ∣ d - C b * linProd (a :: as)
          then (if Q d then moeb d else 0) else 0)
        = -(∑ g ∈ MD (m - 1), if X * linProd as ∣ g - C b * linProd as
            then (if ¬ (X - C a) ∣ g then (if Q g then moeb g else 0) else 0) else 0) := by
      have e1 : X * linProd (a :: as) = (X - C a) * (X * linProd as) := by
        rw [linProd_cons]; ring
      have e2 : C b * linProd (a :: as) = (X - C a) * (C b * linProd as) := by
        rw [linProd_cons]; ring
      simp_rw [e1, e2]
      have h := sum_moebius_peel_one_gen (X - C a) (X * linProd as) (monic_X_sub_C a) hLi
        (C b * linProd as) m
        (by rw [natDegree_X_sub_C]; simp only [List.length_cons] at hm; omega) Q hQa
      rw [natDegree_X_sub_C] at h
      exact h
    set Q' : Polynomial F → Prop := fun g => ¬ (X - C a) ∣ g ∧ Q g
    have hQ' : ∀ a' ∈ as, ∀ g : Polynomial F, Q' ((X - C a') * g) ↔ Q' g := by
      intro a' ha' g
      have hne'' : a ≠ a' := fun h => ha (h ▸ ha')
      have hndv : ¬ (X - C a) ∣ (X - C a') * g ↔ ¬ (X - C a) ∣ g :=
        not_dvd_mul_of_not_dvd (X - C a) (X - C a') g hLi (irreducible_X_sub_C a')
          (X_sub_C_not_dvd_X_sub_C hne'')
      have hQa' : Q ((X - C a') * g) ↔ Q g := hQ a' (List.mem_cons_of_mem a ha') g
      simp only [Q']
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨hndv.mp h2, hQa'.mp h3⟩
      · rintro ⟨h2, h3⟩
        exact ⟨hndv.mpr h2, hQa'.mpr h3⟩
    have h2 := ih hnd' hne' Q' hQ' (m - 1) (by simp only [List.length_cons] at hm; omega) b hb
    have h3 : (∑ g ∈ MD (m - 1), if X * linProd as ∣ g - C b * linProd as
          then (if ¬ (X - C a) ∣ g then (if Q g then moeb g else 0) else 0) else 0)
        = (∑ g ∈ MD (m - 1), if X * linProd as ∣ g - C b * linProd as
          then (if Q' g then moeb g else 0) else 0) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases h : X * linProd as ∣ g - C b * linProd as
      · rw [if_pos h, if_pos h]
        by_cases h2' : (X - C a) ∣ g <;> by_cases h3' : Q g <;> simp [Q', h2', h3']
      · rw [if_neg h, if_neg h]
    have hS : (∑ J ∈ MD (m - 1 - as.length), if X ∣ J - C b then
          (if (∀ a' ∈ as, ¬ (X - C a') ∣ J) then (if Q' J then moeb J else 0) else 0) else 0)
        = (∑ J ∈ MD (m - (a :: as).length), if X ∣ J - C b then
          (if (∀ a' ∈ a :: as, ¬ (X - C a') ∣ J) then (if Q J then moeb J else 0) else 0)
          else 0) := by
      have hlen : m - 1 - as.length = m - (a :: as).length := by
        simp only [List.length_cons]; omega
      rw [hlen]
      refine Finset.sum_congr rfl fun J _ => ?_
      by_cases hX : X ∣ J - C b
      · rw [if_pos hX, if_pos hX]
        have hiff : (∀ a' ∈ a :: as, ¬ (X - C a') ∣ J) ↔
            ((∀ a' ∈ as, ¬ (X - C a') ∣ J) ∧ ¬ (X - C a) ∣ J) := by
          simp only [List.forall_mem_cons]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h2, h1⟩
          · rintro ⟨h2, h1⟩
            exact ⟨h1, h2⟩
        by_cases hA : ∀ a' ∈ as, ¬ (X - C a') ∣ J
        · by_cases hL : (X - C a) ∣ J
          · rw [if_pos hA, if_neg (mt hiff.mp (fun h => h.2 hL))]
            simp [Q', hL]
          · rw [if_pos hA, if_pos (hiff.mpr ⟨hA, hL⟩)]
            simp [Q', hL]
        · rw [if_neg hA, if_neg (mt hiff.mp (fun h => hA h.1))]
      · rw [if_neg hX, if_neg hX]
    rw [h1, h3, h2, hS]
    have hpow : (-1 : ℤ) ^ (a :: as).length = -((-1 : ℤ) ^ as.length) := by
      simp only [List.length_cons, pow_succ]
      ring
    rw [hpow]
    ring

theorem sum_moebius_mixed_list (as : List F) (hnodup : as.Nodup) (hne : ∀ a ∈ as, a ≠ 0)
    (hlen : 1 ≤ as.length) (n : ℕ) (hn : as.length + 1 ≤ n) (b : F) (hb : b ≠ 0) :
    (∑ d ∈ MD n, if X ^ 2 * linProd as ∣ d - C b * X * linProd as then moeb d else 0)
      = (-1) ^ (as.length + 1) *
        (∑ J ∈ MD (n - 1 - as.length), if J.eval 0 = b then
          (if (∀ a ∈ as, ¬ (X - C a) ∣ J) then moeb J else 0) else 0) := by
  have hX : ¬ (X : Polynomial F) ∣ C b * linProd as := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_mul, eval_C]
    have h0 : (linProd as).eval 0 ≠ 0 :=
      linProd_eval_ne_zero (fun h => hne 0 h rfl)
    exact mul_ne_zero hb h0
  have hstep : (∑ d ∈ MD n, if X ^ 2 * linProd as ∣ d - C b * X * linProd as
        then moeb d else 0)
      = -(∑ g ∈ MD (n - 1), if X * linProd as ∣ g - C b * linProd as
        then moeb g else 0) := by
    have h := sum_moebius_mixed_dilation X (linProd as) monic_X irreducible_X
      (C b * linProd as) hX 2 n (by omega) (by rw [natDegree_X]; omega)
    have e1 : C b * X * linProd as = X * (C b * linProd as) := by ring
    rw [e1, h, natDegree_X]
    have he : (2 - 1 : ℕ) = 1 := rfl
    rw [he, pow_one]
  have hgen := RF_gen as hnodup hne (fun _ : Polynomial F => True) (fun _ _ => by simp)
    (n - 1) (by omega) b hb
  have hrew : (∑ g ∈ MD (n - 1), if X * linProd as ∣ g - C b * linProd as then moeb g else 0)
      = (∑ g ∈ MD (n - 1), if X * linProd as ∣ g - C b * linProd as
        then (if (fun _ : Polynomial F => True) g then moeb g else 0) else 0) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : X * linProd as ∣ g - C b * linProd as
    · rw [if_pos h, if_pos h]; simp
    · rw [if_neg h, if_neg h]
  rw [hstep, hrew, hgen]
  have hsub : (∑ J ∈ MD (n - 1 - as.length), if X ∣ J - C b then
        (if (∀ a ∈ as, ¬ (X - C a) ∣ J) then
          (if (fun _ : Polynomial F => True) J then moeb J else 0) else 0) else 0)
      = (∑ J ∈ MD (n - 1 - as.length), if J.eval 0 = b then
        (if (∀ a ∈ as, ¬ (X - C a) ∣ J) then moeb J else 0) else 0) := by
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h : X ∣ J - C b
    · rw [if_pos h, if_pos ((X_dvd_sub_C_iff b J).mp h)]
      by_cases h2 : ∀ a ∈ as, ¬ (X - C a) ∣ J <;> simp [h2]
    · rw [if_neg h, if_neg (mt (X_dvd_sub_C_iff b J).mpr h)]
  rw [hsub]
  have hpow : (-1 : ℤ) ^ (as.length + 1) = -((-1 : ℤ) ^ as.length) := by
    rw [pow_succ]; ring
  rw [hpow]
  ring

end RFactor


/-! ### the six published statements, verbatim -/

section NoDecEq

variable {F : Type*} [Field F] [Fintype F]

theorem sum_MD_eq_sum_polyOf (j : ℕ) (g : Polynomial F → ℤ) :
    (∑ d ∈ MD j, g d) = ∑ c : Fin j → F, g (polyOf j c) := by
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective j hh)]

end NoDecEq

section Published

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem RS_eq_sum3 (a₁ a₂ a₃ : F) (m : ℕ) (c : F) :
    RS [a₁, a₂, a₃] m c = ∑ J ∈ MD m,
      if J.eval 0 = c ∧ ¬ (X - C a₁) ∣ J ∧ ¬ (X - C a₂) ∣ J ∧ ¬ (X - C a₃) ∣ J
      then moeb J else 0 := by
  unfold RS
  refine Finset.sum_congr rfl fun J _ => ?_
  have heq : (J.eval 0 = c ∧ (∀ a ∈ ([a₁, a₂, a₃] : List F), ¬ (X - C a) ∣ J)) ↔
      (J.eval 0 = c ∧ ¬ (X - C a₁) ∣ J ∧ ¬ (X - C a₂) ∣ J ∧ ¬ (X - C a₃) ∣ J) := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    tauto
  by_cases h : J.eval 0 = c ∧ (∀ a ∈ ([a₁, a₂, a₃] : List F), ¬ (X - C a) ∣ J)
  · rw [if_pos h, if_pos (heq.mp h)]
  · rw [if_neg h, if_neg (mt heq.mpr h)]

theorem RS_eq_sum4 (a₁ a₂ a₃ a₄ : F) (m : ℕ) (c : F) :
    RS [a₁, a₂, a₃, a₄] m c = ∑ J ∈ MD m,
      if J.eval 0 = c ∧ ¬ (X - C a₁) ∣ J ∧ ¬ (X - C a₂) ∣ J ∧ ¬ (X - C a₃) ∣ J ∧
        ¬ (X - C a₄) ∣ J
      then moeb J else 0 := by
  unfold RS
  refine Finset.sum_congr rfl fun J _ => ?_
  have heq : (J.eval 0 = c ∧ (∀ a ∈ ([a₁, a₂, a₃, a₄] : List F), ¬ (X - C a) ∣ J)) ↔
      (J.eval 0 = c ∧ ¬ (X - C a₁) ∣ J ∧ ¬ (X - C a₂) ∣ J ∧ ¬ (X - C a₃) ∣ J ∧
        ¬ (X - C a₄) ∣ J) := by
    simp only [List.forall_mem_cons, List.forall_mem_nil, and_true]
    tauto
  by_cases h : J.eval 0 = c ∧ (∀ a ∈ ([a₁, a₂, a₃, a₄] : List F), ¬ (X - C a) ∣ J)
  · rw [if_pos h, if_pos (heq.mp h)]
  · rw [if_neg h, if_neg (mt heq.mpr h)]

end Published

end Wave151A

open Wave151A

namespace Conjectures.TwinPrimes

section Published

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem FqTrilinearMixedClosedForm : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ a₃ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ → b ≠ 0 →
  ∀ (n : ℕ), 4 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))) ∣
        polyOf c - Polynomial.C b * Polynomial.X *
          ((Polynomial.X - Polynomial.C a₁) * ((Polynomial.X - Polynomial.C a₂) *
            (Polynomial.X - Polynomial.C a₃))))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    (∑ e₁ ∈ Finset.range (n - 3), ∑ e₂ ∈ Finset.range (n - 3), ∑ e₃ ∈ Finset.range (n - 3),
      if e₁ + e₂ + e₃ = n - 4 ∧ b = (-a₁) ^ e₁ * (-a₂) ^ e₂ * (-a₃) ^ e₃ then (1 : ℤ) else 0)
      - (((n - 2).choose 3 : ℕ) : ℤ) := by
  intro F _ _ _ a₁ a₂ a₃ b ha₁ ha₂ ha₃ h12 h13 h23 hb n hn polyOf μ
  set L : Polynomial F := (X - C a₁) * ((X - C a₂) * (X - C a₃))
  have hL : linProd [a₁, a₂, a₃] = L := by
    simp [linProd, L, List.map_cons, List.prod_cons, mul_assoc]
  have hnodup : ([a₁, a₂, a₃] : List F).Nodup := by simp [h12, h13, h23]
  have hne : ∀ a ∈ ([a₁, a₂, a₃] : List F), a ≠ 0 := by simp [ha₁, ha₂, ha₃]
  have h := sum_moebius_mixed_list [a₁, a₂, a₃] hnodup hne (by simp) n (by simp; omega) b hb
  rw [hL] at h
  change (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => X ^ 2 * L ∣ Wave151A.polyOf n c - C b * X * L)
      (Classical.decPred _) Finset.univ, moeb (Wave151A.polyOf n c)) = _
  rw [← sum_MD_filter_bridge_gen n (fun d : Polynomial F => X ^ 2 * L ∣ d - C b * X * L) moeb]
  rw [h]
  simp only [List.length_cons, List.length_nil]
  have hRS : (∑ J ∈ MD (n - 1 - 3), if J.eval 0 = b then
        (if (∀ a ∈ ([a₁, a₂, a₃] : List F), ¬ (X - C a) ∣ J) then moeb J else 0) else 0)
      = RS [a₁, a₂, a₃] (n - 4) b := by
    have hlen : n - 1 - 3 = n - 4 := by omega
    rw [hlen]
    unfold RS
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h1 : J.eval 0 = b
    · by_cases h2 : ∀ a ∈ ([a₁, a₂, a₃] : List F), ¬ (X - C a) ∣ J
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
  rw [hRS, closed3 a₁ a₂ a₃ ha₁ ha₂ ha₃ h12 h13 h23 (n - 4) b hb]
  have hlen2 : n - 4 + 2 = n - 2 := by omega
  have hlen3 : n - 4 + 1 = n - 3 := by omega
  rw [hlen2]
  unfold cnt3
  rw [hlen3]
  have hpow : (-1 : ℤ) ^ (3 + 1) = 1 := by norm_num
  rw [hpow, one_mul]

theorem FqQuartilinearMixedReduction : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ a₃ a₄ b : F), a₁ ≠ 0 → a₂ ≠ 0 → a₃ ≠ 0 → a₄ ≠ 0 →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₁ ≠ a₄ → a₂ ≠ a₃ → a₂ ≠ a₄ → a₃ ≠ a₄ → b ≠ 0 →
  ∀ (n : ℕ), 5 ≤ n →
  let polyOf : (Fin n → F) → Polynomial F := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let polyOf' : (Fin (n - 5) → F) → Polynomial F := fun c =>
    Polynomial.X ^ (n - 5) + ∑ i : Fin (n - 5), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => Polynomial.X ^ 2 *
          (((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂)) *
            ((Polynomial.X - Polynomial.C a₃) * (Polynomial.X - Polynomial.C a₄))) ∣
        polyOf c - Polynomial.C b * Polynomial.X *
          (((Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂)) *
            ((Polynomial.X - Polynomial.C a₃) * (Polynomial.X - Polynomial.C a₄))))
      (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    -(∑ c ∈ @Finset.filter (Fin (n - 5) → F)
      (fun c : Fin (n - 5) → F => (polyOf' c).eval 0 = b ∧
        ¬ (Polynomial.X - Polynomial.C a₁) ∣ polyOf' c ∧
        ¬ (Polynomial.X - Polynomial.C a₂) ∣ polyOf' c ∧
        ¬ (Polynomial.X - Polynomial.C a₃) ∣ polyOf' c ∧
        ¬ (Polynomial.X - Polynomial.C a₄) ∣ polyOf' c)
      (Classical.decPred _) Finset.univ, μ (polyOf' c)) := by
  intro F _ _ _ a₁ a₂ a₃ a₄ b ha₁ ha₂ ha₃ ha₄ h12 h13 h14 h23 h24 h34 hb n hn polyOf polyOf' μ
  set L : Polynomial F :=
    ((X - C a₁) * (X - C a₂)) * ((X - C a₃) * (X - C a₄))
  have hL : linProd [a₁, a₂, a₃, a₄] = L := by
    simp [linProd, L, List.map_cons, List.prod_cons, mul_assoc]
  have hnodup : ([a₁, a₂, a₃, a₄] : List F).Nodup := by
    simp [h12, h13, h14, h23, h24, h34]
  have hne : ∀ a ∈ ([a₁, a₂, a₃, a₄] : List F), a ≠ 0 := by simp [ha₁, ha₂, ha₃, ha₄]
  have h := sum_moebius_mixed_list [a₁, a₂, a₃, a₄] hnodup hne (by simp) n (by simp; omega) b hb
  rw [hL] at h
  change (∑ c ∈ @Finset.filter (Fin n → F)
      (fun c : Fin n → F => X ^ 2 * L ∣ Wave151A.polyOf n c - C b * X * L)
      (Classical.decPred _) Finset.univ, moeb (Wave151A.polyOf n c)) = _
  rw [← sum_MD_filter_bridge_gen n (fun d : Polynomial F => X ^ 2 * L ∣ d - C b * X * L) moeb]
  rw [h]
  simp only [List.length_cons, List.length_nil]
  have hRS : (∑ J ∈ MD (n - 1 - 4), if J.eval 0 = b then
        (if (∀ a ∈ ([a₁, a₂, a₃, a₄] : List F), ¬ (X - C a) ∣ J) then moeb J else 0) else 0)
      = RS [a₁, a₂, a₃, a₄] (n - 5) b := by
    have hlen : n - 1 - 4 = n - 5 := by omega
    rw [hlen]
    unfold RS
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases h1 : J.eval 0 = b
    · by_cases h2 : ∀ a ∈ ([a₁, a₂, a₃, a₄] : List F), ¬ (X - C a) ∣ J
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]
  rw [hRS, RS_eq_sum4 a₁ a₂ a₃ a₄ (n - 5) b]
  have hpow : (-1 : ℤ) ^ (4 + 1) = -1 := by norm_num
  rw [hpow]
  have hRHS : (∑ c ∈ @Finset.filter (Fin (n - 5) → F)
      (fun c : Fin (n - 5) → F => (polyOf' c).eval 0 = b ∧
        ¬ (X - C a₁) ∣ polyOf' c ∧ ¬ (X - C a₂) ∣ polyOf' c ∧
        ¬ (X - C a₃) ∣ polyOf' c ∧ ¬ (X - C a₄) ∣ polyOf' c)
      (Classical.decPred _) Finset.univ, μ (polyOf' c))
    = ∑ c ∈ @Finset.filter (Fin (n - 5) → F)
      (fun c : Fin (n - 5) → F => (Wave151A.polyOf (n - 5) c).eval 0 = b ∧
        ¬ (X - C a₁) ∣ Wave151A.polyOf (n - 5) c ∧ ¬ (X - C a₂) ∣ Wave151A.polyOf (n - 5) c ∧
        ¬ (X - C a₃) ∣ Wave151A.polyOf (n - 5) c ∧ ¬ (X - C a₄) ∣ Wave151A.polyOf (n - 5) c)
      (Classical.decPred _) Finset.univ, moeb (Wave151A.polyOf (n - 5) c) := rfl
  rw [hRHS, ← sum_MD_filter_bridge_gen (n - 5)
    (fun d : Polynomial F => d.eval 0 = b ∧ ¬ (X - C a₁) ∣ d ∧ ¬ (X - C a₂) ∣ d ∧
      ¬ (X - C a₃) ∣ d ∧ ¬ (X - C a₄) ∣ d) moeb]
  ring

theorem FqLiouvilleSquareDivisorExpansion : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (p : Polynomial F), p.Monic →
  let polyOf : ∀ (j : ℕ), (Fin j → F) → Polynomial F := fun j c =>
    Polynomial.X ^ j + ∑ i : Fin j, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
  (∑ j ∈ Finset.range (p.natDegree / 2 + 1), ∑ c ∈ @Finset.filter (Fin j → F)
      (fun c : Fin j → F => (polyOf j c) ^ 2 ∣ p) (Classical.decPred _) Finset.univ,
    μ (p / (polyOf j c) ^ 2)) =
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card := by
  intro F _ _ _ p hp polyOf μ
  have h := sqSum_eq_liou (F := F) p.natDegree p hp rfl
  unfold liou at h
  change (∑ j ∈ Finset.range (p.natDegree / 2 + 1), ∑ c ∈ @Finset.filter (Fin j → F)
      (fun c : Fin j → F => (Wave151A.polyOf j c) ^ 2 ∣ p) (Classical.decPred _) Finset.univ,
    moeb (p / (Wave151A.polyOf j c) ^ 2)) = _
  rw [← h]
  unfold sqSum
  rw [sum_MDle]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_MD_eq_sum_polyOf]
  rw [← Finset.sum_filter]

theorem FqQuadraticResidueCancellation : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
  (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
    (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1)) = 0 := by
  intro F _ _ _
  have h1 : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
      ((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ))
      = ∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
        ∑ c : F, if c ^ 2 = b then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
  have h2 : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
        ∑ c : F, if c ^ 2 = b then (1 : ℤ) else 0)
      = ∑ c : F, if c ≠ 0 then (1 : ℤ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c = 0
    · subst hc
      have hz : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
          if (0 : F) ^ 2 = b then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        rw [if_neg]
        intro h
        have h0 : (0 : F) ^ 2 = 0 := by ring
        rw [h0] at h
        exact (Finset.mem_filter.mp hb).2 h.symm
      rw [hz]
      simp
    · rw [if_pos hc]
      have hz : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
          if c ^ 2 = b then (1 : ℤ) else 0) = if c ^ 2 = c ^ 2 then (1 : ℤ) else 0 :=
        Finset.sum_eq_single (c ^ 2)
          (fun b _ hb => by rw [if_neg (Ne.symm hb)])
          (fun h => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; rw [if_pos rfl]; exact False.elim (h (pow_ne_zero 2 hc)))
      rw [hz, if_pos rfl]
  have hcard : (Finset.univ.filter (fun c : F => c ≠ 0)).card = Fintype.card F - 1 := by
    have h2' : (Finset.univ.filter (fun c : F => c ≠ 0)) = Finset.univ.erase 0 := by
      ext c; simp
    rw [h2', Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  have h3 : (∑ _b ∈ Finset.univ.filter (fun b : F => b ≠ 0), (1 : ℤ)) = (Fintype.card F : ℤ) - 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]; simp
  have h4 : (∑ c : F, if c ≠ 0 then (1 : ℤ) else 0) = (Fintype.card F : ℤ) - 1 := by
    have hc1 : (∑ c : F, if c ≠ 0 then (1 : ℤ) else 0)
        = ((Finset.univ.filter (fun c : F => c ≠ 0)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    rw [hc1, hcard, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]; simp
  rw [Finset.sum_sub_distrib, h1, h2, h3, h4]
  ring

theorem FqLiouvilleCosetVariance : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ), 1 ≤ k →
  let polyOf : (Fin k → F) → Polynomial F := fun c =>
    Polynomial.X ^ k + ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial F → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
    (∑ c ∈ @Finset.filter (Fin k → F)
        (fun c : Fin k → F => (polyOf c).eval 0 = b)
        (Classical.decPred _) Finset.univ, liouville (polyOf c)) ^ 2) =
    if k % 2 = 1 then ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (k - 1)
    else (Fintype.card F : ℤ) ^ (k - 2) *
      (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
        (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2) := by
  intro F _ _ _ k hk polyOf liouville
  have hinner : ∀ b : F, (∑ c ∈ @Finset.filter (Fin k → F)
        (fun c : Fin k → F => (Wave151A.polyOf k c).eval 0 = b) (Classical.decPred _) Finset.univ,
        liou (Wave151A.polyOf k c))
      = ∑ J ∈ MD k, if J.eval 0 = b then liou J else 0 := by
    intro b
    rw [← sum_MD_filter_bridge_gen k (fun d : Polynomial F => d.eval 0 = b) liou]
    refine Finset.sum_congr rfl fun J _ => ite_dec _ _ _ _
  change (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
    (∑ c ∈ @Finset.filter (Fin k → F)
        (fun c : Fin k → F => (Wave151A.polyOf k c).eval 0 = b)
        (Classical.decPred _) Finset.univ, liou (Wave151A.polyOf k c)) ^ 2) = _
  simp_rw [hinner]
  have hcard : (Finset.univ.filter (fun b : F => b ≠ 0)).card = Fintype.card F - 1 := by
    have h2' : (Finset.univ.filter (fun b : F => b ≠ 0)) = Finset.univ.erase 0 := by
      ext b; simp
    rw [h2', Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
  by_cases hodd : k % 2 = 1
  · rw [if_pos hodd]
    have h1 : ∀ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
        (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0)
          = -((Fintype.card F : ℤ) ^ ((k - 1) / 2)) :=
      fun b hb => liou_coset_odd k hk hodd b (Finset.mem_filter.mp hb).2
    have h2 : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
        (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0) ^ 2)
        = ∑ _b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
          ((Fintype.card F : ℤ) ^ ((k - 1) / 2)) ^ 2 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [h1 b hb]; ring
    rw [h2, Finset.sum_const, nsmul_eq_mul]
    have hexp : ((Fintype.card F : ℤ) ^ ((k - 1) / 2)) ^ 2 = (Fintype.card F : ℤ) ^ (k - 1) := by
      rw [← pow_mul]; congr 1; omega
    rw [hcard, hexp, Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]; simp
  · rw [if_neg hodd]
    have h1 : ∀ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
        (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0)
          = (Fintype.card F : ℤ) ^ (k / 2 - 1) *
            (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) :=
      fun b hb => liou_coset_even k (by omega) (by omega) b (Finset.mem_filter.mp hb).2
    have h2 : (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
        (∑ J ∈ MD k, if J.eval 0 = b then liou J else 0) ^ 2)
        = (Fintype.card F : ℤ) ^ (k - 2) *
          (∑ b ∈ Finset.univ.filter (fun b : F => b ≠ 0),
            (((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [h1 b hb]
      have hexp : ((Fintype.card F : ℤ) ^ (k / 2 - 1)) ^ 2 = (Fintype.card F : ℤ) ^ (k - 2) := by
        rw [← pow_mul]; congr 1; omega
      linear_combination ((((Finset.univ.filter (fun c : F => c ^ 2 = b)).card : ℤ) - 1) ^ 2) * hexp
    exact h2

theorem F2tPrimePowerLiouvilleLaws : ∀ (P : Polynomial (ZMod 2)), P.Monic → Irreducible P →
    (P.natDegree = 2 ∨ P.natDegree = 3) →
  ∀ (e n : ℕ), (e + 1) * P.natDegree ≤ n →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let liouville : Polynomial (ZMod 2) → ℤ := fun p =>
    (-1) ^ (UniqueFactorizationMonoid.normalizedFactors p).card
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => P ^ e ∣ polyOf c)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) -
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => P ^ (e + 1) ∣ polyOf c)
      (Classical.decPred _) Finset.univ, liouville (polyOf c)) =
    (-1) ^ e *
      ((if (n - e * P.natDegree) % 2 = 0 then (2 : ℤ) ^ ((n - e * P.natDegree) / 2)
        else -((2 : ℤ) ^ ((n - e * P.natDegree + 1) / 2))) +
       (if (n - (e + 1) * P.natDegree) % 2 = 0 then
          (2 : ℤ) ^ ((n - (e + 1) * P.natDegree) / 2)
        else -((2 : ℤ) ^ ((n - (e + 1) * P.natDegree + 1) / 2)))) := by
  intro P hPm hPi _ e n hn polyOf liouville
  have h := sum_liou_prime_power_stratum_filter (F := ZMod 2) P hPm hPi e n hn
  have hcard : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  unfold liouTot at h
  rw [hcard] at h
  exact h

end Published

end Conjectures.TwinPrimes
