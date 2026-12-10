import Mathlib

namespace Wave146A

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

/-! ## Coefficient helpers for the `mod T^2` (prime-power) coset laws -/

section CoeffHelpers

variable {F : Type*} [Field F]

theorem X_sq_dvd_iff (p : Polynomial F) : X ^ 2 ∣ p ↔ p.coeff 0 = 0 ∧ p.coeff 1 = 0 := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h; exact ⟨h 0 (by omega), h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1

theorem coeff_C_mul_X_zero (b : F) : (C b * X).coeff 0 = 0 := by
  rw [coeff_C_mul, coeff_X]; simp

theorem coeff_C_mul_X_one (b : F) : (C b * X).coeff 1 = b := by
  rw [coeff_C_mul, coeff_X]; simp

theorem X_sq_dvd_C_mul_X_iff (b : F) : X ^ 2 ∣ C b * X ↔ b = 0 := by
  rw [X_sq_dvd_iff, coeff_C_mul_X_zero, coeff_C_mul_X_one]
  simp

theorem X_sq_dvd_sub_one_C_mul_X_iff (p : Polynomial F) (b : F) :
    X ^ 2 ∣ p - 1 - C b * X ↔ p.coeff 0 = 1 ∧ p.coeff 1 = b := by
  rw [X_sq_dvd_iff]
  have h0 : (p - 1 - C b * X).coeff 0 = p.coeff 0 - 1 := by
    rw [coeff_sub, coeff_sub, coeff_one, coeff_C_mul_X_zero]; simp
  have h1 : (p - 1 - C b * X).coeff 1 = p.coeff 1 - b := by
    rw [coeff_sub, coeff_sub, coeff_one, coeff_C_mul_X_one]; simp
  rw [h0, h1]
  constructor
  · rintro ⟨h, h'⟩; exact ⟨sub_eq_zero.mp h, sub_eq_zero.mp h'⟩
  · rintro ⟨h, h'⟩; exact ⟨sub_eq_zero.mpr h, sub_eq_zero.mpr h'⟩

theorem coeff_mul_zero (d G : Polynomial F) :
    (d * G).coeff 0 = d.coeff 0 * G.coeff 0 := by
  rw [coeff_zero_eq_eval_zero, eval_mul, ← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero]

theorem coeff_mul_one (d G : Polynomial F) :
    (d * G).coeff 1 = d.coeff 0 * G.coeff 1 + d.coeff 1 * G.coeff 0 := by
  rw [coeff_mul]
  trans (∑ k ∈ Finset.range 2, d.coeff k * G.coeff (1 - k))
  · exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => d.coeff i * G.coeff j) 1
  · rw [Finset.sum_range_succ, Finset.sum_range_one]

/-- Multiplying by a unit `d` (`d(0) = 1`) transports the `mod T^2` unit coset `1 + b·T`
to the coset `1 + (b − d₁)·T`. -/
theorem mul_modT2_unit (d G : Polynomial F) (b : F) (hd : d.coeff 0 = 1) :
    X ^ 2 ∣ d * G - 1 - C b * X ↔ X ^ 2 ∣ G - 1 - C (b - d.coeff 1) * X := by
  rw [X_sq_dvd_sub_one_C_mul_X_iff, X_sq_dvd_sub_one_C_mul_X_iff,
    coeff_mul_zero, coeff_mul_one, hd]
  simp only [one_mul]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [h0, mul_one] at h1
    calc G.coeff 1 = (G.coeff 1 + d.coeff 1) - d.coeff 1 := by ring
      _ = b - d.coeff 1 := by rw [h1]
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    rw [h0, mul_one, h1]
    ring

theorem not_mul_modT2_unit (d G : Polynomial F) (b : F) (hd : d.coeff 0 = 0) :
    ¬ X ^ 2 ∣ d * G - 1 - C b * X := by
  rw [X_sq_dvd_sub_one_C_mul_X_iff, coeff_mul_zero, hd, zero_mul]
  rintro ⟨h, _⟩
  exact zero_ne_one h

theorem coeff_X_add_C_zero (a : F) : (X + C a).coeff 0 = a := by
  rw [coeff_add, coeff_X, coeff_C]; simp

theorem coeff_X_add_C_one (a : F) : (X + C a).coeff 1 = 1 := by
  rw [coeff_add, coeff_X, coeff_C]; simp

theorem dvd_X_pow_one (P : Polynomial F) (e : ℕ) : P ∣ P ^ (e + 1) := by
  have h : P ^ 1 ∣ P ^ (e + 1) := pow_dvd_pow P (m := 1) (n := e + 1) (by omega)
  rwa [pow_one] at h

theorem dvd_X_pow_of_le (P : Polynomial F) (e : ℕ) (he : 1 ≤ e) : P ∣ P ^ e := by
  have h : P ^ 1 ∣ P ^ e := pow_dvd_pow P (m := 1) (n := e) he
  rwa [pow_one] at h

end CoeffHelpers

/-! ## Task 1 — the prime-power zero coset vanishes -/

section ZeroCoset

variable {F : Type*} [Field F] [Fintype F]

/-- **Prime-power zero-coset law.** If `P^{e+2}` divides `F` then `F` is not squarefree, so
`μ(F) = 0`; hence the whole `P^{e+2}`-coset sum vanishes in every degree. -/
theorem sum_moebius_prime_power_zero_coset (P : Polynomial F) (hPi : Irreducible P) (e n : ℕ) :
    (∑ d ∈ MD n, if P ^ (e + 2) ∣ d then moeb d else 0) = 0 := by
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs with h
  · simp only [moeb]
    refine UniqueFactorizationMonoid.moebius_of_not_squarefree fun hsf => hPi.not_isUnit ?_
    have h2 : P * P ∣ P ^ (e + 2) := by
      rw [← sq]
      exact pow_dvd_pow P (by omega)
    exact hsf P (dvd_trans h2 h)
  · rfl

theorem sum_moebius_prime_power_zero_coset_filter (P : Polynomial F) (hPi : Irreducible P)
    (e n : ℕ) :
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ (e + 2) ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 0 := by
  have h := sum_moebius_prime_power_zero_coset (F := F) P hPi e n
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← Finset.sum_filter] at h
  exact h

/-- The published statement of `L-twin-primes-fq-prime-power-zero-coset`, verbatim. -/
theorem fq_prime_power_zero_coset (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P : Polynomial F) (hP : Irreducible P) (e n : ℕ) :
    let polyOf' : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ (e + 2) ∣ polyOf' c)
        (Classical.decPred _) Finset.univ, μ (polyOf' c)) = 0 := by
  intro polyOf' μ
  exact sum_moebius_prime_power_zero_coset_filter (F := F) P hP e n

end ZeroCoset

/-! ## Task 2 — the general prime-power non-unit coset law -/

section NonUnitCoset

variable {F : Type*} [Field F] [Fintype F]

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

/-- **Prime-power non-unit coset law.** For a monic irreducible `P`, `P ∤ u`, `e ≥ 1` and
`n ≥ deg P + 1`, the `P^{e+1}`-coset of `P·u` is the `P`-dilate of the `P^e`-coset of `u`,
and the extra factor `P` contributes exactly one sign. -/
theorem sum_moebius_prime_power_nonunit_coset (P : Polynomial F) (hPm : P.Monic)
    (hPi : Irreducible P) (u : Polynomial F) (hu : ¬ P ∣ u) (e n : ℕ) (he : 1 ≤ e)
    (hn : P.natDegree + 1 ≤ n) :
    (∑ d ∈ MD n, if P ^ (e + 1) ∣ d - P * u then moeb d else 0)
      = -(∑ g ∈ MD (n - P.natDegree), if P ^ e ∣ g - u then moeb g else 0) := by
  have hP0 : P ≠ 0 := hPi.ne_zero
  set m := n - P.natDegree
  have hn' : n = m + P.natDegree := by omega
  have hkey : ∀ d : Polynomial F, P ^ (e + 1) ∣ d - P * u → P ∣ d := by
    intro d h
    have h1 : P ∣ d - P * u := dvd_trans (dvd_X_pow_one P e) h
    have h2 : P ∣ P * u := dvd_mul_right P u
    obtain ⟨k, hk⟩ := h1
    obtain ⟨l, hl⟩ := h2
    refine ⟨k + l, ?_⟩
    calc d = (d - P * u) + P * u := by ring
      _ = P * k + P * l := by rw [hk, hl]
      _ = P * (k + l) := by ring
  have hA : (∑ d ∈ MD n, if P ^ (e + 1) ∣ d - P * u then moeb d else 0)
      = ∑ d ∈ (MD n).filter (fun d => P ∣ d),
          (if P ^ (e + 1) ∣ d - P * u then moeb d else 0) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : P ∣ d
    · rw [if_pos h]
    · rw [if_neg h, if_neg (mt (hkey d) h)]
  have hB : (∑ d ∈ (MD n).filter (fun d => P ∣ d),
        (if P ^ (e + 1) ∣ d - P * u then moeb d else 0))
      = ∑ g ∈ MD m, (if P ^ (e + 1) ∣ P * g - P * u then moeb (P * g) else 0) :=
    sum_filter_dvd_MD_eq hn' hPm hP0 _
  have hC : (∑ g ∈ MD m, (if P ^ (e + 1) ∣ P * g - P * u then moeb (P * g) else 0))
      = ∑ g ∈ MD m, (if P ^ e ∣ g - u then moeb (P * g) else 0) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    have hiff : P ^ (e + 1) ∣ P * g - P * u ↔ P ^ e ∣ g - u := by
      have hsub : P * g - P * u = P * (g - u) := by ring
      rw [hsub, pow_succ, mul_comm (P ^ e) P, mul_dvd_mul_iff_left hP0]
    rw [hiff]
  have hD : (∑ g ∈ MD m, (if P ^ e ∣ g - u then moeb (P * g) else 0))
      = -(∑ g ∈ MD m, if P ^ e ∣ g - u then moeb g else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · have hnd : ¬ P ∣ g := by
        intro hPg
        have h1 : P ∣ P ^ e := dvd_X_pow_of_le P e he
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

theorem sum_moebius_prime_power_nonunit_coset_filter (P : Polynomial F) (hPm : P.Monic)
    (hPi : Irreducible P) (u : Polynomial F) (hu : ¬ P ∣ u) (e n : ℕ) (he : 1 ≤ e)
    (hn : P.natDegree + 1 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ (e + 1) ∣ polyOf n c - P * u)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) =
    -(∑ c ∈ @Finset.filter (Fin (n - P.natDegree) → F)
        (fun c : Fin (n - P.natDegree) → F => P ^ e ∣ polyOf (n - P.natDegree) c - u)
        (Classical.decPred _) Finset.univ, moeb (polyOf (n - P.natDegree) c)) := by
  have h := sum_moebius_prime_power_nonunit_coset (F := F) P hPm hPi u hu e n he hn
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← Finset.sum_filter,
    MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective (n - P.natDegree) hh),
    ← Finset.sum_filter] at h
  exact h

/-- The published statement of `L-twin-primes-fq-prime-power-nonunit-coset`, verbatim. -/
theorem fq_prime_power_nonunit_coset (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (P : Polynomial F) (hPm : P.Monic) (hPi : Irreducible P) (u : Polynomial F) (hu : ¬ P ∣ u)
    (e n : ℕ) (he : 1 ≤ e) (hn : P.natDegree + 1 ≤ n) :
    let polyOf : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let polyOf' : (Fin (n - P.natDegree) → F) → Polynomial F := fun c =>
      Polynomial.X ^ (n - P.natDegree) +
        ∑ i : Fin (n - P.natDegree), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => P ^ (e + 1) ∣ polyOf c - P * u)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) =
    -(∑ c ∈ @Finset.filter (Fin (n - P.natDegree) → F)
        (fun c : Fin (n - P.natDegree) → F => P ^ e ∣ polyOf' c - u)
        (Classical.decPred _) Finset.univ, μ (polyOf' c)) := by
  intro polyOf μ polyOf'
  exact sum_moebius_prime_power_nonunit_coset_filter (F := F) P hPm hPi u hu e n he hn

end NonUnitCoset

/-! ## Task 3 — every non-unit coset of `F_q[T]/(T^2)` has Moebius sum `1` -/

section ModT2

variable {F : Type*} [Field F] [Fintype F]

theorem sum_moebius_mod_T2_nonunit_coset (b : F) (hb : b ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ MD n, if X ^ 2 ∣ d - C b * X then moeb d else 0) = 1 := by
  have hnb : ¬ (X : Polynomial F) ∣ C b := by
    intro hdiv
    have hX : (X : Polynomial F) = X - C 0 := by simp
    rw [hX, dvd_iff_isRoot, IsRoot.def, eval_C] at hdiv
    exact hb hdiv
  have h := sum_moebius_prime_power_nonunit_coset (F := F) (P := X) monic_X irreducible_X
    (C b) hnb 1 n (by omega) (by rw [natDegree_X]; omega)
  rw [natDegree_X, pow_one, show X * C b = C b * X by ring] at h
  have hcs : (∑ g ∈ MD (n - 1), if X ∣ g - C b then moeb g else 0) = cosetSum (n - 1) b := by
    unfold cosetSum
    refine Finset.sum_congr rfl fun g _ => ?_
    have hX : (X : Polynomial F) = X - C 0 := by simp
    have hiff : X ∣ g - C b ↔ g.eval 0 = b := by
      rw [hX, dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_eq_zero]
    rw [hiff]
  rw [hcs, cosetSum_eq_neg_one (n - 1) (by omega) b hb] at h
  linarith

theorem sum_moebius_mod_T2_nonunit_coset_filter (b : F) (hb : b ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => X ^ 2 ∣ polyOf n c - C b * X)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 1 := by
  have h := sum_moebius_mod_T2_nonunit_coset (F := F) b hb n hn
  rw [MD, Finset.sum_image (fun _ _ _ _ hh => polyOf_injective n hh), ← Finset.sum_filter] at h
  exact h

/-- The published statement of `L-twin-primes-fq-mod-T2-nonunit-coset`, verbatim. -/
theorem fq_mod_T2_nonunit_coset (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (b : F) (hb : b ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    let polyOf : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    (∑ c ∈ @Finset.filter (Fin n → F)
        (fun c : Fin n → F => Polynomial.X ^ 2 ∣ polyOf c - Polynomial.C b * Polynomial.X)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 1 := by
  intro polyOf μ
  exact sum_moebius_mod_T2_nonunit_coset_filter (F := F) b hb n hn

end ModT2

/-! ## Counting monic polynomials in a `mod T^2` unit coset -/

section ModT2Count

variable {F : Type*} [Field F] [Fintype F]

theorem fin1_ext {α : Type*} {f g : Fin 1 → α} (h : f 0 = g 0) : f = g := by
  ext i
  have hi : i = 0 := Fin.ext (by omega)
  rw [hi]
  exact h

theorem sum_fin1_fun (f : F → ℤ) : (∑ a : Fin 1 → F, f (a 0)) = ∑ x : F, f x := by
  refine Finset.sum_bij (fun a _ => a 0) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ _ a₂ _ h
    exact fin1_ext h
  · intro x _
    exact ⟨fun _ => x, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

theorem sum_MD_eq {n : ℕ} (f : Polynomial F → ℤ) :
    (∑ d ∈ MD n, f d) = ∑ c : Fin n → F, f (polyOf n c) := by
  rw [MD, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]

theorem sum_MD_filter_eq {n : ℕ} (Q : Polynomial F → Prop) (f : Polynomial F → ℤ) :
    (∑ d ∈ MD n, if Q d then f d else 0)
      = ∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => Q (polyOf n c))
          (Classical.decPred _) Finset.univ, f (polyOf n c) := by
  rw [MD, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h), ← Finset.sum_filter]

theorem polyOf_one (c : Fin 1 → F) : polyOf 1 c = X + C (c 0) := by
  simp [polyOf, Fin.sum_univ_one]

theorem polyOf_one_coeff_one (c : Fin 1 → F) : (polyOf 1 c).coeff 1 = 1 := by
  rw [polyOf, coeff_add, coeff_X_pow, if_pos rfl, finsetSum_coeff, Fin.sum_univ_one,
    coeff_C_mul, coeff_X_pow, if_neg (by omega)]
  ring

/-- Two prescribed low coefficients leave `|F|^m` free choices. -/
theorem card_filter_two_coeff (m : ℕ) (b : F) :
    (Finset.univ.filter (fun c : Fin (m + 2) → F =>
        c ⟨0, by omega⟩ = 1 ∧ c ⟨1, by omega⟩ = b)).card = (Fintype.card F) ^ m := by
  have hcard : (Finset.univ : Finset (Fin m → F)).card = (Fintype.card F) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← hcard]
  symm
  refine Finset.card_bij (fun c' _ => Fin.cons 1 (Fin.cons b c')) ?_ ?_ ?_
  · intro c' _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp
    · simp
  · intro c₁ _ c₂ _ h
    have h1 : Fin.tail (Fin.tail (Fin.cons 1 (Fin.cons b c₁)))
        = Fin.tail (Fin.tail (Fin.cons 1 (Fin.cons b c₂))) :=
      congr_arg (fun q : Fin (m + 2) → F => Fin.tail (Fin.tail q)) h
    rw [Fin.tail_cons, Fin.tail_cons, Fin.tail_cons, Fin.tail_cons] at h1
    exact h1
  · intro c hc
    obtain ⟨_, h0, h1⟩ := Finset.mem_filter.mp hc
    refine ⟨Fin.tail (Fin.tail c), Finset.mem_univ _, ?_⟩
    have e1 : Fin.cons (c ⟨1, by omega⟩) (Fin.tail (Fin.tail c)) = Fin.tail c :=
      Fin.cons_self_tail (Fin.tail c)
    have e0 : Fin.cons (c ⟨0, by omega⟩) (Fin.tail c) = c := Fin.cons_self_tail c
    calc Fin.cons 1 (Fin.cons b (Fin.tail (Fin.tail c)))
        = Fin.cons (c ⟨0, by omega⟩) (Fin.cons (c ⟨1, by omega⟩) (Fin.tail (Fin.tail c))) := by
            rw [h0, h1]
      _ = Fin.cons (c ⟨0, by omega⟩) (Fin.tail c) := by rw [e1]
      _ = c := e0

theorem card_MD_modT2_unit_zero (c : F) :
    (∑ G ∈ MD 0, if X ^ 2 ∣ G - 1 - C c * X then (1 : ℤ) else 0)
      = if c = 0 then 1 else 0 := by
  rw [MD_zero, Finset.sum_singleton]
  have hneg : (1 : Polynomial F) - 1 - C c * X = -(C c * X) := by ring
  rw [hneg, dvd_neg, X_sq_dvd_C_mul_X_iff]

theorem card_MD_modT2_unit_one (c : F) :
    (∑ G ∈ MD 1, if X ^ 2 ∣ G - 1 - C c * X then (1 : ℤ) else 0)
      = if c = 1 then 1 else 0 := by
  rw [MD, Finset.sum_image (fun _ _ _ _ h => polyOf_injective 1 h)]
  have hcongr : (∑ a : Fin 1 → F, if X ^ 2 ∣ polyOf 1 a - 1 - C c * X then (1 : ℤ) else 0)
      = ∑ a : Fin 1 → F, (if a 0 = 1 then (if c = 1 then 1 else 0) else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc0 : (polyOf 1 a).coeff 0 = a 0 := polyOf_coeff_lt 1 a ⟨0, by omega⟩
    have hc1 : (polyOf 1 a).coeff 1 = 1 := polyOf_one_coeff_one a
    rw [X_sq_dvd_sub_one_C_mul_X_iff, hc0, hc1]
    by_cases h1 : a 0 = 1 <;> by_cases h2 : c = 1 <;> simp [h1, h2, eq_comm]
  rw [hcongr, sum_fin1_fun (fun x : F => if x = 1 then (if c = 1 then 1 else 0) else 0)]
  simp [Finset.sum_ite]

theorem card_MD_modT2_unit_ge (m : ℕ) (hm : 2 ≤ m) (c : F) :
    (∑ G ∈ MD m, if X ^ 2 ∣ G - 1 - C c * X then (1 : ℤ) else 0)
      = (Fintype.card F : ℤ) ^ (m - 2) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [MD, Finset.sum_image (fun _ _ _ _ h => polyOf_injective (m' + 2) h),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilter : Finset.univ.filter (fun c' : Fin (m' + 2) → F =>
        X ^ 2 ∣ polyOf (m' + 2) c' - 1 - C c * X)
      = Finset.univ.filter (fun c' : Fin (m' + 2) → F =>
        c' ⟨0, by omega⟩ = 1 ∧ c' ⟨1, by omega⟩ = c) := by
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hc0 : (polyOf (m' + 2) c').coeff 0 = c' ⟨0, by omega⟩ :=
      polyOf_coeff_lt (m' + 2) c' ⟨0, by omega⟩
    have hc1 : (polyOf (m' + 2) c').coeff 1 = c' ⟨1, by omega⟩ :=
      polyOf_coeff_lt (m' + 2) c' ⟨1, by omega⟩
    rw [X_sq_dvd_sub_one_C_mul_X_iff, hc0, hc1]
  rw [hfilter, card_filter_two_coeff m' c]
  push_cast
  rfl

end ModT2Count

/-! ## Task 4 — the two unit cosets of `F_2[T]/(T^2)` -/

section F2Unit

private theorem zmod2_eq (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert
private theorem zmod2_sub_one_zero : (0 : ZMod 2) - 1 = 1 := by decide
private theorem zmod2_sub_one_one : (1 : ZMod 2) - 1 = 0 := by decide

theorem moeb_mul_ite (d : Polynomial (ZMod 2)) (b : ZMod 2) :
    moeb d * (if X ^ 2 ∣ d - 1 - C b * X then (1 : ℤ) else 0)
      = (if X ^ 2 ∣ d - 1 - C b * X then moeb d else 0) := by
  split_ifs <;> ring

theorem inner_eval_zero (d : Polynomial (ZMod 2)) (b : ZMod 2) :
    (∑ G ∈ MD 0, if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0)
      = if X ^ 2 ∣ d - 1 - C b * X then 1 else 0 := by
  rw [MD_zero, Finset.sum_singleton, mul_one]

theorem inner_eval_one (d : Polynomial (ZMod 2)) (b : ZMod 2) :
    (∑ G ∈ MD 1, if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0)
      = if X ^ 2 ∣ d - 1 - C (b - 1) * X then 1 else 0 := by
  by_cases hd0 : d.coeff 0 = 0
  · have hne : ¬ X ^ 2 ∣ d - 1 - C (b - 1) * X := by
      rw [X_sq_dvd_sub_one_C_mul_X_iff]
      rintro ⟨h, _⟩
      exact zero_ne_one (hd0.symm.trans h)
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun G _ => if_neg (not_mul_modT2_unit d G b hd0)
  · have hd1 : d.coeff 0 = 1 := by
      rcases zmod2_eq (d.coeff 0) with h | h
      · exact absurd h hd0
      · exact h
    have hcongr : (∑ G ∈ MD 1, if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0)
        = ∑ G ∈ MD 1, if X ^ 2 ∣ G - 1 - C (b - d.coeff 1) * X then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [mul_modT2_unit d G b hd1]
    rw [hcongr, card_MD_modT2_unit_one (b - d.coeff 1)]
    have hiff : (b - d.coeff 1 = 1) ↔ (X ^ 2 ∣ d - 1 - C (b - 1) * X) := by
      rw [X_sq_dvd_sub_one_C_mul_X_iff, hd1]
      constructor
      · intro h
        have h1 : b = 1 + d.coeff 1 := sub_eq_iff_eq_add.mp h
        refine ⟨rfl, ?_⟩
        calc d.coeff 1 = (1 + d.coeff 1) - 1 := by ring
          _ = b - 1 := by rw [← h1]
      · rintro ⟨_, h⟩
        have h1 : d.coeff 1 + 1 = b := eq_sub_iff_add_eq.mp h
        calc b - d.coeff 1 = (d.coeff 1 + 1) - d.coeff 1 := by rw [h1]
          _ = 1 := by ring
    congr 1
    exact propext hiff

theorem inner_eval_ge (m : ℕ) (hm : 2 ≤ m) (d : Polynomial (ZMod 2)) (b : ZMod 2) :
    (∑ G ∈ MD m, if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0)
      = if d.coeff 0 = 0 then 0 else (Fintype.card (ZMod 2) : ℤ) ^ (m - 2) := by
  by_cases hd0 : d.coeff 0 = 0
  · rw [if_pos hd0]
    refine Finset.sum_eq_zero fun G _ => if_neg (not_mul_modT2_unit d G b hd0)
  · rw [if_neg hd0]
    have hd1 : d.coeff 0 = 1 := by
      rcases zmod2_eq (d.coeff 0) with h | h
      · exact absurd h hd0
      · exact h
    have hcongr : (∑ G ∈ MD m, if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0)
        = ∑ G ∈ MD m, if X ^ 2 ∣ G - 1 - C (b - d.coeff 1) * X then (1 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun G _ => ?_
      rw [mul_modT2_unit d G b hd1]
    rw [hcongr, card_MD_modT2_unit_ge m hm (b - d.coeff 1)]

theorem sum_pow_nonZeroSum (m : ℕ) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range m,
        (Fintype.card (ZMod 2) : ℤ) ^ (m - 1 - k) * nonZeroSum (F := ZMod 2) k) = 1 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  set q : ℤ := (Fintype.card (ZMod 2) : ℤ)
  rw [Finset.sum_range_succ']
  have h0 : q ^ (m' + 1 - 1 - 0) * nonZeroSum (F := ZMod 2) 0 = q ^ m' := by
    rw [Nat.sub_zero, Nat.add_sub_cancel, nonZeroSum_zero, mul_one]
  rw [h0]
  have hrest : (∑ j ∈ Finset.range m',
        q ^ (m' + 1 - 1 - (j + 1)) * nonZeroSum (F := ZMod 2) (j + 1))
      = -(q - 1) * ∑ j ∈ Finset.range m', q ^ (m' + 1 - 1 - (j + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < m' := Finset.mem_range.mp hj
    have hnz : nonZeroSum (F := ZMod 2) (j + 1) = -(q - 1) :=
      nonZeroSum_of_coset (F := ZMod 2) (j + 1)
        (fun b hb => cosetSum_eq_neg_one (F := ZMod 2) (j + 1) (by omega) b hb)
    rw [hnz]
    ring
  rw [hrest]
  have hsum : (∑ j ∈ Finset.range m', q ^ (m' + 1 - 1 - (j + 1)))
      = ∑ j ∈ Finset.range m', q ^ j := by
    have h1 : (∑ j ∈ Finset.range m', q ^ (m' + 1 - 1 - (j + 1)))
        = ∑ j ∈ Finset.range m', q ^ (m' - 1 - j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
    rw [h1, Finset.sum_range_reflect (fun j => q ^ j) m']
  rw [hsum]
  have hg : (∑ j ∈ Finset.range m', q ^ j) * (1 - q) = 1 - q ^ m' :=
    geom_sum_mul_neg q m'
  linear_combination hg

theorem f2_unit_coset_recursion (b : ZMod 2) (m : ℕ) (hm : 1 ≤ m) :
    (∑ d ∈ MD (m + 1), if X ^ 2 ∣ d - 1 - C b * X then moeb d else 0)
      + (∑ d ∈ MD m, if X ^ 2 ∣ d - 1 - C (b - 1) * X then moeb d else 0)
      + (∑ k ∈ Finset.range m,
          (Fintype.card (ZMod 2) : ℤ) ^ (m - 1 - k) * nonZeroSum (F := ZMod 2) k) = 0 := by
  have hmain := sum_moebius_main (F := ZMod 2) (m + 1) (by omega)
    (fun p : Polynomial (ZMod 2) => X ^ 2 ∣ p - 1 - C b * X)
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hmain
  have hlast : (∑ d ∈ MD (m + 1), moeb d *
      (∑ G ∈ MD (m + 1 - (m + 1)), if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0))
      = ∑ d ∈ MD (m + 1), if X ^ 2 ∣ d - 1 - C b * X then moeb d else 0 := by
    rw [Nat.sub_self]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [inner_eval_zero d b, moeb_mul_ite d b]
  have hmid : (∑ d ∈ MD m, moeb d *
      (∑ G ∈ MD (m + 1 - m), if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0))
      = ∑ d ∈ MD m, if X ^ 2 ∣ d - 1 - C (b - 1) * X then moeb d else 0 := by
    have hsub : m + 1 - m = 1 := by omega
    rw [hsub]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [inner_eval_one d b, moeb_mul_ite d (b - 1)]
  have hrange : (∑ k ∈ Finset.range m, ∑ d ∈ MD k, moeb d *
      (∑ G ∈ MD (m + 1 - k), if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0))
      = ∑ k ∈ Finset.range m,
          (Fintype.card (ZMod 2) : ℤ) ^ (m - 1 - k) * nonZeroSum (F := ZMod 2) k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < m := Finset.mem_range.mp hk
    have hm2 : 2 ≤ m + 1 - k := by omega
    have h1 : (∑ d ∈ MD k, moeb d *
        (∑ G ∈ MD (m + 1 - k), if X ^ 2 ∣ d * G - 1 - C b * X then (1 : ℤ) else 0))
        = ∑ d ∈ MD (F := ZMod 2) k, moeb d * (if d.coeff 0 = 0 then (0 : ℤ)
            else (Fintype.card (ZMod 2) : ℤ) ^ (m - 1 - k)) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [inner_eval_ge (m + 1 - k) hm2 d b]
      have hexp : m + 1 - k - 2 = m - 1 - k := by omega
      rw [hexp]
    rw [h1]
    unfold nonZeroSum
    simp_rw [coeff_zero_eq_eval_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd0 : d.eval 0 = 0
    · rw [if_pos hd0, if_pos hd0, mul_zero, mul_zero]
    · rw [if_neg hd0, if_neg hd0]
      ring
  rw [hlast, hmid, hrange] at hmain
  linarith

theorem f2_unit_coset_laws : ∀ n : ℕ, 1 ≤ n →
    (∑ d ∈ MD (F := ZMod 2) n, if X ^ 2 ∣ d - 1 - C (0 : ZMod 2) * X then moeb d else 0) = 0 ∧
    (∑ d ∈ MD (F := ZMod 2) n, if X ^ 2 ∣ d - 1 - C (1 : ZMod 2) * X then moeb d else 0) = -1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hlt
    · constructor
      · rw [sum_MD_eq]
        refine Finset.sum_eq_zero fun a _ => ?_
        have hc0 : (polyOf 1 a).coeff 0 = a 0 := polyOf_coeff_lt 1 a ⟨0, by omega⟩
        have hc1 : (polyOf 1 a).coeff 1 = 1 := polyOf_one_coeff_one a
        rw [X_sq_dvd_sub_one_C_mul_X_iff, hc0, hc1,
          if_neg (by rintro ⟨_, h1⟩; exact zero_ne_one h1.symm)]
      · rw [sum_MD_eq]
        have hcongr : (∑ a : Fin 1 → ZMod 2,
              if X ^ 2 ∣ polyOf 1 a - 1 - C 1 * X then moeb (polyOf 1 a) else 0)
            = ∑ a : Fin 1 → ZMod 2,
              (if a 0 = 1 then moeb (X + C (a 0)) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hc0 : (polyOf 1 a).coeff 0 = a 0 := polyOf_coeff_lt 1 a ⟨0, by omega⟩
          have hc1 : (polyOf 1 a).coeff 1 = 1 := polyOf_one_coeff_one a
          rw [X_sq_dvd_sub_one_C_mul_X_iff, hc0, hc1, polyOf_one a]
          by_cases h1 : a 0 = 1 <;> simp [h1]
        rw [hcongr, sum_fin1_fun (fun x : ZMod 2 => if x = 1 then moeb (X + C x) else 0)]
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
          refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
          rw [Finset.card_univ, ZMod.card 2, Finset.card_pair (by decide)]
        rw [huniv, Finset.sum_pair (by decide)]
        have hirr : Irreducible (X + C 1 : Polynomial (ZMod 2)) := by
          have h : (X + C 1 : Polynomial (ZMod 2)) = X - C (-1) := by
            simp only [map_neg, sub_neg_eq_add]
          rw [h]
          exact irreducible_X_sub_C (-1)
        have hm1 : moeb (F := ZMod 2) (X + 1) = -1 := by
          have heq : (X + 1 : Polynomial (ZMod 2)) = X + C 1 := by simp
          rw [heq]
          simp only [moeb]
          exact hirr.moebius_eq
        simp [hm1]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hm1 : 1 ≤ m := by omega
      have hrec0 := f2_unit_coset_recursion 0 m hm1
      have hrec1 := f2_unit_coset_recursion 1 m hm1
      rw [sum_pow_nonZeroSum m hm1, zmod2_sub_one_zero] at hrec0
      rw [sum_pow_nonZeroSum m hm1, zmod2_sub_one_one] at hrec1
      have ih0 := (ih m (by omega) hm1).1
      have ih1 := (ih m (by omega) hm1).2
      rw [ih0] at hrec1
      rw [ih1] at hrec0
      constructor <;> linarith

theorem f2_unit_coset_laws_filter (n : ℕ) (hn : 1 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => X ^ 2 ∣ polyOf n c - 1)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 0 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => X ^ 2 ∣ polyOf n c - 1 - X)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = -1 := by
  obtain ⟨h0, h1⟩ := f2_unit_coset_laws n hn
  rw [sum_MD_filter_eq (F := ZMod 2)
    (fun d : Polynomial (ZMod 2) => X ^ 2 ∣ d - 1 - C (0 : ZMod 2) * X) moeb] at h0
  rw [sum_MD_filter_eq (F := ZMod 2)
    (fun d : Polynomial (ZMod 2) => X ^ 2 ∣ d - 1 - C (1 : ZMod 2) * X) moeb] at h1
  simp only [map_zero, zero_mul, map_one, one_mul, sub_zero] at h0 h1
  exact ⟨h0, h1⟩

/-- The published statement of `L-twin-primes-f2t-mod-T2-unit-coset-laws`, verbatim. -/
theorem f2t_mod_T2_unit_coset_laws (n : ℕ) (hn : 1 ≤ n) :
    let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c - 1)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c - 1 - Polynomial.X)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = -1 := by
  intro polyOf μ
  exact f2_unit_coset_laws_filter n hn

end F2Unit

/-! ## Tasks 5 and 6 — the full `F_2[T]/(T^2)` coset law and the `F_2[T]/(T^3)`
non-unit coset laws -/

section F2All

private theorem eval_zero_of_X_dvd {p : Polynomial (ZMod 2)} (h : X ∣ p) : p.eval 0 = 0 := by
  obtain ⟨q, hq⟩ := h
  rw [hq, eval_mul, eval_X, zero_mul]

private theorem f2_not_dvd_one : ¬ (X : Polynomial (ZMod 2)) ∣ 1 := by
  intro hdiv
  have h0 := eval_zero_of_X_dvd hdiv
  rw [eval_one] at h0
  exact zero_ne_one h0.symm

private theorem f2_not_dvd_one_add_X : ¬ (X : Polynomial (ZMod 2)) ∣ (1 + X) := by
  intro hdiv
  have h0 := eval_zero_of_X_dvd hdiv
  rw [eval_add, eval_one, eval_X, add_zero] at h0
  exact one_ne_zero h0

/-- The `mod T^3` non-unit coset law, specialised to `P = X`, `e = 2`. -/
theorem f2_mod_T3_coset (u : Polynomial (ZMod 2)) (hu : ¬ (X : Polynomial (ZMod 2)) ∣ u)
    (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ MD (F := ZMod 2) n, if X ^ 3 ∣ d - X * u then moeb d else 0)
      = -(∑ g ∈ MD (F := ZMod 2) (n - 1), if X ^ 2 ∣ g - u then moeb g else 0) := by
  have h := sum_moebius_prime_power_nonunit_coset (F := ZMod 2) (P := X) monic_X irreducible_X
    u hu 2 n (by omega) (by rw [natDegree_X]; omega)
  rw [natDegree_X] at h
  exact h

theorem f2_mod_T3_nonunit_coset_laws (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ MD (F := ZMod 2) n, if X ^ 3 ∣ d - X then moeb d else 0) = 0 ∧
    (∑ d ∈ MD (F := ZMod 2) n, if X ^ 3 ∣ d - X - X ^ 2 then moeb d else 0) = 1 := by
  have hA := f2_mod_T3_coset 1 f2_not_dvd_one n hn
  have hB := f2_mod_T3_coset (1 + X) f2_not_dvd_one_add_X n hn
  rw [mul_one] at hA
  have heq : (X : Polynomial (ZMod 2)) * (1 + X) = X + X ^ 2 := by ring
  rw [heq] at hB
  obtain ⟨hU0, hU1⟩ := f2_unit_coset_laws (n - 1) (by omega)
  simp only [map_zero, zero_mul, map_one, one_mul, sub_zero] at hU0 hU1
  simp only [sub_add_eq_sub_sub] at hB
  constructor
  · rw [hA, hU0]; ring
  · rw [hB, hU1]; ring

theorem f2_mod_T3_nonunit_coset_laws_filter (n : ℕ) (hn : 2 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => X ^ 3 ∣ polyOf n c - X)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 0 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => X ^ 3 ∣ polyOf n c - X - X ^ 2)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 1 := by
  obtain ⟨h0, h1⟩ := f2_mod_T3_nonunit_coset_laws n hn
  rw [sum_MD_filter_eq (F := ZMod 2) (fun d : Polynomial (ZMod 2) => X ^ 3 ∣ d - X) moeb] at h0
  rw [sum_MD_filter_eq (F := ZMod 2)
    (fun d : Polynomial (ZMod 2) => X ^ 3 ∣ d - X - X ^ 2) moeb] at h1
  exact ⟨h0, h1⟩

/-- The published statement of `L-twin-primes-f2t-mod-T3-nonunit-coset-laws`, verbatim. -/
theorem f2t_mod_T3_nonunit_coset_laws (n : ℕ) (hn : 2 ≤ n) :
    let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => Polynomial.X ^ 3 ∣ polyOf c - Polynomial.X)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 =>
          Polynomial.X ^ 3 ∣ polyOf c - Polynomial.X - Polynomial.X ^ 2)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 1 := by
  intro polyOf μ
  exact f2_mod_T3_nonunit_coset_laws_filter n hn

theorem f2_mod_T2_coset_laws_filter (n : ℕ) (hn : 2 ≤ n) :
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => X ^ 2 ∣ polyOf n c - 1)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 0 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => X ^ 2 ∣ polyOf n c - 1 - X)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = -1 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => X ^ 2 ∣ polyOf n c - X)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 1 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => X ^ 2 ∣ polyOf n c)
        (Classical.decPred _) Finset.univ, moeb (polyOf n c)) = 0 := by
  obtain ⟨h0, h1⟩ := f2_unit_coset_laws n (by omega)
  have h2 := sum_moebius_mod_T2_nonunit_coset (F := ZMod 2) 1 (by decide) n hn
  have h3 := sum_moebius_prime_power_zero_coset (F := ZMod 2) X irreducible_X 0 n
  rw [sum_MD_filter_eq (F := ZMod 2)
    (fun d : Polynomial (ZMod 2) => X ^ 2 ∣ d - 1 - C (0 : ZMod 2) * X) moeb] at h0
  rw [sum_MD_filter_eq (F := ZMod 2)
    (fun d : Polynomial (ZMod 2) => X ^ 2 ∣ d - 1 - C (1 : ZMod 2) * X) moeb] at h1
  rw [sum_MD_filter_eq (F := ZMod 2)
    (fun d : Polynomial (ZMod 2) => X ^ 2 ∣ d - C (1 : ZMod 2) * X) moeb] at h2
  rw [sum_MD_filter_eq (F := ZMod 2)
    (fun d : Polynomial (ZMod 2) => X ^ (0 + 2) ∣ d) moeb] at h3
  simp only [map_zero, zero_mul, map_one, one_mul, sub_zero, Nat.zero_add] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

/-- The published statement of `L-twin-primes-f2t-mod-T2-coset-laws`, verbatim. -/
theorem f2t_mod_T2_coset_laws (n : ℕ) (hn : 2 ≤ n) :
    let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c - 1)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c - 1 - Polynomial.X)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = -1 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c - Polynomial.X)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 1 ∧
    (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
        (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c)
        (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 := by
  intro polyOf μ
  exact f2_mod_T2_coset_laws_filter n hn

end F2All
end Wave146A

namespace Conjectures.TwinPrimes

theorem F2tModT2CosetLaws :
    ∀ (n : ℕ), 2 ≤ n →
  let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
    Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c - 1)
      (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 ∧
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2)
      (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c - 1 - Polynomial.X)
      (Classical.decPred _) Finset.univ, μ (polyOf c)) = -1 ∧
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c - Polynomial.X)
      (Classical.decPred _) Finset.univ, μ (polyOf c)) = 1 ∧
  (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => Polynomial.X ^ 2 ∣ polyOf c)
      (Classical.decPred _) Finset.univ, μ (polyOf c)) = 0 :=
  Wave146A.f2t_mod_T2_coset_laws

end Conjectures.TwinPrimes
