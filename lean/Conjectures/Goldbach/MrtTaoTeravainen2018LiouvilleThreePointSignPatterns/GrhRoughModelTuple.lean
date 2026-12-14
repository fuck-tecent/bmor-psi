import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.GrhRoughModelLattice

/-!
# Divisor-Tuple Type I Expansion and U3 Scale Thresholds

Proves product telescoping `prod_sub_prod_le_sum`, the general divisor-tuple Type I
lattice-error estimate `tuple_typeI_avg_err`, and the quantitative scale thresholds
`u3_scale_threshold` and `w_le_roughQ_of_large`.
-/

namespace MrtTt2018

open Finset Real
open scoped ArithmeticFunction.Moebius

noncomputable section

lemma prod_sub_prod_le_sum {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (a b c : ι → ℝ) (h : ∀ x ∈ S, 0 ≤ a x ∧ a x ≤ b x ∧ c x ≤ a x) :
    0 ≤ (∏ x ∈ S, b x) - (∏ x ∈ S, a x) ∧
    (∏ x ∈ S, b x) - (∏ x ∈ S, a x) ≤ ∑ x ∈ S, (b x - c x) * ∏ y ∈ S.erase x, b y := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert u t hut ih =>
    have hu := h u (mem_insert_self u t)
    have ht : ∀ x ∈ t, 0 ≤ a x ∧ a x ≤ b x ∧ c x ≤ a x := fun x hx => h x (mem_insert_of_mem hx)
    obtain ⟨ih0, ih1⟩ := ih ht
    have hbt_nn : 0 ≤ ∏ x ∈ t, b x := Finset.prod_nonneg fun x hx => (ht x hx).1.trans (ht x hx).2.1
    have hsplit : (∏ x ∈ insert u t, b x) - (∏ x ∈ insert u t, a x) =
        (b u - a u) * (∏ x ∈ t, b x) + a u * ((∏ x ∈ t, b x) - (∏ x ∈ t, a x)) := by
      rw [Finset.prod_insert hut, Finset.prod_insert hut]; ring
    constructor
    · rw [hsplit]
      linarith [mul_nonneg (show 0 ≤ b u - a u by linarith) hbt_nn, mul_nonneg hu.1 ih0]
    · rw [hsplit, Finset.sum_insert hut, Finset.erase_insert hut]
      have h1 : (b u - a u) * (∏ x ∈ t, b x) ≤ (b u - c u) * (∏ x ∈ t, b x) :=
        mul_le_mul_of_nonneg_right (by linarith) hbt_nn
      have h2 : a u * ((∏ x ∈ t, b x) - (∏ x ∈ t, a x)) ≤
          b u * ∑ x ∈ t, (b x - c x) * ∏ y ∈ t.erase x, b y :=
        mul_le_mul hu.2.1 ih1 ih0 (hu.1.trans hu.2.1)
      have h3 : b u * ∑ x ∈ t, (b x - c x) * ∏ y ∈ t.erase x, b y =
          ∑ x ∈ t, (b x - c x) * ∏ y ∈ (insert u t).erase x, b y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ u := fun h => hut (h ▸ hx)
        rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [hut])]; ring
      linarith

lemma tuple_typeI_avg_err
    {E : Finset (Fin 4 → ℤ)} {H W b Q D k : ℕ}
    (hH : 1 ≤ H) (hD : 1 ≤ D) (hD8 : D ^ 8 ≤ H)
    {Pset : Finset ℕ} (hPset : ∀ p ∈ Pset, p.Prime ∧ p ≤ Q ∧ Nat.Coprime W p)
    (hE_pos : ∀ v ∈ E, ∀ ω : Fin 3 → Bool, 0 ≤ linForm ω v)
    {Klat : ℝ} (hKlat : 0 ≤ Klat)
    (hE_lat : ∀ (L : ℕ) [NeZero L], L ≤ H → ∀ R : Finset (Fin 4 → ZMod L),
      |((E.filter (fun v => (fun i => (v i : ZMod L)) ∈ R)).card : ℝ) -
        (E.card : ℝ) * ((R.card : ℝ) / ((L : ℝ) ^ 4))| ≤ Klat * (L : ℝ) * (H : ℝ) ^ 3)
    (S : Finset (Fin 3 → Bool))
    (wt : (Fin 3 → Bool) → ℕ → ℝ)
    (hwt_abs : ∀ ω d, |wt ω d| ≤ 1)
    (hwt_supp : ∀ ω d, wt ω d ≠ 0 → d ∣ (∏ p ∈ Pset, p) ∧ d.primeFactors.card ≤ 2 * k)
    (hpow_le : Q ^ (2 * k) ≤ D) (hQpos : 1 ≤ Q) :
    let P := ∏ p ∈ Pset, p
    let Dom := Fintype.piFinset fun ω : Fin 3 → Bool => if ω ∈ S then P.divisors else {1}
    |((H : ℝ) ^ 4)⁻¹ *
        (∑ v ∈ E, ∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), wt ω d) -
      ((E.card : ℝ) / ((H : ℝ) ^ 4)) *
        (∑ d ∈ Dom, (∏ ω ∈ S, wt ω (d ω)) *
          ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))| ≤
      Klat * ((D : ℝ) ^ 16 / (H : ℝ)) := by
  dsimp only
  set P := ∏ p ∈ Pset, p
  set Dom := Fintype.piFinset fun ω : Fin 3 → Bool => if ω ∈ S then P.divisors else {1}
  have hPp : ∀ p ∈ Pset, p.Prime := fun p hp => (hPset p hp).1
  have hPQ : ∀ p ∈ Pset, p.Prime ∧ p ≤ Q := fun p hp => ⟨(hPset p hp).1, (hPset p hp).2.1⟩
  have hexpand : ∀ v ∈ E,
      (∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), wt ω d) =
      ∑ d ∈ Dom, if ∀ ω ∈ S, d ω ∣ W * (linForm ω v).toNat + b then ∏ ω ∈ S, wt ω (d ω) else 0 := by
    intro v _
    have hprod_all :
        (∏ ω ∈ S, ∑ d ∈ P.divisors.filter (fun d => d ∣ W * (linForm ω v).toNat + b), wt ω d) =
        ∏ ω : Fin 3 → Bool, ∑ d ∈ (if ω ∈ S then P.divisors else {1}),
          (if ω ∈ S then (if d ∣ W * (linForm ω v).toNat + b then wt ω d else 0) else 1) := by
      have h1 : ∏ ω : Fin 3 → Bool, ∑ d ∈ (if ω ∈ S then P.divisors else {1}),
            (if ω ∈ S then (if d ∣ W * (linForm ω v).toNat + b then wt ω d else 0) else 1) =
          ∏ ω ∈ S, ∑ d ∈ P.divisors, (if d ∣ W * (linForm ω v).toNat + b then wt ω d else 0) := by
        rw [← Finset.prod_subset (Finset.subset_univ S)]
        · exact Finset.prod_congr rfl fun ω hω => by simp [hω]
        · intro ω _ hω; simp [hω]
      rw [h1]
      exact Finset.prod_congr rfl fun ω _ => Finset.sum_filter _ _
    rw [hprod_all, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h2 : ∏ ω : Fin 3 → Bool,
          (if ω ∈ S then (if d ω ∣ W * (linForm ω v).toNat + b then wt ω (d ω) else 0) else 1) =
        ∏ ω ∈ S, (if d ω ∣ W * (linForm ω v).toNat + b then wt ω (d ω) else 0) := by
      rw [← Finset.prod_subset (Finset.subset_univ S)]
      · exact Finset.prod_congr rfl fun ω hω => by simp [hω]
      · intro ω _ hω; simp [hω]
    rw [h2]
    by_cases hall : ∀ ω ∈ S, d ω ∣ W * (linForm ω v).toNat + b
    · rw [ite_eq_left hall]
      exact Finset.prod_congr rfl fun ω hω => by simp [hall ω hω]
    · rw [ite_eq_right hall]
      push Not at hall; obtain ⟨ω, hω, hnd⟩ := hall
      exact Finset.prod_eq_zero hω (by simp [hnd])
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hinner_eq : ∀ d ∈ Dom,
      (∑ v ∈ E, if ∀ ω ∈ S, d ω ∣ W * (linForm ω v).toNat + b then ∏ ω ∈ S, wt ω (d ω) else 0) =
      (∏ ω ∈ S, wt ω (d ω)) *
        ((E.filter (fun v => ∀ ω ∈ S, d ω ∣ W * (linForm ω v).toNat + b)).card : ℝ) := fun d _ => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner_eq]
  have hcomb :
      ((H : ℝ) ^ 4)⁻¹ * (∑ d ∈ Dom, (∏ ω ∈ S, wt ω (d ω)) *
        ((E.filter (fun v => ∀ ω ∈ S, d ω ∣ W * (linForm ω v).toNat + b)).card : ℝ)) -
      ((E.card : ℝ) / ((H : ℝ) ^ 4)) *
        (∑ d ∈ Dom, (∏ ω ∈ S, wt ω (d ω)) *
          ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) =
      ((H : ℝ) ^ 4)⁻¹ * ∑ d ∈ Dom, (∏ ω ∈ S, wt ω (d ω)) *
        (((E.filter (fun v => ∀ ω ∈ S, d ω ∣ W * (linForm ω v).toNat + b)).card : ℝ) -
          (E.card : ℝ) * ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0)) := by
    rw [div_eq_mul_inv, mul_comm (E.card : ℝ), mul_assoc, ← mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun d _ => by ring
  rw [hcomb, abs_mul, abs_of_nonneg (by positivity)]
  let Act := Dom.filter (fun d => ∀ ω ∈ S, d ω ≤ D)
  have hzero_out : ∀ d ∈ Dom, d ∉ Act → ∏ ω ∈ S, wt ω (d ω) = 0 := by
    intro d hd hnot
    have hne : ¬ ∀ ω ∈ S, d ω ≤ D := fun h => hnot (mem_filter.mpr ⟨hd, h⟩)
    push Not at hne; obtain ⟨ω, hω, hgt⟩ := hne
    refine Finset.prod_eq_zero hω ?_
    by_contra hnz
    obtain ⟨hdP, hcard⟩ := hwt_supp ω (d ω) hnz
    have hle := (dvd_prod_primes_le_pow hPQ hdP).trans
      ((Nat.pow_le_pow_right hQpos hcard).trans hpow_le)
    omega
  have hterm_le : ∀ d ∈ Dom,
      |(∏ ω ∈ S, wt ω (d ω)) *
        (((E.filter (fun v => ∀ ω ∈ S, d ω ∣ W * (linForm ω v).toNat + b)).card : ℝ) -
          (E.card : ℝ) * ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (S.filter (fun ω => p ∣ d ω)) else 0))| ≤
      if d ∈ Act then Klat * ((D : ℝ) ^ 8) * (H : ℝ) ^ 3 else 0 := by
    intro d hd
    by_cases hact : d ∈ Act
    · simp only [hact, ↓reduceIte, abs_mul]
      have hwt1 : |∏ ω ∈ S, wt ω (d ω)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact (prod_le_prod_nn (fun _ _ => abs_nonneg _) fun ω _ => hwt_abs ω (d ω)).trans (by simp)
      let Td := Pset.filter (fun p => ∃ ω ∈ S, p ∣ d ω)
      let Ad : ℕ → Finset (Fin 3 → Bool) := fun p => S.filter (fun ω => p ∣ d ω)
      let Ld := ∏ p ∈ Td, p
      have hTdp : ∀ p ∈ Td, p.Prime := fun p hp => hPp p (mem_filter.mp hp).1
      have : NeZero Ld := ⟨prod_primes_ne_zero hTdp⟩
      have hLd_dvd : Ld ∣ ∏ ω ∈ S, d ω := by
        have hsub : ∀ p ∈ Td, p ∣ ∏ ω ∈ S, d ω := fun p hp => by
          obtain ⟨ω, hω, hpd⟩ := (mem_filter.mp hp).2; exact hpd.trans (Finset.dvd_prod_of_mem _ hω)
        clear hact hwt1
        change (∏ p ∈ Td, p) ∣ ∏ ω ∈ S, d ω
        generalize hTd_eq : Td = T at hTdp hsub ⊢
        clear hTd_eq
        induction T using Finset.induction_on with
        | empty => simp
        | insert p s hps ih =>
          have hp : p.Prime := hTdp p (mem_insert_self p s)
          have hs : ∀ q ∈ s, q.Prime := fun q hq => hTdp q (mem_insert_of_mem hq)
          rw [Finset.prod_insert hps]
          exact (coprime_prod_primes hs hp hps).mul_dvd_of_dvd_of_dvd
            (hsub p (mem_insert_self p s)) (ih hs fun q hq => hsub q (mem_insert_of_mem hq))
      have hprod_pos : 0 < ∏ ω ∈ S, d ω := Finset.prod_pos fun ω hω => by
        have hddiv : d ω ∈ P.divisors := by
          have := Fintype.mem_piFinset.mp hd ω; simp only [hω, ↓reduceIte] at this; exact this
        exact Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hddiv).1 (prod_primes_pos hPp)
      have hLd_le_D8 : Ld ≤ D ^ 8 := by
        have h1 : Ld ≤ ∏ ω ∈ S, d ω := Nat.le_of_dvd hprod_pos hLd_dvd
        have h2 : ∏ ω ∈ S, d ω ≤ ∏ _ω ∈ S, D := Finset.prod_le_prod fun ω hω => (mem_filter.mp hact).2 ω hω
        rw [Finset.prod_const] at h2
        exact (h1.trans h2).trans (Nat.pow_le_pow_right hD ((Finset.card_le_univ S).trans (by decide)))
      have hfilt_eq : E.filter (fun v => ∀ ω ∈ S, d ω ∣ W * (linForm ω v).toNat + b) =
          E.filter (fun v => (fun i => (v i : ZMod Ld)) ∈ globalSols W b Td Ad) := by
        ext v; simp only [mem_filter, globalSols, mem_univ, true_and]
        refine and_congr_right fun hvE => ?_
        constructor
        · intro hdvd p hp ω hω
          have hpd : p ∣ d ω := (mem_filter.mp hω).2
          have hωS : ω ∈ S := (mem_filter.mp hω).1
          have hZ : (p : ℤ) ∣ (W : ℤ) * linForm ω v + (b : ℤ) := by
            have := Int.ofNat_dvd.mpr (hpd.trans (hdvd ω hωS))
            rwa [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (hE_pos v hvE ω)] at this
          have hmod0 : (((W : ℤ) * linForm ω v + (b : ℤ) : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hZ
          have hcast_lin : (linForm ω v : ZMod p) =
              linFormZMod ω (fun i => ZMod.castHom (Finset.dvd_prod_of_mem _ hp) (ZMod p) (v i : ZMod Ld)) := by
            unfold linForm cubeOffsetZ linFormZMod
            cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> simp [Int.cast_add, map_intCast] <;> ring
          rw [← hcast_lin]; simpa [Int.cast_add, Int.cast_mul] using hmod0
        · intro hsol ω hωS
          have hddiv : d ω ∈ P.divisors := by
            have := Fintype.mem_piFinset.mp hd ω; simp only [hωS, ↓reduceIte] at this; exact this
          have hdP : d ω ∣ P := (Nat.mem_divisors.mp hddiv).1
          have hsq : Squarefree (d ω) := (prod_primes_squarefree hPp).squarefree_of_dvd hdP
          rw [← Nat.prod_primeFactors_of_squarefree hsq]
          have hpf_sub : (d ω).primeFactors ⊆ Pset := fun p hp =>
            (prime_dvd_prod_primes_iff hPp (Nat.prime_of_mem_primeFactors hp)).mp
              ((Nat.dvd_of_mem_primeFactors hp).trans hdP)
          rw [prod_primes_dvd_iff_subset hPp hpf_sub]
          intro p hp
          have hpP : p ∈ Pset := hpf_sub hp
          have hpd : p ∣ d ω := Nat.dvd_of_mem_primeFactors hp
          have hpTd : p ∈ Td := mem_filter.mpr ⟨hpP, ω, hωS, hpd⟩
          have h0 := hsol p hpTd ω (mem_filter.mpr ⟨hωS, hpd⟩)
          have hcast_lin : linFormZMod ω (fun i => ZMod.castHom (Finset.dvd_prod_of_mem _ hpTd) (ZMod p) (v i : ZMod Ld)) =
              (linForm ω v : ZMod p) := by
            unfold linForm cubeOffsetZ linFormZMod
            cases ω 0 <;> cases ω 1 <;> cases ω 2 <;> simp [Int.cast_add, map_intCast] <;> ring
          rw [hcast_lin] at h0
          have hZ : (p : ℤ) ∣ (W : ℤ) * linForm ω v + (b : ℤ) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by simpa [Int.cast_add, Int.cast_mul] using h0)
          rw [← Int.toNat_of_nonneg (hE_pos v hvE ω)] at hZ
          exact mem_filter.mpr ⟨hpP, Int.ofNat_dvd.mp (by simpa [Nat.cast_add, Nat.cast_mul] using hZ)⟩
      have hdens :
          ((globalSols W b Td Ad).card : ℝ) / ((Ld : ℝ) ^ 4) =
            ∏ p ∈ Pset, (if h : p ≠ 0 then @localDensity W b p ⟨h⟩ (Ad p) else 0) := by
        rw [globalSols_density_eq_prod hTdp Ad]
        refine Finset.prod_subset (Finset.filter_subset _ _) fun p hp hpnot => ?_
        have hp0 : p ≠ 0 := (hPp p hp).ne_zero
        have : NeZero p := ⟨hp0⟩
        have hAe : Ad p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun ω hω =>
          hpnot (mem_filter.mpr ⟨hp, ω, (mem_filter.mp hω).1, (mem_filter.mp hω).2⟩)
        rw [dite_eq_left hp0, hAe]; exact localDensity_empty W b p
      rw [hfilt_eq, ← hdens]
      have hlat := hE_lat Ld (hLd_le_D8.trans hD8) (globalSols W b Td Ad)
      have hLd_R : (Ld : ℝ) ≤ (D : ℝ) ^ 8 := by exact_mod_cast hLd_le_D8
      calc _ ≤ 1 * |(((E.filter (fun v => (fun i => (v i : ZMod Ld)) ∈ globalSols W b Td Ad)).card : ℝ) -
              (E.card : ℝ) * (((globalSols W b Td Ad).card : ℝ) / ((Ld : ℝ) ^ 4)))| :=
            mul_le_mul_of_nonneg_right hwt1 (abs_nonneg _)
        _ ≤ Klat * (Ld : ℝ) * (H : ℝ) ^ 3 := by rw [one_mul]; exact hlat
        _ ≤ Klat * ((D : ℝ) ^ 8) * (H : ℝ) ^ 3 := by gcongr
    · simp only [hact, ↓reduceIte, hzero_out d hd hact, zero_mul, abs_zero]; exact le_rfl
  have hAct_card : (Act.card : ℝ) ≤ (D : ℝ) ^ 8 := by
    have hsub : Act ⊆ Fintype.piFinset fun ω : Fin 3 → Bool => if ω ∈ S then Finset.Icc 1 D else {1} := by
      intro d hd; rcases mem_filter.mp hd with ⟨hdDom, hdD⟩
      refine Fintype.mem_piFinset.mpr fun ω => ?_
      have hω := Fintype.mem_piFinset.mp hdDom ω
      by_cases hωS : ω ∈ S
      · simp only [hωS, ↓reduceIte] at hω ⊢
        exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hω).1 (prod_primes_pos hPp), hdD ω hωS⟩
      · simpa [hωS] using hω
    have hc : Act.card ≤ D ^ 8 := by
      calc Act.card ≤ (Fintype.piFinset fun ω : Fin 3 → Bool => if ω ∈ S then Finset.Icc 1 D else {1}).card :=
            Finset.card_le_card hsub
        _ = ∏ ω : Fin 3 → Bool, (if ω ∈ S then Finset.Icc 1 D else {1}).card := Fintype.card_piFinset _
        _ ≤ ∏ _ω : Fin 3 → Bool, D := Finset.prod_le_prod fun ω _ => by
            split_ifs
            · rw [Nat.card_Icc]; omega
            · simpa using hD
        _ = D ^ 8 := by rw [Finset.prod_const, Finset.card_univ, show Fintype.card (Fin 3 → Bool) = 8 by decide]
    exact_mod_cast hc
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  calc ((H : ℝ) ^ 4)⁻¹ * |∑ d ∈ Dom, _|
      ≤ ((H : ℝ) ^ 4)⁻¹ * ∑ d ∈ Dom, |((∏ ω ∈ S, wt ω (d ω)) * _)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ ((H : ℝ) ^ 4)⁻¹ * ∑ d ∈ Dom, (if d ∈ Act then Klat * (D : ℝ) ^ 8 * (H : ℝ) ^ 3 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = ((H : ℝ) ^ 4)⁻¹ * ((Act.card : ℝ) * (Klat * (D : ℝ) ^ 8 * (H : ℝ) ^ 3)) := by
        rw [← Finset.sum_filter, show Dom.filter (fun d => d ∈ Act) = Act from by ext x; simp [Act],
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((H : ℝ) ^ 4)⁻¹ * ((D : ℝ) ^ 8 * (Klat * (D : ℝ) ^ 8 * (H : ℝ) ^ 3)) := by gcongr
    _ = Klat * ((D : ℝ) ^ 16 / (H : ℝ)) := by field_simp [hHpos.ne']

lemma u3_scale_threshold :
    ∃ H₁ : ℕ, 16 ≤ H₁ ∧ ∀ H : ℕ, H₁ ≤ H →
      (sieveD H) ^ 8 ≤ H ∧
      1 ≤ brunK (roughQ H) (sieveD H) ∧
      Real.exp (1154 + 57 * Real.log (Real.log (roughQ H : ℝ)) - (2 * brunK (roughQ H) (sieveD H) : ℝ)) ≤
        Real.exp (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) ∧
      (Real.exp 8 * (Real.log (roughQ H : ℝ)) ^ 3) ^ 8 * ((sieveD H : ℝ) ^ 16 / (H : ℝ)) ≤
        Real.exp (-(1 / 400 : ℝ) * (Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) := by
  obtain ⟨N₀, hN₀16, hscale⟩ := brunK_roughQ_sieveD_ge
  obtain ⟨L₁, _, h1⟩ := rpow_le_eps_mul_rpow (a := 1 / 10) (b := 9 / 10) (ε := 1 / 1000000)
    (by norm_num) (by norm_num)
  obtain ⟨L₂, _, h2⟩ := rpow_le_eps_mul_rpow (a := 9 / 10) (b := 1) (ε := 1 / 2)
    (by norm_num) (by norm_num)
  let L₀ : ℝ := max (max L₁ L₂) 1000000000000
  let H₁ : ℕ := max N₀ (⌈Real.exp L₀⌉₊)
  refine ⟨H₁, le_trans hN₀16 (le_max_left _ _), fun H hH => ?_⟩
  have hHN₀ : N₀ ≤ H := le_trans (le_max_left _ _) hH
  have hH16 : 16 ≤ H := le_trans hN₀16 hHN₀
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  obtain ⟨hbk_ge, hbk1, _, _⟩ := hscale H hHN₀
  set L := Real.log (H : ℝ); set Q := roughQ H; set D := sieveD H
  have hLH : L₀ ≤ L := by
    have : Real.exp L₀ ≤ (H : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hH))
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
  have hLbig : (1000000000000 : ℝ) ≤ L := (le_max_right _ _).trans hLH
  have hLp : 0 < L := by linarith
  have hQ2 : 2 ≤ Q := roughQ_ge_two hH16
  have hlQpos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlQle : Real.log (Q : ℝ) ≤ L ^ (1 / 10 : ℝ) := by
    have := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (Nat.floor_le (Real.exp_pos _).le)
    rwa [Real.log_exp] at this
  have hD8 : D ^ 8 ≤ H := by
    have h1' : (D : ℝ) ^ 8 ≤ (H : ℝ) := by
      have hDle : (D : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
      calc (D : ℝ) ^ 8 ≤ ((H : ℝ) ^ (1 / 100 : ℝ)) ^ (8 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hDle 8
        _ = (H : ℝ) ^ (8 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le]; norm_num
        _ ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ H)) (by norm_num)
        _ = (H : ℝ) := Real.rpow_one _
    exact_mod_cast h1'
  have hL910_big : (1000000 : ℝ) ≤ L ^ (9 / 10 : ℝ) := by
    have h1' := Real.rpow_le_rpow (by norm_num) hLbig (show (0 : ℝ) ≤ 9 / 10 by norm_num)
    have h2' : (1000000 : ℝ) = (1000000000000 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (1000000000000 : ℝ) = (1000000 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2'] at *
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans h1'
  have hllQ : Real.log (Real.log (Q : ℝ)) ≤ L ^ (1 / 10 : ℝ) := by
    have h1' := Real.log_le_log hlQpos hlQle; rw [Real.log_rpow hLp] at h1'
    have hlogL := Real.log_le_rpow_div (by linarith : 0 ≤ L) (show (0 : ℝ) < 1 / 10 by norm_num)
    linarith
  have hcmp1 := h1 L ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hLH)
  have hcmp2 : L ^ (9 / 10 : ℝ) ≤ (1 / 2 : ℝ) * L := by
    simpa [Real.rpow_one] using h2 L ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hLH)
  have hlog1 : (1 : ℝ) ≤ L := by linarith
  have hL10_le_910 : L ^ (1 / 10 : ℝ) ≤ L ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
  have hchern : Real.exp (1154 + 57 * Real.log (Real.log (Q : ℝ)) - (2 * brunK Q D : ℝ)) ≤
      Real.exp (-(1 / 400 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    refine Real.exp_le_exp.mpr ?_
    have : (1 / 200 : ℝ) * L ^ (9 / 10 : ℝ) ≤ (2 * brunK Q D : ℝ) := by push_cast; linarith
    linarith
  have hrem : (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) ^ 8 * ((D : ℝ) ^ 16 / (H : ℝ)) ≤
      Real.exp (-(1 / 400 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    have hlQ24 : (Real.log (Q : ℝ)) ^ 24 ≤ L ^ 24 :=
      pow_le_pow_left₀ hlQpos.le (hlQle.trans (by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (1 / 10 : ℝ) ≤ 1))) 24
    have hL24exp : L ^ 24 ≤ Real.exp ((1 / 2 : ℝ) * L) := by
      have hlog : Real.log (L ^ 24) ≤ (1 / 2 : ℝ) * L := by
        rw [Real.log_pow]; push_cast
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L / 96 by linarith)
        rw [Real.log_div hLp.ne' (by norm_num)] at this
        have hl96 : Real.log 96 ≤ 96 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        linarith
      calc L ^ 24 = Real.exp (Real.log (L ^ 24)) := (Real.exp_log (pow_pos hLp 24)).symm
        _ ≤ Real.exp ((1 / 2 : ℝ) * L) := Real.exp_le_exp.mpr hlog
    have hD16H : (D : ℝ) ^ 16 / (H : ℝ) ≤ Real.exp (-(84 / 100 : ℝ) * L) := by
      have hDle : (D : ℝ) ≤ (H : ℝ) ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
      have h1' : (D : ℝ) ^ 16 / (H : ℝ) ≤ ((H : ℝ) ^ (1 / 100 : ℝ)) ^ 16 / (H : ℝ) := by gcongr
      have h2' : ((H : ℝ) ^ (1 / 100 : ℝ)) ^ 16 / (H : ℝ) = Real.exp (-(84 / 100 : ℝ) * L) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hHpos.le, Real.rpow_def_of_pos hHpos,
          show (H : ℝ) = Real.exp L from (Real.exp_log hHpos).symm, Real.log_exp, ← Real.exp_sub]
        congr 1; ring
      exact h1'.trans_eq h2'
    calc (Real.exp 8 * (Real.log (Q : ℝ)) ^ 3) ^ 8 * ((D : ℝ) ^ 16 / (H : ℝ))
        = Real.exp 64 * (Real.log (Q : ℝ)) ^ 24 * ((D : ℝ) ^ 16 / (H : ℝ)) := by
          rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul]; norm_num
      _ ≤ Real.exp 64 * L ^ 24 * Real.exp (-(84 / 100 : ℝ) * L) := by gcongr
      _ ≤ Real.exp 64 * Real.exp ((1 / 2 : ℝ) * L) * Real.exp (-(84 / 100 : ℝ) * L) := by gcongr
      _ = Real.exp (64 + (1 / 2 : ℝ) * L + -(84 / 100 : ℝ) * L) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-(1 / 400 : ℝ) * L ^ (1 / 10 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  exact ⟨hD8, hbk1, hchern, hrem⟩

lemma w_le_roughQ_of_large {w H : ℕ}
    (hH : ⌈Real.exp ((Real.log ((w : ℝ) + 2)) ^ (10 : ℕ))⌉₊ ≤ H) : w ≤ roughQ H := by
  have h1 : Real.exp ((Real.log ((w : ℝ) + 2)) ^ (10 : ℕ)) ≤ (H : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hH)
  have hlog : (Real.log ((w : ℝ) + 2)) ^ (10 : ℕ) ≤ Real.log (H : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlw_nn : 0 ≤ Real.log ((w : ℝ) + 2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) w])
  have hrpow : Real.log ((w : ℝ) + 2) ≤ (Real.log (H : ℝ)) ^ (1 / 10 : ℝ) := by
    have h2 := Real.rpow_le_rpow (pow_nonneg hlw_nn 10) hlog (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hlw_nn,
      show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
  have hexp : (w : ℝ) + 2 ≤ Real.exp ((Real.log (H : ℝ)) ^ (1 / 10 : ℝ)) := by
    have := Real.exp_le_exp.mpr hrpow
    rwa [Real.exp_log (by positivity)] at this
  exact Nat.le_floor (by linarith)

end

end MrtTt2018
