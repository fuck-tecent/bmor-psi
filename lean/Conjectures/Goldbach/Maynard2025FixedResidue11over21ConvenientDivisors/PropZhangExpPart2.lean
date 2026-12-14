import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropZhangExpPart1
open scoped BigOperators Classical
open Real
namespace Conjectures.Goldbach.Maynard11over21
section PropZhangExp
private lemma card_pair_mul_eq_le {m : ℕ} (hm : 1 ≤ m) (S₁ S₂ : Finset ℕ) :
    ((S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = m)).card ≤ m.divisors.card := by
  have hinj : ∀ p ∈ (S₁ ×ˢ S₂).filter (fun p => p.1 * p.2 = m), p.1 ∈ m.divisors := by
    intro p hp
    have heq : p.1 * p.2 = m := (Finset.mem_filter.mp hp).2
    exact Nat.mem_divisors.mpr ⟨⟨p.2, heq.symm⟩, by omega⟩
  refine Finset.card_le_card_of_injOn Prod.fst hinj ?_
  intro p hp q hq hfst
  have hp_eq : p.1 * p.2 = m := (Finset.mem_filter.mp hp).2
  have hq_eq : q.1 * q.2 = m := (Finset.mem_filter.mp hq).2
  have hp1_pos : 0 < p.1 := by
    by_contra h0; push Not at h0; have : p.1 = 0 := by omega
    rw [this, zero_mul] at hp_eq; omega
  have hsnd : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (hp_eq.trans (hq_eq.symm.trans (by rw [hfst])))
  exact Prod.ext hfst hsnd

private lemma card_triple_mul_eq_le {m : ℕ} (hm : 1 ≤ m) (S₁ S₂ S₃ : Finset ℕ) :
    (((S₁ ×ˢ S₂) ×ˢ S₃).filter (fun p => p.1.1 * p.1.2 * p.2 = m)).card ≤ m.divisors.card ^ 2 := by
  have hmap : ∀ p ∈ ((S₁ ×ˢ S₂) ×ˢ S₃).filter (fun p => p.1.1 * p.1.2 * p.2 = m),
      (p.1.1, p.1.2) ∈ m.divisors ×ˢ m.divisors := by
    intro p hp
    have heq : p.1.1 * p.1.2 * p.2 = m := (Finset.mem_filter.mp hp).2
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.1.2 * p.2, by rw [← heq]; ring⟩, by omega⟩,
      Nat.mem_divisors.mpr ⟨⟨p.1.1 * p.2, by rw [← heq]; ring⟩, by omega⟩⟩
  have hinj : Set.InjOn (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2))
      (((S₁ ×ˢ S₂) ×ˢ S₃).filter (fun p => p.1.1 * p.1.2 * p.2 = m)) := by
    intro p hp q hq heq_pair
    have h1 : p.1.1 = q.1.1 := congrArg Prod.fst heq_pair
    have h2 : p.1.2 = q.1.2 := congrArg Prod.snd heq_pair
    have hp_eq : p.1.1 * p.1.2 * p.2 = m := (Finset.mem_filter.mp hp).2
    have hq_eq : q.1.1 * q.1.2 * q.2 = m := (Finset.mem_filter.mp hq).2
    have hpos : 0 < p.1.1 * p.1.2 := by
      by_contra h0; push Not at h0; have : p.1.1 * p.1.2 = 0 := by omega
      rw [this, zero_mul] at hp_eq; omega
    have h3 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left hpos (hp_eq.trans (hq_eq.symm.trans (by rw [h1, h2])))
    exact Prod.ext (Prod.ext h1 h2) h3
  have hle := Finset.card_le_card_of_injOn (fun p : (ℕ × ℕ) × ℕ => (p.1.1, p.1.2)) hmap hinj
  simpa [Finset.card_product, sq] using hle

private lemma zhang_diag2_card {R T_div : ℝ} (hR : (1 : ℝ) / 2 ≤ R) {H₁ : ℕ}
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 2 * (H₁ : ℝ) * R → (m.divisors.card : ℝ) ≤ T_div) :
    let Hset := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
    ((((dyadicIoc R ×ˢ Hset) ×ˢ (dyadicIoc R ×ˢ Hset)).filter
      (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ))).card : ℝ) ≤
      4 * (H₁ : ℝ) * R * T_div ^ 2 := by
  dsimp only
  set Hset := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
  set Dset := ((dyadicIoc R ×ˢ Hset) ×ˢ (dyadicIoc R ×ˢ Hset)).filter
    (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ))
  by_cases hH0 : H₁ = 0
  · subst hH0
    have hemp : Hset = ∅ := by
      ext z; simp only [Hset, Finset.mem_erase, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hDemp : Dset = ∅ := by
      ext p; simp only [Dset, Finset.mem_filter, Finset.mem_product, hemp, Finset.notMem_empty,
        and_false, false_and]
    rw [hDemp]; simp
  have hH1 : 1 ≤ H₁ := Nat.one_le_iff_ne_zero.mpr hH0
  set M_max : ℕ := H₁ * ⌊2 * R⌋₊
  have hmap : ∀ p ∈ Dset, p.1.2.natAbs * p.2.1 ∈ Finset.Icc 1 M_max := by
    intro p hp
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    obtain ⟨_, hh1⟩ := Finset.mem_product.mp hp1
    obtain ⟨hr2, _⟩ := Finset.mem_product.mp hp2
    have hh1_pos : 1 ≤ p.1.2.natAbs := Int.natAbs_pos.mpr (Finset.mem_erase.mp hh1).1
    have hh1_le : p.1.2.natAbs ≤ H₁ := by
      have := Finset.mem_Icc.mp (Finset.mem_erase.mp hh1).2; omega
    have hr2_pos : 1 ≤ p.2.1 := by have := (Finset.mem_Ioc.mp hr2).1; omega
    have hr2_le : p.2.1 ≤ ⌊2 * R⌋₊ := (Finset.mem_Ioc.mp hr2).2
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hh1_pos hr2_pos, Nat.mul_le_mul hh1_le hr2_le⟩
  have hfib : ∀ m ∈ Finset.Icc 1 M_max,
      ((Dset.filter (fun p => p.1.2.natAbs * p.2.1 = m)).card : ℝ) ≤ 2 * T_div ^ 2 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : (m : ℝ) ≤ 2 * (H₁ : ℝ) * R := by
      have h1 : m ≤ H₁ * ⌊2 * R⌋₊ := (Finset.mem_Icc.mp hm).2
      have h2 : (m : ℝ) ≤ (H₁ : ℝ) * (⌊2 * R⌋₊ : ℝ) := by exact_mod_cast h1
      have hfl : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg H₁)
      linarith only [h2, h3]
    have hcard_nat : (Dset.filter (fun p => p.1.2.natAbs * p.2.1 = m)).card ≤ 2 * m.divisors.card ^ 2 := by
      set F := Dset.filter (fun p => p.1.2.natAbs * p.2.1 = m)
      have hto : ∀ p ∈ F, (decide (0 < p.1.2), (p.1.2.natAbs, p.2.2.natAbs)) ∈
          (Finset.univ : Finset Bool) ×ˢ (m.divisors ×ˢ m.divisors) := by
        intro p hp
        obtain ⟨hpD, hpm⟩ := Finset.mem_filter.mp hp
        have hdiag : p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ) := (Finset.mem_filter.mp hpD).2
        have hpm2 : p.2.2.natAbs * p.1.1 = m := by
          have habs := congrArg Int.natAbs hdiag
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
          omega
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨⟨p.2.1, hpm.symm⟩, by omega⟩,
           Nat.mem_divisors.mpr ⟨⟨p.1.1, hpm2.symm⟩, by omega⟩⟩⟩
      have hinj : Set.InjOn (fun p : (ℕ × ℤ) × (ℕ × ℤ) => (decide (0 < p.1.2), (p.1.2.natAbs, p.2.2.natAbs))) F := by
        intro p hp q hq heq
        have hsgn : decide (0 < p.1.2) = decide (0 < q.1.2) := congrArg Prod.fst heq
        have ha1 : p.1.2.natAbs = q.1.2.natAbs := congrArg (fun t => t.2.1) heq
        have ha2 : p.2.2.natAbs = q.2.2.natAbs := congrArg (fun t => t.2.2) heq
        obtain ⟨hpD, hpm⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqD, hqm⟩ := Finset.mem_filter.mp hq
        obtain ⟨hp_mem, hp_diag⟩ := Finset.mem_filter.mp hpD
        obtain ⟨hq_mem, hq_diag⟩ := Finset.mem_filter.mp hqD
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
        obtain ⟨hpr1, hph1⟩ := Finset.mem_product.mp hp1
        obtain ⟨hpr2, hph2⟩ := Finset.mem_product.mp hp2
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_mem
        obtain ⟨hqr1, hqh1⟩ := Finset.mem_product.mp hq1
        obtain ⟨hqr2, hqh2⟩ := Finset.mem_product.mp hq2
        have hph1_ne : p.1.2 ≠ 0 := (Finset.mem_erase.mp hph1).1
        have hqh1_ne : q.1.2 ≠ 0 := (Finset.mem_erase.mp hqh1).1
        have hph2_ne : p.2.2 ≠ 0 := (Finset.mem_erase.mp hph2).1
        have hqh2_ne : q.2.2 ≠ 0 := (Finset.mem_erase.mp hqh2).1
        have hpr1_pos : 0 < p.1.1 := by have := (Finset.mem_Ioc.mp hpr1).1; omega
        have hpr2_pos : 0 < p.2.1 := by have := (Finset.mem_Ioc.mp hpr2).1; omega
        have hqr1_pos : 0 < q.1.1 := by have := (Finset.mem_Ioc.mp hqr1).1; omega
        have hqr2_pos : 0 < q.2.1 := by have := (Finset.mem_Ioc.mp hqr2).1; omega
        have hh1_eq : p.1.2 = q.1.2 := by
          have : (0 < p.1.2) ↔ (0 < q.1.2) := by simpa using hsgn
          omega
        have hh2_eq : p.2.2 = q.2.2 := by
          have hsgn_p : (0 < p.1.2) ↔ (0 < p.2.2) := by
            constructor <;> intro h <;> nlinarith
          have hsgn_q : (0 < q.1.2) ↔ (0 < q.2.2) := by
            constructor <;> intro h <;> nlinarith
          have : (0 < p.2.2) ↔ (0 < q.2.2) := hsgn_p.symm.trans ((by simpa using hsgn : (0 < p.1.2) ↔ (0 < q.1.2)).trans hsgn_q)
          omega
        have hr2_eq : p.2.1 = q.2.1 :=
          Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hph1_ne) (hpm.trans (hqm.symm.trans (by rw [ha1])))
        have hp2m : p.2.2.natAbs * p.1.1 = m := by
          have habs := congrArg Int.natAbs hp_diag; simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs; omega
        have hq2m : q.2.2.natAbs * q.1.1 = m := by
          have habs := congrArg Int.natAbs hq_diag; simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs; omega
        have hr1_eq : p.1.1 = q.1.1 :=
          Nat.eq_of_mul_eq_mul_left (Int.natAbs_pos.mpr hph2_ne) (hp2m.trans (hq2m.symm.trans (by rw [ha2])))
        exact Prod.ext (Prod.ext hr1_eq hh1_eq) (Prod.ext hr2_eq hh2_eq)
      have hle := Finset.card_le_card_of_injOn _ hto hinj
      simpa [Finset.card_product, sq] using hle
    have hdiv_le : (m.divisors.card : ℝ) ≤ T_div := hT m hm1 hm_le
    have hsq : (m.divisors.card : ℝ) ^ 2 ≤ T_div ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 2
    have h1 : ((Dset.filter (fun p => p.1.2.natAbs * p.2.1 = m)).card : ℝ) ≤ 2 * (m.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast hcard_nat
    linarith only [h1, hsq]
  have hpart : (Dset.card : ℝ) = ∑ m ∈ Finset.Icc 1 M_max,
      ((Dset.filter (fun p => p.1.2.natAbs * p.2.1 = m)).card : ℝ) := by
    have hnat : Dset.card = ∑ m ∈ Finset.Icc 1 M_max, (Dset.filter (fun p => p.1.2.natAbs * p.2.1 = m)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    exact_mod_cast hnat
  rw [hpart]
  calc ∑ m ∈ Finset.Icc 1 M_max, ((Dset.filter (fun p => p.1.2.natAbs * p.2.1 = m)).card : ℝ)
      ≤ ∑ _m ∈ Finset.Icc 1 M_max, 2 * T_div ^ 2 := Finset.sum_le_sum hfib
    _ = (M_max : ℝ) * (2 * T_div ^ 2) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (2 * (H₁ : ℝ) * R) * (2 * T_div ^ 2) := by
        have hM : (M_max : ℝ) ≤ 2 * (H₁ : ℝ) * R := by
          dsimp only [M_max]; push_cast
          have hfl : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
          have hm := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg H₁)
          linarith only [hm]
        exact mul_le_mul_of_nonneg_right hM (by positivity)
    _ = 4 * (H₁ : ℝ) * R * T_div ^ 2 := by ring

lemma h5PropZhangExp_zhang_diag3_card {R T_div : ℝ} (hR : (1 : ℝ) / 2 ≤ R) {H₂ : ℕ}
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 4 * (H₂ : ℝ) * R ^ 2 → (m.divisors.card : ℝ) ≤ T_div) :
    let Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
    let Tset := (dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset
    (((Tset ×ˢ Tset).filter
      (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) = p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ))).card : ℝ) ≤
      8 * (H₂ : ℝ) * R ^ 2 * T_div ^ 4 := by
  dsimp only
  set Hset := (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0
  set Tset := (dyadicIoc R ×ˢ dyadicIoc R) ×ˢ Hset
  set Dset := (Tset ×ˢ Tset).filter
    (fun p => p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) = p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ))
  by_cases hH0 : H₂ = 0
  · subst hH0
    have hemp : Hset = ∅ := by
      ext z; simp only [Hset, Finset.mem_erase, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have hDemp : Dset = ∅ := by
      ext p; simp only [Dset, Tset, Finset.mem_filter, Finset.mem_product, hemp, Finset.notMem_empty,
        and_false, false_and]
    rw [hDemp]; simp
  have hH1 : 1 ≤ H₂ := Nat.one_le_iff_ne_zero.mpr hH0
  set M_max : ℕ := H₂ * ⌊2 * R⌋₊ ^ 2
  have hmap : ∀ p ∈ Dset, p.1.2.natAbs * p.2.1.1 * p.2.1.2 ∈ Finset.Icc 1 M_max := by
    intro p hp
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hmem
    obtain ⟨_, hh1⟩ := Finset.mem_product.mp hp1
    obtain ⟨hr12', _⟩ := Finset.mem_product.mp hp2
    obtain ⟨hr1', hr2'⟩ := Finset.mem_product.mp hr12'
    have hh1_pos : 1 ≤ p.1.2.natAbs := Int.natAbs_pos.mpr (Finset.mem_erase.mp hh1).1
    have hh1_le : p.1.2.natAbs ≤ H₂ := by
      have := Finset.mem_Icc.mp (Finset.mem_erase.mp hh1).2; omega
    have hr1'_pos : 1 ≤ p.2.1.1 := by have := (Finset.mem_Ioc.mp hr1').1; omega
    have hr2'_pos : 1 ≤ p.2.1.2 := by have := (Finset.mem_Ioc.mp hr2').1; omega
    have hr1'_le : p.2.1.1 ≤ ⌊2 * R⌋₊ := (Finset.mem_Ioc.mp hr1').2
    have hr2'_le : p.2.1.2 ≤ ⌊2 * R⌋₊ := (Finset.mem_Ioc.mp hr2').2
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hh1_pos hr1'_pos) hr2'_pos, ?_⟩
    dsimp only [M_max]
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul hh1_le hr1'_le) hr2'_le
  have hfib : ∀ m ∈ Finset.Icc 1 M_max,
      ((Dset.filter (fun p => p.1.2.natAbs * p.2.1.1 * p.2.1.2 = m)).card : ℝ) ≤ 2 * T_div ^ 4 := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_le : (m : ℝ) ≤ 4 * (H₂ : ℝ) * R ^ 2 := by
      have h1 : m ≤ H₂ * ⌊2 * R⌋₊ ^ 2 := (Finset.mem_Icc.mp hm).2
      have h2 : (m : ℝ) ≤ (H₂ : ℝ) * (⌊2 * R⌋₊ : ℝ) ^ 2 := by exact_mod_cast h1
      have hfl : (⌊2 * R⌋₊ : ℝ) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
      have h3 := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg H₂)
      linarith only [h2, h3, show (H₂ : ℝ) * (2 * R) ^ 2 = 4 * (H₂ : ℝ) * R ^ 2 by ring]
    have hcard_nat : (Dset.filter (fun p => p.1.2.natAbs * p.2.1.1 * p.2.1.2 = m)).card ≤ 2 * m.divisors.card ^ 4 := by
      set F := Dset.filter (fun p => p.1.2.natAbs * p.2.1.1 * p.2.1.2 = m)
      have hto : ∀ p ∈ F, (decide (0 < p.1.2), ((p.1.2.natAbs, p.2.1.1), (p.2.2.natAbs, p.1.1.1))) ∈
          (Finset.univ : Finset Bool) ×ˢ ((m.divisors ×ˢ m.divisors) ×ˢ (m.divisors ×ˢ m.divisors)) := by
        intro p hp
        obtain ⟨hpD, hpm⟩ := Finset.mem_filter.mp hp
        have hdiag : p.1.2 * ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) = p.2.2 * ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ) :=
          (Finset.mem_filter.mp hpD).2
        have hpm2 : p.2.2.natAbs * p.1.1.1 * p.1.1.2 = m := by
          have habs := congrArg Int.natAbs hdiag
          simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
          rw [mul_assoc] at hpm ⊢; omega
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨⟨p.2.1.1 * p.2.1.2, by rw [← hpm]; ring⟩, by omega⟩,
             Nat.mem_divisors.mpr ⟨⟨p.1.2.natAbs * p.2.1.2, by rw [← hpm]; ring⟩, by omega⟩⟩,
           Finset.mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨⟨p.1.1.1 * p.1.1.2, by rw [← hpm2]; ring⟩, by omega⟩,
             Nat.mem_divisors.mpr ⟨⟨p.2.2.natAbs * p.1.1.2, by rw [← hpm2]; ring⟩, by omega⟩⟩⟩⟩
      have hinj : Set.InjOn (fun p : (((ℕ × ℕ) × ℤ) × ((ℕ × ℕ) × ℤ)) =>
          (decide (0 < p.1.2), ((p.1.2.natAbs, p.2.1.1), (p.2.2.natAbs, p.1.1.1)))) F := by
        intro p hp q hq heq
        have hsgn : decide (0 < p.1.2) = decide (0 < q.1.2) := congrArg Prod.fst heq
        have ha1 : p.1.2.natAbs = q.1.2.natAbs := congrArg (fun t => t.2.1.1) heq
        have hr1'_eq : p.2.1.1 = q.2.1.1 := congrArg (fun t => t.2.1.2) heq
        have ha2 : p.2.2.natAbs = q.2.2.natAbs := congrArg (fun t => t.2.2.1) heq
        have hr1_eq : p.1.1.1 = q.1.1.1 := congrArg (fun t => t.2.2.2) heq
        obtain ⟨hpD, hpm⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqD, hqm⟩ := Finset.mem_filter.mp hq
        obtain ⟨hp_mem, hp_diag⟩ := Finset.mem_filter.mp hpD
        obtain ⟨hq_mem, hq_diag⟩ := Finset.mem_filter.mp hqD
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp_mem
        obtain ⟨hpr12, hph1⟩ := Finset.mem_product.mp hp1
        obtain ⟨hpr1, hpr2⟩ := Finset.mem_product.mp hpr12
        obtain ⟨hpr12', hph2⟩ := Finset.mem_product.mp hp2
        obtain ⟨hpr1', hpr2'⟩ := Finset.mem_product.mp hpr12'
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_mem
        obtain ⟨hqr12, hqh1⟩ := Finset.mem_product.mp hq1
        obtain ⟨hqr1, hqr2⟩ := Finset.mem_product.mp hqr12
        obtain ⟨hqr12', hqh2⟩ := Finset.mem_product.mp hq2
        obtain ⟨hqr1', hqr2'⟩ := Finset.mem_product.mp hqr12'
        have hph1_ne : p.1.2 ≠ 0 := (Finset.mem_erase.mp hph1).1
        have hqh1_ne : q.1.2 ≠ 0 := (Finset.mem_erase.mp hqh1).1
        have hph2_ne : p.2.2 ≠ 0 := (Finset.mem_erase.mp hph2).1
        have hqh2_ne : q.2.2 ≠ 0 := (Finset.mem_erase.mp hqh2).1
        have hpr1_pos : 0 < p.1.1.1 := by have := (Finset.mem_Ioc.mp hpr1).1; omega
        have hpr2_pos : 0 < p.1.1.2 := by have := (Finset.mem_Ioc.mp hpr2).1; omega
        have hpr1'_pos : 0 < p.2.1.1 := by have := (Finset.mem_Ioc.mp hpr1').1; omega
        have hpr2'_pos : 0 < p.2.1.2 := by have := (Finset.mem_Ioc.mp hpr2').1; omega
        have hqr1_pos : 0 < q.1.1.1 := by have := (Finset.mem_Ioc.mp hqr1).1; omega
        have hqr2_pos : 0 < q.1.1.2 := by have := (Finset.mem_Ioc.mp hqr2).1; omega
        have hqr1'_pos : 0 < q.2.1.1 := by have := (Finset.mem_Ioc.mp hqr1').1; omega
        have hqr2'_pos : 0 < q.2.1.2 := by have := (Finset.mem_Ioc.mp hqr2').1; omega
        have hh1_eq : p.1.2 = q.1.2 := by
          have : (0 < p.1.2) ↔ (0 < q.1.2) := by simpa using hsgn
          omega
        have hh2_eq : p.2.2 = q.2.2 := by
          have hp_pos1 : (0 : ℤ) < ((p.1.1.1 * p.1.1.2 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hpr1_pos hpr2_pos
          have hp_pos2 : (0 : ℤ) < ((p.2.1.1 * p.2.1.2 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hpr1'_pos hpr2'_pos
          have hq_pos1 : (0 : ℤ) < ((q.1.1.1 * q.1.1.2 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hqr1_pos hqr2_pos
          have hq_pos2 : (0 : ℤ) < ((q.2.1.1 * q.2.1.2 : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hqr1'_pos hqr2'_pos
          have hsgn_p : (0 < p.1.2) ↔ (0 < p.2.2) := by
            constructor <;> intro h <;> nlinarith only [hp_diag, hp_pos1, hp_pos2, h]
          have hsgn_q : (0 < q.1.2) ↔ (0 < q.2.2) := by
            constructor <;> intro h <;> nlinarith only [hq_diag, hq_pos1, hq_pos2, h]
          have : (0 < p.2.2) ↔ (0 < q.2.2) := hsgn_p.symm.trans ((by simpa using hsgn : (0 < p.1.2) ↔ (0 < q.1.2)).trans hsgn_q)
          omega
        have hr2'_eq : p.2.1.2 = q.2.1.2 :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Int.natAbs_pos.mpr hph1_ne) hpr1'_pos)
            (hpm.trans (hqm.symm.trans (by rw [ha1, hr1'_eq])))
        have hp2m : p.2.2.natAbs * p.1.1.1 * p.1.1.2 = m := by
          have habs := congrArg Int.natAbs hp_diag; simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
          rw [mul_assoc] at hpm ⊢; omega
        have hq2m : q.2.2.natAbs * q.1.1.1 * q.1.1.2 = m := by
          have habs := congrArg Int.natAbs hq_diag; simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
          rw [mul_assoc] at hqm ⊢; omega
        have hr2_eq : p.1.1.2 = q.1.1.2 :=
          Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Int.natAbs_pos.mpr hph2_ne) hpr1_pos)
            (hp2m.trans (hq2m.symm.trans (by rw [ha2, hr1_eq])))
        exact Prod.ext (Prod.ext (Prod.ext hr1_eq hr2_eq) hh1_eq) (Prod.ext (Prod.ext hr1'_eq hr2'_eq) hh2_eq)
      have hle := Finset.card_le_card_of_injOn _ hto hinj
      simpa only [Finset.card_product, Finset.card_univ, Fintype.card_bool, show m.divisors.card ^ 4 =
        (m.divisors.card * m.divisors.card) * (m.divisors.card * m.divisors.card) by ring] using hle
    have hdiv_le : (m.divisors.card : ℝ) ≤ T_div := hT m hm1 hm_le
    have hpow4 : (m.divisors.card : ℝ) ^ 4 ≤ T_div ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_le 4
    have h1 : ((Dset.filter (fun p => p.1.2.natAbs * p.2.1.1 * p.2.1.2 = m)).card : ℝ) ≤ 2 * (m.divisors.card : ℝ) ^ 4 := by
      exact_mod_cast hcard_nat
    linarith only [h1, hpow4]
  have hpart : (Dset.card : ℝ) = ∑ m ∈ Finset.Icc 1 M_max,
      ((Dset.filter (fun p => p.1.2.natAbs * p.2.1.1 * p.2.1.2 = m)).card : ℝ) := by
    have hnat : Dset.card = ∑ m ∈ Finset.Icc 1 M_max, (Dset.filter (fun p => p.1.2.natAbs * p.2.1.1 * p.2.1.2 = m)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    exact_mod_cast hnat
  rw [hpart]
  calc ∑ m ∈ Finset.Icc 1 M_max, ((Dset.filter (fun p => p.1.2.natAbs * p.2.1.1 * p.2.1.2 = m)).card : ℝ)
      ≤ ∑ _m ∈ Finset.Icc 1 M_max, 2 * T_div ^ 4 := Finset.sum_le_sum hfib
    _ = (M_max : ℝ) * (2 * T_div ^ 4) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (4 * (H₂ : ℝ) * R ^ 2) * (2 * T_div ^ 4) := by
        have hM : (M_max : ℝ) ≤ 4 * (H₂ : ℝ) * R ^ 2 := by
          dsimp only [M_max]; push_cast
          have hfl : (⌊2 * R⌋₊ : ℝ) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 2
          have hm := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg H₂)
          linarith only [hm, show (H₂ : ℝ) * (2 * R) ^ 2 = 4 * (H₂ : ℝ) * R ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hM (by positivity)
    _ = 8 * (H₂ : ℝ) * R ^ 2 * T_div ^ 4 := by ring



private lemma weil_bump_bound_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] (c b : ℤ) (N : ℝ), 0 < N →
      ∀ (N_cut : ℕ), 3 * N ≤ (N_cut : ℝ) →
        ‖∑ n ∈ (Finset.Icc 1 N_cut).filter (fun n : ℕ => Nat.Coprime n L),
            SwitchSqrt.bumpC ((n : ℝ) / N) *
              SwitchSqrt.eC (((c : ℝ) * (n : ℝ) + (b : ℝ) * ((((n : ZMod L)⁻¹).val : ℕ) : ℝ)) / (L : ℝ))‖ ≤
          C * (L.divisors.card : ℝ) * (N / (L : ℝ) + 1) *
            Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by
  obtain ⟨C₁, hC₁, htail⟩ := tsum_bumpHat_scaled_le
  obtain ⟨c₀, hc₀_1, hc₀_le, hc₀_eq⟩ := SwitchSqrt.bumpHat_zero_real
  refine ⟨max 2 C₁, by positivity, ?_⟩
  intro L _ c b N hN N_cut hNcut
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1

  have hpart :
      (∑ n ∈ (Finset.Icc 1 N_cut).filter (fun n : ℕ => Nat.Coprime n L),
          SwitchSqrt.bumpC ((n : ℝ) / N) *
            SwitchSqrt.eC (((c : ℝ) * (n : ℝ) + (b : ℝ) * ((((n : ZMod L)⁻¹).val : ℕ) : ℝ)) / (L : ℝ))) =
      ∑ x : (ZMod L)ˣ,
        SwitchSqrt.eC (((c : ℝ) * ((x : ZMod L).val : ℝ) +
            (b : ℝ) * ((((x⁻¹ : (ZMod L)ˣ) : ZMod L).val : ℕ) : ℝ)) / (L : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N_cut).filter (fun n : ℕ => (L : ℤ) ∣ ((n : ℤ) - ((x : ZMod L).val : ℤ))),
            SwitchSqrt.bumpC ((n : ℝ) / N)) := by
    have hrhs : ∀ x : (ZMod L)ˣ,
        SwitchSqrt.eC (((c : ℝ) * ((x : ZMod L).val : ℝ) +
            (b : ℝ) * ((((x⁻¹ : (ZMod L)ˣ) : ZMod L).val : ℕ) : ℝ)) / (L : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N_cut).filter (fun n : ℕ => (L : ℤ) ∣ ((n : ℤ) - ((x : ZMod L).val : ℤ))),
            SwitchSqrt.bumpC ((n : ℝ) / N)) =
        ∑ n ∈ (Finset.Icc 1 N_cut).filter (fun n : ℕ => (n : ZMod L) = (x : ZMod L)),
          SwitchSqrt.bumpC ((n : ℝ) / N) *
            SwitchSqrt.eC (((c : ℝ) * (n : ℝ) + (b : ℝ) * ((((n : ZMod L)⁻¹).val : ℕ) : ℝ)) / (L : ℝ)) := by
      intro x
      rw [Finset.mul_sum]
      have hfeq : (Finset.Icc 1 N_cut).filter (fun n : ℕ => (L : ℤ) ∣ ((n : ℤ) - ((x : ZMod L).val : ℤ))) =
          (Finset.Icc 1 N_cut).filter (fun n : ℕ => (n : ZMod L) = (x : ZMod L)) := by
        ext n; simp only [Finset.mem_filter, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
          Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
      rw [hfeq]
      apply Finset.sum_congr rfl; intro n hn
      have hnx : (n : ZMod L) = (x : ZMod L) := (Finset.mem_filter.mp hn).2
      have hinv_eq : (n : ZMod L)⁻¹ = ((x⁻¹ : (ZMod L)ˣ) : ZMod L) := by
        rw [hnx]
        have h1 : (x : ZMod L) * (x : ZMod L)⁻¹ = 1 := ZMod.mul_inv_of_unit _ x.isUnit
        have h2 : ((x⁻¹ : (ZMod L)ˣ) : ZMod L) * (x : ZMod L) = 1 := by exact_mod_cast x.inv_mul
        calc (x : ZMod L)⁻¹ = 1 * (x : ZMod L)⁻¹ := (one_mul _).symm
          _ = (((x⁻¹ : (ZMod L)ˣ) : ZMod L) * (x : ZMod L)) * (x : ZMod L)⁻¹ := by rw [h2]
          _ = ((x⁻¹ : (ZMod L)ˣ) : ZMod L) * ((x : ZMod L) * (x : ZMod L)⁻¹) := mul_assoc _ _ _
          _ = ((x⁻¹ : (ZMod L)ˣ) : ZMod L) := by rw [h1, mul_one]
      have hdvd : (L : ℤ) ∣ ((n : ℤ) - ((x : ZMod L).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [hnx]
      obtain ⟨k, hk⟩ := hdvd
      have heC : SwitchSqrt.eC (((c : ℝ) * ((x : ZMod L).val : ℝ) +
            (b : ℝ) * ((((x⁻¹ : (ZMod L)ˣ) : ZMod L).val : ℕ) : ℝ)) / (L : ℝ)) =
          SwitchSqrt.eC (((c : ℝ) * (n : ℝ) + (b : ℝ) * ((((n : ZMod L)⁻¹).val : ℕ) : ℝ)) / (L : ℝ)) := by
        rw [hinv_eq]
        refine SwitchSqrt.eC_eq_of_int_sub (k := -(c * k)) ?_
        have hkR : (n : ℝ) - ((x : ZMod L).val : ℝ) = (L : ℝ) * (k : ℝ) := by
          have := congrArg (fun z : ℤ => (z : ℝ)) hk; push_cast at this ⊢; exact this
        rw [← sub_div]
        have hnum : (c : ℝ) * ((x : ZMod L).val : ℝ) +
              (b : ℝ) * ((((x⁻¹ : (ZMod L)ˣ) : ZMod L).val : ℕ) : ℝ) -
            ((c : ℝ) * (n : ℝ) + (b : ℝ) * ((((x⁻¹ : (ZMod L)ˣ) : ZMod L).val : ℕ) : ℝ)) =
            (L : ℝ) * ((-(c * k) : ℤ) : ℝ) := by
          have hc := congrArg ((c : ℝ) * ·) hkR
          push_cast; linarith only [hc]
        rw [hnum, mul_div_cancel_left₀ _ hLpos.ne']
      rw [heC, mul_comm]
    simp_rw [hrhs, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro n _
    by_cases hcop : Nat.Coprime n L
    · rw [ite_eq_left hcop]
      obtain ⟨x₀, hx₀⟩ := (ZMod.isUnit_iff_coprime n L).mpr hcop
      rw [Finset.sum_eq_single x₀]
      · simp [hx₀]
      · intro x _ hne
        have : (n : ZMod L) ≠ (x : ZMod L) := fun h => hne (Units.ext (hx₀.trans h).symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · rw [ite_eq_right hcop]; symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : (n : ZMod L) ≠ (x : ZMod L) := fun h => hcop ((ZMod.isUnit_iff_coprime n L).mp (h ▸ x.isUnit))
      simp [hne]

  obtain ⟨hsm_bh, htsum_bh⟩ := htail L hL1 N hN
  have htsum_eq :
      (∑ n ∈ (Finset.Icc 1 N_cut).filter (fun n : ℕ => Nat.Coprime n L),
          SwitchSqrt.bumpC ((n : ℝ) / N) *
            SwitchSqrt.eC (((c : ℝ) * (n : ℝ) + (b : ℝ) * ((((n : ZMod L)⁻¹).val : ℕ) : ℝ)) / (L : ℝ))) =
      ((N / (L : ℝ) : ℝ) : ℂ) * ∑' k : ℤ, SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ)) *
        kloostermanSum L (k + c) b := by
    rw [hpart]
    have hsm_all : ∀ x : (ZMod L)ˣ, Summable (fun k : ℤ =>
        SwitchSqrt.eC (((c : ℝ) * ((x : ZMod L).val : ℝ) +
            (b : ℝ) * ((((x⁻¹ : (ZMod L)ˣ) : ZMod L).val : ℕ) : ℝ)) / (L : ℝ)) *
          (SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ)) *
            SwitchSqrt.eC (((k : ℝ) * ((x : ZMod L).val : ℝ)) / (L : ℝ)))) := fun x => by
      refine Summable.of_norm ?_
      simpa [norm_mul, SwitchSqrt.norm_eC] using hsm_bh
    have hexp : ∀ x : (ZMod L)ˣ,
        SwitchSqrt.eC (((c : ℝ) * ((x : ZMod L).val : ℝ) +
            (b : ℝ) * ((((x⁻¹ : (ZMod L)ˣ) : ZMod L).val : ℕ) : ℝ)) / (L : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N_cut).filter (fun n : ℕ => (L : ℤ) ∣ ((n : ℤ) - ((x : ZMod L).val : ℤ))),
            SwitchSqrt.bumpC ((n : ℝ) / N)) =
        ((N / (L : ℝ) : ℝ) : ℂ) * ∑' k : ℤ,
          SwitchSqrt.eC (((c : ℝ) * ((x : ZMod L).val : ℝ) +
              (b : ℝ) * ((((x⁻¹ : (ZMod L)ˣ) : ZMod L).val : ℕ) : ℝ)) / (L : ℝ)) *
            (SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ)) *
              SwitchSqrt.eC (((k : ℝ) * ((x : ZMod L).val : ℝ)) / (L : ℝ))) := fun x => by
      rw [poisson_ap_bump_exact_finset L hL1 ((x : ZMod L).val : ℤ) N hN N_cut hNcut,
        ← mul_assoc, mul_comm (SwitchSqrt.eC _), mul_assoc, ← tsum_mul_left]
      simp only [Int.cast_natCast]
    simp_rw [hexp, ← Finset.mul_sum]
    apply congrArg (((N / (L : ℝ) : ℝ) : ℂ) * ·)
    rw [← Summable.tsum_finsetSum (fun x _ => hsm_all x)]
    apply tsum_congr; intro k
    unfold kloostermanSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [← mul_assoc, mul_comm _ (SwitchSqrt.bumpHat _), mul_assoc, ← SwitchSqrt.eC_add]
    apply congrArg (SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ)) * ·)
    apply congrArg SwitchSqrt.eC
    push_cast; ring
  rw [htsum_eq]
  set f : ℤ → ℂ := fun k => SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ)) * kloostermanSum L (k + c) b
  have hK_bd : ∀ k : ℤ, ‖kloostermanSum L (k + c) b‖ ≤
      (L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := fun k => by
    refine (norm_kloostermanSum_le L (k + c) b).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hL1)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
  have hsm_f : Summable (fun k : ℤ => ‖f k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hsm_bh.mul_right ((L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ))))
    dsimp only [f]; rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK_bd k) (norm_nonneg _)
  have hsplit : (∑' k : ℤ, f k) = f 0 + ∑' k : ℤ, if k = 0 then (0 : ℂ) else f k := by
    have heq : f = fun k => (if k = 0 then f 0 else 0) + (if k = 0 then 0 else f k) := by
      ext k; by_cases hk : k = 0 <;> simp [hk]
    conv_lhs => rw [heq]
    rw [Summable.tsum_add]
    · simp
    · exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp [show k ≠ 0 by simpa using hk])
    · exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by split_ifs <;> simp) hsm_f)
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h0_bd : (N / (L : ℝ)) * ‖f 0‖ ≤
      2 * (L.divisors.card : ℝ) * (N / (L : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by
    dsimp only [f]
    rw [Int.cast_zero, zero_mul, zero_div, norm_mul, hc₀_eq, Complex.norm_real,
      Real.norm_of_nonneg (by linarith only [hc₀_1])]
    have h1 := mul_le_mul hc₀_le (hK_bd 0) (norm_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ N / (L : ℝ) by positivity)
    linarith only [h2]
  have hnz_bd : (N / (L : ℝ)) * ‖∑' k : ℤ, if k = 0 then (0 : ℂ) else f k‖ ≤
      C₁ * (L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by
    have hsm_nz : Summable (fun k : ℤ => ‖if k = 0 then (0 : ℂ) else f k‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by split_ifs <;> simp) hsm_f
    have hsm_bh_nz : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else
        ‖SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ))‖) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hsm_bh
    have h1 := norm_tsum_le_tsum_norm hsm_nz
    have h2 : (∑' k : ℤ, ‖if k = 0 then (0 : ℂ) else f k‖) ≤
        ((L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ))) *
          (∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ))‖) := by
      rw [← tsum_mul_left]
      refine hsm_nz.tsum_le_tsum (fun k => ?_) (hsm_bh_nz.mul_left _)
      split_ifs
      · simp
      · dsimp only [f]; rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hK_bd k) (norm_nonneg _)
    have hm := mul_le_mul_of_nonneg_left (h1.trans h2) (show (0 : ℝ) ≤ N / (L : ℝ) by positivity)
    calc (N / (L : ℝ)) * ‖∑' k : ℤ, if k = 0 then (0 : ℂ) else f k‖
        ≤ (N / (L : ℝ)) * (((L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ))) *
            (∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ))‖)) := hm
      _ = ((L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ))) *
            ((N / (L : ℝ)) * ∑' k : ℤ, if k = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((k : ℝ) * N / (L : ℝ))‖) := by ring
      _ ≤ ((L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ))) * C₁ :=
            mul_le_mul_of_nonneg_left htsum_bh (by positivity)
      _ = C₁ * (L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by ring
  have htri : (N / (L : ℝ)) * ‖f 0 + ∑' k : ℤ, if k = 0 then (0 : ℂ) else f k‖ ≤
      (N / (L : ℝ)) * ‖f 0‖ + (N / (L : ℝ)) * ‖∑' k : ℤ, if k = 0 then (0 : ℂ) else f k‖ := by
    have hna := norm_add_le (f 0) (∑' k : ℤ, if k = 0 then (0 : ℂ) else f k)
    have := mul_le_mul_of_nonneg_left hna (show (0 : ℝ) ≤ N / (L : ℝ) by positivity)
    linarith only [this]
  have hm1 : 2 ≤ max 2 C₁ := le_max_left 2 C₁
  have hm2 : C₁ ≤ max 2 C₁ := le_max_right 2 C₁
  have hnn_fac : 0 ≤ (L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by positivity
  have hnn_NL : 0 ≤ N / (L : ℝ) := by positivity
  calc (N / (L : ℝ)) * ‖f 0 + ∑' k : ℤ, if k = 0 then (0 : ℂ) else f k‖
      ≤ 2 * (L.divisors.card : ℝ) * (N / (L : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) +
        C₁ * (L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) :=
        htri.trans (add_le_add h0_bd hnz_bd)
    _ ≤ max 2 C₁ * (L.divisors.card : ℝ) * (N / (L : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) +
        max 2 C₁ * (L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by
        have h1 : 2 * (L.divisors.card : ℝ) * (N / (L : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) ≤
            max 2 C₁ * (L.divisors.card : ℝ) * (N / (L : ℝ)) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hm1 (mul_nonneg hnn_fac hnn_NL)
          linarith only [this]
        have h2 : C₁ * (L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) ≤
            max 2 C₁ * (L.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hm2 hnn_fac
          linarith only [this]
        exact add_le_add h1 h2
    _ = max 2 C₁ * (L.divisors.card : ℝ) * (N / (L : ℝ) + 1) *
        Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ)) := by ring

lemma h5PropZhangExp_zhang_double_weil_bound :
    ∃ C_dw : ℝ, 0 < C_dw ∧
      ∀ (q M₁ M₂ : ℕ) [NeZero q] [NeZero M₁] [NeZero M₂],
        q ∣ M₁ → Nat.Coprime q M₂ →
        ∀ (b₁ b₂ : ℤ) (N : ℝ), 0 < N →
        ∀ (N_cut : ℕ), 3 * N ≤ (N_cut : ℝ) →
          ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁),
              SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
                SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
              ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
                SwitchSqrt.bumpC ((n₂ : ℝ) / N) *
                  SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))‖ ≤
            C_dw * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) *
              (Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
                 Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
               (N / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
                 Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
               (N / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) *
                 Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) +
               (N / ((q * M₂ : ℕ) : ℝ)) * (N / (M₁ : ℝ)) *
                 (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ)) := by
  obtain ⟨C_w, hCw, hweil⟩ := weil_bump_bound
  obtain ⟨C_wl, hCwl, hweil_lin⟩ := weil_bump_bound_linear
  obtain ⟨C₁, hC₁, htail⟩ := tsum_bumpHat_scaled_le
  obtain ⟨c₀, hc₀_1, hc₀_le, hc₀_eq⟩ := SwitchSqrt.bumpHat_zero_real
  refine ⟨max (2 * C_w) (C₁ * C_wl), by positivity, ?_⟩
  intro q M₁ M₂ _ _ _ hqM₁ hcop b₁ b₂ N hN N_cut hNcut
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hM₁1 : 1 ≤ M₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M₁)
  have hM₂1 : 1 ≤ M₂ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M₂)
  have hqM₂1 : 1 ≤ q * M₂ := Nat.mul_pos hq1 hM₂1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hM₁pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁1
  obtain ⟨u₁, hu₁⟩ := hqM₁
  set inv_M₂_q : ℕ := ((M₂ : ZMod q)⁻¹).val
  set inv_q_M₂ : ℕ := ((q : ZMod M₂)⁻¹).val
  set S₁ := (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M₁)
  obtain ⟨hsm_bh, htsum_bh⟩ := htail (q * M₂) hqM₂1 N hN
  have hK₂_bd : ∀ k₂ : ℤ, ‖kloostermanSum M₂ (k₂ * (inv_q_M₂ : ℤ)) b₂‖ ≤
      (M₂.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) := fun k₂ => by
    refine (norm_kloostermanSum_le M₂ (k₂ * (inv_q_M₂ : ℤ)) b₂).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hM₂1)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))

  have hinner_eq : ∀ n₁ ∈ S₁,
      SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
        SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
      (∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
        SwitchSqrt.bumpC ((n₂ : ℝ) / N) *
          SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))) =
      ((N / ((q * M₂ : ℕ) : ℝ) : ℝ) : ℂ) *
        ∑' k₂ : ℤ,
          (SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
            SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
            SwitchSqrt.eC (((n₁ : ℝ) * (inv_M₂_q : ℝ) * (k₂ : ℝ)) / (q : ℝ))) *
          (SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ)) *
            kloostermanSum M₂ (k₂ * (inv_q_M₂ : ℤ)) b₂) := by
    intro n₁ _
    rw [inverse_completion_bump_exact q M₂ hcop (n₁ : ℤ) b₂ N hN N_cut hNcut]
    rw [← mul_assoc, mul_comm _ (((N / ((q * M₂ : ℕ) : ℝ) : ℝ) : ℂ)), mul_assoc, ← tsum_mul_left]
    apply congrArg (((N / ((q * M₂ : ℕ) : ℝ) : ℝ) : ℂ) * ·)
    apply tsum_congr; intro k₂
    simp only [Int.cast_natCast]; ring
  have hsm_term : ∀ n₁ ∈ S₁, Summable (fun k₂ : ℤ =>
      (SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
        SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
        SwitchSqrt.eC (((n₁ : ℝ) * (inv_M₂_q : ℝ) * (k₂ : ℝ)) / (q : ℝ))) *
      (SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ)) *
        kloostermanSum M₂ (k₂ * (inv_q_M₂ : ℤ)) b₂)) := fun n₁ _ => by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k₂ => ?_)
      (hsm_bh.mul_right ((M₂.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ))))
    rw [norm_mul, norm_mul, norm_mul, norm_mul, SwitchSqrt.norm_eC, SwitchSqrt.norm_eC, mul_one, mul_one]
    have hbf : ‖SwitchSqrt.bumpC ((n₁ : ℝ) / N)‖ ≤ 1 := by
      dsimp only [SwitchSqrt.bumpC]
      rw [Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
      exact SwitchSqrt.bumpFun_le_one _
    calc ‖SwitchSqrt.bumpC ((n₁ : ℝ) / N)‖ *
          (‖SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ))‖ * ‖kloostermanSum M₂ (k₂ * (inv_q_M₂ : ℤ)) b₂‖)
        ≤ 1 * (‖SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ))‖ *
            ((M₂.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)))) :=
          mul_le_mul hbf (mul_le_mul_of_nonneg_left (hK₂_bd k₂) (norm_nonneg _)) (by positivity) zero_le_one
      _ = ‖SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ))‖ *
            ((M₂.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ))) := one_mul _
  set G : ℤ → ℂ := fun k₂ =>
    SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ)) *
      kloostermanSum M₂ (k₂ * (inv_q_M₂ : ℤ)) b₂ *
      ∑ n₁ ∈ S₁,
        SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
          SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
          SwitchSqrt.eC (((n₁ : ℝ) * (inv_M₂_q : ℝ) * (k₂ : ℝ)) / (q : ℝ))
  have htsum_rew :
      (∑ n₁ ∈ S₁,
          SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
            SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
          ∑ n₂ ∈ (Finset.Icc 1 N_cut).filter (fun n₂ : ℕ => Nat.Coprime n₂ M₂ ∧ (q : ℤ) ∣ ((n₂ : ℤ) - (n₁ : ℤ))),
            SwitchSqrt.bumpC ((n₂ : ℝ) / N) *
              SwitchSqrt.eC (((b₂ : ℝ) * ((((n₂ : ZMod M₂)⁻¹).val : ℕ) : ℝ)) / (M₂ : ℝ))) =
      ((N / ((q * M₂ : ℕ) : ℝ) : ℝ) : ℂ) * ∑' k₂ : ℤ, G k₂ := by
    rw [Finset.sum_congr rfl hinner_eq, ← Finset.mul_sum]
    apply congrArg (((N / ((q * M₂ : ℕ) : ℝ) : ℝ) : ℂ) * ·)
    rw [← Summable.tsum_finsetSum hsm_term]
    apply tsum_congr; intro k₂
    dsimp only [G]; rw [← Finset.sum_mul, mul_comm]
  rw [htsum_rew]

  have hn1_lin : ∀ k₂ : ℤ,
      ‖∑ n₁ ∈ S₁,
          SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
            SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
            SwitchSqrt.eC (((n₁ : ℝ) * (inv_M₂_q : ℝ) * (k₂ : ℝ)) / (q : ℝ))‖ ≤
      C_wl * (M₁.divisors.card : ℝ) * (N / (M₁ : ℝ) + 1) *
        Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) := by
    intro k₂
    have heq_sum :
        (∑ n₁ ∈ S₁,
          SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
            SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
            SwitchSqrt.eC (((n₁ : ℝ) * (inv_M₂_q : ℝ) * (k₂ : ℝ)) / (q : ℝ))) =
        ∑ n₁ ∈ S₁,
          SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
            SwitchSqrt.eC ((((k₂ * (inv_M₂_q : ℤ) * (u₁ : ℤ) : ℤ) : ℝ) * (n₁ : ℝ) +
              (b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) := by
      apply Finset.sum_congr rfl; intro n₁ _
      rw [mul_assoc, ← SwitchSqrt.eC_add]
      apply congrArg (SwitchSqrt.bumpC ((n₁ : ℝ) / N) * ·)
      apply congrArg SwitchSqrt.eC
      have hM₁_eq : (M₁ : ℝ) = (q : ℝ) * (u₁ : ℝ) := by exact_mod_cast hu₁
      have hu₁_pos : 0 < u₁ := by
        by_contra h0; push Not at h0; have : u₁ = 0 := by omega
        rw [this, mul_zero] at hu₁; omega
      have hu₁_ne : (u₁ : ℝ) ≠ 0 := by positivity
      rw [hM₁_eq]; push_cast; field_simp [hqpos.ne', hu₁_ne]; ring
    rw [heq_sum]
    exact hweil_lin M₁ (k₂ * (inv_M₂_q : ℤ) * (u₁ : ℤ)) b₁ N hN N_cut hNcut
  have hsm_G : Summable (fun k₂ : ℤ => ‖G k₂‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k₂ => ?_)
      (hsm_bh.mul_right (((M₂.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ))) *
        (C_wl * (M₁.divisors.card : ℝ) * (N / (M₁ : ℝ) + 1) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)))))
    dsimp only [G]
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hK₂_bd k₂) (hn1_lin k₂) (norm_nonneg _) (by positivity))
      (norm_nonneg _)
  have hsplit : (∑' k₂ : ℤ, G k₂) = G 0 + ∑' k₂ : ℤ, if k₂ = 0 then (0 : ℂ) else G k₂ := by
    have heq : G = fun k₂ => (if k₂ = 0 then G 0 else 0) + (if k₂ = 0 then 0 else G k₂) := by
      ext k₂; by_cases hk : k₂ = 0 <;> simp [hk]
    conv_lhs => rw [heq]
    rw [Summable.tsum_add]
    · simp
    · exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp [show k ≠ 0 by simpa using hk])
    · exact Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by split_ifs <;> simp) hsm_G)
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

  have h0_bd : (N / ((q * M₂ : ℕ) : ℝ)) * ‖G 0‖ ≤
      (2 * C_w) * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) *
        ((N / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) *
           Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) +
         (N / ((q * M₂ : ℕ) : ℝ)) * (N / (M₁ : ℝ)) *
           (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ)) := by
    dsimp only [G]
    simp only [Int.cast_zero, zero_mul, mul_zero, zero_div]
    rw [norm_mul, norm_mul, hc₀_eq, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hc₀_1])]
    have hram : ‖kloostermanSum M₂ 0 b₂‖ ≤ (M₂.divisors.card : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ) := by
      have heq_ram : kloostermanSum M₂ 0 b₂ =
          ∑ x : (ZMod M₂)ˣ, SwitchSqrt.eC (((b₂ : ℝ) * ((x : ZMod M₂).val : ℝ)) / (M₂ : ℝ)) := by
        unfold kloostermanSum
        refine Fintype.sum_equiv (Equiv.inv (ZMod M₂)ˣ) _ _ fun x => by simp
      rw [heq_ram]; exact SwitchSqrt.norm_ramanujan_sum_le M₂ b₂
    have hn1_0 : ‖∑ n₁ ∈ S₁, SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
          SwitchSqrt.eC (((b₁ : ℝ) * ((((n₁ : ZMod M₁)⁻¹).val : ℕ) : ℝ)) / (M₁ : ℝ)) *
          SwitchSqrt.eC 0‖ ≤
        C_w * (M₁.divisors.card : ℝ) *
          ((N / (M₁ : ℝ)) * (Nat.gcd b₁.natAbs M₁ : ℝ) +
            Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ))) := by
      simp only [SwitchSqrt.eC_zero, mul_one]
      exact hweil M₁ b₁ N hN N_cut hNcut
    have hprod := mul_le_mul (mul_le_mul hc₀_le hram (norm_nonneg _) (by norm_num)) hn1_0 (norm_nonneg _) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ N / ((q * M₂ : ℕ) : ℝ) by positivity)
    refine hm.trans_eq ?_; ring

  have hnz_bd : (N / ((q * M₂ : ℕ) : ℝ)) * ‖∑' k₂ : ℤ, if k₂ = 0 then (0 : ℂ) else G k₂‖ ≤
      (C₁ * C_wl) * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) *
        (Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
           Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
         (N / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
           Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ))) := by
    have hsm_nz : Summable (fun k₂ : ℤ => ‖if k₂ = 0 then (0 : ℂ) else G k₂‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by split_ifs <;> simp) hsm_G
    have hsm_bh_nz : Summable (fun k₂ : ℤ => if k₂ = 0 then (0 : ℝ) else
        ‖SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ))‖) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hsm_bh
    set B_nz : ℝ := ((M₂.divisors.card : ℝ) * Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ))) *
      (C_wl * (M₁.divisors.card : ℝ) * (N / (M₁ : ℝ) + 1) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)))
    have hBnz_nn : 0 ≤ B_nz := by positivity
    have h1 := norm_tsum_le_tsum_norm hsm_nz
    have h2 : (∑' k₂ : ℤ, ‖if k₂ = 0 then (0 : ℂ) else G k₂‖) ≤
        B_nz * (∑' k₂ : ℤ, if k₂ = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ))‖) := by
      rw [← tsum_mul_left]
      refine hsm_nz.tsum_le_tsum (fun k₂ => ?_) (hsm_bh_nz.mul_left B_nz)
      split_ifs
      · simp
      · dsimp only [G, B_nz]
        rw [norm_mul, norm_mul, mul_assoc, mul_comm (‖SwitchSqrt.bumpHat _‖)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hK₂_bd k₂) (hn1_lin k₂) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    have hm := mul_le_mul_of_nonneg_left (h1.trans h2) (show (0 : ℝ) ≤ N / ((q * M₂ : ℕ) : ℝ) by positivity)
    calc (N / ((q * M₂ : ℕ) : ℝ)) * ‖∑' k₂ : ℤ, if k₂ = 0 then (0 : ℂ) else G k₂‖
        ≤ B_nz * ((N / ((q * M₂ : ℕ) : ℝ)) *
            ∑' k₂ : ℤ, if k₂ = 0 then (0 : ℝ) else ‖SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ))‖) := by
          linarith only [hm, show (N / ((q * M₂ : ℕ) : ℝ)) * (B_nz * ∑' k₂ : ℤ, if k₂ = 0 then (0 : ℝ) else
            ‖SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ))‖) =
            B_nz * ((N / ((q * M₂ : ℕ) : ℝ)) * ∑' k₂ : ℤ, if k₂ = 0 then (0 : ℝ) else
              ‖SwitchSqrt.bumpHat ((k₂ : ℝ) * N / ((q * M₂ : ℕ) : ℝ))‖) by ring]
      _ ≤ B_nz * C₁ := mul_le_mul_of_nonneg_left htsum_bh hBnz_nn
      _ = (C₁ * C_wl) * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) *
            (Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
               Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
             (N / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
               Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ))) := by dsimp only [B_nz]; ring
  have htri : (N / ((q * M₂ : ℕ) : ℝ)) * ‖G 0 + ∑' k₂ : ℤ, if k₂ = 0 then (0 : ℂ) else G k₂‖ ≤
      (N / ((q * M₂ : ℕ) : ℝ)) * ‖G 0‖ +
      (N / ((q * M₂ : ℕ) : ℝ)) * ‖∑' k₂ : ℤ, if k₂ = 0 then (0 : ℂ) else G k₂‖ := by
    have hna := norm_add_le (G 0) (∑' k₂ : ℤ, if k₂ = 0 then (0 : ℂ) else G k₂)
    have := mul_le_mul_of_nonneg_left hna (show (0 : ℝ) ≤ N / ((q * M₂ : ℕ) : ℝ) by positivity)
    linarith only [this]
  have hm1 : 2 * C_w ≤ max (2 * C_w) (C₁ * C_wl) := le_max_left _ _
  have hm2 : C₁ * C_wl ≤ max (2 * C_w) (C₁ * C_wl) := le_max_right _ _
  have hfac_nn : 0 ≤ (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) := by positivity
  have hA_nn : 0 ≤ Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
        Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) +
      (N / (M₁ : ℝ)) * Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) *
        Real.sqrt ((Nat.gcd b₂.natAbs M₂ : ℝ) * (M₂ : ℝ)) := by positivity
  have hB_nn : 0 ≤ (N / ((q * M₂ : ℕ) : ℝ)) * (Nat.gcd b₂.natAbs M₂ : ℝ) *
        Real.sqrt ((Nat.gcd b₁.natAbs M₁ : ℝ) * (M₁ : ℝ)) +
      (N / ((q * M₂ : ℕ) : ℝ)) * (N / (M₁ : ℝ)) *
        (Nat.gcd b₁.natAbs M₁ : ℝ) * (Nat.gcd b₂.natAbs M₂ : ℝ) := by positivity
  calc (N / ((q * M₂ : ℕ) : ℝ)) * ‖G 0 + ∑' k₂ : ℤ, if k₂ = 0 then (0 : ℂ) else G k₂‖
      ≤ (2 * C_w) * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) * _ +
        (C₁ * C_wl) * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) * _ :=
        htri.trans (add_le_add h0_bd hnz_bd)
    _ ≤ max (2 * C_w) (C₁ * C_wl) * (M₁.divisors.card : ℝ) * (M₂.divisors.card : ℝ) * _ := by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 hfac_nn) hB_nn
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 hfac_nn) hA_nn
        linarith only [h1, h2]



lemma h5PropZhangExp_eC_inv_factor_div {D M n w : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) (hDM : D ∣ M)
    (hcop_n : Nat.Coprime n M) (hcop_w : Nat.Coprime w D) (c : ℤ) :
    SwitchSqrt.eC (((c : ℝ) * ((((n * w : ℕ) : ZMod D)⁻¹).val : ℝ)) / (D : ℝ)) =
    SwitchSqrt.eC (((((c * ((M / D : ℕ) : ℤ) * (((w : ZMod D)⁻¹).val : ℤ) : ℤ) : ℝ)) *
      (((n : ZMod M)⁻¹).val : ℝ)) / (M : ℝ)) := by
  have : NeZero D := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  have hcop_nD : Nat.Coprime n D := hcop_n.coprime_dvd_right hDM
  have hM_eq : M = D * (M / D) := (Nat.mul_div_cancel' hDM).symm
  have hMD_pos : 1 ≤ M / D := by
    by_contra h0; push Not at h0; have hz : M / D = 0 := Nat.lt_one_iff.mp h0
    rw [hz, mul_zero] at hM_eq; omega
  set inv_nw : ℕ := (((n * w : ℕ) : ZMod D)⁻¹).val
  set inv_w : ℕ := ((w : ZMod D)⁻¹).val
  set inv_nM : ℕ := ((n : ZMod M)⁻¹).val
  have hinv_nM_modM : ((n : ZMod M) * (inv_nM : ZMod M)) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime n M).mpr hcop_n)
  have hinv_nM_modD : ((n : ZMod D) * (inv_nM : ZMod D)) = 1 := by
    have h1 := congrArg (ZMod.castHom hDM (ZMod D)) hinv_nM_modM
    simpa [map_mul, map_one] using h1
  have hinv_w_modD : ((w : ZMod D) * (inv_w : ZMod D)) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime w D).mpr hcop_w)
  have hinv_nw_modD : (((n * w : ℕ) : ZMod D) * (inv_nw : ZMod D)) = 1 := by
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime (n * w) D).mpr (hcop_nD.mul_left hcop_w))
  have hprod_one : (((n * w : ℕ) : ZMod D) * ((inv_w * inv_nM : ℕ) : ZMod D)) = 1 := by
    calc (((n * w : ℕ) : ZMod D) * ((inv_w * inv_nM : ℕ) : ZMod D))
        = ((n : ZMod D) * (inv_nM : ZMod D)) * ((w : ZMod D) * (inv_w : ZMod D)) := by push_cast; ring
      _ = 1 * 1 := by rw [hinv_nM_modD, hinv_w_modD]
      _ = 1 := one_mul 1
  have hunit : IsUnit ((n * w : ℕ) : ZMod D) := (ZMod.isUnit_iff_coprime (n * w) D).mpr (hcop_nD.mul_left hcop_w)
  have hcong : (inv_nw : ZMod D) = ((inv_w * inv_nM : ℕ) : ZMod D) :=
    hunit.mul_left_cancel (hinv_nw_modD.trans hprod_one.symm)
  have hdvd : (D : ℤ) ∣ c * (inv_nw : ℤ) - c * (inv_w : ℤ) * (inv_nM : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hfac : c * (inv_nw : ℤ) - c * (inv_w : ℤ) * (inv_nM : ℤ) =
        c * ((inv_nw : ℤ) - ((inv_w * inv_nM : ℕ) : ℤ)) := by push_cast; ring
    rw [hfac, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, hcong, sub_self, mul_zero]
  obtain ⟨k, hk⟩ := hdvd
  refine SwitchSqrt.eC_eq_of_int_sub (k := k) ?_
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hMDpos : (0 : ℝ) < ((M / D : ℕ) : ℝ) := by exact_mod_cast hMD_pos
  have hM_eqR : (M : ℝ) = (D : ℝ) * ((M / D : ℕ) : ℝ) := by exact_mod_cast hM_eq
  have hkR : (c : ℝ) * (inv_nw : ℝ) - (c : ℝ) * (inv_w : ℝ) * (inv_nM : ℝ) = (D : ℝ) * (k : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hk; push_cast at this ⊢; linarith
  have hsimp : (((c * ((M / D : ℕ) : ℤ) * (inv_w : ℤ) : ℤ) : ℝ) * (inv_nM : ℝ)) / (M : ℝ) =
      ((c : ℝ) * (inv_w : ℝ) * (inv_nM : ℝ)) / (D : ℝ) := by
    rw [hM_eqR, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    rw [show (c : ℝ) * ((M / D : ℕ) : ℝ) * (inv_w : ℝ) * (inv_nM : ℝ) =
      ((c : ℝ) * (inv_w : ℝ) * (inv_nM : ℝ)) * ((M / D : ℕ) : ℝ) by ring]
    exact mul_div_mul_right _ _ hMDpos.ne'
  rw [hsimp, ← sub_div, hkR, mul_div_cancel_left₀ _ hDpos.ne']

private lemma eC_inv_scale {D M n : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M) (hDM : D ∣ M)
    (hcop_n : Nat.Coprime n M) (c : ℤ) :
    SwitchSqrt.eC (((c : ℝ) * (((n : ZMod D)⁻¹).val : ℝ)) / (D : ℝ)) =
    SwitchSqrt.eC (((((c * ((M / D : ℕ) : ℤ) : ℤ) : ℝ)) * (((n : ZMod M)⁻¹).val : ℝ)) / (M : ℝ)) := by
  by_cases hD1 : D = 1
  · subst hD1
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    refine SwitchSqrt.eC_eq_of_int_sub (k := -(c * (((n : ZMod M)⁻¹).val : ℤ))) ?_
    have hz1 : (((n : ZMod 1)⁻¹).val : ℝ) = 0 := by
      rw [Subsingleton.elim ((n : ZMod 1)⁻¹) 0, ZMod.val_zero, Nat.cast_zero]
    rw [hz1, Nat.div_one, Nat.cast_one, div_one, mul_zero, zero_sub]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
    rw [show -((c : ℝ) * (M : ℝ) * (((n : ZMod M)⁻¹).val : ℝ) / (M : ℝ)) =
      -(((c : ℝ) * (((n : ZMod M)⁻¹).val : ℝ)) * (M : ℝ) / (M : ℝ)) by ring,
      mul_div_cancel_right₀ _ hMpos.ne']
  · have : Fact (1 < D) := ⟨by omega⟩
    have h1 := h5PropZhangExp_eC_inv_factor_div hD hM hDM hcop_n (Nat.coprime_one_left D) c
    have hval1 : (((1 : ZMod D)⁻¹).val : ℤ) = 1 := by simp [ZMod.val_one]
    simp only [mul_one, Nat.cast_one, hval1, Int.cast_mul] at h1
    simpa only [Int.cast_mul] using h1

lemma h5PropZhangExp_coprime_of_dvd_sub {q n₁ n₂ : ℕ} (hdvd : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)))
    (hcop : Nat.Coprime n₁ q) : Nat.Coprime n₂ q := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set d := Nat.gcd n₂ q
  have hd_dvd_n2 : d ∣ n₂ := Nat.gcd_dvd_left n₂ q
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_right n₂ q
  have hd_dvd_diff : (d : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := (Int.natCast_dvd_natCast.mpr hd_dvd_q).trans hdvd
  have hd_dvd_n1 : d ∣ n₁ := by
    have hadd := dvd_add hd_dvd_diff (Int.natCast_dvd_natCast.mpr hd_dvd_n2)
    exact Int.natCast_dvd_natCast.mp (by simpa only [sub_add_cancel] using hadd)
  have hd_dvd_1 : d ∣ 1 := by
    rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hd_dvd_n1 hd_dvd_q
  exact hne (Nat.dvd_one.mp hd_dvd_1)

lemma h5PropZhangExp_zhang_gcd_mod_u {a_int h h' : ℤ} (ha : a_int ≠ 0) {q r₁ r₁' r₂ r₂' : ℕ}
    (hq : 1 ≤ q) (hr₁ : 1 ≤ r₁) (hr₁' : 1 ≤ r₁')
    (hcop_r2 : Nat.Coprime r₂ (q * r₁)) (hcop_r2' : Nat.Coprime r₂' (q * r₁')) :
    let g₁ := Nat.gcd r₁ r₁'
    let u₁ := r₁ / g₁
    let u₁' := r₁' / g₁
    let M₁ := q * g₁ * u₁ * u₁'
    let inv₁ := ((r₂ : ZMod (q * r₁))⁻¹).val
    let inv₂ := ((r₂' : ZMod (q * r₁'))⁻¹).val
    let b₁ : ℤ := a_int * (h * (u₁' : ℤ) * (inv₁ : ℤ) - h' * (u₁ : ℤ) * (inv₂ : ℤ))
    let g₂ := Nat.gcd r₂ r₂'
    let u₂ := r₂ / g₂
    let u₂' := r₂' / g₂
    let Δ₀ : ℤ := h * ((u₁' * u₂' : ℕ) : ℤ) - h' * ((u₁ * u₂ : ℕ) : ℤ)
    Nat.gcd b₁.natAbs M₁ ≤
      a_int.natAbs * Nat.gcd Δ₀.natAbs q * g₁ * Nat.gcd h.natAbs u₁ * Nat.gcd h'.natAbs u₁' := by
  dsimp only
  have : NeZero (q * r₁) := ⟨(Nat.mul_pos hq hr₁).ne'⟩
  have : NeZero (q * r₁') := ⟨(Nat.mul_pos hq hr₁').ne'⟩
  have : NeZero q := ⟨by omega⟩
  set g₁ := Nat.gcd r₁ r₁'
  set u₁ := r₁ / g₁
  set u₁' := r₁' / g₁
  set M₁ := q * g₁ * u₁ * u₁'
  set inv₁ := ((r₂ : ZMod (q * r₁))⁻¹).val
  set inv₂ := ((r₂' : ZMod (q * r₁'))⁻¹).val
  set X₁ : ℤ := h * (u₁' : ℤ) * (inv₁ : ℤ) - h' * (u₁ : ℤ) * (inv₂ : ℤ)
  set b₁ : ℤ := a_int * X₁
  set g₂ := Nat.gcd r₂ r₂'
  set u₂ := r₂ / g₂
  set u₂' := r₂' / g₂
  set Δ₀ : ℤ := h * ((u₁' * u₂' : ℕ) : ℤ) - h' * ((u₁ * u₂ : ℕ) : ℤ)
  have hg₁_pos : 1 ≤ g₁ := Nat.gcd_pos_of_pos_left r₁' hr₁
  have hcop_u : Nat.Coprime u₁ u₁' := Nat.coprime_div_gcd_div_gcd hg₁_pos
  have hr₁_eq : r₁ = g₁ * u₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')).symm
  have hr₁'_eq : r₁' = g₁ * u₁' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₁')).symm
  have hu₁_dvd : u₁ ∣ q * r₁ := ⟨q * g₁, by rw [hr₁_eq]; ring⟩
  have hu₁'_dvd : u₁' ∣ q * r₁' := ⟨q * g₁, by rw [hr₁'_eq]; ring⟩
  have hinv1_mod : ((r₂ : ZMod (q * r₁)) * (inv₁ : ZMod (q * r₁))) = 1 := by
    rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime r₂ (q * r₁)).mpr hcop_r2)
  have hinv2_mod : ((r₂' : ZMod (q * r₁')) * (inv₂ : ZMod (q * r₁'))) = 1 := by
    rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime r₂' (q * r₁')).mpr hcop_r2')

  have h0 : Nat.gcd b₁.natAbs M₁ ≤ a_int.natAbs * Nat.gcd X₁.natAbs M₁ := by
    dsimp only [b₁]; rw [Int.natAbs_mul]; exact h5PropZhangExp_gcd_mul_left_le (Int.natAbs_pos.mpr ha) X₁.natAbs M₁
  have hsplit : Nat.gcd X₁.natAbs M₁ ≤
      Nat.gcd X₁.natAbs q * Nat.gcd X₁.natAbs g₁ * Nat.gcd X₁.natAbs u₁ * Nat.gcd X₁.natAbs u₁' := by
    dsimp only [M₁]
    have h1 := h5PropZhangExp_gcd_mul_right_le X₁.natAbs (q * g₁ * u₁) u₁'
    have h2 := h5PropZhangExp_gcd_mul_right_le X₁.natAbs (q * g₁) u₁
    have h3 := h5PropZhangExp_gcd_mul_right_le X₁.natAbs q g₁
    exact h1.trans (Nat.mul_le_mul_right _ (h2.trans (Nat.mul_le_mul_right _ h3)))

  have hg1_bd : Nat.gcd X₁.natAbs g₁ ≤ g₁ := Nat.gcd_le_right _ hg₁_pos

  have hu1_bd : Nat.gcd X₁.natAbs u₁ ≤ Nat.gcd h.natAbs u₁ := by
    have hu1_pos : 1 ≤ u₁ := by
      by_contra h0; push Not at h0; have hz : u₁ = 0 := Nat.lt_one_iff.mp h0
      rw [hz, mul_zero] at hr₁_eq; omega
    refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu1_pos) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    set d := Nat.gcd X₁.natAbs u₁
    have hd_u : d ∣ u₁ := Nat.gcd_dvd_right _ _
    have hd_X : (d : ℤ) ∣ X₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hinv1_u : ((r₂ : ZMod u₁) * (inv₁ : ZMod u₁)) = 1 := by
      have := congrArg (ZMod.castHom hu₁_dvd (ZMod u₁)) hinv1_mod
      simpa [map_mul, map_one] using this
    have hX_mod : (r₂ : ZMod u₁) * (X₁ : ZMod u₁) = (h : ZMod u₁) * (u₁' : ZMod u₁) := by
      dsimp only [X₁]; push_cast
      rw [ZMod.natCast_self, mul_zero, zero_mul, sub_zero]
      calc (r₂ : ZMod u₁) * ((h : ZMod u₁) * (u₁' : ZMod u₁) * (inv₁ : ZMod u₁))
          = (h : ZMod u₁) * (u₁' : ZMod u₁) * ((r₂ : ZMod u₁) * (inv₁ : ZMod u₁)) := by ring
        _ = (h : ZMod u₁) * (u₁' : ZMod u₁) * 1 := by rw [hinv1_u]
        _ = (h : ZMod u₁) * (u₁' : ZMod u₁) := mul_one _
    have hd_hu' : (d : ℤ) ∣ h * (u₁' : ℤ) := by
      have hu_dvd : (u₁ : ℤ) ∣ (r₂ : ℤ) * X₁ - h * (u₁' : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hX_mod, sub_self]
      have hd_sub := (Int.natCast_dvd_natCast.mpr hd_u).trans hu_dvd
      have hd_rX : (d : ℤ) ∣ (r₂ : ℤ) * X₁ := dvd_mul_of_dvd_right hd_X _
      have := dvd_sub hd_rX hd_sub
      simpa only [sub_sub_cancel] using this
    have hd_nat : d ∣ h.natAbs * u₁' := by
      have := Int.natCast_dvd.mp hd_hu'; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact (hcop_u.coprime_dvd_left hd_u).dvd_of_dvd_mul_right hd_nat

  have hu1'_bd : Nat.gcd X₁.natAbs u₁' ≤ Nat.gcd h'.natAbs u₁' := by
    have hu1'_pos : 1 ≤ u₁' := by
      by_contra h0; push Not at h0; have hz : u₁' = 0 := Nat.lt_one_iff.mp h0
      rw [hz, mul_zero] at hr₁'_eq; omega
    refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu1'_pos) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    set d := Nat.gcd X₁.natAbs u₁'
    have hd_u : d ∣ u₁' := Nat.gcd_dvd_right _ _
    have hd_X : (d : ℤ) ∣ X₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hinv2_u : ((r₂' : ZMod u₁') * (inv₂ : ZMod u₁')) = 1 := by
      have := congrArg (ZMod.castHom hu₁'_dvd (ZMod u₁')) hinv2_mod
      simpa [map_mul, map_one] using this
    have hX_mod : (r₂' : ZMod u₁') * (X₁ : ZMod u₁') = -((h' : ZMod u₁') * (u₁ : ZMod u₁')) := by
      dsimp only [X₁]; push_cast
      rw [ZMod.natCast_self, mul_zero, zero_mul, zero_sub]
      calc (r₂' : ZMod u₁') * -((h' : ZMod u₁') * (u₁ : ZMod u₁') * (inv₂ : ZMod u₁'))
          = -((h' : ZMod u₁') * (u₁ : ZMod u₁') * ((r₂' : ZMod u₁') * (inv₂ : ZMod u₁'))) := by ring
        _ = -((h' : ZMod u₁') * (u₁ : ZMod u₁') * 1) := by rw [hinv2_u]
        _ = -((h' : ZMod u₁') * (u₁ : ZMod u₁')) := by ring
    have hd_hu : (d : ℤ) ∣ -(h' * (u₁ : ℤ)) := by
      have hu_dvd : (u₁' : ℤ) ∣ (r₂' : ℤ) * X₁ - (-(h' * (u₁ : ℤ))) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hX_mod, sub_self]
      have hd_sub := (Int.natCast_dvd_natCast.mpr hd_u).trans hu_dvd
      have hd_rX : (d : ℤ) ∣ (r₂' : ℤ) * X₁ := dvd_mul_of_dvd_right hd_X _
      have := dvd_sub hd_rX hd_sub
      simpa only [sub_sub_cancel] using this
    have hd_nat : d ∣ h'.natAbs * u₁ := by
      have := Int.natCast_dvd.mp (dvd_neg.mp hd_hu); simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact (hcop_u.symm.coprime_dvd_left hd_u).dvd_of_dvd_mul_right hd_nat

  have hq_bd : Nat.gcd X₁.natAbs q ≤ Nat.gcd Δ₀.natAbs q := by
    refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hq) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    set d := Nat.gcd X₁.natAbs q
    have hd_q : d ∣ q := Nat.gcd_dvd_right _ _
    have hd_X : (d : ℤ) ∣ X₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hinv1_q : ((r₂ : ZMod q) * (inv₁ : ZMod q)) = 1 := by
      have := congrArg (ZMod.castHom (dvd_mul_right q r₁) (ZMod q)) hinv1_mod
      simpa [map_mul, map_one] using this
    have hinv2_q : ((r₂' : ZMod q) * (inv₂ : ZMod q)) = 1 := by
      have := congrArg (ZMod.castHom (dvd_mul_right q r₁') (ZMod q)) hinv2_mod
      simpa [map_mul, map_one] using this
    have hr2_eq : r₂ = g₂ * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ r₂')).symm
    have hr2'_eq : r₂' = g₂ * u₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r₂ r₂')).symm
    have hX_mod : ((r₂ * r₂' : ℕ) : ZMod q) * (X₁ : ZMod q) = (g₂ : ZMod q) * (Δ₀ : ZMod q) := by
      dsimp only [X₁, Δ₀]; push_cast
      have h1 : (r₂ : ZMod q) * (r₂' : ZMod q) * ((h : ZMod q) * (u₁' : ZMod q) * (inv₁ : ZMod q)) =
          (h : ZMod q) * (u₁' : ZMod q) * (r₂' : ZMod q) := by
        calc (r₂ : ZMod q) * (r₂' : ZMod q) * ((h : ZMod q) * (u₁' : ZMod q) * (inv₁ : ZMod q))
            = (h : ZMod q) * (u₁' : ZMod q) * (r₂' : ZMod q) * ((r₂ : ZMod q) * (inv₁ : ZMod q)) := by ring
          _ = (h : ZMod q) * (u₁' : ZMod q) * (r₂' : ZMod q) := by rw [hinv1_q, mul_one]
      have h2 : (r₂ : ZMod q) * (r₂' : ZMod q) * ((h' : ZMod q) * (u₁ : ZMod q) * (inv₂ : ZMod q)) =
          (h' : ZMod q) * (u₁ : ZMod q) * (r₂ : ZMod q) := by
        calc (r₂ : ZMod q) * (r₂' : ZMod q) * ((h' : ZMod q) * (u₁ : ZMod q) * (inv₂ : ZMod q))
            = (h' : ZMod q) * (u₁ : ZMod q) * (r₂ : ZMod q) * ((r₂' : ZMod q) * (inv₂ : ZMod q)) := by ring
          _ = (h' : ZMod q) * (u₁ : ZMod q) * (r₂ : ZMod q) := by rw [hinv2_q, mul_one]
      rw [mul_sub, h1, h2]
      have h3 : (r₂' : ZMod q) = (g₂ : ZMod q) * (u₂' : ZMod q) := by
        rw [hr2'_eq, Nat.cast_mul]
      have h4 : (r₂ : ZMod q) = (g₂ : ZMod q) * (u₂ : ZMod q) := by
        rw [hr2_eq, Nat.cast_mul]
      rw [h3, h4]; ring
    have hd_g2Δ : (d : ℤ) ∣ (g₂ : ℤ) * Δ₀ := by
      have hq_dvd : (q : ℤ) ∣ ((r₂ * r₂' : ℕ) : ℤ) * X₁ - (g₂ : ℤ) * Δ₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [← Nat.cast_mul, hX_mod, sub_self]
      have hd_sub := (Int.natCast_dvd_natCast.mpr hd_q).trans hq_dvd
      have hd_rX : (d : ℤ) ∣ ((r₂ * r₂' : ℕ) : ℤ) * X₁ := dvd_mul_of_dvd_right hd_X _
      have := dvd_sub hd_rX hd_sub
      simpa only [sub_sub_cancel] using this
    have hcop_g2q : Nat.Coprime g₂ q :=
      (hcop_r2.coprime_dvd_right (dvd_mul_right q r₁)).coprime_dvd_left (Nat.gcd_dvd_left r₂ r₂')
    have hd_nat : d ∣ g₂ * Δ₀.natAbs := by
      have := Int.natCast_dvd.mp hd_g2Δ; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact (hcop_g2q.symm.coprime_dvd_left hd_q).dvd_of_dvd_mul_left hd_nat

  have hprod_le : Nat.gcd X₁.natAbs M₁ ≤ Nat.gcd Δ₀.natAbs q * g₁ * Nat.gcd h.natAbs u₁ * Nat.gcd h'.natAbs u₁' :=
    hsplit.trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq_bd hg1_bd) hu1_bd) hu1'_bd)
  calc Nat.gcd b₁.natAbs M₁
      ≤ a_int.natAbs * Nat.gcd X₁.natAbs M₁ := h0
    _ ≤ a_int.natAbs * (Nat.gcd Δ₀.natAbs q * g₁ * Nat.gcd h.natAbs u₁ * Nat.gcd h'.natAbs u₁') :=
        Nat.mul_le_mul_left _ hprod_le
    _ = a_int.natAbs * Nat.gcd Δ₀.natAbs q * g₁ * Nat.gcd h.natAbs u₁ * Nat.gcd h'.natAbs u₁' := by ring

lemma h5PropZhangExp_zhang_gcd_b2_le {a_int h h' : ℤ} (ha : a_int ≠ 0) {q r₁ r₁' r₂ r₂' : ℕ}
    (hr₂ : 1 ≤ r₂) (hr₂' : 1 ≤ r₂')
    (hcop_1 : Nat.Coprime (q * r₁) r₂) (hcop_2 : Nat.Coprime (q * r₁') r₂') :
    let g₂ := Nat.gcd r₂ r₂'
    let u₂ := r₂ / g₂
    let u₂' := r₂' / g₂
    let M₂ := g₂ * u₂ * u₂'
    let inv₁ := (((q * r₁ : ℕ) : ZMod r₂)⁻¹).val
    let inv₂ := (((q * r₁' : ℕ) : ZMod r₂')⁻¹).val
    let b₂ : ℤ := a_int * (h * (u₂' : ℤ) * (inv₁ : ℤ) - h' * (u₂ : ℤ) * (inv₂ : ℤ))
    Nat.gcd b₂.natAbs M₂ ≤ a_int.natAbs * g₂ * Nat.gcd h.natAbs u₂ * Nat.gcd h'.natAbs u₂' := by
  dsimp only
  have : NeZero r₂ := ⟨by omega⟩
  have : NeZero r₂' := ⟨by omega⟩
  set g₂ := Nat.gcd r₂ r₂'
  set u₂ := r₂ / g₂
  set u₂' := r₂' / g₂
  set M₂ := g₂ * u₂ * u₂'
  set inv₁ := (((q * r₁ : ℕ) : ZMod r₂)⁻¹).val
  set inv₂ := (((q * r₁' : ℕ) : ZMod r₂')⁻¹).val
  set X₂ : ℤ := h * (u₂' : ℤ) * (inv₁ : ℤ) - h' * (u₂ : ℤ) * (inv₂ : ℤ)
  set b₂ : ℤ := a_int * X₂
  have hg₂_pos : 1 ≤ g₂ := Nat.gcd_pos_of_pos_left r₂' hr₂
  have hcop_u : Nat.Coprime u₂ u₂' := Nat.coprime_div_gcd_div_gcd hg₂_pos
  have hr₂_eq : r₂ = g₂ * u₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r₂ r₂')).symm
  have hr₂'_eq : r₂' = g₂ * u₂' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r₂ r₂')).symm
  have hu₂_dvd : u₂ ∣ r₂ := ⟨g₂, by rw [hr₂_eq]; ring⟩
  have hu₂'_dvd : u₂' ∣ r₂' := ⟨g₂, by rw [hr₂'_eq]; ring⟩
  have hinv1_mod : (((q * r₁ : ℕ) : ZMod r₂) * (inv₁ : ZMod r₂)) = 1 := by
    rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime (q * r₁) r₂).mpr hcop_1)
  have hinv2_mod : (((q * r₁' : ℕ) : ZMod r₂') * (inv₂ : ZMod r₂')) = 1 := by
    rw [ZMod.natCast_zmod_val]; exact ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime (q * r₁') r₂').mpr hcop_2)
  have h0 : Nat.gcd b₂.natAbs M₂ ≤ a_int.natAbs * Nat.gcd X₂.natAbs M₂ := by
    dsimp only [b₂]; rw [Int.natAbs_mul]; exact h5PropZhangExp_gcd_mul_left_le (Int.natAbs_pos.mpr ha) X₂.natAbs M₂
  have hsplit : Nat.gcd X₂.natAbs M₂ ≤
      Nat.gcd X₂.natAbs g₂ * Nat.gcd X₂.natAbs u₂ * Nat.gcd X₂.natAbs u₂' := by
    dsimp only [M₂]
    exact (h5PropZhangExp_gcd_mul_right_le X₂.natAbs (g₂ * u₂) u₂').trans
      (Nat.mul_le_mul_right _ (h5PropZhangExp_gcd_mul_right_le X₂.natAbs g₂ u₂))
  have hg2_bd : Nat.gcd X₂.natAbs g₂ ≤ g₂ := Nat.gcd_le_right _ hg₂_pos
  have hu2_bd : Nat.gcd X₂.natAbs u₂ ≤ Nat.gcd h.natAbs u₂ := by
    have hu2_pos : 1 ≤ u₂ := by
      by_contra h0; push Not at h0; have hz : u₂ = 0 := Nat.lt_one_iff.mp h0
      rw [hz, mul_zero] at hr₂_eq; omega
    refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu2_pos) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    set d := Nat.gcd X₂.natAbs u₂
    have hd_u : d ∣ u₂ := Nat.gcd_dvd_right _ _
    have hd_X : (d : ℤ) ∣ X₂ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hinv1_u : (((q * r₁ : ℕ) : ZMod u₂) * (inv₁ : ZMod u₂)) = 1 := by
      have := congrArg (ZMod.castHom hu₂_dvd (ZMod u₂)) hinv1_mod
      simpa [map_mul, map_one] using this
    have hX_mod : ((q * r₁ : ℕ) : ZMod u₂) * (X₂ : ZMod u₂) = (h : ZMod u₂) * (u₂' : ZMod u₂) := by
      dsimp only [X₂]; push_cast
      rw [ZMod.natCast_self, mul_zero, zero_mul, sub_zero]
      calc ((q : ZMod u₂) * (r₁ : ZMod u₂)) * ((h : ZMod u₂) * (u₂' : ZMod u₂) * (inv₁ : ZMod u₂))
          = (h : ZMod u₂) * (u₂' : ZMod u₂) * (((q * r₁ : ℕ) : ZMod u₂) * (inv₁ : ZMod u₂)) := by push_cast; ring
        _ = (h : ZMod u₂) * (u₂' : ZMod u₂) * 1 := by rw [hinv1_u]
        _ = (h : ZMod u₂) * (u₂' : ZMod u₂) := mul_one _
    have hd_hu' : (d : ℤ) ∣ h * (u₂' : ℤ) := by
      have hu_dvd : (u₂ : ℤ) ∣ ((q * r₁ : ℕ) : ℤ) * X₂ - h * (u₂' : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [← Nat.cast_mul, hX_mod, sub_self]
      have hd_sub := (Int.natCast_dvd_natCast.mpr hd_u).trans hu_dvd
      have hd_rX : (d : ℤ) ∣ ((q * r₁ : ℕ) : ℤ) * X₂ := dvd_mul_of_dvd_right hd_X _
      have := dvd_sub hd_rX hd_sub
      simpa only [sub_sub_cancel] using this
    have hd_nat : d ∣ h.natAbs * u₂' := by
      have := Int.natCast_dvd.mp hd_hu'; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact (hcop_u.coprime_dvd_left hd_u).dvd_of_dvd_mul_right hd_nat
  have hu2'_bd : Nat.gcd X₂.natAbs u₂' ≤ Nat.gcd h'.natAbs u₂' := by
    have hu2'_pos : 1 ≤ u₂' := by
      by_contra h0; push Not at h0; have hz : u₂' = 0 := Nat.lt_one_iff.mp h0
      rw [hz, mul_zero] at hr₂'_eq; omega
    refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu2'_pos) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    set d := Nat.gcd X₂.natAbs u₂'
    have hd_u : d ∣ u₂' := Nat.gcd_dvd_right _ _
    have hd_X : (d : ℤ) ∣ X₂ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hinv2_u : (((q * r₁' : ℕ) : ZMod u₂') * (inv₂ : ZMod u₂')) = 1 := by
      have := congrArg (ZMod.castHom hu₂'_dvd (ZMod u₂')) hinv2_mod
      simpa [map_mul, map_one] using this
    have hX_mod : ((q * r₁' : ℕ) : ZMod u₂') * (X₂ : ZMod u₂') = -((h' : ZMod u₂') * (u₂ : ZMod u₂')) := by
      dsimp only [X₂]; push_cast
      rw [ZMod.natCast_self, mul_zero, zero_mul, zero_sub]
      calc ((q : ZMod u₂') * (r₁' : ZMod u₂')) * -((h' : ZMod u₂') * (u₂ : ZMod u₂') * (inv₂ : ZMod u₂'))
          = -((h' : ZMod u₂') * (u₂ : ZMod u₂') * (((q * r₁' : ℕ) : ZMod u₂') * (inv₂ : ZMod u₂'))) := by
              push_cast; ring
        _ = -((h' : ZMod u₂') * (u₂ : ZMod u₂') * 1) := by rw [hinv2_u]
        _ = -((h' : ZMod u₂') * (u₂ : ZMod u₂')) := by ring
    have hd_hu : (d : ℤ) ∣ -(h' * (u₂ : ℤ)) := by
      have hu_dvd : (u₂' : ℤ) ∣ ((q * r₁' : ℕ) : ℤ) * X₂ - (-(h' * (u₂ : ℤ))) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [← Nat.cast_mul, hX_mod, sub_self]
      have hd_sub := (Int.natCast_dvd_natCast.mpr hd_u).trans hu_dvd
      have hd_rX : (d : ℤ) ∣ ((q * r₁' : ℕ) : ℤ) * X₂ := dvd_mul_of_dvd_right hd_X _
      have := dvd_sub hd_rX hd_sub
      simpa only [sub_sub_cancel] using this
    have hd_nat : d ∣ h'.natAbs * u₂ := by
      have := Int.natCast_dvd.mp (dvd_neg.mp hd_hu); simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
    exact (hcop_u.symm.coprime_dvd_left hd_u).dvd_of_dvd_mul_right hd_nat
  calc Nat.gcd b₂.natAbs M₂
      ≤ a_int.natAbs * Nat.gcd X₂.natAbs M₂ := h0
    _ ≤ a_int.natAbs * (g₂ * Nat.gcd h.natAbs u₂ * Nat.gcd h'.natAbs u₂') :=
        Nat.mul_le_mul_left _ (hsplit.trans (Nat.mul_le_mul (Nat.mul_le_mul hg2_bd hu2_bd) hu2'_bd))
    _ = a_int.natAbs * g₂ * Nat.gcd h.natAbs u₂ * Nat.gcd h'.natAbs u₂' := by ring



lemma h5PropZhangExp_zhang_exp2_inner_sq_bound
    {a : ℤ} (ha : a ≠ 0) {Q R M N C_w T_div : ℝ} {H₁ : ℕ}
    (hCw : 0 < C_w)
    (hweil : ∀ (L : ℕ) [NeZero L] (b : ℤ) (N0 : ℝ), 0 < N0 → ∀ (N_cut : ℕ), 3 * N0 ≤ (N_cut : ℝ) →
      ‖∑ n ∈ (Finset.Icc 1 N_cut).filter (fun n : ℕ => Nat.Coprime n L),
          SwitchSqrt.bumpC ((n : ℝ) / N0) *
            SwitchSqrt.eC (((b : ℝ) * ((((n : ZMod L)⁻¹).val : ℕ) : ℝ)) / (L : ℝ))‖ ≤
        C_w * (L.divisors.card : ℝ) *
          ((N0 / (L : ℝ)) * (Nat.gcd b.natAbs L : ℝ) + Real.sqrt ((Nat.gcd b.natAbs L : ℝ) * (L : ℝ))))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hN : 1 ≤ N) (hH₁ : 1 ≤ H₁) (hT1 : 1 ≤ T_div)
    (hT : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ max (20 * Q * R ^ 2) (4 * (H₁ : ℝ) * R) → (m.divisors.card : ℝ) ≤ T_div)
    {lam : ℕ → ℕ → ℂ} (hlam : ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) :
    let Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
    let Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
    let Hset := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
    ∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N,
      ‖∑ r₁ ∈ Rset, ∑ h ∈ Hset,
        if Nat.Coprime n₁ (q * r₁) then
          (lam q r₁ / ((q * r₁ : ℕ) : ℂ)) * SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
            SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
        else 0‖ ^ 2 ≤
      1280 * N * (H₁ : ℝ) * T_div ^ 2 / (Q * R) +
      5120 * C_w * (a.natAbs : ℝ) * T_div ^ 4 * N * (H₁ : ℝ) ^ 2 / (Q ^ 2 * R) +
      6400 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 4 * Real.sqrt Q * R * (H₁ : ℝ) ^ 2 / Q := by
  dsimp only
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have hH₁_pos : (0 : ℝ) < (H₁ : ℝ) := by exact_mod_cast hH₁
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  set Qset := (Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs ∧ Q / 2 < (q : ℝ))
  set Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  set Hset := (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0
  set N_cut : ℕ := ⌊3 * N⌋₊ + 1
  have hNcut_ge : 3 * N ≤ (N_cut : ℝ) := by
    dsimp only [N_cut]; push_cast; linarith [Nat.lt_floor_add_one (3 * N)]
  have hNcut_le : (N_cut : ℝ) ≤ 4 * N := by
    dsimp only [N_cut]; push_cast; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * N), hN]
  have hQset_card : (Qset.card : ℝ) ≤ 5 * Q := by
    have h1 : (Qset.card : ℝ) ≤ ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : ((Finset.Icc 1 (⌊3 * Q⌋₊ + 1)).card : ℝ) ≤ 3 * Q + 1 := by
      simp; linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q)]
    linarith only [h1, h2, hQ]
  have hQmax : (⌊3 * Q⌋₊ + 1 : ℝ) ≤ 5 * Q := by
    linarith only [Nat.floor_le (by positivity : (0 : ℝ) ≤ 3 * Q), hQ]

  let coeff (q r₁ : ℕ) (h : ℤ) : ℂ :=
    (lam q r₁ / ((q * r₁ : ℕ) : ℂ)) * SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ))
  let ph (q r₁ n₁ : ℕ) (h : ℤ) : ℂ :=
    SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))
  have hsmooth : ∀ q ∈ Qset,
      (∑ n₁ ∈ dyadicIoc N, ‖∑ r₁ ∈ Rset, ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then coeff q r₁ h * ph q r₁ n₁ h else 0‖ ^ 2) ≤
      (16 / (Q * R) ^ 2) *
        ∑ p ∈ (Rset ×ˢ Hset) ×ˢ (Rset ×ˢ Hset),
          ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1))),
            SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
              SwitchSqrt.eC (((a * (p.1.2 * ((p.2.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ) -
                  p.2.2 * ((p.1.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ)) : ℤ) : ℝ) *
                (((n₁ : ZMod (q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1)))⁻¹).val : ℝ) /
                ((q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1) : ℕ) : ℝ))‖ := by
    intro q hq
    have hq_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hq1 : 1 ≤ q := hq_I.1
    have hq_gt : Q / 2 < (q : ℝ) := (Finset.mem_filter.mp hq).2.2
    have hstep1 :
        (∑ n₁ ∈ dyadicIoc N, ‖∑ r₁ ∈ Rset, ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then coeff q r₁ h * ph q r₁ n₁ h else 0‖ ^ 2) ≤
        ∑ n₁ ∈ Finset.Icc 1 N_cut, SwitchSqrt.bumpFun ((n₁ : ℝ) / N) *
          ‖∑ r₁ ∈ Rset, ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then coeff q r₁ h * ph q r₁ n₁ h else 0‖ ^ 2 := by
      have hsub : dyadicIoc N ⊆ Finset.Icc 1 N_cut := by
        intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
        have hle : n ≤ ⌊3 * N⌋₊ := h2.trans (Nat.floor_mono (by linarith only [hN]))
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine (Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _))
      have hlo : (1 : ℝ) ≤ (n₁ : ℝ) / N := by
        rw [one_le_div hN_pos]
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn₁).1
        linarith [Nat.lt_floor_add_one N]
      have hhi : (n₁ : ℝ) / N ≤ 2 := by
        rw [div_le_iff₀ hN_pos]
        exact (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn₁).2).trans (Nat.floor_le (by positivity))
      rw [SwitchSqrt.bumpFun_eq_one hlo hhi, one_mul]

    have hexp_C :
        ((∑ n₁ ∈ Finset.Icc 1 N_cut, SwitchSqrt.bumpFun ((n₁ : ℝ) / N) *
            ‖∑ r₁ ∈ Rset, ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then coeff q r₁ h * ph q r₁ n₁ h else 0‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ (Rset ×ˢ Hset) ×ˢ (Rset ×ˢ Hset),
          coeff q p.1.1 p.1.2 * starRingEnd ℂ (coeff q p.2.1 p.2.2) *
            ∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * (Nat.gcd p.1.1 p.2.1) *
                (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1))),
              SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
                SwitchSqrt.eC (((a * (p.1.2 * ((p.2.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ) -
                    p.2.2 * ((p.1.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ)) : ℤ) : ℝ) *
                  (((n₁ : ZMod (q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1)))⁻¹).val : ℝ) /
                  ((q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1) : ℕ) : ℝ)) := by
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, Complex.ofReal_pow]
      have hterm : ∀ n₁ ∈ Finset.Icc 1 N_cut,
          ((SwitchSqrt.bumpFun ((n₁ : ℝ) / N) : ℝ) : ℂ) *
            (((‖∑ r₁ ∈ Rset, ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then coeff q r₁ h * ph q r₁ n₁ h else 0‖ : ℝ) : ℂ) ^ 2) =
          ∑ p ∈ (Rset ×ˢ Hset) ×ˢ (Rset ×ˢ Hset),
            if Nat.Coprime n₁ (q * p.1.1) ∧ Nat.Coprime n₁ (q * p.2.1) then
              coeff q p.1.1 p.1.2 * starRingEnd ℂ (coeff q p.2.1 p.2.2) *
                (SwitchSqrt.bumpC ((n₁ : ℝ) / N) * (ph q p.1.1 n₁ p.1.2 * starRingEnd ℂ (ph q p.2.1 n₁ p.2.2)))
            else 0 := by
        intro n₁ _
        have hsq : (((‖∑ r₁ ∈ Rset, ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then coeff q r₁ h * ph q r₁ n₁ h else 0‖ : ℝ) : ℂ) ^ 2) =
            (∑ x ∈ Rset ×ˢ Hset, if Nat.Coprime n₁ (q * x.1) then coeff q x.1 x.2 * ph q x.1 n₁ x.2 else 0) *
            starRingEnd ℂ (∑ y ∈ Rset ×ˢ Hset, if Nat.Coprime n₁ (q * y.1) then coeff q y.1 y.2 * ph q y.1 n₁ y.2 else 0) := by
          rw [← Complex.mul_conj', Finset.sum_product]
        rw [hsq, map_sum, Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_product]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        dsimp only [SwitchSqrt.bumpC]
        by_cases hx : Nat.Coprime n₁ (q * x.1) <;> by_cases hy : Nat.Coprime n₁ (q * y.1)
        · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩, map_mul]; ring
        · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right (fun h => hy h.2), map_zero, mul_zero, mul_zero]
        · rw [ite_eq_right hx, ite_eq_left hy, ite_eq_right (fun h => hx h.1), zero_mul, mul_zero]
        · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right (fun h => hx h.1), zero_mul, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨hr₁, _⟩ := Finset.mem_product.mp hp1
      obtain ⟨hr₁', _⟩ := Finset.mem_product.mp hp2
      have hr₁1 : 1 ≤ p.1.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁).1).1; omega
      have hr₁'1 : 1 ≤ p.2.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁').1).1; omega
      set g := Nat.gcd p.1.1 p.2.1
      set u := p.1.1 / g
      set u' := p.2.1 / g
      set L := q * g * u * u'
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left p.2.1 hr₁1
      have hr1_eq : p.1.1 = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1.1 p.2.1)).symm
      have hr1'_eq : p.2.1 = g * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1.1 p.2.1)).symm
      have hu1 : 1 ≤ u := by
        by_contra h0; push Not at h0; have hz : u = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hr1_eq; omega
      have hu'1 : 1 ≤ u' := by
        by_contra h0; push Not at h0; have hz : u' = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hr1'_eq; omega
      have hL1 : 1 ≤ L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1 hg1) hu1) hu'1
      have hD1_dvd : q * p.1.1 ∣ L := ⟨u', by dsimp only [L]; rw [hr1_eq]; ring⟩
      have hD2_dvd : q * p.2.1 ∣ L := ⟨u, by dsimp only [L]; rw [hr1'_eq]; ring⟩
      have hL_div1 : L / (q * p.1.1) = u' := by
        have : L = (q * p.1.1) * u' := by dsimp only [L]; rw [hr1_eq]; ring
        rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hq1 hr₁1)]
      have hL_div2 : L / (q * p.2.1) = u := by
        have : L = (q * p.2.1) * u := by dsimp only [L]; rw [hr1'_eq]; ring
        rw [this, Nat.mul_div_cancel_left _ (Nat.mul_pos hq1 hr₁'1)]
      have hcop_iff : ∀ n₁ : ℕ, (Nat.Coprime n₁ (q * p.1.1) ∧ Nat.Coprime n₁ (q * p.2.1)) ↔ Nat.Coprime n₁ L := by
        intro n₁
        constructor
        · rintro ⟨hc1, hc2⟩
          have hq_c : Nat.Coprime n₁ q := hc1.coprime_dvd_right (dvd_mul_right q p.1.1)
          have hg_c : Nat.Coprime n₁ g := (hc1.coprime_dvd_right (dvd_mul_left p.1.1 q)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
          have hu_c : Nat.Coprime n₁ u := (hc1.coprime_dvd_right (dvd_mul_left p.1.1 q)).coprime_dvd_right ⟨g, by rw [hr1_eq]; ring⟩
          have hu'_c : Nat.Coprime n₁ u' := (hc2.coprime_dvd_right (dvd_mul_left p.2.1 q)).coprime_dvd_right ⟨g, by rw [hr1'_eq]; ring⟩
          exact ((hq_c.mul_right hg_c).mul_right hu_c).mul_right hu'_c
        · intro hc
          exact ⟨hc.coprime_dvd_right hD1_dvd, hc.coprime_dvd_right hD2_dvd⟩
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro n₁ _
      by_cases hc : Nat.Coprime n₁ L
      · rw [ite_eq_left ((hcop_iff n₁).mpr hc), ite_eq_left hc]
        apply congrArg (coeff q p.1.1 p.1.2 * starRingEnd ℂ (coeff q p.2.1 p.2.2) * ·)
        apply congrArg (SwitchSqrt.bumpC ((n₁ : ℝ) / N) * ·)
        dsimp only [ph]
        have hph1 := eC_inv_scale (Nat.mul_pos hq1 hr₁1) hL1 hD1_dvd hc (a * p.1.2)
        have hph2 := eC_inv_scale (Nat.mul_pos hq1 hr₁'1) hL1 hD2_dvd hc (a * p.2.2)
        rw [hL_div1] at hph1
        rw [hL_div2] at hph2
        rw [show ((a : ℝ) * (p.1.2 : ℝ) * (((n₁ : ZMod (q * p.1.1))⁻¹).val : ℝ)) / ((q * p.1.1 : ℕ) : ℝ) =
            ((((a * p.1.2 : ℤ) : ℝ) * (((n₁ : ZMod (q * p.1.1))⁻¹).val : ℝ)) / ((q * p.1.1 : ℕ) : ℝ)) by push_cast; ring,
          show ((a : ℝ) * (p.2.2 : ℝ) * (((n₁ : ZMod (q * p.2.1))⁻¹).val : ℝ)) / ((q * p.2.1 : ℕ) : ℝ) =
            ((((a * p.2.2 : ℤ) : ℝ) * (((n₁ : ZMod (q * p.2.1))⁻¹).val : ℝ)) / ((q * p.2.1 : ℕ) : ℝ)) by push_cast; ring,
          hph1, hph2, h5PropZhangExp_eC_conj, ← SwitchSqrt.eC_add]
        apply congrArg SwitchSqrt.eC
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast]
        ring
      · rw [ite_eq_right (fun h => hc ((hcop_iff n₁).mp h)), ite_eq_right hc]
    refine hstep1.trans ?_
    have hnn : 0 ≤ ∑ n₁ ∈ Finset.Icc 1 N_cut, SwitchSqrt.bumpFun ((n₁ : ℝ) / N) *
        ‖∑ r₁ ∈ Rset, ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then coeff q r₁ h * ph q r₁ n₁ h else 0‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (SwitchSqrt.bumpFun_nonneg _) (sq_nonneg _)
    rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hexp_C]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hr₁, _⟩ := Finset.mem_product.mp hp1
    obtain ⟨hr₁', _⟩ := Finset.mem_product.mp hp2
    have hr₁_dy := (Finset.mem_filter.mp hr₁).1
    have hr₁'_dy := (Finset.mem_filter.mp hr₁').1
    have hr₁1 : 1 ≤ p.1.1 := by have := (Finset.mem_Ioc.mp hr₁_dy).1; omega
    have hr₁'1 : 1 ≤ p.2.1 := by have := (Finset.mem_Ioc.mp hr₁'_dy).1; omega
    have hr₁_gt : R < (p.1.1 : ℝ) := by
      have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (p.1.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₁_dy).1
      linarith [Nat.lt_floor_add_one R]
    have hr₁'_gt : R < (p.2.1 : ℝ) := by
      have h1 : (⌊R⌋₊ : ℝ) + 1 ≤ (p.2.1 : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hr₁'_dy).1
      linarith [Nat.lt_floor_add_one R]
    have hc1 : ‖coeff q p.1.1 p.1.2‖ ≤ 4 / (Q * R) := by
      dsimp only [coeff]
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have hden : Q * R / 2 ≤ ((q * p.1.1 : ℕ) : ℝ) := by
        push_cast; nlinarith only [hq_gt, hr₁_gt, hQ_pos, hR_pos]
      have h1 : ‖lam q p.1.1‖ / ((q * p.1.1 : ℕ) : ℝ) ≤ 1 / (Q * R / 2) :=
        (div_le_div_of_nonneg_right (hlam q p.1.1 hq1 hr₁1) (by positivity)).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
      have h2 := mul_le_mul h1 (norm_bumpHat_le_two ((p.1.2 : ℝ) * M / ((q * p.1.1 : ℕ) : ℝ))) (norm_nonneg _) (by positivity)
      refine h2.trans_eq ?_; ring
    have hc2 : ‖coeff q p.2.1 p.2.2‖ ≤ 4 / (Q * R) := by
      dsimp only [coeff]
      rw [norm_mul, norm_div, Complex.norm_natCast]
      have hden : Q * R / 2 ≤ ((q * p.2.1 : ℕ) : ℝ) := by
        push_cast; nlinarith only [hq_gt, hr₁'_gt, hQ_pos, hR_pos]
      have h1 : ‖lam q p.2.1‖ / ((q * p.2.1 : ℕ) : ℝ) ≤ 1 / (Q * R / 2) :=
        (div_le_div_of_nonneg_right (hlam q p.2.1 hq1 hr₁'1) (by positivity)).trans
          (div_le_div_of_nonneg_left zero_le_one (by positivity) hden)
      have h2 := mul_le_mul h1 (norm_bumpHat_le_two ((p.2.2 : ℝ) * M / ((q * p.2.1 : ℕ) : ℝ))) (norm_nonneg _) (by positivity)
      refine h2.trans_eq ?_; ring
    have hcc : ‖coeff q p.1.1 p.1.2‖ * ‖coeff q p.2.1 p.2.2‖ ≤ 16 / (Q * R) ^ 2 := by
      have hm := mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)
      refine hm.trans_eq ?_; ring
    exact mul_le_mul_of_nonneg_right hcc (norm_nonneg _)

  have hsum_sw :
      (∑ q ∈ Qset, ∑ n₁ ∈ dyadicIoc N,
        ‖∑ r₁ ∈ Rset, ∑ h ∈ Hset, if Nat.Coprime n₁ (q * r₁) then coeff q r₁ h * ph q r₁ n₁ h else 0‖ ^ 2) ≤
      (16 / (Q * R) ^ 2) *
        ∑ p ∈ (Rset ×ˢ Hset) ×ˢ (Rset ×ˢ Hset), ∑ q ∈ Qset,
          ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * (Nat.gcd p.1.1 p.2.1) *
              (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1))),
            SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
              SwitchSqrt.eC (((a * (p.1.2 * ((p.2.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ) -
                  p.2.2 * ((p.1.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ)) : ℤ) : ℝ) *
                (((n₁ : ZMod (q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1)))⁻¹).val : ℝ) /
                ((q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1) : ℕ) : ℝ))‖ := by
    refine (Finset.sum_le_sum hsmooth).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  refine hsum_sw.trans ?_

  set Pset := (Rset ×ˢ Hset) ×ˢ (Rset ×ˢ Hset)
  let Fp (p : (ℕ × ℤ) × (ℕ × ℤ)) : ℝ :=
    ∑ q ∈ Qset,
      ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * (Nat.gcd p.1.1 p.2.1) *
          (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1))),
        SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
          SwitchSqrt.eC (((a * (p.1.2 * ((p.2.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ) -
              p.2.2 * ((p.1.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ)) : ℤ) : ℝ) *
            (((n₁ : ZMod (q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1)))⁻¹).val : ℝ) /
            ((q * (Nat.gcd p.1.1 p.2.1) * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1) : ℕ) : ℝ))‖
  have hsplit_p : (∑ p ∈ Pset, Fp p) =
      (∑ p ∈ Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ)), Fp p) +
      (∑ p ∈ Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) ≠ p.2.2 * (p.1.1 : ℤ)), Fp p) := by
    rw [← Finset.sum_filter_add_sum_filter_not Pset (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ))]

  have hdiag_bd : (∑ p ∈ Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ)), Fp p) ≤
      80 * Q * N * (H₁ : ℝ) * R * T_div ^ 2 := by
    have htriv : ∀ p ∈ Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ)), Fp p ≤ 20 * Q * N := by
      intro p _
      dsimp only [Fp]
      have hq_triv : ∀ q ∈ Qset,
          ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * Nat.gcd p.1.1 p.2.1 * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1))),
            SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
              SwitchSqrt.eC (((a * (p.1.2 * ((p.2.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ) -
                  p.2.2 * ((p.1.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ)) : ℤ) : ℝ) *
                (((n₁ : ZMod (q * Nat.gcd p.1.1 p.2.1 * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1)))⁻¹).val : ℝ) /
                ((q * Nat.gcd p.1.1 p.2.1 * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1) : ℕ) : ℝ))‖ ≤ 4 * N := by
        intro q _
        set M_q : ℕ := q * Nat.gcd p.1.1 p.2.1 * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1)
        set num_q : ℤ := a * (p.1.2 * ((p.2.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ) -
            p.2.2 * ((p.1.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ))
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∀ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M_q),
            ‖SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
              SwitchSqrt.eC ((num_q : ℝ) * (((n₁ : ZMod M_q)⁻¹).val : ℝ) / (M_q : ℝ))‖ ≤ (1 : ℝ) := fun n₁ _ => by
          rw [norm_mul, SwitchSqrt.norm_eC, mul_one]; dsimp only [SwitchSqrt.bumpC]
          rw [Complex.norm_real, Real.norm_of_nonneg (SwitchSqrt.bumpFun_nonneg _)]
          exact SwitchSqrt.bumpFun_le_one _
        refine (Finset.sum_le_sum h1).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : (((Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ M_q)).card : ℝ) ≤ (N_cut : ℝ) := by
          have hsub := Finset.card_le_card (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ M_q) (Finset.Icc 1 N_cut))
          simpa [Nat.card_Icc] using (Nat.cast_le (α := ℝ).mpr hsub)
        exact hc.trans hNcut_le
      calc ∑ q ∈ Qset, ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * Nat.gcd p.1.1 p.2.1 * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1))),
            SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
              SwitchSqrt.eC (((a * (p.1.2 * ((p.2.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ) -
                  p.2.2 * ((p.1.1 / Nat.gcd p.1.1 p.2.1 : ℕ) : ℤ)) : ℤ) : ℝ) *
                (((n₁ : ZMod (q * Nat.gcd p.1.1 p.2.1 * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1)))⁻¹).val : ℝ) /
                ((q * Nat.gcd p.1.1 p.2.1 * (p.1.1 / Nat.gcd p.1.1 p.2.1) * (p.2.1 / Nat.gcd p.1.1 p.2.1) : ℕ) : ℝ))‖
          ≤ ∑ _q ∈ Qset, 4 * N := Finset.sum_le_sum hq_triv
        _ = (Qset.card : ℝ) * (4 * N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * Q) * (4 * N) := mul_le_mul_of_nonneg_right hQset_card (by positivity)
        _ = 20 * Q * N := by ring
    have hcard_d : ((Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ))).card : ℝ) ≤
        4 * (H₁ : ℝ) * R * T_div ^ 2 := by
      have hsub : Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ)) ⊆
          ((dyadicIoc R ×ˢ Hset) ×ˢ (dyadicIoc R ×ˢ Hset)).filter (fun p => p.1.2 * (p.2.1 : ℤ) = p.2.2 * (p.1.1 : ℤ)) := by
        intro p hp
        obtain ⟨hpP, hdiag⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
        obtain ⟨hr1, hh1⟩ := Finset.mem_product.mp hp1
        obtain ⟨hr2, hh2⟩ := Finset.mem_product.mp hp2
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr1).1, hh1⟩,
           Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr2).1, hh2⟩⟩, hdiag⟩
      have hT2 : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 2 * (H₁ : ℝ) * R → (m.divisors.card : ℝ) ≤ T_div := fun m hm1 hmle =>
        hT m hm1 (hmle.trans (le_trans (by nlinarith only [hH₁_pos, hR_pos]) (le_max_right _ _)))
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (zhang_diag2_card hR hT2)
    calc ∑ p ∈ Pset.filter _, Fp p
        ≤ ∑ _p ∈ Pset.filter _, (20 * Q * N) := Finset.sum_le_sum htriv
      _ = ((Pset.filter _).card : ℝ) * (20 * Q * N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (H₁ : ℝ) * R * T_div ^ 2) * (20 * Q * N) := mul_le_mul_of_nonneg_right hcard_d (by positivity)
      _ = 80 * Q * N * (H₁ : ℝ) * R * T_div ^ 2 := by ring

  have hoff_bd : (∑ p ∈ Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) ≠ p.2.2 * (p.1.1 : ℤ)), Fp p) ≤
      320 * C_w * (a.natAbs : ℝ) * T_div ^ 4 * N * R * (H₁ : ℝ) ^ 2 +
      400 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 4 * Q * Real.sqrt Q * R ^ 3 * (H₁ : ℝ) ^ 2 := by
    have hpt_off : ∀ p ∈ Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) ≠ p.2.2 * (p.1.1 : ℤ)),
        Fp p ≤
        10 * C_w * (a.natAbs : ℝ) * T_div ^ 2 * N * ((Nat.gcd p.1.1 p.2.1 : ℝ) ^ 2 / ((p.1.1 : ℝ) * (p.2.1 : ℝ))) *
          (Nat.gcd p.1.2.natAbs (p.1.1 / Nat.gcd p.1.1 p.2.1) : ℝ) *
          (Nat.gcd p.2.2.natAbs (p.2.1 / Nat.gcd p.1.1 p.2.1) : ℝ) +
        25 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 2 * Q * Real.sqrt Q * R *
          (Nat.gcd p.1.2.natAbs (p.1.1 / Nat.gcd p.1.1 p.2.1) : ℝ) *
          (Nat.gcd p.2.2.natAbs (p.2.1 / Nat.gcd p.1.1 p.2.1) : ℝ) := by
      intro p hp
      obtain ⟨hpP, hne_diag⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
      obtain ⟨hr₁, hh₁⟩ := Finset.mem_product.mp hp1
      obtain ⟨hr₁', hh₁'⟩ := Finset.mem_product.mp hp2
      have hr₁_dy := (Finset.mem_filter.mp hr₁).1
      have hr₁'_dy := (Finset.mem_filter.mp hr₁').1
      have hr₁1 : 1 ≤ p.1.1 := by have := (Finset.mem_Ioc.mp hr₁_dy).1; omega
      have hr₁'1 : 1 ≤ p.2.1 := by have := (Finset.mem_Ioc.mp hr₁'_dy).1; omega
      have hr₁_le : (p.1.1 : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁_dy).2).trans (Nat.floor_le (by positivity))
      have hr₁'_le : (p.2.1 : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁'_dy).2).trans (Nat.floor_le (by positivity))
      set g := Nat.gcd p.1.1 p.2.1
      set u := p.1.1 / g
      set u' := p.2.1 / g
      have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left p.2.1 hr₁1
      have hcop_u : Nat.Coprime u u' := Nat.coprime_div_gcd_div_gcd hg1
      have hr1_eq : p.1.1 = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1.1 p.2.1)).symm
      have hr1'_eq : p.2.1 = g * u' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1.1 p.2.1)).symm
      have hu1 : 1 ≤ u := by
        by_contra h0; push Not at h0; have hz : u = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hr1_eq; omega
      have hu'1 : 1 ≤ u' := by
        by_contra h0; push Not at h0; have hz : u' = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hr1'_eq; omega
      set Δ : ℤ := p.1.2 * (u' : ℤ) - p.2.2 * (u : ℤ)
      have hΔ_ne : Δ ≠ 0 := by
        intro h0; apply hne_diag
        have hmul : (g : ℤ) * Δ = p.1.2 * (p.2.1 : ℤ) - p.2.2 * (p.1.1 : ℤ) := by
          dsimp only [Δ]; rw [hr1_eq, hr1'_eq]; push_cast; ring
        rw [h0, mul_zero] at hmul; linarith
      have hΔ_pos : 1 ≤ Δ.natAbs := Int.natAbs_pos.mpr hΔ_ne
      have hΔ_le : (Δ.natAbs : ℝ) ≤ 4 * (H₁ : ℝ) * R := by
        have hh1_le : (p.1.2.natAbs : ℝ) ≤ (H₁ : ℝ) := by
          have := Finset.mem_Icc.mp (Finset.mem_erase.mp hh₁).2; exact_mod_cast (by omega : p.1.2.natAbs ≤ H₁)
        have hh2_le : (p.2.2.natAbs : ℝ) ≤ (H₁ : ℝ) := by
          have := Finset.mem_Icc.mp (Finset.mem_erase.mp hh₁').2; exact_mod_cast (by omega : p.2.2.natAbs ≤ H₁)
        have hu_le : (u : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Nat.div_le_self p.1.1 g)).trans hr₁_le
        have hu'_le : (u' : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Nat.div_le_self p.2.1 g)).trans hr₁'_le
        have habs : (Δ.natAbs : ℝ) = |(Δ : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [habs]; dsimp only [Δ]; push_cast
        have h1 : |(p.1.2 : ℝ) * (u' : ℝ) - (p.2.2 : ℝ) * (u : ℝ)| ≤
            |(p.1.2 : ℝ)| * (u' : ℝ) + |(p.2.2 : ℝ)| * (u : ℝ) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u'),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u)]
        have ha1 : |(p.1.2 : ℝ)| = (p.1.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        have ha2 : |(p.2.2 : ℝ)| = (p.2.2.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
        rw [ha1, ha2] at h1
        have hm1 := mul_le_mul hh1_le hu'_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hm2 := mul_le_mul hh2_le hu_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith only [h1, hm1, hm2]
      have hΔ_div : (Δ.natAbs.divisors.card : ℝ) ≤ T_div :=
        hT Δ.natAbs hΔ_pos (hΔ_le.trans (le_max_right _ _))

      have hgcd_u : Nat.gcd Δ.natAbs u ≤ Nat.gcd p.1.2.natAbs u := by
        refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu1) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
        set d := Nat.gcd Δ.natAbs u
        have hd_u : d ∣ u := Nat.gcd_dvd_right _ _
        have hd_Δ : (d : ℤ) ∣ Δ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hd_hu' : (d : ℤ) ∣ p.1.2 * (u' : ℤ) := by
          have h2 : (d : ℤ) ∣ p.2.2 * (u : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd_u) _
          have := dvd_add hd_Δ h2
          dsimp only [Δ] at this; simpa only [sub_add_cancel] using this
        have hd_nat : d ∣ p.1.2.natAbs * u' := by
          have := Int.natCast_dvd.mp hd_hu'; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
        exact (hcop_u.coprime_dvd_left hd_u).dvd_of_dvd_mul_right hd_nat
      have hgcd_u' : Nat.gcd Δ.natAbs u' ≤ Nat.gcd p.2.2.natAbs u' := by
        refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hu'1) (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
        set d := Nat.gcd Δ.natAbs u'
        have hd_u : d ∣ u' := Nat.gcd_dvd_right _ _
        have hd_Δ : (d : ℤ) ∣ Δ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
        have hd_hu : (d : ℤ) ∣ p.2.2 * (u : ℤ) := by
          have h1 : (d : ℤ) ∣ p.1.2 * (u' : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd_u) _
          have := dvd_sub h1 hd_Δ
          dsimp only [Δ] at this; simpa only [sub_sub_cancel] using this
        have hd_nat : d ∣ p.2.2.natAbs * u := by
          have := Int.natCast_dvd.mp hd_hu; simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
        exact (hcop_u.symm.coprime_dvd_left hd_u).dvd_of_dvd_mul_right hd_nat

      have hper_q : ∀ q ∈ Qset,
          ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ (q * g * u * u')),
              SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
                SwitchSqrt.eC (((a * Δ : ℤ) : ℝ) * (((n₁ : ZMod (q * g * u * u'))⁻¹).val : ℝ) / ((q * g * u * u' : ℕ) : ℝ))‖ ≤
          C_w * T_div * ((a.natAbs : ℝ) * (2 * N / Q) * ((g : ℝ) ^ 2 / ((p.1.1 : ℝ) * (p.2.1 : ℝ))) *
              (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ) +
            5 * Real.sqrt (a.natAbs : ℝ) * Real.sqrt Q * R *
              (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ)) := by
        intro q hq
        have hq_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
        have hq1 : 1 ≤ q := hq_I.1
        have hq_gt : Q / 2 < (q : ℝ) := (Finset.mem_filter.mp hq).2.2
        have hq_le : (q : ℝ) ≤ 5 * Q := (Nat.cast_le.mpr hq_I.2).trans (by push_cast; exact hQmax)
        set L := q * g * u * u'
        have hL1 : 1 ≤ L := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1 hg1) hu1) hu'1
        have : NeZero L := ⟨by omega⟩
        have hL_eq : (L : ℝ) * (g : ℝ) = (q : ℝ) * (p.1.1 : ℝ) * (p.2.1 : ℝ) := by
          dsimp only [L]; rw [hr1_eq, hr1'_eq]; push_cast; ring
        have hL_le : (L : ℝ) ≤ 20 * Q * R ^ 2 := by
          have h1 : (L : ℝ) ≤ (q : ℝ) * (p.1.1 : ℝ) * (p.2.1 : ℝ) := by
            have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
            nlinarith only [hL_eq, hg_ge1, show (0 : ℝ) ≤ (L : ℝ) by positivity]
          have h2 : (p.1.1 : ℝ) * (p.2.1 : ℝ) ≤ 4 * R ^ 2 := by
            have := mul_le_mul hr₁_le hr₁'_le (Nat.cast_nonneg _) (by positivity)
            linarith only [this, show 2 * R * (2 * R) = 4 * R ^ 2 by ring]
          have h3 := mul_le_mul hq_le h2 (by positivity) (by positivity)
          linarith only [h1, h3]
        have hL_div : (L.divisors.card : ℝ) ≤ T_div := hT L hL1 (hL_le.trans (le_max_left _ _))
        have hgcd_L : (Nat.gcd (a * Δ).natAbs L : ℝ) ≤
            (a.natAbs : ℝ) * (Nat.gcd Δ.natAbs q : ℝ) * (g : ℝ) *
              (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) := by
          have hnat : Nat.gcd (a * Δ).natAbs L ≤
              a.natAbs * Nat.gcd Δ.natAbs q * g * Nat.gcd p.1.2.natAbs u * Nat.gcd p.2.2.natAbs u' := by
            rw [Int.natAbs_mul]
            have h0 := h5PropZhangExp_gcd_mul_left_le (Int.natAbs_pos.mpr ha) Δ.natAbs L
            have h1 := h5PropZhangExp_gcd_mul_right_le Δ.natAbs (q * g * u) u'
            have h2 := h5PropZhangExp_gcd_mul_right_le Δ.natAbs (q * g) u
            have h3 := h5PropZhangExp_gcd_mul_right_le Δ.natAbs q g
            have hg_le : Nat.gcd Δ.natAbs g ≤ g := Nat.gcd_le_right _ hg1
            have h4 : Nat.gcd Δ.natAbs L ≤ Nat.gcd Δ.natAbs q * g * Nat.gcd p.1.2.natAbs u * Nat.gcd p.2.2.natAbs u' :=
              h1.trans (Nat.mul_le_mul (h2.trans (Nat.mul_le_mul (h3.trans (Nat.mul_le_mul_left _ hg_le)) hgcd_u)) hgcd_u')
            exact h0.trans ((Nat.mul_le_mul_left _ h4).trans_eq (by ring))
          exact_mod_cast hnat
        have hwb := hweil L (a * Δ) N hN_pos N_cut hNcut_ge
        have hwb' : ‖∑ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ L),
              SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
                SwitchSqrt.eC (((a * Δ : ℤ) : ℝ) * (((n₁ : ZMod L)⁻¹).val : ℝ) / (L : ℝ))‖ ≤
            C_w * T_div * ((N / (L : ℝ)) * (Nat.gcd (a * Δ).natAbs L : ℝ) +
              Real.sqrt ((Nat.gcd (a * Δ).natAbs L : ℝ) * (L : ℝ))) := by
          have heq_f : ∀ n₁ ∈ (Finset.Icc 1 N_cut).filter (fun n₁ : ℕ => Nat.Coprime n₁ L),
              SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
                SwitchSqrt.eC (((a * Δ : ℤ) : ℝ) * (((n₁ : ZMod L)⁻¹).val : ℝ) / (L : ℝ)) =
              SwitchSqrt.bumpC ((n₁ : ℝ) / N) *
                SwitchSqrt.eC ((((a * Δ : ℤ) : ℝ) * ((((n₁ : ZMod L)⁻¹).val : ℕ) : ℝ)) / (L : ℝ)) :=
            fun _ _ => rfl
          rw [Finset.sum_congr rfl heq_f]
          exact hwb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_div hCw.le) (by positivity))
        refine hwb'.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
        ·
          have hL_inv : (g : ℝ) / (L : ℝ) ≤ (2 / Q) * ((g : ℝ) ^ 2 / ((p.1.1 : ℝ) * (p.2.1 : ℝ))) := by
            have h1 : (g : ℝ) / (L : ℝ) = (1 / (q : ℝ)) * ((g : ℝ) ^ 2 / ((p.1.1 : ℝ) * (p.2.1 : ℝ))) := by
              have hg_ne : (g : ℝ) ≠ 0 := by positivity
              have hL_ne : (L : ℝ) ≠ 0 := by positivity
              have hq_ne : (q : ℝ) ≠ 0 := by positivity
              have hp1_ne : (p.1.1 : ℝ) ≠ 0 := by positivity
              have hp2_ne : (p.2.1 : ℝ) ≠ 0 := by positivity
              field_simp [hg_ne, hL_ne, hq_ne, hp1_ne, hp2_ne]
              linarith only [hL_eq]
            rw [h1]
            have hq_inv : 1 / (q : ℝ) ≤ 2 / Q := by
              rw [div_le_div_iff₀ (by positivity) hQ_pos]; linarith only [hq_gt]
            exact mul_le_mul_of_nonneg_right hq_inv (by positivity)
          have hs1 := mul_le_mul_of_nonneg_left hgcd_L (show (0 : ℝ) ≤ N / (L : ℝ) by positivity)
          have hre : (N / (L : ℝ)) * ((a.natAbs : ℝ) * (Nat.gcd Δ.natAbs q : ℝ) * (g : ℝ) *
              (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ)) =
              ((g : ℝ) / (L : ℝ)) * ((a.natAbs : ℝ) * N * (Nat.gcd p.1.2.natAbs u : ℝ) *
                (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ)) := by ring
          rw [hre] at hs1
          refine hs1.trans ((mul_le_mul_of_nonneg_right hL_inv (by positivity)).trans_eq (by ring))
        ·
          have hLg_le : (g : ℝ) * (L : ℝ) ≤ 20 * Q * R ^ 2 := by
            have h1 : (p.1.1 : ℝ) * (p.2.1 : ℝ) ≤ 4 * R ^ 2 := by
              have := mul_le_mul hr₁_le hr₁'_le (Nat.cast_nonneg _) (by positivity)
              linarith only [this, show 2 * R * (2 * R) = 4 * R ^ 2 by ring]
            have h2 := mul_le_mul hq_le h1 (by positivity) (by positivity)
            linarith only [hL_eq, h2]
          have hprod : (Nat.gcd (a * Δ).natAbs L : ℝ) * (L : ℝ) ≤
              25 * (a.natAbs : ℝ) * Q * R ^ 2 *
                ((Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ)) ^ 2 := by
            have h1 : (Nat.gcd (a * Δ).natAbs L : ℝ) * (L : ℝ) ≤
                (a.natAbs : ℝ) * ((g : ℝ) * (L : ℝ)) *
                  ((Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ)) := by
              have := mul_le_mul_of_nonneg_right hgcd_L (Nat.cast_nonneg L)
              refine this.trans_eq ?_; ring
            have hge1 : (1 : ℝ) ≤ (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ) := by
              have a1 : (1 : ℝ) ≤ (Nat.gcd p.1.2.natAbs u : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hu1
              have a2 : (1 : ℝ) ≤ (Nat.gcd p.2.2.natAbs u' : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hu'1
              have a3 : (1 : ℝ) ≤ (Nat.gcd Δ.natAbs q : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hq1
              have a12 : (1 : ℝ) ≤ (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) := by nlinarith only [a1, a2]
              nlinarith only [a12, a3]
            have hsq : (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ) ≤
                ((Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ)) ^ 2 := by
              nlinarith only [hge1]
            have h20 : (g : ℝ) * (L : ℝ) ≤ 25 * Q * R ^ 2 := by linarith only [hLg_le, show (0 : ℝ) ≤ Q * R ^ 2 by positivity]
            exact h1.trans (mul_le_mul ((mul_le_mul_of_nonneg_left h20 ha_pos.le).trans_eq (by ring)) hsq (by positivity) (by positivity))
          have hsq_eq : Real.sqrt (25 * (a.natAbs : ℝ) * Q * R ^ 2 *
              ((Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ)) ^ 2) =
              5 * Real.sqrt (a.natAbs : ℝ) * Real.sqrt Q * R *
                (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) * (Nat.gcd Δ.natAbs q : ℝ) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity), Real.sqrt_sq hR_pos.le, Real.sqrt_sq (by positivity),
              show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
            ring
          exact (Real.sqrt_le_sqrt hprod).trans_eq hsq_eq

      have hq_gcd_sum : (∑ q ∈ Qset, (Nat.gcd Δ.natAbs q : ℝ)) ≤ 5 * Q * T_div := by
        have hsub : Qset ⊆ Finset.Icc 1 (⌊3 * Q⌋₊ + 1) := Finset.filter_subset _ _
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _).trans ?_
        refine (h5PropZhangExp_sum_gcd_Icc_le hΔ_pos (⌊3 * Q⌋₊ + 1)).trans ?_
        exact mul_le_mul (by exact_mod_cast hQmax) hΔ_div (Nat.cast_nonneg _) (by positivity)
      dsimp only [Fp]
      refine (Finset.sum_le_sum hper_q).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left hq_gcd_sum
        (show (0 : ℝ) ≤ (a.natAbs : ℝ) * (2 * N / Q) * ((g : ℝ) ^ 2 / ((p.1.1 : ℝ) * (p.2.1 : ℝ))) *
          (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hq_gcd_sum
        (show (0 : ℝ) ≤ 5 * Real.sqrt (a.natAbs : ℝ) * Real.sqrt Q * R *
          (Nat.gcd p.1.2.natAbs u : ℝ) * (Nat.gcd p.2.2.natAbs u' : ℝ) by positivity)
      have hcomb := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show (0 : ℝ) ≤ C_w * T_div by positivity)
      refine hcomb.trans_eq ?_; field_simp [hQ_pos.ne']; ring

    have hsub_off : Pset.filter (fun p => p.1.2 * (p.2.1 : ℤ) ≠ p.2.2 * (p.1.1 : ℤ)) ⊆
        (dyadicIoc R ×ˢ Hset) ×ˢ (dyadicIoc R ×ˢ Hset) := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hr1, hh1⟩ := Finset.mem_product.mp hp1
      obtain ⟨hr2, hh2⟩ := Finset.mem_product.mp hp2
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr1).1, hh1⟩,
        Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hr2).1, hh2⟩⟩
    refine (Finset.sum_le_sum hpt_off).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_off fun _ _ _ => by positivity).trans ?_
    rw [Finset.sum_add_distrib]
    have hsum_hh : ∀ r₁ ∈ dyadicIoc R, ∀ r₁' ∈ dyadicIoc R,
        (∑ h ∈ Hset, ∑ h' ∈ Hset,
          (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ r₁') : ℝ) * (Nat.gcd h'.natAbs (r₁' / Nat.gcd r₁ r₁') : ℝ)) ≤
        4 * (H₁ : ℝ) ^ 2 * T_div ^ 2 := by
      intro r₁ hr₁ r₁' hr₁'
      have hr₁1 : 1 ≤ r₁ := by have := (Finset.mem_Ioc.mp hr₁).1; omega
      have hr₁'1 : 1 ≤ r₁' := by have := (Finset.mem_Ioc.mp hr₁').1; omega
      have hr₁_le : (r₁ : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁).2).trans (Nat.floor_le (by positivity))
      have hr₁'_le : (r₁' : ℝ) ≤ 2 * R := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hr₁').2).trans (Nat.floor_le (by positivity))
      have hu1 : 1 ≤ r₁ / Nat.gcd r₁ r₁' := by
        have hmul := (Nat.mul_div_cancel' (Nat.gcd_dvd_left r₁ r₁')).symm
        by_contra h0; push Not at h0; have hz : r₁ / Nat.gcd r₁ r₁' = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hmul; omega
      have hu'1 : 1 ≤ r₁' / Nat.gcd r₁ r₁' := by
        have hmul := (Nat.mul_div_cancel' (Nat.gcd_dvd_right r₁ r₁')).symm
        by_contra h0; push Not at h0; have hz : r₁' / Nat.gcd r₁ r₁' = 0 := Nat.lt_one_iff.mp h0
        rw [hz, mul_zero] at hmul; omega
      have hH1_ge1 : (1 : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hH₁
      have hu_div : ((r₁ / Nat.gcd r₁ r₁').divisors.card : ℝ) ≤ T_div :=
        hT _ hu1 ((Nat.cast_le.mpr (Nat.div_le_self r₁ _)).trans
          (hr₁_le.trans (le_trans (by nlinarith only [hH1_ge1, hR_pos]) (le_max_right _ _))))
      have hu'_div : ((r₁' / Nat.gcd r₁ r₁').divisors.card : ℝ) ≤ T_div :=
        hT _ hu'1 ((Nat.cast_le.mpr (Nat.div_le_self r₁' _)).trans
          (hr₁'_le.trans (le_trans (by nlinarith only [hH1_ge1, hR_pos]) (le_max_right _ _))))
      have h1 : (∑ h ∈ Hset, (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ r₁') : ℝ)) ≤ 2 * (H₁ : ℝ) * T_div :=
        (h5PropZhangExp_sum_gcd_Icc_int_le hu1 H₁).trans (mul_le_mul_of_nonneg_left hu_div (by positivity))
      have h2 : (∑ h' ∈ Hset, (Nat.gcd h'.natAbs (r₁' / Nat.gcd r₁ r₁') : ℝ)) ≤ 2 * (H₁ : ℝ) * T_div :=
        (h5PropZhangExp_sum_gcd_Icc_int_le hu'1 H₁).trans (mul_le_mul_of_nonneg_left hu'_div (by positivity))
      have hfac : (∑ h ∈ Hset, ∑ h' ∈ Hset,
            (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ r₁') : ℝ) * (Nat.gcd h'.natAbs (r₁' / Nat.gcd r₁ r₁') : ℝ)) =
          (∑ h ∈ Hset, (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ r₁') : ℝ)) *
          (∑ h' ∈ Hset, (Nat.gcd h'.natAbs (r₁' / Nat.gcd r₁ r₁') : ℝ)) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro h _; rw [Finset.mul_sum]
      rw [hfac]
      exact (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
    refine add_le_add ?_ ?_
    ·
      rw [Finset.sum_product, Finset.sum_product]
      have hre : (∑ r₁ ∈ dyadicIoc R, ∑ h ∈ Hset, ∑ y ∈ dyadicIoc R ×ˢ Hset,
            10 * C_w * (a.natAbs : ℝ) * T_div ^ 2 * N * ((Nat.gcd r₁ y.1 : ℝ) ^ 2 / ((r₁ : ℝ) * (y.1 : ℝ))) *
              (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ y.1) : ℝ) * (Nat.gcd y.2.natAbs (y.1 / Nat.gcd r₁ y.1) : ℝ)) =
          10 * C_w * (a.natAbs : ℝ) * T_div ^ 2 * N *
            ∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R,
              ((Nat.gcd r₁ r₁' : ℝ) ^ 2 / ((r₁ : ℝ) * (r₁' : ℝ))) *
                ∑ h ∈ Hset, ∑ h' ∈ Hset,
                  (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ r₁') : ℝ) * (Nat.gcd h'.natAbs (r₁' / Nat.gcd r₁ r₁') : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₁ _
        simp_rw [Finset.sum_product]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r₁' _
        rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
        rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro h' _; ring
      rw [hre]
      have hinner_le : (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R,
            ((Nat.gcd r₁ r₁' : ℝ) ^ 2 / ((r₁ : ℝ) * (r₁' : ℝ))) *
              ∑ h ∈ Hset, ∑ h' ∈ Hset,
                (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ r₁') : ℝ) * (Nat.gcd h'.natAbs (r₁' / Nat.gcd r₁ r₁') : ℝ)) ≤
          (8 * R) * (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) := by
        calc _ ≤ ∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R,
              ((Nat.gcd r₁ r₁' : ℝ) ^ 2 / ((r₁ : ℝ) * (r₁' : ℝ))) * (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) :=
              Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₁' hr₁' =>
                mul_le_mul_of_nonneg_left (hsum_hh r₁ hr₁ r₁' hr₁') (by positivity)
          _ = (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R, ((Nat.gcd r₁ r₁' : ℝ) ^ 2 / ((r₁ : ℝ) * (r₁' : ℝ)))) *
              (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r₁ _; rw [Finset.sum_mul]
          _ ≤ (8 * R) * (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) :=
              mul_le_mul_of_nonneg_right (h5PropZhangExp_sum_gcd_sq_div_pairs_dyadic_le hR) (by positivity)
      exact (mul_le_mul_of_nonneg_left hinner_le (by positivity)).trans_eq (by ring)
    ·
      rw [Finset.sum_product, Finset.sum_product]
      have hre : (∑ r₁ ∈ dyadicIoc R, ∑ h ∈ Hset, ∑ y ∈ dyadicIoc R ×ˢ Hset,
            25 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 2 * Q * Real.sqrt Q * R *
              (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ y.1) : ℝ) * (Nat.gcd y.2.natAbs (y.1 / Nat.gcd r₁ y.1) : ℝ)) =
          25 * C_w * Real.sqrt (a.natAbs : ℝ) * T_div ^ 2 * Q * Real.sqrt Q * R *
            ∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R,
              ∑ h ∈ Hset, ∑ h' ∈ Hset,
                (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ r₁') : ℝ) * (Nat.gcd h'.natAbs (r₁' / Nat.gcd r₁ r₁') : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r₁ _
        simp_rw [Finset.sum_product]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r₁' _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h' _; ring
      rw [hre]
      have hcard_R : ((dyadicIoc R).card : ℝ) ≤ 2 * R := by
        unfold dyadicIoc; rw [Nat.card_Ioc]
        exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
      have hinner_le : (∑ r₁ ∈ dyadicIoc R, ∑ r₁' ∈ dyadicIoc R,
            ∑ h ∈ Hset, ∑ h' ∈ Hset,
              (Nat.gcd h.natAbs (r₁ / Nat.gcd r₁ r₁') : ℝ) * (Nat.gcd h'.natAbs (r₁' / Nat.gcd r₁ r₁') : ℝ)) ≤
          (4 * R ^ 2) * (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) := by
        calc _ ≤ ∑ _r₁ ∈ dyadicIoc R, ∑ _r₁' ∈ dyadicIoc R, (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) :=
              Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₁' hr₁' => hsum_hh r₁ hr₁ r₁' hr₁'
          _ = ((dyadicIoc R).card : ℝ) ^ 2 * (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (2 * R) ^ 2 * (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_R 2) (by positivity)
          _ = (4 * R ^ 2) * (4 * (H₁ : ℝ) ^ 2 * T_div ^ 2) := by ring
      exact (mul_le_mul_of_nonneg_left hinner_le (by positivity)).trans_eq (by ring)

  rw [hsplit_p]
  have htot := mul_le_mul_of_nonneg_left (add_le_add hdiag_bd hoff_bd) (show (0 : ℝ) ≤ 16 / (Q * R) ^ 2 by positivity)
  refine htot.trans_eq ?_
  field_simp [hQ_pos.ne', hR_pos.ne']; ring




end PropZhangExp
end Conjectures.Goldbach.Maynard11over21
