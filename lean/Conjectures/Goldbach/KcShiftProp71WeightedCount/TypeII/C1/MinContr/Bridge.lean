import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Red.Common
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Minor.Contr.Base

/-! H-C1, MinContrShift, part 5: dictionary between the `Fin k`-indexed marks of the frozen
statement (`KcShiftTII.markSet x N`, primes up to `⌊5x⌋ + |N|`) and the `ℕ`-indexed intervals
(`Jp = range k`) of the forked Chowla code, with the auxiliary height `H = 2 ^ (⌊5x⌋ + |N|)`
(no mark divides `H`).  Forked from KcTargetThm26BilinearV2/Minor/Contr/Bridge.lean and
Minor/Red/Marks.lean (`inA_iff_prod`). -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

/-- The range of the marks, `⌊5x⌋ + |N|`. -/
def Mx (x : ℝ) (N : ℤ) : ℕ := Nat.floor (5 * x) + N.natAbs

/-- The auxiliary height. -/
def Hx (x : ℝ) (N : ℤ) : ℕ := 2 ^ Mx x N

theorem Mx_le_Hx (x : ℝ) (N : ℤ) : Mx x N ≤ Hx x N := (Nat.lt_two_pow_self).le

/-- Good scales: sanitized scales equal the given ones, each interval lies above `e^2`, and the
products of all the intervals lie below `⌊5x⌋ + |N|`. -/
def GoodScaleS (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : Prop :=
  (∀ j < k, sc lam j = lam (j + 1)) ∧ (∀ j < k, 2 ≤ lam (j + 1)) ∧
    Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ (Mx x N : ℝ)

variable {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}

theorem lam_nonneg (hg : GoodScaleS x N k lam) {j : ℕ} (hj : j < k) : 0 ≤ lam (j + 1) := by
  have := hg.2.1 j hj; linarith

theorem exp_two_le (hg : GoodScaleS x N k lam) {j : ℕ} (hj : j < k) :
    Real.exp (2 * lam (j + 1)) ≤ (Mx x N : ℝ) := by
  refine le_trans ?_ hg.2.2
  apply Real.exp_le_exp.mpr
  have : lam (j + 1) ≤ ∑ i ∈ Finset.range k, lam (i + 1) :=
    Finset.single_le_sum (f := fun i => lam (i + 1)) (fun i hi => lam_nonneg hg (Finset.mem_range.mp hi))
      (Finset.mem_range.mpr hj)
  linarith

theorem mem_markSetS {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ KcShiftTII.markSet x N k lam i ↔ (1 ≤ ℓ ∧ ℓ ≤ Mx x N) ∧ Nat.Prime ℓ ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) := by
  unfold KcShiftTII.markSet Mx
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem not_dvd_Hx (hg : GoodScaleS x N k lam) {j : ℕ} (hj : j < k) {p : ℕ} (hp : p.Prime)
    (hlo : Real.exp (lam (j + 1)) < (p : ℝ)) : ¬ p ∣ Hx x N := by
  intro hd
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
  have hp2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  have he : (2 : ℝ) < Real.exp (lam (j + 1)) := by
    have h1 := Real.add_one_le_exp (lam (j + 1))
    have := hg.2.1 j hj
    linarith
  have : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
  linarith

theorem inInt_of_memS (hg : GoodScaleS x N k lam) (i : Fin k) {p : ℕ}
    (hp : p ∈ KcShiftTII.markSet x N k lam i) : inIntP lam (Hx x N) i p := by
  rw [mem_markSetS] at hp
  obtain ⟨_, hpr, hlo, hhi⟩ := hp
  have h := hg.1 i i.2
  exact ⟨hpr, not_dvd_Hx hg i.2 hpr hlo, by rw [h]; exact hlo, by rw [h]; exact hhi⟩

theorem mem_of_inIntS (hg : GoodScaleS x N k lam) (i : Fin k) {p : ℕ}
    (hp : inIntP lam (Hx x N) i p) : p ∈ KcShiftTII.markSet x N k lam i := by
  obtain ⟨hpr, _, hlo, hhi⟩ := hp
  rw [hg.1 i i.2] at hlo hhi
  rw [mem_markSetS]
  refine ⟨⟨hpr.one_lt.le, ?_⟩, hpr, hlo, hhi⟩
  have : (p : ℝ) ≤ Mx x N := hhi.trans (exp_two_le hg i.2)
  exact_mod_cast this

theorem Pj_eqS (hg : GoodScaleS x N k lam) (i : Fin k) :
    Pj lam (Hx x N) i = KcShiftTII.markSet x N k lam i := by
  ext p
  constructor
  · intro hp
    exact mem_of_inIntS hg i (Finset.mem_filter.mp hp).2
  · intro hp
    have h1 : p ∈ Finset.Icc 1 (Hx x N) := by
      rw [mem_markSetS] at hp
      exact Finset.mem_Icc.mpr ⟨hp.1.1, hp.1.2.trans (Mx_le_Hx x N)⟩
    exact Finset.mem_filter.mpr ⟨h1, inInt_of_memS hg i hp⟩

theorem Vj_eqS (hg : GoodScaleS x N k lam) (i : Fin k) :
    Vj lam (Hx x N) i = ∑ p ∈ KcShiftTII.markSet x N k lam i, (1 : ℝ) / (p : ℝ) := by
  unfold Vj
  rw [Pj_eqS hg i]

theorem range_eq_mapS : (Finset.univ : Finset (Fin k)).map Fin.valEmbedding = Finset.range k := by
  ext j
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact i.2
  · intro h
    exact ⟨⟨j, h⟩, rfl⟩

theorem VV_mapS (hg : GoodScaleS x N k lam) (U : Finset (Fin k)) :
    VV lam (Hx x N) (U.map Fin.valEmbedding) =
      ∏ i ∈ U, ∑ p ∈ KcShiftTII.markSet x N k lam i, (1 : ℝ) / (p : ℝ) := by
  unfold VV
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _ => Vj_eqS hg i)

theorem VV_eqS (hg : GoodScaleS x N k lam) :
    VV lam (Hx x N) (Finset.range k) = KcShiftTII.Vmass x N k lam := by
  rw [← range_eq_mapS, VV_mapS hg]
  rfl

theorem prodOn_iffS (hg : GoodScaleS x N k lam) (U : Finset (Fin k)) (n : ℕ) :
    KcShiftTII.isProdOn x N k lam U n ↔ IsActiveProd lam (Hx x N) (U.map Fin.valEmbedding) n := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun j => if h : j < k then f ⟨j, h⟩ else 1, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      simp only [Fin.valEmbedding_apply, i.2, dite_true, Fin.eta]
      exact inInt_of_memS hg i (hf i hi)
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [Fin.valEmbedding_apply, i.2, dite_true, Fin.eta]
  · rintro ⟨g, hg', rfl⟩
    refine ⟨fun i => g i, fun i hi => mem_of_inIntS hg i (hg' i (Finset.mem_map_of_mem _ hi)), ?_⟩
    rw [Finset.prod_map]
    rfl

theorem prodCard_iffS (hg : GoodScaleS x N k lam) (m c : ℕ) :
    KcShiftTII.isProdCard x N k lam m c ↔ IsProdCard lam (Hx x N) (Finset.range k) m c := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun j => if h : j < k then S ⟨j, h⟩ else ∅, ?_, ?_⟩
    · intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      simp only [hj', dite_true]
      have h := hS ⟨j, hj'⟩
      rw [← Pj_eqS hg ⟨j, hj'⟩] at h
      exact h
    · rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [i.2, dite_true, Fin.eta]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun i => S i, fun i => ?_, ?_⟩
    · have h := hS i (Finset.mem_range.mpr i.2)
      rw [Pj_eqS hg i] at h
      exact h
    · rw [← Fin.prod_univ_eq_prod_range (fun j => ∏ p ∈ S j, p)]

/-- Products of marks over a subset lie below `⌊5x⌋ + |N|`. -/
theorem prodOn_le (hg : GoodScaleS x N k lam) (U : Finset (Fin k)) {n : ℕ}
    (hn : KcShiftTII.isProdOn x N k lam U n) : n ≤ Mx x N := by
  obtain ⟨f, hf, rfl⟩ := hn
  have hle : ((∏ i ∈ U, f i : ℕ) : ℝ) ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
    push_cast
    calc ∏ i ∈ U, (f i : ℝ) ≤ ∏ i ∈ U, Real.exp (2 * lam ((i : ℕ) + 1)) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
            (fun i hi => (mem_markSetS.mp (hf i hi)).2.2.2)
      _ = Real.exp (∑ i ∈ U, 2 * lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
          apply Real.exp_le_exp.mpr
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
            (fun i _ _ => by have := lam_nonneg hg i.2; linarith)
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hle
  exact_mod_cast hle.trans hg.2.2

theorem productsOn_eqS (hg : GoodScaleS x N k lam) (U : Finset (Fin k)) :
    (Finset.Icc 1 (Mx x N)).filter (KcShiftTII.isProdOn x N k lam U) =
      (Finset.Icc 1 (Hx x N)).filter (IsActiveProd lam (Hx x N) (U.map Fin.valEmbedding)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2.trans (Mx_le_Hx x N)⟩, (prodOn_iffS hg U n).mp h3⟩
  · rintro ⟨⟨h1, _⟩, h3⟩
    have h3' := (prodOn_iffS hg U n).mpr h3
    exact ⟨⟨h1, prodOn_le hg U h3'⟩, h3'⟩

/-- `InA` is the set of products of one mark from each `P i` (forked from MinRed.inA_iff_prod). -/
theorem inA_iff_prodS
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j))
    (a : ℕ) :
    KcShiftTII.InA x N k lam a ↔
      ∃ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftTII.markSet x N k lam i) ∧ a = ∏ i, f i := by
  have hinj_of : ∀ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftTII.markSet x N k lam i) →
      Function.Injective f := by
    intro f hf i j hfij
    by_contra hne
    have hd := hdisj i j hne
    have hi := hf i
    rw [hfij] at hi
    exact Finset.disjoint_left.mp hd hi (hf j)
  constructor
  · rintro ⟨hsq, hcard, hone⟩
    have hex : ∀ i : Fin k, ∃ y,
        a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftTII.markSet x N k lam i) = {y} :=
      fun i => Finset.card_eq_one.mp (by convert hone i)
    choose f hf using hex
    have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ KcShiftTII.markSet x N k lam i := by
      intro i
      have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftTII.markSet x N k lam i) := by
        rw [hf i]; exact Finset.mem_singleton_self _
      exact Finset.mem_filter.mp this
    have hinj := hinj_of f (fun i => (hfmem i).2)
    have hsub : Finset.univ.image f ⊆ a.primeFactors := by
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact (hfmem i).1
    have hcardim : (Finset.univ.image f).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have heq : Finset.univ.image f = a.primeFactors :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcardim, hcard])
    refine ⟨f, fun i => (hfmem i).2, ?_⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, ← heq, Finset.prod_image]
    intro y _ z _ hyz
    exact hinj hyz
  · rintro ⟨f, hf, rfl⟩
    have hinj := hinj_of f hf
    have hprime : ∀ i ∈ (Finset.univ : Finset (Fin k)), (f i).Prime :=
      fun i _ => (mem_markSetS.mp (hf i)).2.1
    obtain ⟨hsq, hpf⟩ := KcThm26.MinRed.squarefree_prod_distinct_primes Finset.univ f hprime
      (hinj.injOn)
    refine ⟨hsq, ?_, ?_⟩
    · rw [hpf, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i
      rw [Finset.card_eq_one]
      refine ⟨f i, ?_⟩
      ext y
      rw [hpf, Finset.mem_filter, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, _, rfl⟩, hj⟩
        by_contra hne
        have hji : j ≠ i := fun h => hne (h ▸ rfl)
        exact Finset.disjoint_left.mp (hdisj j i hji) (hf j) hj
      · rintro rfl
        exact ⟨⟨i, Finset.mem_univ _, rfl⟩, hf i⟩

theorem AY_eqS (hg : GoodScaleS x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftTII.markSet x N k lam i) (KcShiftTII.markSet x N k lam j)) (Y : ℕ) :
    KcShiftTII.AY x N k lam Y = AY lam (Hx x N) (Finset.range k) Y := by
  ext a
  unfold KcShiftTII.AY AY
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  rw [inA_iff_prodS hdisj, ← range_eq_mapS, ← prodOn_iffS hg]
  unfold KcShiftTII.isProdOn
  simp only [Finset.mem_univ, forall_const]

theorem max'_map_valS (I : Finset (Fin k)) (hI : I.Nonempty)
    (hI' : (I.map Fin.valEmbedding).Nonempty) :
    (I.map Fin.valEmbedding).max' hI' = ((I.max' hI : Fin k) : ℕ) := by
  apply le_antisymm
  · apply Finset.max'_le
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact Fin.val_le_of_le (I.le_max' i hi)
  · exact (I.map Fin.valEmbedding).le_max' _ (Finset.mem_map_of_mem _ (I.max'_mem hI))

theorem sdiff_mapS (I : Finset (Fin k)) :
    (Finset.univ \ I).map Fin.valEmbedding = Finset.range k \ I.map Fin.valEmbedding := by
  rw [Finset.map_sdiff, range_eq_mapS]

theorem erase_mapS (I : Finset (Fin k)) (i : Fin k) :
    (I.erase i).map Fin.valEmbedding = (I.map Fin.valEmbedding).erase (i : ℕ) := by
  rw [Finset.map_erase]
  rfl

theorem forall_fin_subsetsS (Q : (I : Finset ℕ) → I.Nonempty → Prop) :
    (∀ I : Finset (Fin k), ∀ hI : I.Nonempty, Q (I.map Fin.valEmbedding) (hI.map)) ↔
      (∀ I ∈ (Finset.range k).powerset, ∀ hI : I.Nonempty, Q I hI) := by
  constructor
  · intro h I hIk hI
    have hsub := Finset.mem_powerset.mp hIk
    let J : Finset (Fin k) := Finset.univ.filter (fun i => (i : ℕ) ∈ I)
    have hJ : J.map Fin.valEmbedding = I := by
      ext j
      simp only [J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hj
        exact ⟨⟨j, Finset.mem_range.mp (hsub hj)⟩, hj, rfl⟩
    have hJn : J.Nonempty := by
      obtain ⟨j, hj⟩ := hI
      rw [← hJ] at hj
      obtain ⟨i, hi, _⟩ := Finset.mem_map.mp hj
      exact ⟨i, hi⟩
    obtain ⟨J', hJn', rfl⟩ : ∃ J' : Finset (Fin k), J'.Nonempty ∧ J'.map Fin.valEmbedding = I :=
      ⟨J, hJn, hJ⟩
    exact h J' hJn'
  · intro h I hI
    apply h
    rw [Finset.mem_powerset, ← range_eq_mapS]
    exact Finset.map_subset_map.mpr (Finset.subset_univ I)

end

end KcThm26.CM.KSC
