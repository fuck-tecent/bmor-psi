import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P014
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P016
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P015
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P017
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P018

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Bridge.
Source SHA256 85c81d5039e5e3a366a33d38ea79219583e30f22c21c550a050f66fc9d01f892; Git blob 4d1424f9a90720a0e69f1b428c334b4fa69d2b86.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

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

end SourcePart001

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Lat.
Source SHA256 0a7915456f3eb7f83264a41f96a8b1695cd035969c67cb6792eec37f1e24d1fe; Git blob 5b215a839b446261a478bef1366058fcd27219a9.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart002

/-! H-C1, MinContrShift, part 0: the unlinked operator bound on a position set of arbitrary
radius.  Forked from the verified module Conjectures.Goldbach.ChowlaRelativeUnlinkedOperatorNorm
(sections 4, 5 and 11: reduced_basis_box, lattice_box, lattice_operator, Wgood_coords,
W_theta_operator_bound) and from KcTargetThm26BilinearV2/Minor/Contr/Base.lean (unlinked_main).

Changes: the position box `Wbd D Y` is replaced by an arbitrary finite set `W` of primitive
vectors with `1 ≤ s τ(w) ≤ 16`.  The kernel only links two vectors whose slopes `w₂/τ(w)`
differ by less than `2560 D Y`, so we cut `W` into cells of slope width `4096 D Y`
(KcShiftTII.C1.opBound_banded) and run the lattice argument on two neighbouring cells, where
the lattice coordinate satisfies `|ℓ| ≤ 2097152 Y` (instead of `17280 Y`); the constant
`10 ^ 12` of the reduced basis becomes `10 ^ 13`.  The weight `h(a) conj(h(b))` of
Proposition 6.1 is added at the end. -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

theorem REDUCE_regionK {Yr x y : ℝ} {ℓ h : ℤ} (α : ℝ) (hYpos : 0 < Yr)
    (hx : x = (ℓ : ℝ) / Yr) (_hy : y = (h : ℝ) + (ℓ : ℝ) * α)
    (hl : |(ℓ : ℝ)| ≤ 2097152 * Yr) (h1 : 1 / 16 ≤ y) (h2 : y ≤ 16) :
    x ^ 2 + y ^ 2 ≤ 2097152 ^ 2 + 256 := by
  have hxa : |x| ≤ 2097152 := by
    rw [hx, abs_div, abs_of_pos hYpos, div_le_iff₀ hYpos]; exact hl
  have hx2 : x ^ 2 ≤ 2097152 ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hxa 2
  have hy2 : y ^ 2 ≤ 256 := by nlinarith
  linarith

/-- Bezout completion + size reduction (Lagrange identity) + Cramer. -/
theorem reduced_basis_boxK (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ) (ℓ₁ h₁ : ℤ) (hcop : Int.gcd ℓ₁ h₁ = 1)
    (hup : ((ℓ₁ : ℝ) / (Y : ℝ)) ^ 2 + ((h₁ : ℝ) + (ℓ₁ : ℝ) * α) ^ 2 ≤ 2 / (Y : ℝ))
    (hlow : (Y : ℝ) ^ (-(8 : ℝ) / 5) ≤
      ((ℓ₁ : ℝ) / (Y : ℝ)) ^ 2 + ((h₁ : ℝ) + (ℓ₁ : ℝ) * α) ^ 2) :
    ∃ a b c e : ℤ, a * e - b * c = 1 ∧ ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ∧
      ∀ ℓ h : ℤ, |(ℓ : ℝ)| ≤ 2097152 * (Y : ℝ) → 1 / 16 ≤ (h : ℝ) + (ℓ : ℝ) * α →
        (h : ℝ) + (ℓ : ℝ) * α ≤ 16 →
        |a * ℓ + b * h| ≤ (A' : ℤ) ∧ |c * ℓ + e * h| ≤ (B' : ℤ) := by
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  obtain ⟨Yr, hYr⟩ : ∃ r : ℝ, r = (Y : ℝ) := ⟨_, rfl⟩
  rw [← hYr] at hup hlow hYpos ⊢
  obtain ⟨u1, hu1⟩ : ∃ r : ℝ, r = (ℓ₁ : ℝ) / Yr := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ r : ℝ, r = (h₁ : ℝ) + (ℓ₁ : ℝ) * α := ⟨_, rfl⟩
  rw [← hu1, ← hv1] at hup hlow
  obtain ⟨n1, hn1⟩ : ∃ r : ℝ, r = u1 ^ 2 + v1 ^ 2 := ⟨_, rfl⟩
  rw [← hn1] at hup hlow
  have hn1pos : 0 < n1 := lt_of_lt_of_le (Real.rpow_pos_of_pos hYpos _) hlow
  -- Bezout completion
  obtain ⟨ℓ20, hℓ20⟩ : ∃ r : ℤ, r = -(Int.gcdB ℓ₁ h₁) := ⟨_, rfl⟩
  obtain ⟨h20, hh20⟩ : ∃ r : ℤ, r = Int.gcdA ℓ₁ h₁ := ⟨_, rfl⟩
  have hbez : ℓ₁ * h20 - h₁ * ℓ20 = 1 := by
    have := Int.gcd_eq_gcd_ab ℓ₁ h₁
    rw [hcop] at this
    rw [hℓ20, hh20]; push_cast at this; linarith
  -- size reduction
  obtain ⟨s0, hs0⟩ : ∃ r : ℝ, r = ((ℓ20 : ℝ) / Yr) * u1 + ((h20 : ℝ) + (ℓ20 : ℝ) * α) * v1 :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ r : ℤ, r = round (s0 / n1) := ⟨_, rfl⟩
  obtain ⟨ℓ2, hℓ2⟩ : ∃ r : ℤ, r = ℓ20 - m * ℓ₁ := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ r : ℤ, r = h20 - m * h₁ := ⟨_, rfl⟩
  have hdet2 : ℓ₁ * h2 - h₁ * ℓ2 = 1 := by rw [hℓ2, hh2]; linear_combination hbez
  obtain ⟨u2, hu2⟩ : ∃ r : ℝ, r = (ℓ2 : ℝ) / Yr := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ r : ℝ, r = (h2 : ℝ) + (ℓ2 : ℝ) * α := ⟨_, rfl⟩
  obtain ⟨n2, hn2⟩ : ∃ r : ℝ, r = u2 ^ 2 + v2 ^ 2 := ⟨_, rfl⟩
  have hdetR : u1 * v2 - v1 * u2 = 1 / Yr := by
    have h' : ((ℓ₁ * h2 - h₁ * ℓ2 : ℤ) : ℝ) = 1 := by exact_mod_cast hdet2
    push_cast at h'
    rw [hu1, hv1, hu2, hv2]
    field_simp
    linear_combination h'
  have hinner : u1 * u2 + v1 * v2 = s0 - (m : ℝ) * n1 := by
    rw [hu2, hv2, hℓ2, hh2, hs0, hn1, hu1, hv1]; push_cast; ring
  have hround : |u1 * u2 + v1 * v2| ≤ n1 / 2 := by
    rw [hinner]
    have e1 : s0 - (m : ℝ) * n1 = (s0 / n1 - m) * n1 := by field_simp
    rw [e1, abs_mul, abs_of_pos hn1pos, hm]
    have := mul_le_mul_of_nonneg_right (abs_sub_round (s0 / n1)) hn1pos.le
    linarith
  have hYn1 : Yr * n1 ≤ 2 := by rw [le_div_iff₀ hYpos] at hup; linarith
  have hkey : Yr ^ 2 * (n1 * n2) ≤ 2 := by
    rw [hn1, hn2]; rw [hn1] at hround hYn1
    exact REDUCE_key hYpos hdetR hround hYn1
  have hn2nn : 0 ≤ n2 := by rw [hn2]; positivity
  -- rpow facts
  have hp85 : 0 < Yr ^ ((8 : ℝ) / 5) := Real.rpow_pos_of_pos hYpos _
  have hn1p : 1 ≤ n1 * Yr ^ ((8 : ℝ) / 5) := by
    have hE : Yr ^ (-(8 : ℝ) / 5) = (Yr ^ ((8 : ℝ) / 5))⁻¹ := by
      rw [neg_div, Real.rpow_neg hYpos.le]
    rw [hE] at hlow
    have := mul_le_mul_of_nonneg_right hlow hp85.le
    rwa [inv_mul_cancel₀ hp85.ne'] at this
  have h45 : (Yr ^ ((4 : ℝ) / 5)) ^ 2 = Yr ^ ((8 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have h12 : (Yr ^ ((1 : ℝ) / 2)) ^ 2 = Yr := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]; norm_num
  have hY2n2 : Yr ^ 2 * n2 ≤ 2 * Yr ^ ((8 : ℝ) / 5) := by
    have hY2n2nn : 0 ≤ Yr ^ 2 * n2 := by positivity
    calc Yr ^ 2 * n2 ≤ Yr ^ 2 * n2 * (n1 * Yr ^ ((8 : ℝ) / 5)) := le_mul_of_one_le_right hY2n2nn hn1p
      _ = (Yr ^ 2 * (n1 * n2)) * Yr ^ ((8 : ℝ) / 5) := by ring
      _ ≤ 2 * Yr ^ ((8 : ℝ) / 5) := by gcongr
  have hY2n1 : Yr ^ 2 * n1 ≤ 2 * Yr := by
    calc Yr ^ 2 * n1 = Yr * (Yr * n1) := by ring
      _ ≤ Yr * 2 := by gcongr
      _ = 2 * Yr := by ring
  -- the box
  obtain ⟨RA, hRA⟩ : ∃ r : ℝ, r = Yr ^ 2 * (2097152 ^ 2 + 256) * n2 := ⟨_, rfl⟩
  obtain ⟨RB, hRB⟩ : ∃ r : ℝ, r = Yr ^ 2 * (2097152 ^ 2 + 256) * n1 := ⟨_, rfl⟩
  have hRA0 : 0 ≤ RA := by rw [hRA]; positivity
  have hRB0 : 0 ≤ RB := by rw [hRB]; positivity
  refine ⟨h2, -ℓ2, -h₁, ℓ₁, by linear_combination hdet2, ⌊Real.sqrt RA⌋₊, ⌊Real.sqrt RB⌋₊,
    ?_, ?_, ?_, ?_⟩
  · have hA2 := REDUCE_floor_sqrt_sq hRA0
    apply REDUCE_le_of_sq (Nat.cast_nonneg _) (by positivity)
    rw [mul_pow, h45]
    calc ((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) ^ 2 ≤ RA := hA2
      _ ≤ (10 ^ 13) ^ 2 * Yr ^ ((8 : ℝ) / 5) := by
        rw [hRA]
        calc Yr ^ 2 * (2097152 ^ 2 + 256) * n2 = (2097152 ^ 2 + 256) * (Yr ^ 2 * n2) := by ring
          _ ≤ (2097152 ^ 2 + 256) * (2 * Yr ^ ((8 : ℝ) / 5)) := by gcongr
          _ = ((2097152 ^ 2 + 256) * 2) * Yr ^ ((8 : ℝ) / 5) := by ring
          _ ≤ (10 ^ 13) ^ 2 * Yr ^ ((8 : ℝ) / 5) := by gcongr; norm_num
  · have hB2 := REDUCE_floor_sqrt_sq hRB0
    apply REDUCE_le_of_sq (Nat.cast_nonneg _) (by positivity)
    rw [mul_pow, h12]
    calc ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ) ^ 2 ≤ RB := hB2
      _ ≤ (10 ^ 13) ^ 2 * Yr := by
        rw [hRB]
        calc Yr ^ 2 * (2097152 ^ 2 + 256) * n1 = (2097152 ^ 2 + 256) * (Yr ^ 2 * n1) := by ring
          _ ≤ (2097152 ^ 2 + 256) * (2 * Yr) := by gcongr
          _ = ((2097152 ^ 2 + 256) * 2) * Yr := by ring
          _ ≤ (10 ^ 13) ^ 2 * Yr := by gcongr; norm_num
  · have hA2 := REDUCE_floor_sqrt_sq hRA0
    have hB2 := REDUCE_floor_sqrt_sq hRB0
    apply REDUCE_le_of_sq (by positivity) (by positivity)
    have hprod : RA * RB ≤ (10 ^ 13 * Yr) ^ 2 := by
      rw [hRA, hRB]
      have : Yr ^ 2 * (2097152 ^ 2 + 256) * n2 * (Yr ^ 2 * (2097152 ^ 2 + 256) * n1) =
          (2097152 ^ 2 + 256) ^ 2 * Yr ^ 2 * (Yr ^ 2 * (n1 * n2)) := by ring
      rw [this]
      have hY2 : 0 ≤ Yr ^ 2 := by positivity
      calc (2097152 ^ 2 + 256) ^ 2 * Yr ^ 2 * (Yr ^ 2 * (n1 * n2))
          ≤ (2097152 ^ 2 + 256) ^ 2 * Yr ^ 2 * 2 := by gcongr
        _ = ((2097152 ^ 2 + 256) ^ 2 * 2) * Yr ^ 2 := by ring
        _ ≤ (10 ^ 13) ^ 2 * Yr ^ 2 := by gcongr; norm_num
        _ = (10 ^ 13 * Yr) ^ 2 := by ring
    calc (((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) * ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ)) ^ 2
        = ((⌊Real.sqrt RA⌋₊ : ℕ) : ℝ) ^ 2 * ((⌊Real.sqrt RB⌋₊ : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ RA * RB := mul_le_mul hA2 hB2 (by positivity) hRA0
      _ ≤ (10 ^ 13 * Yr) ^ 2 := hprod
  · intro ℓ h hl hh1 hh2
    obtain ⟨x, hx⟩ : ∃ r : ℝ, r = (ℓ : ℝ) / Yr := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ r : ℝ, r = (h : ℝ) + (ℓ : ℝ) * α := ⟨_, rfl⟩
    rw [← hy] at hh1 hh2
    have hreg := REDUCE_regionK α hYpos hx hy hl hh1 hh2
    have hxy0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have hY2 : 0 ≤ Yr ^ 2 := by positivity
    constructor
    · apply REDUCE_floor_sqrt
      have e1 : (((h2 * ℓ + -ℓ2 * h : ℤ)) : ℝ) = Yr * (x * v2 - y * u2) := by
        rw [hx, hy, hu2, hv2]; push_cast; field_simp; ring
      rw [e1, hRA]
      have hcs := REDUCE_det_sq_le x y u2 v2
      rw [← hn2] at hcs
      calc (Yr * (x * v2 - y * u2)) ^ 2 = Yr ^ 2 * (x * v2 - y * u2) ^ 2 := by ring
        _ ≤ Yr ^ 2 * ((x ^ 2 + y ^ 2) * n2) := by gcongr
        _ ≤ Yr ^ 2 * ((2097152 ^ 2 + 256) * n2) := by gcongr
        _ = Yr ^ 2 * (2097152 ^ 2 + 256) * n2 := by ring
    · apply REDUCE_floor_sqrt
      have e1 : (((-h₁ * ℓ + ℓ₁ * h : ℤ)) : ℝ) = Yr * (u1 * y - v1 * x) := by
        rw [hx, hy, hu1, hv1]; push_cast; field_simp; ring
      rw [e1, hRB]
      have hcs := REDUCE_det_sq_le u1 v1 x y
      rw [← hn1] at hcs
      calc (Yr * (u1 * y - v1 * x)) ^ 2 = Yr ^ 2 * (u1 * y - v1 * x) ^ 2 := by ring
        _ ≤ Yr ^ 2 * (n1 * (x ^ 2 + y ^ 2)) := by gcongr
        _ ≤ Yr ^ 2 * (n1 * (2097152 ^ 2 + 256)) := by gcongr
        _ = Yr ^ 2 * (2097152 ^ 2 + 256) * n1 := by ring

theorem lattice_boxK (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ)
    (hdioph : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α)) :
    ∃ a b c e : ℤ, a * e - b * c = 1 ∧ ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ∧
      ∀ ℓ h : ℤ, |(ℓ : ℝ)| ≤ 2097152 * (Y : ℝ) → 1 / 16 ≤ (h : ℝ) + (ℓ : ℝ) * α →
        (h : ℝ) + (ℓ : ℝ) * α ≤ 16 →
        |a * ℓ + b * h| ≤ (A' : ℤ) ∧ |c * ℓ + e * h| ≤ (B' : ℤ) := by
  obtain ⟨ℓ₁, h₁, hcop, hup, hlow⟩ := short_vector Y hY α hdioph
  exact reduced_basis_boxK Y hY α ℓ₁ h₁ hcop hup hlow

/-- LATOP helper: the unimodular map `(p₁, p₂) ↦ (a p₁ + b p₂, c p₁ + e p₂)` is injective. -/

theorem lattice_operatorK (Y : ℕ) (hY : 1 ≤ Y) (α : ℝ)
    (hdioph : ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * α))
    (W : Finset (ℤ × ℤ)) (κ : ℤ × ℤ → ℤ × ℤ) (hκ : Set.InjOn κ (W : Set (ℤ × ℤ)))
    (hreg : ∀ w ∈ W, |((κ w).1 : ℝ)| ≤ 2097152 * (Y : ℝ) ∧
      1 / 16 ≤ ((κ w).2 : ℝ) + ((κ w).1 : ℝ) * α ∧ ((κ w).2 : ℝ) + ((κ w).1 : ℝ) * α ≤ 16)
    (n : ℤ × ℤ → ℤ × ℤ → ℤ)
    (hn : ∀ w ∈ W, ∀ w' ∈ W, n w w' = (κ w).1 * (κ w').2 - (κ w).2 * (κ w').1) :
    ∃ A' B' : ℕ,
      (A' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((4 : ℝ) / 5) ∧
      (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ^ ((1 : ℝ) / 2) ∧
      (A' : ℝ) * (B' : ℝ) ≤ 10 ^ 13 * (Y : ℝ) ∧
      ∀ ξ : ℝ, OpBound W (fun w w' => eZ ξ (n w w')) (Gbound A' B' ξ) := by
  obtain ⟨a, b, c, e, hdet, A', B', hA, hB, hAB, hbox⟩ := lattice_boxK Y hY α hdioph
  refine ⟨A', B', hA, hB, hAB, fun ξ => ?_⟩
  set μ : ℤ × ℤ → ℤ × ℤ := fun p => (a * p.1 + b * p.2, c * p.1 + e * p.2) with hμ
  have hμinj : Function.Injective μ := LATOP_unimod_injective hdet
  have hf : Set.InjOn (fun w => μ (κ w)) (W : Set (ℤ × ℤ)) := hμinj.comp_injOn hκ
  refine LATOP_opBound_of_injOn W (fun w => μ (κ w)) hf (fun w w' => eZ ξ (n w w'))
    (fun m m' => eZ ξ (m.1 * m'.2 - m.2 * m'.1)) ?_ (Gbound A' B' ξ) ?_
  · intro w hw w' hw'
    simp only [hμ]
    rw [hn w hw w' hw']
    congr 1
    linear_combination (-((κ w).1 * (κ w').2 - (κ w).2 * (κ w').1)) * hdet
  · refine tensor_box_bound A' B' _ ?_ ξ
    intro m hm
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1, h2, h3⟩ := hreg w hw
    exact hbox (κ w).1 (κ w).2 h1 h2 h3

/-! ## Positions, residue classes, cells -/

/-- The admissible positions: primitive, with `1 ≤ s τ(w) ≤ 16`. -/
def PosOK (W : Finset Point) (s r : ℝ) : Prop :=
  ∀ w ∈ W, Int.gcd w.1 w.2 = 1 ∧ 1 ≤ s * tau r w ∧ s * tau r w ≤ 16

/-- The analogue of `Wgood`: the positions of `W` in the class of `v` modulo `d`, with the
Diophantine test (G1). -/
def wgS (W : Finset Point) (Y d : ℕ) (r : ℝ) (v : Point) : Finset Point :=
  W.filter (fun w => (d : ℤ) ∣ (w.1 * v.2 - w.2 * v.1) ∧
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * rrel r w))

theorem mem_wgS {W : Finset Point} {Y d : ℕ} {r : ℝ} {v w : Point} (h : w ∈ wgS W Y d r v) :
    w ∈ W ∧ (d : ℤ) ∣ (w.1 * v.2 - w.2 * v.1) ∧
      ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * (d : ℝ) * rrel r w) := by
  unfold wgS at h
  rw [Finset.mem_filter] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- The slope `w₂ / τ(w)`. -/
def slope (r : ℝ) (w : Point) : ℝ := (w.2 : ℝ) / tau r w

/-- The cell of slope width `4096 D Y`. -/
def cellW (D Y : ℕ) (r : ℝ) (w : Point) : ℤ := ⌊slope r w / (4096 * (D : ℝ) * (Y : ℝ))⌋

/-- Real-variable core of the region bound on two neighbouring cells. -/
theorem region_band_real (s τz τs τw w2 z2 ℓ h d D Y : ℝ)
    (hs : 1 ≤ s) (hsz1 : 1 ≤ s * τz) (hsz2 : s * τz ≤ 16)
    (hsw1 : 1 ≤ s * τw) (hsw2 : s * τw ≤ 16)
    (hD : 1 ≤ D) (hDd : D ≤ d) (hY : 1 ≤ Y)
    (hb : |w2 / τw - z2 / τz| ≤ 8192 * D * Y)
    (hdet : ℓ * d = τz * w2 - z2 * τw)
    (hτw : τw = h * τz + ℓ * d * τs) :
    |ℓ| ≤ 2097152 * Y ∧ 1 / 16 ≤ h + ℓ * (d * (τs / τz)) ∧ h + ℓ * (d * (τs / τz)) ≤ 16 := by
  have hs0 : 0 < s := by linarith
  have hτz : 0 < τz := by nlinarith
  have hτw0 : 0 < τw := by nlinarith
  have hd0 : 0 < d := by linarith
  have hτz16 : τz ≤ 16 := by nlinarith
  have hτw16 : τw ≤ 16 := by nlinarith
  have hrat : h + ℓ * (d * (τs / τz)) = τw / τz := by
    rw [hτw]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hkey : ℓ * d = τz * τw * (w2 / τw - z2 / τz) := by
      rw [hdet]; field_simp
    have hτ : τz * τw ≤ 256 := by nlinarith
    have h1 : |ℓ * d| ≤ 256 * (8192 * D * Y) := by
      rw [hkey, abs_mul, abs_of_pos (mul_pos hτz hτw0)]
      exact mul_le_mul hτ hb (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_of_pos hd0] at h1
    have h2 : 256 * (8192 * D * Y) ≤ 2097152 * Y * d := by nlinarith
    exact le_of_mul_le_mul_right (h1.trans h2) hd0
  · rw [hrat, le_div_iff₀ hτz]; nlinarith
  · rw [hrat, div_le_iff₀ hτz]; nlinarith

/-- Lattice coordinates on a set of positions with slopes in a window of width `8192 D Y`. -/
theorem band_coords {W : Finset Point} {Y D d : ℕ} {s r : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hv : Int.gcd v.1 v.2 = 1) (U : Finset Point) (hU : U ⊆ wgS W Y d r v)
    (hband : ∀ w ∈ U, ∀ z ∈ U, |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ))
    {zs : Point} (hzs : zs ∈ U) :
    (∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((d : ℝ) * rrel r zs))) ∧
    Set.InjOn (kap zs d) (U : Set (ℤ × ℤ)) ∧
    (∀ w ∈ U, |((kap zs d w).1 : ℝ)| ≤ 2097152 * (Y : ℝ) ∧
        1 / 16 ≤ ((kap zs d w).2 : ℝ) + ((kap zs d w).1 : ℝ) * ((d : ℝ) * rrel r zs) ∧
        ((kap zs d w).2 : ℝ) + ((kap zs d w).1 : ℝ) * ((d : ℝ) * rrel r zs) ≤ 16) ∧
    (∀ w ∈ U, ∀ w' ∈ U,
        (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) =
          (kap zs d w).1 * (kap zs d w').2 - (kap zs d w).2 * (kap zs d w').1) := by
  have hd1 : 1 ≤ d := le_trans hD hDd
  have hdpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd1
  have hdne : (d : ℤ) ≠ 0 := hdpos.ne'
  obtain ⟨hzW, hdvz, hdioz⟩ := mem_wgS (hU hzs)
  have hgz := (hW zs hzW).1
  have hD0 := COORDS_det_wstar zs hgz
  have hdvw : ∀ w ∈ U, (d : ℤ) ∣ zs.1 * w.2 - zs.2 * w.1 :=
    fun w hw => dvd_det_of_primitive hv hdvz (mem_wgS (hU hw)).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    rw [← mul_assoc]
    exact hdioz l hl
  · intro w hw w' hw' heq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    simp only [kap] at e1 e2
    have hq : zs.1 * w.2 - zs.2 * w.1 = zs.1 * w'.2 - zs.2 * w'.1 := by
      rw [← Int.ediv_mul_cancel (hdvw w hw), ← Int.ediv_mul_cancel (hdvw w' hw'), e1]
    obtain ⟨a1, a2⟩ := COORDS_decomp zs w hD0
    obtain ⟨b1, b2⟩ := COORDS_decomp zs w' hD0
    refine Prod.ext ?_ ?_
    · linear_combination a1 - b1 + zs.1 * e2 + (wstar zs).1 * hq
    · linear_combination a2 - b2 + zs.2 * e2 + (wstar zs).2 * hq
  · intro w hw
    have hwW := (mem_wgS (hU hw)).1
    obtain ⟨-, hsw1, hsw2⟩ := hW w hwW
    have hb := hband w hw zs hzs
    have hℓ := Int.ediv_mul_cancel (hdvw w hw)
    obtain ⟨a1, a2⟩ := COORDS_decomp zs w hD0
    rw [← hℓ] at a1 a2
    simp only [kap]
    generalize (zs.1 * w.2 - zs.2 * w.1) / (d : ℤ) = ℓ at hℓ a1 a2 ⊢
    generalize w.1 * (wstar zs).2 - w.2 * (wstar zs).1 = h at a1 a2 ⊢
    have a1R : (w.1 : ℝ) = (h : ℝ) * zs.1 + (ℓ : ℝ) * (d : ℝ) * ((wstar zs).1 : ℝ) := by
      exact_mod_cast a1
    have a2R : (w.2 : ℝ) = (h : ℝ) * zs.2 + (ℓ : ℝ) * (d : ℝ) * ((wstar zs).2 : ℝ) := by
      exact_mod_cast a2
    have hℓR : (ℓ : ℝ) * (d : ℝ) = (zs.1 : ℝ) * w.2 - (zs.2 : ℝ) * w.1 := by
      exact_mod_cast hℓ
    have hrrel : rrel r zs = (((wstar zs).1 : ℝ) + r * ((wstar zs).2 : ℝ)) / tau r zs := by
      simp only [rrel, wstar, tau]; push_cast; ring
    rw [hrrel]
    unfold slope at hb
    refine region_band_real s (tau r zs) (((wstar zs).1 : ℝ) + r * ((wstar zs).2 : ℝ))
      (tau r w) (w.2 : ℝ) (zs.2 : ℝ) (ℓ : ℝ) (h : ℝ) (d : ℝ) (D : ℝ) (Y : ℝ)
      hs.1 (hW zs hzW).2.1 (hW zs hzW).2.2 hsw1 hsw2 (by exact_mod_cast hD)
      (by exact_mod_cast hDd) (by exact_mod_cast hY) hb ?_ ?_
    · rw [hℓR]; unfold tau; ring
    · unfold tau; rw [a1R, a2R]; ring
  · intro w hw w' hw'
    have hℓ := Int.ediv_mul_cancel (hdvw w hw)
    have hℓ' := Int.ediv_mul_cancel (hdvw w' hw')
    simp only [kap]
    generalize (zs.1 * w.2 - zs.2 * w.1) / (d : ℤ) = ℓ at hℓ ⊢
    generalize (zs.1 * w'.2 - zs.2 * w'.1) / (d : ℤ) = ℓ' at hℓ' ⊢
    have key : -(w.1 * w'.2 - w.2 * w'.1) = (d : ℤ) *
        (ℓ * (w'.1 * (wstar zs).2 - w'.2 * (wstar zs).1) -
          (w.1 * (wstar zs).2 - w.2 * (wstar zs).1) * ℓ') := by
      linear_combination (w.1 * w'.2 - w.2 * w'.1) * hD0 -
        (w'.1 * (wstar zs).2 - w'.2 * (wstar zs).1) * hℓ +
        (w.1 * (wstar zs).2 - w.2 * (wstar zs).1) * hℓ'
    rw [key, Int.mul_ediv_cancel_left _ hdne]

/-- The minor-arc kernel bound on a set of positions in one slope window (forked from
`ChowlaRUON.W_theta_operator_bound`). -/
theorem band_theta_bound (ψ : ℝ → ℝ) {Kψ : ℝ} (hKψ0 : 0 < Kψ) (hKψ : PsiFourierProp ψ Kψ)
    {W : Finset Point} {Y D d : ℕ} {s r P : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hP : 1 ≤ P) (hPY : 2 * P ≤ (Y : ℝ)) (hD : 1 ≤ D)
    (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16) (hv : Int.gcd v.1 v.2 = 1)
    (U : Finset Point) (hU : U ⊆ wgS W Y d r v)
    (hband : ∀ w ∈ U, ∀ z ∈ U, |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ))
    (θ : ℝ) (hθ : θ ∈ marc P (Y : ℝ)) :
    OpBound U
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := by
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hPpos : (0 : ℝ) < P := by linarith
  rcases U.eq_empty_or_nonempty with hWe | ⟨zs, hzs⟩
  · exact OpBound.of_empty hWe _ _
  obtain ⟨hdioph, hinj, hreg, hnform⟩ := band_coords hW hY hD hDd hs hv U hU hband hzs
  obtain ⟨A', B', hA', hB', hAB', hop⟩ := lattice_operatorK Y hY ((d : ℝ) * rrel r zs) hdioph
    U (kap zs d) hinj hreg
    (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) hnform
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg hYpos.le _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hinvP : 0 < 1 / P := one_div_pos.mpr hPpos
  have hEnn : 0 ≤ 200 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  have hN1 : ∀ ξ : ℝ, |ξ - θ| ≤ (P / 2) / (Y : ℝ) →
      OpBound U (fun w w' => eZ ξ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
        (200 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
          (Real.log (Y : ℝ) + 1)) := by
    intro ξ hξ
    have hv' : |(ξ - θ) * (Y : ℝ)| ≤ P / 2 := by
      rw [abs_mul, abs_of_pos hYpos]
      rw [le_div_iff₀ hYpos] at hξ
      exact hξ
    obtain ⟨q, c, hq1, hq2, hcop, happrox⟩ := minor_arc_dirichlet hP hPY hθ hv'
    have hξeq : θ + (ξ - θ) * (Y : ℝ) / (Y : ℝ) = ξ := by
      rw [mul_div_assoc, div_self hYpos.ne', mul_one]
      ring
    rw [hξeq] at happrox
    exact (hop ξ).mono
      (Gbound_minor (K := 10 ^ 13) (by norm_num) hP hY hA' hB' hAB' hq1 hq2 hcop happrox)
  have hN2 : ∀ ξ : ℝ, OpBound U
      (fun w w' => eZ ξ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ))) (15 * 10 ^ 13 * (Y : ℝ)) :=
    fun ξ => (hop ξ).mono (Gbound_trivial (K := 10 ^ 13) (by norm_num) hY hA' hB' hAB' ξ)
  have hmain := hKψ U
    (fun w w' => (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) (Y : ℝ) θ (P / 2)
    (200 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1))
    (15 * 10 ^ 13 * (Y : ℝ)) hYpos (by linarith) hEnn (by positivity) hN1 hN2
  refine hmain.mono ?_
  refine mul_le_mul_of_nonneg_left ?_ hKψ0.le
  have key : 1 / P ≤ (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) * (Real.log (Y : ℝ) + 1) := by
    nlinarith [mul_nonneg hinvP.le hl, mul_nonneg hy hl]
  have hdiv : 15 * 10 ^ 13 * (Y : ℝ) / (P / 2) = 30 * 10 ^ 13 * (Y : ℝ) * (1 / P) := by
    field_simp
    ring
  rw [hdiv]
  have hYP := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 30 * 10 ^ 13 * (Y : ℝ))
  linarith [hYP]

theorem floor_close {x y : ℝ} (h : |x - y| < 1) : |⌊x⌋ - ⌊y⌋| ≤ 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  rcases abs_lt.mp h with ⟨h5, h6⟩
  have e1 : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < 2 := by push_cast; linarith
  have e2 : (-2 : ℝ) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
  have f1 : ⌊x⌋ - ⌊y⌋ < 2 := by exact_mod_cast e1
  have f2 : -2 < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast e2
  rw [abs_le]; constructor <;> omega

/-- The banded minor-arc kernel bound on all of `wgS`. -/
theorem wg_theta_bound (ψ : ℝ → ℝ) {Kψ : ℝ} (hKψ0 : 0 < Kψ) (hKψ : PsiFourierProp ψ Kψ)
    (hψ0 : ∀ u, 5 ≤ |u| → ψ u = 0)
    {W : Finset Point} {Y D d : ℕ} {s r P : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hP : 1 ≤ P) (hPY : 2 * P ≤ (Y : ℝ)) (hD : 1 ≤ D)
    (hDd : D ≤ d) (hd2 : d < 2 * D) (hs : s ∈ Set.Icc (1 : ℝ) 16) (hv : Int.gcd v.1 v.2 = 1)
    (θ : ℝ) (hθ : θ ∈ marc P (Y : ℝ)) :
    OpBound (wgS W Y d r v)
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (3 * (Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1)))) := by
  set S := wgS W Y d r v with hSdef
  have hYr : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hDr : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hB : (0 : ℝ) < 4096 * (D : ℝ) * (Y : ℝ) := by positivity
  have hτpos : ∀ w ∈ S, 1 / 16 ≤ tau r w := by
    intro w hw
    obtain ⟨-, h1, h2⟩ := hW w (mem_wgS hw).1
    have hs0 : 0 < s := by linarith [hs.1]
    have hτ0 : 0 < tau r w := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0.le hc]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    nlinarith [mul_le_mul_of_nonneg_right hs.2 hτ0.le]
  have hy : 0 ≤ (Y : ℝ) ^ (-(1 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
  have hl : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg hYr
  have hNnn : 0 ≤ Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
      (Real.log (Y : ℝ) + 1)) := by
    have : 0 < 1 / P := one_div_pos.mpr (by linarith)
    positivity
  -- the slope difference is the determinant over `τ τ'`
  have hslope : ∀ w ∈ S, ∀ z ∈ S, slope r w - slope r z =
      -((w.1 * z.2 - w.2 * z.1 : ℤ) : ℝ) / (tau r w * tau r z) := by
    intro w hw z hz
    have h1 := hτpos w hw
    have h2 := hτpos z hz
    have hw0 : tau r w ≠ 0 := by linarith
    have hz0 : tau r z ≠ 0 := by linarith
    unfold slope
    rw [div_sub_div _ _ hw0 hz0]
    congr 1
    unfold tau
    push_cast
    ring
  have hτprod : ∀ w ∈ S, ∀ z ∈ S, 1 / 256 ≤ tau r w * tau r z := by
    intro w hw z hz
    have h1 := hτpos w hw
    have h2 := hτpos z hz
    nlinarith
  have hband : ∀ w ∈ S, ∀ w' ∈ S,
      ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)) ≠ 0 →
      |cellW D Y r w - cellW D Y r w'| ≤ 1 := by
    intro w hw w' hw' hne
    have hψne : ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) ≠ 0 := by
      intro h0; apply hne; rw [h0]; simp
    have hsmall : |((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ))| < 5 := by
      by_contra hc
      exact hψne (hψ0 _ (not_lt.mp hc))
    have hdv : (d : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 :=
      dvd_det_of_primitive hv (mem_wgS hw).2.1 (mem_wgS hw').2.1
    obtain ⟨n, hn⟩ := hdv
    have hd0 : (0 : ℤ) < d := by exact_mod_cast (lt_of_lt_of_le (by norm_num) (le_trans hD hDd) : 0 < d)
    have hq : (-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) = -n := by
      rw [hn, show -((d : ℤ) * n) = (d : ℤ) * (-n) by ring, Int.mul_ediv_cancel_left _ hd0.ne']
    rw [hq] at hsmall
    have hYpos : (0 : ℝ) < (Y : ℝ) := by linarith
    rw [abs_div, abs_of_pos hYpos, div_lt_iff₀ hYpos] at hsmall
    have hdetR : ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ) = (d : ℝ) * (n : ℝ) := by
      rw [hn]; push_cast; ring
    have hdR : (d : ℝ) < 2 * (D : ℝ) := by exact_mod_cast hd2
    have hdR0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    have hn' : |(n : ℝ)| < 5 * (Y : ℝ) := by
      have : |((-n : ℤ) : ℝ)| = |(n : ℝ)| := by push_cast; exact abs_neg _
      rw [← this]; exact hsmall
    have hdet : |((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)| ≤ 10 * (D : ℝ) * (Y : ℝ) := by
      rw [hdetR, abs_mul, abs_of_pos hdR0]
      nlinarith [abs_nonneg (n : ℝ)]
    have hsd : |slope r w - slope r w'| ≤ 2560 * (D : ℝ) * (Y : ℝ) := by
      have hpp : 0 < tau r w * tau r w' := by linarith [hτprod w hw w' hw']
      rw [hslope w hw w' hw', abs_div, abs_neg, abs_of_pos hpp, div_le_iff₀ hpp]
      have hdn := abs_nonneg ((w.1 * w'.2 - w.2 * w'.1 : ℤ) : ℝ)
      nlinarith [hτprod w hw w' hw']
    apply floor_close
    rw [← sub_div, abs_div, abs_of_pos hB, div_lt_one hB]
    nlinarith
  have hloc : ∀ m : ℤ, KcShiftTII.C1.OpBound
      (S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1))
      (fun w w' => ((ψ ((((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ) : ℤ) : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        eZ θ ((-(w.1 * w'.2 - w.2 * w'.1)) / (d : ℤ)))
      (Kψ * (230 * 10 ^ 13 * (Y : ℝ) * (1 / P + (Y : ℝ) ^ (-(1 : ℝ) / 10)) *
        (Real.log (Y : ℝ) + 1))) := by
    intro m
    have hrange : ∀ w ∈ S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1),
        (m : ℝ) ≤ slope r w / (4096 * (D : ℝ) * (Y : ℝ)) ∧
          slope r w / (4096 * (D : ℝ) * (Y : ℝ)) < (m : ℝ) + 2 := by
      intro w hw
      have hc := (Finset.mem_filter.mp hw).2
      have h1 := Int.floor_le (slope r w / (4096 * (D : ℝ) * (Y : ℝ)))
      have h2 := Int.lt_floor_add_one (slope r w / (4096 * (D : ℝ) * (Y : ℝ)))
      unfold cellW at hc
      rcases hc with hc | hc <;> rw [hc] at h1 h2 <;> push_cast at h1 h2 <;>
        constructor <;> linarith
    have hU : S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1) ⊆ wgS W Y d r v :=
      Finset.filter_subset _ _
    have hb : ∀ w ∈ S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1),
        ∀ z ∈ S.filter (fun w => cellW D Y r w = m ∨ cellW D Y r w = m + 1),
        |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ) := by
      intro w hw z hz
      obtain ⟨a1, a2⟩ := hrange w hw
      obtain ⟨b1, b2⟩ := hrange z hz
      have e : slope r w - slope r z =
          (slope r w / (4096 * (D : ℝ) * (Y : ℝ)) - slope r z / (4096 * (D : ℝ) * (Y : ℝ))) *
            (4096 * (D : ℝ) * (Y : ℝ)) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hB]
      have : |slope r w / (4096 * (D : ℝ) * (Y : ℝ)) - slope r z / (4096 * (D : ℝ) * (Y : ℝ))|
          ≤ 2 := by
        rw [abs_le]; constructor <;> linarith
      nlinarith
    exact band_theta_bound ψ hKψ0 hKψ hW hY hP hPY hD hDd hs hv _ hU hb θ hθ
  exact KcShiftTII.C1.opBound_banded S _ _ hNnn (cellW D Y r) hband hloc

end

end KcThm26.CM.KSC

end SourcePart002

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41B.
Source SHA256 31450915dc289949bcae1d99a7d6c252312411abe99f856262ec4b891d6bbdfe; Git blob efabac26a1aec6b53123ed5b31a3e5fe6a7d5d7b.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart003

/-! Lemma 4.1, part B: the function `k(s, d) = K_λ(e^(s+d/2), e^(s-d/2))` (paper p. 24 to 25),
its support (`-1 ≤ s ≤ 4`, `|d| ≤ 10/|Ξ|`) and the bounds for the eighth derivatives of its
slices: `≪ Λ^8` in `s` and `≪ (Λ |Ξ|)^8` in `d`. -/

namespace KcShiftTII.L41

open Complex MeasureTheory

theorem ee_eq (lamv g : ℝ) :
    ee (lamv * g) = Complex.exp (I * ((2 * Real.pi * lamv * g : ℝ) : ℂ)) := by
  unfold ee; congr 1; push_cast; ring

/-- A slice of the archimedean factor. -/
noncomputable def slice (ψ ρ : ℝ → ℝ) (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((ψ (G t) * ρ (H₁ t) * ρ (H₂ t) : ℝ) : ℂ) * ee (lamv * G t)

theorem slice_eq (ψ ρ : ℝ → ℝ) (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) :
    slice ψ ρ lamv G H₁ H₂ = fun t =>
      ((fun v : ℝ => ((ψ v : ℝ) : ℂ)) ∘ G) t * ((fun v : ℝ => ((ρ v : ℝ) : ℂ)) ∘ H₁) t *
        ((fun v : ℝ => ((ρ v : ℝ) : ℂ)) ∘ H₂) t *
        ((fun u : ℝ => Complex.exp (I * (u : ℂ))) ∘ (fun t => 2 * Real.pi * lamv * G t)) t := by
  funext t
  simp only [slice, Function.comp, ee_eq]
  push_cast
  ring

theorem contDiff_ofReal_comp (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => ((f v : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf

/-- The eighth derivative of a slice at a point with bounds for the inner derivatives. -/
theorem slice_bd (ψ ρ : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (Mψ Mρ : ℝ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ)
    (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂) (t D₁ D₂ D₃ : ℝ) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (h3 : 0 ≤ D₃)
    (hGd : ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i G t‖ ≤ D₁ ^ i)
    (hG2 : ∀ i, 1 ≤ i → i ≤ 8 →
      ‖iteratedFDeriv ℝ i (fun u => 2 * Real.pi * lamv * G u) t‖ ≤ D₂ ^ i)
    (hH₁d : ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i H₁ t‖ ≤ D₃ ^ i)
    (hH₂d : ∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i H₂ t‖ ≤ D₃ ^ i) :
    ‖iteratedDeriv 8 (slice ψ ρ lamv G H₁ H₂) t‖ ≤
      ((Nat.factorial 8 : ℝ) * Mψ) * ((Nat.factorial 8 : ℝ) * Mρ) *
        ((Nat.factorial 8 : ℝ) * Mρ) * ((Nat.factorial 8 : ℝ) * 1) * (D₁ + D₃ + D₃ + D₂) ^ 8 := by
  rw [slice_eq, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have cg₁ := contDiff_ofReal_comp ψ hψ
  have cg₂ := contDiff_ofReal_comp ρ hρ
  have cL : ContDiff ℝ (⊤ : ℕ∞) (fun t => 2 * Real.pi * lamv * G t) := contDiff_const.mul hG
  have b1 : Bd ((fun v : ℝ => ((ψ v : ℝ) : ℂ)) ∘ G) 8 ((Nat.factorial 8 : ℝ) * Mψ) D₁ t :=
    Bd.comp cg₁ hG le_rfl (fun i hi => by rw [norm_iteratedFDeriv_ofReal ψ hψ]; exact hψb i hi _)
      hGd hMψ h1
  have b2 : Bd ((fun v : ℝ => ((ρ v : ℝ) : ℂ)) ∘ H₁) 8 ((Nat.factorial 8 : ℝ) * Mρ) D₃ t :=
    Bd.comp cg₂ hH₁ le_rfl (fun i hi => by rw [norm_iteratedFDeriv_ofReal ρ hρ]; exact hρb i hi _)
      hH₁d hMρ h3
  have b3 : Bd ((fun v : ℝ => ((ρ v : ℝ) : ℂ)) ∘ H₂) 8 ((Nat.factorial 8 : ℝ) * Mρ) D₃ t :=
    Bd.comp cg₂ hH₂ le_rfl (fun i hi => by rw [norm_iteratedFDeriv_ofReal ρ hρ]; exact hρb i hi _)
      hH₂d hMρ h3
  have b4 : Bd ((fun u : ℝ => Complex.exp (I * (u : ℂ))) ∘ (fun t => 2 * Real.pi * lamv * G t)) 8
      ((Nat.factorial 8 : ℝ) * 1) D₂ t :=
    Bd.comp contDiff_expI cL le_rfl (fun i _ => by rw [norm_iteratedFDeriv_expI]) hG2
      zero_le_one h2
  have hf8 : (0 : ℝ) ≤ (Nat.factorial 8 : ℝ) := by positivity
  have c1 := cg₁.comp hG
  have c2 := cg₂.comp hH₁
  have c3 := cg₂.comp hH₂
  have c4 := contDiff_expI.comp cL
  have b12 := Bd.mul c1 c2 b1 b2 h1 h3 (by positivity) (by positivity)
  have b123 := Bd.mul (c1.mul c2) c3 b12 b3 (by positivity) h3 (by positivity) (by positivity)
  have b1234 := Bd.mul ((c1.mul c2).mul c3) c4 b123 b4 (by positivity) h2 (by positivity)
    (by positivity)
  exact b1234 8 le_rfl

theorem slice_supp (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ)
    (t : ℝ) (h : slice ψ ρ lamv G H₁ H₂ t ≠ 0) :
    |G t| < 5 ∧ 1 / 2 < H₁ t ∧ H₁ t < 32 ∧ 1 / 2 < H₂ t ∧ H₂ t < 32 := by
  have hne : ψ (G t) * ρ (H₁ t) * ρ (H₂ t) ≠ 0 := by
    intro h0; apply h; simp only [slice, h0, Complex.ofReal_zero, zero_mul]
  have a1 : ψ (G t) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
  have a2 : ρ (H₁ t) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
  have a3 : ρ (H₂ t) ≠ 0 := fun h0 => hne (by rw [h0]; ring)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc; push Not at hc; exact a1 (hψ.2.2.1 _ hc)
  · by_contra hc; push Not at hc; exact a2 (hρ.2.2.2 _ (Or.inl hc))
  · by_contra hc; push Not at hc; exact a2 (hρ.2.2.2 _ (Or.inr hc))
  · by_contra hc; push Not at hc; exact a3 (hρ.2.2.2 _ (Or.inl hc))
  · by_contra hc; push Not at hc; exact a3 (hρ.2.2.2 _ (Or.inr hc))

theorem slice_tsupp (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ)
    (hG : Continuous G) (hH₁ : Continuous H₁) (hH₂ : Continuous H₂) (t : ℝ)
    (ht : t ∈ tsupport (slice ψ ρ lamv G H₁ H₂)) :
    |G t| ≤ 5 ∧ H₁ t ≤ 32 ∧ H₂ t ≤ 32 := by
  have hcl : IsClosed {t : ℝ | |G t| ≤ 5 ∧ H₁ t ≤ 32 ∧ H₂ t ≤ 32} := by
    show IsClosed ({t : ℝ | |G t| ≤ 5} ∩ ({t : ℝ | H₁ t ≤ 32} ∩ {t : ℝ | H₂ t ≤ 32}))
    exact IsClosed.inter (isClosed_le (continuous_abs.comp hG) continuous_const)
      (IsClosed.inter (isClosed_le hH₁ continuous_const) (isClosed_le hH₂ continuous_const))
  have hsub : tsupport (slice ψ ρ lamv G H₁ H₂) ⊆
      {t : ℝ | |G t| ≤ 5 ∧ H₁ t ≤ 32 ∧ H₂ t ≤ 32} := by
    apply closure_minimal _ hcl
    intro y hy
    obtain ⟨a1, -, a3, -, a5⟩ := slice_supp ψ ρ hψ hρ lamv G H₁ H₂ y hy
    exact ⟨a1.le, a3.le, a5.le⟩
  exact hsub ht

/-- The eighth derivative of a slice everywhere, given the inner bounds on the region. -/
theorem slice8 (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Mψ Mρ : ℝ) (hMψ : 0 ≤ Mψ)
    (hMρ : 0 ≤ Mρ) (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ)
    (lamv : ℝ) (G H₁ H₂ : ℝ → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hH₁ : ContDiff ℝ (⊤ : ℕ∞) H₁)
    (hH₂ : ContDiff ℝ (⊤ : ℕ∞) H₂) (D₁ D₂ D₃ : ℝ) (h1 : 0 ≤ D₁) (h2 : 0 ≤ D₂) (h3 : 0 ≤ D₃)
    (hreg : ∀ t, |G t| ≤ 5 → H₁ t ≤ 32 → H₂ t ≤ 32 →
      (∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i G t‖ ≤ D₁ ^ i) ∧
      (∀ i, 1 ≤ i → i ≤ 8 →
        ‖iteratedFDeriv ℝ i (fun u => 2 * Real.pi * lamv * G u) t‖ ≤ D₂ ^ i) ∧
      (∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i H₁ t‖ ≤ D₃ ^ i) ∧
      (∀ i, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i H₂ t‖ ≤ D₃ ^ i)) (t : ℝ) :
    ‖iteratedDeriv 8 (slice ψ ρ lamv G H₁ H₂) t‖ ≤
      ((Nat.factorial 8 : ℝ) * Mψ) * ((Nat.factorial 8 : ℝ) * Mρ) *
        ((Nat.factorial 8 : ℝ) * Mρ) * ((Nat.factorial 8 : ℝ) * 1) * (D₁ + D₃ + D₃ + D₂) ^ 8 := by
  by_cases ht : t ∈ tsupport (slice ψ ρ lamv G H₁ H₂)
  · obtain ⟨r1, r2, r3⟩ := slice_tsupp ψ ρ hψ hρ lamv G H₁ H₂ hG.continuous hH₁.continuous
      hH₂.continuous t ht
    obtain ⟨d1, d2, d3, d4⟩ := hreg t r1 r2 r3
    exact slice_bd ψ ρ hψ.1 hρ.1 Mψ Mρ hMψ hMρ hψb hρb lamv G H₁ H₂ hG hH₁ hH₂ t D₁ D₂ D₃
      h1 h2 h3 d1 d2 d3 d4
  · have h0 : iteratedFDeriv ℝ 8 (slice ψ ρ lamv G H₁ H₂) t = 0 := by
      by_contra hc
      exact ht (support_iteratedFDeriv_subset (𝕜 := ℝ) 8 hc)
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv, h0, norm_zero]
    positivity

/-- `exp` with slope one: all derivatives equal the function. -/
theorem iteratedDeriv_exp2_one (c₁ b₁ c₂ b₂ : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂)) =
      fun t => c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂) := by
  rw [iteratedDeriv_exp2]
  simp

theorem norm_iter_exp2_one (c₁ b₁ c₂ b₂ : ℝ) (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun t => c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂)) t‖ =
      |c₁ * Real.exp (1 * t + b₁) + c₂ * Real.exp (1 * t + b₂)| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp2_one, Real.norm_eq_abs]

theorem le_pow_of_le {c D : ℝ} (hc : c ≤ D) (hD : 1 ≤ D) (i : ℕ) (hi : 1 ≤ i) : c ≤ D ^ i :=
  le_trans hc (le_self_pow₀ hD (by omega))

/-- The function `k`. -/
noncomputable def kk (ψ ρ : ℝ → ℝ) (Ξ lamv : ℝ) (q : ℝ × ℝ) : ℂ :=
  slice ψ ρ lamv (fun s => Ξ * (Real.exp (s + q.2 / 2) - Real.exp (s - q.2 / 2)))
    (fun s => Real.exp (s + q.2 / 2)) (fun s => Real.exp (s - q.2 / 2)) q.1

theorem norm_kk_le (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Ξ lamv : ℝ) (q : ℝ × ℝ) :
    ‖kk ψ ρ Ξ lamv q‖ ≤ 1 := by
  simp only [kk, slice, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have he : ‖ee (lamv * (Ξ * (Real.exp (q.1 + q.2 / 2) - Real.exp (q.1 - q.2 / 2))))‖ = 1 := by
    rw [ee_eq, mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [he, mul_one]
  have a1 := hψ.2.2.2.2 (Ξ * (Real.exp (q.1 + q.2 / 2) - Real.exp (q.1 - q.2 / 2)))
  have a2 := hρ.2.1 (Real.exp (q.1 + q.2 / 2))
  have a3 := hρ.2.1 (Real.exp (q.1 - q.2 / 2))
  rw [abs_of_nonneg a1.1, abs_of_nonneg a2.1, abs_of_nonneg a3.1]
  have := mul_le_mul a1.2 a2.2 a2.1 zero_le_one
  have := mul_le_mul this a3.2 a3.1 (by norm_num)
  linarith

theorem two_abs_le_exp_sub (x : ℝ) : 2 * |x| ≤ |Real.exp x - Real.exp (-x)| := by
  have key : ∀ y : ℝ, 0 ≤ y → 2 * y ≤ Real.exp y - Real.exp (-y) := by
    intro y hy
    have h1 := (Real.self_le_sinh_iff (x := y)).mpr hy
    rw [Real.sinh_eq] at h1
    linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have := key x hx
    exact le_trans this (le_abs_self _)
  · rw [abs_of_nonpos hx]
    have := key (-x) (by linarith)
    rw [neg_neg] at this
    rw [abs_sub_comm]
    exact le_trans this (le_abs_self _)

/-- The support of `k`: `-1 ≤ s ≤ 4` and `|d| ≤ 10/|Ξ|`. -/
theorem kk_supp (ψ ρ : ℝ → ℝ) (hψ : IsCutoff ψ) (hρ : IsRho ρ) (Ξ lamv : ℝ) (hΞ : 10 ≤ |Ξ|)
    (q : ℝ × ℝ) (h : kk ψ ρ Ξ lamv q ≠ 0) :
    -1 ≤ q.1 ∧ q.1 ≤ 4 ∧ |q.2| ≤ 10 / |Ξ| := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := slice_supp ψ ρ hψ hρ lamv _ _ _ q.1 h
  set s := q.1
  set d := q.2
  have e1 : Real.exp (s + d / 2) = Real.exp s * Real.exp (d / 2) := Real.exp_add _ _
  have e2 : Real.exp (s - d / 2) = Real.exp s * Real.exp (-(d / 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have hes : Real.exp s * Real.exp s = Real.exp (s + d / 2) * Real.exp (s - d / 2) := by
    rw [e1, e2]
    have : Real.exp (d / 2) * Real.exp (-(d / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [this]
  have hs0 : 0 < Real.exp s := Real.exp_pos s
  have hs1 : 1 / 2 < Real.exp s := by nlinarith
  have hs2 : Real.exp s < 32 := by nlinarith
  have he1 := Real.exp_one_gt_d9
  refine ⟨?_, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : Real.exp s < Real.exp (-1) := Real.exp_lt_exp.mpr hc
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  · by_contra hc
    push Not at hc
    have h1 : Real.exp 4 < Real.exp s := Real.exp_lt_exp.mpr hc
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    nlinarith
  · have hdiff : Real.exp (s + d / 2) - Real.exp (s - d / 2) =
        Real.exp s * (Real.exp (d / 2) - Real.exp (-(d / 2))) := by rw [e1, e2]; ring
    have hk := two_abs_le_exp_sub (d / 2)
    rw [abs_div, abs_two] at hk
    have hG : |Ξ| * (Real.exp s * |Real.exp (d / 2) - Real.exp (-(d / 2))|) < 5 := by
      rw [abs_mul, hdiff, abs_mul, abs_of_pos hs0] at a1; exact a1
    have hΞ0 : 0 < |Ξ| := by linarith
    rw [le_div_iff₀ hΞ0]
    have h4 : |d| / 2 * |Ξ| ≤ Real.exp s * |Real.exp (d / 2) - Real.exp (-(d / 2))| * |Ξ| := by
      apply mul_le_mul_of_nonneg_right _ hΞ0.le
      have h5 : |d| / 2 ≤ |Real.exp (d / 2) - Real.exp (-(d / 2))| / 2 := by linarith
      have h6 : 0 ≤ |Real.exp (d / 2) - Real.exp (-(d / 2))| := abs_nonneg _
      nlinarith
    nlinarith

end KcShiftTII.L41

end SourcePart003

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.PerronW.
Source SHA256 3f822be2b8a9df88ca459f385945ad160af2dd695d6a38e86317bff3d4005082; Git blob a028f2b18cf2a314638ca939fe56e341d66d0f70.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart004

/-! Copied from KTb (KcTargetThm114SupShortIntervals/Sec10/Bilinear/PerronW.lean): the truncated Perron formula on `Re s = 0` for a finite sum with one
interval `(α x, β x)` per multiplier `x`, with weights.  Built on `KcCor28.perronKernel` and
`KcCor28.perron_truncated_indicator` (Conjectures/Goldbach/KcTargetCor28Bilinear/Perron.lean,
verified on main).  The kernel integral is bounded by `1 + log (max 1 (T ℓ))`, where
`ℓ ≥ log (β/α)`, i.e. `≪ log L` for `T = L^Z`, `ℓ ≤ 2 L`: on `|t| ≤ 1/ℓ` the kernels are
combined into one weight `h(x) = K_x(t) 2π/ℓ`, above `1/ℓ` they are split into the two weights
`α_x^(-it)` and `β_x^(-it)`. -/

namespace KcShiftTII.F

open Complex MeasureTheory Set KcCor28
open scoped Interval Real

/-- The integral of a continuous function with the two Perron-kernel bounds. -/
theorem norm_integral_le_of_kernel_bounds (f : ℝ → ℂ) (hf : Continuous f) (T ℓ B : ℝ)
    (hT : 0 < T) (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (h1 : ∀ t, |t| ≤ T → ‖f t‖ ≤ ℓ / (2 * π) * B)
    (h2 : ∀ t, |t| ≤ T → t ≠ 0 → ‖f t‖ ≤ B / (π * |t|)) :
    ‖∫ t in (-T)..T, f t‖ ≤ (1 + Real.log (max 1 (T * ℓ))) * B := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set t0 := min T (1 / ℓ) with ht0def
  have ht0 : 0 < t0 := lt_min hT (by positivity)
  have ht0T : t0 ≤ T := min_le_left _ _
  have ht0ℓ : t0 ≤ 1 / ℓ := min_le_right _ _
  have hI : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have hsplit : (∫ t in (-T)..T, f t) =
      (∫ t in (-T)..(-t0), f t) + (∫ t in (-t0)..t0, f t) + (∫ t in t0..T, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _),
      intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
  -- the ratio `T / t0`
  have hratio : T / t0 = max 1 (T * ℓ) := by
    rcases le_total T (1 / ℓ) with h | h
    · have : t0 = T := min_eq_left h
      rw [this, div_self hT.ne']
      have : T * ℓ ≤ 1 := by have h' := (le_div_iff₀ hℓ).mp h; linarith
      rw [max_eq_left this]
    · have : t0 = 1 / ℓ := min_eq_right h
      rw [this, div_div_eq_mul_div, div_one]
      have : 1 ≤ T * ℓ := by have h' := (div_le_iff₀ hℓ).mp h; linarith
      rw [max_eq_right this]
  have hM : 1 ≤ T / t0 := by rw [hratio]; exact le_max_left _ _
  have hlogM : 0 ≤ Real.log (T / t0) := Real.log_nonneg hM
  -- middle
  have hmid : ‖∫ t in (-t0)..t0, f t‖ ≤ B / π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -t0) (b := t0)
      (C := ℓ / (2 * π) * B) (f := f) (fun t ht => by
        apply h1
        rw [Set.uIoc_of_le (by linarith)] at ht
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2])
    refine this.trans ?_
    rw [show t0 - -t0 = 2 * t0 by ring, abs_of_pos (by linarith)]
    have : ℓ * t0 ≤ 1 := by have h := (le_div_iff₀ hℓ).mp ht0ℓ; linarith
    calc ℓ / (2 * π) * B * (2 * t0) = (ℓ * t0) * (B / π) := by ring
      _ ≤ 1 * (B / π) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = B / π := one_mul _
  -- right
  have hright : ‖∫ t in t0..T, f t‖ ≤ B / π * Real.log (T / t0) := by
    have hg : IntervalIntegrable (fun t : ℝ => B / π * t⁻¹) volume t0 T := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le ht0T] at hx
      exact (lt_of_lt_of_le ht0 hx.1).ne'
    have := intervalIntegral.norm_integral_le_of_norm_le ht0T
      (Filter.Eventually.of_forall (fun t (ht : t ∈ Set.Ioc t0 T) => by
        have htp : 0 < t := lt_trans ht0 ht.1
        have := h2 t (by rw [abs_of_pos htp]; exact ht.2) htp.ne'
        rw [abs_of_pos htp] at this
        calc ‖f t‖ ≤ B / (π * t) := this
          _ = B / π * t⁻¹ := by field_simp)) hg
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ht0 hT]
  -- left
  have hleft : ‖∫ t in (-T)..(-t0), f t‖ ≤ B / π * Real.log (T / t0) := by
    have hg : IntervalIntegrable (fun t : ℝ => -(B / π) * t⁻¹) volume (-T) (-t0) := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact (lt_of_le_of_lt hx.2 (by linarith)).ne
    have := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ -t0)
      (Filter.Eventually.of_forall (fun t (ht : t ∈ Set.Ioc (-T) (-t0)) => by
        have htn : t < 0 := lt_of_le_of_lt ht.2 (by linarith)
        have := h2 t (by rw [abs_of_neg htn]; linarith [ht.1]) htn.ne
        rw [abs_of_neg htn] at this
        calc ‖f t‖ ≤ B / (π * -t) := this
          _ = -(B / π) * t⁻¹ := by field_simp)) hg
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_inv (by
      rw [Set.uIcc_of_le (by linarith)]; intro h; linarith [h.2])]
    rw [show (-t0) / (-T) = (T / t0)⁻¹ by field_simp, Real.log_inv]
    ring
  rw [hsplit]
  calc ‖(∫ t in (-T)..(-t0), f t) + (∫ t in (-t0)..t0, f t) + (∫ t in t0..T, f t)‖
      ≤ ‖∫ t in (-T)..(-t0), f t‖ + ‖∫ t in (-t0)..t0, f t‖ + ‖∫ t in t0..T, f t‖ :=
        norm_add₃_le
    _ ≤ B / π * Real.log (T / t0) + B / π + B / π * Real.log (T / t0) := by
        linarith
    _ = B / π + (2 / π) * Real.log (T / t0) * B := by ring
    _ ≤ 1 * B + 1 * Real.log (T / t0) * B := by
        have h1' : B / π ≤ 1 * B := by
          rw [div_le_iff₀ hpi]; nlinarith
        have h2' : 2 / π ≤ 1 := by rw [div_le_one hpi]; linarith
        have h3' : (2 / π) * Real.log (T / t0) * B ≤ 1 * Real.log (T / t0) * B := by
          apply mul_le_mul_of_nonneg_right _ hB
          exact mul_le_mul_of_nonneg_right h2' hlogM
        linarith
    _ = (1 + Real.log (max 1 (T * ℓ))) * B := by rw [hratio]; ring

theorem continuous_natCpow (v : ℕ) (hv : 0 < v) :
    Continuous (fun t : ℝ => (v : ℂ) ^ (I * (t : ℂ))) :=
  (continuous_const.mul Complex.continuous_ofReal).const_cpow
    (Or.inl (by exact_mod_cast hv.ne'))

theorem norm_natCpow_It (v : ℕ) (hv : 0 < v) (t : ℝ) : ‖(v : ℂ) ^ (I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hv]
  simp

theorem norm_cexp_I (x : ℝ) : ‖cexp ((x : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- `‖K(t)‖ ≤ 1/(π|t|)`. -/
theorem norm_perronKernel_le_inv_pi {α β t : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (ht : t ≠ 0) :
    ‖perronKernel α β t‖ ≤ 1 / (π * |t|) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  rw [perronKernel_of_ne hα hβ ht, norm_div, norm_denom]
  have htp : 0 < |t| := abs_pos.mpr ht
  have hpi := Real.pi_pos
  have h1 := norm_sub_le (cexp ((-(Real.log α * t) : ℝ) * I)) (cexp ((-(Real.log β * t) : ℝ) * I))
  rw [norm_cexp_I, norm_cexp_I] at h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ π * |t| := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 hp]

/-- One term: the truncated Perron error is at most the minimum of the two bounds. -/
theorem perron_term_err {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hℓαβ : Real.log β - Real.log α ≤ ℓ) (v : ℕ) (hv : 0 < v) (hvα : (v : ℝ) ≠ α)
    (hvβ : (v : ℝ) ≠ β) (T : ℝ) (hT : 0 < T) :
    ‖(∫ t in (-T)..T, perronKernel α β t * (v : ℂ) ^ (I * (t : ℂ))) -
        (if α < v ∧ (v : ℝ) < β then (1 : ℂ) else 0)‖ ≤
      min (2 + Real.log (max 1 (T * ℓ)))
        (1 / (π * T * |Real.log (v / α)|) + 1 / (π * T * |Real.log (v / β)|)) := by
  have hvr : (0 : ℝ) < v := by exact_mod_cast hv
  apply le_min _ (perron_truncated_indicator hα hαβ hvr hvα hvβ hT)
  have hint := norm_integral_le_of_kernel_bounds
    (fun t => perronKernel α β t * (v : ℂ) ^ (I * (t : ℂ)))
    ((continuous_perronKernel hα hαβ).mul (continuous_natCpow v hv)) T ℓ 1 hT hℓ zero_le_one
    (fun t _ => by
      rw [norm_mul, norm_natCpow_It v hv, mul_one, mul_one]
      refine (norm_perronKernel_le_const hα hαβ t).trans ?_
      exact div_le_div_of_nonneg_right hℓαβ (by positivity))
    (fun t _ ht => by
      rw [norm_mul, norm_natCpow_It v hv, mul_one]
      exact norm_perronKernel_le_inv_pi hα hαβ ht)
  have hind : ‖(if α < v ∧ (v : ℝ) < β then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  calc _ ≤ ‖∫ t in (-T)..T, perronKernel α β t * (v : ℂ) ^ (I * (t : ℂ))‖ +
        ‖(if α < v ∧ (v : ℝ) < β then (1 : ℂ) else 0)‖ := norm_sub_le _ _
    _ ≤ (1 + Real.log (max 1 (T * ℓ))) * 1 + 1 := add_le_add hint hind
    _ = 2 + Real.log (max 1 (T * ℓ)) := by ring

/-- The weighted multi-interval Perron formula. -/
theorem perron_weighted {ι : Type*} (s : Finset ι) (v : ι → ℕ) (a : ι → ℕ) (F : ι → ℂ)
    (α β : ℕ → ℝ) (hα : ∀ x, 0 < α x) (hαβ : ∀ x, α x ≤ β x)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓαβ : ∀ x, Real.log (β x) - Real.log (α x) ≤ ℓ)
    (hv : ∀ i ∈ s, 0 < v i) (hvα : ∀ i ∈ s, (v i : ℝ) ≠ α (a i))
    (hvβ : ∀ i ∈ s, (v i : ℝ) ≠ β (a i))
    (T B : ℝ) (hT : 0 < T)
    (hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ x, ‖h x‖ ≤ 1) →
      ‖∑ i ∈ s, h (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ))‖ ≤ B) :
    ‖∑ i ∈ s, (if α (a i) < v i ∧ (v i : ℝ) < β (a i) then F i else 0)‖ ≤
      (1 + Real.log (max 1 (T * ℓ))) * B +
      ∑ i ∈ s, ‖F i‖ * min (2 + Real.log (max 1 (T * ℓ)))
        (1 / (π * T * |Real.log (v i / α (a i))|) + 1 / (π * T * |Real.log (v i / β (a i))|)) := by
  have hpi := Real.pi_pos
  have hB0 : 0 ≤ B := by
    have := hB 0 (by rw [abs_zero]; exact hT.le) (fun _ => 0) (fun _ => by simp)
    simpa using this
  set G : ℝ → ℂ := fun t => ∑ i ∈ s, F i * (perronKernel (α (a i)) (β (a i)) t *
    (v i : ℂ) ^ (I * (t : ℂ))) with hGdef
  have hcont : ∀ i ∈ s, Continuous (fun t : ℝ => perronKernel (α (a i)) (β (a i)) t *
      (v i : ℂ) ^ (I * (t : ℂ))) := fun i hi =>
    (continuous_perronKernel (hα _) (hαβ _)).mul (continuous_natCpow (v i) (hv i hi))
  have hGc : Continuous G := by
    rw [hGdef]
    exact continuous_finsetSum _ (fun i hi => continuous_const.mul (hcont i hi))
  -- decomposition
  set e : ι → ℂ := fun i => (∫ t in (-T)..T, perronKernel (α (a i)) (β (a i)) t *
      (v i : ℂ) ^ (I * (t : ℂ))) - (if α (a i) < v i ∧ (v i : ℝ) < β (a i) then (1 : ℂ) else 0)
    with hedef
  have hdec : ∑ i ∈ s, (if α (a i) < v i ∧ (v i : ℝ) < β (a i) then F i else 0) =
      (∫ t in (-T)..T, G t) - ∑ i ∈ s, F i * e i := by
    rw [hGdef]
    beta_reduce
    rw [intervalIntegral.integral_finsetSum (f := fun i (t : ℝ) => F i *
      (perronKernel (α (a i)) (β (a i)) t * (v i : ℂ) ^ (I * (t : ℂ))))
      (fun i hi => Continuous.intervalIntegrable (continuous_const.mul (hcont i hi)) _ _),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [intervalIntegral.integral_const_mul, hedef]
    beta_reduce
    by_cases hc : α (a i) < v i ∧ (v i : ℝ) < β (a i)
    · rw [if_pos hc, if_pos hc]; ring
    · rw [if_neg hc, if_neg hc]; ring
  rw [hdec]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · apply norm_integral_le_of_kernel_bounds G hGc T ℓ B hT hℓ hB0
    · intro t ht
      set h : ℕ → ℂ := fun x => perronKernel (α x) (β x) t * ((2 * π / ℓ : ℝ) : ℂ) with hhdef
      have hh : ∀ x, ‖h x‖ ≤ 1 := by
        intro x
        rw [hhdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have := (norm_perronKernel_le_const (hα x) (hαβ x) t).trans
          (div_le_div_of_nonneg_right (hℓαβ x) (by positivity) : _ ≤ ℓ / (2 * π))
        calc ‖perronKernel (α x) (β x) t‖ * (2 * π / ℓ) ≤ ℓ / (2 * π) * (2 * π / ℓ) :=
              mul_le_mul_of_nonneg_right this (by positivity)
          _ = 1 := by field_simp
      have hG : G t = ((ℓ / (2 * π) : ℝ) : ℂ) *
          ∑ i ∈ s, h (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ)) := by
        rw [hGdef, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hhdef]
        have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
        have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
        push_cast
        field_simp
      rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB t ht h hh) (by positivity)
    · intro t ht ht0
      set h1 : ℕ → ℂ := fun x => cexp ((-(Real.log (α x) * t) : ℝ) * I) with hh1
      set h2 : ℕ → ℂ := fun x => cexp ((-(Real.log (β x) * t) : ℝ) * I) with hh2
      have hn1 : ∀ x, ‖h1 x‖ ≤ 1 := fun x => by rw [hh1, norm_cexp_I]
      have hn2 : ∀ x, ‖h2 x‖ ≤ 1 := fun x => by rw [hh2, norm_cexp_I]
      have hG : G t = ((∑ i ∈ s, h1 (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ))) -
          ∑ i ∈ s, h2 (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ))) /
            (2 * (π : ℂ) * I * (t : ℂ)) := by
        rw [hGdef, ← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [perronKernel_of_ne (hα _) (lt_of_lt_of_le (hα _) (hαβ _)) ht0, hh1, hh2]
        ring
      rw [hG, norm_div, norm_denom]
      have hS := norm_sub_le (∑ i ∈ s, h1 (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ)))
        (∑ i ∈ s, h2 (a i) * F i * (v i : ℂ) ^ (I * (t : ℂ)))
      have hb1 := hB t ht h1 hn1
      have hb2 := hB t ht h2 hn2
      have htp : 0 < |t| := abs_pos.mpr ht0
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp : 0 ≤ π * |t| := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (hS.trans (add_le_add hb1 hb2)) hp]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (perron_term_err (hα _) (hαβ _) ℓ hℓ (hℓαβ _) (v i)
      (hv i hi) (hvα i hi) (hvβ i hi) T hT) (norm_nonneg _)

end KcShiftTII.F

end SourcePart004

