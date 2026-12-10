import Mathlib
import Conjectures.Goldbach.KcShiftCor149SumOverMultipliersSizeX.Minor.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Step
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Unl
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Bridge
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Num

/-!
# Minor-arc model contraction (`MinContrXStmt`) for size-x shifts

Proves `KcShift148.Minor.minContrX : KcShift148.Minor.MinContrXStmt` uniformly in `|N| <= X / 250`
and `A₀ >= t + 1` by reusing `KcThm26.CM.KSC.moment_stepS` directly with the auxiliary height
`HX x N = N.natAbs * 2 ^ (Nat.floor (5 * x) + 4)`.

For any prime `p > exp(lam 1) > 2`, `p ∣ HX x N ↔ p ∣ N.natAbs`, so `Pj lam (HX x N) i` equals
`markSetX x N k lam i` identically, and `Vj lam (HX x N) i >= 1 / 30` uniformly for `|N| <= x`
by `KcShift148.markSetX_inv_sum_ge`.
-/

namespace KcShift148.Minor

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM KcThm26.CM.KSC KcShift148 Classical

/-- Auxiliary height `|N| * 2 ^ (floor(5 x) + 4)` excluding exactly prime divisors of `|N|`
among odd primes. -/
def HX (x : ℝ) (N : ℤ) : ℕ := N.natAbs * 2 ^ (Nat.floor (5 * x) + 4)

lemma Mx_le_HX {x : ℝ} {N : ℤ} (hN : N ≠ 0) : Mx x N ≤ HX x N := by
  unfold Mx HX
  have hNa : 1 ≤ N.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)
  have h1 : Nat.floor (5 * x) + 1 ≤ 2 ^ (Nat.floor (5 * x) + 4) := by
    have hlt : Nat.floor (5 * x) + 4 < 2 ^ (Nat.floor (5 * x) + 4) := Nat.lt_two_pow_self
    omega
  calc Nat.floor (5 * x) + N.natAbs
      ≤ N.natAbs * Nat.floor (5 * x) + N.natAbs := by
        have : 1 * Nat.floor (5 * x) ≤ N.natAbs * Nat.floor (5 * x) :=
          Nat.mul_le_mul_right _ hNa
        omega
    _ = N.natAbs * (Nat.floor (5 * x) + 1) := by ring
    _ ≤ N.natAbs * 2 ^ (Nat.floor (5 * x) + 4) := Nat.mul_le_mul_left _ h1

lemma four_le_HX {x : ℝ} {N : ℤ} (hN : N ≠ 0) : 4 ≤ HX x N := by
  unfold HX
  have hNa : 1 ≤ N.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hN)
  have hpow : 16 ≤ 2 ^ (Nat.floor (5 * x) + 4) := by
    have : 2 ^ 4 ≤ 2 ^ (Nat.floor (5 * x) + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc 4 ≤ 1 * 16 := by norm_num
    _ ≤ N.natAbs * 2 ^ (Nat.floor (5 * x) + 4) := Nat.mul_le_mul hNa hpow

/-- Good scales for `markSetX`: sanitized scales match `lam`, each scale is at least `2`,
`lam (j + 1) <= lam k`, and full products lie below `floor(5 x) + |N|`. -/
def GoodScaleX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : Prop :=
  (∀ j < k, sc lam j = lam (j + 1)) ∧ (∀ j < k, 2 ≤ lam (j + 1)) ∧
    (∀ j < k, lam (j + 1) ≤ lam k) ∧
    Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ (Mx x N : ℝ)

lemma lam_nonneg_X {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hg : GoodScaleX x N k lam)
    {j : ℕ} (hj : j < k) : 0 ≤ lam (j + 1) := by
  have := hg.2.1 j hj; linarith

lemma exp_two_le_X {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hg : GoodScaleX x N k lam)
    {j : ℕ} (hj : j < k) : Real.exp (2 * lam (j + 1)) ≤ (Mx x N : ℝ) := by
  refine le_trans ?_ hg.2.2.2
  apply Real.exp_le_exp.mpr
  have : lam (j + 1) ≤ ∑ i ∈ Finset.range k, lam (i + 1) :=
    Finset.single_le_sum (f := fun i => lam (i + 1))
      (fun i hi => lam_nonneg_X hg (Finset.mem_range.mp hi))
      (Finset.mem_range.mpr hj)
  linarith

lemma not_dvd_HX_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hg : GoodScaleX x N k lam)
    {j : ℕ} (hj : j < k) {p : ℕ} (hp : p.Prime) (hlo : Real.exp (lam (j + 1)) < (p : ℝ)) :
    ¬ p ∣ HX x N ↔ ¬ p ∣ N.natAbs := by
  have hp2 : ¬ p ∣ 2 ^ (Nat.floor (5 * x) + 4) := by
    intro hd
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hd
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
    have he : (2 : ℝ) < Real.exp (lam (j + 1)) := by
      have h1 := Real.add_one_le_exp (lam (j + 1))
      have := hg.2.1 j hj
      linarith
    have : (p : ℝ) ≤ 2 := by exact_mod_cast hp_le
    linarith
  unfold HX
  rw [hp.dvd_mul]
  tauto

lemma inInt_of_memX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hg : GoodScaleX x N k lam)
    (i : Fin k) {p : ℕ} (hp : p ∈ markSetX x N k lam i) : inIntP lam (HX x N) i p := by
  rw [mem_markSetX] at hp
  obtain ⟨_, hpr, hlo, hhi, hnd⟩ := hp
  have h := hg.1 i i.2
  exact ⟨hpr, (not_dvd_HX_iff hg i.2 hpr hlo).mpr hnd, by rw [h]; exact hlo, by rw [h]; exact hhi⟩

lemma mem_of_inIntX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hg : GoodScaleX x N k lam)
    (i : Fin k) {p : ℕ} (hp : inIntP lam (HX x N) i p) : p ∈ markSetX x N k lam i := by
  obtain ⟨hpr, hnd, hlo, hhi⟩ := hp
  rw [hg.1 i i.2] at hlo hhi
  rw [mem_markSetX]
  have hle_k : lam ((i : ℕ) + 1) ≤ lam k := hg.2.2.1 i i.2
  have hceil : p ≤ Nat.ceil (Real.exp (2 * lam k)) :=
    Nat.cast_le.mp (hhi.trans ((Real.exp_le_exp.mpr (by linarith)).trans (Nat.le_ceil _)))
  exact ⟨⟨hpr.one_lt.le, hceil⟩, hpr, hlo, hhi, (not_dvd_HX_iff hg i.2 hpr hlo).mp hnd⟩

lemma Pj_eqX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0) (hg : GoodScaleX x N k lam)
    (i : Fin k) : Pj lam (HX x N) i = markSetX x N k lam i := by
  ext p
  constructor
  · intro hp
    exact mem_of_inIntX hg i (Finset.mem_filter.mp hp).2
  · intro hp
    have hpm := mem_markSetX.mp hp
    have hpMx : (p : ℝ) ≤ Mx x N := hpm.2.2.2.1.trans (exp_two_le_X hg i.2)
    have h1 : p ∈ Finset.Icc 1 (HX x N) :=
      Finset.mem_Icc.mpr ⟨hpm.1.1, (show p ≤ Mx x N by exact_mod_cast hpMx).trans (Mx_le_HX hN)⟩
    exact Finset.mem_filter.mpr ⟨h1, inInt_of_memX hg i hp⟩

lemma Vj_eqX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0) (hg : GoodScaleX x N k lam)
    (i : Fin k) : KcThm26.CM.Vj lam (HX x N) i = ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ) := by
  unfold KcThm26.CM.Vj
  rw [Pj_eqX hN hg i]

lemma VV_mapX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0) (hg : GoodScaleX x N k lam)
    (U : Finset (Fin k)) :
    KcThm26.CM.VV lam (HX x N) (U.map Fin.valEmbedding) =
      ∏ i ∈ U, ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ) := by
  unfold KcThm26.CM.VV
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _ => Vj_eqX hN hg i)

lemma VV_eqX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0) (hg : GoodScaleX x N k lam) :
    KcThm26.CM.VV lam (HX x N) (Finset.range k) = VmassX x N k lam := by
  rw [← range_eq_mapS, VV_mapX hN hg]
  rfl

lemma prodOn_iffX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hg : GoodScaleX x N k lam)
    (U : Finset (Fin k)) (n : ℕ) :
    isProdOnX x N k lam U n ↔ IsActiveProd lam (HX x N) (U.map Fin.valEmbedding) n := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun j => if h : j < k then f ⟨j, h⟩ else 1, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      simp only [Fin.valEmbedding_apply, i.2, dite_true, Fin.eta]
      exact inInt_of_memX hg i (hf i hi)
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [Fin.valEmbedding_apply, i.2, dite_true, Fin.eta]
  · rintro ⟨g, hg', rfl⟩
    refine ⟨fun i => g i, fun i hi => mem_of_inIntX hg i (hg' i (Finset.mem_map_of_mem _ hi)), ?_⟩
    rw [Finset.prod_map]
    rfl

lemma prodCard_iffX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0)
    (hg : GoodScaleX x N k lam) (m c : ℕ) :
    isProdCardX x N k lam m c ↔ IsProdCard lam (HX x N) (Finset.range k) m c := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun j => if h : j < k then S ⟨j, h⟩ else ∅, ?_, ?_⟩
    · intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      simp only [hj', dite_true]
      have h := hS ⟨j, hj'⟩
      rw [← Pj_eqX hN hg ⟨j, hj'⟩] at h
      exact h
    · rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [i.2, dite_true, Fin.eta]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun i => S i, fun i => ?_, ?_⟩
    · have h := hS i (Finset.mem_range.mpr i.2)
      rw [Pj_eqX hN hg i] at h
      exact h
    · rw [← Fin.prod_univ_eq_prod_range (fun j => ∏ p ∈ S j, p)]

lemma prodOn_le_X {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hg : GoodScaleX x N k lam)
    (U : Finset (Fin k)) {n : ℕ} (hn : isProdOnX x N k lam U n) : n ≤ Mx x N := by
  obtain ⟨f, hf, rfl⟩ := hn
  have hle : ((∏ i ∈ U, f i : ℕ) : ℝ) ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
    push_cast
    calc ∏ i ∈ U, (f i : ℝ) ≤ ∏ i ∈ U, Real.exp (2 * lam ((i : ℕ) + 1)) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
            (fun i hi => (mem_markSetX.mp (hf i hi)).2.2.2.1)
      _ = Real.exp (∑ i ∈ U, 2 * lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
          apply Real.exp_le_exp.mpr
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
            (fun i _ _ => by have := lam_nonneg_X hg i.2; linarith)
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hle
  exact_mod_cast hle.trans hg.2.2.2

lemma productsOn_eqX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0)
    (hg : GoodScaleX x N k lam) (U : Finset (Fin k)) :
    (Finset.Icc 1 (Mx x N)).filter (isProdOnX x N k lam U) =
      (Finset.Icc 1 (HX x N)).filter (IsActiveProd lam (HX x N) (U.map Fin.valEmbedding)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2.trans (Mx_le_HX hN)⟩, (prodOn_iffX hg U n).mp h3⟩
  · rintro ⟨⟨h1, _⟩, h3⟩
    have h3' := (prodOn_iffX hg U n).mpr h3
    exact ⟨⟨h1, prodOn_le_X hg U h3'⟩, h3'⟩

lemma AYX_eqX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hg : GoodScaleX x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (markSetX x N k lam i) (markSetX x N k lam j))
    (Y : ℕ) :
    AYX x N k lam Y = KcThm26.CM.AY lam (HX x N) (Finset.range k) Y := by
  ext a
  unfold AYX KcThm26.CM.AY
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  have hiff : InAX x N k lam a ↔
      ∃ f : Fin k → ℕ, (∀ i, f i ∈ markSetX x N k lam i) ∧ a = ∏ i, f i :=
    ⟨inAX_prod hdisj, fun ⟨f, hf, hEq⟩ => hEq ▸ prod_inAX hdisj hf⟩
  rw [hiff, ← range_eq_mapS, ← prodOn_iffX hg]
  unfold isProdOnX
  simp only [Finset.mem_univ, forall_const]

/-- The position set of the size-x relative model. -/
def wsetX (N : ℤ) (D Y M₁ M₂ : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) : Finset Point :=
  (Finset.Icc (-Wbox) Wbox ×ˢ Finset.Icc (-Wbox) Wbox).filter (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)

/-- The `SMP` parameters attached to `MRX`. -/
def mkPX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ) (M₁ M₂ Y D : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ) : SMP where
  lam := lam
  Jn := KcShiftTII.Jpar x ι
  Rn := KcShiftTII.Rpar x ϱ
  A := A₀
  k := k
  η := η
  ψ := ψ
  H := HX x N
  Jp := Finset.range k
  M := M₁
  N₀ := M₂
  Y := Y
  D := D
  s := s
  t := t₀
  r := r
  Lv := Real.log x
  hw := h
  wbox := wsetX N D Y M₁ M₂ Wbox s t₀ r
  wprim := fun _ hm => (Finset.mem_filter.mp hm).2.1
  wtau := fun _ hm => ⟨(Finset.mem_filter.mp hm).2.2.1, (Finset.mem_filter.mp hm).2.2.2.1⟩

set_option maxHeartbeats 4000000 in
theorem moment_eqX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ)
    (M₁ M₂ Y D : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ) (hN : N ≠ 0)
    (hg : GoodScaleX x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (markSetX x N k lam i) (markSetX x N k lam j)) :
    MRX x N k lam η ψ A₀ h (KcShiftTII.Jpar x ι) (KcShiftTII.Rpar x ϱ) D Y M₁ M₂
        Wbox s t₀ r =
      (mkPX x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h).moment
        (2 * KcShiftTII.Rpar x ϱ) := by
  set P := mkPX x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h with hP
  have hAY : AYX x N k lam Y = P.active := AYX_eqX hg hdisj Y
  have hVV : VmassX x N k lam = KcThm26.CM.VV lam (HX x N) (Finset.range k) := (VV_eqX hN hg).symm
  have hκ : kappaJX x N k lam (KcShiftTII.Jpar x ι) = P.κ := by
    simp only [kappaJX, SMP.κ]
    rw [hVV]
    rfl
  have hZ : ∀ U : Finset (Fin k),
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (isProdOnX x N k lam U) =
        P.productsOn (U.map Fin.valEmbedding) := fun U => productsOn_eqX hN hg U
  have hgood : ∀ cc ρ, goodStateX x N k lam D Y cc ρ ↔ P.good cc ρ := by
    intro cc ρ
    simp only [goodStateX, SMP.good]
    rw [hAY]
    refine and_congr Iff.rfl ?_
    refine Iff.trans ?_ (forall_fin_subsetsS _)
    refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
    have hmax := max'_map_valS I hI hI.map
    have hlamI : lam ((I.max' hI : ℕ) + 1) = P.logScale ((I.max' hI : Fin k) : ℕ) :=
      (hg.1 _ (I.max' hI).2).symm
    have hsd : P.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
      (sdiff_mapS I).symm
    have hVo : KcThm26.CM.VV P.lam P.H ((Finset.univ \ I).map Fin.valEmbedding) =
        ∏ i ∈ Finset.univ \ I, ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ) :=
      VV_mapX hN hg _
    have her : (I.map Fin.valEmbedding).erase ((I.max' hI : Fin k) : ℕ) =
        (I.erase (I.max' hI)).map Fin.valEmbedding := (erase_mapS I _).symm
    rw [hmax, hsd, hVo, ← hlamI]
    apply iff_of_eq
    congr 2
    rw [hZ, hZ]
    ext T
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [SMP.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hC : (Finset.Icc 1 (8 * D * Y)).filter
      (isProdCardX x N k lam (KcShiftTII.Jpar x ι + 1)) = P.cset := by
    ext cc
    simp only [SMP.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iffX hN hg _ cc)
  have hstates : relStatesX x N k lam (KcShiftTII.Jpar x ι) D Y M₁ M₂ Wbox s t₀ r =
      P.states := by
    unfold relStatesX SMP.states
    rw [hC]
    exact Finset.filter_congr (fun u _ => hgood u.2 _)
  unfold MRX SMP.moment
  apply Finset.sum_congr
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, hstates]
    refine and_congr_right (fun _ => ?_)
    simp only [validLoopX, SMP.allowed, hAY]
    have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * KcShiftTII.Rpar x ϱ + 1)) = 0 :=
      Fin.ext (by simp)
    rw [hzero]
    exact Iff.rfl
  intro γ _
  rw [hκ]
  apply congrArg (fun a : ℂ => (P.κ : ℂ) *
    (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [SMP.edge, hVV]
  rfl

set_option maxHeartbeats 4000000 in
theorem minContrX : MinContrXStmt := by
  intro θ₂ ζ ι ϱ t E₀ k hMP hE₀ hE₀t hιk hk1 η ψ hη hψ
  obtain ⟨hθ₂, _hθ₂', _hθζ, _hζ, _hι, hιϱ, hϱ⟩ := hMP
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  have hϱ0 : 0 < ϱ := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨Cu, hCu, hUn⟩ := unlinked_mainS (k := k) η hηb ψ hψs hψ0
  set K2 : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k with hK2
  set K1 : ℝ := 6 * Cu + 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) + 108 * K2 ^ 2 + 1
    with hK1def
  have hg0 : 0 < t - E₀ := by linarith
  have hev : ∀ᶠ L : ℝ in Filter.atTop, 240 ≤ L ∧ K1 ≤ L ^ (t - E₀) ∧
      2 * (k : ℝ) + 1 ≤ L ^ (1 - ϱ) ∧ 5 ≤ L ^ (1 - θ₂) ∧ 40 ≤ 10 * Real.log L :=
    (Filter.eventually_ge_atTop 240).and (((tendsto_rpow_atTop hg0).eventually_ge_atTop K1).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop _).and
      (((tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop 5).and
      ((Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 10)).eventually_ge_atTop
        40))))
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨1, one_pos, max 3 (Real.exp (max L0 240)), le_max_left _ _, ?_⟩
  intro x hx N hN A₀ lam hA₀pos htA hF M₁ M₂ Y D hMR h hh s t₀ r hs1 hs16 ht1 ht2 hr0 hr1
  have hs : s ∈ Set.Icc (1 : ℝ) 16 := ⟨hs1, hs16⟩
  have ht₀ : t₀ ∈ Set.Icc (1 : ℝ) 2 := ⟨ht1, ht2⟩
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0, hr1.le⟩
  have hA0 : 0 ≤ A₀ := hA₀pos.le
  set Bm : ℝ := 10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) with hBm
  have hBm10 : 10 ≤ Bm := by rw [hBm]; linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hxe : Real.exp (max L0 240) ≤ x := (le_max_right _ _).trans hx
  set L := Real.log x with hLdef
  have hLge : max L0 240 ≤ L := by
    rw [hLdef, ← Real.log_exp (max L0 240)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨hL240, hK1, hc3, hc4, hc5⟩ := hL0 L ((le_max_left _ _).trans hLge)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hxL : Real.exp L = x := Real.exp_log hx0
  have hx1 : 1 ≤ x := by
    rw [← hxL]; exact Real.one_le_exp (by linarith)
  -- Family properties
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h40 : 40 ≤ lam 1 := by
    have h10 : 10 * Real.log L ≤ Bm * Real.log L :=
      mul_le_mul_of_nonneg_right hBm10 hlogL0
    exact (hc5.trans h10).trans hF.1
  have hsmall : 2 * Real.log x * Real.exp (-lam 1) ≤ 1 / 120 := by
    have h2log : 2 * Real.log L ≤ lam 1 := by
      have : 2 * Real.log L ≤ Bm * Real.log L :=
        mul_le_mul_of_nonneg_right (by linarith) hlogL0
      exact this.trans hF.1
    have hexp_neg : Real.exp (-lam 1) ≤ (L ^ 2)⁻¹ := by
      calc Real.exp (-lam 1) ≤ Real.exp (-(2 * Real.log L)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (2 * Real.log L))⁻¹ := Real.exp_neg _
        _ = (Real.exp ((2 : ℕ) * Real.log L))⁻¹ := by norm_num
        _ = ((Real.exp (Real.log L)) ^ 2)⁻¹ := by rw [Real.exp_nat_mul]
        _ = (L ^ 2)⁻¹ := by rw [Real.exp_log hLpos]
    have h2L : 2 * L * (L ^ 2)⁻¹ = 2 / L := by field_simp
    calc 2 * Real.log x * Real.exp (-lam 1)
        = 2 * L * Real.exp (-lam 1) := rfl
      _ ≤ 2 * L * (L ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hexp_neg (by linarith)
      _ = 2 / L := h2L
      _ ≤ 1 / 120 := by rw [div_le_div_iff₀ hLpos (by norm_num)]; linarith
  obtain ⟨hmono, hseven, hsum⟩ := fam_facts hk1 h40 hF.2.2
  have hlamk : lam k ≤ L ^ θ₂ := hF.2.1
  have hLθ1 : 1 ≤ L ^ θ₂ := Real.one_le_rpow hL1 hθ₂.le
  have hLθ : 5 * L ^ θ₂ ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc4 (Real.rpow_nonneg hLpos.le θ₂)
    rwa [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
  have hfl : 5 * x - 1 ≤ (Nat.floor (5 * x) : ℝ) := by
    have := Nat.lt_floor_add_one (5 * x); linarith
  have hMx4 : 4 * x ≤ (Mx x N : ℝ) := by
    unfold Mx; push_cast
    have := (Nat.cast_nonneg (α := ℝ) N.natAbs)
    linarith
  have hgs : GoodScaleX x N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
    · have hcond : ∀ i < j, 2 * lam (i + 1) ≤ lam (j + 1) := by
        intro i hi
        have h7 := hseven (i + 1) (j + 1) (by omega) (by omega) (by omega)
        have hp := hmono (i + 1) (by omega) (by omega)
        linarith
      unfold sc
      split_ifs with h
      · rfl
      · exact (h hcond).elim
    · have := hmono (j + 1) (by omega) (by omega); linarith
    · rcases eq_or_lt_of_le (show j + 1 ≤ k by omega) with heq | hlt
      · rw [heq]
      · have h7 := hseven (j + 1) k (by omega) hlt le_rfl
        have hp := hmono (j + 1) (by omega) (by omega)
        linarith
    · calc Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ Real.exp L :=
            Real.exp_le_exp.mpr (by linarith)
        _ = x := hxL
        _ ≤ (Mx x N : ℝ) := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (markSetX x N k lam i) (markSetX x N k lam j) :=
    fun i j hij => markSetX_disjoint hF (by linarith) (by linarith) hij
  -- Scale `Y` and `|N| <= x` from `MinorRangesX`
  obtain ⟨_, _, _, hM12le, hNle, hY1, hAYne, hD1, _, _⟩ := hMR
  have hNx : (N.natAbs : ℝ) ≤ x := by linarith
  obtain ⟨a, ha⟩ := hAYne
  unfold AYX at ha
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := inAX_prod hdisj haY.2
  have hfm := fun i => mem_markSetX.mp (hf i)
  have ha_up : (a : ℝ) ≤ Real.exp (L - 1) := by
    have hle : (a : ℝ) ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
      rw [hfa]; push_cast
      calc ∏ i, (f i : ℝ) ≤ ∏ i : Fin k, Real.exp (2 * lam ((i : ℕ) + 1)) :=
            Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hfm i).2.2.2.1)
        _ = _ := (Real.exp_sum _ _).symm
    rw [Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hle
    exact hle.trans (Real.exp_le_exp.mpr (by linarith))
  have hYa : (Y : ℝ) ≤ a := by exact_mod_cast haIcc.1
  have haY4 : (a : ℝ) ≤ 4 * Y := by exact_mod_cast haIcc.2
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1
  have hlogY : Real.log Y + 1 ≤ L := by
    have := Real.log_le_log hYpos (hYa.trans ha_up)
    rw [Real.log_exp] at this
    linarith
  have hYx : (Y : ℝ) ≤ x := by
    calc (Y : ℝ) ≤ Real.exp (L - 1) := hYa.trans ha_up
      _ ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith)
      _ = x := hxL
  have hYH : 4 * Y ≤ HX x N := by
    have : ((4 * Y : ℕ) : ℝ) ≤ (Mx x N : ℝ) := by push_cast; linarith
    exact (by exact_mod_cast this : 4 * Y ≤ Mx x N).trans (Mx_le_HX hN)
  have hYlo : L ^ (Bm - 1) ≤ Y := by
    have hk0' : 0 < k := by omega
    have hdvd : f ⟨0, hk0'⟩ ∣ a := by
      rw [hfa]; exact Finset.dvd_prod_of_mem f (Finset.mem_univ _)
    have hapos : 0 < a := by
      rw [hfa]; exact Finset.prod_pos (fun i _ => (hfm i).2.1.pos)
    have hle : (f ⟨0, hk0'⟩ : ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd hapos hdvd
    have hlt : Real.exp (lam 1) < (f ⟨0, hk0'⟩ : ℝ) := by simpa using (hfm ⟨0, hk0'⟩).2.2.1
    have hexp : L ^ Bm ≤ Real.exp (lam 1) := by
      rw [Real.rpow_def_of_pos hLpos]
      apply Real.exp_le_exp.mpr
      have := hF.1
      linarith
    have hsplit : L ^ Bm = L ^ (Bm - 1) * L := by
      rw [← Real.rpow_add_one hLpos.ne']; ring_nf
    have hp := Real.rpow_nonneg hLpos.le (Bm - 1)
    nlinarith
  -- Parameters of `SMP`
  set Wbox : ℤ := KcShiftTII.Wpar (KcShiftTII.Rpar x ϱ) D Y
  set P := mkPX x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h with hPdef
  have hH4 : 4 ≤ P.H := four_le_HX hN
  have hsc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ KcThm26.CM.Vj P.lam P.H j := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    change (1 : ℝ) / 30 ≤ KcThm26.CM.Vj lam (HX x N) j
    rw [Vj_eqX hN hgs ⟨j, hjk⟩]
    exact markSetX_inv_sum_ge hF hBm10 (by linarith) hN hNx h40 hsmall ⟨j, hjk⟩
  have hfs : lam 1 ≤ P.firstScale := by
    have hne : P.Jp.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    simp only [SMP.firstScale, hne, ↓reduceDIte]
    apply Finset.le_inf'
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hgs.1 j hjk]
    exact hmono (j + 1) (by omega) (by omega)
  have hfsB : Bm * Real.log L ≤ P.firstScale := hF.1.trans hfs
  have hL6 : 6 ≤ P.Lv := by show 6 ≤ L; linarith
  have hP1 : 1 ≤ P.level := Real.one_le_rpow hL1 hA0
  have h40' : 40 ≤ P.firstScale := h40.trans hfs
  -- Unlinked step
  have hY10 : L ^ (10 * A₀) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have e1 : L ^ (A₀ + 1) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
    rw [Real.rpow_add_one hLpos.ne'] at e1
    have := Real.rpow_nonneg hLpos.le A₀
    nlinarith
  have hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E₀) / 3) := by
    intro d _ hDd hd2 v hv'
    refine (hUn lam (HX x N) hH4 (Finset.range k) (Finset.card_range k) hv P.wbox s r
      (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs Y D d (L ^ A₀) hY1 hP1 hPY hD1 hDd hd2
      v hv' h hh).mono ?_
    have h6 : 6 * Cu ≤ K1 := by
      have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; linarith
    exact absorb_unlS (by linarith) hCu htA hA0 hY10 hlogY (by linarith)
  -- Raw and major savings
  have hR : (P.R : ℝ) ≤ L ^ ϱ := R_leS hL1 hϱ0.le
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hm : (((P.k * (2 * P.R) : ℕ)) : ℝ) ≤ 2 * k * L ^ ϱ := by
    push_cast
    show (k : ℝ) * (2 * (P.R : ℝ)) ≤ _
    nlinarith
  have hm1 : (((P.k * (2 * P.R) : ℕ)) : ℝ) + 1 ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hLpos.le ϱ)
    rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
    nlinarith
  have hsl : L ^ (ι * k) ≤ (P.slotNumber : ℝ) := by
    show L ^ (ι * k) ≤ (((KcShiftTII.Jpar x ι + 1) ^ k : ℕ) : ℝ)
    have hJ : L ^ ι ≤ (KcShiftTII.Jpar x ι : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    push_cast
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ k
  have hraw := raw_numS (k := k) (t := t) hL1 hm (Nat.cast_nonneg _) hm1 hsl (by linarith) hfsB
    (by rw [hBm]; linarith)
  have hraw' : P.rawSaving (P.k * (2 * P.R)) ≤ (2 * k + 100) * L ^ (-2 * t) := hraw
  have hraw0 : 0 ≤ P.rawSaving (P.k * (2 * P.R)) := by unfold SMP.rawSaving; positivity
  have hK1a : 1 ≤ K1 := by
    have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
    have : 0 ≤ 108 * K2 ^ 2 := by positivity
    rw [hK1def]; linarith
  have hgt : t - E₀ ≤ 2 * t := by linarith
  have hL2t : K1 ≤ L ^ (2 * t) := hK1.trans (Real.rpow_le_rpow_of_exponent_le hL1 hgt)
  have hraw1 : P.rawSaving (P.k * (2 * P.R)) ≤ 1 := by
    refine hraw'.trans ?_
    have hkk : 2 * (k : ℝ) + 100 ≤ L ^ (2 * t) := by
      refine le_trans ?_ hL2t
      have : 0 ≤ ((180 : ℝ) ^ k) ^ 2 := by positivity
      have h1 : 1 ≤ ((180 : ℝ) ^ k) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; nlinarith
    have e : L ^ (2 * t) * L ^ (-2 * t) = 1 := by
      rw [← Real.rpow_add hLpos]; simp
    have := Real.rpow_pos_of_pos hLpos (-2 * t)
    nlinarith
  have hrawRC : ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
      ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R)))) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    have hc : (0 : ℝ) ≤ (180 : ℝ) ^ k := by positivity
    have hrl := Real.rpow_pos_of_pos hLpos (-2 * t)
    calc ((180 : ℝ) ^ P.k * P.rawSaving (P.k * (2 * P.R))) *
          ((180 : ℝ) ^ P.k * (33 + P.rawSaving (P.k * (2 * P.R))))
        ≤ ((180 : ℝ) ^ k * ((2 * k + 100) * L ^ (-2 * t))) * ((180 : ℝ) ^ k * 34) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hraw' hc)
            (mul_le_mul_of_nonneg_left (by linarith) hc) (by positivity) (by positivity)
      _ = (36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100)) / 36 * L ^ (-2 * t) := by ring
      _ ≤ K1 / 36 * L ^ (-2 * t) := by
          apply mul_le_mul_of_nonneg_right _ hrl.le
          have : 0 ≤ 108 * K2 ^ 2 := by positivity
          rw [hK1def]; linarith
  have hmaj := maj_numS (k := k) (K2 := K2) (A := A₀) (B := Bm) (t := t) (Y := Y)
    (fs := P.firstScale) hL1 (by positivity) hA0 (Nat.cast_nonneg _) hm1 hfsB hYlo
    (by rw [hBm]; linarith) (by rw [hBm]; linarith)
  have hmajRC : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
        (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    refine hmaj.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
    have : 0 ≤ 36 * 34 * ((180 : ℝ) ^ k) ^ 2 * (2 * k + 100) := by positivity
    rw [hK1def]; linarith
  have hbound := moment_stepS P (E := E₀) hH4 hsc hv hηb hψe hψb hh hψ0 hL6 hP1 hYH h40' hun
    hrawRC hmajRC
  dsimp only
  rw [moment_eqX η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hN hgs hdisj, one_mul]
  refine hbound.trans (le_of_eq ?_)
  show L ^ (-((2 * KcShiftTII.Rpar x ϱ : ℕ) : ℝ) * E₀) = _
  push_cast
  ring_nf

end

end KcShift148.Minor
