import Mathlib
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Minor.Defs
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.RawOpS
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Unl
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Bridge
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Num

/-!
# Sharp minor-arc model contraction (`MinContrXStmt`) for size-x shifts

Proves `KcShift148.Minor.minContrX : KcShift148.Minor.MinContrXStmt` uniformly in `|N| <= X / 250`
under `2 * t < ι * k ∧ t + ϱ < ι * k` by reusing `KcThm26.CM.KcShiftSharp.moment_step_sharp`
directly with the auxiliary height `HX x N = N.natAbs * 2 ^ (Nat.floor (5 * x) + 4)`.

For any prime `p > exp(lam 1) > 2`, `p ∣ HX x N ↔ p ∣ N.natAbs`, so `Pj lam (HX x N) i` equals
`markSetX x N k lam i` identically, and `Vj lam (HX x N) i >= 1 / 30` uniformly for `|N| <= x`
by `KcShift148.markSetX_inv_sum_ge`.
-/

namespace KcShift148.Minor

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM KcThm26.CM.KSC KcThm26.CM.KcShiftSharp KcShift148 Classical

local instance (P : KcThm26.CM.KcShiftSharp.SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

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

/-- The sharp `SMP` parameters attached to `MRX`. -/
def mkPX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ) (M₁ M₂ Y D : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ) : KcThm26.CM.KcShiftSharp.SMP where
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
    simp only [kappaJX, KcThm26.CM.KcShiftSharp.SMP.κ]
    rw [hVV]
    rfl
  have hZ : ∀ U : Finset (Fin k),
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (isProdOnX x N k lam U) =
        P.productsOn (U.map Fin.valEmbedding) := fun U => productsOn_eqX hN hg U
  have hgood : ∀ cc ρ, goodStateX x N k lam D Y cc ρ ↔ P.good cc ρ := by
    intro cc ρ
    simp only [goodStateX, KcThm26.CM.KcShiftSharp.SMP.good]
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
    rw [KcThm26.CM.KcShiftSharp.SMP.exceptional, her, ← hlamI]
    exact Iff.rfl
  have hC : (Finset.Icc 1 (8 * D * Y)).filter
      (isProdCardX x N k lam (KcShiftTII.Jpar x ι + 1)) = P.cset := by
    ext cc
    simp only [KcThm26.CM.KcShiftSharp.SMP.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iffX hN hg _ cc)
  have hstates : relStatesX x N k lam (KcShiftTII.Jpar x ι) D Y M₁ M₂ Wbox s t₀ r =
      P.states := by
    unfold relStatesX KcThm26.CM.KcShiftSharp.SMP.states
    rw [hC]
    exact Finset.filter_congr (fun u _ => hgood u.2 _)
  unfold MRX KcThm26.CM.KcShiftSharp.SMP.moment
  apply Finset.sum_congr
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, hstates]
    refine and_congr_right (fun _ => ?_)
    simp only [validLoopX, KcThm26.CM.KcShiftSharp.SMP.allowed, hAY]
    have hzero : (⟨0, Nat.succ_pos _⟩ : Fin (2 * KcShiftTII.Rpar x ϱ + 1)) = 0 :=
      Fin.ext (by simp)
    rw [hzero]
    exact Iff.rfl
  intro γ _
  rw [hκ]
  apply congrArg (fun a : ℂ => (P.κ : ℂ) *
    (∏ p ∈ ChowlaRMC.pathPrimes γ, ((1 : ℝ) : ℂ) / ((p : ℂ) + 1)) * a)
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [KcThm26.CM.KcShiftSharp.SMP.edge, hVV]
  rfl

set_option maxHeartbeats 1800000 in
private theorem moment_step_sharpX (P : KcThm26.CM.KcShiftSharp.SMP) {E : ℝ} (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j)
    (hηb : ∀ u, 0 ≤ P.η u ∧ P.η u ≤ 1) (hψe : ∀ u, P.ψ (-u) = P.ψ u)
    (hψb : ∀ u, 0 ≤ P.ψ u ∧ P.ψ u ≤ 1) (hh : ∀ a, ‖P.hw a‖ ≤ 1) (hψ0 : ∀ u, 5 ≤ |u| → P.ψ u = 0)
    (hL : 6 ≤ P.Lv) (hP : 1 ≤ P.level) (hYH : 4 * P.Y ≤ P.H)
    (hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E) / 3))
    (hraw : weightedBound P.weight (P.offMatrix (rawH P.hw P.ψ P.Y) (P.k * (2 * P.R)))
      (P.Lv ^ (-E) / 3))
    (hmajRC : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
        (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E) / 6) ^ 2) :
    ‖P.moment (2 * P.R)‖ ≤ P.Lv ^ (-((2 * P.R : ℕ) : ℝ) * E) := by
  let m := P.k * (2 * P.R)
  have hJ := sc.card
  have hV : 0 < VV P.lam P.H P.Jp :=
    Finset.prod_pos (fun j hj => lt_of_lt_of_le (by norm_num) (hv j hj))
  have hl0 : 0 ≤ P.level := by linarith
  let Q := 16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 * ((m : ℝ) + 1) ^ P.k
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hl0 3)) (by positivity)
  have hMs : 0 ≤ P.majorSaving := by unfold KcThm26.CM.KcShiftSharp.SMP.majorSaving; positivity
  have hLpos : 0 < P.Lv := by linarith
  have hdiag := P.global_unlinked_bound m hH sc.dOne hJ hV
    (div_nonneg (Real.rpow_nonneg hLpos.le _) (by norm_num)) hun
  have hmj := P.off_schur (majH_symm P.hw hψe P.level P.Y) m hH (R := Q * P.majorSaving) (C := Q)
    (mul_nonneg hQ hMs) hQ
    (fun x => P.major_rows m x hH sc hηb hψb hYH hP hv Finset.Nonempty _ hMs
      (Or.inr ⟨fun _ h => h, le_rfl⟩) hh hψ0) (fun x => by
      have hall := P.major_rows m x hH sc hηb hψb hYH hP hv
        (fun _ => True) 1 zero_le_one (Or.inl le_rfl) hh hψ0
      rw [mul_one] at hall
      refine le_trans ?_ hall
      apply Finset.sum_le_sum
      intro y _
      split
      · exact le_rfl
      · rename_i hf
        exact (hf trivial).elim)
  have hB0 : 0 ≤ P.Lv ^ (-E) := Real.rpow_nonneg hLpos.le _
  have habs_maj : 2 * (Real.sqrt (Q * P.majorSaving) * Real.sqrt Q) ≤ P.Lv ^ (-E) / 3 := by
    rw [← Real.sqrt_mul (mul_nonneg hQ hMs)]
    have h1 := Real.sqrt_le_sqrt hmajRC
    rw [Real.sqrt_sq (by positivity)] at h1
    change Real.sqrt (Q * P.majorSaving * Q) ≤ P.Lv ^ (-E) / 6 at h1
    linarith
  have hm' := P.weighted_bound_mono _ hmj habs_maj
  have hstep : weightedBound P.weight (P.matrix m) (P.Lv ^ (-E)) :=
    P.weighted_bound_mono _ (P.full_from_three m hdiag hraw hm') (by linarith)
  exact P.moment_bound_of_contraction hH hJ hV E (2 * P.R) (by linarith) hstep

private theorem family_pow_leX {k : ℕ} {lam : ℕ → ℝ}
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))
    (d m : ℕ) (hm : 1 ≤ m) (hmd : m + d ≤ k) :
    lam m ≤ (1 / 7 : ℝ) ^ d * lam (m + d) := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    have h7m := h7 m hm (by omega)
    have hstep := ih (m + 1) (by omega) (by omega)
    have hrew : m + 1 + d = m + (d + 1) := by omega
    rw [hrew] at hstep
    have h1 : lam m ≤ (1 / 7 : ℝ) * lam (m + 1) := by linarith
    calc lam m ≤ (1 / 7 : ℝ) * lam (m + 1) := h1
      _ ≤ (1 / 7 : ℝ) * ((1 / 7 : ℝ) ^ d * lam (m + (d + 1))) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = (1 / 7 : ℝ) ^ (d + 1) * lam (m + (d + 1)) := by rw [pow_succ']; ring

private theorem family_C1_sepX {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hk : 1 ≤ k) (hH4 : 4 ≤ HX x N) (h40 : 40 ≤ lam 1)
    (hmono : ∀ i, 1 ≤ i → i ≤ k → lam 1 ≤ lam i)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))
    (hg : GoodScaleX x N k lam)
    (hJp : (Finset.range k).Nonempty) (y : ℕ) (hy_sqf : Squarefree y)
    (hy_pf : ∀ p ∈ y.primeFactors,
      ∃ i ∈ (Finset.range k).erase ((Finset.range k).max' hJp), inIntP lam (HX x N) i p)
    (hy_one : ∀ i ∈ (Finset.range k).erase ((Finset.range k).max' hJp),
      (y.primeFactors.filter (inIntP lam (HX x N) i)).card ≤ 1) :
    (y : ℝ) ≤ Real.exp (sc lam ((Finset.range k).max' hJp) / 3) := by
  have hmax : (Finset.range k).max' hJp = k - 1 := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun j hj => by have := Finset.mem_range.mp hj; omega
    · exact Finset.le_max' _ _ (Finset.mem_range.mpr (by omega))
  rw [hmax, hg.1 (k - 1) (by omega), show k - 1 + 1 = k by omega]
  have hlamk_nn : 0 ≤ lam k := by linarith [hmono k hk le_rfl]
  have hsub_er : (Finset.range k).erase (k - 1) = Finset.range (k - 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
  rw [hmax, hsub_er] at hy_pf hy_one
  have hdisj : Set.PairwiseDisjoint (Finset.range (k - 1) : Set ℕ)
      (fun i => y.primeFactors.filter (inIntP lam (HX x N) i)) := by
    intro i hi j hj hij
    have hik : i < k := by have := Finset.mem_range.mp hi; omega
    have hjk : j < k := by have := Finset.mem_range.mp hj; omega
    refine Finset.disjoint_left.mpr fun p hpi hpj => ?_
    obtain ⟨_, _, hlo_i, hhi_i⟩ := (Finset.mem_filter.mp hpi).2
    obtain ⟨_, _, hlo_j, hhi_j⟩ := (Finset.mem_filter.mp hpj).2
    rw [hg.1 i hik] at hlo_i hhi_i
    rw [hg.1 j hjk] at hlo_j hhi_j
    have hpow_ge : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ k → 2 * lam a ≤ lam b := by
      intro a b ha hab hb
      have h1 := family_pow_leX h7 (b - a) a ha (by omega)
      rw [show a + (b - a) = b by omega] at h1
      have hpow1 : (1 / 7 : ℝ) ^ (b - a) ≤ (1 / 7 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hlb : 0 ≤ lam b := by linarith [hmono b (by omega) hb]
      have h2 : (1 / 7 : ℝ) ^ (b - a) * lam b ≤ (1 / 7 : ℝ) * lam b := by
        simpa only [pow_one] using mul_le_mul_of_nonneg_right hpow1 hlb
      linarith only [h1, h2, hlb]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hexp := Real.exp_le_exp.mpr (hpow_ge (i + 1) (j + 1) (by omega) (by omega) (by omega))
      linarith only [hhi_i, hlo_j, hexp]
    · have hexp := Real.exp_le_exp.mpr (hpow_ge (j + 1) (i + 1) (by omega) (by omega) (by omega))
      linarith only [hhi_j, hlo_i, hexp]
  have hpf_cov : y.primeFactors = (Finset.range (k - 1)).biUnion
      (fun i => y.primeFactors.filter (inIntP lam (HX x N) i)) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp; obtain ⟨i, hi, hpi⟩ := hy_pf p hp; exact ⟨i, hi, hp, hpi⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hy_prod : (y : ℝ) = ∏ i ∈ Finset.range (k - 1),
      ∏ p ∈ y.primeFactors.filter (inIntP lam (HX x N) i), (p : ℝ) := by
    have hnat : y = ∏ i ∈ Finset.range (k - 1),
        ∏ p ∈ y.primeFactors.filter (inIntP lam (HX x N) i), p := by
      rw [← Finset.prod_biUnion hdisj, ← hpf_cov]
      exact (Nat.prod_primeFactors_of_squarefree hy_sqf).symm
    conv_lhs => rw [hnat]
    push_cast; rfl
  have hper_i : ∀ i ∈ Finset.range (k - 1),
      ∏ p ∈ y.primeFactors.filter (inIntP lam (HX x N) i), (p : ℝ) ≤ Real.exp (2 * lam (i + 1)) := by
    intro i hi
    have hik : i < k := by have := Finset.mem_range.mp hi; omega
    by_cases hne : (y.primeFactors.filter (inIntP lam (HX x N) i)).Nonempty
    · have hcard1 : (y.primeFactors.filter (inIntP lam (HX x N) i)).card = 1 :=
        le_antisymm (hy_one i hi) (Finset.card_pos.mpr hne)
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
      have hpin : inIntP lam (HX x N) i p := (Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)).2
      rw [hp, Finset.prod_singleton]
      simpa only [hg.1 i hik] using hpin.2.2.2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact Real.one_le_exp (by linarith [hmono (i + 1) (by omega) (by omega)])
  have hsum_le : ∑ i ∈ Finset.range (k - 1), 2 * lam (i + 1) ≤ lam k / 3 := by
    have hterm : ∀ i ∈ Finset.range (k - 1),
        2 * lam (i + 1) ≤ (2 * (1 / 7 : ℝ) ^ (k - 1 - i)) * lam k := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h1 := family_pow_leX h7 (k - 1 - i) (i + 1) (by omega) (by omega)
      have heq : i + 1 + (k - 1 - i) = k := by omega
      rw [heq] at h1
      linarith
    have hgeom : ∑ i ∈ Finset.range (k - 1), (1 / 7 : ℝ) ^ (k - 1 - i) ≤ 1 / 6 := by
      have hbij : ∑ i ∈ Finset.range (k - 1), (1 / 7 : ℝ) ^ (k - 1 - i) =
          ∑ r ∈ Finset.range (k - 1), (1 / 7 : ℝ) * (1 / 7 : ℝ) ^ r := by
        refine Finset.sum_bij (fun i _ => k - 2 - i) ?_ ?_ ?_ ?_
        · intro i hi; have := Finset.mem_range.mp hi; exact Finset.mem_range.mpr (by omega)
        · intro i₁ hi₁ i₂ hi₂ h
          have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega
        · intro r hr
          have := Finset.mem_range.mp hr
          exact ⟨k - 2 - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have := Finset.mem_range.mp hi
          rw [← pow_succ']; congr 1; omega
      rw [hbij, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 7 : ℝ) ≠ 1)]
      have hnn : 0 ≤ (1 / 7 : ℝ) ^ (k - 1) := by positivity
      have hle : ((1 / 7 : ℝ) ^ (k - 1) - 1) / (1 / 7 - 1) ≤ 7 / 6 := by
        rw [div_le_iff_of_neg (by norm_num)]; linarith only [hnn]
      linarith only [hle]
    calc ∑ i ∈ Finset.range (k - 1), 2 * lam (i + 1)
        ≤ ∑ i ∈ Finset.range (k - 1), (2 * (1 / 7 : ℝ) ^ (k - 1 - i)) * lam k :=
          Finset.sum_le_sum hterm
      _ = 2 * (∑ i ∈ Finset.range (k - 1), (1 / 7 : ℝ) ^ (k - 1 - i)) * lam k := by
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ 2 * (1 / 6 : ℝ) * lam k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 2)) hlamk_nn
      _ = lam k / 3 := by ring
  rw [hy_prod]
  calc ∏ i ∈ Finset.range (k - 1), ∏ p ∈ y.primeFactors.filter (inIntP lam (HX x N) i), (p : ℝ)
      ≤ ∏ i ∈ Finset.range (k - 1), Real.exp (2 * lam (i + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hper_i
    _ = Real.exp (∑ i ∈ Finset.range (k - 1), 2 * lam (i + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (lam k / 3) := Real.exp_le_exp.mpr hsum_le

private theorem tendsto_rpow_le_atTopX {a b c : ℝ} (hab : a < b) :
    ∀ᶠ L : ℝ in Filter.atTop, c * L ^ a ≤ L ^ b := by
  have h1 := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (Filter.eventually_ge_atTop (max c 0))
  filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hLpos : 0 < L := by linarith
  have hle : c ≤ L ^ (b - a) := (le_max_left c 0).trans hL
  calc c * L ^ a ≤ L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hLpos.le a)
    _ = L ^ b := by rw [← Real.rpow_add hLpos, sub_add_cancel]

set_option maxHeartbeats 4000000 in
theorem minContrX : MinContrXStmt := by
  intro θ₂ ζ ι ϱ t E₀ A₀ k hMP hE₀ hE₀t htA hk1 h2t htϱ η ψ hη hψ
  obtain ⟨hθ₂, _hθ₂', _hθζ, _hζ, hι0, hιϱ, hϱ⟩ := hMP
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  have hϱ0 : 0 < ϱ := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hA0 : 0 ≤ A₀ := by linarith
  have hc_def : 0 < 1 + 3 * A₀ + 2 * (k : ℝ) := by positivity
  obtain ⟨Cu, hCu, hUn⟩ := unlinked_mainS (k := k) η hηb ψ hψs hψ0
  obtain ⟨Y₀, _hY₀_106, C_raw, hCraw_pos, hraw_op⟩ :=
    KcThm26.CM.KcShiftSharp.SMP.raw_off_bound_sharp hk1
  set c_par : ℝ := 1 + 3 * A₀ + 2 * (k : ℝ) with hc_par
  set Bm : ℝ := 200 * (2 * t + 2 * c_par + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20) with hBm
  have hBpos : 0 < Bm := by
    have hkϱι : 0 ≤ (k : ℝ) * (ϱ + ι) := mul_nonneg hk0 (by linarith)
    rw [hBm]; linarith
  set K2 : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k with hK2
  set K1 : ℝ := 6 * Cu + 108 * K2 ^ 2 + 1 with hK1def
  have hg0 : 0 < t - E₀ := by linarith
  have hkϱι : 0 ≤ (k : ℝ) * (ϱ + ι) := mul_nonneg hk0 (by linarith)
  have hBm_big : 4000 ≤ Bm := by rw [hBm]; linarith
  have hev_base : ∀ᶠ L : ℝ in Filter.atTop,
      240 ≤ L ∧ K1 ≤ L ^ (t - E₀) ∧
      2 * (k : ℝ) + 1 ≤ L ^ (1 - ϱ) ∧ 5 ≤ L ^ (1 - θ₂) ∧
      40 ≤ Bm * Real.log L ∧ (Y₀ : ℝ) ≤ L ^ (Bm - 1) := by
    filter_upwards [Filter.eventually_ge_atTop (240 : ℝ),
      (tendsto_rpow_atTop hg0).eventually_ge_atTop K1,
      (tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop (2 * (k : ℝ) + 1),
      (tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop 5,
      (Real.tendsto_log_atTop.const_mul_atTop hBpos).eventually_ge_atTop 40,
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < Bm - 1)).eventually_ge_atTop (Y₀ : ℝ)]
      with L h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hev_raw : ∀ᶠ L : ℝ in Filter.atTop,
      L ^ ι * L ^ (-Bm) ≤ 1 ∧
      ((2 * (k : ℝ) * L ^ ϱ) ^ k) *
        (L ^ (-(Bm - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) + L ^ ι * L ^ (-Bm)) ≤ 1 ∧
      (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4)) ≤ 1 ∧
      C_raw * L ^ (-(ι * (k : ℝ)) / 2) ≤ L ^ (-E₀) / 9 ∧
      C_raw * (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4)) ≤ L ^ (-E₀) / 9 ∧
      C_raw * Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-Bm) + L ^ (-(Bm - 1) / 5))) ≤
        L ^ (-E₀) / 9 := by
    have he1 := tendsto_rpow_le_atTopX (a := -(ι * (k : ℝ)) / 2) (b := -E₀) (c := 9 * C_raw) (by linarith)
    have he2 := tendsto_rpow_le_atTopX (a := ϱ - ι * (k : ℝ)) (b := -E₀) (c := 36 * C_raw * (k : ℝ)) (by linarith)
    have he3 := tendsto_rpow_le_atTopX (a := (k : ℝ) * ϱ - Bm / 4) (b := -E₀)
      (c := 1800 * C_raw * (3 * (k : ℝ)) ^ k) (by
        have : (k : ℝ) * ϱ ≤ (k : ℝ) * (ϱ + ι) := by nlinarith only [hk0, hι0]
        rw [hBm]; linarith)
    have he4 := tendsto_rpow_le_atTopX (a := (k : ℝ) * ϱ - (Bm - 1) / 5) (b := -2 * E₀)
      (c := 162 * C_raw ^ 2 * (3 * (k : ℝ)) ^ k) (by
        have : (k : ℝ) * ϱ ≤ (k : ℝ) * (ϱ + ι) := by nlinarith only [hk0, hι0]
        rw [hBm]; linarith)
    have he5 := tendsto_rpow_le_atTopX (a := (k : ℝ) * ϱ + (k : ℝ) * ι - (Bm - 1) / 200) (b := 0)
      (c := 3 * (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ k) (by rw [hBm]; linarith)
    have he6 := tendsto_rpow_le_atTopX (a := -E₀) (b := 0) (c := 1 / (9 * C_raw)) (by linarith)
    filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), he1, he2, he3, he4, he5, he6]
      with L hL4 h1 h2 h3 h4 h5 h6
    have hLpos : 0 < L := by linarith
    have hL1 : 1 ≤ L := by linarith
    have hLι : L ^ ι * L ^ (-Bm) ≤ 1 := by
      rw [← Real.rpow_add hLpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have ht1 : C_raw * L ^ (-(ι * (k : ℝ)) / 2) ≤ L ^ (-E₀) / 9 := by linarith
    have h2k_term : C_raw * (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ))) ≤ L ^ (-E₀) / 18 := by linarith
    have h100_term : C_raw * (100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4)) ≤ L ^ (-E₀) / 18 := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ ϱ) k, ← Real.rpow_mul hLpos.le, mul_comm ϱ (k : ℝ)]
      have heq : C_raw * (100 * ((3 * (k : ℝ)) ^ k * L ^ ((k : ℝ) * ϱ)) * L ^ (-Bm / 4)) =
          (1 / 18) * (1800 * C_raw * (3 * (k : ℝ)) ^ k * L ^ ((k : ℝ) * ϱ - Bm / 4)) := by
        rw [show (k : ℝ) * ϱ - Bm / 4 = (k : ℝ) * ϱ + (-Bm / 4) by ring, Real.rpow_add hLpos]; ring
      rw [heq]; linarith
    have ht2 : C_raw * (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4)) ≤ L ^ (-E₀) / 9 := by
      rw [mul_add]; linarith
    have hraw1 : 2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4) ≤ 1 := by
      rw [Real.rpow_zero] at h6
      have hmul := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ C_raw⁻¹ by positivity)
      rw [inv_mul_cancel_left₀ hCraw_pos.ne'] at hmul
      have h9 : C_raw⁻¹ * (L ^ (-E₀) / 9) = 1 / (9 * C_raw) * L ^ (-E₀) := by ring
      linarith
    have ht3 : C_raw * Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-Bm) + L ^ (-(Bm - 1) / 5))) ≤
        L ^ (-E₀) / 9 := by
      have hle_exp : L ^ (-Bm) ≤ L ^ (-(Bm - 1) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hsq : (C_raw * Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k *
          (L ^ (-Bm) + L ^ (-(Bm - 1) / 5)))) ^ 2 ≤ (L ^ (-E₀) / 9) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), div_pow,
          ← Real.rpow_natCast (L ^ (-E₀)) 2, ← Real.rpow_mul hLpos.le,
          show (-E₀) * ((2 : ℕ) : ℝ) = -2 * E₀ by push_cast; ring]
        calc C_raw ^ 2 * ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-Bm) + L ^ (-(Bm - 1) / 5)))
            ≤ C_raw ^ 2 * ((3 * (k : ℝ) * L ^ ϱ) ^ k * (2 * L ^ (-(Bm - 1) / 5))) := by gcongr; linarith
          _ = (1 / 81) * (162 * C_raw ^ 2 * (3 * (k : ℝ)) ^ k * L ^ ((k : ℝ) * ϱ - (Bm - 1) / 5)) := by
              rw [mul_pow, ← Real.rpow_natCast (L ^ ϱ) k, ← Real.rpow_mul hLpos.le,
                mul_comm ϱ (k : ℝ),
                show (k : ℝ) * ϱ - (Bm - 1) / 5 = (k : ℝ) * ϱ + (-(Bm - 1) / 5) by ring,
                Real.rpow_add hLpos]
              ring
          _ ≤ (1 / 81) * L ^ (-2 * E₀) := by linarith
          _ = L ^ (-2 * E₀) / 9 ^ 2 := by norm_num; ring
      nlinarith only [hsq, hCraw_pos,
        Real.sqrt_nonneg ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-Bm) + L ^ (-(Bm - 1) / 5))),
        Real.rpow_nonneg hLpos.le (-E₀)]
    have hC2_bd : ((2 * (k : ℝ) * L ^ ϱ) ^ k) *
        (L ^ (-(Bm - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) + L ^ ι * L ^ (-Bm)) ≤ 1 := by
      rw [Real.rpow_zero] at h5
      have h1_le : L ^ (-(Bm - 1) / 5) ≤ (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) := by
        have ha : (1 : ℝ) ≤ (2 * L ^ ι) ^ k :=
          one_le_pow₀ (by linarith only [Real.one_le_rpow hL1 hι0.le])
        have hb : L ^ (-(Bm - 1) / 5) ≤ L ^ (-(Bm - 1) / 200) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        calc L ^ (-(Bm - 1) / 5) = 1 * L ^ (-(Bm - 1) / 5) := (one_mul _).symm
          _ ≤ (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) :=
              mul_le_mul ha hb (Real.rpow_nonneg hLpos.le _) (by positivity)
      have h2_le : L ^ ι * L ^ (-Bm) ≤ (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) := by
        have ha : (1 : ℝ) ≤ (2 * L ^ ι) ^ k :=
          one_le_pow₀ (by linarith only [Real.one_le_rpow hL1 hι0.le])
        have hb : L ^ (ι + (-Bm)) ≤ L ^ (-(Bm - 1) / 200) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        rw [← Real.rpow_add hLpos]
        calc L ^ (ι + -Bm) = 1 * L ^ (ι + -Bm) := (one_mul _).symm
          _ ≤ (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) :=
              mul_le_mul ha hb (Real.rpow_nonneg hLpos.le _) (by positivity)
      calc ((2 * (k : ℝ) * L ^ ϱ) ^ k) *
              (L ^ (-(Bm - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) + L ^ ι * L ^ (-Bm))
          ≤ ((2 * (k : ℝ) * L ^ ϱ) ^ k) * (3 * ((2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200))) := by
            gcongr; linarith
        _ = 3 * (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ k * L ^ ((k : ℝ) * ϱ + (k : ℝ) * ι - (Bm - 1) / 200) := by
            rw [mul_pow (2 * (k : ℝ)), mul_pow (2 : ℝ) (L ^ ι), ← Real.rpow_natCast (L ^ ϱ) k,
              ← Real.rpow_natCast (L ^ ι) k, ← Real.rpow_mul hLpos.le, ← Real.rpow_mul hLpos.le,
              mul_comm ϱ (k : ℝ), mul_comm ι (k : ℝ),
              show (k : ℝ) * ϱ + (k : ℝ) * ι - (Bm - 1) / 200 =
                ((k : ℝ) * ϱ + (k : ℝ) * ι) + (-(Bm - 1) / 200) by ring,
              Real.rpow_add hLpos, Real.rpow_add hLpos]
            ring
        _ ≤ 1 := h5
    exact ⟨hLι, hC2_bd, hraw1, ht1, ht2, ht3⟩
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp (hev_base.and hev_raw)
  refine ⟨1, one_pos, max 3 (Real.exp (max L0 240)), le_max_left _ _, ?_⟩
  intro x hx N hN _c_let lam hF M₁ M₂ Y D hMR h hh s t₀ r hs1 hs16 ht1 ht2 hr0 hr1
  have hs : s ∈ Set.Icc (1 : ℝ) 16 := ⟨hs1, hs16⟩
  have ht₀ : t₀ ∈ Set.Icc (1 : ℝ) 2 := ⟨ht1, ht2⟩
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0, hr1.le⟩
  have hBm10 : 10 ≤ Bm := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hxe : Real.exp (max L0 240) ≤ x := (le_max_right _ _).trans hx
  set L := Real.log x with hLdef
  have hLge : max L0 240 ≤ L := by
    rw [hLdef, ← Real.log_exp (max L0 240)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨⟨hL240, hK1, hc3, hc4, hc5, hY₀_le⟩,
          ⟨hLιB, hC2_num, hraw1_num, ht1, ht2, ht3⟩⟩ := hL0 L ((le_max_left _ _).trans hLge)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hxL : Real.exp L = x := Real.exp_log hx0
  have hx1 : 1 ≤ x := by rw [← hxL]; exact Real.one_le_exp (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h40 : 40 ≤ lam 1 := hc5.trans hF.1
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
    nlinarith only [hYa, haY4, hle, hlt, hexp, hsplit, hp, hL240]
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
    unfold KcThm26.CM.KcShiftSharp.SMP.firstScale
    rw [dite_eq_left hne]
    apply Finset.le_inf'
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    show lam 1 ≤ sc lam j
    rw [hgs.1 j hjk]
    exact hmono (j + 1) (by omega) (by omega)
  have hfsB : Bm * Real.log L ≤ P.firstScale := hF.1.trans hfs
  have hexp_first : Real.exp (-P.firstScale) ≤ L ^ (-Bm) := by
    have := rpow_of_le_logS hLpos hfsB 1 one_pos
    simpa only [div_one] using this
  have hL6 : 6 ≤ P.Lv := by show 6 ≤ L; linarith
  have hP1 : 1 ≤ P.level := Real.one_le_rpow hL1 hA0
  have h40' : 40 ≤ P.firstScale := h40.trans hfs
  -- Unlinked bound
  have hY10 : L ^ (10 * A₀) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have e1 : L ^ (A₀ + 1) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm]; linarith)).trans hYlo
    rw [Real.rpow_add_one hLpos.ne'] at e1
    have hLA0 := Real.rpow_nonneg hLpos.le A₀
    nlinarith only [e1, hLA0, hL240]
  have hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E₀) / 3) := by
    intro d _ hDd hd2 v hv'
    refine (hUn lam (HX x N) hH4 (Finset.range k) (Finset.card_range k) hv P.wbox s r
      (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs Y D d (L ^ A₀) hY1 hP1 hPY hD1 hDd hd2
      v hv' h hh).mono ?_
    have h6 : 6 * Cu ≤ K1 := by
      have : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; linarith
    exact absorb_unlS (by linarith) hCu htA hA0 hY10 hlogY (by linarith)
  -- Scale bounds for raw and major terms
  have hR : (P.R : ℝ) ≤ L ^ ϱ := R_leS hL1 hϱ0.le
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hLι1 : 1 ≤ L ^ ι := Real.one_le_rpow hL1 hι0.le
  have hJ_le : (P.Jn : ℝ) ≤ L ^ ι := Nat.floor_le (Real.rpow_nonneg hLpos.le ι)
  have hJ1_ge : L ^ ι ≤ (P.Jn : ℝ) + 1 := (Nat.lt_floor_add_one (L ^ ι)).le
  have hJ1_le : (P.Jn : ℝ) + 1 ≤ 2 * L ^ ι := by linarith
  have hm : (((P.k * (2 * P.R) : ℕ)) : ℝ) ≤ 2 * k * L ^ ϱ := by
    push_cast; show (k : ℝ) * (2 * (P.R : ℝ)) ≤ _; nlinarith only [hR, hk0]
  have hm1_3k : (((P.k * (2 * P.R) : ℕ)) : ℝ) + 1 ≤ 3 * (k : ℝ) * L ^ ϱ := by
    nlinarith only [hm, hk_ge1, hLϱ1]
  have hm1 : (((P.k * (2 * P.R) : ℕ)) : ℝ) + 1 ≤ L := by
    have h5 := mul_le_mul_of_nonneg_right hc3 (Real.rpow_nonneg hLpos.le ϱ)
    rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one] at h5
    nlinarith only [hm, h5, hLϱ1]
  have hsl : L ^ (ι * k) ≤ (P.slotNumber : ℝ) := by
    show L ^ (ι * k) ≤ (((KcShiftTII.Jpar x ι + 1) ^ k : ℕ) : ℝ)
    push_cast
    rw [Real.rpow_mul hLpos.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hLpos.le _) hJ1_ge k
  -- Major term bound
  have hK1a : 1 ≤ K1 := by
    have : 0 ≤ 108 * K2 ^ 2 := by positivity
    rw [hK1def]; linarith
  have hmaj := maj_numS (k := k) (K2 := K2) (A := A₀) (B := Bm) (t := t) (Y := Y)
    (fs := P.firstScale) hL1 (by positivity) hA0 (Nat.cast_nonneg _) hm1 hfsB hYlo
    (by rw [hBm, hc_par]; linarith) (by linarith)
  have hmajRC : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
        (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    refine hmaj.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
    rw [hK1def]; linarith
  -- Sharp raw off-diagonal bound via Appendix C
  have hY_neg5 : (Y : ℝ) ^ (-(1 : ℝ) / 5) ≤ L ^ (-(Bm - 1) / 5) := by
    have h1 : (L ^ (Bm - 1)) ^ (-(1 : ℝ) / 5) = L ^ (-(Bm - 1) / 5) := by
      rw [← Real.rpow_mul hLpos.le, show (Bm - 1) * (-(1 : ℝ) / 5) = -(Bm - 1) / 5 by ring]
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlo (by norm_num)
  have hY_neg200 : (Y : ℝ) ^ (-(1 : ℝ) / 200) ≤ L ^ (-(Bm - 1) / 200) := by
    have h1 : (L ^ (Bm - 1)) ^ (-(1 : ℝ) / 200) = L ^ (-(Bm - 1) / 200) := by
      rw [← Real.rpow_mul hLpos.le, show (Bm - 1) * (-(1 : ℝ) / 200) = -(Bm - 1) / 200 by ring]
    rw [← h1]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hYlo (by norm_num)
  have hrawSav_le : P.rawSaving (k * (2 * P.R)) ≤
      2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) + 100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4) := by
    unfold KcThm26.CM.KcShiftSharp.SMP.rawSaving
    have h1 : ((k * (2 * P.R) : ℕ) : ℝ) / (P.slotNumber : ℝ) ≤ 2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) := by
      have hsl_pos : (0 : ℝ) < (P.slotNumber : ℝ) := by
        unfold KcThm26.CM.KcShiftSharp.SMP.slotNumber; positivity
      calc ((k * (2 * P.R) : ℕ) : ℝ) / (P.slotNumber : ℝ)
          ≤ (2 * (k : ℝ) * L ^ ϱ) / L ^ (ι * (k : ℝ)) :=
            div_le_div₀ (by positivity) hm (Real.rpow_pos_of_pos hLpos _) hsl
        _ = 2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) := by
            rw [mul_div_assoc, Real.rpow_sub hLpos]
    have h2 : Real.exp (-P.firstScale / 4) ≤ L ^ (-Bm / 4) :=
      rpow_of_le_logS hLpos hfsB 4 (by norm_num)
    have h3 : 100 * (((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k * Real.exp (-P.firstScale / 4) ≤
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm1_3k k) (by norm_num))
        h2 (Real.exp_pos _).le (by positivity)
    show ((k * (2 * P.R) : ℕ) : ℝ) / (P.slotNumber : ℝ) +
        100 * (((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k * Real.exp (-P.firstScale / 4) ≤ _
    linarith only [h1, h3]
  have hC2_P : ((k * (2 * P.R) : ℕ) : ℝ) ^ k *
      ((Y : ℝ) ^ (-(1 : ℝ) / 5) + (((P.Jn + 1) ^ k : ℕ) : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 200) +
        (P.Jn : ℝ) * Real.exp (-P.firstScale)) ≤ 1 := by
    have hpow_m : ((k * (2 * P.R) : ℕ) : ℝ) ^ k ≤ (2 * (k : ℝ) * L ^ ϱ) ^ k :=
      pow_le_pow_left₀ (by positivity) hm k
    have hpow_J : (((P.Jn + 1) ^ k : ℕ) : ℝ) ≤ (2 * L ^ ι) ^ k := by
      push_cast; exact pow_le_pow_left₀ (by positivity) hJ1_le k
    have hJexp : (P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ L ^ ι * L ^ (-Bm) :=
      mul_le_mul hJ_le hexp_first (Real.exp_pos _).le (Real.rpow_nonneg hLpos.le _)
    have hterm2 : (((P.Jn + 1) ^ k : ℕ) : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 200) ≤
        (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) :=
      mul_le_mul hpow_J hY_neg200 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    calc ((k * (2 * P.R) : ℕ) : ℝ) ^ k *
            ((Y : ℝ) ^ (-(1 : ℝ) / 5) + (((P.Jn + 1) ^ k : ℕ) : ℝ) * (Y : ℝ) ^ (-(1 : ℝ) / 200) +
              (P.Jn : ℝ) * Real.exp (-P.firstScale))
        ≤ (2 * (k : ℝ) * L ^ ϱ) ^ k *
            (L ^ (-(Bm - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) + L ^ ι * L ^ (-Bm)) :=
          mul_le_mul hpow_m (by linarith only [hY_neg5, hterm2, hJexp]) (by positivity) (by positivity)
      _ ≤ 1 := hC2_num
  have hraw_P := hraw_op P (k * (2 * P.R)) rfl hH4 hsc hηb hψb hψe hh hYH h40'
    (by exact_mod_cast hY₀_le.trans hYlo) hv
    (fun hJp' y hy_sqf hy_pf hy_one => family_C1_sepX hk1 hH4 h40 hmono hF.2.2 hgs hJp' y hy_sqf hy_pf hy_one)
    ((mul_le_mul hJ_le hexp_first (Real.exp_pos _).le (Real.rpow_nonneg hLpos.le _)).trans hLιB)
    hC2_P (hrawSav_le.trans hraw1_num)
  have hraw_third : weightedBound P.weight (P.offMatrix (rawH P.hw P.ψ P.Y) (P.k * (2 * P.R)))
      (P.Lv ^ (-E₀) / 3) := by
    refine P.weighted_bound_mono _ hraw_P ?_
    have hp1 : 1 / Real.sqrt (P.slotNumber : ℝ) ≤ L ^ (-(ι * (k : ℝ)) / 2) := by
      have hsq : Real.sqrt (L ^ (ι * (k : ℝ))) = L ^ ((ι * (k : ℝ)) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
      have hle : L ^ ((ι * (k : ℝ)) / 2) ≤ Real.sqrt (P.slotNumber : ℝ) :=
        hsq ▸ Real.sqrt_le_sqrt hsl
      have hinv : 1 / L ^ ((ι * (k : ℝ)) / 2) = L ^ (-(ι * (k : ℝ)) / 2) := by
        rw [one_div, ← Real.rpow_neg hLpos.le]; congr 1; ring
      rw [← hinv]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) hle
    have hp3 : Real.sqrt ((((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k *
        (Real.exp (-P.firstScale) + (Y : ℝ) ^ (-(1 : ℝ) / 5))) ≤
        Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-Bm) + L ^ (-(Bm - 1) / 5))) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm1_3k k) (by linarith only [hexp_first, hY_neg5])
        (by positivity) (by positivity)
    have h1' : C_raw * (1 / Real.sqrt (P.slotNumber : ℝ)) ≤ L ^ (-E₀) / 9 :=
      (mul_le_mul_of_nonneg_left hp1 hCraw_pos.le).trans ht1
    have h2' : C_raw * P.rawSaving (k * (2 * P.R)) ≤ L ^ (-E₀) / 9 :=
      (mul_le_mul_of_nonneg_left hrawSav_le hCraw_pos.le).trans ht2
    have h3' : C_raw * Real.sqrt ((((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k *
        (Real.exp (-P.firstScale) + (Y : ℝ) ^ (-(1 : ℝ) / 5))) ≤ L ^ (-E₀) / 9 :=
      (mul_le_mul_of_nonneg_left hp3 hCraw_pos.le).trans ht3
    change C_raw * (1 / Real.sqrt (P.slotNumber : ℝ) + P.rawSaving (k * (2 * P.R)) +
        Real.sqrt ((((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k *
          (Real.exp (-P.firstScale) + (Y : ℝ) ^ (-(1 : ℝ) / 5)))) ≤ L ^ (-E₀) / 3
    linarith only [h1', h2', h3']
  have hbound := moment_step_sharpX P (E := E₀) hH4 hsc hv hηb hψe hψb hh
    hψ0 hL6 hP1 hYH hun hraw_third hmajRC
  dsimp only
  rw [moment_eqX η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hN hgs hdisj, one_mul]
  refine hbound.trans (le_of_eq ?_)
  show L ^ (-((2 * KcShiftTII.Rpar x ϱ : ℕ) : ℝ) * E₀) = _
  push_cast
  ring_nf

end

end KcShift148.Minor
