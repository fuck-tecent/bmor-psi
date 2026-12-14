import Mathlib
import Conjectures.Goldbach.KcShiftCor127BilinearPrefixSupremum.Defs
import Conjectures.Goldbach.KcShiftSevenPrimeMultiplier.Contr.FinalS

/-!
# Regular-shift Appendix C model contraction for Corollary 12.7

Proves `KcShiftCor127.minContr127 : KcShiftCor127.MinContr127Stmt` for `0 < |N| ≤ x^(3/5)`,
arbitrary `δ ∈ (0, 1/2]`, `ε₁ ∈ (0, δ]`, and `ζβ ∈ {0, ζ}`.

Uses the auxiliary height `Hx127 x N = N.natAbs * Hx x N` in `SMP`, so that for any prime
`p > exp(lam 1) > 2`, `¬ (p ∣ Hx127 x N) ↔ ¬ (p ∣ N.natAbs)` and
`Pj lam (Hx127 x N) i = KcShiftReg.markSetR x N k lam i` identically.
-/

namespace KcThm26.CM.Cor127Contr

open KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM KcThm26.CM.KSC KcThm26.CM.KcShiftSharp Classical

local instance (P : SMP) (q : P.primes) : Fact q.val.Prime := P.primeFact q

/-- Auxiliary height carrying both the size cap `2 ^ (⌊5 x⌋ + |N|)` and the exclusion modulus `|N|`. -/
private def Hx127 (x : ℝ) (N : ℤ) : ℕ := N.natAbs * Hx x N

private theorem Mx_le_Hx127 {x : ℝ} {N : ℤ} (hN : N ≠ 0) : Mx x N ≤ Hx127 x N := by
  have h1 : 1 ≤ N.natAbs := Int.natAbs_pos.mpr hN
  calc Mx x N ≤ Hx x N := Mx_le_Hx x N
    _ = 1 * Hx x N := (one_mul _).symm
    _ ≤ N.natAbs * Hx x N := Nat.mul_le_mul_right _ h1

private theorem not_dvd_Hx127_iff {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hg : GoodScaleS x N k lam) {j : ℕ} (hj : j < k) {p : ℕ} (hp : p.Prime)
    (hlo : Real.exp (lam (j + 1)) < (p : ℝ)) :
    ¬ p ∣ Hx127 x N ↔ ¬ p ∣ N.natAbs := by
  have h2 : ¬ p ∣ Hx x N := not_dvd_Hx hg hj hp hlo
  unfold Hx127
  rw [hp.dvd_mul]
  tauto

private theorem mem_markSetR127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} {i : Fin k} {ℓ : ℕ} :
    ℓ ∈ KcShiftReg.markSetR x N k lam i ↔
      (1 ≤ ℓ ∧ ℓ ≤ Mx x N) ∧ Nat.Prime ℓ ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧
      (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) ∧ ¬ (ℓ ∣ N.natAbs) := by
  unfold KcShiftReg.markSetR Mx
  rw [Finset.mem_filter, Finset.mem_Icc]

private theorem inInt_of_mem127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hg : GoodScaleS x N k lam) (i : Fin k) {p : ℕ}
    (hp : p ∈ KcShiftReg.markSetR x N k lam i) : inIntP lam (Hx127 x N) i p := by
  rw [mem_markSetR127] at hp
  obtain ⟨_, hpr, hlo, hhi, hndvd⟩ := hp
  have h := hg.1 i i.2
  exact ⟨hpr, (not_dvd_Hx127_iff hg i.2 hpr hlo).mpr hndvd,
    by rw [h]; exact hlo, by rw [h]; exact hhi⟩

private theorem mem_of_inInt127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hg : GoodScaleS x N k lam) (i : Fin k) {p : ℕ}
    (hp : inIntP lam (Hx127 x N) i p) : p ∈ KcShiftReg.markSetR x N k lam i := by
  obtain ⟨hpr, hndvd, hlo, hhi⟩ := hp
  rw [hg.1 i i.2] at hlo hhi
  rw [mem_markSetR127]
  refine ⟨⟨hpr.one_lt.le, ?_⟩, hpr, hlo, hhi, (not_dvd_Hx127_iff hg i.2 hpr hlo).mp hndvd⟩
  have : (p : ℝ) ≤ Mx x N := hhi.trans (exp_two_le hg i.2)
  exact_mod_cast this

private theorem Pj_eq127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hg : GoodScaleS x N k lam) (i : Fin k) :
    Pj lam (Hx127 x N) i = KcShiftReg.markSetR x N k lam i := by
  ext p
  constructor
  · intro hp
    exact mem_of_inInt127 hg i (Finset.mem_filter.mp hp).2
  · intro hp
    have h1 : p ∈ Finset.Icc 1 (Hx127 x N) := by
      rw [mem_markSetR127] at hp
      exact Finset.mem_Icc.mpr ⟨hp.1.1, hp.1.2.trans (Mx_le_Hx127 hN)⟩
    exact Finset.mem_filter.mpr ⟨h1, inInt_of_mem127 hg i hp⟩

private theorem Vj_eq127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hg : GoodScaleS x N k lam) (i : Fin k) :
    Vj lam (Hx127 x N) i = ∑ p ∈ KcShiftReg.markSetR x N k lam i, (1 : ℝ) / (p : ℝ) := by
  unfold Vj
  rw [Pj_eq127 hN hg i]

private theorem VV_map127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hg : GoodScaleS x N k lam) (U : Finset (Fin k)) :
    VV lam (Hx127 x N) (U.map Fin.valEmbedding) =
      ∏ i ∈ U, ∑ p ∈ KcShiftReg.markSetR x N k lam i, (1 : ℝ) / (p : ℝ) := by
  unfold VV
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl (fun i _ => Vj_eq127 hN hg i)

private theorem VV_eq127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hg : GoodScaleS x N k lam) :
    VV lam (Hx127 x N) (Finset.range k) = KcShiftReg.VmassR x N k lam := by
  rw [← range_eq_mapS, VV_map127 hN hg]
  rfl

private theorem prodOn_iff127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hg : GoodScaleS x N k lam) (U : Finset (Fin k)) (n : ℕ) :
    KcShiftReg.isProdOnR x N k lam U n ↔
      IsActiveProd lam (Hx127 x N) (U.map Fin.valEmbedding) n := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun j => if h : j < k then f ⟨j, h⟩ else 1, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      simp only [Fin.valEmbedding_apply, i.2, dite_true, Fin.eta]
      exact inInt_of_mem127 hg i (hf i hi)
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [Fin.valEmbedding_apply, i.2, dite_true, Fin.eta]
  · rintro ⟨g, hg', rfl⟩
    refine ⟨fun i => g i, fun i hi => mem_of_inInt127 hg i (hg' i (Finset.mem_map_of_mem _ hi)), ?_⟩
    rw [Finset.prod_map]
    rfl

private theorem prodCard_iff127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hg : GoodScaleS x N k lam) (m c : ℕ) :
    KcShiftReg.isProdCardR x N k lam m c ↔ IsProdCard lam (Hx127 x N) (Finset.range k) m c := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun j => if h : j < k then S ⟨j, h⟩ else ∅, ?_, ?_⟩
    · intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      simp only [hj', dite_true]
      have h := hS ⟨j, hj'⟩
      rw [← Pj_eq127 hN hg ⟨j, hj'⟩] at h
      exact h
    · rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp only [i.2, dite_true, Fin.eta]
  · rintro ⟨S, hS, rfl⟩
    refine ⟨fun i => S i, fun i => ?_, ?_⟩
    · have h := hS i (Finset.mem_range.mpr i.2)
      rw [Pj_eq127 hN hg i] at h
      exact h
    · rw [← Fin.prod_univ_eq_prod_range (fun j => ∏ p ∈ S j, p)]

private theorem prodOnR_le127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hg : GoodScaleS x N k lam) (U : Finset (Fin k)) {n : ℕ}
    (hn : KcShiftReg.isProdOnR x N k lam U n) : n ≤ Mx x N := by
  obtain ⟨f, hf, rfl⟩ := hn
  have hle : ((∏ i ∈ U, f i : ℕ) : ℝ) ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
    push_cast
    calc ∏ i ∈ U, (f i : ℝ) ≤ ∏ i ∈ U, Real.exp (2 * lam ((i : ℕ) + 1)) :=
          Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
            (fun i hi => (mem_markSetR127.mp (hf i hi)).2.2.2.1)
      _ = Real.exp (∑ i ∈ U, 2 * lam ((i : ℕ) + 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ i : Fin k, 2 * lam ((i : ℕ) + 1)) := by
          apply Real.exp_le_exp.mpr
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
            (fun i _ _ => by have := lam_nonneg hg i.2; linarith)
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * lam (i + 1)), ← Finset.mul_sum] at hle
  exact_mod_cast hle.trans hg.2.2

private theorem productsOn_eq127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hN : N ≠ 0) (hg : GoodScaleS x N k lam) (U : Finset (Fin k)) :
    (Finset.Icc 1 (Mx x N)).filter (KcShiftReg.isProdOnR x N k lam U) =
      (Finset.Icc 1 (Hx127 x N)).filter (IsActiveProd lam (Hx127 x N) (U.map Fin.valEmbedding)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h2.trans (Mx_le_Hx127 hN)⟩, (prodOn_iff127 hg U n).mp h3⟩
  · rintro ⟨⟨h1, _⟩, h3⟩
    have h3' := (prodOn_iff127 hg U n).mpr h3
    exact ⟨⟨h1, prodOnR_le127 hg U h3'⟩, h3'⟩

private theorem inAR_iff_prod127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j))
    (a : ℕ) :
    KcShiftReg.InAR x N k lam a ↔
      ∃ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftReg.markSetR x N k lam i) ∧ a = ∏ i, f i := by
  have hinj_of : ∀ f : Fin k → ℕ, (∀ i, f i ∈ KcShiftReg.markSetR x N k lam i) →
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
        a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftReg.markSetR x N k lam i) = {y} :=
      fun i => Finset.card_eq_one.mp (by convert hone i)
    choose f hf using hex
    have hfmem : ∀ i, f i ∈ a.primeFactors ∧ f i ∈ KcShiftReg.markSetR x N k lam i := by
      intro i
      have : f i ∈ a.primeFactors.filter (fun ℓ => ℓ ∈ KcShiftReg.markSetR x N k lam i) := by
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
      fun i _ => (mem_markSetR127.mp (hf i)).2.1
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

private theorem AYR_eq127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ}
    (hg : GoodScaleS x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j)) (Y : ℕ) :
    KcShiftReg.AYR x N k lam Y = AY lam (Hx127 x N) (Finset.range k) Y := by
  ext a
  unfold KcShiftReg.AYR AY
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  rw [inAR_iff_prod127 hdisj, ← range_eq_mapS, ← prodOn_iff127 hg]
  unfold KcShiftReg.isProdOnR
  simp only [Finset.mem_univ, forall_const]

/-- Operator parameters for the Corollary 12.7 exclusion-modulus model. -/
private def mkP127 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ)
    (M₁ M₂ Y D : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ) : SMP where
  lam := lam
  Jn := KcShiftTII.Jpar x ι
  Rn := KcShiftTII.Rpar x ϱ
  A := A₀
  k := k
  η := η
  ψ := ψ
  H := Hx127 x N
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
  wbox := wsetS N D Y M₁ M₂ Wbox s t₀ r
  wprim := fun _ hm => (Finset.mem_filter.mp hm).2.1
  wtau := fun _ hm => ⟨(Finset.mem_filter.mp hm).2.2.1, (Finset.mem_filter.mp hm).2.2.2.1⟩

private theorem goodState_iff127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0)
    (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ) (M₁ M₂ Y D : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ)
    (hg : GoodScaleS x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j))
    (cc : ℕ) (ρ : ℝ) :
    KcShiftReg.goodStateR x N k lam D Y cc ρ ↔
      (mkP127 x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h).good cc ρ := by
  set P := mkP127 x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h
  have hAY : KcShiftReg.AYR x N k lam Y = P.active := AYR_eq127 hg hdisj Y
  have hZ : ∀ U : Finset (Fin k),
      (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (KcShiftReg.isProdOnR x N k lam U) =
        P.productsOn (U.map Fin.valEmbedding) := fun U => productsOn_eq127 hN hg U
  simp only [KcShiftReg.goodStateR, SMP.good]
  rw [hAY]
  refine and_congr Iff.rfl ?_
  refine Iff.trans ?_ (forall_fin_subsetsS _)
  refine forall_congr' (fun I => forall_congr' (fun hI => ?_))
  have hmax := max'_map_valS I hI hI.map
  have hlamI : lam ((I.max' hI : ℕ) + 1) = P.logScale ((I.max' hI : Fin k) : ℕ) :=
    (hg.1 _ (I.max' hI).2).symm
  have hsd : P.Jp \ I.map Fin.valEmbedding = (Finset.univ \ I).map Fin.valEmbedding :=
    (sdiff_mapS I).symm
  have hVo : VV P.lam P.H ((Finset.univ \ I).map Fin.valEmbedding) =
      ∏ i ∈ Finset.univ \ I, ∑ p ∈ KcShiftReg.markSetR x N k lam i, (1 : ℝ) / (p : ℝ) :=
    VV_map127 hN hg _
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

private theorem relStates_eq127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0)
    (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ) (M₁ M₂ Y D : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ)
    (hg : GoodScaleS x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j)) :
    KcShiftReg.relStatesSR x N k lam (KcShiftTII.Jpar x ι) D Y M₁ M₂ Wbox s t₀ r =
      (mkP127 x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h).states := by
  set P := mkP127 x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h
  have hC : (Finset.Icc 1 (8 * D * Y)).filter
      (KcShiftReg.isProdCardR x N k lam (KcShiftTII.Jpar x ι + 1)) = P.cset := by
    ext cc
    simp only [SMP.cset, Finset.mem_filter]
    exact and_congr_right (fun _ => prodCard_iff127 hN hg _ cc)
  unfold KcShiftReg.relStatesSR SMP.states
  rw [hC]
  exact Finset.filter_congr (fun u _ =>
    goodState_iff127 hN η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hg hdisj u.2 _)

private theorem moment_eq127 {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (hN : N ≠ 0)
    (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ) (M₁ M₂ Y D : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ)
    (hg : GoodScaleS x N k lam)
    (hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j)) :
    KcShiftReg.MRSR x N k lam η ψ A₀ h (KcShiftTII.Jpar x ι) (KcShiftTII.Rpar x ϱ) D Y M₁ M₂
        Wbox s t₀ r =
      (mkP127 x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h).moment
        (2 * KcShiftTII.Rpar x ϱ) := by
  set P := mkP127 x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h
  have hAY : KcShiftReg.AYR x N k lam Y = P.active := AYR_eq127 hg hdisj Y
  have hVV : KcShiftReg.VmassR x N k lam = VV lam (Hx127 x N) (Finset.range k) :=
    (VV_eq127 hN hg).symm
  have hκ : KcShiftReg.kappaJR x N k lam (KcShiftTII.Jpar x ι) = P.κ := by
    simp only [KcShiftReg.kappaJR, SMP.κ]; rw [hVV]; rfl
  have hstates := relStates_eq127 hN η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hg hdisj
  unfold KcShiftReg.MRSR SMP.moment
  apply Finset.sum_congr
  · ext γ
    rw [Finset.mem_filter, Finset.mem_filter, hstates]
    refine and_congr_right (fun _ => ?_)
    simp only [KcShiftReg.validLoopR, SMP.allowed, hAY]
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

private theorem family_pow_le127 {k : ℕ} {lam : ℕ → ℝ}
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

private theorem family_C1_sep127 {x : ℝ} {N : ℤ} {k H : ℕ} {lam : ℕ → ℝ}
    (hk : 1 ≤ k) (hH4 : 4 ≤ H)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))
    (hg : GoodScaleS x N k lam)
    (hJp : (Finset.range k).Nonempty) (y : ℕ) (hy_sqf : Squarefree y)
    (hy_pf : ∀ p ∈ y.primeFactors,
      ∃ i ∈ (Finset.range k).erase ((Finset.range k).max' hJp), inIntP lam H i p)
    (hy_one : ∀ i ∈ (Finset.range k).erase ((Finset.range k).max' hJp),
      (y.primeFactors.filter (inIntP lam H i)).card ≤ 1) :
    (y : ℝ) ≤ Real.exp (sc lam ((Finset.range k).max' hJp) / 3) := by
  have hmax : (Finset.range k).max' hJp = k - 1 := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ fun j hj => by have := Finset.mem_range.mp hj; omega
    · exact Finset.le_max' _ _ (Finset.mem_range.mpr (by omega))
  rw [hmax, hg.1 (k - 1) (by omega), show k - 1 + 1 = k by omega]
  have hlamk_nn : 0 ≤ lam k := by
    have h2 : 2 ≤ lam k := hg.2.1 (k - 1) (by omega) |> fun h => by
      rwa [show k - 1 + 1 = k by omega] at h
    linarith
  have hsub_er : (Finset.range k).erase (k - 1) = Finset.range (k - 1) := by
    ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega
  rw [hmax, hsub_er] at hy_pf hy_one
  have hdisj : Set.PairwiseDisjoint (Finset.range (k - 1) : Set ℕ)
      (fun i => y.primeFactors.filter (inIntP lam H i)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun p hpi hpj =>
      ADPARAMS_inInt_disjoint hH4 hij (Finset.mem_filter.mp hpi).2.2.2 (Finset.mem_filter.mp hpj).2.2.2
  have hpf_cov : y.primeFactors = (Finset.range (k - 1)).biUnion
      (fun i => y.primeFactors.filter (inIntP lam H i)) := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp; obtain ⟨i, hi, hpi⟩ := hy_pf p hp; exact ⟨i, hi, hp, hpi⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  have hy_prod : (y : ℝ) = ∏ i ∈ Finset.range (k - 1),
      ∏ p ∈ y.primeFactors.filter (inIntP lam H i), (p : ℝ) := by
    have hnat : y = ∏ i ∈ Finset.range (k - 1),
        ∏ p ∈ y.primeFactors.filter (inIntP lam H i), p := by
      rw [← Finset.prod_biUnion hdisj, ← hpf_cov]
      exact (Nat.prod_primeFactors_of_squarefree hy_sqf).symm
    conv_lhs => rw [hnat]
    push_cast; rfl
  have hper_i : ∀ i ∈ Finset.range (k - 1),
      ∏ p ∈ y.primeFactors.filter (inIntP lam H i), (p : ℝ) ≤ Real.exp (2 * lam (i + 1)) := by
    intro i hi
    have hik : i < k := by have := Finset.mem_range.mp hi; omega
    by_cases hne : (y.primeFactors.filter (inIntP lam H i)).Nonempty
    · have hcard1 : (y.primeFactors.filter (inIntP lam H i)).card = 1 :=
        le_antisymm (hy_one i hi) (Finset.card_pos.mpr hne)
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
      have hpin : inIntP lam H i p := (Finset.mem_filter.mp (hp ▸ Finset.mem_singleton_self p)).2
      rw [hp, Finset.prod_singleton]
      simpa only [hg.1 i hik] using hpin.2.2.2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact Real.one_le_exp (by have := hg.2.1 i hik; linarith)
  have hsum_le : ∑ i ∈ Finset.range (k - 1), 2 * lam (i + 1) ≤ lam k / 3 := by
    have hterm : ∀ i ∈ Finset.range (k - 1),
        2 * lam (i + 1) ≤ (2 * (1 / 7 : ℝ) ^ (k - 1 - i)) * lam k := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have h1 := family_pow_le127 h7 (k - 1 - i) (i + 1) (by omega) (by omega)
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
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hgeom (by norm_num : (0 : ℝ) ≤ 2)) hlamk_nn
      _ = lam k / 3 := by ring
  rw [hy_prod]
  calc ∏ i ∈ Finset.range (k - 1), ∏ p ∈ y.primeFactors.filter (inIntP lam H i), (p : ℝ)
      ≤ ∏ i ∈ Finset.range (k - 1), Real.exp (2 * lam (i + 1)) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) hper_i
    _ = Real.exp (∑ i ∈ Finset.range (k - 1), 2 * lam (i + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (lam k / 3) := Real.exp_le_exp.mpr hsum_le

private theorem tendsto_rpow_le_atTop127 {a b c : ℝ} (hab : a < b) :
    ∀ᶠ L : ℝ in Filter.atTop, c * L ^ a ≤ L ^ b := by
  have h1 := (tendsto_rpow_atTop (sub_pos.mpr hab)).eventually (Filter.eventually_ge_atTop (max c 0))
  filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hLpos : 0 < L := by linarith
  have hle : c ≤ L ^ (b - a) := (le_max_left c 0).trans hL
  calc c * L ^ a ≤ L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hLpos.le a)
    _ = L ^ b := by rw [← Real.rpow_add hLpos, sub_add_cancel]

private theorem eventually_raw_A127 {ι ϱ E₀ t A₀ Bm C_raw : ℝ} {k : ℕ}
    (hι0 : 0 < ι) (hι1 : ι < 1) (hϱ0 : 0 < ϱ) (hE₀ : 0 < E₀) (hE₀t : E₀ < t)
    (h2t : 2 * t < ι * (k : ℝ)) (htϱ : t + ϱ < ι * (k : ℝ))
    (hCraw_pos : 0 < C_raw) (hA0 : 0 ≤ A₀) (hk1 : 1 ≤ k)
    (hBm_def : Bm = 200 * (2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)) :
    ∀ᶠ L : ℝ in Filter.atTop,
      (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4)) ≤ 1 ∧
      C_raw * L ^ (-(ι * (k : ℝ)) / 2) ≤ L ^ (-E₀) / 9 ∧
      C_raw * (2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) +
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4)) ≤ L ^ (-E₀) / 9 ∧
      C_raw * Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-Bm) + L ^ (-(Bm - 1) / 5))) ≤
        L ^ (-E₀) / 9 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkϱι : 0 ≤ (k : ℝ) * (ϱ + ι) := mul_nonneg hk0 (by linarith)
  have hkϱ_le : (k : ℝ) * ϱ ≤ (k : ℝ) * (ϱ + ι) := by nlinarith
  have hBm_big : 4000 ≤ Bm := by rw [hBm_def]; linarith
  have he1 := tendsto_rpow_le_atTop127 (a := -(ι * (k : ℝ)) / 2) (b := -E₀) (c := 9 * C_raw) (by linarith)
  have he2 := tendsto_rpow_le_atTop127 (a := ϱ - ι * (k : ℝ)) (b := -E₀) (c := 36 * C_raw * (k : ℝ)) (by linarith)
  have he3 := tendsto_rpow_le_atTop127 (a := (k : ℝ) * ϱ - Bm / 4) (b := -E₀)
    (c := 1800 * C_raw * (3 * (k : ℝ)) ^ k) (by rw [hBm_def]; linarith)
  have he4 := tendsto_rpow_le_atTop127 (a := (k : ℝ) * ϱ - (Bm - 1) / 5) (b := -2 * E₀)
    (c := 162 * C_raw ^ 2 * (3 * (k : ℝ)) ^ k) (by rw [hBm_def]; linarith)
  have he6 := tendsto_rpow_le_atTop127 (a := -E₀) (b := 0) (c := 1 / (9 * C_raw)) (by linarith)
  have _ := hι1
  have _ := hk1
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), he1, he2, he3, he4, he6]
    with L hL4 h1 h2 h3 h4 h6
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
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
  exact ⟨hraw1, ht1, ht2, ht3⟩

private theorem eventually_raw_B127 {ι ϱ E₀ t A₀ Bm : ℝ} {k : ℕ}
    (hι0 : 0 < ι) (hι1 : ι < 1) (hϱ0 : 0 < ϱ) (hE₀ : 0 < E₀) (hE₀t : E₀ < t) (hA0 : 0 ≤ A₀)
    (hBm_def : Bm = 200 * (2 * t + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)) :
    ∀ᶠ L : ℝ in Filter.atTop,
      L ^ ι * L ^ (-Bm) ≤ 1 ∧
      ((2 * (k : ℝ) * L ^ ϱ) ^ k) *
        (L ^ (-(Bm - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) + L ^ ι * L ^ (-Bm)) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkϱι : 0 ≤ (k : ℝ) * (ϱ + ι) := mul_nonneg hk0 (by linarith)
  have hBm_big : 4000 ≤ Bm := by rw [hBm_def]; linarith
  have he5 := tendsto_rpow_le_atTop127 (a := (k : ℝ) * ϱ + (k : ℝ) * ι - (Bm - 1) / 200) (b := 0)
    (c := 3 * (2 * (k : ℝ)) ^ k * (2 : ℝ) ^ k) (by rw [hBm_def]; linarith)
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ), he5] with L hL4 h5
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLι : L ^ ι * L ^ (-Bm) ≤ 1 := by
    rw [← Real.rpow_add hLpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hC2_bd : ((2 * (k : ℝ) * L ^ ϱ) ^ k) *
      (L ^ (-(Bm - 1) / 5) + (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) + L ^ ι * L ^ (-Bm)) ≤ 1 := by
    rw [Real.rpow_zero] at h5
    have ha : (1 : ℝ) ≤ (2 * L ^ ι) ^ k :=
      one_le_pow₀ (by linarith only [Real.one_le_rpow hL1 hι0.le])
    have h1_le : L ^ (-(Bm - 1) / 5) ≤ (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) := by
      have hb : L ^ (-(Bm - 1) / 5) ≤ L ^ (-(Bm - 1) / 200) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc L ^ (-(Bm - 1) / 5) = 1 * L ^ (-(Bm - 1) / 5) := (one_mul _).symm
        _ ≤ (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) :=
            mul_le_mul ha hb (Real.rpow_nonneg hLpos.le _) (by positivity)
    have h2_le : L ^ ι * L ^ (-Bm) ≤ (2 * L ^ ι) ^ k * L ^ (-(Bm - 1) / 200) := by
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
  exact ⟨hLι, hC2_bd⟩

private theorem goodScale_and_Y_bounds127 {x θ₂ Bm B₀ : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    (hx3 : 3 ≤ x) (hN : N ≠ 0) (hk1 : 1 ≤ k) (hθ₂ : 0 < θ₂)
    (hL30 : 30 ≤ Real.log x) (hc4 : 5 ≤ Real.log x ^ (1 - θ₂))
    (hc5 : 40 ≤ Bm * Real.log (Real.log x)) (hBm_le : Bm ≤ B₀) (hB36 : 36 ≤ B₀)
    (hF : KcShiftTII.Family x k lam B₀ θ₂) (hY1 : 1 ≤ Y)
    (hAYne : (KcShiftReg.AYR x N k lam Y).Nonempty) :
    GoodScaleS x N k lam ∧
    (∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j)) ∧
    Real.log (Y : ℝ) + 1 ≤ Real.log x ∧
    4 * Y ≤ Hx127 x N ∧
    Real.log x ^ (Bm - 1) ≤ (Y : ℝ) ∧
    40 ≤ lam 1 ∧
    Bm * Real.log (Real.log x) ≤ lam 1 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k → lam 1 ≤ lam i) := by
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hL1_lt : 1 < L := by linarith
  have hxL : Real.exp L = x := Real.exp_log hx0
  have hF1 : Bm * Real.log L ≤ lam 1 :=
    le_trans (mul_le_mul_of_nonneg_right hBm_le (Real.log_nonneg hL1)) hF.1
  have h40 : 40 ≤ lam 1 := hc5.trans hF1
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
  have hgs : GoodScaleS x N k lam := by
    refine ⟨fun j hj => ?_, fun j hj => ?_, ?_⟩
    · unfold sc
      rw [ite_eq_left]
      intro i hi
      have h7 := hseven (i + 1) (j + 1) (by omega) (by omega) (by omega)
      have hp := hmono (i + 1) (by omega) (by omega)
      linarith
    · have := hmono (j + 1) (by omega) (by omega); linarith
    · calc Real.exp (2 * ∑ j ∈ Finset.range k, lam (j + 1)) ≤ Real.exp L :=
            Real.exp_le_exp.mpr (by linarith)
        _ = x := hxL
        _ ≤ (Mx x N : ℝ) := by linarith
  have hdisj : ∀ i j : Fin k, i ≠ j →
      Disjoint (KcShiftReg.markSetR x N k lam i) (KcShiftReg.markSetR x N k lam j) :=
    fun i j hij => KcShiftReg.markSetR_disjoint hF (by linarith) hL1_lt hij
  obtain ⟨a, ha⟩ := hAYne
  unfold KcShiftReg.AYR at ha
  have haY := Finset.mem_filter.mp ha
  have haIcc := Finset.mem_Icc.mp haY.1
  obtain ⟨f, hf, hfa⟩ := (inAR_iff_prod127 hdisj a).mp haY.2
  have hfm := fun i => mem_markSetR127.mp (hf i)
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
  have hYH : 4 * Y ≤ Hx127 x N := by
    have : ((4 * Y : ℕ) : ℝ) ≤ (Mx x N : ℝ) := by push_cast; linarith
    exact (by exact_mod_cast this : 4 * Y ≤ Mx x N).trans (Mx_le_Hx127 hN)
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
      linarith [hF1]
    have hsplit : L ^ Bm = L ^ (Bm - 1) * L := by
      rw [← Real.rpow_add_one hLpos.ne']; ring_nf
    have hp := Real.rpow_nonneg hLpos.le (Bm - 1)
    nlinarith only [hL30, hle, hlt, hexp, hsplit, hp, haY4]
  exact ⟨hgs, hdisj, hlogY, hYH, hYlo, h40, hF1, hmono⟩

private theorem vj_and_firstScale127 {x θ₂ B₀ Bm : ℝ} {N : ℤ} {k Y : ℕ} {lam : ℕ → ℝ}
    (hx3 : 3 ≤ x) (hN : N ≠ 0) (hNx : (N.natAbs : ℝ) ≤ x) (hk1 : 1 ≤ k)
    (hB36 : 36 ≤ B₀) (hL30 : 30 ≤ Real.log x)
    (hF : KcShiftTII.Family x k lam B₀ θ₂) (hgs : GoodScaleS x N k lam)
    (h40 : 40 ≤ lam 1) (hF1 : Bm * Real.log (Real.log x) ≤ lam 1)
    (hmono : ∀ i : ℕ, 1 ≤ i → i ≤ k → lam 1 ≤ lam i)
    (η ψ : ℝ → ℝ) (A₀ ι ϱ : ℝ) (M₁ M₂ D : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) (h : ℕ → ℂ) :
    let P := mkP127 x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h
    (∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) ∧
    lam 1 ≤ P.firstScale ∧
    Bm * Real.log (Real.log x) ≤ P.firstScale ∧
    Real.exp (-P.firstScale) ≤ Real.log x ^ (-Bm) := by
  intro P
  have hLpos : 0 < Real.log x := by linarith
  have hVold : ∀ i : Fin k, (1 : ℝ) / 24 ≤
      ∑ ℓ ∈ KcShiftTII.markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ) := by
    intro i
    have hT : 40 ≤ lam ((i : ℕ) + 1) := le_trans h40 (hmono ((i : ℕ) + 1) (by omega) (by omega))
    have hfull := VJ_sum_inv_primes_exp_interval_ge hT
    have hsub : (Finset.Icc 1 ⌊Real.exp (2 * lam ((i : ℕ) + 1))⌋₊).filter
        (fun p : ℕ => p.Prime ∧ Real.exp (lam ((i : ℕ) + 1)) < (p : ℝ)) ⊆
        KcShiftTII.markSet x N k lam i := by
      intro p hp
      obtain ⟨hpI, hpr, hlo⟩ := Finset.mem_filter.mp hp
      have hple : (p : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)) :=
        le_trans (by exact_mod_cast (Finset.mem_Icc.mp hpI).2) (Nat.floor_le (Real.exp_pos _).le)
      have hpM : (p : ℝ) ≤ Mx x N := hple.trans (exp_two_le hgs i.2)
      rw [mem_markSetS]
      exact ⟨⟨(Finset.mem_Icc.mp hpI).1, by exact_mod_cast hpM⟩, hpr, hlo, hple⟩
    exact hfull.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  have hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    show (1 : ℝ) / 30 ≤ Vj lam (Hx127 x N) j
    rw [Vj_eq127 hN hgs ⟨j, hjk⟩]
    exact KcShiftReg.VmassR_lower_factor hx3 hN hNx hF (by linarith only [hB36]) hL30 hVold ⟨j, hjk⟩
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
  have hfsB : Bm * Real.log (Real.log x) ≤ P.firstScale := hF1.trans hfs
  have hexp_first : Real.exp (-P.firstScale) ≤ Real.log x ^ (-Bm) := by
    have := rpow_of_le_logS hLpos hfsB 1 one_pos
    simpa only [div_one] using this
  exact ⟨hv, hfs, hfsB, hexp_first⟩

private theorem raw_third_bound127 {x ι ϱ E₀ Bm C_raw : ℝ} {k Y Y₀ : ℕ}
    {P : SMP}
    (hPk : P.k = k) (hPY : P.Y = Y) (hPL : P.Lv = Real.log x)
    (hPJn : P.Jn = KcShiftTII.Jpar x ι) (hPslot : (Real.log x) ^ (ι * (k : ℝ)) ≤ (P.slotNumber : ℝ))
    (hk1 : 1 ≤ k) (hL30 : 30 ≤ Real.log x) (hι0 : 0 < ι)
    (hCraw_pos : 0 < C_raw)
    (hfsB : Bm * Real.log (Real.log x) ≤ P.firstScale)
    (hexp_first : Real.exp (-P.firstScale) ≤ Real.log x ^ (-Bm))
    (hYlo : Real.log x ^ (Bm - 1) ≤ (Y : ℝ))
    (hY₀_le : (Y₀ : ℝ) ≤ Real.log x ^ (Bm - 1))
    (hLιB : Real.log x ^ ι * Real.log x ^ (-Bm) ≤ 1)
    (hC2_num : ((2 * (k : ℝ) * Real.log x ^ ϱ) ^ k) *
      (Real.log x ^ (-(Bm - 1) / 5) + (2 * Real.log x ^ ι) ^ k * Real.log x ^ (-(Bm - 1) / 200) +
        Real.log x ^ ι * Real.log x ^ (-Bm)) ≤ 1)
    (hraw1_num : 2 * (k : ℝ) * Real.log x ^ (ϱ - ι * (k : ℝ)) +
      100 * (3 * (k : ℝ) * Real.log x ^ ϱ) ^ k * Real.log x ^ (-Bm / 4) ≤ 1)
    (ht1 : C_raw * Real.log x ^ (-(ι * (k : ℝ)) / 2) ≤ Real.log x ^ (-E₀) / 9)
    (ht2 : C_raw * (2 * (k : ℝ) * Real.log x ^ (ϱ - ι * (k : ℝ)) +
      100 * (3 * (k : ℝ) * Real.log x ^ ϱ) ^ k * Real.log x ^ (-Bm / 4)) ≤ Real.log x ^ (-E₀) / 9)
    (ht3 : C_raw * Real.sqrt ((3 * (k : ℝ) * Real.log x ^ ϱ) ^ k *
      (Real.log x ^ (-Bm) + Real.log x ^ (-(Bm - 1) / 5))) ≤ Real.log x ^ (-E₀) / 9)
    (hm : (((k * (2 * P.R) : ℕ)) : ℝ) ≤ 2 * (k : ℝ) * Real.log x ^ ϱ)
    (hm1_3k : (((k * (2 * P.R) : ℕ)) : ℝ) + 1 ≤ 3 * (k : ℝ) * Real.log x ^ ϱ)
    (hraw_apply : Y₀ ≤ P.Y →
      (P.Jn : ℝ) * Real.exp (-P.firstScale) ≤ 1 →
      ((k * (2 * P.R) : ℕ) : ℝ) ^ k *
        ((P.Y : ℝ) ^ (-(1 : ℝ) / 5) + (((P.Jn + 1) ^ k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
          (P.Jn : ℝ) * Real.exp (-P.firstScale)) ≤ 1 →
      P.rawSaving (k * (2 * P.R)) ≤ 1 →
      weightedBound P.weight (P.offMatrix (rawH P.hw P.ψ P.Y) (k * (2 * P.R)))
        (C_raw * (1 / Real.sqrt (P.slotNumber : ℝ) + P.rawSaving (k * (2 * P.R)) +
          Real.sqrt ((((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k *
            (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5)))))) :
    weightedBound P.weight (P.offMatrix (rawH P.hw P.ψ P.Y) (P.k * (2 * P.R)))
      (P.Lv ^ (-E₀) / 3) := by
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLι1 : 1 ≤ L ^ ι := Real.one_le_rpow hL1 hι0.le
  have hJ_le : (P.Jn : ℝ) ≤ L ^ ι := by
    rw [hPJn]; exact Nat.floor_le (Real.rpow_nonneg hLpos.le ι)
  have hJ1_le : (P.Jn : ℝ) + 1 ≤ 2 * L ^ ι := by linarith only [hJ_le, hLι1]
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
    rw [hPk]
    have h1 : ((k * (2 * P.R) : ℕ) : ℝ) / (P.slotNumber : ℝ) ≤ 2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) := by
      have hsl_pos : (0 : ℝ) < (P.slotNumber : ℝ) := by
        unfold KcThm26.CM.KcShiftSharp.SMP.slotNumber; positivity
      calc ((k * (2 * P.R) : ℕ) : ℝ) / (P.slotNumber : ℝ)
          ≤ (2 * (k : ℝ) * L ^ ϱ) / L ^ (ι * (k : ℝ)) :=
            div_le_div₀ (by positivity) hm (Real.rpow_pos_of_pos hLpos _) hPslot
        _ = 2 * (k : ℝ) * L ^ (ϱ - ι * (k : ℝ)) := by
            rw [mul_div_assoc, Real.rpow_sub hLpos]
    have h2 : Real.exp (-P.firstScale / 4) ≤ L ^ (-Bm / 4) :=
      rpow_of_le_logS hLpos hfsB 4 (by norm_num)
    have h3 : 100 * (((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k * Real.exp (-P.firstScale / 4) ≤
        100 * (3 * (k : ℝ) * L ^ ϱ) ^ k * L ^ (-Bm / 4) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm1_3k k) (by norm_num))
        h2 (Real.exp_pos _).le (by positivity)
    linarith only [h1, h3]
  have hC2_P : ((k * (2 * P.R) : ℕ) : ℝ) ^ k *
      ((P.Y : ℝ) ^ (-(1 : ℝ) / 5) + (((P.Jn + 1) ^ k : ℕ) : ℝ) * (P.Y : ℝ) ^ (-(1 : ℝ) / 200) +
        (P.Jn : ℝ) * Real.exp (-P.firstScale)) ≤ 1 := by
    rw [hPY]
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
  have hraw_P := hraw_apply (by rw [hPY]; exact_mod_cast hY₀_le.trans hYlo)
    ((mul_le_mul hJ_le hexp_first (Real.exp_pos _).le (Real.rpow_nonneg hLpos.le _)).trans hLιB)
    hC2_P (hrawSav_le.trans hraw1_num)
  rw [hPk, hPL]
  refine P.weighted_bound_mono _ hraw_P ?_
  have hp1 : 1 / Real.sqrt (P.slotNumber : ℝ) ≤ L ^ (-(ι * (k : ℝ)) / 2) := by
    have hsq : Real.sqrt (L ^ (ι * (k : ℝ))) = L ^ ((ι * (k : ℝ)) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
    have hle : L ^ ((ι * (k : ℝ)) / 2) ≤ Real.sqrt (P.slotNumber : ℝ) :=
      hsq ▸ Real.sqrt_le_sqrt hPslot
    have hinv : 1 / L ^ ((ι * (k : ℝ)) / 2) = L ^ (-(ι * (k : ℝ)) / 2) := by
      rw [one_div, ← Real.rpow_neg hLpos.le]; congr 1; ring
    rw [← hinv]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hLpos _) hle
  have hp3 : Real.sqrt ((((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k *
      (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))) ≤
      Real.sqrt ((3 * (k : ℝ) * L ^ ϱ) ^ k * (L ^ (-Bm) + L ^ (-(Bm - 1) / 5))) := by
    rw [hPY]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hm1_3k k) (by linarith only [hexp_first, hY_neg5])
      (by positivity) (by positivity)
  have h1' : C_raw * (1 / Real.sqrt (P.slotNumber : ℝ)) ≤ L ^ (-E₀) / 9 :=
    (mul_le_mul_of_nonneg_left hp1 hCraw_pos.le).trans ht1
  have h2' : C_raw * P.rawSaving (k * (2 * P.R)) ≤ L ^ (-E₀) / 9 :=
    (mul_le_mul_of_nonneg_left hrawSav_le hCraw_pos.le).trans ht2
  have h3' : C_raw * Real.sqrt ((((k * (2 * P.R) : ℕ) : ℝ) + 1) ^ k *
      (Real.exp (-P.firstScale) + (P.Y : ℝ) ^ (-(1 : ℝ) / 5))) ≤ L ^ (-E₀) / 9 :=
    (mul_le_mul_of_nonneg_left hp3 hCraw_pos.le).trans ht3
  linarith only [h1', h2', h3']

theorem minContr127_aux : KcShiftCor127.MinContr127Stmt := by
  intro θ₂ ζ ι ϱ δ C E ε₁ ζβ k hPar η ψ hη hψ
  have hPF := KcShiftCor127.paramHyp127_facts hPar
  obtain ⟨hθ₂, _hθ₂', _hθζ, _hζ, _hζ56, hι0, hιϱ, hϱ_lt, _hδ0, _hδ1, _hC, _hE,
    _hε10, _hε1δ, _hζβ, hE₀, hk1, _hιk⟩ := hPar
  obtain ⟨hE₀t, h2t, htϱ, _, _, _, _, _, hB36, _, hBm_le, _, _, _⟩ := hPF
  obtain ⟨_hηs, _hη0, hηb⟩ := hη
  obtain ⟨hψs, _hψ1, hψ0, hψe, hψb⟩ := hψ
  set E₀ : ℝ := KcShiftCor127.Fpar127 C E ζ ζβ with hE₀def
  set t : ℝ := KcShiftCor127.tpar127 C E ζ ζβ ι ϱ k with htdef
  set A₀ : ℝ := KcShiftCor127.A0127 C E ζ ζβ ι ϱ k with hA₀def
  have hϱ : ϱ < 1 := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  have hι1 : ι < 1 := by linarith
  have htA : t + 1 ≤ A₀ := by rw [hA₀def]; unfold KcShiftCor127.A0127 KcShiftReg.A0R; linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hA0 : 0 ≤ A₀ := by linarith
  obtain ⟨Cu, hCu, hUn⟩ := unlinked_mainS (k := k) η hηb ψ hψs hψ0
  obtain ⟨Y₀, _hY₀_106, C_raw, hCraw_pos, hraw_op⟩ :=
    KcThm26.CM.KcShiftSharp.SMP.raw_off_bound_sharp hk1
  set c_par : ℝ := 1 + 3 * A₀ + 2 * (k : ℝ) with hc_par
  set Bm : ℝ := 200 * (2 * t + 2 * c_par + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20) with hBm
  have hkϱι : 0 ≤ (k : ℝ) * (ϱ + ι) := mul_nonneg hk0 (by linarith)
  have hBpos : 0 < Bm := by rw [hBm, hc_par]; linarith
  set K2 : ℝ := 16 * 10 ^ 14 * (180 : ℝ) ^ k with hK2
  set K1 : ℝ := 6 * Cu + 108 * K2 ^ 2 + 1 with hK1def
  have hg0 : 0 < t - E₀ := by linarith
  have hBm_big : 4000 ≤ Bm := by rw [hBm, hc_par]; linarith
  have hev_base : ∀ᶠ L : ℝ in Filter.atTop,
      30 ≤ L ∧ K1 ≤ L ^ (t - E₀) ∧
      2 * (k : ℝ) + 1 ≤ L ^ (1 - ϱ) ∧ 5 ≤ L ^ (1 - θ₂) ∧
      40 ≤ Bm * Real.log L ∧ (Y₀ : ℝ) ≤ L ^ (Bm - 1) := by
    filter_upwards [Filter.eventually_ge_atTop (30 : ℝ),
      (tendsto_rpow_atTop hg0).eventually_ge_atTop K1,
      (tendsto_rpow_atTop (by linarith : 0 < 1 - ϱ)).eventually_ge_atTop (2 * (k : ℝ) + 1),
      (tendsto_rpow_atTop (by linarith : 0 < 1 - θ₂)).eventually_ge_atTop 5,
      (Real.tendsto_log_atTop.const_mul_atTop hBpos).eventually_ge_atTop 40,
      (tendsto_rpow_atTop (by linarith : (0 : ℝ) < Bm - 1)).eventually_ge_atTop (Y₀ : ℝ)]
      with L h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hev_rawA := eventually_raw_A127 hι0 hι1 hϱ0 hE₀ hE₀t h2t htϱ hCraw_pos hA0 hk1 hBm
  have hev_rawB := eventually_raw_B127 hι0 hι1 hϱ0 hE₀ hE₀t hA0 hBm
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp (hev_base.and (hev_rawA.and hev_rawB))
  refine ⟨1, one_pos, max 3 (Real.exp (max L0 30)), le_max_left _ _, ?_⟩
  intro x hx N hN hN35 lam hF M₁ M₂ Y D hMR h hh s hs t₀ ht₀ r hr
  have hx3 : (3 : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hxe : Real.exp (max L0 30) ≤ x := (le_max_right _ _).trans hx
  set L := Real.log x with hLdef
  have hLge : max L0 30 ≤ L := by
    rw [hLdef, ← Real.log_exp (max L0 30)]
    exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨⟨hL30, hK1, hc3, hc4, hc5, hY₀_le⟩,
          ⟨hraw1_num, ht1, ht2, ht3⟩, ⟨hLιB, hC2_num⟩⟩ := hL0 L ((le_max_left _ _).trans hLge)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hNx : (N.natAbs : ℝ) ≤ x := by
    calc (N.natAbs : ℝ) ≤ x ^ (3 / 5 : ℝ) := hN35
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  obtain ⟨_, _, _, _, hY1, hAYne, hD1, _, _⟩ := hMR
  obtain ⟨hgs, hdisj, hlogY, hYH, hYlo, h40, hF1, hmono⟩ :=
    goodScale_and_Y_bounds127 hx3 hN hk1 hθ₂ hL30 hc4 hc5 hBm_le hB36 hF hY1 hAYne
  set Wbox : ℤ := KcShiftTII.Wpar (KcShiftTII.Rpar x ϱ) D Y
  set P := mkP127 x N k lam η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h with hPdef
  have hH4 : 4 ≤ P.H := by show 4 ≤ Hx127 x N; omega
  have hsc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r :=
    ⟨Finset.card_range k, hY1, hD1, hs, ht₀, hr⟩
  obtain ⟨hv, hfs, hfsB, hexp_first⟩ :=
    vj_and_firstScale127 hx3 hN hNx hk1 hB36 hL30 hF hgs h40 hF1 hmono η ψ A₀ ι ϱ M₁ M₂ D Wbox s t₀ r h
  have hL6 : 6 ≤ P.Lv := by show 6 ≤ L; linarith
  have hP1 : 1 ≤ P.level := Real.one_le_rpow hL1 hA0
  have h40' : 40 ≤ P.firstScale := h40.trans hfs
  have hY10 : L ^ (10 * A₀) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm, hc_par]; linarith only [hA0, hk0, hE₀, hE₀t, hkϱι])).trans hYlo
  have hPY : 2 * L ^ A₀ ≤ (Y : ℝ) := by
    have e1 : L ^ (A₀ + 1) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le hL1 (by rw [hBm, hc_par]; linarith only [hA0, hk0, hE₀, hE₀t, hkϱι])).trans hYlo
    rw [Real.rpow_add_one hLpos.ne'] at e1
    have hLA0 := Real.rpow_nonneg hLpos.le A₀
    nlinarith only [e1, hL30, hLA0]
  have hun : ∀ d, IsProdCard P.lam P.H P.Jp (P.Jn) d → P.D ≤ d → d < 2 * P.D →
      ∀ v : Point, Int.gcd v.1 v.2 = 1 →
        OpBound (wgS P.wbox P.Y d P.r v ×ˢ Ad P.lam P.H P.Jp P.Y d)
          (ukH P.lam P.H P.Jp P.Y d P.η P.ψ P.level P.hw) (P.Lv ^ (-E₀) / 3) := by
    intro d _ hDd hd2 v hv'
    refine (hUn lam (Hx127 x N) hH4 (Finset.range k) (Finset.card_range k) hv P.wbox s r
      (fun w hw => ⟨P.wprim w hw, P.wtau w hw⟩) hs Y D d (L ^ A₀) hY1 hP1 hPY hD1 hDd hd2
      v hv' h hh).mono ?_
    have h6 : 6 * Cu ≤ K1 := by
      have hnn : 0 ≤ 108 * K2 ^ 2 := by positivity
      rw [hK1def]; linarith only [hnn]
    exact absorb_unlS (by linarith only [hL30]) hCu htA hA0 hY10 hlogY (by linarith only [h6, hK1])
  have hR : (P.R : ℝ) ≤ L ^ ϱ := R_leS hL1 hϱ0.le
  have hLϱ1 : 1 ≤ L ^ ϱ := Real.one_le_rpow hL1 hϱ0.le
  have hJ1_ge : L ^ ι ≤ (P.Jn : ℝ) + 1 := (Nat.lt_floor_add_one (L ^ ι)).le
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
  have hK1a : 1 ≤ K1 := by
    have hnn : 0 ≤ 108 * K2 ^ 2 := by positivity
    rw [hK1def]; linarith only [hCu, hnn]
  have hmaj := maj_numS (k := k) (K2 := K2) (A := A₀) (B := Bm) (t := t) (Y := Y)
    (fs := P.firstScale) hL1 (by positivity) hA0 (Nat.cast_nonneg _) hm1 hfsB hYlo
    (by rw [hBm, hc_par]; linarith only [hA0, hk0, hE₀, hE₀t, hkϱι]) (by linarith only [hBm_big])
  have hmajRC : (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k * P.majorSaving) *
        (16 * 10 ^ 14 * (180 : ℝ) ^ P.k * P.level ^ 3 *
        (((P.k * (2 * P.R) : ℕ) : ℝ) + 1) ^ P.k) ≤ (P.Lv ^ (-E₀) / 6) ^ 2 := by
    apply fin_numS (K1 := K1) (t := t) hL1 _ hK1 hK1a
    refine hmaj.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hLpos _).le
    rw [hK1def]; linarith
  have hraw_third : weightedBound P.weight (P.offMatrix (rawH P.hw P.ψ P.Y) (P.k * (2 * P.R)))
      (P.Lv ^ (-E₀) / 3) :=
    raw_third_bound127 (P := P) rfl rfl rfl rfl hsl hk1 hL30 hι0
      hCraw_pos hfsB hexp_first hYlo hY₀_le hLιB hC2_num hraw1_num ht1 ht2 ht3 hm hm1_3k
      (fun hY0P hJ1P hC2P hRS1P => hraw_op P (k * (2 * P.R)) rfl hH4 hsc hηb hψb hψe hh hYH h40'
        hY0P hv (fun hJp' y hy_sqf hy_pf hy_one => family_C1_sep127 hk1 hH4 hF.2.2 hgs hJp' y hy_sqf hy_pf hy_one)
        hJ1P hC2P hRS1P)
  have hbound := KcThm26.CM.KcShiftSharp.moment_step_sharp P (E := E₀) hH4 hsc hv hηb hψe hψb hh
    hψ0 hL6 hP1 hYH hun hraw_third hmajRC
  rw [moment_eq127 hN η ψ A₀ ι ϱ M₁ M₂ Y D Wbox s t₀ r h hgs hdisj, one_mul]
  refine hbound.trans (le_of_eq ?_)
  show L ^ (-((2 * KcShiftTII.Rpar x ϱ : ℕ) : ℝ) * E₀) = _
  push_cast
  ring_nf

end

end KcThm26.CM.Cor127Contr

theorem KcShiftCor127.minContr127 : KcShiftCor127.MinContr127Stmt :=
  KcThm26.CM.Cor127Contr.minContr127_aux
