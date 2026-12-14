import Mathlib
import Conjectures.Erdos.P1083.Part053

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackB.PointIntegralSupport
noncomputable section
namespace DistinctDistances.TrackB.PointIntegral
noncomputable section
open Polynomial Filter
theorem exists_ne_zero_minor_of_linearIndependent {K : Type*} [Field K]
    {ρ : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (B : Matrix S (Fin ρ) K)
    (h : LinearIndependent K (fun j : Fin ρ => fun i : S => B i j)) :
    ∃ e : Fin ρ ↪ S, Matrix.det (B.submatrix (⇑e) id) ≠ 0 := by
  revert S B h
  induction ρ with
  | zero =>
    intro S _ _ B _
    refine ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, ?_⟩
    rw [Matrix.det_fin_zero]
    exact one_ne_zero
  | succ ρ ih =>
    intro S _ _ B h
    have h0 : (fun i : S => B i 0) ≠ 0 := h.ne_zero 0
    obtain ⟨r, hr⟩ : ∃ r, B r 0 ≠ 0 := by
      by_contra hc
      rw [not_exists] at hc
      apply h0
      funext i
      exact not_not.mp (hc i)
    set t : Fin ρ → K := fun j => B r (Fin.succ j) / B r 0 with htdef
    set B' : Matrix { s : S // s ≠ r } (Fin ρ) K :=
      fun s j => B ↑s (Fin.succ j) - B ↑s 0 * t j with hB'def
    have hB' : LinearIndependent K (fun j : Fin ρ => fun s : { s : S // s ≠ r } => B' s j) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      set c : Fin (ρ + 1) → K := Fin.cons (-(∑ j, g j * t j)) g with hcdef
      have hBc : ∑ k, c k • (fun i : S => B i k) = 0 := by
        have hrow : ∀ i' : S, (∑ k, c k • (fun i : S => B i k)) i'
            = c 0 • B i' 0 + ∑ j, c (Fin.succ j) • B i' (Fin.succ j) := by
          intro i'
          rw [Finset.sum_apply, Fin.sum_univ_succ]
          simp only [Pi.smul_apply]
        have hR : (∑ k, c k • (fun i : S => B i k)) r = 0 := by
          rw [hrow r]
          simp only [hcdef, Fin.cons_zero, Fin.cons_succ, smul_eq_mul]
          have hmul : (∑ j, g j * B r (Fin.succ j)) = (∑ j, g j * t j) * B r 0 := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            simp only [htdef]
            field_simp
          rw [hmul]
          ring
        have hN : ∀ i' : S, i' ≠ r →
            (∑ k, c k • (fun i : S => B i k)) i' = 0 := by
          intro i' hir
          rw [hrow i']
          simp only [hcdef, Fin.cons_zero, Fin.cons_succ, smul_eq_mul]
          have hs0 : (∑ j, g j • (fun s : { s : S // s ≠ r } => B' s j)) ⟨i', hir⟩ = 0 :=
            congrFun hg ⟨i', hir⟩
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs0
          have hs1 : (∑ j, g j * B i' (Fin.succ j)) = (∑ j, g j * t j) * B i' 0 := by
            have hrel : (∑ j, g j * (B i' (Fin.succ j) - B i' 0 * t j)) = 0 := by
              have := hs0
              simp only [hB'def] at this
              exact this
            simp only [mul_sub, Finset.sum_sub_distrib] at hrel
            have e2 : (∑ j, g j * (B i' 0 * t j)) = (∑ j, g j * t j) * B i' 0 := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro j _
              ring
            have hsub := sub_eq_zero.mp hrel
            rwa [e2] at hsub
          rw [hs1]
          ring
        funext i'
        by_cases hir : i' = r
        · rw [hir]; exact hR
        · exact hN i' hir
      have hc0 := (Fintype.linearIndependent_iff.mp h) c hBc (Fin.succ i)
      simpa [hcdef, Fin.cons_succ] using hc0
    obtain ⟨e', he'⟩ := ih _ hB'
    set f : Fin ρ → S := fun j => ((e' j) : S) with hfdef
    have mk_succ : ∀ (a : Fin (ρ + 1)) (k : ℕ) (hk : k < ρ),
        a.val = k + 1 → a = Fin.succ ⟨k, hk⟩ := by
      intro a k hk h
      apply Fin.ext
      rw [Fin.val_succ]
      show a.val = k + 1
      exact h
    have einj : Function.Injective (Fin.cons r f) := by
      intro a b hab
      have hai := a.isLt
      have hbi := b.isLt
      match ha : a.val, hb : b.val with
      | 0, 0 => exact Fin.ext (by omega)
      | 0, k + 1 =>
        have a0 : a = 0 := Fin.ext ha
        have hbk : b = Fin.succ ⟨k, by omega⟩ := mk_succ b k (by omega) hb
        rw [a0, hbk, Fin.cons_zero, Fin.cons_succ] at hab
        exact absurd hab.symm (e' ⟨k, by omega⟩).2
      | k + 1, 0 =>
        have b0 : b = 0 := Fin.ext hb
        have hak : a = Fin.succ ⟨k, by omega⟩ := mk_succ a k (by omega) ha
        rw [b0, hak, Fin.cons_zero, Fin.cons_succ] at hab
        exact absurd hab (e' ⟨k, by omega⟩).2
      | k + 1, l + 1 =>
        have hak : a = Fin.succ ⟨k, by omega⟩ := mk_succ a k (by omega) ha
        have hbl : b = Fin.succ ⟨l, by omega⟩ := mk_succ b l (by omega) hb
        rw [hak, hbl, Fin.cons_succ, Fin.cons_succ] at hab
        have heq : e' ⟨k, by omega⟩ = e' ⟨l, by omega⟩ := Subtype.ext hab
        have hij : (⟨k, by omega⟩ : Fin ρ) = ⟨l, by omega⟩ := e'.injective heq
        have hkl : k = l := congrArg Fin.val hij
        exact Fin.ext (by omega)
    set U : Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) K := fun i j =>
      if j = 0 then (if i = 0 then 1 else 0)
      else (if i = j then (1 : K) else if i = 0 then -(B r j / B r 0) else 0) with hUdef
    have hU00 : U 0 0 = 1 := by
      rw [hUdef]
      show (if (0 : Fin (ρ+1)) = 0 then (if (0 : Fin (ρ+1)) = 0 then (1:K) else 0) else _) = 1
      rw [if_pos rfl, if_pos rfl]
    have hUsucc0 : ∀ i : Fin ρ, U i.succ 0 = 0 := by
      intro i
      rw [hUdef]
      show (if (0 : Fin (ρ+1)) = 0 then (if i.succ = 0 then (1:K) else 0) else _) = 0
      rw [if_pos rfl, if_neg (Fin.succ_ne_zero i)]
    have hU0succ : ∀ j : Fin ρ, U 0 j.succ = -(B r j.succ / B r 0) := by
      intro j
      rw [hUdef]
      show (if j.succ = 0 then _ else (if (0 : Fin (ρ+1)) = j.succ then (1:K)
        else if (0 : Fin (ρ+1)) = 0 then -(B r j.succ / B r 0) else 0)) = _
      rw [if_neg (Fin.succ_ne_zero j), if_neg (Ne.symm (Fin.succ_ne_zero j)), if_pos rfl]
    have hUsuccsucc : ∀ i j : Fin ρ, U i.succ j.succ
        = (if i = j then (1 : K) else 0) := by
      intro i j
      rw [hUdef]
      show (if j.succ = 0 then _ else (if i.succ = j.succ then (1:K)
        else if i.succ = 0 then _ else 0)) = _
      rw [if_neg (Fin.succ_ne_zero j)]
      by_cases hij : i = j
      · rw [if_pos (by rw [hij])]
        simp only [if_pos hij]
      · rw [if_neg (fun hcon => hij (Fin.succ_inj.mp hcon))]
        rw [if_neg (Fin.succ_ne_zero i), if_neg hij]
    have hsub00 : (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 0 = B r 0 := by
      simp [Matrix.submatrix_apply, Fin.cons_zero]
    have hsubrow : ∀ j : Fin (ρ + 1),
        (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 j = B r j := by
      intro j
      simp [Matrix.submatrix_apply, Fin.cons_zero]
    have hCU00 : ((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U) 0 0) = B r 0 := by
      rw [Matrix.mul_apply]
      have hcol : ∀ k : Fin (ρ + 1),
          (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 k * U k 0
            = (if k = 0 then (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 k else 0) := by
        intro k
        by_cases hk : k = 0
        · rw [if_pos hk]
          have hUk : U k 0 = 1 := by rw [hk]; exact hU00
          rw [hUk, mul_one]
        · rw [if_neg hk]
          have hUk : U k 0 = 0 := by
            obtain ⟨k', hk'⟩ : ∃ k' : Fin ρ, k = k'.succ :=
              ⟨k.pred hk, (Fin.succ_pred k hk).symm⟩
            rw [hk', hUsucc0]
          rw [hUk, mul_zero]
      simp only [hcol]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ 0), hsub00]
    have hCUsucc : ∀ j : Fin ρ,
        ((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U) 0 j.succ) = 0 := by
      intro j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      have hrest : (∑ k : Fin ρ,
          (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 k.succ
            * U k.succ j.succ)
          = (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 j.succ := by
        have hterm : ∀ k : Fin ρ,
            (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 k.succ
              * U k.succ j.succ
            = (if k = j then (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 k.succ else 0) := by
          intro k
          rw [hUsuccsucc]
          split_ifs with hkj
          · rw [hkj, mul_one]
          · rw [mul_zero]
        simp only [hterm]
        rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
      rw [hrest]
      have e0 : (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 0
          * U 0 j.succ
          = -(B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) 0 0
            * (B r j.succ / B r 0) := by
        rw [hU0succ]
        ring
      rw [e0]
      simp only [hsubrow]
      field_simp
      ring
    have hCU_ne : ∀ b : Fin (ρ + 1), b ≠ 0 →
        ((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U) 0 b) = 0 := by
      intro b hb
      have hbb : b = (b.pred hb).succ := (Fin.succ_pred b hb).symm
      rw [hbb]
      exact hCUsucc _
    have hdetCU : (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U).det ≠ 0 := by
      have hexp := Matrix.det_succ_row (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U) 0
      rw [hexp, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      have herase : (∑ x ∈ Finset.univ.erase (0 : Fin (ρ + 1)),
          (-1 : K) ^ ((0 : Fin (ρ + 1)).val + x.val)
            * ((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U) 0 x)
            * (((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U).submatrix
              (0 : Fin (ρ + 1)).succAbove x.succAbove).det)) = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
        have hCUb : ((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U) 0 b) = 0 :=
          hCU_ne b hb0
        rw [hCUb, mul_zero, zero_mul]
      rw [herase, add_zero]
      apply mul_ne_zero
      apply mul_ne_zero
      · apply pow_ne_zero
        norm_num
      · rw [hCU00]
        exact hr
      ·
        have hminor : ((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U).submatrix
            (0 : Fin (ρ + 1)).succAbove (0 : Fin (ρ + 1)).succAbove).det
            = (B'.submatrix (⇑e') id).det := by
          congr 1
          funext a b
          have eC0 : (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) a.succ 0
              = B (e' a) 0 := by simp [Matrix.submatrix_apply, Fin.cons_succ, hfdef]
          have eCs : ∀ k : Fin ρ, (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) a.succ k.succ
              = B (e' a) k.succ := by
            intro k
            simp [Matrix.submatrix_apply, Fin.cons_succ, hfdef]
          show ((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id * U) a.succ b.succ)
            = B' (e' a) b
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          have hrest : (∑ k : Fin ρ,
              (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) a.succ k.succ
                * U k.succ b.succ)
              = B (e' a) b.succ := by
            have hterm : ∀ k : Fin ρ,
                (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) a.succ k.succ
                  * U k.succ b.succ
                = (if k = b then B (e' a) k.succ else 0) := by
              intro k
              rw [hUsuccsucc, eCs k]
              split_ifs with hkj
              · rw [hkj, mul_one]
              · rw [mul_zero]
            simp only [hterm, Finset.sum_ite_eq', if_pos (Finset.mem_univ b)]
          rw [hrest]
          have e0 : (B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) a.succ 0
              * U 0 b.succ
              = -((B.submatrix (⇑(⟨Fin.cons r f, einj⟩ : Fin (ρ + 1) ↪ S)) id) a.succ 0
                * (B r b.succ / B r 0)) := by
            rw [hU0succ, mul_neg]
          rw [e0, eC0]
          simp only [hB'def, htdef]
          ring
        rw [hminor]
        exact he'
    refine ⟨⟨Fin.cons r f, einj⟩, ?_⟩
    by_contra hC0
    apply hdetCU
    rw [Matrix.det_mul, hC0, zero_mul]
theorem NGen_spanning {n m o s t : ℕ} {ι : Type} [Fintype ι]
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    (G : ι → Poly (n + m + o)) (sk tk : ι → ℕ)
    (hG : ∀ k, G k ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (hx : ∀ k, MvPolynomial.IsWeightedHomogeneous (xWeight n m o) (G k) (sk k))
    (hy : ∀ k, MvPolynomial.IsWeightedHomogeneous (yWeight n m o) (G k) (tk k))
    (hspan : MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) ≤
      Ideal.span (Set.range G))
    (F : Poly (n + m + o)) (hM : F ∈ bidegPiece n m o s t)
    (hIx : F ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T)) :
    ∃ (S : Finset (NGenIdx n m s t ι sk tk)) (q : NGenIdx n m s t ι sk tk → Poly o),
      F = ∑ l ∈ S, zInclusion n m o (q l) * NGenElem n m o s t G sk tk l.1 l.2 := by
  classical
  haveI := Classical.decEq ι
  haveI := Classical.decEq (NGenIdx n m s t ι sk tk)
  have hC : F ∈ Submodule.span (Poly (n + m + o)) (Set.range G) := hspan hIx
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hC
  obtain ⟨c, hc⟩ := hC
  have hcomb : F = ∑ k ∈ c.support, BComp n m o s t ((c k) • G k) := by
    have e1 : F = BComp n m o s t F := (BComp_eq_self_of_mem_piece n m o s t F hM).symm
    have e2 : F = c.sum (fun k a => a • G k) := hc.symm
    rw [e1, e2]
    show BComp n m o s t (∑ k ∈ c.support, (c k) • G k) = _
    exact BComp_map_sum _ _ _ _
  have hpiece : ∀ k ∈ c.support, BComp n m o s t ((c k) • G k)
      = ∑ α : bidegIndex n m (s - sk k) (t - tk k),
        zInclusion n m o (if h : sk k ≤ s ∧ tk k ≤ t then
            bidegCoeff n m o (s - sk k) (t - tk k) (BComp n m o (s - sk k) (t - tk k) (c k)) α
          else 0)
          * NGenElem n m o s t G sk tk k α := by
    intro k _
    by_cases h : sk k ≤ s ∧ tk k ≤ t
    · obtain ⟨hsk, htk⟩ := h
      have hle : sk k ≤ s ∧ tk k ≤ t := ⟨hsk, htk⟩
      have hprod : BComp n m o s t ((c k) • G k)
          = (BComp n m o (s - sk k) (t - tk k) (c k)) * G k := by
        rw [smul_eq_mul]
        exact BComp_product_eq _ _ _ _ (hx k) (hy k) hsk htk
      have hmemB : BComp n m o (s - sk k) (t - tk k) (c k) ∈
          bidegPiece n m o (s - sk k) (t - tk k) := by
        apply mem_bidegPiece_of_homog
        · exact whc_preserves_homog _ _ _ _ _
            (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        · exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
      have hcd := coord_decomp n m o (s - sk k) (t - tk k) _ hmemB
      rw [hprod]
      conv_lhs => rw [hcd]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro α _
      have hgen : NGenElem n m o s t G sk tk k α
          = bidegMonomial n m o (s - sk k) (t - tk k) α * G k := by
        simp only [NGenElem, dif_pos hle]
      have hq : (if h : sk k ≤ s ∧ tk k ≤ t then
          bidegCoeff n m o (s - sk k) (t - tk k) (BComp n m o (s - sk k) (t - tk k) (c k)) α
          else 0)
          = bidegCoeff n m o (s - sk k) (t - tk k) (BComp n m o (s - sk k) (t - tk k) (c k)) α := by
        rw [dif_pos hle]
      rw [hq, hgen]
      ring
    ·
      have hcsum := bidegComp_sum n m o (c k)
      have e1 : (c k) * G k = ∑ a ∈ Finset.range ((c k).totalDegree + 1),
          ∑ b ∈ Finset.range ((c k).totalDegree + 1), (BComp n m o a b (c k)) * G k := by
        conv_lhs => rw [hcsum]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_mul]
      have hzero : BComp n m o s t ((c k) • G k) = 0 := by
        rw [smul_eq_mul, e1]
        simp only [BComp_map_sum]
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro b _
        have hHxx : MvPolynomial.IsWeightedHomogeneous (xWeight n m o)
            (BComp n m o a b (c k)) a :=
          whc_preserves_homog _ _ _ _ _
            (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        have hHyy : MvPolynomial.IsWeightedHomogeneous (yWeight n m o)
            (BComp n m o a b (c k)) b :=
          MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
        have hpc : BComp n m o s t ((BComp n m o a b (c k)) * G k) = 0 := by
          have hpiece0 := BComp_product_piece (s := s) (t := t) (BComp n m o a b (c k)) (G k)
            hHxx hHyy (hx k) (hy k)
          rw [hpiece0, if_neg]
          exact fun hcon => h ⟨by omega, by omega⟩
        exact hpc
      rw [hzero]
      symm
      apply Finset.sum_eq_zero
      intro α _
      have hgen0 : NGenElem n m o s t G sk tk k α = 0 := by
        simp only [NGenElem, dif_neg h]
      rw [hgen0]
      have hq0 : (if h : sk k ≤ s ∧ tk k ≤ t then
          bidegCoeff n m o (s - sk k) (t - tk k) (BComp n m o (s - sk k) (t - tk k) (c k)) α
          else 0) = 0 := dif_neg h
      rw [hq0, map_zero, zero_mul]
  refine ⟨Finset.sigma c.support (fun _ => Finset.univ), fun l =>
    (if h : sk l.1 ≤ s ∧ tk l.1 ≤ t then
      bidegCoeff n m o (s - sk l.1) (t - tk l.1)
        (BComp n m o (s - sk l.1) (t - tk l.1) (c l.1)) l.2
    else 0), ?_⟩
  rw [hcomb, Finset.sum_sigma]
  exact Finset.sum_congr rfl (fun k hk => hpiece k hk)
theorem span_relation_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ρ : ℕ} (v : Fin ρ → V) (x : V)
    (h : x ∈ Submodule.span K (Set.range v)) :
    ∃ g : Fin ρ → K, x = ∑ j, g j • v j := by
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨fun j => c j, ?_⟩
  rw [← hc]
  show c.sum (fun i a => a • v i) = ∑ j, c j • v j
  show (∑ a ∈ c.support, c a • v a) = ∑ j, c j • v j
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  rw [Finsupp.notMem_support_iff.mp hj, zero_smul]
theorem exists_cleared_coords {A K : Type*} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K]
    {S : Type*} [Fintype S]
    {ρ : ℕ} (V : S → Fin ρ → A) (x : S → A)
    (g : Fin ρ → K) (hg : ∀ β, algebraMap A K (x β) = ∑ j, g j * algebraMap A K (V β j)) :
    ∃ (c : Fin ρ → A) (δ : A), δ ≠ 0 ∧
      ∀ β, δ * x β = ∑ j, c j * V β j := by
  classical
  have hfrac : ∀ j, ∃ (num : A) (den : A), den ≠ 0 ∧
      algebraMap A K den * g j = algebraMap A K num := by
    intro j
    obtain ⟨⟨num, den⟩, h⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors A) (g j)
    refine ⟨num, den.1, mem_nonZeroDivisors_iff_ne_zero.mp den.2, ?_⟩
    have h' : g j * algebraMap A K den.1 = algebraMap A K num :=
      IsLocalization.eq_mk'_iff_mul_eq.mp h.symm
    rw [mul_comm] at h'
    exact h'
  choose num den hden hrel using hfrac
  set δ : A := ∏ j, den j with hδdef
  have hδ : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hden j)
  refine ⟨fun j => num j * ∏ k ∈ Finset.univ.erase j, den k, δ, hδ, ?_⟩
  intro β
  have hinj := IsFractionRing.injective A K
  apply hinj
  rw [map_mul, map_sum]
  have hK := hg β
  have e1 : algebraMap A K δ * algebraMap A K (x β)
      = ∑ j, (algebraMap A K δ * g j) * algebraMap A K (V β j) := by
    rw [hK, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e1]
  apply Finset.sum_congr rfl
  intro j _
  have e2 : algebraMap A K δ * g j = algebraMap A K (num j * ∏ k ∈ Finset.univ.erase j, den k) := by
    have hsplit : δ = den j * ∏ k ∈ Finset.univ.erase j, den k := by
      rw [hδdef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    rw [hsplit, map_mul, map_mul]
    have hden := hrel j
    calc algebraMap A K (den j) * algebraMap A K (∏ k ∈ Finset.univ.erase j, den k) * g j
        = algebraMap A K (∏ k ∈ Finset.univ.erase j, den k) * (algebraMap A K (den j) * g j) := by ring
      _ = algebraMap A K (∏ k ∈ Finset.univ.erase j, den k) * algebraMap A K (num j) := by rw [hden]
      _ = algebraMap A K (num j) * algebraMap A K (∏ k ∈ Finset.univ.erase j, den k) := by ring
  rw [e2]
  simp only [map_mul]
theorem isHomogeneous_det {σ : Type*} {ρ : ℕ}
    (P : Matrix (Fin ρ) (Fin ρ) (MvPolynomial σ ℂ)) (d : Fin ρ → ℕ)
    (hP : ∀ i j, (P i j).IsHomogeneous (d j)) :
    (P.det).IsHomogeneous (∑ j, d j) := by
  rw [Matrix.det_apply']
  apply MvPolynomial.IsHomogeneous.sum _ _ _
  intro s _
  have hprod : (∏ i, P (s i) i).IsHomogeneous (∑ j, d j) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ (fun i _ => hP (s i) i)
  have hscalar : ((Equiv.Perm.sign s : ℤ) : MvPolynomial σ ℂ)
      = MvPolynomial.C ((Equiv.Perm.sign s : ℤ) : ℂ) :=
    (map_intCast _ _).symm
  rw [hscalar]
  exact hprod.C_mul _
theorem evalQuotientMk {o : ℕ} (W : ProjectiveVariety (o + 1)) (z : Point o)
    (hzW : affineEmbedding z ∈ W.points) :
    ∃ ε : (Poly (o + 1) ⧸ W.ideal) →+* ℂ,
      ∀ F : Poly (o + 1), ε (Ideal.Quotient.mk W.ideal F)
        = MvPolynomial.eval ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) F := by
  classical
  set cz : Fin (o + 1) → ℂ := Fin.cons 1 z with hczdef
  have hv : cz ≠ 0 := by
    intro hz
    have h0 := congrFun hz 0
    simp [hczdef] at h0
  have hcone : cz ∈ W.affineCone.points := by
    have h := (ProjectiveVariety.mem_points_mk_iff W _ hv).mp hzW
    simpa [hczdef, affineEmbedding] using h
  have hc : cz ∈ MvPolynomial.zeroLocus ℂ W.ideal := hcone
  have hkill : ∀ F ∈ W.ideal, MvPolynomial.aeval cz F = 0 :=
    fun F hF => MvPolynomial.mem_zeroLocus_iff.mp hc F hF
  refine ⟨Ideal.Quotient.lift W.ideal
    (MvPolynomial.aeval cz).toRingHom (fun F hF => hkill F hF), ?_⟩
  intro F
  simp [Ideal.Quotient.lift_mk, MvPolynomial.coe_aeval_eq_eval, hczdef]
theorem linearIndependent_of_ne_zero_minor {K : Type*} [Field K]
    {S : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : ℕ}
    (v : ι → (S → K)) (J : Finset ι) (eJ : ↥J ≃ Fin ρ) (e : Fin ρ ↪ S)
    (hminor : Matrix.det (fun i j' : Fin ρ => v ↑(eJ.symm j') (e i)) ≠ 0) :
    LinearIndependent K (fun j : ↥J => v ↑j) := by
  classical
  set M : Matrix (Fin ρ) (Fin ρ) K :=
    fun i j' => v ↑(eJ.symm j') (e i) with hMdef
  have hminor' : M.det ≠ 0 := hminor
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hminor'
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  set g' : Fin ρ → K := fun j' => g (eJ.symm j') with hg'def
  have h0 : ∀ i, ∑ j : ↥J, g j * v ↑j (e i) = 0 := by
    intro i
    have hβ := congrFun hg (e i)
    rw [Finset.sum_apply] at hβ
    simpa [Pi.smul_apply, smul_eq_mul] using hβ
  have hM : Matrix.mulVec M g' = 0 := by
    funext i
    show (∑ j', M i j' * g' j') = 0
    simp only [hMdef, hg'def]
    have h0i := h0 i
    have e1 : (∑ j' : Fin ρ, v ↑(eJ.symm j') (e i) * g (eJ.symm j'))
        = ∑ j : ↥J, v ↑j (e i) * g j :=
      Fintype.sum_equiv eJ.symm
        (fun j' : Fin ρ => v ↑(eJ.symm j') (e i) * g (eJ.symm j'))
        (fun j : ↥J => v ↑j (e i) * g j)
        (fun _ => rfl)
    rw [e1, ← h0i]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hginv : g' = 0 := by
    calc g' = Matrix.mulVec (M⁻¹ * M) g' := by
            rw [Matrix.nonsing_inv_mul M hunit, Matrix.one_mulVec]
      _ = Matrix.mulVec M⁻¹ (Matrix.mulVec M g') :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hM]; simp
  have hJ : g' (eJ j) = 0 := congrFun hginv (eJ j)
  simpa [hg'def, eJ.symm_apply_apply] using hJ
def bidegCombo (n m s t : ℕ) : (bidegIndex n m s t → ℂ) →ₗ[ℂ] Poly (n + m) where
  toFun c := ∑ β : bidegIndex n m s t, MvPolynomial.monomial β.1 (c β)
  map_add' c c' := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, MvPolynomial.smul_monomial]
theorem bidegCombo_coeff {n m s t : ℕ} (c : bidegIndex n m s t → ℂ) (β : bidegIndex n m s t) :
    (bidegCombo n m s t c).coeff β.1 = c β := by
  classical
  show (∑ γ : bidegIndex n m s t, MvPolynomial.monomial γ.1 (c γ)).coeff β.1 = c β
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single β]
  · rw [MvPolynomial.coeff_monomial, if_pos rfl]
  · intro γ _ hne
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    exact hne (Subtype.ext h)
  · intro h
    exact absurd (Finset.mem_univ β) h
theorem bidegCombo_injective (n m s t : ℕ) : Function.Injective (bidegCombo n m s t) := by
  intro c c' h
  funext β
  rw [← bidegCombo_coeff c β, ← bidegCombo_coeff c' β, h]
theorem bidegCombo_range (n m s t : ℕ) :
    LinearMap.range (bidegCombo n m s t) = MvPolynomial.restrictSupport ℂ
      {d : Fin (n + m) →₀ ℕ | (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
        (∑ i : Fin m, d (Fin.natAdd n i)) = t} := by
  classical
  apply le_antisymm
  · rintro p ⟨c, rfl⟩
    show (∑ β : bidegIndex n m s t, MvPolynomial.monomial β.1 (c β)) ∈ _
    apply Submodule.sum_mem
    intro β _
    rw [MvPolynomial.mem_restrictSupport_iff]
    intro d hd
    have hd' := MvPolynomial.support_monomial_subset hd
    rw [Finset.mem_singleton] at hd'
    rw [hd']
    exact β.2
  · intro p hp
    rw [MvPolynomial.mem_restrictSupport_iff] at hp
    refine ⟨fun β => p.coeff β.1, ?_⟩
    ext d
    show (∑ β : bidegIndex n m s t, MvPolynomial.monomial β.1 (p.coeff β.1)).coeff d = p.coeff d
    rw [MvPolynomial.coeff_sum]
    by_cases hd : d ∈ {d : Fin (n + m) →₀ ℕ | (∑ i : Fin n, d (Fin.castAdd m i)) = s ∧
        (∑ i : Fin m, d (Fin.natAdd n i)) = t}
    · rw [Finset.sum_eq_single (⟨d, hd⟩ : bidegIndex n m s t)]
      · rw [MvPolynomial.coeff_monomial, if_pos rfl]
      · intro γ _ hne
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro h
        exact hne (Subtype.ext h)
      · intro h
        exact absurd (Finset.mem_univ _) h
    · have hz : p.coeff d = 0 := by
        by_contra hne
        exact hd (hp (Finset.mem_coe.mpr (MvPolynomial.mem_support_iff.mpr hne)))
      rw [hz]
      apply Finset.sum_eq_zero
      intro γ _
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      exact hd (h ▸ γ.2)
theorem idealPairHilbert_add_finrank_ker {n m : ℕ} (J : Ideal (Poly (n + m))) (s t : ℕ) :
    idealPairHilbert J s t + Module.finrank ℂ
      (LinearMap.ker ((Ideal.Quotient.mkₐ ℂ J).toLinearMap ∘ₗ bidegCombo n m s t))
      = Fintype.card (bidegIndex n m s t) := by
  have hsec : idealPairSection J s t
      = LinearMap.range ((Ideal.Quotient.mkₐ ℂ J).toLinearMap ∘ₗ bidegCombo n m s t) := by
    rw [LinearMap.range_comp, bidegCombo_range]
    rfl
  have h := LinearMap.finrank_range_add_finrank_ker
    ((Ideal.Quotient.mkₐ ℂ J).toLinearMap ∘ₗ bidegCombo n m s t)
  rw [Module.finrank_fintype_fun_eq_card] at h
  unfold idealPairHilbert
  rw [hsec]
  exact h
theorem mem_ker_bidegCombo_iff {n m : ℕ} (J : Ideal (Poly (n + m))) (s t : ℕ)
    (c : bidegIndex n m s t → ℂ) :
    c ∈ LinearMap.ker ((Ideal.Quotient.mkₐ ℂ J).toLinearMap ∘ₗ bidegCombo n m s t) ↔
      bidegCombo n m s t c ∈ J := by
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  show Ideal.Quotient.mk J _ = 0 ↔ _
  exact Ideal.Quotient.eq_zero_iff_mem
theorem fibreSpecialize_rename {q o : ℕ} (z : Point o) (p : Poly q) :
    fibreSpecialize (q := q) (o := o) z (MvPolynomial.rename (Fin.castAdd (o + 1)) p) = p := by
  unfold fibreSpecialize
  rw [MvPolynomial.aeval_rename]
  have hfun : (Fin.append (fun i : Fin q => (MvPolynomial.X i : Poly q))
      (Fin.cons (1 : Poly q) (fun l : Fin o => MvPolynomial.C (z l))) ∘ Fin.castAdd (o + 1))
      = MvPolynomial.X := by
    funext i
    simp [Fin.append_left]
  rw [hfun, MvPolynomial.aeval_X_left_apply]
theorem fibreSpecialize_surjective {q o : ℕ} (z : Point o) :
    Function.Surjective (fibreSpecialize (q := q) (o := o) z) :=
  fun p => ⟨_, fibreSpecialize_rename z p⟩
theorem fibreSpecialize_BComp {n m o s t : ℕ} (z : Point o) (F : Poly (n + m + (o + 1))) :
    fibreSpecialize (q := n + m) (o := o) z (BComp n m (o + 1) s t F)
      = ∑ β : bidegIndex n m s t, MvPolynomial.monomial β.1
        ((fibreSpecialize (q := n + m) (o := o) z F).coeff β.1) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | monomial D e => exact fibreSpecialize_BComp_monomial z D e
  | add p q hp hq =>
    have hB : BComp n m (o + 1) s t (p + q)
        = BComp n m (o + 1) s t p + BComp n m (o + 1) s t q := by
      unfold BComp
      rw [map_add, map_add]
    rw [hB, map_add, hp, hq, map_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro β _
    rw [MvPolynomial.coeff_add, map_add]
theorem BComp_mem_bidegPiece (n m o s t : ℕ) (F : Poly (n + m + o)) :
    BComp n m o s t F ∈ bidegPiece n m o s t := by
  apply mem_bidegPiece_of_homog
  · exact whc_preserves_homog _ _ _ _ _
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  · exact MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous _ _
theorem fibre_hilbert_of_relations {n m o s t : ℕ} {ι : Type} [Fintype ι]
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint (o + 1)))
    (z : Point o) (G : ι → Poly (n + m + (o + 1))) (sk tk : ι → ℕ)
    (hG : ∀ k, G k ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (hx : ∀ k, MvPolynomial.IsWeightedHomogeneous (xWeight n m (o + 1)) (G k) (sk k))
    (hy : ∀ k, MvPolynomial.IsWeightedHomogeneous (yWeight n m (o + 1)) (G k) (tk k))
    (hspan : MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) ≤
      Ideal.span (Set.range G))
    (R : NGenIdx n m s t ι sk tk → (bidegIndex n m s t → ℂ))
    (hR : ∀ l, bidegCombo n m s t (R l) =
      fibreSpecialize (q := n + m) (o := o) z (NGenElem n m (o + 1) s t G sk tk l.1 l.2))
    (J : Finset (NGenIdx n m s t ι sk tk))
    (hindep : LinearIndependent ℂ (fun j : ↥J => R ↑j))
    (hspanR : ∀ l, R l ∈ Submodule.span ℂ (Set.range (fun j : ↥J => R ↑j))) :
    idealPairHilbert (tripleFibreIdeal T z) s t = Fintype.card (bidegIndex n m s t) - J.card := by
  classical
  set Jz := tripleFibreIdeal T z with hJz
  set L := (Ideal.Quotient.mkₐ ℂ Jz).toLinearMap ∘ₗ bidegCombo n m s t with hL
  have hker : LinearMap.ker L = Submodule.span ℂ (Set.range R) := by
    apply le_antisymm
    · intro c hc
      have hc' : bidegCombo n m s t c ∈ Jz := (mem_ker_bidegCombo_iff Jz s t c).mp hc
      obtain ⟨F, hF, hFc⟩ := (Ideal.mem_map_iff_of_surjective _
        (fibreSpecialize_surjective (q := n + m) z)).mp hc'
      have hB : fibreSpecialize (q := n + m) (o := o) z (BComp n m (o + 1) s t F)
          = bidegCombo n m s t c := by
        rw [fibreSpecialize_BComp, hFc]
        show _ = ∑ β : bidegIndex n m s t, MvPolynomial.monomial β.1 (c β)
        apply Finset.sum_congr rfl
        intro β _
        rw [bidegCombo_coeff]
      obtain ⟨S', q, hq⟩ := NGen_spanning T G sk tk hG hx hy hspan (BComp n m (o + 1) s t F)
        (BComp_mem_bidegPiece _ _ _ _ _ F) (BComp_mem_Ix T hF s t)
      have hcomb : bidegCombo n m s t c = bidegCombo n m s t
          (∑ l ∈ S', MvPolynomial.eval (Fin.cons (1 : ℂ) z) (q l) • R l) := by
        rw [← hB, hq, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [map_mul, fibreSpecialize_zInclusion, map_smul, hR l, MvPolynomial.C_mul']
      rw [bidegCombo_injective n m s t hcomb]
      apply Submodule.sum_mem
      intro l _
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨l, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      rw [SetLike.mem_coe, mem_ker_bidegCombo_iff, hR l]
      exact Ideal.mem_map_of_mem _
        (NGenElem_mem n m (o + 1) s t T G sk tk hG hx hy l.1 l.2).2
  have hspaneq : Submodule.span ℂ (Set.range R)
      = Submodule.span ℂ (Set.range (fun j : ↥J => R ↑j)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact hspanR l
    · apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨j, rfl⟩
  have hrank : Module.finrank ℂ (LinearMap.ker L) = J.card := by
    rw [hker, hspaneq, finrank_span_eq_card hindep, Fintype.card_coe]
  have h := idealPairHilbert_add_finrank_ker Jz s t
  rw [← hL, hrank] at h
  omega
def splitZ (n m o : ℕ) : Poly (n + m + o) →ₐ[ℂ] MvPolynomial (Fin (n + m)) (Poly o) :=
  MvPolynomial.aeval (Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i))
    (fun j : Fin o => MvPolynomial.C (MvPolynomial.X j)))
theorem splitZ_zInclusion (n m o : ℕ) (q : Poly o) :
    splitZ n m o (zInclusion n m o q) = MvPolynomial.C q := by
  have h : (splitZ n m o).comp (zInclusion n m o) =
      (Algebra.ofId (Poly o) (MvPolynomial (Fin (n + m)) (Poly o))).restrictScalars ℂ := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply,
      MvPolynomial.algebraMap_eq]
    simp only [zInclusion, MvPolynomial.rename_X, splitZ, MvPolynomial.aeval_X]
    show Fin.append _ _ (Fin.natAdd (n + m) j) = _
    rw [Fin.append_right]
  have h2 := congrArg (fun φ : Poly o →ₐ[ℂ] MvPolynomial (Fin (n + m)) (Poly o) => φ q) h
  simpa only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, Algebra.ofId_apply,
    MvPolynomial.algebraMap_eq] using h2
theorem splitZ_bidegMonomial (n m o s t : ℕ) (α : bidegIndex n m s t) :
    splitZ n m o (bidegMonomial n m o s t α) = MvPolynomial.monomial α.1 1 := by
  classical
  have eσ : ∀ j : Fin (n + m),
      Fin.append (fun i : Fin (n + m) => (MvPolynomial.X i : MvPolynomial (Fin (n + m)) (Poly o)))
        (fun j : Fin o => MvPolynomial.C (MvPolynomial.X j))
        ((embXY n m o) j) = MvPolynomial.X j := by
    intro j
    show Fin.append _ _ (Fin.castAdd _ j) = _
    rw [Fin.append_left]
  simp only [bidegMonomial, splitZ, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_embDomain]
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  apply Finset.prod_congr rfl
  intro j _
  simp only [eσ j]
def zcoeff (n m o s t : ℕ) (β : bidegIndex n m s t) : Poly (n + m + o) →ₗ[ℂ] Poly o where
  toFun F := (splitZ n m o F).coeff β.1
  map_add' F G := by rw [map_add, MvPolynomial.coeff_add]
  map_smul' c F := by
    rw [map_smul, MvPolynomial.coeff_smul]
    rfl
theorem zcoeff_zInclusion_mul (n m o s t : ℕ) (β : bidegIndex n m s t) (q : Poly o)
    (F : Poly (n + m + o)) :
    zcoeff n m o s t β (zInclusion n m o q * F) = q * zcoeff n m o s t β F := by
  show (splitZ n m o (zInclusion n m o q * F)).coeff β.1 = q * (splitZ n m o F).coeff β.1
  rw [map_mul, splitZ_zInclusion, MvPolynomial.coeff_C_mul]
theorem zcoeff_bidegMonomial (n m o s t : ℕ) (β γ : bidegIndex n m s t) :
    zcoeff n m o s t β (bidegMonomial n m o s t γ) = if γ = β then 1 else 0 := by
  show (splitZ n m o (bidegMonomial n m o s t γ)).coeff β.1 = _
  rw [splitZ_bidegMonomial, MvPolynomial.coeff_monomial]
  by_cases h : γ = β
  · rw [if_pos (congrArg Subtype.val h), if_pos h]
  · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]
def zCombo (n m o s t : ℕ) (y : bidegIndex n m s t → Poly o) : Poly (n + m + o) :=
  ∑ β : bidegIndex n m s t, bidegMonomial n m o s t β * zInclusion n m o (y β)
theorem zcoeff_zCombo (n m o s t : ℕ) (y : bidegIndex n m s t → Poly o)
    (β : bidegIndex n m s t) : zcoeff n m o s t β (zCombo n m o s t y) = y β := by
  classical
  unfold zCombo
  rw [map_sum]
  rw [Finset.sum_eq_single β]
  · rw [mul_comm, zcoeff_zInclusion_mul, zcoeff_bidegMonomial, if_pos rfl, mul_one]
  · intro γ _ hne
    rw [mul_comm, zcoeff_zInclusion_mul, zcoeff_bidegMonomial, if_neg hne, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ β) h
theorem zcoeff_eq_bidegCoeff (n m o s t : ℕ) (F : Poly (n + m + o))
    (hF : F ∈ bidegPiece n m o s t) (β : bidegIndex n m s t) :
    zcoeff n m o s t β F = bidegCoeff n m o s t F β := by
  have h := zcoeff_zCombo n m o s t (fun γ => bidegCoeff n m o s t F γ) β
  have hF' : zCombo n m o s t (fun γ => bidegCoeff n m o s t F γ) = F :=
    (coord_decomp n m o s t F hF).symm
  rw [hF'] at h
  exact h
theorem zcoeff_mul_of_mem {n m o s t : ℕ} (q : Poly o) (F : Poly (n + m + o))
    (hF : F ∈ bidegPiece n m o s t) (β : bidegIndex n m s t) :
    zcoeff n m o s t β (zInclusion n m o q * F) = q * bidegCoeff n m o s t F β := by
  rw [zcoeff_zInclusion_mul, zcoeff_eq_bidegCoeff n m o s t F hF]
def triSet (n m o s t u : ℕ) : Set (Fin (n + m + o) →₀ ℕ) :=
  {d | (∑ i : Fin n, d (Fin.castAdd o (Fin.castAdd m i))) = s ∧
    (∑ i : Fin m, d (Fin.castAdd o (Fin.natAdd n i))) = t ∧
    (∑ i : Fin o, d (Fin.natAdd (n + m) i)) = u}
theorem support_bidegMonomial_mul_zInclusion {n m o s t : ℕ} (γ : bidegIndex n m s t)
    (q : Poly o) (D : Fin (n + m + o) →₀ ℕ)
    (hD : D ∈ (bidegMonomial n m o s t γ * zInclusion n m o q).support) :
    ∃ d ∈ q.support, D = Finsupp.embDomain (embXY n m o) γ.1 + Finsupp.embDomain (embZ n m o) d := by
  classical
  rw [MvPolynomial.mem_support_iff, bidegMonomial, MvPolynomial.coeff_monomial_mul'] at hD
  by_cases hle : Finsupp.embDomain (embXY n m o) γ.1 ≤ D
  · rw [if_pos hle, one_mul] at hD
    have hmem : D - Finsupp.embDomain (embXY n m o) γ.1 ∈ (zInclusion n m o q).support :=
      MvPolynomial.mem_support_iff.mpr hD
    rw [zInclusion, MvPolynomial.support_rename_of_injective (embZ n m o).injective,
      Finset.mem_image] at hmem
    obtain ⟨d, hd, hdD⟩ := hmem
    refine ⟨d, hd, ?_⟩
    rw [← mapDomain_eq_embDomain (embZ n m o) d, hdD, add_tsub_cancel_of_le hle]
  · rw [if_neg hle] at hD
    exact absurd rfl hD
theorem embDomain_parts_mem_triSet {n m o s t u : ℕ} (γ : bidegIndex n m s t)
    (d : Fin o →₀ ℕ) (hd : (∑ i : Fin o, d i) = u) :
    Finsupp.embDomain (embXY n m o) γ.1 + Finsupp.embDomain (embZ n m o) d ∈ triSet n m o s t u := by
  have hz0 : ∀ k : Fin (n + m), Finsupp.embDomain (embZ n m o) d (Fin.castAdd o k) = 0 := by
    intro k
    apply embDomain_notin
    intro l hl
    have := congrArg Fin.val hl
    simp [embZ_val] at this
    omega
  have hx0 : ∀ i : Fin o, Finsupp.embDomain (embXY n m o) γ.1 (Fin.natAdd (n + m) i) = 0 := by
    intro i
    apply embDomain_notin
    intro k hk
    have := congrArg Fin.val hk
    simp [embXY_val] at this
    omega
  have hxa : ∀ k : Fin (n + m), Finsupp.embDomain (embXY n m o) γ.1 (Fin.castAdd o k) = γ.1 k :=
    fun k => embDomain_at (embXY n m o) γ.1 k
  have hza : ∀ i : Fin o, Finsupp.embDomain (embZ n m o) d (Fin.natAdd (n + m) i) = d i :=
    fun i => embDomain_at (embZ n m o) d i
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finsupp.add_apply, hz0, hxa, add_zero]
    exact γ.2.1
  · simp only [Finsupp.add_apply, hz0, hxa, add_zero]
    exact γ.2.2
  · simp only [Finsupp.add_apply, hx0, hza, zero_add]
    exact hd
def zComboHom (n m o s t u : ℕ) :
    (bidegIndex n m s t → ↥(MvPolynomial.homogeneousSubmodule (Fin o) ℂ u)) →ₗ[ℂ]
      Poly (n + m + o) where
  toFun x := zCombo n m o s t (fun β => (x β : Poly o))
  map_add' x y := by
    simp only [zCombo, Pi.add_apply, Submodule.coe_add, map_add, mul_add,
      Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [zCombo, Pi.smul_apply, Submodule.coe_smul, map_smul, mul_smul_comm,
      Finset.smul_sum, RingHom.id_apply]
theorem zComboHom_range (n m o s t u : ℕ) :
    LinearMap.range (zComboHom n m o s t u) =
      MvPolynomial.restrictSupport ℂ (triSet n m o s t u) := by
  classical
  apply le_antisymm
  · rintro F ⟨x, rfl⟩
    show zCombo n m o s t (fun β => (x β : Poly o)) ∈ _
    apply Submodule.sum_mem
    intro β _
    rw [MvPolynomial.mem_restrictSupport_iff]
    intro D hD
    obtain ⟨d, hd, rfl⟩ := support_bidegMonomial_mul_zInclusion β _ D (Finset.mem_coe.mp hD)
    apply embDomain_parts_mem_triSet
    have hhom : (x β : Poly o).IsHomogeneous u := (x β).2
    have := hhom (MvPolynomial.mem_support_iff.mp hd)
    rw [← RulingMaps.degree_eq_sum_univ, Finsupp.degree_eq_weight_one]
    exact this
  · intro F hF
    have hsub : MvPolynomial.restrictSupport ℂ (triSet n m o s t u) ≤ bidegPiece n m o s t := by
      apply MvPolynomial.restrictSupport_mono
      intro D hD
      exact ⟨hD.1, hD.2.1⟩
    have hpiece := hsub hF
    have hzh : MvPolynomial.IsWeightedHomogeneous (zWeight n m o) F u := by
      intro D hD
      rw [MvPolynomial.mem_restrictSupport_iff] at hF
      have hDt := hF (Finset.mem_coe.mpr (MvPolynomial.mem_support_iff.mpr hD))
      rw [zWeight_eq_sum, RulingMaps.degree_eq_sum_univ]
      simp only [zPart_apply]
      exact hDt.2.2
    refine ⟨fun β => ⟨bidegCoeff n m o s t F β, bidegCoeff_homog n m o s t F u hzh β⟩, ?_⟩
    exact (coord_decomp n m o s t F hpiece).symm
theorem tripleHilbert_add_finrank_ker {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o)) (s t u : ℕ) :
    tripleHilbert T s t u + Module.finrank ℂ (LinearMap.ker
      ((Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))).toLinearMap
        ∘ₗ zComboHom n m o s t u))
      = Fintype.card (bidegIndex n m s t) *
        Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin o) ℂ u) := by
  have hsec : tripleSection T s t u = LinearMap.range
      ((Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))).toLinearMap
        ∘ₗ zComboHom n m o s t u) := by
    rw [LinearMap.range_comp, zComboHom_range]
    rfl
  have h := LinearMap.finrank_range_add_finrank_ker
    ((Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))).toLinearMap
      ∘ₗ zComboHom n m o s t u)
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  unfold tripleHilbert
  rw [hsec]
  exact h
theorem zInclusion_mem_tripleIdeal {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    (W : ProjectiveVariety o) (hTW : ∀ w ∈ T, w.2 ∈ W.points) (q : Poly o) (hq : q ∈ W.ideal) :
    zInclusion n m o q ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) := by
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro w ⟨x, y, z, hx, hy, hz, hT, rfl⟩
  have hzW := hTW _ hT
  have hzero : z ∈ MvPolynomial.zeroLocus ℂ W.ideal := hzW z hz rfl
  have hfun : (joinPoints (joinPoints x y) z) ∘ (embZ n m o) = z := by
    funext l
    show Fin.addCases (joinPoints x y) z (Fin.natAdd (n + m) l) = z l
    rw [Fin.addCases_right]
  rw [zInclusion, MvPolynomial.aeval_rename, hfun]
  exact MvPolynomial.mem_zeroLocus_iff.mp hzero q hq
def quotVec {o : ℕ} (I : Ideal (Poly o)) (B : Type) (u : ℕ) :
    (B → ↥(MvPolynomial.homogeneousSubmodule (Fin o) ℂ u)) →ₗ[ℂ] (B → Poly o ⧸ I) where
  toFun x β := Ideal.Quotient.mk I (x β : Poly o)
  map_add' x y := by
    funext β
    simp only [Pi.add_apply, Submodule.coe_add, map_add]
  map_smul' c x := by
    funext β
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply]
    rw [Algebra.smul_def, map_mul, Ideal.Quotient.mk_algebraMap, ← Algebra.smul_def]
theorem finrank_range_quotVec {o : ℕ} (W : ProjectiveVariety o) (B : Type) [Fintype B] (u : ℕ) :
    Module.finrank ℂ (LinearMap.range (quotVec W.ideal B u)) = Fintype.card B * W.hilbert u := by
  classical
  set P := MvPolynomial.homogeneousSubmodule (Fin o) ℂ u with hP
  set f := (Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap with hf
  have hA : W.restrictionSpace u = P.map f := rfl
  let ι : (B → ↥(P.map f)) →ₗ[ℂ] (B → Poly o ⧸ W.ideal) :=
    LinearMap.pi (fun β => (P.map f).subtype ∘ₗ LinearMap.proj β)
  have hιinj : Function.Injective ι := by
    intro y y' h
    funext β
    apply Subtype.ext
    exact congrFun h β
  have hrange : LinearMap.range (quotVec W.ideal B u) = LinearMap.range ι := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨fun β => ⟨f (x β), Submodule.mem_map_of_mem (x β).2⟩, ?_⟩
      funext β
      rfl
    · rintro _ ⟨y, rfl⟩
      have hpre : ∀ β, ∃ q : ↥P, f q = (y β : Poly o ⧸ W.ideal) := by
        intro β
        obtain ⟨q, hq, hqy⟩ := Submodule.mem_map.mp (y β).2
        exact ⟨⟨q, hq⟩, hqy⟩
      choose q hq using hpre
      refine ⟨q, ?_⟩
      funext β
      exact hq β
  rw [hrange, LinearMap.finrank_range_of_inj hιinj, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rfl
theorem tripleHilbert_add_finrank_image {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    (W : ProjectiveVariety o) (hTW : ∀ w ∈ T, w.2 ∈ W.points) (s t u : ℕ) :
    tripleHilbert T s t u + Module.finrank ℂ ((LinearMap.ker
      ((Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))).toLinearMap
        ∘ₗ zComboHom n m o s t u)).map (quotVec W.ideal (bidegIndex n m s t) u))
      = Fintype.card (bidegIndex n m s t) * W.hilbert u := by
  classical
  set K := LinearMap.ker
      ((Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))).toLinearMap
        ∘ₗ zComboHom n m o s t u) with hK
  set κ := quotVec W.ideal (bidegIndex n m s t) u with hκ
  have h1 := tripleHilbert_add_finrank_ker T s t u
  rw [← hK] at h1
  have hle : LinearMap.ker κ ≤ K := by
    intro x hx
    rw [hK, LinearMap.mem_ker, LinearMap.comp_apply]
    show Ideal.Quotient.mk _ _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    show zCombo n m o s t (fun β => (x β : Poly o)) ∈ _
    apply Ideal.sum_mem
    intro β _
    apply Ideal.mul_mem_left
    apply zInclusion_mem_tripleIdeal T W hTW
    have hxβ := congrFun (LinearMap.mem_ker.mp hx) β
    exact Ideal.Quotient.eq_zero_iff_mem.mp hxβ
  have h2 := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := ↥K)
    (V₂ := bidegIndex n m s t → Poly o ⧸ W.ideal) (κ.domRestrict K)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h2
  have h3 := LinearMap.finrank_range_add_finrank_ker κ
  rw [finrank_range_quotVec, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h3
  omega
theorem finrank_ge_of_independent_products {o ρ : ℕ} {B : Type} [Fintype B]
    (W : ProjectiveVariety o) (Kbar : Submodule ℂ (B → Poly o ⧸ W.ideal))
    [Module.Finite ℂ Kbar] (col : Fin ρ → B → Poly o ⧸ W.ideal) (δ : Fin ρ → ℕ) (u : ℕ)
    (hind : ∀ a : Fin ρ → Poly o ⧸ W.ideal,
      (∑ j, fun β => a j * col j β) = 0 → ∀ j, a j = 0)
    (hmem : ∀ j (q : Poly o), q.IsHomogeneous (u - δ j) →
      (fun β => Ideal.Quotient.mk W.ideal q * col j β) ∈ Kbar) :
    ∑ j, W.hilbert (u - δ j) ≤ Module.finrank ℂ Kbar := by
  classical
  let Λ : (∀ j : Fin ρ, ↥(W.restrictionSpace (u - δ j))) →ₗ[ℂ] (B → Poly o ⧸ W.ideal) :=
    { toFun := fun a => ∑ j, fun β => (a j : Poly o ⧸ W.ideal) * col j β
      map_add' := by
        intro a b
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        funext β
        simp only [Pi.add_apply, Submodule.coe_add, add_mul]
      map_smul' := by
        intro c a
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        funext β
        simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_mul_assoc] }
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    have h0 := hind (fun j => (a j : Poly o ⧸ W.ideal)) ha
    funext j
    exact Subtype.ext (h0 j)
  have hrange : LinearMap.range Λ ≤ Kbar := by
    rintro _ ⟨a, rfl⟩
    show (∑ j, fun β => ((a j : Poly o ⧸ W.ideal)) * col j β) ∈ Kbar
    apply Submodule.sum_mem
    intro j _
    obtain ⟨q, hq, hqa⟩ := Submodule.mem_map.mp (a j).2
    have := hmem j q hq
    have e : (Ideal.Quotient.mkₐ ℂ W.ideal).toLinearMap q = Ideal.Quotient.mk W.ideal q := rfl
    rw [e] at hqa
    rw [hqa] at this
    exact this
  have hdom : Module.finrank ℂ (∀ j : Fin ρ, ↥(W.restrictionSpace (u - δ j)))
      = ∑ j, W.hilbert (u - δ j) := by
    rw [Module.finrank_pi_fintype]
    rfl
  rw [← hdom, ← LinearMap.finrank_range_of_inj hinj]
  exact Submodule.finrank_mono hrange
theorem finrank_le_of_cleared_products {o ρ : ℕ} {B : Type} [Fintype B]
    (W : ProjectiveVariety o) (Kbar : Submodule ℂ (B → Poly o ⧸ W.ideal))
    [Module.Finite ℂ Kbar] (col : Fin ρ → B → Poly o ⧸ W.ideal) (c : Fin ρ → ℕ)
    (Δ : Poly o ⧸ W.ideal)
    (hΔ : ∀ y : B → Poly o ⧸ W.ideal, (fun β => Δ * y β) = 0 → y = 0)
    (hup : ∀ y ∈ Kbar, ∃ a : Fin ρ → Poly o ⧸ W.ideal, (∀ j, a j ∈ W.restrictionSpace (c j)) ∧
      (fun β => Δ * y β) = ∑ j, fun β => a j * col j β) :
    Module.finrank ℂ Kbar ≤ ∑ j, W.hilbert (c j) := by
  classical
  let Λ : (∀ j : Fin ρ, ↥(W.restrictionSpace (c j))) →ₗ[ℂ] (B → Poly o ⧸ W.ideal) :=
    { toFun := fun a => ∑ j, fun β => (a j : Poly o ⧸ W.ideal) * col j β
      map_add' := by
        intro a b
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        funext β
        simp only [Pi.add_apply, Submodule.coe_add, add_mul]
      map_smul' := by
        intro c a
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        funext β
        simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, smul_mul_assoc] }
  let mulΔ : (B → Poly o ⧸ W.ideal) →ₗ[ℂ] (B → Poly o ⧸ W.ideal) :=
    { toFun := fun y β => Δ * y β
      map_add' := by
        intro y y'
        funext β
        simp only [Pi.add_apply, mul_add]
      map_smul' := by
        intro a y
        funext β
        simp only [Pi.smul_apply, RingHom.id_apply, mul_smul_comm] }
  have hinj : Function.Injective mulΔ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact hΔ y hy
  have hmap : Kbar.map mulΔ ≤ LinearMap.range Λ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hya⟩ := hup y hy
    exact ⟨fun j => ⟨a j, ha j⟩, hya.symm⟩
  have heq : Module.finrank ℂ (Kbar.map mulΔ) = Module.finrank ℂ Kbar :=
    (Submodule.equivMapOfInjective mulΔ hinj Kbar).finrank_eq.symm
  have hdom : Module.finrank ℂ (∀ j : Fin ρ, ↥(W.restrictionSpace (c j)))
      = ∑ j, W.hilbert (c j) := by
    rw [Module.finrank_pi_fintype]
    rfl
  rw [← heq, ← hdom]
  exact (Submodule.finrank_mono hmap).trans (LinearMap.finrank_range_le Λ)
theorem homogeneous_relation_trunc {o ρ : ℕ} {B : Type} (W : ProjectiveVariety o)
    (x : B → Poly o) (u Dg : ℕ) (hx : ∀ β, (x β).IsHomogeneous u)
    (P : Poly o) (hP : P.IsHomogeneous Dg)
    (pcol : Fin ρ → B → Poly o) (δ : Fin ρ → ℕ) (hpcol : ∀ j β, (pcol j β).IsHomogeneous (δ j))
    (hδ : ∀ j, δ j ≤ u + Dg) (c : Fin ρ → Poly o)
    (hrel : ∀ β, Ideal.Quotient.mk W.ideal (P * x β)
      = ∑ j, Ideal.Quotient.mk W.ideal (c j) * Ideal.Quotient.mk W.ideal (pcol j β)) :
    ∃ a : Fin ρ → Poly o ⧸ W.ideal, (∀ j, a j ∈ W.restrictionSpace (u + Dg - δ j)) ∧
      (fun β => Ideal.Quotient.mk W.ideal P * Ideal.Quotient.mk W.ideal (x β))
        = ∑ j, fun β => a j * Ideal.Quotient.mk W.ideal (pcol j β) := by
  classical
  refine ⟨fun j => Ideal.Quotient.mk W.ideal
    (MvPolynomial.homogeneousComponent (u + Dg - δ j) (c j)), fun j => ?_, ?_⟩
  · exact Submodule.mem_map_of_mem (MvPolynomial.homogeneousComponent_mem _ _)
  · funext β
    rw [Finset.sum_apply]
    have hdiff : P * x β - ∑ j, c j * pcol j β ∈ W.ideal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hrel β, map_sum]
      simp only [map_mul, sub_self]
    have hcomp := MvPolynomial.homogeneousComponent_mem_of_mem W.isHomogeneous hdiff (u + Dg)
    have hPx : (P * x β) ∈ MvPolynomial.homogeneousSubmodule (Fin o) ℂ (u + Dg) := by
      rw [MvPolynomial.mem_homogeneousSubmodule, add_comm]
      exact hP.mul (hx β)
    rw [map_sub, map_sum, MvPolynomial.homogeneousComponent_of_mem hPx, if_pos rfl] at hcomp
    have hterm : ∀ j, MvPolynomial.homogeneousComponent (u + Dg) (c j * pcol j β)
        = MvPolynomial.homogeneousComponent (u + Dg - δ j) (c j) * pcol j β :=
      fun j => RulingMaps.homogeneousComponent_mul_of_isHomogeneous (hpcol j β) (hδ j) (c j)
    simp only [hterm] at hcomp
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum] at hcomp
    rw [← map_mul, hcomp]
    simp only [map_mul]
theorem poly_shift_bound (p : ℚ[X]) (c : ℚ) : ∃ C : ℚ, ∀ x : ℚ, 1 ≤ x →
    |p.eval (x + c) - p.eval x| ≤ C * x ^ (p.natDegree - 1) := by
  classical
  set q := p.comp (X + Polynomial.C c) - p with hq
  have hcomp_deg : (p.comp (X + Polynomial.C c)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
  have hqdeg : q.natDegree ≤ p.natDegree - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    by_cases hNp : N = p.natDegree
    · by_cases hp0 : p.natDegree = 0
      · have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hp0
        have hq0 : q = 0 := by
          rw [hq, hpC, Polynomial.C_comp, sub_self]
        rw [hq0, Polynomial.coeff_zero]
      have hlc : (p.comp (X + Polynomial.C c)).leadingCoeff = p.leadingCoeff := by
        rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
          Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
      rw [hq, Polynomial.coeff_sub, hNp]
      have e1 : (p.comp (X + Polynomial.C c)).coeff p.natDegree = p.leadingCoeff := by
        rw [← hlc, Polynomial.leadingCoeff, hcomp_deg]
      rw [e1, Polynomial.leadingCoeff, sub_self]
    · have hgt : p.natDegree < N := by
        have : (p.natDegree - 1 : ℕ) < N := by exact_mod_cast hN
        omega
      rw [hq, Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hcomp_deg]; exact hgt), sub_zero]
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i|, fun x hx => ?_⟩
  have heval : p.eval (x + c) - p.eval x = q.eval x := by
    rw [hq, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C]
  rw [heval, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ p.natDegree - 1 := by
    have := Finset.mem_range.mp hi
    omega
  rw [abs_mul, abs_pow, abs_of_nonneg (by linarith : (0 : ℚ) ≤ x)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact pow_le_pow_right₀ hx hi'
theorem hilbert_shift_bound {o : ℕ} (W : ProjectiveVariety o) (a b : ℕ) :
    ∃ C : ℚ, ∃ M : ℕ, ∀ u : ℕ, M ≤ u →
      |(W.hilbert (u + a - b) : ℚ) - W.hilbert u| ≤ C * (u : ℚ) ^ (W.dimension - 1) := by
  obtain ⟨NW, hNW⟩ := W.hilbert_eventually
  obtain ⟨C, hC⟩ := poly_shift_bound W.hilbertPolynomial ((a : ℚ) - b)
  refine ⟨C, NW + b + 1, fun u hu => ?_⟩
  have h1 : NW < u + a - b := by omega
  have h2 : NW < u := by omega
  rw [hNW _ h1, hNW _ h2]
  have hcast : ((u + a - b : ℕ) : ℚ) = (u : ℚ) + ((a : ℚ) - b) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
    ring
  rw [hcast]
  exact hC (u : ℚ) (by exact_mod_cast (show 1 ≤ u by omega))
theorem slope_of_sandwich {o ρ : ℕ} (W : ProjectiveVariety o) (δ : Fin ρ → ℕ) (Dg S r M0 : ℕ)
    (hr : r + ρ = S) (tH kbar : ℕ → ℕ)
    (hA : ∀ u, tH u + kbar u = S * W.hilbert u)
    (hlow : ∀ u, M0 ≤ u → ∑ j, W.hilbert (u + 0 - δ j) ≤ kbar u)
    (hup : ∀ u, kbar u ≤ ∑ j, W.hilbert (u + Dg - δ j)) :
    ∃ C : ℚ, ∃ M : ℕ, ∀ u : ℕ, M ≤ u →
      |(tH u : ℚ) - r * W.hilbert u| ≤ C * (u : ℚ) ^ (W.dimension - 1) := by
  classical
  choose C1 M1 h1 using fun j : Fin ρ => hilbert_shift_bound W 0 (δ j)
  choose C2 M2 h2 using fun j : Fin ρ => hilbert_shift_bound W Dg (δ j)
  refine ⟨∑ j, (C1 j + C2 j),
    max M0 (∑ j, (M1 j + M2 j)), fun u hu => ?_⟩
  have hM1 : ∀ j, M1 j ≤ u := fun j => le_trans (le_trans (Nat.le_add_right _ _)
    (Finset.single_le_sum (f := fun j => M1 j + M2 j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))) (le_of_max_le_right hu)
  have hM2 : ∀ j, M2 j ≤ u := fun j => le_trans (le_trans (Nat.le_add_left _ _)
    (Finset.single_le_sum (f := fun j => M1 j + M2 j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))) (le_of_max_le_right hu)
  have hAq : (tH u : ℚ) = S * W.hilbert u - kbar u := by
    have := hA u
    have h' : ((tH u + kbar u : ℕ) : ℚ) = ((S * W.hilbert u : ℕ) : ℚ) := by rw [this]
    push_cast at h'
    linarith
  have hSq : (S : ℚ) = r + ρ := by exact_mod_cast hr.symm
  have hlowq : (∑ j, (W.hilbert (u + 0 - δ j) : ℚ)) ≤ kbar u := by
    exact_mod_cast hlow u (le_of_max_le_left hu)
  have hupq : (kbar u : ℚ) ≤ ∑ j, (W.hilbert (u + Dg - δ j) : ℚ) := by
    exact_mod_cast hup u
  have hρ : (ρ : ℚ) * W.hilbert u = ∑ _j : Fin ρ, (W.hilbert u : ℚ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hdiff : (tH u : ℚ) - r * W.hilbert u = (∑ _j : Fin ρ, (W.hilbert u : ℚ)) - kbar u := by
    rw [hAq, hSq, ← hρ]
    ring
  rw [hdiff, Finset.sum_mul, abs_le]
  constructor
  ·
    have hb : ∀ j, -(C2 j * (u : ℚ) ^ (W.dimension - 1)) ≤
        (W.hilbert u : ℚ) - W.hilbert (u + Dg - δ j) := by
      intro j
      have := h2 j u (hM2 j)
      rw [abs_le] at this
      linarith [this.2]
    have hpos : ∀ j, 0 ≤ C1 j * (u : ℚ) ^ (W.dimension - 1) :=
      fun j => le_trans (abs_nonneg _) (h1 j u (hM1 j))
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib] at hs
    have hs1 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hpos j)
    have e : ∑ j, (C1 j + C2 j) * (u : ℚ) ^ (W.dimension - 1)
        = ∑ j, C1 j * (u : ℚ) ^ (W.dimension - 1) + ∑ j, C2 j * (u : ℚ) ^ (W.dimension - 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e]
    linarith
  · have hb : ∀ j, (W.hilbert u : ℚ) - W.hilbert (u + 0 - δ j) ≤
        C1 j * (u : ℚ) ^ (W.dimension - 1) := by
      intro j
      have := h1 j u (hM1 j)
      rw [abs_le] at this
      linarith [this.1]
    have hpos : ∀ j, 0 ≤ C2 j * (u : ℚ) ^ (W.dimension - 1) :=
      fun j => le_trans (abs_nonneg _) (h2 j u (hM2 j))
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb j)
    rw [Finset.sum_sub_distrib] at hs
    have hs2 := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hpos j)
    have e : ∑ j, (C1 j + C2 j) * (u : ℚ) ^ (W.dimension - 1)
        = ∑ j, C1 j * (u : ℚ) ^ (W.dimension - 1) + ∑ j, C2 j * (u : ℚ) ^ (W.dimension - 1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e]
    linarith
theorem zCombo_mul_left {n m o s t : ℕ} (q : Poly o) (y : bidegIndex n m s t → Poly o) :
    zCombo n m o s t (fun β => q * y β) = zInclusion n m o q * zCombo n m o s t y := by
  unfold zCombo
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  rw [map_mul]
  ring
theorem triple_slope_of_columns {n m o s t : ℕ} {ι : Type} [Fintype ι]
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint o))
    (W : ProjectiveVariety o) (hW : W.IsIrreducible) (hTW : ∀ w ∈ T, w.2 ∈ W.points)
    (G : ι → Poly (n + m + o)) (sk tk uk : ι → ℕ)
    (hG : ∀ k, G k ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))
    (hx : ∀ k, MvPolynomial.IsWeightedHomogeneous (xWeight n m o) (G k) (sk k))
    (hy : ∀ k, MvPolynomial.IsWeightedHomogeneous (yWeight n m o) (G k) (tk k))
    (hz : ∀ k, MvPolynomial.IsWeightedHomogeneous (zWeight n m o) (G k) (uk k))
    (hspan : MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) ≤
      Ideal.span (Set.range G))
    {ρ : ℕ} (hρ : ρ ≤ Fintype.card (bidegIndex n m s t))
    (lj : Fin ρ → NGenIdx n m s t ι sk tk)
    (hind : ∀ a : Fin ρ → Poly o ⧸ W.ideal,
      (∑ j, fun β => a j * Ideal.Quotient.mk W.ideal
        (bidegCoeff n m o s t (NGenElem n m o s t G sk tk (lj j).1 (lj j).2) β)) = 0 →
        ∀ j, a j = 0)
    (Pd : Poly o) (Dg : ℕ) (hPd : Pd.IsHomogeneous Dg) (hPd0 : Pd ∉ W.ideal)
    (hδ : ∀ j, uk (lj j).1 ≤ Dg)
    (Nrel : Fin ρ → NGenIdx n m s t ι sk tk → Poly o ⧸ W.ideal)
    (hCr : ∀ (l : NGenIdx n m s t ι sk tk) (β : bidegIndex n m s t),
      Ideal.Quotient.mk W.ideal Pd * Ideal.Quotient.mk W.ideal
        (bidegCoeff n m o s t (NGenElem n m o s t G sk tk l.1 l.2) β)
        = ∑ j, Nrel j l * Ideal.Quotient.mk W.ideal
          (bidegCoeff n m o s t (NGenElem n m o s t G sk tk (lj j).1 (lj j).2) β)) :
    ∃ C : ℚ, ∃ M : ℕ, ∀ u : ℕ, M ≤ u →
      |(tripleHilbert T s t u : ℚ) - ((Fintype.card (bidegIndex n m s t) - ρ : ℕ) : ℚ) *
        W.hilbert u| ≤ C * (u : ℚ) ^ (W.dimension - 1) := by
  classical
  haveI : W.ideal.IsPrime := hW
  haveI : IsDomain (Poly o ⧸ W.ideal) := Ideal.Quotient.isDomain _
  set bc : NGenIdx n m s t ι sk tk → bidegIndex n m s t → Poly o :=
    fun l β => bidegCoeff n m o s t (NGenElem n m o s t G sk tk l.1 l.2) β with hbcdef
  have hgen_homog : ∀ l : NGenIdx n m s t ι sk tk,
      MvPolynomial.IsWeightedHomogeneous (zWeight n m o)
        (NGenElem n m o s t G sk tk l.1 l.2) (uk l.1) := by
    intro l
    unfold NGenElem
    by_cases h : sk l.1 ≤ s ∧ tk l.1 ≤ t
    · rw [dif_pos h]
      have he := bidegMonomial_zhomog_zero n m o (s - sk l.1) (t - tk l.1) l.2
      have hmul := he.mul (hz l.1)
      simpa using hmul
    · rw [dif_neg h]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  have hbc_hom : ∀ l β, (bc l β).IsHomogeneous (uk l.1) :=
    fun l β => bidegCoeff_homog _ _ _ _ _ _ _ (hgen_homog l) _
  have hpieceN : ∀ l : NGenIdx n m s t ι sk tk,
      NGenElem n m o s t G sk tk l.1 l.2 ∈ bidegPiece n m o s t :=
    fun l => (NGenElem_mem n m o s t T G sk tk hG hx hy l.1 l.2).1
  have hIN : ∀ l : NGenIdx n m s t ι sk tk,
      NGenElem n m o s t G sk tk l.1 l.2 ∈ MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) :=
    fun l => (NGenElem_mem n m o s t T G sk tk hG hx hy l.1 l.2).2
  set col : Fin ρ → bidegIndex n m s t → Poly o ⧸ W.ideal :=
    fun j β => Ideal.Quotient.mk W.ideal (bc (lj j) β) with hcoldef
  set δ : Fin ρ → ℕ := fun j => uk (lj j).1 with hδdef
  set Kb : ℕ → Submodule ℂ (bidegIndex n m s t → Poly o ⧸ W.ideal) := fun u =>
    (LinearMap.ker
      ((Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T))).toLinearMap
        ∘ₗ zComboHom n m o s t u)).map (quotVec W.ideal (bidegIndex n m s t) u) with hKbdef
  have hmemK : ∀ u (x : bidegIndex n m s t → ↥(MvPolynomial.homogeneousSubmodule (Fin o) ℂ u)),
      zCombo n m o s t (fun β => (x β : Poly o)) ∈
        MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) →
      quotVec W.ideal (bidegIndex n m s t) u x ∈ Kb u := by
    intro u x hx'
    refine Submodule.mem_map_of_mem ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    show Ideal.Quotient.mk _ _ = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx'
  apply slope_of_sandwich W δ Dg (Fintype.card (bidegIndex n m s t)) _ Dg (by omega)
    (tripleHilbert T s t) (fun u => Module.finrank ℂ (Kb u))
  · intro u
    exact tripleHilbert_add_finrank_image T W hTW s t u
  · intro u hu
    simp only [add_zero]
    apply finrank_ge_of_independent_products W (Kb u) col δ u hind
    intro j q hq
    have hdeg : ∀ β, (q * bc (lj j) β).IsHomogeneous u := by
      intro β
      have h := hq.mul (hbc_hom (lj j) β)
      have hle : δ j ≤ u := le_trans (hδ j) hu
      rwa [Nat.sub_add_cancel hle] at h
    let x : bidegIndex n m s t → ↥(MvPolynomial.homogeneousSubmodule (Fin o) ℂ u) :=
      fun β => ⟨q * bc (lj j) β, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hdeg β)⟩
    have hx' : zCombo n m o s t (fun β => (x β : Poly o)) ∈
        MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) := by
      show zCombo n m o s t (fun β => q * bc (lj j) β) ∈ _
      rw [zCombo_mul_left]
      have hdec : zCombo n m o s t (bc (lj j)) = NGenElem n m o s t G sk tk (lj j).1 (lj j).2 :=
        (coord_decomp n m o s t _ (hpieceN (lj j))).symm
      rw [hdec]
      exact Ideal.mul_mem_left _ _ (hIN (lj j))
    have h := hmemK u x hx'
    have hval : quotVec W.ideal (bidegIndex n m s t) u x
        = fun β => Ideal.Quotient.mk W.ideal q * col j β := by
      funext β
      show Ideal.Quotient.mk W.ideal (q * bc (lj j) β) = _
      rw [map_mul]
    rw [hval] at h
    exact h
  · intro u
    apply finrank_le_of_cleared_products W (Kb u) col (fun j => u + Dg - δ j)
      (Ideal.Quotient.mk W.ideal Pd)
    · intro y hy0
      funext β
      have h := congrFun hy0 β
      simp only [Pi.zero_apply] at h ⊢
      rcases mul_eq_zero.mp h with h0 | h0
      · exact absurd (Ideal.Quotient.eq_zero_iff_mem.mp h0) hPd0
      · exact h0
    · intro y hyK
      obtain ⟨x, hxK, rfl⟩ := Submodule.mem_map.mp hyK
      have hxI : zCombo n m o s t (fun β => (x β : Poly o)) ∈
          MvPolynomial.vanishingIdeal ℂ (tripleRepresentatives T) := by
        have := LinearMap.mem_ker.mp hxK
        rw [LinearMap.comp_apply] at this
        exact Ideal.Quotient.eq_zero_iff_mem.mp this
      have hxP : zCombo n m o s t (fun β => (x β : Poly o)) ∈ bidegPiece n m o s t := by
        have hr : zComboHom n m o s t u x ∈ LinearMap.range (zComboHom n m o s t u) := ⟨x, rfl⟩
        rw [zComboHom_range] at hr
        have hsub : MvPolynomial.restrictSupport ℂ (triSet n m o s t u) ≤
            bidegPiece n m o s t := by
          apply MvPolynomial.restrictSupport_mono
          intro D hD
          exact ⟨hD.1, hD.2.1⟩
        exact hsub hr
      obtain ⟨S', q, hq⟩ := NGen_spanning T G sk tk hG hx hy hspan _ hxP hxI
      have hxβ : ∀ β, (x β : Poly o) = ∑ l ∈ S', q l * bc l β := by
        intro β
        have h := zcoeff_zCombo n m o s t (fun β => (x β : Poly o)) β
        rw [hq, map_sum] at h
        rw [← h]
        apply Finset.sum_congr rfl
        intro l _
        exact zcoeff_mul_of_mem (q l) _ (hpieceN l) β
      have hNrep : ∀ j l, ∃ r : Poly o, Ideal.Quotient.mk W.ideal r = Nrel j l :=
        fun j l => Ideal.Quotient.mk_surjective (Nrel j l)
      choose Nrep hNrep using hNrep
      obtain ⟨a, ha, heq⟩ := homogeneous_relation_trunc W (fun β => (x β : Poly o)) u Dg
        (fun β => (x β).2) Pd hPd (fun j β => bc (lj j) β) δ
        (fun j β => hbc_hom (lj j) β) (fun j => le_trans (hδ j) (Nat.le_add_left _ _))
        (fun j => ∑ l ∈ S', q l * Nrep j l) (by
          intro β
          rw [hxβ β, Finset.mul_sum, map_sum]
          calc ∑ l ∈ S', Ideal.Quotient.mk W.ideal (Pd * (q l * bc l β))
              = ∑ l ∈ S', Ideal.Quotient.mk W.ideal (q l) *
                  (Ideal.Quotient.mk W.ideal Pd * Ideal.Quotient.mk W.ideal (bc l β)) := by
                apply Finset.sum_congr rfl
                intro l _
                simp only [map_mul]
                ring
            _ = ∑ l ∈ S', ∑ j, Ideal.Quotient.mk W.ideal (q l) *
                  (Nrel j l * Ideal.Quotient.mk W.ideal (bc (lj j) β)) := by
                apply Finset.sum_congr rfl
                intro l _
                rw [hCr l β, Finset.mul_sum]
            _ = ∑ j, ∑ l ∈ S', Ideal.Quotient.mk W.ideal (q l) *
                  (Nrel j l * Ideal.Quotient.mk W.ideal (bc (lj j) β)) := Finset.sum_comm
            _ = ∑ j, Ideal.Quotient.mk W.ideal (∑ l ∈ S', q l * Nrep j l) *
                  Ideal.Quotient.mk W.ideal (bc (lj j) β) := by
                apply Finset.sum_congr rfl
                intro j _
                rw [map_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro l _
                rw [map_mul, hNrep]
                ring)
      exact ⟨a, ha, heq⟩
set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 1500000 in
theorem tripleHilbert_generic_rank {n m o : ℕ}
    (T : Set ((ProjectivePoint n × ProjectivePoint m) × ProjectivePoint (o + 1)))
    (W : ProjectiveVariety (o + 1)) (hW : W.IsIrreducible)
    (hTW : ∀ w ∈ T, w.2 ∈ W.points) (s t : ℕ) :
    ∃ r : ℕ, (∃ g : Poly (o + 1), ∃ D : ℕ, g.IsHomogeneous D ∧ g ∉ W.ideal ∧
      ∀ z : Point o, affineEmbedding z ∈ W.points →
        MvPolynomial.eval (Fin.cons 1 z) g ≠ 0 →
          idealPairHilbert (tripleFibreIdeal T z) s t = r) ∧
      ∃ C : ℚ, ∃ M : ℕ, ∀ u : ℕ, M ≤ u →
        |(tripleHilbert T s t u : ℚ) - r * W.hilbert u| ≤ C * (u : ℚ) ^ (W.dimension - 1) := by
  classical
  haveI : W.ideal.IsPrime := hW
  haveI : IsDomain (Poly (o + 1) ⧸ W.ideal) := Ideal.Quotient.isDomain _
  set A := Poly (o + 1) ⧸ W.ideal with hAdef
  set K := FractionRing A with hKdef
  obtain ⟨ι, hιfin, G, sk, tk, uk, hGmem, hGx, hGy, hGz, hGspan⟩ :=
    tripleIx_trihomog_gens T
  haveI := hιfin
  haveI := Classical.decEq ι
  have hgen_homog : ∀ l : NGenIdx n m s t ι sk tk,
      MvPolynomial.IsWeightedHomogeneous (zWeight n m (o + 1))
        (NGenElem n m (o + 1) s t G sk tk l.1 l.2) (uk l.1) := by
    intro l
    unfold NGenElem
    by_cases h : sk l.1 ≤ s ∧ tk l.1 ≤ t
    · rw [dif_pos h]
      have he := bidegMonomial_zhomog_zero n m (o + 1) (s - sk l.1) (t - tk l.1) l.2
      have hmul := he.mul (hGz l.1)
      simpa using hmul
    · rw [dif_neg h]
      exact MvPolynomial.isWeightedHomogeneous_zero ℂ _ _
  set V : (bidegIndex n m s t) → (NGenIdx n m s t ι sk tk) → A :=
    fun β l => Ideal.Quotient.mk _ (bidegCoeff n m (o + 1) s t (NGenElem n m (o + 1) s t G sk tk l.1 l.2) β) with hVdef
  have hVhomog : ∀ (l : NGenIdx n m s t ι sk tk) (β : bidegIndex n m s t),
      MvPolynomial.IsHomogeneous (bidegCoeff n m (o + 1) s t (NGenElem n m (o + 1) s t G sk tk l.1 l.2) β) (uk l.1) := by
    intro l β
    exact bidegCoeff_homog _ _ _ _ _ _ _ (hgen_homog l) _
  haveI := Classical.decEq (NGenIdx n m s t ι sk tk)
  set VK : (bidegIndex n m s t) → (NGenIdx n m s t ι sk tk) → K :=
    fun β l => algebraMap A K (V β l) with hVKdef
  set col : (NGenIdx n m s t ι sk tk) → (bidegIndex n m s t → K) :=
    fun l β => VK β l with hcoldef
  classical
  obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image
    (Finset.univ.powerset.filter (fun J : Finset (NGenIdx n m s t ι sk tk) =>
      LinearIndependent K (fun j : ↥J => col j.1)))
    (fun J => J.card)
    ⟨∅, by
      simp only [Finset.mem_powerset, Finset.empty_subset, Finset.mem_filter, true_and]
      rw [Fintype.linearIndependent_iff]
      intro g _ i
      exact absurd i.2 (Finset.notMem_empty _)⟩
  set ρ : ℕ := J.card with hρdef
  have hJindep : LinearIndependent K (fun j : ↥J => col j.1) :=
    (Finset.mem_filter.mp hJmem).2
  have hspanJ : ∀ l : NGenIdx n m s t ι sk tk,
      col l ∈ Submodule.span K (Set.range (fun j : ↥J => col j.1)) := by
    intro l
    by_cases hl : l ∈ J
    · apply Submodule.subset_span
      exact ⟨⟨l, hl⟩, rfl⟩
    · by_contra hcon
      have hindep := linearIndependent_insert_of_not_mem_span
        (fun l : NGenIdx n m s t ι sk tk => col l) J l hJindep hl hcon
      have hle := hJmax (insert l J) (by
        simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨Finset.subset_univ _, hindep⟩)
      rw [Finset.card_insert_of_notMem hl] at hle
      omega
  have hcardJ : Fintype.card ↥J = ρ := by rw [hρdef]; exact Fintype.card_coe J
  set eJ : ↥J ≃ Fin ρ := Fintype.equivFinOfCardEq hcardJ with heJdef
  set Bmat : Matrix (bidegIndex n m s t) (Fin ρ) K :=
    fun β j => VK β ↑(eJ.symm j) with hBmatdef
  have hBindep : LinearIndependent K (fun j : Fin ρ => fun β => Bmat β j) := by
    have hcomp := LinearIndependent.comp hJindep (⇑eJ.symm) eJ.symm.injective
    exact hcomp
  obtain ⟨e, he⟩ := exists_ne_zero_minor_of_linearIndependent Bmat hBindep
  have hKrel : ∀ l : NGenIdx n m s t ι sk tk, ∃ g : Fin ρ → K,
      ∀ β : bidegIndex n m s t,
        algebraMap A K (V β l) = ∑ j, g j * algebraMap A K (V β ↑(eJ.symm j)) := by
    intro l
    have hrange : Set.range (fun j : Fin ρ => col (↑(eJ.symm j) : NGenIdx n m s t ι sk tk))
        = Set.range (fun j : ↥J => col ↑j) := by
      have h := eJ.symm.surjective.range_comp (fun j : ↥J => col ↑j)
      exact h
    have hmem : col l ∈ Submodule.span K
        (Set.range (fun j : Fin ρ => col (↑(eJ.symm j) : NGenIdx n m s t ι sk tk))) := by
      rw [hrange]
      exact hspanJ l
    obtain ⟨g, hg⟩ := span_relation_apply _ _ hmem
    refine ⟨g, fun β => ?_⟩
    have hβ := congrFun hg β
    rw [Finset.sum_apply] at hβ
    simp only [hcoldef, smul_eq_mul, hVKdef] at hβ
    exact hβ
  have hArel : ∀ l : NGenIdx n m s t ι sk tk, ∃ (c : Fin ρ → A) (δ : A), δ ≠ 0 ∧
      ∀ β : bidegIndex n m s t, δ * V β l = ∑ j, c j * V β ↑(eJ.symm j) := by
    intro l
    obtain ⟨g, hg⟩ := hKrel l
    exact exists_cleared_coords (fun β j => V β ↑(eJ.symm j)) (fun β => V β l) g hg
  set Amat : Matrix (Fin ρ) (Fin ρ) A :=
    fun i j => V (e i) ↑(eJ.symm j) with hAmatdef
  have hsubK : (algebraMap A K).mapMatrix Amat = Bmat.submatrix ⇑e id := by
    rw [RingHom.mapMatrix_apply]
    funext i j
    show algebraMap A K (Amat i j) = Bmat (e i) j
    simp only [hAmatdef, hBmatdef, hVKdef]
  have hdetA : Amat.det ≠ 0 := by
    have hdetK : algebraMap A K Amat.det = (Bmat.submatrix ⇑e id).det := by
      rw [← hsubK, RingHom.map_det]
    intro h0
    rw [h0, map_zero] at hdetK
    exact he hdetK.symm
  set Pmat : Matrix (Fin ρ) (Fin ρ) (Poly (o + 1)) := fun i j =>
    bidegCoeff n m (o + 1) s t
      (NGenElem n m (o + 1) s t G sk tk (↑(eJ.symm j) : NGenIdx n m s t ι sk tk).1
        (↑(eJ.symm j) : NGenIdx n m s t ι sk tk).2) (e i) with hPmatdef
  have hPhom : ∀ i j,
      (Pmat i j).IsHomogeneous (uk (↑(eJ.symm j) : NGenIdx n m s t ι sk tk).1) := by
    intro i j
    have h := hVhomog (↑(eJ.symm j) : NGenIdx n m s t ι sk tk) (e i)
    simpa [hPmatdef] using h
  have hPdet : (Pmat.det).IsHomogeneous
      (∑ j, uk (↑(eJ.symm j) : NGenIdx n m s t ι sk tk).1) :=
    isHomogeneous_det Pmat _ hPhom
  have hAmk : (Ideal.Quotient.mk W.ideal).mapMatrix Pmat = Amat := by
    rw [RingHom.mapMatrix_apply]
    funext i j
    show Ideal.Quotient.mk W.ideal (Pmat i j) = Amat i j
    simp only [hPmatdef, hAmatdef, hVdef]
  have hAdet : Amat.det = Ideal.Quotient.mk W.ideal Pmat.det := by
    rw [← hAmk, RingHom.map_det]
  have hg0 : Pmat.det ∉ W.ideal := by
    intro hmem
    exact hdetA (hAdet.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
  have hCramer : ∀ l : NGenIdx n m s t ι sk tk, ∀ β : bidegIndex n m s t,
      Amat.det * V β l
        = ∑ j, (∑ i, Amat.adjugate j i * V (e i) l) * V β ↑(eJ.symm j) := by
    intro l β
    obtain ⟨g, hg⟩ := hKrel l
    set M : Matrix (Fin ρ) (Fin ρ) K :=
      fun i j => VK (e i) ↑(eJ.symm j) with hMdef
    set w : Fin ρ → K := fun i => VK (e i) l with hwdef
    have hMv : Matrix.mulVec M g = w := by
      funext i
      have hβ := hg (e i)
      show (∑ j, M i j * g j) = w i
      simp only [hMdef, hwdef, hVKdef]
      rw [hβ]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hCramerK : ∀ j, M.det * g j = ∑ i, M.adjugate j i * w i := by
      intro j
      have h1 : (Matrix.mulVec M.adjugate (Matrix.mulVec M g)) j
          = (Matrix.mulVec M.adjugate w) j := by rw [hMv]
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec] at h1
      simpa [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] using h1
    have hfullK : M.det * VK β l
        = ∑ j, (∑ i, M.adjugate j i * w i) * VK β ↑(eJ.symm j) := by
      have hβ' : VK β l = ∑ j, g j * VK β ↑(eJ.symm j) := by
        simpa [hVKdef] using hg β
      calc M.det * VK β l
          = M.det * ∑ j, g j * VK β ↑(eJ.symm j) := by rw [hβ']
        _ = ∑ j, (M.det * g j) * VK β ↑(eJ.symm j) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
        _ = ∑ j, (∑ i, M.adjugate j i * w i) * VK β ↑(eJ.symm j) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hCramerK j]
    have hMK : (algebraMap A K).mapMatrix Amat = M := by
      rw [RingHom.mapMatrix_apply]
      funext i j
      show algebraMap A K (Amat i j) = M i j
      simp only [hAmatdef, hMdef, hVKdef]
    have hdetK : M.det = algebraMap A K Amat.det := by
      rw [← hMK, RingHom.map_det]
    have hAdjK : M.adjugate = Amat.adjugate.map ⇑(algebraMap A K) := by
      have h := RingHom.map_adjugate (algebraMap A K) Amat
      rw [hMK] at h
      rw [← h, RingHom.mapMatrix_apply]
    have h2 := hfullK
    rw [hdetK, hAdjK] at h2
    simp only [Matrix.map_apply, hVKdef, hwdef] at h2
    have hinj := IsFractionRing.injective A K
    apply hinj
    simp only [map_mul (algebraMap A K), map_sum (algebraMap A K)]
    exact h2
  set S : ℕ := Fintype.card (bidegIndex n m s t) with hSdef
  refine ⟨S - ρ, ⟨Pmat.det, _, hPdet, hg0, ?_⟩, ?_⟩
  ·
    intro z hzW hne
    obtain ⟨ε, hε⟩ := evalQuotientMk W z hzW
    set R : bidegIndex n m s t → NGenIdx n m s t ι sk tk → ℂ :=
      fun β l => ε (V β l) with hRdef
    have hdetε : ε Amat.det
        = MvPolynomial.eval ((Fin.cons (1 : ℂ) z : Fin (o + 1) → ℂ)) Pmat.det := by
      rw [hAdet]
      exact hε Pmat.det
    have hminor : Matrix.det (fun i j' : Fin ρ => R (e i) ↑(eJ.symm j')) ≠ 0 := by
      have hmap : Matrix.det (fun i j' : Fin ρ => R (e i) ↑(eJ.symm j'))
          = ε Amat.det := by
        have hfun : (fun i j' : Fin ρ => R (e i) ↑(eJ.symm j'))
            = (fun i j' : Fin ρ => ε (Amat i j')) := by
          funext i j'
          simp [hRdef, hAmatdef]
        have hmat : (fun i j' : Fin ρ => ε (Amat i j'))
            = ε.mapMatrix Amat := by
          funext i j'
          show ε (Amat i j') = (ε.mapMatrix Amat) i j'
          rw [RingHom.mapMatrix_apply, Matrix.map_apply]
        rw [hfun, hmat, RingHom.map_det]
      rw [hmap, hdetε]
      exact hne
    have hindep : LinearIndependent ℂ (fun j : ↥J => fun β => R β ↑j) :=
      linearIndependent_of_ne_zero_minor (fun l β => R β l) J eJ e hminor
    have hspanR : ∀ l, (fun β => R β l) ∈ Submodule.span ℂ
        (Set.range (fun j : ↥J => fun β => R β ↑j)) := by
      intro l
      have hcrε : ∀ β, ε Amat.det * R β l
          = ∑ j, (∑ i, ε (Amat.adjugate j i) * ε (V (e i) l))
            * R β ↑(eJ.symm j) := by
        intro β
        have hβ := congrArg ε (hCramer l β)
        simpa [map_mul, map_sum, ← hRdef] using hβ
      have hneε : ε Amat.det ≠ 0 := by
        rw [hdetε]
        exact hne
      have hcomb : (fun β => R β l) = ∑ j : Fin ρ,
          ((ε Amat.det)⁻¹ * (∑ i, ε (Amat.adjugate j i) * ε (V (e i) l)))
            • fun β => R β ↑(eJ.symm j) := by
        funext β
        have hβ := hcrε β
        have e1 : R β l = (ε Amat.det)⁻¹ * (ε Amat.det * R β l) := by
          rw [← mul_assoc, inv_mul_cancel₀ hneε, one_mul]
        rw [e1, hβ, Finset.mul_sum, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hcomb]
      apply Submodule.sum_mem
      intro j _
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨eJ.symm j, rfl⟩
    refine fibre_hilbert_of_relations T z G sk tk hGmem hGx hGy hGspan
      (fun l β => R β l) (fun l => ?_) J hindep hspanR
    rw [fibreSpecialize_NGenElem z T G sk tk hGmem hGx hGy l]
    show ∑ β : bidegIndex n m s t, MvPolynomial.monomial β.1 (R β l) = _
    apply Finset.sum_congr rfl
    intro β _
    congr 1
    simp only [hRdef, hVdef]
    exact hε _
  ·
    have hρS : ρ ≤ Fintype.card (bidegIndex n m s t) := by
      have h := hBindep.fintype_card_le_finrank
      rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h
    refine triple_slope_of_columns T W hW hTW G sk tk uk hGmem hGx hGy hGz hGspan hρS
      (fun j => ↑(eJ.symm j)) ?_ Pmat.det _ hPdet hg0 ?_
      (fun j l => ∑ i, Amat.adjugate j i * V (e i) l) ?_
    · intro a ha j
      have hK : ∑ j, (algebraMap A K (a j)) • (fun β => Bmat β j) = 0 := by
        funext β
        have h := congrFun ha β
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
        have h' := congrArg (algebraMap A K) h
        rw [map_sum, map_zero] at h'
        rw [← h']
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul]
      have h0 := Fintype.linearIndependent_iff.mp hBindep _ hK j
      exact IsFractionRing.injective A K (by rw [h0, map_zero])
    · intro j
      exact Finset.single_le_sum (f := fun j => uk (↑(eJ.symm j) : NGenIdx n m s t ι sk tk).1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    · intro l β
      have h := hCramer l β
      rw [hAdet] at h
      exact h
theorem rank_adjoin_le_aleph0 {B : Type*} [CommRing B] [Algebra ℂ B] (G : Set B)
    (hG : G.Countable) : Module.rank ℂ (Algebra.adjoin ℂ G) ≤ Cardinal.aleph0 := by
  have hspan := Algebra.adjoin_eq_span ℂ G
  have hcl : (Submonoid.closure G : Set B).Countable := by
    rw [Submonoid.closure_eq_mrange]
    haveI : Countable G := hG.to_subtype
    exact Set.countable_range _
  have h1 : Module.rank ℂ (Submodule.span ℂ (Submonoid.closure G : Set B)) ≤
      Cardinal.aleph0 :=
    (rank_span_le _).trans (Cardinal.mk_le_aleph0_iff.mpr hcl.to_subtype)
  rw [← hspan] at h1
  exact h1
theorem algebraMap_surjective_of_rank_le {L : Type} [Field L] [Algebra ℂ L]
    (h : Module.rank ℂ L ≤ Cardinal.aleph0) : Function.Surjective (algebraMap ℂ L) := by
  have halg : Algebra.IsAlgebraic ℂ L := by
    constructor
    intro x
    by_contra hx
    have hli := (Transcendental.linearIndependent_sub_inv (F := ℂ) hx).cardinal_lift_le_rank
    simp only [Cardinal.lift_id, Cardinal.mk_complex] at hli
    exact absurd (hli.trans h) (not_le.mpr Cardinal.aleph0_lt_continuum)
  haveI : Algebra.IsIntegral ℂ L := ⟨fun x => (halg.isAlgebraic x).isIntegral⟩
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
theorem exists_algHom_of_rank_le {B : Type} [CommRing B] [Nontrivial B] [Algebra ℂ B]
    (h : Module.rank ℂ B ≤ Cardinal.aleph0) : Nonempty (B →ₐ[ℂ] ℂ) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  have hL : Module.rank ℂ (B ⧸ m) ≤ Cardinal.aleph0 :=
    (LinearMap.rank_le_of_surjective (Ideal.Quotient.mkₐ ℂ m).toLinearMap
      Ideal.Quotient.mk_surjective).trans h
  have hsurj := algebraMap_surjective_of_rank_le hL
  let e : ℂ ≃ₐ[ℂ] B ⧸ m := AlgEquiv.ofBijective (Algebra.ofId ℂ (B ⧸ m))
    ⟨(algebraMap ℂ (B ⧸ m)).injective, hsurj⟩
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)⟩
theorem point_of_field_model {n : ℕ} {F : Type} [Field F] [Algebra ℂ F]
    (V : AffineVariety n) (g : ℕ → Poly n) (ψ : Poly n →ₐ[ℂ] F)
    (hker : ∀ f, ψ f = 0 ↔ f ∈ V.ideal) (hg : ∀ i, g i ∉ V.ideal) :
    ∃ z ∈ V.points, ∀ i, MvPolynomial.aeval z (g i) ≠ 0 := by
  classical
  let G : Set F := Set.range (fun j : Fin n => ψ (MvPolynomial.X j)) ∪
    Set.range (fun i : ℕ => (ψ (g i))⁻¹)
  have hG : G.Countable := (Set.countable_range _).union (Set.countable_range _)
  let B := Algebra.adjoin ℂ G
  let v : Fin n → B := fun j => ⟨ψ (MvPolynomial.X j),
    Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)⟩
  let ev : Poly n →ₐ[ℂ] B := MvPolynomial.aeval v
  have hφ : B.val.comp ev = ψ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply]
    exact congrArg B.val (MvPolynomial.aeval_X v i)
  have hval (f : Poly n) : (ev f : F) = ψ f := AlgHom.congr_fun hφ f
  obtain ⟨χ⟩ := exists_algHom_of_rank_le (B := ↥B) (rank_adjoin_le_aleph0 G hG)
  let z : Point n := fun j => χ (v j)
  have hz : MvPolynomial.aeval z = χ.comp ev := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply]
    exact (congrArg χ (MvPolynomial.aeval_X v i)).symm
  refine ⟨z, ?_, ?_⟩
  · intro f hf
    have h0 : ev f = 0 := Subtype.ext ((hval f).trans ((hker f).mpr hf))
    rw [hz, AlgHom.comp_apply, h0, map_zero]
  · intro i
    let b : B := ⟨(ψ (g i))⁻¹, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
    have h0 : ψ (g i) ≠ 0 := fun he => hg i ((hker _).mp he)
    have hm : ev (g i) * b = 1 := by
      apply Subtype.ext
      change (ev (g i) : F) * (ψ (g i))⁻¹ = 1
      rw [hval, mul_inv_cancel₀ h0]
    rw [hz, AlgHom.comp_apply]
    exact ((IsUnit.map χ (isUnit_iff_exists_inv.mpr ⟨b, hm⟩))).ne_zero

theorem exists_point_avoiding {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (g : ℕ → Poly n) (hg : ∀ i, g i ∉ V.ideal) :
    ∃ z ∈ V.points, ∀ i, MvPolynomial.aeval z (g i) ≠ 0 := by
  letI : V.ideal.IsPrime := hV
  let A := Poly n ⧸ V.ideal
  let K := FractionRing A
  let e : A →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ A K
  let q : Poly n →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ V.ideal
  have hi : Function.Injective e := IsFractionRing.injective A K
  refine point_of_field_model V g (e.comp q) (fun f => ?_) hg
  change e (q f) = 0 ↔ _
  rw [map_eq_zero_iff e hi]
  exact Ideal.Quotient.eq_zero_iff_mem
end
end DistinctDistances.TrackB.PointIntegral
end
