import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV07

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.PadicAlgClDenom -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module

theorem singleIdentityFderiv : SpaceAnalyticAtCondition := by
  intro p _ F _ _ D l z c η Φ hl hE H hF a ρ hA
  have hP : SubElimCondition z c η := singleIdentityFderiv.freeInvDiv p F D z c η Φ hE H hF
  obtain ⟨j, hj⟩ : ∃ j : singleIdentityFderiv.hcoordEachInl p →+* F, j = (singleIdentityFderiv.padicAlgCl_2 hE.free).toRingHom := ⟨_, rfl⟩
  have hap : IsHomogeneousSubalgebraCondition p ((H.v a ρ).comap j) (singleIdentityFderiv.matrixIdentity_10 l a) := hj ▸ singleIdentityFderiv.comapToRingHom_4 hl H hE.free hA
  have hη : H.v a ρ η ≤ 1 := (hF.small a ρ hA).le
  obtain ⟨hdegImpl, hdvd⟩ := singleIdentityFderiv.subDvdE hE
  rw [← hj] at hdvd
  obtain ⟨m, hm⟩ : ∃ m : (singleIdentityFderiv.hcoordEachInl p)[X], m = X - singleIdentityFderiv.tendstoGtCoeff c Φ := ⟨_, rfl⟩
  rw [← hm] at hdegImpl hdvd
  have logHeightLeFinrank : m.eval₂ j η = 0 := by
    have h1 := (singleIdentityFderiv.coeffEqMvPolynomial_11 hE H hF hA Φ).1
    rw [← hj] at h1
    rw [hm, eval₂_sub, eval₂_X, h1, ← hE.root, sub_self]
  have hm' : (derivative m).eval₂ j η ≠ 0 := by
    intro h0
    have hd := hdvd _ h0
    have hNeInProof : derivative m ≠ 0 := by
      intro h
      have := Polynomial.derivative_eq_zero.mp h
      omega
    have h1 := natDegree_le_of_dvd hd hNeInProof
    have h2 := natDegree_derivative_lt (p := m) (by omega)
    omega
  obtain ⟨s, hs⟩ : ∃ s : F, s = -(m.sum fun n e => j (singleIdentityFderiv.matrixIdentity_10 l a e) * η ^ n) /
      (derivative m).eval₂ j η := ⟨_, rfl⟩
  have hMulNeMulNeZero_2 : singleIdentityFderiv.diagonalEqSubmoduleZMod j (singleIdentityFderiv.matrixIdentity_10 l a) η s m = 0 := by
    rw [singleIdentityFderiv.diagonalEqSubmoduleZMod, hs]
    field_simp
    ring
  obtain ⟨hAlgebraicNumbers, hsub, hMatrixIdentity_250⟩ := singleIdentityFderiv.evalLeMax (H.v a ρ) j (singleIdentityFderiv.matrixIdentity_10 l a) hap η s hη
  have hMatrixIdentityIdentity_9 := singleIdentityFderiv.evalLeSupportSup (H.v a ρ) j (singleIdentityFderiv.matrixIdentity_10 l a) hap η s hη
  have hQ : singleIdentityFderiv.ValuationMaxNAddPadicAlgClData p (H.v a ρ) (Polynomial.eval₂RingHom j η) (singleIdentityFderiv.supportSup_11 ((H.v a ρ).comap j) 1)
      (singleIdentityFderiv.diagonalEqSubmoduleZMod j (singleIdentityFderiv.matrixIdentity_10 l a) η s) :=
    { evalLeUniv_2 := hAlgebraicNumbers
      mulIdentity_95 := singleIdentityFderiv.supportSupEqZero_2 _ _
      hSubLeMax := hsub
      N_add := singleIdentityFderiv.supportSupLeMax _ _
      hMulIdentity_9 := singleIdentityFderiv.supportSupIdentity_4 _ one_ne_zero
      add := hMatrixIdentity_250
      mul := hMatrixIdentityIdentity_9
      ker := by
        intro E hE0
        obtain ⟨S, rfl⟩ := hdvd E hE0
        have h1 := hMatrixIdentityIdentity_9 m S
        rw [logHeightLeFinrank, hMulNeMulNeZero_2, zero_mul, mul_zero, sub_zero, sub_zero] at h1
        rwa [singleIdentityFderiv.supportSupIdentity_4 _ one_ne_zero] }
  have hrep : ∀ g : F, ∃ E E' : (singleIdentityFderiv.hcoordEachInl p)[X], Polynomial.eval₂RingHom j η E' ≠ 0 ∧
      g = Polynomial.eval₂RingHom j η E / Polynomial.eval₂RingHom j η E' ∧
      singleIdentityFderiv.supportSup_11 ((H.v a ρ).comap j) 1 E ≤ H.v a ρ (Polynomial.eval₂RingHom j η E) ∧
      singleIdentityFderiv.supportSup_11 ((H.v a ρ).comap j) 1 E' ≤ H.v a ρ (Polynomial.eval₂RingHom j η E') := by
    intro g
    have h1 := singleIdentityFderiv.evalDistinct_30 hE H hF hA hP g
    rw [← hj] at h1
    simpa using h1
  obtain ⟨δ', haddImpl, hmul, hcomp⟩ := singleIdentityFderiv.matrixBound_228 hQ hrep
  obtain ⟨hK1, hK2, subgroupInProof_124, extInProof_14⟩ := singleIdentityFderiv.toRingHomIdentity_7 l hl hE.free (H.v a ρ) (H.real a ρ) (H.norm a ρ) a η s
  rw [← hj] at hK1 hK2
  have hjj : ∀ e, singleIdentityFderiv.padicAlgCl_2 hE.free e = j e := fun e => by rw [hj]; rfl
  simp only [hjj] at hK2 subgroupInProof_124 extInProof_14
  have honeImpl : singleIdentityFderiv.supportSup_11 ((H.v a ρ).comap j) 1 (1 : (singleIdentityFderiv.hcoordEachInl p)[X]) ≤
      H.v a ρ (Polynomial.eval₂RingHom j η 1) := by
    rw [← Polynomial.C_1, singleIdentityFderiv.supportSupIdentity_2]
    simp
  have key : ∀ e : singleIdentityFderiv.hcoordEachInl p, H.v a ρ (δ' (j e) - j (singleIdentityFderiv.matrixIdentity_10 l a e)) ≤ H.v a ρ (p : F) * H.v a ρ (j e) := by
    intro e
    have h1 := hcomp (Polynomial.C e) 1 (by simp) (by rw [singleIdentityFderiv.supportSupIdentity_2]; simp) honeImpl
    simpa [singleIdentityFderiv.matrixInProof_4, hK1, hK2] using h1
  have hprime : H.v a ρ (δ' p - p) ≤ H.v a ρ (p : F) * H.v a ρ (p : F) := by
    have h1 := key (p : singleIdentityFderiv.hcoordEachInl p)
    have h2 := hap.prime
    rw [Valuation.comap_apply, Valuation.comap_apply, map_sub, map_natCast] at h2
    rw [map_natCast] at h1
    calc H.v a ρ (δ' p - p) = H.v a ρ ((δ' p - j (singleIdentityFderiv.matrixIdentity_10 l a p)) + (j (singleIdentityFderiv.matrixIdentity_10 l a p) - p)) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hc : ∀ t, H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) ≤
      H.v a ρ (p : F) * H.v a ρ (algebraMap _ F t) := by
    intro t
    have h1 := key (algebraMap _ (singleIdentityFderiv.hcoordEachInl p) t)
    have h2 := subgroupInProof_124 t
    have ht : j (algebraMap _ (singleIdentityFderiv.hcoordEachInl p) t) = algebraMap _ F t := by
      rw [hj]; exact (singleIdentityFderiv.padicAlgCl_2 hE.free).commutes t
    rw [ht] at h1
    calc H.v a ρ (δ' (algebraMap _ F t) - algebraMap _ F (t * l t)) =
        H.v a ρ ((δ' (algebraMap _ F t) - j (singleIdentityFderiv.matrixIdentity_10 l a (algebraMap _ (singleIdentityFderiv.hcoordEachInl p) t))) +
          (j (singleIdentityFderiv.matrixIdentity_10 l a (algebraMap _ (singleIdentityFderiv.hcoordEachInl p) t)) - algebraMap _ F (t * l t))) := by ring_nf
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ _ := max_le h1 h2
  have hz0Impl : H.v a ρ (δ' (z - algebraMap _ F a)) ≤ H.v a ρ (p : F) * H.v a ρ (z - algebraMap _ F a) := by
    have h1 := key (RatFunc.X - algebraMap _ (singleIdentityFderiv.hcoordEachInl p) a)
    have maxNonnegative_9 : j (RatFunc.X - algebraMap _ (singleIdentityFderiv.hcoordEachInl p) a) = z - algebraMap _ F a := by
      have hX : singleIdentityFderiv.padicAlgCl_2 hE.free RatFunc.X = z := by
        have := singleIdentityFderiv.algebraMapEqAeval_30 hE.free (Polynomial.X : (PadicAlgCl p)[X])
        rwa [RatFunc.algebraMap_X, aeval_X] at this
      rw [hj]
      show singleIdentityFderiv.padicAlgCl_2 hE.free (RatFunc.X - algebraMap _ (singleIdentityFderiv.hcoordEachInl p) a) = _
      rw [map_sub, hX, AlgHom.commutes]
    rw [maxNonnegative_9, extInProof_14, sub_zero] at h1
    exact h1
  exact singleIdentityFderiv.algebraMapIdentity_20 l z hE.free a (H.v a ρ) (H.real a ρ) (H.norm a ρ) hl.2.2 δ' ⟨haddImpl, hmul, hprime⟩
    hc hz0Impl

end Arithmetic.PadicValuationGraphs
end
end
