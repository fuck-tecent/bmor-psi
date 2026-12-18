import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Ranks

namespace FullMoment
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section
variable {r d k M : ℕ} {b : Fin (2*r) → Poly} {Δ : Poly} {ρ : Radius}
    {a : K} {c : FF 3 d 1} {hd : 0 < d} {A B : ℕ}

def RanksFor (P : MvPolynomial (Fin 6) K) (A B : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (x : J → K) (W : J → Index (Fin 6))
    (e : Forms.Order (Fin 6)), phaseForm x W = P ∧ Forms.RankBounds sixMask ∅ x W e 5 A B

def Concentrated (k : ℕ) (Q : MvPolynomial (Option (ChainBlock k)) K) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (x : J → K) (W : J → Index (Option (ChainBlock k)))
    (e : Forms.Order (Option (ChainBlock k))), phaseForm x W = Q ∧
    Forms.ClearBelow (chainPlusMask k) {none} x W e (k*6+1)

abbrev sixPolynomial (b : Fin (2*r) → Poly) (Δ : Poly) (a : K) :=
  a • fullSixForm b Δ

abbrev logPolynomial (b : Fin (2*r) → Poly) (Δ : Poly) (a : K) (k M : ℕ) (c : FF 3 d 1) :=
  fullChainForm k (sixPolynomial b Δ a) (a • edgeOver K k M) (a * lift 3 d 1 c)

lemma RanksFor.counts (h : RanksFor (sixPolynomial b Δ a) A B)
    (Y : PaddedSixReal b Δ (sixPolynomial b Δ a) ρ) (hy : sixNear b Δ (sixPolynomial b Δ a) ρ)
    (S : Finset K) (hs : ∀ z ∈ S, z ≠ 0) :
    (∑ z ∈ S, ((plainModel Y hy).mult z).toNat) ≤ A ∧
    (∑ z ∈ S, (-(plainModel Y hy).mult z).toNat) ≤ B := by
  obtain ⟨J,j,x,W,e,hP,hb⟩ := h
  have hh := hb.transport ((padTarget_form (phaseCoeffs 1 (sixPoly b Δ))
    (phaseIndices (sixPoly b Δ)) _).trans hP.symm)
  have hn : Fintype.card (Fin 6) = 5+1 := by simp
  have ht := (Y.conjugated_compatible sixMask hy e).counts (Y.conjugated_gains sixMask hy)
    (Y.conjugated_nuclear sixMask hy) hn hh S hs
  rw [plainModel_mult]
  norm_num at ht
  exact ht

lemma RanksFor.clears (h : RanksFor (sixPolynomial b Δ a) A B) :
    ∃ e, sixClear b Δ (sixPolynomial b Δ a) e := by
  obtain ⟨J,j,x,W,e,hP,hb⟩ := h
  exact ⟨e,hb.clears.transport ((padTarget_form _ _ _).trans hP.symm)⟩

lemma Concentrated.clears (h : Concentrated k (logPolynomial b Δ a k M c)) :
    ∃ e, splitClear b Δ k M c (logPolynomial b Δ a k M c) e := by
  obtain ⟨J,j,x,W,e,hP,hb⟩ := h
  exact ⟨e,hb.transport ((padTarget_form _ _ _).trans hP.symm)⟩

theorem signed_surface_spectrum (ha : ‖a-1‖ < 1) (h : RanksFor (sixPolynomial b Δ a) A B)
    (hc : ∀ k : ℕ, 1 ≤ k → ∃ (M d : ℕ) (c : FF 3 d 1), 0 < d ∧
      Concentrated k (logPolynomial b Δ a k M c)) :
    ∃ s : SurfaceSpectrum b Δ, s.npos ≤ A ∧ s.nneg ≤ B := by
  obtain ⟨ρ,⟨⟨Y⟩,hy⟩,_⟩ := full_six_split b Δ 1 1 (0 : FF 3 1 1) (by decide) a ha
  let F := plainModel Y hy
  have hm := h.counts Y hy
  refine spectrum_from_operators b Δ (Crystalline.emb 3).toRingHom F A B
    (fun _ hj => sixSeq_complex b Δ hj) (fun S hs => (hm S hs).1)
    (fun S hs => (hm S hs).2) (fun k hk => ?_)
  obtain ⟨M,d,c,hd,hQ⟩ := hc k hk
  obtain ⟨ρ',⟨⟨Y'⟩,hy'⟩,⟨⟨Z⟩,hz⟩⟩ := full_six_split b Δ k M c hd a ha
  obtain ⟨e,he⟩ := h.clears
  obtain ⟨e',he'⟩ := hQ.clears
  refine ⟨d,hd,_,sectionModel Z hz,fun z hne => (sectionModel_sign Z hz he' z hne).1,
    sectionModel_hit Y' hy' Z hz he he' F,fun n hn => ?_⟩
  exact chainSeq_complex b Δ k M c hd hn

end
end FullMoment
