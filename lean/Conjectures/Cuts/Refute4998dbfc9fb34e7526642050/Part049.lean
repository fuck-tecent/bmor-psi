import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part048


namespace Ac322
open Port322.OAI.NumberTheory.Vojta.Geometry
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem master_field (u : Ultrafilter ℕ) {I : Type} [Finite I]
    (C : Set (Ultra u)) (hc : C.Finite) (hs : ∀ x ∈ C, small u x)
    (t : I → Ultra u) (ht : AlgebraicIndependent ℚ t) (hm : ∀ i, t i ∈ C)
    (ha : ∀ x ∈ C, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range t)) x) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Countable E)
      (e : E →+* Ultra u) (s : I → E),
      (∀ x ∈ C, x ∈ Set.range e) ∧ (∀ i, e (s i) = t i) ∧
      IsTranscendenceBasis ℚ s ∧ IntermediateField.adjoin ℚ {y | small u (e y)} = ⊤ := by
  let E := IntermediateField.adjoin ℚ C
  have hC : C ⊆ E := IntermediateField.subset_adjoin ℚ C
  have hcount : Countable E :=
    Cardinal.mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le ℚ C).trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 hc.countable.le_aleph0) le_rfl))
  let s : I → E := fun i => ⟨t i, hC (hm i)⟩
  refine ⟨E, inferInstance, inferInstance, hcount, E.val.toRingHom, s,
    fun x hx => ⟨⟨x, hC hx⟩, rfl⟩, fun _ => rfl, ?_, ?_⟩
  · let K := IntermediateField.adjoin ℚ (Set.range t)
    have hEK : E ≤ (algebraicClosure K (Ultra u)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun x hx => mem_algebraicClosure_iff.mpr (ha x hx)
    have hind : AlgebraicIndependent ℚ s := AlgebraicIndependent.of_comp E.val ht
    apply hind.isTranscendenceBasis_iff.mpr
    intro κ w hw j hj k
    by_contra hk
    have hw' : AlgebraicIndependent ℚ (E.val ∘ w) := hw.map E.val.injective.injOn
    have htr := hw'.transcendental_adjoin (s := Set.range j) (i := k) hk
    rw [← Set.range_comp, Function.comp_assoc, hj] at htr
    have halg : IsAlgebraic K (E.val (w k)) := mem_algebraicClosure_iff.mp (hEK (w k).2)
    exact htr (IntermediateField.isAlgebraic_adjoin_iff.mp halg)
  · let S := IntermediateField.adjoin ℚ {y : E | small u (E.val y)}
    have hES : E ≤ IntermediateField.lift S := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      apply (IntermediateField.mem_lift (E := S) (⟨x, hC hx⟩ : E)).mpr
      apply IntermediateField.subset_adjoin ℚ {y : E | small u (E.val y)}
      exact hs x hx
    exact top_unique fun y _ => (IntermediateField.mem_lift (E := S) y).mp (hES y.2)
end
end Ac322
namespace Ac322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem build_block {E : Type} [Field E] [CharZero E] {b h r : ℕ}
    (δ : Frame E b h r) (j : Fin h) (u : Ultrafilter ℕ) (e : E →+* Ultra u)
    (n : E) (m : ℕ → ℕ) (A : Finset (Ultra u)) (t s : Track) (z : Fin r → Fin 4)
    (hA : Good u A) (hn : e n = N u) (ht : ∀ l, small u (pt u t l))
    (hsum : (∑ l, pt u t l ^ 4) = N u)
    (he : ∀ l, valAt u A t l ∈ Set.range e)
    (hes : ∀ l, ∃ y, Still δ y ∧ e y = valAt u A s l)
    (hb : ∀ y : E, e y ∈ base u A → Still δ y)
    (hc : ∀ p : MvPolynomial (A ⊕ Fin 4) ℤ, near u m
      (MvPolynomial.aeval (valAt u A t) p) (MvPolynomial.aeval (valAt u A s) p))
    (ha : AlgebraicIndependent (base u A) (pt u t ∘ z))
    (hmax : ∀ z' : Fin (r + 1) → Fin 4, ¬AlgebraicIndependent (base u A) (pt u t ∘ z'))
    (hd : ∀ j' a l y, e y = pt u t (z l) →
      δ (.inr (j',a)) y = if (j',a) = (j,l) then 1 else 0) :
    Prepared δ j u e n m := by
  let K := base u A
  obtain ⟨F, fF, cF, aF, i, x, hK, hx, hg, hsmall, hmem⟩ := block_field u e A hA t ht he
  let f : F →ₐ[K] Ultra u := { e.comp i with commutes' := hK }
  have hfx : f ∘ x = pt u t := funext hx
  have htb : IsTranscendenceBasis K (x ∘ z) := by
    refine max_coords_tb ?_ ?_ hg
    · apply AlgebraicIndependent.of_comp f
      rw [← Function.comp_assoc, hfx]
      exact ha
    · intro z' hz
      have hm := hz.map' f.injective
      rw [← Function.comp_assoc, hfx] at hm
      exact hmax z' hm
  have hstill (a : K) : Still δ (i (algebraMap K F a)) := by
    apply hb
    rw [hK]
    exact a.property
  obtain ⟨D, hnorm, hmatch⟩ := exists_match δ j i x z htb hstill
    (fun j' a l => hd j' a l _ (hx (z l)))
  let a : K := ⟨N u, IntermediateField.subset_adjoin ℚ (A : Set (Ultra u)) hA.1⟩
  refine ⟨K, F, inferInstance, inferInstance, fF, cF, aF, i, x, z, D, a,
    e.injective ((hK a).trans hn.symm), ?_, htb, hg, hsmall, ?_, hnorm, hmatch,
    fun y => hasRatios_of_adjoin he hes hc (i y) (hmem y)⟩
  · apply i.injective
    apply e.injective
    simp only [map_sum, map_pow, hx]
    exact hsum.trans (hK a).symm
  · intro l
    rw [hx]
    exact ht l
end Ac322
namespace Ac322
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_of_CM (u : Ultrafilter ℕ) (C : Finset (Ultra u)) (a : Ultra u) (ha : a ∈ C) :
    a ∈ base u C := IntermediateField.subset_adjoin ℚ (C : Set (Ultra u)) ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prep_step {E : Type} [Field E] [CharZero E] {b h r : ℕ}
    (δ : Frame E b h r) (j : Fin h) (u : Ultrafilter ℕ) (e : E →+* Ultra u)
    (n : E) (m : ℕ → ℕ) (A C : Finset (Ultra u)) (t : Fin h → Track) (s : Track)
    (z : Fin h → Fin r → Fin 4) (W : Sets4)
    (hA : Good u A) (hn : e n = N u) (hVW : Valid u W)
    (ht : ∀ j, follows u W (t j)) (hs : follows u W s) (hclose : Close u A m W)
    (hAC : A ⊆ C) (hsC : ∀ l, pt u s l ∈ C)
    (heC : ∀ a ∈ C, a ∈ Set.range e) (het : ∀ a, pt u (t j) a ∈ Set.range e)
    (hstill : ∀ w, e w ∈ base u C → Still δ w)
    (hlow : ∀ j, AlgebraicIndependent (base u A) (pt u (t j) ∘ z j))
    (hhigh : ∀ j, ∀ z' : Fin (r+1) → Fin 4,
        ¬ AlgebraicIndependent (base u A) (pt u (t j) ∘ z'))
    (hder : ∀ k a l w, e w = pt u (t j) (z j l) →
      δ (.inr (k,a)) w = if (k,a) = (j,l) then 1 else 0) :
    Prepared δ j u e n m := by
  have hbase : base u A ≤ base u C := by
    apply IntermediateField.adjoin.mono
    exact fun _ ha => hAC ha
  have htt (l) : valAt u A (t j) l ∈ Set.range e := by
    cases l with
    | inl a => exact heC _ (hAC a.property)
    | inr a => exact het a
  have hss (l) : ∃ q, Still δ q ∧ e q = valAt u A s l := by
    have hl : valAt u A s l ∈ C := by
      cases l with
      | inl a => exact hAC a.property
      | inr a => exact hsC a
    obtain ⟨q, hq⟩ := heC _ hl
    refine ⟨q,hstill _ ?_,hq⟩
    rw [hq]
    exact mem_of_CM u C (valAt u A s l) hl
  refine build_block δ j u e n m A (t j) s (z j) hA hn (follows_small hVW (ht j))
    (follows_sum hVW (ht j)) htt hss (fun w hw => hstill w (hbase hw))
    (hclose _ _ (ht j) hs) (hlow j) (hhigh j) hder
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem no_rich (R : Rigidity) (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    (S : Sets4) (hv : Valid u S) (hr : Rich u S) : False := by
  classical
  obtain ⟨A, T, r, hA, hV, hR, hr, hmax, hmin⟩ := minimal_rank u hu S hv hr
  obtain ⟨W, m, d, hWT, hW, hm, hclose⟩ := cluster u hu A hA T hV hR
  have hVW : Valid u W := (hWT.and hV).mono fun i hi x hx => hi.2 x (hi.1 hx)
  have hd : 0 < d := by
    by_contra! h
    have he := (hm.and ((eventually_ge_atTop 2).filter_mono hu)).exists
    obtain ⟨i,hi,hi'⟩ := he
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hi
    omega
  have hM (D : Finset (Ultra u)) (hD : Good u D) := hmin D W hD hVW hW
  obtain ⟨s, hs, _⟩ := hM A hA
  let C := A ∪ Finset.univ.image (pt u s)
  have hAC : A ⊆ C := Finset.subset_union_left
  have hC : Good u C := by
    refine ⟨hAC hA.1, ?_⟩
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hc
    · exact hA.2 x ha
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hc
    exact follows_small hVW hs l
  obtain ⟨b, f, hfC, hf, hcf⟩ := exists_base_basis u C
  let h := (b+2)*d
  obtain ⟨t, z, ht, htz⟩ := exists_tracks u C hC W hVW hW r hM h
  have hlow (j) : AlgebraicIndependent (base u A) (pt u (t j) ∘ z j) := by
    apply Port322.IntermediateField.ai_mono_base (htz j)
    apply IntermediateField.adjoin.mono
    intro a ha
    exact (mem_prior_iff).mpr (Or.inl (hAC ha))
  have hhigh (j) (z' : Fin (r+1) → Fin 4) :
      ¬ AlgebraicIndependent (base u A) (pt u (t j) ∘ z') := fun h' =>
    hmax ⟨t j, ((ht j).and hWT).mono (fun i hi => hi.2 hi.1), z', h'⟩
  let g : Idx b h r → Ultra u :=
    Sum.elim f (fun p => pt u (t p.1) (z p.1 p.2))
  let full : Fin h × Fin 4 → Ultra u := fun p => pt u (t p.1) p.2
  let B : Set (Ultra u) := (C : Set (Ultra u)) ∪ Set.range full
  have hb : B.Finite := C.finite_toSet.union (Set.finite_range _)
  have hsmall : ∀ x ∈ B, small u x := by
    rintro x (hx|⟨⟨j,l⟩,rfl⟩)
    · exact hC.2 _ hx
    exact follows_small hVW (ht j) l
  have hg : AlgebraicIndependent ℚ g := joint_ai u C f t z hf hfC htz
  have hgB : ∀ p, g p ∈ B := by
    rintro (i|⟨j,l⟩)
    · exact Or.inl (hfC i)
    exact Or.inr ⟨(j,z j l),rfl⟩
  have hcg : ∀ a ∈ C, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) a := by
    intro a ha
    apply Port322.IntermediateField.isAlgebraic_mono_base (hcf a ha)
    apply IntermediateField.adjoin.mono
    rintro _ ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩
  have hall : ∀ x ∈ B, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range g)) x := by
    rintro x (hx|⟨⟨j,l⟩,rfl⟩)
    · exact hcg _ hx
    exact max_pt_algebraic (hlow j) (hhigh j) (fun y hy => hcg y (hAC hy))
      (fun a => ⟨.inr (j,a),rfl⟩) l
  obtain ⟨E, _, _, _, e, y, he, hey, htb, hgen⟩ :=
    master_field u B hb hsmall g hg hgB hall
  obtain ⟨n, hn⟩ := he (N u) (Or.inl hC.1)
  have hn0 : n ≠ 0 := by
    intro heq
    rw [heq, map_zero] at hn
    have heq' : q u (fun i => (i:ℚ)) = q u 0 := hn.symm.trans (map_zero _).symm
    obtain ⟨i, he0, hi⟩ := (((qeq u _ _).mp heq').and
      ((eventually_ge_atTop 1).filter_mono hu)).exists
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi) : (i:ℚ) ≠ 0) he0
  refine prepared_false R hu hgen hn hn0 hm hd hr (show h = (b+2)*d from rfl)
    htb (fun i => ?_) ?_
  · rw [hey]
    exact hC.2 _ (hfC i)
  intro δ hδ j
  have hz (i : Fin b) : Still δ (y (.inl i)) := by
    intro k a
    rw [hδ]
    simp
  have hstill := still_of_mem_base δ u e C f hcf (fun i => y (.inl i)) (fun i => hey _) hz
  refine prep_step δ j u e n m A C t s z W hA hn hVW ht hs hclose hAC
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    (fun a ha => he _ (Or.inl ha)) (fun a => he _ (Or.inr ⟨(j,a), rfl⟩))
    hstill hlow hhigh ?_
  intro k a l w hw
  have heq : w = y (.inr (j,l)) := e.injective (hw.trans (hey (.inr (j,l))).symm)
  rw [heq,hδ]
  simp only [Sum.inr.injEq]
end Ac322
namespace Tree322
open Set
noncomputable section
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
variable {x : Fin 4 → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IsAbs (w : K → ℝ) : Prop :=
  ∃ v : AbsoluteValue K ℝ, IsNonarchimedean v ∧ (⇑v) = w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure IsPoint (k : Type) [Field k] [Algebra k K] (x : Fin 4 → K) (w : K → ℝ) : Prop where
  law : IsAbs w
  triv : ∀ a : k, a ≠ 0 → w (algebraMap k K a) = 1
  cap : ∀ i, w (x i) ≤ 2
  sat : ∃ i, w (x i) = 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Space (k : Type) [Field k] [Algebra k K] (x : Fin 4 → K) :=
  {w : K → ℝ // IsPoint k x w}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def av (v : Space k x) : AbsoluteValue K ℝ :=
  Classical.choose v.property.law
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_eq (v : Space k x) (a : K) : av v a = v.val a :=
  congrFun (Classical.choose_spec v.property.law).2 a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_nonarch (v : Space k x) : IsNonarchimedean (av v) :=
  (Classical.choose_spec v.property.law).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_cont (a : K) : Continuous (fun v : Space k x => av v a) := by
  simp only [av_eq]
  exact (continuous_apply a).comp continuous_subtype_val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def res (x : Fin 4 → K) (i : K →ₐ[k] L) (v : Space k (i ∘ x)) : Space k x := by
  refine ⟨v.val ∘ i, ⟨?_, ?_, v.property.cap, v.property.sat⟩⟩
  · refine ⟨(av v).comp i.injective, ?_, ?_⟩
    · intro a b
      change av v (i (a + b)) ≤ max (av v (i a)) (av v (i b))
      rw [map_add]
      exact av_nonarch v _ _
    · exact funext (fun a => av_eq v (i a))
  · intro a ha
    simp only [Function.comp_apply, AlgHom.commutes]
    exact v.property.triv a ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_cont (x : Fin 4 → K) (i : K →ₐ[k] L) : Continuous (res x i) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro a
  exact (continuous_apply (i a)).comp (continuous_subtype_val (p := IsPoint k (i ∘ x)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_val (i : K →ₐ[k] L) (v : Space k (i ∘ x)) (a : K) :
    (res x i v).val a = v.val (i a) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_av (i : K →ₐ[k] L) (v : Space k (i ∘ x)) (a : K) :
    av (res x i v) a = av v (i a) := by rw [av_eq, av_eq, res_val]
end
end Tree322
namespace Tree322
open Set Polynomial
noncomputable section
variable {M : Type} [Field M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev emb {M : Type} [Field M] : M[X] →+* RatFunc M :=
  algebraMap M[X] (RatFunc M)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PolVal (M : Type) [Field M] := RatFunc M → ℝ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def polyT (v : PolVal M) (r : ℝ) (p : M[X]) : ℝ :=
  let q := Polynomial.taylor RatFunc.X (p.map RatFunc.C)
  if h : q.support.Nonempty then q.support.sup' h (fun i => v (q.coeff i) * r ^ i) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polyT_gauss (w : AbsoluteValue (RatFunc M) ℝ) (r : ℝ) (p : M[X]) :
    polyT w r p = (Polynomial.taylor RatFunc.X (p.map RatFunc.C)).gaussNorm w r := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trim (v : PolVal M) (r : ℝ) (x : RatFunc M) : ℝ :=
  polyT v r x.num / polyT v r x.denom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def scaleV {K : Type} (v : K → ℝ) (a : ℝ) (y : K) := (v y) ^ a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sizeV (P : Fin 4 → M[X]) (v : PolVal M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => v (emb (P i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def normV (P : Fin 4 → M[X]) (v : PolVal M) : PolVal M :=
  scaleV v (Real.log 2 / Real.log (sizeV P v))
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def degV (P : Fin 4 → M[X]) (y : RatFunc M) : ℝ :=
  if y = 0 then 0 else (2 : ℝ) ^
    ((y.intDegree : ℝ) / ((Finset.univ.sup (fun i => (P i).natDegree) : ℕ) : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def climbs (P : Fin 4 → M[X]) : Prop := ∃ i, 0 < (P i).natDegree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Chart (k : Type) [Field k] [Algebra k M] (c : M) (v : PolVal M) : Prop :=
  IsAbs v ∧ (∀ a : k, a ≠ 0 → v (RatFunc.C (algebraMap k M a)) = 1) ∧ v (RatFunc.C c) = 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Thin (k : Type) [Field k] (M : Type) [Field M] [Algebra k M] : Prop :=
  ∀ c : M, Transcendental k c → FiniteDimensional (IntermediateField.adjoin k {c}) M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAbs.ext {K : Type} [Field K] {v : K → ℝ} (hv : IsAbs v) :
    ∃ w : AbsoluteValue K ℝ, IsNonarchimedean w ∧ (⇑w) = v := hv
end
end Tree322
namespace Tree322
open Polynomial
noncomputable section
section
variable {K : Type} [Field K] {v : K → ℝ} {a b : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsAbs.scale (hv : IsAbs v) (ha : 0 < a) : IsAbs (scaleV v a) := by
  obtain ⟨w, hw, rfl⟩ := hv
  have hnn : ∀ x, 0 ≤ scaleV w a x := fun x => Real.rpow_nonneg (w.nonneg x) _
  have hna : IsNonarchimedean (scaleV w a) := by
    intro x y
    unfold scaleV
    rw [← Real.rpow_max (w.nonneg x) (w.nonneg y) ha.le]
    exact Real.rpow_le_rpow (w.nonneg _) (hw x y) ha.le
  let u : AbsoluteValue K ℝ :=
    { toFun := scaleV w a
      map_mul' := by
        intro x y
        unfold scaleV
        rw [map_mul, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
      nonneg' := hnn
      eq_zero' := fun x => (Real.rpow_eq_zero (w.nonneg x) ha.ne').trans w.eq_zero
      , add_le' := fun _ _ => IsNonarchimedean.add_le hnn hna }
  exact ⟨u, hna, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scale_scale (hv : IsAbs v) (_ha : 0 < a) (_hb : 0 < b) :
    scaleV (scaleV v a) b = scaleV v (a * b) := by
  obtain ⟨w, _, rfl⟩ := hv
  funext x
  exact (Real.rpow_mul (w.nonneg x) a b).symm
end
variable {M : Type} [Field M] {v : PolVal M} {a : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sizeV_scale (P : Fin 4 → M[X]) (hv : IsAbs v) (ha : 0 < a) :
    sizeV P (scaleV v a) = sizeV P v ^ a := by
  obtain ⟨w, _, rfl⟩ := hv
  unfold sizeV
  apply le_antisymm
  · refine Finset.sup'_le _ _ (fun i hi => ?_)
    exact Real.rpow_le_rpow (w.nonneg _) (Finset.le_sup' (fun j => w (emb (P j))) hi) ha.le
  · obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => w (emb (P j)))
    rw [he]
    exact Finset.le_sup' (fun j => scaleV w a (emb (P j))) hi
variable {k : Type} [Field k]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normV_point [Algebra k M] [Algebra k (RatFunc M)] (P : Fin 4 → M[X])
    (htow : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    (hv : IsAbs v)
    (htr : ∀ a : k, a ≠ 0 → v (RatFunc.C (algebraMap k M a)) = 1)
    (hs : 1 < sizeV P v) : IsPoint k (emb ∘ P) (normV P v) := by
  have ha : 0 < Real.log 2 / Real.log (sizeV P v) :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos hs)
  have ht : sizeV P (normV P v) = 2 := by
    rw [normV, sizeV_scale P hv ha]
    exact (Real.mul_log_eq_log_iff (zero_lt_one.trans hs) zero_lt_two).mp
      (div_mul_cancel₀ _ (Real.log_pos hs).ne')
  refine ⟨hv.scale ha, ?_, ?_, ?_⟩
  · intro x hx
    rw [normV, scaleV, htow x, htr x hx, Real.one_rpow]
  · intro i
    exact (Finset.le_sup' (fun j => normV P v (emb (P j))) (Finset.mem_univ i)).trans_eq ht
  · obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => normV P v (emb (P j)))
    exact ⟨i, he.symm.trans ht⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normV_self [Algebra k (RatFunc M)] {P : Fin 4 → M[X]}
    (h : IsPoint k (emb ∘ P) v) : normV P v = v := by
  have hs : sizeV P v = 2 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => h.cap i)
    · obtain ⟨i, hi⟩ := h.sat
      exact hi.ge.trans (Finset.le_sup' (fun j => v (emb (P j))) (Finset.mem_univ i))
  funext x
  rw [normV, scaleV, hs, div_self (Real.log_pos one_lt_two).ne', Real.rpow_one]
end
end Tree322
namespace Tree322
open Polynomial
noncomputable section
variable {M : Type} [Field M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_nonneg (P : Fin 4 → M[X]) (x : RatFunc M) : 0 ≤ degV P x := by
  unfold degV
  split
  · exact le_rfl
  · exact Real.rpow_nonneg (by norm_num) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_nonarch (P : Fin 4 → M[X]) : IsNonarchimedean (degV P) := by
  intro x y
  by_cases hx : x = 0
  · rw [hx, zero_add]
    exact le_max_right _ _
  by_cases hy : y = 0
  · rw [hy, add_zero]
    exact le_max_left _ _
  by_cases hxy : x + y = 0
  · rw [hxy]
    exact (show degV P 0 = 0 by simp [degV]).le.trans
      ((degV_nonneg P x).trans (le_max_left _ _))
  simp only [degV, ite_eq_right hx, ite_eq_right hy, ite_eq_right hxy]
  rcases le_max_iff.mp (RatFunc.intDegree_add_le hxy) with h | h
  · apply le_max_of_le_left
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) (Nat.cast_nonneg _)
  · apply le_max_of_le_right
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_law (P : Fin 4 → M[X]) : IsAbs (degV P) := by
  refine ⟨{ toFun := degV P
            map_mul' := ?_
            nonneg' := degV_nonneg P
            eq_zero' := ?_
            , add_le' := fun _ _ => (degV_nonarch P).add_le (degV_nonneg P) },
    degV_nonarch P, rfl⟩
  · intro x y
    by_cases hx : x = 0
    · simp [hx, degV]
    by_cases hy : y = 0
    · simp [hy, degV]
    simp only [degV, ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy),
      RatFunc.intDegree_mul hx hy, Int.cast_add, add_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  · intro x
    by_cases hx : x = 0
    · simp [hx, degV]
    rw [degV, ite_eq_right hx]
    exact iff_of_false (Real.rpow_pos_of_pos (by norm_num) _).ne' hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_emb (P : Fin 4 → M[X]) {p : M[X]} (hp : p ≠ 0) :
    degV P (emb p) = (2 : ℝ) ^
      ((p.natDegree : ℝ) / (Finset.univ.sup (fun i => (P i).natDegree) : ℕ)) := by
  rw [degV, ite_eq_right (RatFunc.algebraMap_ne_zero hp), RatFunc.intDegree_polynomial,
    Int.cast_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem climbs.max_pos {P : Fin 4 → M[X]} (hp : climbs P) :
    0 < Finset.univ.sup (fun i => (P i).natDegree) := by
  obtain ⟨i, hi⟩ := hp
  exact hi.trans_le (Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem climbs.max_ne_zero {P : Fin 4 → M[X]} (hp : climbs P) {j : Fin 4}
    (hj : Finset.univ.sup (fun i => (P i).natDegree) = (P j).natDegree) : P j ≠ 0 := by
  intro h
  have hpos := hp.max_pos
  rw [hj, h, natDegree_zero] at hpos
  exact lt_irrefl _ hpos
variable {k : Type} [Field k] [Algebra k M] [ak : Algebra k (RatFunc M)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_point [@IsScalarTower k M (RatFunc M) inferInstance inferInstance ak.toSMul]
    (P : Fin 4 → M[X]) (hp : climbs P) :
    IsPoint k (emb ∘ P) (degV P) := by
  have hd : 0 < (Finset.univ.sup (fun i => (P i).natDegree) : ℕ) := hp.max_pos
  have hd' : (0 : ℝ) < (Finset.univ.sup (fun i => (P i).natDegree) : ℕ) := by
    exact_mod_cast hd
  refine ⟨degV_law P, ?_, ?_, ?_⟩
  · intro a ha
    rw [degV, ite_eq_right ((Erdos322Aux.rootAlias23 (algebraMap k (RatFunc M))).mpr ha),
      IsScalarTower.algebraMap_apply k M (RatFunc M),
      RatFunc.algebraMap_eq_C, RatFunc.intDegree_C, Int.cast_zero, zero_div, Real.rpow_zero]
  · intro i
    rw [Function.comp_apply]
    by_cases hi : P i = 0
    · simp [hi, degV]
    rw [degV_emb P hi]
    apply le_trans (b := (2 : ℝ) ^ (1 : ℝ)) _ (Real.rpow_one _).le
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply (div_le_one hd').mpr
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ i))
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => (P i).natDegree)
    refine ⟨j, ?_⟩
    rw [Function.comp_apply, degV_emb P (hp.max_ne_zero hj), ← hj,
      div_self hd'.ne', Real.rpow_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_const_unit (w : AbsoluteValue (RatFunc M) ℝ)
    (hc : ∀ c : M, w (RatFunc.C c) ≤ 1) {c : M} (h : c ≠ 0) :
    w (RatFunc.C c) = 1 := by
  have hi := hc c⁻¹
  rw [map_inv₀, map_inv₀] at hi
  exact le_antisymm (hc c) ((inv_le_one₀ (w.pos ((Erdos322Aux.rootAlias23 RatFunc.C).mpr h))).mp hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_power_term (w : AbsoluteValue (RatFunc M) ℝ)
    (hc : ∀ c : M, w (RatFunc.C c) ≤ 1) {p : M[X]} {i : ℕ} (hi : i ∈ p.support) :
    w (emb (C (p.coeff i) * X ^ i)) = w RatFunc.X ^ i := by
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
    map_mul, map_pow, degV_const_unit w hc (mem_support_iff.mp hi), one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_poly_power (w : AbsoluteValue (RatFunc M) ℝ) (hw : IsNonarchimedean w)
    (hc : ∀ c : M, w (RatFunc.C c) ≤ 1) (hx : 1 < w RatFunc.X)
    {p : M[X]} (hp : p ≠ 0) :
    w (emb p) = w RatFunc.X ^ p.natDegree := by
  have ht := natDegree_mem_support_of_nonzero hp
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow, map_sum]
  refine (hw.apply_sum_eq_of_lt (g := fun i => emb (C (p.coeff i) * X ^ i))
    w.map_neg ht ?_).trans (degV_power_term w hc ht)
  intro j hj hne
  rw [degV_power_term w hc hj, degV_power_term w hc ht]
  exact pow_lt_pow_right₀ hx (lt_of_le_of_ne (le_natDegree_of_mem_supp j hj) hne)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_X_large (w : AbsoluteValue (RatFunc M) ℝ) (hw : IsNonarchimedean w)
    (hc : ∀ c : M, w (RatFunc.C c) ≤ 1) {p : M[X]} (h : w (emb p) = 2) :
    1 < w RatFunc.X := by
  have hp : p ≠ 0 := by
    intro hp
    norm_num [hp] at h
  apply lt_of_not_ge
  intro hx
  obtain ⟨i, hi, hs⟩ := hw.finset_image_add_of_nonempty
    (fun j => emb (C (p.coeff j) * X ^ j)) (nonempty_support_iff.mpr hp)
  rw [← map_sum, ← p.as_sum_support_C_mul_X_pow, h, degV_power_term w hc hi] at hs
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) (hs.trans (pow_le_one₀ (w.nonneg _) hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eq_degV {P : Fin 4 → M[X]} {v : PolVal M} (hp : climbs P)
    (hv : IsPoint k (emb ∘ P) v) (hc : ∀ c : M, v (RatFunc.C c) ≤ 1) :
    v = degV P := by
  obtain ⟨w, hw, rfl⟩ := hv.law
  obtain ⟨i, hi⟩ := hv.sat
  change w (emb (P i)) = 2 at hi
  have hx := degV_X_large w hw hc hi
  have hpi : P i ≠ 0 := by
    intro hpi
    norm_num [hpi] at hi
  let d := Finset.univ.sup (fun j => (P j).natDegree)
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr hp.max_pos
  have hmax : w RatFunc.X ^ d = 2 := by
    apply le_antisymm
    · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun j => (P j).natDegree)
      change d = _ at hj
      rw [hj, ← degV_poly_power w hw hc hx (hp.max_ne_zero hj)]
      exact hv.cap j
    · rw [← hi, degV_poly_power w hw hc hx hpi]
      exact pow_le_pow_right₀ hx.le
        (Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ i))
  have hpow (n : ℕ) : w RatFunc.X ^ n = (2 : ℝ) ^ ((n : ℝ) / d) := by
    rw [← hmax, ← Real.rpow_natCast_mul (w.nonneg _), mul_div_cancel₀ _ hd.ne',
      Real.rpow_natCast]
  funext x
  by_cases he : x = 0
  · simp [he, degV]
  rw [degV, ite_eq_right he, RatFunc.intDegree, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    sub_div, Real.rpow_sub (by norm_num)]
  conv_lhs => rw [← x.num_div_denom, map_div₀]
  rw [degV_poly_power w hw hc hx (RatFunc.num_ne_zero he),
    degV_poly_power w hw hc hx x.denom_ne_zero, hpow, hpow]
end
end Tree322
namespace Tree322
open Polynomial
noncomputable section
variable {M : Type} [Field M] {v : PolVal M}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polyT_zero_trim (hv : IsAbs v) (p : M[X]) :
    polyT v 0 p = v (emb p) := by
  obtain ⟨w, _, rfl⟩ := hv
  rw [polyT_gauss, gaussNorm_zero_right, taylor_coeff_zero, Polynomial.eval_map]
  exact congrArg w (RatFunc.aeval_X_left_eq_algebraMap p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_zero (hv : IsAbs v) : trim v 0 = v := by
  funext x
  rw [trim, polyT_zero_trim hv, polyT_zero_trim hv]
  obtain ⟨w, _, rfl⟩ := hv
  rw [← map_div₀]
  exact congrArg w x.num_div_denom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_emb (hv : IsAbs v) {r : ℝ} (_hr : 0 ≤ r) (p : M[X]) :
    trim v r (emb p) = polyT v r p := by
  obtain ⟨w, _, rfl⟩ := hv
  have h : polyT w r 1 = 1 := by
    rw [polyT_gauss, Polynomial.map_one, taylor_one, gaussNorm_C, map_one]
  rw [trim, emb, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, h, div_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_C (hv : IsAbs v) {r : ℝ} (hr : 0 ≤ r) (a : M) :
    trim v r (RatFunc.C a) = v (RatFunc.C a) := by
  change trim v r (emb (C a)) = _
  rw [trim_emb hv hr]
  obtain ⟨w, _, rfl⟩ := hv
  rw [polyT_gauss, Polynomial.map_C, taylor_C, gaussNorm_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_fraction_abs (u : AbsoluteValue M[X] ℝ) (hu : IsNonarchimedean u) :
    IsAbs (fun x : RatFunc M => u x.num / u x.denom) := by
  have hd (x : RatFunc M) : 0 < u x.denom := u.pos x.denom_ne_zero
  have hn (x : RatFunc M) : 0 ≤ u x.num / u x.denom :=
    div_nonneg (u.nonneg _) (hd x).le
  have ha (x y : RatFunc M) : u (x+y).num / u (x+y).denom ≤
      max (u x.num / u x.denom) (u y.num / u y.denom) := by
    have e : u (x+y).num / u (x+y).denom =
        u (x.num * y.denom + x.denom * y.num) / (u x.denom * u y.denom) := by
      rw [div_eq_div_iff (hd _).ne' (mul_pos (hd x) (hd y)).ne',
        ← u.map_mul, ← u.map_mul, ← u.map_mul, RatFunc.num_denom_add]
    rw [e, div_le_iff₀ (mul_pos (hd x) (hd y)),
      max_mul_of_nonneg _ _ (mul_pos (hd x) (hd y)).le]
    refine (hu _ _).trans (le_of_eq ?_)
    rw [u.map_mul, u.map_mul, ← mul_assoc, div_mul_cancel₀ _ (hd x).ne',
      mul_left_comm (u y.num / u y.denom), div_mul_cancel₀ _ (hd y).ne']
  have hm (x y : RatFunc M) : u (x*y).num / u (x*y).denom =
      u x.num / u x.denom * (u y.num / u y.denom) := by
    rw [div_mul_div_comm, div_eq_div_iff (hd _).ne' (mul_pos (hd x) (hd y)).ne',
      ← u.map_mul, ← u.map_mul, ← u.map_mul, ← u.map_mul, RatFunc.num_denom_mul]
  let w : AbsoluteValue (RatFunc M) ℝ :=
    { toFun := fun x => u x.num / u x.denom
      map_mul' := hm
      nonneg' := hn
      eq_zero' := fun x => by
        rw [div_eq_zero_iff, or_iff_left (hd x).ne', u.eq_zero, RatFunc.num_eq_zero_iff]
      , add_le' := fun x y => (ha x y).trans
        (max_le (le_add_of_nonneg_right (hn y)) (le_add_of_nonneg_left (hn x))) }
  exact ⟨w, ha, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_abs (hv : IsAbs v) {r : ℝ} (hr : 0 ≤ r) : IsAbs (trim v r) := by
  rcases hr.eq_or_lt with e | h
  · rw [← e, trim_zero hv]
    exact hv
  obtain ⟨w, hw, rfl⟩ := hv
  letI : IsAbsoluteValue (gaussNorm w r) := gaussNorm_isAbsoluteValue hw h
  let g := IsAbsoluteValue.toAbsoluteValue (gaussNorm w r)
  let j : M[X] →+* (RatFunc M)[X] :=
    (taylorAlgHom RatFunc.X).toRingHom.comp (mapRingHom RatFunc.C)
  have hj : Function.Injective j :=
    (taylor_injective _).comp (Polynomial.map_injective _ RatFunc.C_injective)
  refine trim_fraction_abs (g.comp hj) ?_
  intro p q
  change g (j (p+q)) ≤ max (g (j p)) (g (j q))
  rw [map_add]
  exact isNonarchimedean_gaussNorm w hw h.le _ _
end
end Tree322
namespace Tree322
open Polynomial
noncomputable section
variable {M : Type} [Field M] {v : PolVal M} {r s : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_taylor_emb_hasse (p : M[X]) (i : ℕ) :
    (taylor RatFunc.X (p.map RatFunc.C)).coeff i = emb (hasseDeriv i p) := by
  rw [taylor_coeff, hasseDeriv_map, ← RatFunc.algebraMap_eq_C, eval_map_algebraMap,
    RatFunc.aeval_X_left_eq_algebraMap]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polyT_eq_hasse_term (hv : IsAbs v) (r : ℝ) (p : M[X]) :
    ∃ i : ℕ, polyT v r p = v (emb (hasseDeriv i p)) * r ^ i := by
  obtain ⟨w, _, rfl⟩ := hv
  rw [polyT_gauss]
  obtain ⟨i, hi⟩ := exists_eq_gaussNorm w r (taylor RatFunc.X (p.map RatFunc.C))
  exact ⟨i, by rw [hi, coeff_taylor_emb_hasse]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasse_term_le_polyT (hv : IsAbs v) (hr : 0 ≤ r) (p : M[X]) (i : ℕ) :
    v (emb (hasseDeriv i p)) * r ^ i ≤ polyT v r p := by
  obtain ⟨w, _, rfl⟩ := hv
  rw [polyT_gauss, ← coeff_taylor_emb_hasse]
  exact le_gaussNorm w _ hr i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_trim (hv : IsAbs v) {r : ℝ} (hr : 0 ≤ r) (p : M[X]) :
    v (emb p) ≤ trim v r (emb p) := by
  rw [trim_emb hv hr]
  simpa only [hasseDeriv_zero', pow_zero, mul_one] using hasse_term_le_polyT hv hr p 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polyT_iter_hasse_le (hv : IsAbs v) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (p : M[X]) (j : ℕ) :
    polyT v r (hasseDeriv j p) * s ^ j ≤ polyT v (max r s) p := by
  obtain ⟨i, hi⟩ := polyT_eq_hasse_term hv r (hasseDeriv j p)
  rw [hi, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply, map_nsmul, mul_assoc]
  refine le_trans ?_ (hasse_term_le_polyT hv (hr.trans (le_max_left r s)) p (i + j))
  obtain ⟨w, hw, rfl⟩ := hv
  rw [pow_add]
  refine mul_le_mul (hw.nsmul_le ?_) ?_ (mul_nonneg (pow_nonneg hr _) (pow_nonneg hs _))
    (w.nonneg _)
  · rw [map_zero]
    exact w.nonneg _
  · exact mul_le_mul (pow_le_pow_left₀ hr (le_max_left _ _) _)
      (pow_le_pow_left₀ hs (le_max_right _ _) _) (pow_nonneg hs _)
      (pow_nonneg (hr.trans (le_max_left _ _)) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polyT_trim_hasse (hv : IsAbs v) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (p : M[X]) : polyT (trim v r) s p = polyT v (max r s) p := by
  have ht := trim_abs hv hr
  apply le_antisymm
  · obtain ⟨j, hj⟩ := polyT_eq_hasse_term ht s p
    rw [hj, trim_emb hv hr]
    exact polyT_iter_hasse_le hv hr hs p j
  · rcases le_total s r with h | h
    · rw [max_eq_left h, ← trim_emb hv hr, ← trim_emb ht hs]
      exact le_trim ht hs p
    · rw [max_eq_right h]
      obtain ⟨j, hj⟩ := polyT_eq_hasse_term hv s p
      rw [hj]
      refine le_trans ?_ (hasse_term_le_polyT ht hs p j)
      exact mul_le_mul_of_nonneg_right (le_trim hv hr _) (pow_nonneg hs _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_trim (hv : IsAbs v) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    trim (trim v r) s = trim v (max r s) := by
  funext x
  exact congrArg₂ (· / ·) (polyT_trim_hasse hv hr hs x.num) (polyT_trim_hasse hv hr hs x.denom)
end
end Tree322
namespace Tree322
open Polynomial
noncomputable section
variable {M : Type} [Field M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polyT_pos {v : PolVal M} {r : ℝ} (hv : IsAbs v) (hr : 0 ≤ r)
    {p : M[X]} (hp : p ≠ 0) : 0 < polyT v r p := by
  obtain ⟨w, _, rfl⟩ := hv
  rw [polyT_gauss]
  refine lt_of_lt_of_le ?_ (Polynomial.le_gaussNorm w _ hr 0)
  rw [pow_zero, mul_one, taylor_coeff_zero, ← RatFunc.algebraMap_eq_C,
    eval_map_algebraMap, RatFunc.aeval_X_left_eq_algebraMap]
  exact w.pos (RatFunc.algebraMap_ne_zero hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_polyT {V : Type} [TopologicalSpace V] {v : V → PolVal M}
    (hc : Continuous v) {R : V → ℝ} (hcr : Continuous R) (p : M[X]) :
    Continuous (fun x => polyT (v x) (R x) p) := by
  by_cases h : (taylor RatFunc.X (p.map RatFunc.C)).support.Nonempty
  · simp only [polyT, h, ↓reduceDIte]
    let q := taylor RatFunc.X (p.map RatFunc.C)
    refine Continuous.finset_sup'_apply (f := fun i x => v x (q.coeff i) * R x ^ i) h ?_
    intro i _
    exact ((continuous_apply (q.coeff i)).comp hc).mul (hcr.pow i)
  · simp only [polyT, h, ↓reduceDIte]
    exact continuous_const
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_trim {V : Type} [TopologicalSpace V] {v : V → PolVal M}
    (hv : ∀ x, IsAbs (v x)) (hc : Continuous v) {R : V → ℝ}
    (hr : ∀ x, 0 ≤ R x) (hcr : Continuous R) :
    Continuous (fun x => trim (v x) (R x)) := by
  apply continuous_pi
  intro y
  exact (continuous_polyT hc hcr y.num).div (continuous_polyT hc hcr y.denom)
    (fun x => (polyT_pos (hv x) (hr x) y.denom_ne_zero).ne')
end
end Tree322
namespace Tree322
noncomputable section
open Set Polynomial
open scoped unitInterval
variable {M : Type} [Field M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def upVars (v : PolVal M) : Set M := {a | 1 < v (RatFunc.C a)}
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def sel (S : Set M) : M := if h : S.Nonempty then h.choose else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rawAt (c : M) (v : PolVal M) : PolVal M :=
  scaleV v (Real.log 2 / Real.log (v (RatFunc.C c)))
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pushR (P : Fin 4 → M[X]) (v : PolVal M) (r : ℝ) : PolVal M :=
  if (upVars v).Nonempty then
    normV P (trim (rawAt (sel (upVars v)) v) r)
  else degV P
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rad (t : I) : ℝ := t.val / (1 - t.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def runRay (P : Fin 4 → M[X]) (v : PolVal M) (t : I) : PolVal M :=
  if t = 1 then degV P else pushR P v (rad t)
end
end Tree322
namespace Tree322
open Polynomial
noncomputable section
variable {M : Type} [Field M] {P : Fin 4 → M[X]} {v : PolVal M}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sel_mem {S : Set M} (h : S.Nonempty) : sel S ∈ S := by
  rw [sel, dif_pos h]
  exact h.choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upVars_scale (hv : IsAbs v) {a : ℝ} (ha : 0 < a) :
    upVars (scaleV v a) = upVars v := by
  obtain ⟨w, _, rfl⟩ := hv
  ext c
  change 1 < w (RatFunc.C c) ^ a ↔ 1 < w (RatFunc.C c)
  rw [← Real.rpow_lt_rpow_iff zero_le_one (w.nonneg _) ha, Real.one_rpow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaleV_recover (hv : IsAbs v) {a : ℝ} (ha : 0 < a) :
    scaleV (scaleV v a) (Real.log 2 / Real.log ((2 : ℝ) ^ a)) = v := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : 0 < Real.log 2 / Real.log ((2 : ℝ) ^ a) :=
    div_pos hl (Real.log_pos (Real.one_lt_rpow one_lt_two ha))
  rw [scale_scale hv ha hb, Real.log_rpow zero_lt_two, ← mul_div_assoc,
    div_self (mul_pos ha hl).ne']
  funext x
  exact Real.rpow_one _
variable {k : Type} [Field k] [Algebra k M] [ak : Algebra k (RatFunc M)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rawAt_abs (hv : IsPoint k (emb ∘ P) v) {c : M} (hc : c ∈ upVars v) :
    IsAbs (rawAt c v) :=
  hv.law.scale (div_pos (Real.log_pos one_lt_two) (Real.log_pos hc))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rawAt_chart (ht : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    (hv : IsPoint k (emb ∘ P) v) {c : M} (hc : c ∈ upVars v) :
    Chart k c (rawAt c v) := by
  change 1 < v (RatFunc.C c) at hc
  refine ⟨rawAt_abs hv hc, ?_, ?_⟩
  · intro a ha
    rw [rawAt, scaleV, ← ht a, hv.triv a ha, Real.one_rpow]
  · exact (Real.mul_log_eq_log_iff (zero_lt_one.trans hc) zero_lt_two).mp
      (div_mul_cancel₀ _ (Real.log_pos hc).ne')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rawAt_up (hv : IsPoint k (emb ∘ P) v) {c : M} (hc : c ∈ upVars v) :
    upVars (rawAt c v) = upVars v :=
  upVars_scale hv.law (div_pos (Real.log_pos one_lt_two) (Real.log_pos hc))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsPoint.sizeV_eq_two (hv : IsPoint k (emb ∘ P) v) : sizeV P v = 2 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => hv.cap i)
  · obtain ⟨i, hi⟩ := hv.sat
    exact hi.ge.trans (Finset.le_sup' (fun j => v (emb (P j))) (Finset.mem_univ i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rawAt_size (hv : IsPoint k (emb ∘ P) v) {c : M} (hc : c ∈ upVars v) :
    1 < sizeV P (rawAt c v) := by
  have ha : 0 < Real.log 2 / Real.log (v (RatFunc.C c)) :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos hc)
  rw [rawAt, sizeV_scale P hv.law ha, hv.sizeV_eq_two]
  exact Real.one_lt_rpow one_lt_two ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normV_rawAt (hv : IsPoint k (emb ∘ P) v) {c : M} (hc : c ∈ upVars v) :
    normV P (rawAt c v) = v := by
  have ha : 0 < Real.log 2 / Real.log (v (RatFunc.C c)) :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos hc)
  rw [normV, rawAt, sizeV_scale P hv.law ha, hv.sizeV_eq_two]
  exact scaleV_recover hv.law ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rawAt_normV (P : Fin 4 → M[X]) {w : PolVal M} {c : M}
    (hw : IsAbs w) (he : w (RatFunc.C c) = 2) (hs : 1 < sizeV P w) :
    rawAt c (normV P w) = w := by
  have ha : 0 < Real.log 2 / Real.log (sizeV P w) :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos hs)
  have he' : normV P w (RatFunc.C c) = (2 : ℝ) ^ (Real.log 2 / Real.log (sizeV P w)) := by
    rw [normV, scaleV, he]
  rw [rawAt, he']
  exact scaleV_recover hw ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem up_normV (P : Fin 4 → M[X]) {w : PolVal M}
    (hw : IsAbs w) (hs : 1 < sizeV P w) : upVars (normV P w) = upVars w :=
  upVars_scale hw (div_pos (Real.log_pos one_lt_two) (Real.log_pos hs))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_size {w : PolVal M} (hw : IsAbs w) (hs : 1 < sizeV P w)
    {r : ℝ} (hr : 0 ≤ r) : 1 < sizeV P (trim w r) :=
  hs.trans_le (Finset.sup'_mono_fun (fun i _ => le_trim hw hr (P i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_up {w : PolVal M} (hw : IsAbs w) {r : ℝ} (hr : 0 ≤ r) :
    upVars (trim w r) = upVars w := by
  ext c
  change 1 < trim w r (RatFunc.C c) ↔ 1 < w (RatFunc.C c)
  rw [trim_C hw hr]
end
end Tree322
namespace Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem val_pow (K : Type) {L : Type} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (V : ValuationSubring L) (x : L) (hx : x ≠ 0) :
    ∃ (n : ℕ) (y : K), 0 < n ∧ y ≠ 0 ∧
      x ^ n / algebraMap K L y ∈ V ∧ algebraMap K L y / x ^ n ∈ V := by
  obtain ⟨p, hp, hr⟩ : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  let f (i : ℕ) := algebraMap K L (p.coeff i) * x ^ i
  have hsum : ∑ i ∈ p.support, f i = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hr
    exact hr
  have hc (i : ℕ) (hi : i ∈ p.support) : algebraMap K L (p.coeff i) ≠ 0 :=
    (map_ne_zero (algebraMap K L)).mpr (Polynomial.mem_support_iff.mp hi)
  have hpair : ∃ i ∈ p.support, ∃ j ∈ p.support, i < j ∧
      V.valuation (f i) = V.valuation (f j) := by
    obtain ⟨j, hj, hmax⟩ := p.support.exists_max_image (fun i => V.valuation (f i))
      (Polynomial.support_nonempty.mpr hp)
    by_contra hn
    have hstrict : ∀ i ∈ p.support \ {j}, V.valuation (f i) < V.valuation (f j) := by
      intro i hi
      obtain ⟨his, hne⟩ := Finset.mem_sdiff.mp hi
      refine lt_of_le_of_ne (hmax i his) ?_
      intro he
      rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne (Finset.mem_singleton.mpr e)) with h | h
      · exact hn ⟨i, his, j, hj, h, he⟩
      · exact hn ⟨j, hj, i, his, h, he.symm⟩
    have he := V.valuation.map_sum_eq_of_lt hj hstrict
    rw [hsum, map_zero] at he
    exact (V.valuation.ne_zero_iff.mpr (mul_ne_zero (hc j hj) (pow_ne_zero j hx))) he.symm
  obtain ⟨i, hi, j, hj, hij, he⟩ := hpair
  have heq : V.valuation (x ^ (j - i)) =
      V.valuation (algebraMap K L (p.coeff i / p.coeff j)) := by
    rw [pow_sub₀ x hx hij.le, ← div_eq_mul_inv, map_div₀, map_div₀, map_div₀]
    rw [div_eq_div_iff (V.valuation.ne_zero_iff.mpr (pow_ne_zero i hx))
      (V.valuation.ne_zero_iff.mpr (hc j hj)), mul_comm (V.valuation (x ^ j))]
    simpa only [f, map_mul] using he.symm
  have hnz := V.valuation.ne_zero_iff.mpr (pow_ne_zero (j - i) hx)
  refine ⟨j - i, p.coeff i / p.coeff j, Nat.sub_pos_of_lt hij,
    div_ne_zero (Polynomial.mem_support_iff.mp hi) (Polynomial.mem_support_iff.mp hj), ?_, ?_⟩
  · rw [← V.valuation_le_one_iff, map_div₀, ← heq, div_self hnz]
  · rw [← V.valuation_le_one_iff, map_div₀, ← heq, div_self hnz]
end Tree322
namespace Tree322
namespace ValExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  (v : AbsoluteValue K ℝ) (V : ValuationSubring L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_le (he : ∀ a : K, algebraMap K L a ∈ V ↔ v a ≤ 1) (a b : K) :
    V.valuation (algebraMap K L a) ≤ V.valuation (algebraMap K L b) ↔ v a ≤ v b := by
  by_cases hb : b = 0
  · simp [hb, map_eq_zero]
  have hm : 0 < V.valuation (algebraMap K L b) :=
    V.valuation.pos_iff.mpr ((map_ne_zero (algebraMap K L)).mpr hb)
  have h := (V.valuation_le_one_iff (algebraMap K L (a / b))).trans (he _)
  simpa only [map_div₀, div_le_one₀ hm, div_le_one₀ (v.pos hb)] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Represents (x : L) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ (n : ℕ) (a : K), 0 < n ∧
    V.valuation x ^ n = V.valuation (algebraMap K L a) ∧ r ^ n = v a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compare (he : ∀ a : K, algebraMap K L a ∈ V ↔ v a ≤ 1)
    {x y : L} {r s : ℝ} (hx : Represents v V x r) (hy : Represents v V y s) :
    V.valuation x ≤ V.valuation y ↔ r ≤ s := by
  obtain ⟨hr, n, a, hn, hxn, hrn⟩ := hx
  obtain ⟨hs, m, b, hm, hym, hsm⟩ := hy
  have hnm := (Nat.mul_pos hn hm).ne'
  refine (pow_le_pow_iff_left₀ zero_le zero_le hnm).symm.trans
    (Iff.trans ?_ (pow_le_pow_iff_left₀ hr hs hnm))
  rw [pow_mul (V.valuation x), hxn, pow_mul r, hrn, Nat.mul_comm n m,
    pow_mul (V.valuation y), hym, pow_mul s, hsm]
  simpa only [map_pow] using map_le v V he (a ^ m) (b ^ n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unique (he : ∀ a : K, algebraMap K L a ∈ V ↔ v a ≤ 1)
    {x : L} {r s : ℝ} (hr : Represents v V x r) (hs : Represents v V x s) : r = s :=
  le_antisymm ((compare v V he hr hs).mp le_rfl) ((compare v V he hs hr).mp le_rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mul {x y : L} {r s : ℝ} (hx : Represents v V x r) (hy : Represents v V y s) :
    Represents v V (x * y) (r * s) := by
  obtain ⟨hr, n, a, hn, hxn, hrn⟩ := hx
  obtain ⟨hs, m, b, hm, hym, hsm⟩ := hy
  refine ⟨mul_nonneg hr hs, n * m, a ^ m * b ^ n, Nat.mul_pos hn hm, ?_, ?_⟩
  · rw [map_mul, mul_pow, pow_mul (V.valuation x), hxn, Nat.mul_comm n m,
      pow_mul (V.valuation y), hym]
    simp only [map_mul, map_pow]
  · rw [mul_pow, pow_mul r, hrn, Nat.mul_comm n m, pow_mul s, hsm, map_mul, map_pow, map_pow]
end ValExt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem val_ext {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) (V : ValuationSubring L)
    (he : ∀ a : K, algebraMap K L a ∈ V ↔ v a ≤ 1) :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧
      (∀ a : K, w (algebraMap K L a) = v a) ∧ ∀ y, y ∈ V ↔ w y ≤ 1 := by
  clear hv
  have hbase (a : K) : ValExt.Represents v V (algebraMap K L a) (v a) :=
    ⟨v.nonneg a, 1, a, Nat.one_pos, pow_one _, pow_one _⟩
  have hex (x : L) : ∃ r : ℝ, ValExt.Represents v V x r := by
    by_cases hx : x = 0
    · exact ⟨0, by simpa only [hx, map_zero] using hbase 0⟩
    obtain ⟨n, a, hn, ha, h₁, h₂⟩ := val_pow K V x hx
    have hxa : 0 < V.valuation (algebraMap K L a) :=
      V.valuation.pos_iff.mpr ((map_ne_zero (algebraMap K L)).mpr ha)
    have hxn : 0 < V.valuation x ^ n := pow_pos (V.valuation.pos_iff.mpr hx) n
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hxa] at h₁
    rw [← V.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hxn] at h₂
    exact ⟨v a ^ (n⁻¹ : ℝ), Real.rpow_nonneg (v.nonneg a) _, n, a, hn,
      le_antisymm h₁ h₂, Real.rpow_inv_natCast_pow (v.nonneg a) hn.ne'⟩
  choose f hf using hex
  have hle (x y : L) : V.valuation x ≤ V.valuation y ↔ f x ≤ f y :=
    ValExt.compare v V he (hf x) (hf y)
  have hmap (a : K) : f (algebraMap K L a) = v a := ValExt.unique v V he (hf _) (hbase a)
  have hzero : f 0 = 0 := by simpa only [map_zero] using hmap 0
  have hone : f 1 = 1 := by simpa only [map_one] using hmap 1
  have hn : IsNonarchimedean f := by
    intro x y
    rw [le_max_iff, ← hle, ← hle, ← le_max_iff]
    exact V.valuation.map_add x y
  let w : AbsoluteValue L ℝ :=
    { toFun := f
      map_mul' := fun x y => ValExt.unique v V he (hf _) (ValExt.mul v V (hf x) (hf y))
      nonneg' := fun x => (hf x).1
      eq_zero' := by
        intro x
        rw [← hzero, le_antisymm_iff, ← hle, ← hle, ← le_antisymm_iff,
          map_zero, Valuation.zero_iff]
      , add_le' := fun _ _ => IsNonarchimedean.add_le (fun x => (hf x).1) hn }
  refine ⟨w, hn, hmap, fun y => ?_⟩
  change y ∈ V ↔ f y ≤ 1
  rw [← V.valuation_le_one_iff, ← hone, ← hle, map_one]
end Tree322
namespace Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_valuationSubring_of_nonarchimedean
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    ∃ V : ValuationSubring L, ∀ a : K, algebraMap K L a ∈ V ↔ v a ≤ 1 := by
  let R : ValuationSubring K :=
    { carrier := {x | v x ≤ 1}
      zero_mem' := by change v 0 ≤ 1; simp
      one_mem' := by change v 1 ≤ 1; simp
      , add_mem' := fun {x y} hx hy => (hv x y).trans (max_le hx hy)
      mul_mem' := fun {x y} hx hy => by
        change v (x * y) ≤ 1
        rw [v.map_mul]
        exact mul_le_one₀ hx (v.nonneg y) hy
      neg_mem' := fun {x} hx => by
        change v (-x) ≤ 1
        rw [v.map_neg]
        exact hx
      mem_or_inv_mem' := fun x => by
        change v x ≤ 1 ∨ v x⁻¹ ≤ 1
        rw [map_inv₀]
        exact (le_total (v x) 1).imp_right inv_le_one_of_one_le₀ }
  let f : R →+* L := (algebraMap K L).comp R.subtype
  obtain ⟨V, hV, hlocal⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨V, fun a => ⟨fun ha => ?_, fun h => hV ⟨a, h⟩⟩⟩
  change a ∈ R
  rcases R.mem_or_inv_mem a with h | h
  · exact h
  by_cases ha0 : a = 0
  · exact ha0.symm ▸ R.zero_mem
  let b : R := ⟨a⁻¹, h⟩
  have hu : IsUnit ((f.codRestrict V.toSubring hV) b) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L a, ha⟩, Subtype.ext ?_⟩
    change algebraMap K L a⁻¹ * algebraMap K L a = 1
    rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (hlocal.1 b hu)
  have he : a⁻¹ * (c : K) = 1 := congrArg R.subtype hc
  have hca : (c : K) = a := by simpa [inv_mul_eq_iff_eq_mul₀ ha0] using he
  exact hca ▸ c.property
end Tree322
namespace Tree322
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_distinguishing {L : Type} [Field L] (S : Set (AbsoluteValue L ℝ))
    (hs : S.Finite) :
    ∃ f : L, f ≠ 0 ∧ Set.InjOn (fun v : AbsoluteValue L ℝ => v f) S := by
  have preserve (v w : AbsoluteValue L ℝ) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0)
      (h : v f ≠ w f) : ∀ᶠ n : ℕ in atTop, v (f ^ n * g) ≠ w (f ^ n * g) := by
    have hd : Real.log (v f) - Real.log (w f) ≠ 0 :=
      sub_ne_zero.mpr fun he => h (Real.log_injOn_pos (v.pos hf) (w.pos hf) he)
    refine (tendsto_natCast_atTop_atTop.eventually_ne_atTop
      ((Real.log (w g) - Real.log (v g)) / (Real.log (v f) - Real.log (w f)))).mono ?_
    intro n hn he
    apply hn
    apply (eq_div_iff hd).2
    have he' := congrArg Real.log he
    rw [v.map_mul, w.map_mul, v.map_pow, w.map_pow,
      Real.log_mul (pow_ne_zero n (v.ne_zero hf)) (v.ne_zero hg),
      Real.log_mul (pow_ne_zero n (w.ne_zero hf)) (w.ne_zero hg),
      Real.log_pow, Real.log_pow] at he'
    rw [mul_sub]
    linarith only [he']
  have aux (T : Set (AbsoluteValue L ℝ × AbsoluteValue L ℝ)) (ht : T.Finite) :
      ∃ f : L, f ≠ 0 ∧ ∀ p ∈ T, p.1 f = p.2 f → p.1 = p.2 := by
    induction T, ht using Set.Finite.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | @insert p T _ ht ih =>
      obtain ⟨f, hf, good⟩ := ih
      by_cases hp : p.1 f = p.2 f → p.1 = p.2
      · exact ⟨f, hf, Set.forall_mem_insert.mpr ⟨hp, good⟩⟩
      obtain ⟨heq, hne⟩ := not_imp.mp hp
      have hdiff : ¬∀ x : L, p.1 x = p.2 x := fun h => hne (AbsoluteValue.ext h)
      obtain ⟨g, hsep⟩ := not_forall.mp hdiff
      have hg : g ≠ 0 := by
        intro h
        exact hsep (by rw [h, map_zero, map_zero])
      have hall : ∀ᶠ n : ℕ in atTop,
          ∀ q ∈ T, q.1 (f ^ n * g) = q.2 (f ^ n * g) → q.1 = q.2 := by
        refine (eventually_all_finite ht).mpr ?_
        intro q hq
        by_cases h : q.1 = q.2
        · exact Eventually.of_forall fun _ _ => h
        exact (preserve q.1 q.2 hf hg (mt (good q hq) h)).mono fun _ hn he =>
          (hn he).elim
      obtain ⟨n, hn⟩ := hall.exists
      refine ⟨f ^ n * g, mul_ne_zero (pow_ne_zero _ hf) hg, Set.forall_mem_insert.mpr ⟨?_, hn⟩⟩
      intro he
      rw [map_mul, map_mul, map_pow, map_pow, heq] at he
      exact (hsep (mul_left_cancel₀ (pow_ne_zero n (p.2.ne_zero hf)) he)).elim
  obtain ⟨f, hf, h⟩ := aux (S ×ˢ S) (hs.prod hs)
  exact ⟨f, hf, fun a ha b hb => h (a, b) ⟨ha, hb⟩⟩
end Tree322
namespace Tree322
section Orbit
open Polynomial
variable {L : Type} [Field L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orbit_gauss_linear {u : AbsoluteValue L ℝ} (hu : IsNonarchimedean u)
    {r : ℝ} (hr : 0 < r) (x : L) :
    (X - C x).gaussNorm u r = max r (u x) := by
  apply le_antisymm
  · rw [sub_eq_add_neg, ← map_neg]
    apply (isNonarchimedean_gaussNorm u hu hr.le X (C (-x))).trans
    rw [gaussNorm_C, u.map_neg, ← monomial_one_one_eq_X, gaussNorm_monomial,
      u.map_one, pow_one, one_mul]
  · apply max_le
    · have h := le_gaussNorm u (X - C x) hr.le 1
      rw [Polynomial.coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero,
        sub_zero, u.map_one, pow_one, one_mul] at h
      exact h
    · have h := le_gaussNorm u (X - C x) hr.le 0
      rw [Polynomial.coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, u.map_neg,
        pow_zero, mul_one] at h
      exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orbit_gauss (K : Type) [Field K] [Algebra K L] [FiniteDimensional K L]
    {u : AbsoluteValue L ℝ} (hu : IsNonarchimedean u) {r : ℝ} (hr : 0 < r) (x : L) :
    (MulSemiringAction.charpoly (L ≃ₐ[K] L) x).gaussNorm u r =
      ∏ g : L ≃ₐ[K] L, max r (u (g x)) := by
  let _ := gaussNorm_isAbsoluteValue hu hr
  change (∏ g : L ≃ₐ[K] L, (X - C (g x))).gaussNorm u r = _
  calc
    _ = ∏ g : L ≃ₐ[K] L, (X - C (g x)).gaussNorm u r :=
      map_prod (IsAbsoluteValue.toAbsoluteValue (gaussNorm u r)) _ _
    _ = _ := Finset.prod_congr rfl fun g _ => orbit_gauss_linear hu hr (g x)
variable {K : Type} [Field K] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem orbit_le_of_le {u v : AbsoluteValue L ℝ} (hu : IsNonarchimedean u)
    (hv : IsNonarchimedean v) (h : ∀ a : K, u (algebraMap K L a) = v (algebraMap K L a))
    (x : L) {r : ℝ} (hr : 0 < r) (hb : ∀ g : L ≃ₐ[K] L, u (g x) ≤ r)
    (g : L ≃ₐ[K] L) : v (g x) ≤ r := by
  let p := MulSemiringAction.charpoly (L ≃ₐ[K] L) x
  have hc (i : ℕ) : u (p.coeff i) = v (p.coeff i) := by
    obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (p.coeff i)).mpr
      (MulSemiringAction.smul_coeff_charpoly x i)
    rw [← ha, h]
  have he : p.gaussNorm u r = p.gaussNorm v r := by
    simp only [gaussNorm, hc]
  unfold p at he
  rw [orbit_gauss K hu hr, orbit_gauss K hv hr] at he
  by_contra! hn
  apply he.not_lt
  apply Finset.prod_lt_prod₀
  · exact fun _ _ => hr.trans_le (le_max_left _ _)
  · intro a _
    rw [max_eq_left (hb a)]
    exact le_max_left _ _
  · refine ⟨g, Finset.mem_univ _, ?_⟩
    rw [max_eq_left (hb g)]
    exact hn.trans_le (le_max_right _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_galois_conjugate {u v : AbsoluteValue L ℝ}
    (hu : IsNonarchimedean u) (hv : IsNonarchimedean v)
    (h : ∀ a : K, u (algebraMap K L a) = v (algebraMap K L a)) :
    ∃ g : L ≃ₐ[K] L, ∀ x : L, u (g x) = v x := by
  let shift (w : AbsoluteValue L ℝ) (g : L ≃ₐ[K] L) : AbsoluteValue L ℝ :=
    { toFun := fun x => w (g x)
      map_mul' := fun x y => by rw [map_mul, w.map_mul]
      nonneg' := fun x => w.nonneg (g x)
      eq_zero' := fun x => by rw [w.eq_zero, map_eq_zero_iff g g.injective]
      , add_le' := fun x y => by rw [map_add]; exact w.add_le _ _ }
  obtain ⟨f, hf, hs⟩ := exists_distinguishing (Set.range (shift u) ∪ Set.range (shift v))
    ((Set.finite_range _).union (Set.finite_range _))
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ
    (fun g : L ≃ₐ[K] L => u (g f)) Finset.univ_nonempty
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ
    (fun g : L ≃ₐ[K] L => v (g f)) Finset.univ_nonempty
  have he : u (a f) = v (b f) := by
    apply le_antisymm
    · exact orbit_le_of_le hv hu (fun x => (h x).symm) f
        (v.pos (fun hbf => hf (b.injective (hbf.trans (map_zero b).symm))))
        (fun g => hb g (Finset.mem_univ g)) a
    · exact orbit_le_of_le hu hv h f
        (u.pos (fun haf => hf (a.injective (haf.trans (map_zero a).symm))))
        (fun g => ha g (Finset.mem_univ g)) b
  have heq : shift u a = shift v b := hs (Or.inl ⟨a, rfl⟩) (Or.inr ⟨b, rfl⟩) he
  refine ⟨b.symm.trans a, fun x => ?_⟩
  have hx : u (a (b.symm x)) = v (b (b.symm x)) := DFunLike.congr_fun heq (b.symm x)
  rw [b.apply_symm_apply] at hx
  exact hx
end Orbit
end Tree322
namespace Tree322
open Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isClosed_isPoint {k K : Type} [Field k] [Field K] [Algebra k K] (x : Fin 4 → K) :
    IsClosed {w : K → ℝ | IsPoint k x w} := by
  have heq : {w : K → ℝ | IsPoint k x w} =
      {w : K → ℝ | w 0 = 0 ∧ w 1 = 1 ∧ (∀ a, 0 ≤ w a) ∧
        (∀ a b, w (a * b) = w a * w b) ∧
        (∀ a b, w (a + b) ≤ max (w a) (w b)) ∧
        (∀ a : {a : k // a ≠ 0}, w (algebraMap k K a.val) = 1) ∧
        (∀ i, w (x i) ≤ 2) ∧ (∃ i, w (x i) = 2)} := by
    ext w
    constructor
    · intro hw
      obtain ⟨v, hv, rfl⟩ := hw.law
      exact ⟨v.map_zero, v.map_one, v.nonneg, v.map_mul, hv,
        fun a => hw.triv a.val a.property, hw.cap, hw.sat⟩
    · rintro ⟨h0, h1, hn, hm, ha, ht, hc, hs⟩
      have hz : ∀ a, w a = 0 ↔ a = 0 := by
        intro a
        constructor
        · intro h
          by_contra hne
          have he := hm a a⁻¹
          rw [mul_inv_cancel₀ hne, h1, h, zero_mul] at he
          exact one_ne_zero he
        · rintro rfl
          exact h0
      have hadd : ∀ a b, w (a + b) ≤ w a + w b :=
        fun a b => (ha a b).trans (max_le (le_add_of_nonneg_right (hn b))
          (le_add_of_nonneg_left (hn a)))
      let v : AbsoluteValue K ℝ := ⟨⟨w, hm⟩, hn, hz, hadd⟩
      exact ⟨⟨v, ha, rfl⟩, fun a h => ht ⟨a, h⟩, hc, hs⟩
  rw [heq]
  simp only [ofPred_and, ofPred_forall, ofPred_exists]
  refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_
  refine IsClosed.inter (isClosed_eq (continuous_apply 1) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun a =>
    isClosed_le continuous_const (continuous_apply a)) ?_
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b))) ?_
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_le (continuous_apply (a + b)) ((continuous_apply a).max (continuous_apply b))) ?_
  refine IsClosed.inter (isClosed_iInter fun a =>
    isClosed_eq (continuous_apply (algebraMap k K a.val)) continuous_const) ?_
  refine IsClosed.inter (isClosed_iInter fun i =>
    isClosed_le (continuous_apply (x i)) continuous_const) ?_
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (continuous_apply (x i)) continuous_const
end Tree322
namespace Tree322
open Set Filter Topology
noncomputable section
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
variable [Algebra K L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem av_monic_bound (y : L) (hy : IsIntegral K y)
    (w : AbsoluteValue L ℝ) (ha : IsNonarchimedean w) (hyw : 1 < w y) :
    ∃ i ∈ Finset.range (minpoly K y).natDegree,
      w y ≤ w (algebraMap K L ((minpoly K y).coeff i)) := by
  have h := minpoly.aeval K y
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
    (minpoly.monic hy).coeff_natDegree, one_smul, add_eq_zero_iff_eq_neg] at h
  obtain ⟨i, hi, hm⟩ := ha.finset_image_add_of_nonempty
    (fun i => (minpoly K y).coeff i • y ^ i)
    (Finset.nonempty_range_iff.mpr (minpoly.natDegree_pos hy).ne')
  rw [h, w.map_neg, w.map_pow, Algebra.smul_def, w.map_mul, w.map_pow] at hm
  refine ⟨i, hi, le_of_not_gt (fun hlt => ?_)⟩
  have hpos := pow_pos (zero_lt_one.trans hyw) i
  have hlt' := hm.trans_lt (mul_lt_mul_of_pos_right hlt hpos)
  rw [← pow_succ'] at hlt'
  exact (pow_le_pow_right₀ hyw.le (Finset.mem_range.mp hi)).not_gt hlt'
variable [IsScalarTower k K L] [Algebra.IsAlgebraic K L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_bounded (x : Fin 4 → K)
    (u : Ultrafilter (Space k (IsScalarTower.toAlgHom k K L ∘ x))) (v : Space k x)
    (h : Tendsto (res x (IsScalarTower.toAlgHom k K L)) u.1 (𝓝 v))
    (y : L) : ∃ M : ℝ, ∀ᶠ w in u.1, w.val y ≤ M := by
  have hy : IsIntegral K y := (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  let s := Finset.range (minpoly K y).natDegree
  have hs : s.Nonempty := Finset.nonempty_range_iff.mpr (minpoly.natDegree_pos hy).ne'
  let c := fun i => (minpoly K y).coeff i
  let B := s.sup' hs (fun i => av v (c i)) + 1
  have hb : ∀ᶠ w in u.1, ∀ i ∈ s,
      av w (algebraMap K L (c i)) < B := by
    rw [eventually_all_finset]
    intro i hi
    have hlt : av v (c i) < B :=
      lt_of_le_of_lt (Finset.le_sup' (fun j => av v (c j)) hi) (lt_add_one _)
    have ht := ((av_cont (k := k) (x := x) (c i)).tendsto v).comp h
    have he := ht.eventually (gt_mem_nhds hlt)
    simpa only [Function.comp_apply, res_av, IsScalarTower.toAlgHom_apply] using he
  refine ⟨max 1 B, hb.mono fun w hw => ?_⟩
  rw [← av_eq]
  rcases le_or_gt (av w y) 1 with hle | hgt
  · exact hle.trans (le_max_left _ _)
  obtain ⟨i, hi, hm⟩ := av_monic_bound y hy (av w) (av_nonarch w) hgt
  exact (hm.trans (hw i hi).le).trans (le_max_right _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_proper (x : Fin 4 → K) :
    IsProperMap (res x (IsScalarTower.toAlgHom k K L)) := by
  refine isProperMap_iff_ultrafilter_of_t2.mpr ⟨res_cont _ _, ?_⟩
  intro u v h
  let z := IsScalarTower.toAlgHom k K L ∘ x
  have ht : ∀ y : L, ∃ a : ℝ,
      Tendsto (fun w : Space k z => w.val y) u.1 (𝓝 a) := by
    intro y
    obtain ⟨M, hm⟩ := res_bounded x u v h y
    let e := fun w : Space k z => w.val y
    have he : Icc 0 M ∈ u.map e := by
      apply Ultrafilter.mem_map.mpr
      exact hm.mono (fun w hw =>
        show e w ∈ Icc 0 M from ⟨by dsimp [e]; rw [← av_eq]; exact (av w).nonneg y, hw⟩)
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map e) he
    exact ⟨a, ha⟩
  choose g hg using ht
  have hg' : Tendsto (fun w : Space k z => w.val) u.1 (𝓝 g) :=
    tendsto_pi_nhds.mpr hg
  have hp : IsPoint k z g :=
    (isClosed_isPoint (k := k) z).mem_of_tendsto hg' (Eventually.of_forall fun w => w.property)
  refine ⟨⟨g, hp⟩, ?_⟩
  exact tendsto_id'.mp (tendsto_subtype_rng.mpr hg')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_closed (x : Fin 4 → K) :
    IsClosedMap (res x (IsScalarTower.toAlgHom k K L)) :=
  (res_proper x).isClosedMap
end
end Tree322
namespace Tree322
open Set
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covering_of_finite_orbits {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite I] {f : X → Y} (e : I → X ≃ₜ X)
    (hc : Continuous f) (hs : Function.Surjective f) (hcl : IsClosedMap f)
    (horbit : ∀ u v, f u = f v ↔ ∃ i, e i u = v) : Covering f := by
  refine ⟨hc, hs, ?_, hcl, ?_⟩
  · intro U hU
    apply (hcl.isQuotientMap hc hs).isOpen_preimage.mp
    have hsat : f ⁻¹' (f '' U) = ⋃ i, e i '' U := by
      ext v
      constructor
      · rintro ⟨u, hu, huv⟩
        obtain ⟨i, hi⟩ := (horbit u v).mp huv
        exact mem_iUnion.mpr ⟨i, u, hu, hi⟩
      · intro hv
        obtain ⟨i, u, hu, hi⟩ := mem_iUnion.mp hv
        exact ⟨u, hu, (horbit u v).mpr ⟨i, hi⟩⟩
    rw [hsat]
    exact isOpen_iUnion fun i => (e i).isOpen_image.mpr hU
  · intro y
    obtain ⟨u, rfl⟩ := hs y
    apply (finite_range fun i => e i u).subset
    intro v hv
    change f v = f u at hv
    exact (horbit u v).mp hv.symm
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isPoint_comp_aut {z : Fin 4 → L} (g : L ≃+* L)
    (hfix : ∀ i, g (z i) = z i)
    (hbase : ∀ a, g a ∈ range (algebraMap k L) ↔ a ∈ range (algebraMap k L))
    (v : Space k z) : IsPoint k z (v.val ∘ g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(av v).comp g.toRingHom.injective, ?_, ?_⟩
    · intro a b
      change av v (g (a + b)) ≤ max (av v (g a)) (av v (g b))
      rw [map_add]
      exact av_nonarch v _ _
    · exact funext fun a => av_eq v (g a)
  · intro a ha
    obtain ⟨b, hb⟩ := (hbase (algebraMap k L a)).mpr ⟨a, rfl⟩
    have hbn : b ≠ 0 := by
      intro he
      rw [he, map_zero] at hb
      exact ((map_ne_zero g).mpr ((map_ne_zero (algebraMap k L)).mpr ha)) hb.symm
    rw [Function.comp_apply, ← hb]
    exact v.property.triv b hbn
  · intro i
    rw [Function.comp_apply, hfix]
    exact v.property.cap i
  · obtain ⟨i, hi⟩ := v.property.sat
    exact ⟨i, by rw [Function.comp_apply, hfix, hi]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def spaceAut (k : Type) [Field k] [Algebra k L] (z : Fin 4 → L) (g : L ≃+* L)
    (hfix : ∀ i, g (z i) = z i)
    (hbase : ∀ a, g a ∈ range (algebraMap k L) ↔ a ∈ range (algebraMap k L)) :
    Space k z ≃ₜ Space k z where
  toFun v := ⟨v.val ∘ g, isPoint_comp_aut g hfix hbase v⟩
  invFun v := ⟨v.val ∘ g.symm, isPoint_comp_aut g.symm
    (fun i => g.symm_apply_eq.mpr (hfix i).symm)
    (fun a => by simpa only [RingEquiv.apply_symm_apply] using (hbase (g.symm a)).symm) v⟩
  left_inv v := Subtype.ext (funext fun a => congrArg v.val (g.apply_symm_apply a))
  right_inv v := Subtype.ext (funext fun a => congrArg v.val (g.symm_apply_apply a))
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun a =>
      (continuous_apply (g a)).comp (continuous_subtype_val (p := IsPoint k z))
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact continuous_pi fun a =>
      (continuous_apply (g.symm a)).comp (continuous_subtype_val (p := IsPoint k z))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spaceAut_val {z : Fin 4 → L} (g : L ≃+* L)
    (hfix : ∀ i, g (z i) = z i)
    (hbase : ∀ a, g a ∈ range (algebraMap k L) ↔ a ∈ range (algebraMap k L))
    (v : Space k z) (a : L) : (spaceAut k z g hfix hbase v).val a = v.val (g a) := rfl
variable [Algebra K L] [IsScalarTower k K L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def galoisSpaceAut (k : Type) [Field k] [Algebra k K] [Algebra k L] [IsScalarTower k K L]
    (x : Fin 4 → K) (g : L ≃ₐ[K] L) :
    Space k (IsScalarTower.toAlgHom k K L ∘ x) ≃ₜ Space k (IsScalarTower.toAlgHom k K L ∘ x) := by
  refine spaceAut k _ g.toRingEquiv (fun i => g.commutes (x i)) ?_
  have h : ∀ b : k, g (algebraMap k L b) = algebraMap k L b := by
    intro b
    rw [IsScalarTower.algebraMap_apply k K L]
    exact g.commutes _
  intro a
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, g.injective ((h b).trans hb)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b, (h b).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_covering_of_conj [FiniteDimensional K L] (x : Fin 4 → K)
    (hs : Function.Surjective (res x (IsScalarTower.toAlgHom k K L)))
    (hcl : IsClosedMap (res x (IsScalarTower.toAlgHom k K L)))
    (hconj : ∀ u v : AbsoluteValue L ℝ, IsNonarchimedean u → IsNonarchimedean v →
      (∀ a, u (algebraMap K L a) = v (algebraMap K L a)) →
      ∃ g : L ≃ₐ[K] L, ∀ a, u (g a) = v a) :
    Covering (res x (IsScalarTower.toAlgHom k K L)) := by
  refine covering_of_finite_orbits (galoisSpaceAut k x) (res_cont _ _) hs hcl ?_
  intro u v
  constructor
  · intro huv
    obtain ⟨g, hg⟩ := hconj (av u) (av v) (av_nonarch u) (av_nonarch v)
      (fun a => by
        rw [av_eq, av_eq]
        exact congrArg (fun w : Space k x => w.val a) huv)
    refine ⟨g, Subtype.ext (funext fun a => ?_)⟩
    change u.val (g a) = v.val a
    simpa only [av_eq] using hg a
  · rintro ⟨g, rfl⟩
    refine Subtype.ext (funext fun a => ?_)
    change u.val (algebraMap K L a) = u.val (g (algebraMap K L a))
    rw [g.commutes]
end
end Tree322
namespace Tree322
open Set
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covering_descend {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y → Z} {g : X → Y}
    (hf : Continuous f) (hg : Continuous g) (hs : Function.Surjective g)
    (h : Covering (f ∘ g)) : Covering f := by
  refine ⟨hf, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, hx⟩ := h.onto z
    exact ⟨g x, hx⟩
  · intro U hU
    have H := h.op (g ⁻¹' U) (hU.preimage hg)
    rwa [image_comp, image_preimage_eq U hs] at H
  · intro U hU
    have H := h.cl (g ⁻¹' U) (hU.preimage hg)
    rwa [image_comp, image_preimage_eq U hs] at H
  · intro z
    have H := (h.fin z).image g
    rwa [preimage_comp, image_preimage_eq _ hs] at H
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_surj [Algebra.IsAlgebraic K L] (x : Fin 4 → K)
    (hext : ∀ (A B : Type) [Field A] [Field B] [Algebra A B] [Algebra.IsAlgebraic A B]
      (v : AbsoluteValue A ℝ), IsNonarchimedean v →
        ∃ w : AbsoluteValue B ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap A B a) = v a) :
    Function.Surjective (res x (IsScalarTower.toAlgHom k K L)) := by
  intro v
  obtain ⟨w, hw, he⟩ := hext K L (av v) (av_nonarch v)
  have h : ∀ a, w (algebraMap K L a) = v.val a := fun a => (he a).trans (av_eq v a)
  refine ⟨⟨⇑w, ⟨⟨w, hw, rfl⟩, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro a ha
    rw [IsScalarTower.algebraMap_apply k K L, h]
    exact v.property.triv a ha
  · intro i
    change w (algebraMap K L (x i)) ≤ 2
    rw [h]
    exact v.property.cap i
  · obtain ⟨i, hi⟩ := v.property.sat
    exact ⟨i, (h (x i)).trans hi⟩
  · exact Subtype.ext (funext h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_cover [CharZero k] [FiniteDimensional K L] (x : Fin 4 → K)
    (hgal : ∀ (M : Type) [Field M] [Algebra k M] [Algebra K M] [IsScalarTower k K M]
      [FiniteDimensional K M] [IsGalois K M], Covering (res x (IsScalarTower.toAlgHom k K M)))
    (hext : ∀ (A B : Type) [Field A] [Field B] [Algebra A B] [Algebra.IsAlgebraic A B]
      (v : AbsoluteValue A ℝ), IsNonarchimedean v →
        ∃ w : AbsoluteValue B ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap A B a) = v a) :
    Covering (res x (IsScalarTower.toAlgHom k K L)) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let φ := IsAlgClosed.lift (M := AlgebraicClosure K) (R := K) (S := L)
  letI : Algebra L (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  letI : IsScalarTower K L (AlgebraicClosure K) := IsScalarTower.of_algHom φ
  let M := ↥(IntermediateField.normalClosure K L (AlgebraicClosure K))
  letI : Algebra k M := ((algebraMap K M).comp (algebraMap k K)).toAlgebra
  letI : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply k K M, IsScalarTower.algebraMap_apply k K L,
      IsScalarTower.algebraMap_apply K L M]
  letI : FiniteDimensional L M := FiniteDimensional.right K L M
  have H := hgal M
  let i := IsScalarTower.toAlgHom k K L
  let j := IsScalarTower.toAlgHom k L M
  have hc : IsScalarTower.toAlgHom k K M = j.comp i :=
    AlgHom.ext (fun a => IsScalarTower.algebraMap_apply K L M a)
  rw [hc] at H
  exact covering_descend (res_cont x i) (res_cont (i ∘ x) j)
    (res_surj (k := k) (L := M) (i ∘ x) hext) H
end Tree322
namespace Tree322
open Set
open scoped unitInterval
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rays_upTree {X : Type} [TopologicalSpace X] [T2Space X]
    (o : X) (P : ∀ x : X, Path x o)
    (h : ∀ x (r s : I), P (P x r) s = P x (max r s))
    (cut : ∀ (x : X) (r : I), x ≠ P x r → P x r ≠ o →
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ insert (P x r) U ∧
        ∀ y ∈ U, ∃ t : I, P y t = P x r) :
    Nonempty (UpTree X) := by
  let R : X → X → Prop := fun x y => ∃ r : I, P x r = y
  have hmono (x : X) {r s : I} (hrs : r ≤ s) : R (P x r) (P x s) :=
    ⟨s, by rw [h, max_eq_right hrs]⟩
  have hanti {x y : X} (hxy : R x y) (hyx : R y x) : x = y := by
    obtain ⟨r, hr⟩ := hxy
    obtain ⟨s, hs⟩ := hyx
    have he : P x (max r s) = x := by rw [← h, hr, hs]
    calc
      x = P x (max r s) := he.symm
      _ = P (P x (max r s)) r := by rw [h, max_eq_left (le_max_left r s)]
      _ = y := by rw [he, hr]
  have common (x y : X) : ∃ p, R x p ∧ R y p ∧ ∀ z, R x z → R y z → R p z := by
    have hc : IsCompact ((P x) ⁻¹' range (P y)) :=
      ((isCompact_range (P y).continuous).isClosed.preimage (P x).continuous).isCompact
    obtain ⟨r, hr⟩ := hc.exists_isLeast ⟨1, 1, (P y).target.trans (P x).target.symm⟩
    refine ⟨P x r, ⟨r, rfl⟩, hr.1, ?_⟩
    rintro _ ⟨s, rfl⟩ hy
    exact hmono x (hr.2 hy)
  choose m hm using common
  refine ⟨{
    R := R
    refl := fun x => ⟨0, (P x).source⟩
    trans := ?_
    anti := fun h₁ h₂ => hanti h₁ h₂
    comp := ?_
    meet := m
    left := fun x y => (hm x y).1
    right := fun x y => (hm x y).2.1
    least := fun {x y z} => (hm x y).2.2 z
    path := ?_
    cut := ?_
  }⟩
  · rintro x _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨max r s, (h x r s).symm⟩
  · rintro x _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact (le_total r s).imp (hmono x) (hmono x)
  · rintro x _ ⟨r, rfl⟩
    let q : Path x (P x r) := {
      toFun := fun t => P x (min t r)
      continuous_toFun := (P x).continuous.comp (continuous_id.min continuous_const)
      source' := by rw [min_eq_left unitInterval.nonneg', (P x).source]
      target' := by rw [min_eq_right unitInterval.le_one']
    }
    refine ⟨q, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨⟨min t r, rfl⟩, hmono x (min_le_right t r)⟩
    · rintro _ ⟨⟨s, rfl⟩, hs⟩
      refine ⟨s, ?_⟩
      change P x (min s r) = P x s
      rcases le_total s r with hsr | hrs
      · rw [min_eq_left hsr]
      · rw [min_eq_right hrs]
        exact hanti (hmono x hrs) hs
  · rintro x _ z ⟨r, rfl⟩ hz hx hne
    refine cut x r hx ?_
    intro he
    exact hne (hanti hz ⟨1, (P z).target.trans he.symm⟩)
end Tree322
namespace Tree322
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_extends (A B : Type) [Field A] [Field B] [Algebra A B]
    [Algebra.IsAlgebraic A B] (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v) :
    ∃ w : AbsoluteValue B ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap A B a) = v a := by
  obtain ⟨V, hV⟩ := exists_valuationSubring_of_nonarchimedean A B v hv
  obtain ⟨w, hw, h, _⟩ := val_ext v hv V hV
  exact ⟨w,hw,h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem covering {k K L : Type} [Field k] [CharZero k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] (x : Fin 4 → K) :
    Covering (res x (IsScalarTower.toAlgHom k K L)) := by
  refine res_cover x ?_ norm_extends
  intro M _ _ _ _ _ _
  refine res_covering_of_conj x (res_surj x norm_extends) (res_closed x) ?_
  intro u v hu hv h
  exact exists_galois_conjugate hu hv h
end Tree322
namespace Tree322
open Set Polynomial
noncomputable section
variable {k M : Type} [Field k] [Field M] [Algebra k M] {c : M}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chart_aeval (v : AbsoluteValue M ℝ) (hv : IsNonarchimedean v)
    (ht : ∀ a : k, a ≠ 0 → v (algebraMap k M a) = 1) (hc : v c = 2)
    (p : k[X]) (hp : p ≠ 0) : v (aeval c p) = 2 ^ p.natDegree := by
  induction p using Polynomial.recOnHorner with
  | M0 => exact (hp rfl).elim
  | MC p a h0 ha ih =>
    by_cases h : p = 0
    · rw [h, zero_add, aeval_C, ht a ha, natDegree_C, pow_zero]
    have hd : p.natDegree ≠ 0 := by
      intro hd
      exact h ((eq_C_of_natDegree_eq_zero hd).trans (by rw [h0, map_zero]))
    have hlt : v (algebraMap k M a) < v (aeval c p) := by
      rw [ht a ha, ih h]
      exact one_lt_pow₀ (by norm_num) hd
    rw [map_add, aeval_C, hv.add_eq_left_of_lt v.map_neg hlt, ih h, natDegree_add_C]
  | MX p h ih =>
    rw [map_mul, aeval_X, map_mul, ih h, hc, natDegree_mul_X h, pow_succ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chart_point_eq (v w : Space k (fun _ : Fin 4 => c))
    (y : M) (hy : y ∈ IntermediateField.adjoin k {c}) : v.val y = w.val y := by
  have sat (u : Space k (fun _ : Fin 4 => c)) : av u c = 2 := by
    obtain ⟨_, h⟩ := u.property.sat
    exact (av_eq u c).trans h
  have hev (u : Space k (fun _ : Fin 4 => c)) (p : k[X]) (hp : p ≠ 0) :
      av u (aeval c p) = 2 ^ p.natDegree :=
    chart_aeval _ (av_nonarch u) (fun a ha => (av_eq u _).trans (u.property.triv a ha))
      (sat u) p hp
  have heq (p : k[X]) : av v (aeval c p) = av w (aeval c p) := by
    by_cases hp : p = 0
    · rw [hp, map_zero, map_zero, map_zero]
    exact (hev v p hp).trans (hev w p hp).symm
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff k y).mp hy
  rw [← av_eq, ← av_eq, map_div₀, map_div₀, heq p, heq q]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chart_space_finite [CharZero k] (hthin : Thin k M) (c : M) :
    Finite (Space k (fun _ : Fin 4 => c)) := by
  rcases isEmpty_or_nonempty (Space k (fun _ : Fin 4 => c)) with h | h
  · exact Finite.of_injective (fun _ => ()) (fun a => (h.false a).elim)
  obtain ⟨v⟩ := h
  have htr : Transcendental k c := by
    rintro ⟨p, hp, hz⟩
    obtain ⟨_, hs⟩ := v.property.sat
    have h := chart_aeval (av v) (av_nonarch v)
      (fun (a : k) ha => (av_eq v _).trans (v.property.triv a ha))
      ((av_eq v c).trans hs) p hp
    rw [hz, map_zero] at h
    exact (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) h.symm
  let K := IntermediateField.adjoin k {c}
  let _ : FiniteDimensional K M := hthin c htr
  let x : Fin 4 → K := fun _ => ⟨c, IntermediateField.mem_adjoin_simple_self k c⟩
  let i := IsScalarTower.toAlgHom k K M
  have hf := (covering (k := k) (L := M) x).fin (res x i v)
  apply Finite.of_finite_univ
  refine hf.subset ?_
  intro w _
  change res x i w = res x i v
  exact Subtype.ext (funext fun y => chart_point_eq w v y.val y.property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chart_finite_of_space (h : Finite (Space k (fun _ : Fin 4 => c))) :
    Set.Finite {v : M → ℝ | IsAbs v ∧
      (∀ a : k, a ≠ 0 → v (algebraMap k M a) = 1) ∧ v c = 2} := by
  apply (Set.finite_range (fun v : Space k (fun _ : Fin 4 => c) => v.val)).subset
  rintro v ⟨hv, ht, hc⟩
  exact ⟨⟨v, hv, ht, fun _ => hc.le, 0, hc⟩, rfl⟩
variable [CharZero k]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chart_finite (hthin : Thin k M) (c : M) :
    Set.Finite {v : M → ℝ | IsAbs v ∧
      (∀ a : k, a ≠ 0 → v (algebraMap k M a) = 1) ∧ v c = 2} :=
  chart_finite_of_space (chart_space_finite hthin c)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem chart_finite_ext (E : Type) [Field E] [Algebra M E] [Algebra k E]
    [IsScalarTower k M E] [FiniteDimensional M E] (hthin : Thin k M) (c : M) :
    Set.Finite {v : E → ℝ | IsAbs v ∧
      (∀ a : k, a ≠ 0 → v (algebraMap k E a) = 1) ∧ v (algebraMap M E c) = 2} := by
  let x : Fin 4 → M := fun _ => c
  let i := IsScalarTower.toAlgHom k M E
  have hf : (Set.univ : Set (Space k x)).Finite :=
    Set.finite_univ_iff.mpr (chart_space_finite hthin c)
  have hp : ((res x i) ⁻¹' Set.univ).Finite :=
    hf.preimage' (fun u _ => (covering (k := k) (L := E) x).fin u)
  rw [Set.preimage_univ] at hp
  exact chart_finite_of_space (Finite.of_finite_univ hp)
end
end Tree322
namespace Tree322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gauss_shift {E : Type} [Field E] {w : AbsoluteValue E ℝ} {r : ℝ} {x a : E}
    (hw : IsNonarchimedean w) (hr : 0 ≤ r) (hxa : w (x - a) ≤ r) (P : E[X]) :
    (taylor x P).gaussNorm w r = (taylor a P).gaussNorm w r := by
  have hn := isNonarchimedean_gaussNorm w hw hr
  have contract (d : E) (hd : w d ≤ r) (q : E[X]) :
      (taylor d q).gaussNorm w r ≤ q.gaussNorm w r := by
    have hlin : (X + C d).gaussNorm w r ≤ r := by
      refine (hn X (C d)).trans (max_le ?_ ?_)
      · rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_mul, pow_one]
      · rwa [gaussNorm_C]
    have hp (n : ℕ) : ((X + C d) ^ n).gaussNorm w r ≤ r ^ n := by
      induction n with
      | zero => rw [pow_zero, pow_zero, ← C_1, gaussNorm_C, map_one]
      | succ n ih =>
        rw [pow_succ, pow_succ]
        exact (gaussNorm_mul_le w hw _ _ hr).trans
          (mul_le_mul ih hlin (gaussNorm_nonneg w _ hr) (pow_nonneg hr n))
    by_cases hq : q = 0
    · simp [hq]
    rw [taylor_apply, comp_eq_sum_left, Polynomial.sum_def]
    obtain ⟨i, _, hi⟩ := hn.finset_image_add_of_nonempty
      (fun i => C (q.coeff i) * (X + C d) ^ i) (support_nonempty.mpr hq)
    refine hi.trans ((gaussNorm_mul_le w hw _ _ hr).trans ?_)
    rw [gaussNorm_C]
    exact (mul_le_mul_of_nonneg_left (hp i) (w.nonneg _)).trans (q.le_gaussNorm w hr i)
  have hax : w (a - x) ≤ r := by rw [← neg_sub x a, w.map_neg]; exact hxa
  apply le_antisymm
  · simpa only [taylor_taylor, sub_add_cancel] using contract (x - a) hxa (taylor a P)
  · simpa only [taylor_taylor, sub_add_cancel] using contract (a - x) hax (taylor x P)
end Tree322
namespace Tree322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_disk {E : Type} [Field E] {w : AbsoluteValue E ℝ}
    (hw : IsNonarchimedean w) {r : ℝ} (hr : 0 ≤ r) (x : E) (P : E[X])
    (hsplit : P.Splits) (hlt : w (P.eval x) < (Polynomial.taylor x P).gaussNorm w r) :
    ∃ a ∈ P.roots, w (x - a) < r := by
  have hmul (p q : E[X]) (hp : (taylor x p).gaussNorm w r ≤ w (p.eval x))
      (hq : (taylor x q).gaussNorm w r ≤ w (q.eval x)) :
      (taylor x (p * q)).gaussNorm w r ≤ w ((p * q).eval x) := by
    rw [taylor_mul, eval_mul, map_mul]
    exact (gaussNorm_mul_le w hw _ _ hr).trans
      (mul_le_mul hp hq (gaussNorm_nonneg w _ hr) (w.nonneg _))
  have hX : (X : E[X]).gaussNorm w r = r := by
    rw [← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_mul, pow_one]
  have hprod (s : Multiset E) (hs : ∀ a ∈ s, r ≤ w (x - a)) :
      (taylor x (s.map (X - C ·)).prod).gaussNorm w r ≤
        w ((s.map (X - C ·)).prod.eval x) := by
    induction s using Multiset.induction_on with
    | empty => rw [Multiset.map_zero, Multiset.prod_zero, taylor_one, gaussNorm_C, eval_one]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      apply hmul
      · rw [map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub, eval_sub, eval_X, eval_C]
        refine (isNonarchimedean_gaussNorm w hw hr _ _).trans ?_
        rw [hX, gaussNorm_C, max_eq_right (hs a (Multiset.mem_cons_self _ _))]
      · exact ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
  by_contra h
  push Not at h
  apply hlt.not_ge
  rw [hsplit.eq_prod_roots]
  exact hmul _ _ (by rw [taylor_C, gaussNorm_C, eval_C]) (hprod P.roots h)
end Tree322
namespace Tree322
open Polynomial
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem disk_gauss_map {A B : Type} [Field A] [Field B] (f : A →+* B)
    {u : AbsoluteValue A ℝ} {w : AbsoluteValue B ℝ}
    (he : ∀ t, w (f t) = u t) {r : ℝ} (hr : 0 ≤ r) (q : A[X]) :
    (q.map f).gaussNorm w r = q.gaussNorm u r := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := (q.map f).exists_eq_gaussNorm w r
    rw [hi, coeff_map, he]
    exact q.le_gaussNorm u hr i
  · obtain ⟨i, hi⟩ := q.exists_eq_gaussNorm u r
    rw [hi, ← he, ← coeff_map]
    exact (q.map f).le_gaussNorm w hr i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem polyT_disk {M E : Type} [Field M] [Field E] [Algebra M E] [FiniteDimensional M E]
    (p : M[X]) (hs : (p.map (algebraMap M E)).Splits) {v : PolVal M} (hv : IsAbs v)
    {r : ℝ} (hr : 0 ≤ r) (hlt : v (emb p) < polyT v r p) :
    ∃ w : AbsoluteValue E ℝ, IsNonarchimedean w ∧
      (∀ c : M, w (algebraMap M E c) = v (RatFunc.C c)) ∧
      ∃ a ∈ (p.map (algebraMap M E)).roots, ∀ q : M[X],
        polyT v r q = (taylor a (q.map (algebraMap M E))).gaussNorm w r := by
  obtain ⟨u, hu, rfl⟩ := hv
  let Ω := AlgebraicClosure (RatFunc M)
  let ι : RatFunc M →+* Ω := algebraMap _ _
  obtain ⟨W, hW, he⟩ := norm_extends (RatFunc M) Ω u hu
  letI : Algebra M Ω := (ι.comp RatFunc.C).toAlgebra
  let j : E →ₐ[M] Ω := IsAlgClosed.lift
  let f : E →+* Ω := j.toRingHom
  have comm (c : M) : f (algebraMap M E c) = ι (RatFunc.C c) := j.commutes c
  have maps (q : M[X]) :
      (q.map (algebraMap M E)).map f = (q.map RatFunc.C).map ι := by
    rw [map_map, map_map, show f.comp (algebraMap M E) = ι.comp RatFunc.C from RingHom.ext comm]
  let x := ι RatFunc.X
  have hx (q : M[X]) :
      (taylor x ((q.map (algebraMap M E)).map f)).gaussNorm W r = polyT u r q := by
    rw [maps, polyT_gauss]
    change (taylor (ι RatFunc.X) _).gaussNorm W r = _
    rw [← map_taylor]
    exact disk_gauss_map ι (u := u) (w := W) he hr _
  have evalx : W (((p.map (algebraMap M E)).map f).eval x) = u (emb p) := by
    rw [maps]
    change W (((p.map RatFunc.C).map ι).eval (ι RatFunc.X)) = _
    rw [eval_map_apply, ← RatFunc.algebraMap_eq_C, eval_map_algebraMap,
      RatFunc.aeval_X_left_eq_algebraMap]
    exact he _
  obtain ⟨b, hb, hb'⟩ := root_disk hW hr x _ (hs.map f) (by rw [evalx, hx]; exact hlt)
  rw [hs.roots_map f, Multiset.mem_map] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  let w : AbsoluteValue E ℝ := W.comp f.injective
  refine ⟨w, ?_, ?_, a, ha, ?_⟩
  · intro y z
    change W (f (y + z)) ≤ max (W (f y)) (W (f z))
    rw [map_add]
    exact hW _ _
  · intro c
    change W (f (algebraMap M E c)) = _
    rw [comm]
    exact he _
  · intro q
    rw [← hx, gauss_shift hW hr hb'.le, ← map_taylor]
    exact disk_gauss_map f (u := w) (w := W) (fun _ => rfl) hr _
end Tree322
namespace Tree322
open Polynomial Set Filter Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_trim {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k]
    (hthin : Thin k M) (c : M) (p : M[X]) {r : ℝ} (hr : 0 ≤ r) :
    Set.Finite ((fun v => trim v r) '' {v : PolVal M | Chart k c v ∧ v (emb p) < polyT v r p}) := by
  let E := p.SplittingField
  have hs : (p.map (algebraMap M E)).Splits := SplittingField.splits p
  have hwf := (chart_finite_ext E hthin c).preimage
    (f := fun w : AbsoluteValue E ℝ => ⇑w)
    (fun _ _ _ _ h => AbsoluteValue.ext (congrFun h))
  have haf := (p.map (algebraMap M E)).roots.finite_toSet
  let norm (w : AbsoluteValue E ℝ) (a : E) (q : M[X]) :=
    (taylor a (q.map (algebraMap M E))).gaussNorm w r
  let F (w : AbsoluteValue E ℝ) (a : E) : PolVal M :=
    fun x => norm w a x.num / norm w a x.denom
  apply (hwf.image2 F haf).subset
  rintro _ ⟨v, ⟨⟨hv, ht, hc⟩, hlt⟩, rfl⟩
  obtain ⟨w, hw, he, a, ha, hq⟩ := polyT_disk p hs hv hr hlt
  refine ⟨w, ⟨⟨w, hw, rfl⟩, ?_, (he c).trans hc⟩, a, ha, ?_⟩
  · intro b hb
    change w (algebraMap k E b) = 1
    rw [IsScalarTower.algebraMap_apply k M E, he]
    exact ht b hb
  · funext x
    exact congrArg₂ (· / ·) (hq x.num).symm (hq x.denom).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_ne_exists_poly {M : Type} [Field M] {v : PolVal M} (hv : IsAbs v)
    {r : ℝ} (hr : 0 ≤ r) (hne : trim v r ≠ v) :
    ∃ p : M[X], v (emb p) < polyT v r p := by
  by_contra! h
  have he (p : M[X]) : polyT v r p = v (emb p) := by
    refine le_antisymm (h p) ?_
    rw [← trim_emb hv hr]
    exact le_trim hv hr p
  apply hne
  funext x
  rw [trim, he, he]
  obtain ⟨w, _, rfl⟩ := hv
  rw [← map_div₀, show emb x.num / emb x.denom = x from RatFunc.num_div_denom x]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_eventually_eq {k M : Type} [Field k] [Field M] [Algebra k M] [CharZero k]
    (hthin : Thin k M) {c : M} {v : PolVal M} (hv : Chart k c v)
    {r : ℝ} (hr : 0 ≤ r) (hne : trim v r ≠ v) :
    ∀ᶠ w in 𝓝[{w : PolVal M | Chart k c w}] v, trim w r = trim v r := by
  obtain ⟨p, hp⟩ := trim_ne_exists_poly hv.1 hr hne
  let S := {w : PolVal M | Chart k c w}
  let f : PolVal M → PolVal M := fun w => trim w r
  let T := f '' {w : PolVal M | Chart k c w ∧ w (emb p) < polyT w r p}
  have ht : T.Finite := finite_trim hthin c p hr
  have hc : ContinuousOn f S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_trim (v := fun w : S => w.val) (fun w => w.property.1)
      continuous_subtype_val (R := fun _ => r) (fun _ => hr) continuous_const
  have hmem : (T \ {f v})ᶜ ∈ 𝓝 (f v) :=
    ht.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  have havoid : ∀ᶠ w in 𝓝[S] v, f w ∈ (T \ {f v})ᶜ :=
    (hc v hv).tendsto hmem
  have hpc : Continuous (fun w : PolVal M => polyT w r p) :=
    continuous_polyT continuous_id continuous_const p
  have hstrict : ∀ᶠ w in 𝓝 v, w (emb p) < polyT w r p :=
    (continuous_apply (emb p)).continuousAt.eventually_lt hpc.continuousAt hp
  filter_upwards [havoid, hstrict.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with w hw hwp hwS
  by_contra hn
  exact hw ⟨⟨w, ⟨hwS, hwp⟩, rfl⟩, hn⟩
end Tree322
namespace Tree322
open Polynomial Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_sup_top {ι : Type} {s : Finset ι} (hs : s.Nonempty) (a : ι → ℝ)
    (d : ι → ℕ) (j : ι) (hj : j ∈ s) (ha : 0 < a j)
    (hd : ∀ i ∈ s, d i ≤ d j) (hm : ∀ i ∈ s, d i = d j → a i ≤ a j) :
    ∀ᶠ r : ℝ in atTop,
      s.sup' hs (fun i => a i * r ^ d i) = a j * r ^ d j := by
  have h : ∀ᶠ r : ℝ in atTop, ∀ i ∈ s, a i * r ^ d i ≤ a j * r ^ d j := by
    apply (eventually_all_finset s).mpr
    intro i hi
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (a i / a j)]
      with r hr hq
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    rcases (hd i hi).lt_or_eq with hlt | he
    · calc
        a i * r ^ d i ≤ (r * a j) * r ^ d i :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hq) (pow_nonneg hr0 _)
        _ = a j * r ^ (d i + 1) := by rw [pow_succ]; ring
        _ ≤ a j * r ^ d j :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hlt) ha.le
    · rw [he]
      exact mul_le_mul_of_nonneg_right (hm i hi he) (pow_nonneg hr0 _)
  filter_upwards [h] with r hr
  exact le_antisymm (Finset.sup'_le hs _ hr)
    (Finset.le_sup' (fun i => a i * r ^ d i) hj)
variable {M : Type} [Field M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_poly_top (w : AbsoluteValue (RatFunc M) ℝ) (p : M[X]) :
    ∀ᶠ r : ℝ in atTop, polyT w r p =
      w (RatFunc.C p.leadingCoeff) * r ^ p.natDegree := by
  by_cases hp : p = 0
  · simp [hp, polyT]
  let q := Polynomial.taylor RatFunc.X (p.map RatFunc.C)
  have hq : q ≠ 0 := (taylor_eq_zero _ _).not.mpr (Polynomial.map_ne_zero hp)
  have hs := support_nonempty.mpr hq
  have h := tl_sup_top hs (fun i => w (q.coeff i)) (fun i => i) q.natDegree
    (natDegree_mem_support_of_nonzero hq)
    (w.pos (leadingCoeff_ne_zero.mpr hq))
    (fun i hi => le_natDegree_of_mem_supp i hi)
    (fun i _ he => by rw [he])
  filter_upwards [h] with r hr
  rw [polyT_gauss, gaussNorm, dite_eq_left hs, hr, coeff_natDegree]
  simp only [q, leadingCoeff_taylor, leadingCoeff_map,
    natDegree_taylor, natDegree_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_trim_emb_top (w : AbsoluteValue (RatFunc M) ℝ) (p : M[X]) :
    ∀ᶠ r : ℝ in atTop, trim w r (emb p) =
      w (RatFunc.C p.leadingCoeff) * r ^ p.natDegree := by
  filter_upwards [tl_poly_top w p, tl_poly_top w 1] with r hr h1
  rw [trim, emb, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, hr, h1]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_degree_pos (P : Fin 4 → M[X]) (hp : climbs P) :
    0 < Finset.univ.sup (fun i => (P i).natDegree) := by
  obtain ⟨i, hi⟩ := hp
  exact lt_of_lt_of_le hi (Finset.le_sup (f := fun j => (P j).natDegree) (Finset.mem_univ i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_size_top (w : AbsoluteValue (RatFunc M) ℝ) (P : Fin 4 → M[X]) (hp : climbs P) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ r : ℝ in atTop,
      sizeV P (trim w r) = c * r ^ (Finset.univ.sup (fun i => (P i).natDegree)) := by
  let d := fun i => (P i).natDegree
  let a := fun i => w (RatFunc.C (P i).leadingCoeff)
  let s := Finset.univ.filter (fun i => d i = Finset.univ.sup d)
  have hs : s.Nonempty := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty d
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image s a hs
  have hd := (Finset.mem_filter.mp hj).2
  have hjp : P j ≠ 0 := by
    have h : 0 < d j := hd.symm ▸ tl_degree_pos P hp
    intro hj0
    simp [d, hj0] at h
  have ha : 0 < a j := w.pos ((map_eq_zero_iff RatFunc.C RatFunc.C_injective).not.mpr
    (leadingCoeff_ne_zero.mpr hjp))
  refine ⟨a j, ha, ?_⟩
  have he := tl_sup_top Finset.univ_nonempty a d j (Finset.mem_univ j) ha
    (fun i hi => (Finset.le_sup (f := d) hi).trans hd.ge)
    (fun i hi hij => hm i (Finset.mem_filter.mpr ⟨hi, hij.trans hd⟩))
  have hall : ∀ᶠ r : ℝ in atTop, ∀ i, trim w r (emb (P i)) = a i * r ^ d i :=
    eventually_all.mpr fun i => tl_trim_emb_top w (P i)
  filter_upwards [he, hall] with r hr ht
  rw [sizeV, funext ht, hr, hd]
end
end Tree322
namespace Tree322
open Polynomial Filter
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_log_top {f : ℝ → ℝ} {c : ℝ} {n : ℕ} (hc : 0 < c)
    (h : ∀ᶠ r : ℝ in atTop, f r = c * r ^ n) :
    (∀ᶠ r : ℝ in atTop, 0 < f r) ∧
    Tendsto (fun r => Real.log (f r) / Real.log r) atTop (nhds (n : ℝ)) := by
  constructor
  · filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with r hr h0
    exact hr.symm ▸ mul_pos hc (pow_pos h0 n)
  have ht : Tendsto (fun r => Real.log c / Real.log r + (n : ℝ)) atTop (nhds (n : ℝ)) := by
    simpa only [zero_add] using
      (Real.tendsto_log_atTop.const_div_atTop (Real.log c)).add_const (n : ℝ)
  apply ht.congr'
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with r hr h1
  have h0 := zero_lt_one.trans h1
  rw [hr, Real.log_mul hc.ne' (pow_pos h0 n).ne', Real.log_pow, add_div,
    mul_div_cancel_right₀ _ (Real.log_pos h1).ne']
variable {M : Type} [Field M]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_poly_log_top (w : AbsoluteValue (RatFunc M) ℝ) {p : M[X]} (hp : p ≠ 0) :
    (∀ᶠ r : ℝ in atTop, 0 < polyT w r p) ∧
    Tendsto (fun r => Real.log (polyT w r p) / Real.log r) atTop
      (nhds (p.natDegree : ℝ)) := by
  have h : 0 < w (RatFunc.C p.leadingCoeff) :=
    w.pos ((map_eq_zero_iff RatFunc.C RatFunc.C_injective).not.mpr
      (leadingCoeff_ne_zero.mpr hp))
  exact tl_log_top (f := fun r => polyT w r p) h (tl_poly_top w p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_trim_log_top (w : AbsoluteValue (RatFunc M) ℝ) {y : RatFunc M} (hy : y ≠ 0) :
    (∀ᶠ r : ℝ in atTop, 0 < trim w r y) ∧
    Tendsto (fun r => Real.log (trim w r y) / Real.log r) atTop
      (nhds (y.intDegree : ℝ)) := by
  obtain ⟨hn, hn'⟩ := tl_poly_log_top w (RatFunc.num_ne_zero hy)
  obtain ⟨hd, hd'⟩ := tl_poly_log_top w y.denom_ne_zero
  constructor
  · filter_upwards [hn, hd] with r hr hs
    exact div_pos hr hs
  rw [RatFunc.intDegree, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  apply (hn'.sub hd').congr'
  filter_upwards [hn, hd] with r hr hs
  rw [trim, Real.log_div hr.ne' hs.ne', sub_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trim_tendsto (P : Fin 4 → M[X]) (hp : climbs P) {v : PolVal M} (hv : IsAbs v) :
    Tendsto (fun r : ℝ => normV P (trim v r)) atTop (nhds (degV P)) := by
  obtain ⟨w, _, rfl⟩ := hv
  obtain ⟨c, hc, hs⟩ := tl_size_top w P hp
  have hsize := (tl_log_top (f := fun r => sizeV P (trim w r)) hc hs).2
  have hd : 0 < ((Finset.univ.sup (fun i => (P i).natDegree) : ℕ) : ℝ) := by
    exact_mod_cast tl_degree_pos P hp
  apply tendsto_pi_nhds.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    rw [degV, ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [hsize.eventually_ne hd.ne'] with r hr
    have hlog : Real.log (sizeV P (trim w r)) ≠ 0 := by
      intro h0
      exact hr (by rw [h0, zero_div])
    have he := div_ne_zero (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hlog
    have hz : trim w r 0 = 0 := by simp [trim, polyT]
    rw [normV, scaleV, hz, Real.zero_rpow he]
  obtain ⟨hpos, hlim⟩ := tl_trim_log_top w hy
  rw [degV, ite_eq_right hy, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht := (hlim.div hsize hd.ne').const_mul (Real.log 2)
  apply ((Real.continuous_exp.tendsto _).comp ht).congr'
  filter_upwards [hpos, eventually_gt_atTop (1 : ℝ)] with r hr h1
  rw [Function.comp_apply, Pi.div_apply, normV, scaleV, Real.rpow_def_of_pos hr,
    div_div_div_cancel_right₀ (Real.log_pos h1).ne']
  congr 1
  ring
end
end Tree322
namespace Tree322
open Polynomial Filter
open scoped unitInterval Topology
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rad_nonneg (t : I) : 0 ≤ rad t :=
  div_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_rad_den {t : I} (ht : t ≠ 1) : 0 < 1 - t.val :=
  sub_pos.mpr (t.property.2.lt_of_ne (unitInterval.coe_ne_one.mpr ht))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rad_max {s t : I} (hs : s ≠ 1) (ht : t ≠ 1) :
    rad (max s t) = max (rad s) (rad t) := by
  rcases le_total s t with h | h
  · have h' : s.val ≤ t.val := h
    have hst : rad s ≤ rad t :=
      div_le_div₀ t.property.1 h' (tl_rad_den ht) (sub_le_sub_left h' 1)
    rw [max_eq_right h, max_eq_right hst]
  · have h' : t.val ≤ s.val := h
    have hts : rad t ≤ rad s :=
      div_le_div₀ s.property.1 h' (tl_rad_den hs) (sub_le_sub_left h' 1)
    rw [max_eq_left h, max_eq_left hts]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_rad_top : Tendsto rad (𝓝[≠] (1 : I)) atTop := by
  have ht : Tendsto (fun t : I => t.val) (𝓝[≠] (1 : I)) (𝓝 (1 : ℝ)) :=
    continuous_subtype_val.continuousAt.continuousWithinAt
  have hd : Tendsto (fun t : I => 1 - t.val) (𝓝[≠] (1 : I)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [sub_self] using ht.const_sub (1 : ℝ)
    · filter_upwards [eventually_mem_nhdsWithin] with t h
      exact tl_rad_den h
  unfold rad
  simpa only [div_eq_mul_inv, Pi.inv_apply] using
    (ht.pos_mul_atTop zero_lt_one hd.inv_tendsto_nhdsGT_zero)
variable {M : Type} [Field M] {P : Fin 4 → M[X]} {v : PolVal M}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tl_cont_norm {V : Type} [TopologicalSpace V] {f : V → PolVal M} (hf : Continuous f)
    (hs : ∀ x, 1 < sizeV P (f x)) : Continuous (fun x => normV P (f x)) := by
  have hc : Continuous (fun x => sizeV P (f x)) := by
    apply Continuous.finset_sup'_apply (f := fun i x => f x (emb (P i))) Finset.univ_nonempty
    exact fun i _ => (continuous_apply (emb (P i))).comp hf
  have he : Continuous (fun x => Real.log 2 / Real.log (sizeV P (f x))) :=
    continuous_const.div (hc.log (fun x => (zero_lt_one.trans (hs x)).ne'))
      (fun x => (Real.log_pos (hs x)).ne')
  apply continuous_pi
  intro y
  exact ((continuous_apply y).comp hf).rpow he
    (fun x => Or.inr (div_pos (Real.log_pos one_lt_two) (Real.log_pos (hs x))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_runRay {k : Type} [Field k] [Algebra k (RatFunc M)]
    (hp : climbs P) (hv : IsPoint k (emb ∘ P) v) : Continuous (runRay P v) := by
  by_cases hu : (upVars v).Nonempty
  swap
  · unfold runRay
    simp only [pushR, ite_eq_right hu, ite_self]
    exact continuous_const
  let c := sel (upVars v)
  let w := rawAt c v
  have hsel : c ∈ upVars v := by
    rw [show c = hu.choose by unfold c sel; rw [dite_eq_left hu]]
    exact hu.choose_spec
  have he : 0 < Real.log 2 / Real.log (v (RatFunc.C c)) :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos hsel)
  have hw : IsAbs w := hv.law.scale he
  have hs : ∀ r : ℝ, 1 < sizeV P (trim w (max 0 r)) := by
    intro r
    obtain ⟨i, hi⟩ := hv.sat
    have h : 1 < w (emb (P i)) := Real.one_lt_rpow (one_lt_two.trans_eq hi.symm) he
    exact (h.trans_le (le_trim hw (le_max_left 0 r) (P i))).trans_le
      (Finset.le_sup' (fun j => trim w (max 0 r) (emb (P j))) (Finset.mem_univ i))
  have hc : Continuous (fun r : ℝ => normV P (trim w (max 0 r))) :=
    tl_cont_norm (continuous_trim (v := fun _ : ℝ => w) (fun _ => hw) continuous_const
      (fun r => le_max_left 0 r) (continuous_const.max continuous_id)) hs
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 1
  · subst t
    rw [continuousAt_iff_punctured_nhds, show runRay P v 1 = degV P by simp [runRay]]
    apply ((trim_tendsto P hp hw).comp tl_rad_top).congr'
    filter_upwards [eventually_mem_nhdsWithin] with s hs'
    have hne : s ≠ 1 := hs'
    rw [Function.comp_apply, runRay, ite_eq_right hne, pushR, ite_eq_left hu]
  have hr : ContinuousAt rad t :=
    continuous_subtype_val.continuousAt.div₀
      (continuousAt_const.sub continuous_subtype_val.continuousAt) (tl_rad_den ht).ne'
  apply (hc.continuousAt.comp hr).congr
  filter_upwards [eventually_ne_nhds ht] with s hs'
  rw [Function.comp_apply, runRay, ite_eq_right hs', pushR, ite_eq_left hu,
    max_eq_right (rad_nonneg s)]
end
end Tree322
namespace Tree322
open Polynomial
noncomputable section
variable {k M : Type} [Field k] [Field M] [Algebra k M] [ak : Algebra k (RatFunc M)]
  {P : Fin 4 → M[X]} {v : PolVal M} {r s : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_point_of_eq
    (ht : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    (hp : climbs P) : IsPoint k (emb ∘ P) (degV P) := by
  let _ : @IsScalarTower k M (RatFunc M) inferInstance inferInstance ak.toSMul :=
    IsScalarTower.of_algebraMap_eq (S := M) ht
  exact degV_point P hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degV_no_up (P : Fin 4 → M[X]) : ¬ (upVars (degV P)).Nonempty := by
  rintro ⟨c, hc⟩
  change 1 < degV P (RatFunc.C c) at hc
  unfold degV at hc
  split at hc
  · exact (not_lt_of_ge zero_le_one) hc
  · rw [RatFunc.intDegree_C, Int.cast_zero, zero_div, Real.rpow_zero] at hc
    exact (lt_irrefl _) hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pushR_of_up (P : Fin 4 → M[X]) (hu : (upVars v).Nonempty) (r : ℝ) :
    pushR P v r = normV P (trim (rawAt (sel (upVars v)) v) r) := by
  rw [pushR, ite_eq_left hu]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pushR_of_no_up (P : Fin 4 → M[X]) (hu : ¬ (upVars v).Nonempty) (r : ℝ) :
    pushR P v r = degV P := by
  rw [pushR, ite_eq_right hu]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pushR_point
    (ht : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    (hp : climbs P) (hv : IsPoint k (emb ∘ P) v) (hr : 0 ≤ r) :
    IsPoint k (emb ∘ P) (pushR P v r) := by
  by_cases hu : (upVars v).Nonempty
  · have hc := sel_mem hu
    obtain ⟨hw, htr, _⟩ := rawAt_chart ht hv hc
    rw [pushR_of_up P hu]
    refine normV_point P ht (trim_abs hw hr) ?_ (trim_size hw (rawAt_size hv hc) hr)
    intro a ha
    rw [trim_C hw hr, htr a ha]
  · rw [pushR_of_no_up P hu]
    exact degV_point_of_eq ht hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pushR_zero (hp : climbs P) (hv : IsPoint k (emb ∘ P) v) :
    pushR P v 0 = v := by
  by_cases hu : (upVars v).Nonempty
  · have hc := sel_mem hu
    rw [pushR_of_up P hu, trim_zero (rawAt_abs hv hc), normV_rawAt hv hc]
  · rw [pushR_of_no_up P hu]
    exact (eq_degV hp hv (fun c => le_of_not_gt (fun hc => hu ⟨c, hc⟩))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pushR_up
    (ht : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    (hv : IsPoint k (emb ∘ P) v) (hu : (upVars v).Nonempty) (hr : 0 ≤ r) :
    upVars (pushR P v r) = upVars v := by
  have hc := sel_mem hu
  have hw := (rawAt_chart ht hv hc).1
  rw [pushR_of_up P hu, up_normV P (trim_abs hw hr) (trim_size hw (rawAt_size hv hc) hr),
    trim_up hw hr, rawAt_up hv hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pushR_comp
    (ht : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    (hv : IsPoint k (emb ∘ P) v) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    pushR P (pushR P v r) s = pushR P v (max r s) := by
  by_cases hu : (upVars v).Nonempty
  · have hc := sel_mem hu
    obtain ⟨hw, _, he⟩ := rawAt_chart ht hv hc
    have hup := pushR_up ht hv hu hr
    have hu' : (upVars (pushR P v r)).Nonempty := by rw [hup]; exact hu
    have he' := (trim_C hw hr (sel (upVars v))).trans he
    have hsize := trim_size hw (rawAt_size hv hc) hr
    rw [pushR_of_up P hu' s, hup, pushR_of_up P hu r, pushR_of_up P hu (max r s),
      rawAt_normV P (trim_abs hw hr) he' hsize, trim_trim hw hr hs]
  · rw [pushR_of_no_up P hu r, pushR_of_no_up P (degV_no_up P), pushR_of_no_up P hu]
end
end Tree322
namespace Tree322
open Polynomial Set Filter Topology
noncomputable section
variable {k M : Type} [Field k] [Field M] {P : Fin 4 → M[X]}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_lower {v : PolVal M} {c : M} (hv : IsAbs v) (he : v (RatFunc.C c) = 2)
    (hs : 1 < sizeV P v) {r : ℝ} (hr : 0 ≤ r) :
    normV P (trim v r) (RatFunc.C c) ≤ normV P v (RatFunc.C c) := by
  have hm : sizeV P v ≤ sizeV P (trim v r) := by
    refine Finset.sup'_le _ _ (fun i hi => ?_)
    exact (le_trim hv hr (P i)).trans
      (Finset.le_sup' (fun j => trim v r (emb (P j))) hi)
  rw [normV, normV, scaleV, scaleV, trim_C hv hr, he]
  exact Real.rpow_le_rpow_of_exponent_le one_lt_two.le
    (div_le_div_of_nonneg_left (Real.log_pos one_lt_two).le (Real.log_pos hs)
      (Real.log_le_log (zero_lt_one.trans hs) hm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_raw_cont (k : Type) [Field k] [Algebra k (RatFunc M)] (P : Fin 4 → M[X]) (c : M) :
    ContinuousOn (fun y : Space k (emb ∘ P) => rawAt c y.val)
      {y | c ∈ upVars y.val} := by
  have hc (z : RatFunc M) : Continuous (fun y : Space k (emb ∘ P) => y.val z) :=
    (continuous_apply z).comp continuous_subtype_val
  apply continuousOn_pi.mpr
  intro z
  unfold rawAt scaleV
  exact (hc z).continuousOn.rpow
    (continuousOn_const.div ((hc (RatFunc.C c)).continuousOn.log
      (fun _ hy => (zero_lt_one.trans hy).ne')) (fun _ hy => (Real.log_pos hy).ne'))
    (fun _ hy => Or.inr (div_pos (Real.log_pos one_lt_two) (Real.log_pos hy)))
variable [Algebra k M] [ak : Algebra k (RatFunc M)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_isOpen [CharZero k]
    (ht : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    (hthin : Thin k M) (P : Fin 4 → M[X]) (c : M) (w : PolVal M) {r : ℝ} (hr : 0 ≤ r) :
    IsOpen {y : Space k (emb ∘ P) | c ∈ upVars y.val ∧
      trim (rawAt c y.val) r = w ∧ y.val ≠ normV P w} := by
  let D := {y : Space k (emb ∘ P) | c ∈ upVars y.val}
  have hD : IsOpen D := by
    change IsOpen {y : Space k (emb ∘ P) | (1 : ℝ) < y.val (RatFunc.C c)}
    exact isOpen_lt continuous_const
      ((continuous_apply (RatFunc.C c)).comp continuous_subtype_val)
  have hmap : MapsTo (fun y : Space k (emb ∘ P) => rawAt c y.val) D
      {v | Chart k c v} := fun y hy => rawAt_chart ht y.property hy
  have hdel : IsOpen {y : Space k (emb ∘ P) | y.val ≠ normV P w} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  apply isOpen_iff_mem_nhds.mpr
  rintro y ⟨hy, he, hn⟩
  have hne : trim (rawAt c y.val) r ≠ rawAt c y.val := by
    intro ht'
    exact hn ((normV_rawAt y.property hy).symm.trans
      (congrArg (normV P) (ht'.symm.trans he)))
  have htend := ((cut_raw_cont k P c y hy).tendsto_nhdsWithin hmap).eventually
    (trim_eventually_eq hthin (hmap hy) hr hne)
  rw [hD.nhdsWithin_eq hy] at htend
  filter_upwards [hD.mem_nhds hy, htend, hdel.mem_nhds hn] with z hz he' hn'
  exact ⟨hz, he'.trans he, hn'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cut_limit
    (ht : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    {c : M} {w : PolVal M} {r : ℝ} (hr : 0 ≤ r) (hw : 1 < normV P w (RatFunc.C c))
    {U : Set (Space k (emb ∘ P))}
    (hU : ∀ z ∈ U, c ∈ upVars z.val ∧ trim (rawAt c z.val) r = w)
    {y : Space k (emb ∘ P)} (hy : y ∈ closure U) :
    c ∈ upVars y.val ∧ trim (rawAt c y.val) r = w := by
  let D := {z : Space k (emb ∘ P) | c ∈ upVars z.val}
  let B := {z : Space k (emb ∘ P) | normV P w (RatFunc.C c) ≤ z.val (RatFunc.C c)}
  have hB : IsClosed B :=
    isClosed_le continuous_const ((continuous_apply (RatFunc.C c)).comp continuous_subtype_val)
  have hUB : U ⊆ B := by
    intro z hz
    obtain ⟨hc, he⟩ := hU z hz
    have hch := rawAt_chart ht z.property hc
    have hlo := cut_lower hch.1 hch.2.2 (rawAt_size z.property hc) hr
    rw [he, normV_rawAt z.property hc] at hlo
    exact hlo
  have hd : y ∈ D := hw.trans_le (closure_minimal hUB hB hy)
  let f := fun z : Space k (emb ∘ P) => trim (rawAt c z.val) r
  have hf : ContinuousOn f D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_trim (v := fun z : D => rawAt c z.val.val)
      (fun z => (rawAt_chart ht z.val.property z.property).1)
      (continuousOn_iff_continuous_domRestrict.mp (cut_raw_cont k P c))
      (R := fun _ => r) (fun _ => hr) continuous_const
  have hUD : U ⊆ D := fun z hz => (hU z hz).1
  have hm : MapsTo f U {w} := fun z hz => (hU z hz).2
  have he := ((hf y hd).mono hUD).mem_closure hy hm
  rw [closure_singleton] at he
  exact ⟨hd, he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pushR_cut [CharZero k]
    (ht : ∀ a : k, algebraMap k (RatFunc M) a = RatFunc.C (algebraMap k M a))
    (_hp : climbs P) (hthin : Thin k M) (x : Space k (emb ∘ P)) {r : ℝ} (hr : 0 ≤ r)
    (hx : x.val ≠ pushR P x.val r) (ho : pushR P x.val r ≠ degV P) :
    ∃ U : Set (Space k (emb ∘ P)), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ closure U, y ∈ U ∨ y.val = pushR P x.val r) ∧
      ∀ y ∈ U, pushR P y.val r = pushR P x.val r := by
  have hu : (upVars x.val).Nonempty := by
    by_contra hn
    exact ho (by rw [pushR, ite_eq_right hn])
  let c := sel (upVars x.val)
  let w := trim (rawAt c x.val) r
  have hc : c ∈ upVars x.val := sel_mem hu
  have hch := rawAt_chart ht x.property hc
  have hwu : upVars w = upVars x.val := (trim_up hch.1 hr).trans (rawAt_up x.property hc)
  have hw : c ∈ upVars (normV P w) := by
    have hs : 1 < sizeV P w := trim_size hch.1 (rawAt_size x.property hc) hr
    rw [up_normV P (trim_abs hch.1 hr) hs, hwu]
    exact hc
  have hpush : pushR P x.val r = normV P w := by rw [pushR, ite_eq_left hu]
  rw [hpush] at hx ⊢
  let U := {y : Space k (emb ∘ P) | c ∈ upVars y.val ∧
    trim (rawAt c y.val) r = w ∧ y.val ≠ normV P w}
  refine ⟨U, cut_isOpen ht hthin P c w hr, ⟨hc, rfl, hx⟩, ?_, ?_⟩
  · intro y hy
    have hU : ∀ z ∈ U, c ∈ upVars z.val ∧ trim (rawAt c z.val) r = w :=
      fun z hz => ⟨hz.1, hz.2.1⟩
    obtain ⟨hyd, he⟩ := cut_limit ht hr hw hU hy
    by_cases h : y.val = normV P w
    · exact Or.inr h
    · exact Or.inl ⟨hyd, he, h⟩
  · rintro y ⟨hyd, he, _⟩
    have heq : upVars y.val = upVars x.val := by
      rw [← hwu, ← he, trim_up (rawAt_chart ht y.property hyd).1 hr, rawAt_up y.property hyd]
    rw [pushR, heq, ite_eq_left hu]
    exact congrArg (normV P) he
end
end Tree322

