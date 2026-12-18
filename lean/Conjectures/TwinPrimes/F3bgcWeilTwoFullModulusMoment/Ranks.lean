import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Witness
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.PhaseLift

namespace FullMoment.Germ
open Dwork Finset TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius} {d m : ℕ} {z : K}
    {hd : 0 < d} {a : J → FF 3 d 1} {W : J → Index I}
    {P : MvPolynomial I K} {e : Forms.Order I}
    (B : PaddedReal hd a W P r) (T : Finset I) (h : I)
    (hb : PaddedNear a W P r)

lemma padded_trace (j : ℕ) (hj : 0 < j) :
    (∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((B.conjugated T hb S)^j)) =
      twisted a W T j := by
  rw [← B.trim.trace_eq T j hj,Realization.trim_op, B.trace_eq T j hj]
  exact B.conjugated_trace T hb j hj

lemma padded_log_trace (hh : h ∉ T) (j : ℕ) (hj : 0 < j) :
    (∑ S : Finset I, (-1:K)^S.card * nuclearTrace ((B.logConjugated T h hb S)^j)) =
      logTwisted a W T h j := by
  rw [← B.trim.logOp_trace T h hh j hj, Realization.trim_logOp, B.logOp_trace T h hh j hj]
  exact B.logConjugated_trace T h hb hh j hj

lemma padded_witness (hn : Fintype.card I = m+1) (hz : z ≠ 0)
    (hc : Forms.ClearBelow T ∅ (padTarget a W P) (padIndex a W P) e m)
    (hp : 0 < (-1:ℤ)^(m+1) * wedgeWeight (B.conjugated T hb) z) :
    DirWitness (B.trim.op T univ) (Action.deriv r T (Realization.liftA a) W) z := by
  have hh := (B.conjugated_compatible T hb e).two_witness (B.conjugated_gains T hb)
    (B.conjugated_nuclear T hb) hz hn hc hp
  have hw := (six_dirs B T hb hn).mp hh
  have he : Action.deriv r T (Realization.liftA (padCoeff a W P)) (padIndex a W P) =
      Action.deriv r T (Realization.liftA a) W :=
    funext fun i => pad_deriv a W (extraIndices (padDiff a W P)) r T i
  rw [he] at hw
  exact hw

lemma padded_sign (hn : Fintype.card I = m+1) (hz : z ≠ 0) (hh : h ∉ T)
    (hc : Forms.ClearBelow T {h} (padTarget a W P) (padIndex a W P) e (m+1)) :
    0 ≤ (-1:ℤ)^(m+1) * wedgeWeight (B.logConjugated T h hb) z ∧
      (DirWitness (B.trim.logOp T h univ)
        (fun i => Realization.logDir h i (Action.deriv r T (Realization.liftA a) W i)) z →
        0 < (-1:ℤ)^(m+1) * wedgeWeight (B.logConjugated T h hb) z) := by
  obtain ⟨hnn,hp⟩ := (B.logConjugated_compatible T h hb hh e).one_sign
    (B.logConjugated_gains T h hb) (B.logConjugated_nuclear T h hb) hz hn hc
  refine ⟨hnn,fun hw => hp ((log_dirs B T h hb hn hh).mpr ?_)⟩
  have he : Action.deriv r T (Realization.liftA (padCoeff a W P)) (padIndex a W P) =
      Action.deriv r T (Realization.liftA a) W :=
    funext fun i => pad_deriv a W (extraIndices (padDiff a W P)) r T i
  rw [he]
  exact hw

end
end FullMoment.Germ

namespace FullMoment
open Dwork Finset TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section
variable {r d k M : ℕ} {b : Fin (2*r) → Poly} {Δ : Poly} {c : FF 3 d 1} {hd : 0 < d}
    {ρ : Radius} {z : K}

lemma transfer_witness (R : SixReal b Δ ρ) (Z : SplitReal b Δ k M c hd ρ)
    (hw : DirWitness (R.op sixMask univ)
      (Action.deriv ρ sixMask (blockA b Δ) (phaseIndices (sixPoly b Δ))) z) :
    DirWitness (Z.logOp (chainPlusMask k) none univ)
      (fun i => Realization.logDir none i (Action.deriv ρ (chainPlusMask k)
        (chainA c k M b Δ) (chainSplitIndices k M b Δ) i)) ((z^k)^d) := by
  obtain ⟨l,hl,hf,hb⟩ := hw
  obtain ⟨L,hL⟩ := faceDual_exists k l
  exact ⟨L,faceNonzero hL hl,faceEigen hL _ _ d z hf (split_top_entry R Z),
    chain_faceBoundary hL Z R hb⟩

end
end FullMoment

namespace FullMoment
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section
variable {r k d M : ℕ} {b : Fin (2*r) → Poly} {Δ : Poly} {ρ : Radius}
    {P : MvPolynomial (Fin 6) K} {Q : MvPolynomial (Option (ChainBlock k)) K}
    {c : FF 3 d 1} {hd : 0 < d}

abbrev sixNear (b : Fin (2*r) → Poly) (Δ : Poly) (P : MvPolynomial (Fin 6) K) (ρ : Radius) :=
  PaddedNear (phaseCoeffs 1 (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) P ρ

abbrev splitNear (b : Fin (2*r) → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1)
    (Q : MvPolynomial (Option (ChainBlock k)) K) (ρ : Radius) :=
  PaddedNear (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) Q ρ

abbrev sixClear (b : Fin (2*r) → Poly) (Δ : Poly) (P : MvPolynomial (Fin 6) K)
    (e : Forms.Order (Fin 6)) :=
  Forms.ClearBelow sixMask ∅
    (padTarget (phaseCoeffs 1 (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) P)
    (padIndex (phaseCoeffs 1 (sixPoly b Δ)) (phaseIndices (sixPoly b Δ)) P) e 5

abbrev splitClear (b : Fin (2*r) → Poly) (Δ : Poly) (k M : ℕ) (c : FF 3 d 1)
    (Q : MvPolynomial (Option (ChainBlock k)) K) (e : Forms.Order (Option (ChainBlock k))) :=
  Forms.ClearBelow (chainPlusMask k) {none}
    (padTarget (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) Q)
    (padIndex (chainSplitCoeffs c k M b Δ) (chainSplitIndices k M b Δ) Q) e (k*6+1)

def plainModel (B : PaddedSixReal b Δ P ρ) (hB : sixNear b Δ P ρ) :
    Model (sixSeq b Δ) :=
  wedgeModel (B.conjugated sixMask hB) (B.conjugated_nuclear sixMask hB)
    _ (sixSeq_zero b Δ) (sixSeq_growth b Δ)
    (fun n hn => (padded_trace B sixMask hB n hn).trans (sixSeq_padic b Δ hn).symm)

lemma plainModel_mult (B : PaddedSixReal b Δ P ρ) (hB : sixNear b Δ P ρ) :
    (plainModel B hB).mult = wedgeWeight (B.conjugated sixMask hB) := rfl

def sectionModel (Z : PaddedSplitReal b Δ k M c Q hd ρ) (hZ : splitNear b Δ k M c Q ρ) :
    Model (chainSeq b Δ k M c) :=
  chainModelOf b Δ k M c hd (Z.logConjugated (chainPlusMask k) none hZ)
    (Z.logConjugated_nuclear (chainPlusMask k) none hZ)
    (fun n hn => (padded_log_trace Z (chainPlusMask k) none hZ
      (by simp [chainPlusMask]) n hn).trans (chainSplit_logTwisted c k M b Δ n))

lemma sectionModel_mult (Z : PaddedSplitReal b Δ k M c Q hd ρ) (hZ : splitNear b Δ k M c Q ρ) :
    (sectionModel Z hZ).mult = -wedgeWeight (Z.logConjugated (chainPlusMask k) none hZ) :=
  chainModelOf_mult ..

lemma sectionModel_sign {e : Forms.Order (Option (ChainBlock k))}
    (Z : PaddedSplitReal b Δ k M c Q hd ρ) (hZ : splitNear b Δ k M c Q ρ)
    (hc : splitClear b Δ k M c Q e) (z : K) (hz : z ≠ 0) :
    0 ≤ (sectionModel Z hZ).mult z ∧
      (DirWitness (Z.trim.logOp (chainPlusMask k) none univ)
        (fun i => Realization.logDir none i (Action.deriv ρ (chainPlusMask k)
          (chainA c k M b Δ) (chainSplitIndices k M b Δ) i)) z →
        0 < (sectionModel Z hZ).mult z) := by
  have hn : Fintype.card (Option (ChainBlock k)) = k*6+1 := by
    simp [ChainBlock]
  have hs := padded_sign Z (chainPlusMask k) none hZ hn hz (by simp [chainPlusMask]) hc
  have hodd : Odd (k*6+1) := ⟨k*3,by omega⟩
  rw [hodd.neg_one_pow,neg_one_mul] at hs
  rw [sectionModel_mult,Pi.neg_apply]
  exact hs

theorem sectionModel_hit {e : Forms.Order (Fin 6)} {e' : Forms.Order (Option (ChainBlock k))}
    (B : PaddedSixReal b Δ P ρ) (hB : sixNear b Δ P ρ)
    (Z : PaddedSplitReal b Δ k M c Q hd ρ) (hZ : splitNear b Δ k M c Q ρ)
    (hb : sixClear b Δ P e) (hc : splitClear b Δ k M c Q e')
    (A : Model (sixSeq b Δ)) (z : K) (hz : z ≠ 0) (hp : 0 < A.mult z) :
    0 < (sectionModel Z hZ).mult ((z^k)^d) := by
  rw [A.mult_unique (plainModel B hB) hz,plainModel_mult] at hp
  have hn : Fintype.card (Fin 6) = 5+1 := by simp
  have hw := padded_witness B sixMask hB hn hz hb (by norm_num; exact hp)
  exact (sectionModel_sign Z hZ hc _ (by positivity)).2 (transfer_witness B.trim Z.trim hw)

end
end FullMoment

namespace FullMoment.Forms
open Finset Dwork TgfqtLongProof.EvalSum FullMoment.Germ
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius}
    {T R : Finset I} {b : J → K} {W : J → Index I} {e : Order I}
    {U : FredFamily (weights I r)} {S : Finset K} {k : ℕ}
    {Q : ↥S → FredFamily (weights I r)}



def principalForms (I : Type) [Fintype I] (r : Radius) :
    TSeries 3 I r →ₗ[K] BanachForms I r (Fintype.card I) where
  toFun x := fun _ => x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma principal_onto : Function.Surjective (principalForms I r) := by
  intro x
  let t : Level I (Fintype.card I) := ⟨univ,card_univ⟩
  refine ⟨x t,funext fun s => ?_⟩
  have he : s = t := Subtype.ext (eq_univ_of_card s.val s.property)
  rw [he]
  rfl

def polyVectors (I : Type) [Fintype I] (r : Radius) : Submodule K (TSeries 3 I r) :=
  Submodule.span K (Set.range (basic (I := I) 3 r))

lemma poly_dense : Dense (polyVectors I r : Set (TSeries 3 I r)) := by
  intro x
  apply mem_closure_of_tendsto (WeightedC0.hasSum_single x)
  refine Filter.Eventually.of_forall fun s => ?_
  apply Submodule.sum_mem
  intro i _
  have hx : WeightedC0.single (w := rad 3 r) i (x i) = x i • basic 3 r i := by
    simpa only [basic,mul_one] using (WeightedC0.single_smul (w := rad 3 r) i (x i) 1)
  rw [hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

def topProjection (g : ∀ z : ↥S, Splits U (Q z) z.val k) :
    TSeries 3 I r →ₗ[K] ∀ z : ↥S, spectralWedge U z.val k (Fintype.card I) :=
  LinearMap.pi fun z => (pullBack (g z) 0 _).comp (principalForms I r)

lemma topProjection_surj (g : ∀ z : ↥S, Splits U (Q z) z.val k) :
    Function.Surjective (topProjection g) := by
  intro x
  obtain ⟨y,hy⟩ := principal_onto (gather U S k (Fintype.card I) x)
  refine ⟨y,funext fun z => ?_⟩
  change pullBack (g z) 0 _ (principalForms I r y) = _
  rw [hy]
  refine Eq.trans ?_ (pullBack_gather g z 0 _ x)
  rfl

lemma topProjection_continuous (g : ∀ z : ↥S, Splits U (Q z) z.val k) :
    Continuous (topProjection g) := by
  refine continuous_pi fun z => continuous_pi fun t => ?_
  refine continuous_induced_rng.mpr ?_
  exact (extract (U t.val) (Q z t.val) z.val k 0).continuous

lemma topProjection_poly (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (hfd : ∀ z ∈ S, ∀ t, FiniteDimensional K (genEigenspace (U t) z k)) :
    Function.Surjective ((topProjection g).domRestrict (polyVectors I r)) := by
  have hf (z : ↥S) (t : Finset I) : FiniteDimensional K (genEigenspace (U t) z.val k) :=
    hfd z.val z.property t
  let L := (polyVectors I r).map (topProjection g)
  apply LinearMap.range_eq_top.mp
  rw [LinearMap.range_domRestrict]
  have hc : IsClosed ((topProjection g) ⁻¹' (L : Set _)) :=
    L.isClosed_of_finiteDimensional.preimage (topProjection_continuous g)
  have hi : (polyVectors I r : Set _) ⊆ (topProjection g) ⁻¹' (L : Set _) :=
    fun x hx => ⟨x,hx,rfl⟩
  refine top_unique fun y _ => ?_
  obtain ⟨x,rfl⟩ := topProjection_surj g y
  exact closure_minimal hi hc (poly_dense x)

lemma project_boundary (hc : Compatible U T R b W e) (hg : Gains U)
    (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (x : TSeries 3 I r)
    (hx : raw I r _ (principalForms I r x) ∈ daggerBoundaries T R b W e (Fintype.card I))
    (z : ↥S) :
    topProjection g x z ∈ Coh.boundaries (spectralDiff hc z.val k) (Fintype.card I) := by
  obtain ⟨l,hl,hx'⟩ := (daggerBoundary_iff _).mp hx
  obtain ⟨n,hn⟩ := hc.cross_boundary hg hl _ _ hx'
  have he : topProjection g x z = pullBack (g z) n _ (atPower U n _ (principalForms I r x)) := by
    funext t
    apply Subtype.ext
    change extract _ _ _ _ 0 x = extract _ _ _ _ n (((U t.val)^n) x)
    rw [extract_pow (g z t.val),extract,pow_zero,one_mul]
  rw [he]
  suffices h : ∀ d (y : BanachForms I r d), y ∈ Coh.boundaries (diff r T R b W e) d →
      pullBack (g z) n d y ∈ Coh.boundaries (spectralDiff hc z.val k) d from h _ _ hn
  intro d a ha
  cases d with
  | zero =>
    rw [Coh.boundaries,Submodule.mem_bot] at ha ⊢
    rw [ha,map_zero]
  | succ d =>
    obtain ⟨y,hy⟩ := ha
    refine ⟨pullBack (g z) n d y,?_⟩
    rw [spectralDiff,← pullBack_natural,hy]

end
end FullMoment.Forms

namespace FullMoment.Forms
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius}
    {T R : Finset I} {b : J → K} {W : J → Index I} {e : Order I}
    {U : FredFamily (weights I r)} {S : Finset K} {k : ℕ}
    {Q : ↥S → FredFamily (weights I r)}

def polynomialClasses (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) :=
  Submodule.span K (Set.range fun u : Index I =>
    (daggerBoundaries T R b W e (Fintype.card I)).mkQ
      (fun _ => Pi.single u (1 : K)))

def polynomialMap (r : Radius) (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I) :
    TSeries 3 I r →ₗ[K] Raw I (Fintype.card I) ⧸
      daggerBoundaries T R b W e (Fintype.card I) :=
  (daggerBoundaries T R b W e (Fintype.card I)).mkQ.comp
    ((raw I r _).comp (principalForms I r))

lemma polynomial_mem (x : TSeries 3 I r) (hx : x ∈ polyVectors I r) :
    polynomialMap r T R b W e x ∈ polynomialClasses T R b W e := by
  change x ∈ (polynomialClasses T R b W e).comap (polynomialMap r T R b W e)
  refine (Submodule.span_le.mpr ?_ : polyVectors I r ≤ _) hx
  rintro _ ⟨u,rfl⟩
  have he : raw I r _ (principalForms I r (basic 3 r u)) =
      (fun _ => Pi.single u (1:K)) := by
    funext t v
    change (WeightedC0.single (p := 3) (w := rad 3 r) u 1) v = _
    by_cases hv : v = u <;> simp [hv]
  change polynomialMap r T R b W e (basic 3 r u) ∈ polynomialClasses T R b W e
  rw [polynomialMap,LinearMap.comp_apply,LinearMap.comp_apply,he]
  exact Submodule.subset_span (Set.mem_range_self u)

def polynomialValue (r : Radius) (T R : Finset I) (b : J → K) (W : J → Index I)
    (e : Order I) : polyVectors I r →ₗ[K] polynomialClasses T R b W e :=
  ((polynomialMap r T R b W e).domRestrict (polyVectors I r)).codRestrict _
    (fun x => polynomial_mem x.val x.property)

lemma sum_bound_top (hc : Compatible U T R b W e) (hg : Gains U)
    (g : ∀ z : ↥S, Splits U (Q z) z.val k)
    (hfd : ∀ z ∈ S, ∀ t, FiniteDimensional K (genEigenspace (U t) z k))
    [FiniteDimensional K (polynomialClasses T R b W e)] :
    (∑ z : ↥S, Coh.hdim (spectralDiff hc z.val k) (Fintype.card I)) ≤
      Module.finrank K (polynomialClasses T R b W e) := by
  have hf (z : ↥S) (n : ℕ) : FiniteDimensional K (spectralWedge U z.val k n) := by
    have ht := hfd z.val z.property
    exact inferInstance
  let n := Fintype.card I
  let V := Coh.simultaneousCycles (simultaneousD hc S k) n
  let pre := LinearMap.pi (fun z : ↥S => (LinearMap.ker (spectralDiff hc z.val k n)).subtype.comp
    (LinearMap.proj (φ := fun z : ↥S => LinearMap.ker (spectralDiff hc z.val k n)) z))
  obtain ⟨j,hj⟩ := LinearMap.exists_rightInverse_of_surjective _
    (LinearMap.range_eq_top.mpr (topProjection_poly g hfd))
  let lift : V →ₗ[K] polyVectors I r := j.comp pre
  let f : V →ₗ[K] polynomialClasses T R b W e := (polynomialValue r T R b W e).comp lift
  refine Coh.sum_hdim_detect (simultaneousSquared hc S k) n f ?_
  intro x hx z
  have hq : polynomialMap r T R b W e (lift x).val = 0 := congrArg Subtype.val hx
  have hm := (Submodule.Quotient.mk_eq_zero (daggerBoundaries T R b W e n)).mp hq
  have ht := project_boundary hc hg g _ hm z
  have hy : topProjection g (lift x).val z = (x z).val :=
    congrFun (DFunLike.congr_fun hj (pre x)) z
  rwa [hy] at ht

end
end FullMoment.Forms

namespace FullMoment.Forms
open Dwork Finset FullMoment.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius}
    {T R : Finset I} {b : J → K} {W : J → Index I} {e : Order I}
    {U : FredFamily (weights I r)} {d : ℕ}

structure RankBounds (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I)
    (d A B : ℕ) : Prop where
  clears : ClearBelow T R b W e d
  top_finite : FiniteDimensional K (polynomialClasses T R b W e)
  top_bound : Module.finrank K (polynomialClasses T R b W e) ≤ A
  low_finite : FiniteDimensional K (daggerH T R b W e d)
  low_bound : Module.finrank K (daggerH T R b W e d) ≤ B

theorem Compatible.counts (hc : Compatible U T R b W e) (hg : Gains U)
    (hu : ∀ s, IsNuclear (U s)) (hn : Fintype.card I = d+1) {A B : ℕ}
    (h : RankBounds T R b W e d A B) (S : Finset K) (hs : ∀ z ∈ S, z ≠ 0) :
    (∑ z ∈ S, ((-1:ℤ)^(d+1) * wedgeWeight U z).toNat) ≤ A ∧
    (∑ z ∈ S, (-((-1:ℤ)^(d+1) * wedgeWeight U z)).toNat) ≤ B := by
  obtain ⟨k,hk⟩ := wedge_splits U hu S hs
  obtain ⟨Q,g,hh⟩ := hk k le_rfl
  have h₀ := h.top_finite
  have h₁ := h.low_finite
  have hfd := fun z hz => (hh z hz).1
  have ht := (sum_bound_top hc hg g hfd).trans h.top_bound
  rw [hn] at ht
  have hl := cohomology_dim_bound hc hg g d hfd
  obtain ⟨hpos,hneg⟩ := wedge_sum_top_two (D := simultaneousD hc S k) hh hn
    (simultaneousSquared hc S k) (fun z => hc.exactBelow hg (g z) h.clears)
  exact ⟨hpos.trans ht,hneg.trans (hl.trans h.low_bound)⟩

section Relabel
variable {L : Type} [Fintype L] {a : L → K} {V : L → Index I} {A B : ℕ}

lemma ClearBelow.transport (h : ClearBelow T R b W e d)
    (hP : phaseForm a V = phaseForm b W) : ClearBelow T R a V e d := by
  intro j hj
  rw [daggerCycles_eq hP,daggerBoundaries_eq hP]
  exact h j hj

lemma RankBounds.transport (h : RankBounds T R b W e d A B)
    (hP : phaseForm a V = phaseForm b W) : RankBounds T R a V e d A B := by
  obtain ⟨f⟩ := daggerH_equiv hP T R e d
  have hf := h.low_finite
  refine ⟨h.clears.transport hP,?_,?_,FiniteDimensional.of_injective f.toLinearMap f.injective,
    f.finrank_eq.trans_le h.low_bound⟩
  · unfold polynomialClasses
    rw [daggerBoundaries_eq hP]
    exact h.top_finite
  · unfold polynomialClasses
    rw [daggerBoundaries_eq hP]
    exact h.top_bound

end Relabel
end
end FullMoment.Forms
