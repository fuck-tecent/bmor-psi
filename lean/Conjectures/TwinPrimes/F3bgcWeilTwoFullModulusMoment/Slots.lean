import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Blocks
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Descent

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {U I L J : Type} [Fintype J]
variable (k : Option I ≃ U) (e : Grouping I L)

def pushZ : Triple (Option L) ≃ Option (Triple L) where
  toFun
    | none => some none
    | some none => some (some none)
    | some (some none) => some (some (some none))
    | some (some (some none)) => none
    | some (some (some (some i))) => some (some (some (some i)))
  invFun
    | none => some (some (some none))
    | some none => none
    | some (some none) => some none
    | some (some (some none)) => some (some none)
    | some (some (some (some i))) => some (some (some (some i)))
  left_inv z := by
    match z with
    | none | some none | some (some none) | some (some (some none)) |
      some (some (some (some _))) => rfl
  right_inv z := by
    match z with
    | none | some none | some (some none) | some (some (some none)) |
      some (some (some (some _))) => rfl

abbrev withZ : Grouping U (Option L) := pushZ.trans ((Equiv.optionCongr e).trans k)

lemma trim_exponent (b t x : ℕ) :
    trimIndex k (srcExponent (withZ k e) b t x) = srcExponent e b t x := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  match j with
  | none | some none | some (some none) | some (some (some _)) =>
    simp [trimIndex,srcExponent,srcIndex,withZ,srcCoord,pushZ,Equiv.optionCongr]

lemma trim_mix (h w : I) (M : ℕ) :
    trimIndex k (coord (k (some h)) + M • coord (k (some w))) =
      coord h + M • coord w := by
  funext i
  simp [trimIndex,coord]

variable {b : J → K} {W : J → Index U} {P : Affine.BiPoly} {D : Polynomial K}
    {h : I} {M : ℕ} {a : K}

lemma trim_YData (h : YData (withZ k e) b W P) :
    YData e b (fun j => trimIndex k (W j)) P := by
  intro F
  have hh := h (F ∘ trimIndex k)
  simp only [Function.comp_apply,trim_exponent] at hh
  exact hh

lemma trim_VData (h : VData (withZ k e) b W D) :
    VData e b (fun j => trimIndex k (W j)) D := by
  intro F
  have hh := h (F ∘ trimIndex k)
  simp only [Function.comp_apply,trim_exponent] at hh
  exact hh

lemma trim_WData (h : WData (withZ k e) b W D) :
    WData e b (fun j => trimIndex k (W j)) D := by
  intro F
  have hh := h (F ∘ trimIndex k)
  simp only [Function.comp_apply,trim_exponent] at hh
  exact hh

lemma trim_WDataChain (hw : WDataChain (withZ k e) b W D (k (some h)) M a) :
    WDataChain e b (fun j => trimIndex k (W j)) D h M a := by
  intro F
  have hh := hw (F ∘ trimIndex k)
  have hm : minor (withZ k e) = k (some (minor e)) := rfl
  simp only [Function.comp_apply,trim_exponent,hm,trim_mix] at hh
  exact hh

end
end FullMoment.Forms

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

abbrev Slots (U L : Type) := Option (Five L) ≃ U

namespace Slots
variable {U L J ι X : Type} [Fintype U] [Fintype L] [Fintype J] [Fintype ι]
variable (k : Slots U L)

abbrev ytx (L : Type) : FiveGroup (Five L) L := Equiv.refl _
abbrev vtw (L : Type) : FiveGroup (Five L) L := vwGroup (ytx L)

def loc : Fin 6 → U
  | 0 => k (some (base (ytx L)))
  | 1 => k (some (minor (ytx L)))
  | 2 => k (some (major (ytx L)))
  | 3 => k none
  | 4 => k (some (minor (vtw L)))
  | 5 => k (some (major (vtw L)))

abbrev afterZ := (univ : Finset U).erase (loc k 3)
abbrev afterY := (afterZ k).erase (loc k 2)
abbrev afterV := (afterY k).erase (loc k 5)
abbrev rest := (afterV k).erase (loc k 4)

structure Masks (T R : Finset U) : Prop where
  z : loc k 3 ∈ T
  y : loc k 2 ∈ T
  v : loc k 5 ∉ T
  w : loc k 4 ∉ T
  vr : loc k 5 ∉ R
  wr : loc k 4 ∉ R

omit [Fintype L] in
lemma hy : loc k 2 ∈ afterZ k := by simp [afterZ,loc]
omit [Fintype L] in
lemma hv : loc k 5 ∈ afterY k := by
  simp [afterY,afterZ,loc,major,ytx,vtw,vwGroup,flipFive]
omit [Fintype L] in
lemma hw : loc k 4 ∈ afterV k := by
  simp [afterV,afterY,afterZ,loc,minor,major,ytx,vtw,vwGroup,flipFive]

variable {b : J → K} {W : J → Index U} {P Q : MvPolynomial U K}
    {B : ι → Polynomial K} {D : Polynomial K} {T R : Finset U}

abbrev reduced (T R : Finset U) (b : J → K) (W : J → Index U) :=
  Koszul.restZ k T R b W

lemma afterZ_step (h : BlockEqs (loc k) B D P Q) (he : phaseForm b W = P)
    (hm : Masks k T R) :
    Koszul.Step univ (loc k 3) (Koszul.direction T R b W)
      (reduced k T R b W) (Koszul.zMap k) :=
  Koszul.zStep k R hm.z (mem_univ _) (h.zData he)

omit [Fintype U] in
lemma trim_rest (T R : Finset U) (b : J → K) (W : J → Index U) (i : Five L) :
    reduced k T R b W (k (some i)) = Koszul.direction (trimMask k T) (trimMask k R)
      b (fun j => trimIndex k (W j)) i := by
  rw [reduced,Koszul.restZ,Equiv.symm_apply_apply,Option.elim_some]

omit [Fintype U] in
lemma masks_trim (S : Finset U) (i : Five L) :
    i ∈ trimMask k S ↔ k (some i) ∈ S := by simp [trimMask]

lemma afterZ_y (h : BlockEqs (loc k) B D P Q) (he : phaseForm b W = P)
    (hm : Masks k T R) (r : X ≃ Index L) (x : Koszul.OCV (Five L)) :
    asFive (ytx L) r (reduced k T R b W (loc k 2) x).val =
      Affine.sourceY (dworkGamma 3) (biRoots B) (asFive (ytx L) r x.val) := by
  rw [show loc k 2 = k (some (major (ytx L))) from rfl,trim_rest]
  exact five_y (ytx L) r _ _ _ _ _ ((masks_trim k _ _).mpr hm.y)
    (trim_YData k _ (h.yData he _ rfl rfl rfl)) x.val

lemma afterZ_v (h : BlockEqs (loc k) B D P Q) (he : phaseForm b W = P)
    (hm : Masks k T R) (r : X ≃ Index L) (x : Koszul.OCV (Five L)) :
    asFive (ytx L) r (reduced k T R b W (loc k 5) x).val =
      Affine.preV (dworkGamma 3) D (asFive (ytx L) r x.val) := by
  rw [show loc k 5 = k (some (major (vtw L))) from rfl,trim_rest]
  exact five_v (ytx L) r _ _ _ _ _ (mt (masks_trim k _ _).mp hm.v)
    (mt (masks_trim k _ _).mp hm.vr) (trim_VData k _ (h.vData he _ rfl rfl rfl)) x.val

lemma afterZ_w (h : BlockEqs (loc k) B D P 0) (he : phaseForm b W = P)
    (hm : Masks k T R) (r : X ≃ Index L) (x : Koszul.OCV (Five L)) :
    asFive (ytx L) r (reduced k T R b W (loc k 4) x).val =
      Affine.preW (dworkGamma 3) D (asFive (ytx L) r x.val) := by
  rw [show loc k 4 = k (some (minor (vtw L))) from rfl,trim_rest]
  exact five_w (ytx L) r _ _ _ _ _ (mt (masks_trim k _ _).mp hm.w)
    (mt (masks_trim k _ _).mp hm.wr) (trim_WData k _ (h.wData he _ rfl rfl rfl)) x.val

end Slots
end
end FullMoment.Forms

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {U L J ι X : Type} [Fintype U] [Fintype L] [Fintype J] [Fintype ι]
variable {b : J → K} {W : J → Index U} {P : MvPolynomial U K}
    {B : ι → Polynomial K} {D : Polynomial K} {T R : Finset U}
    {c : ℕ} {d : X → ℕ}

abbrev plainOut (d : X → ℕ) (B : ι → Polynomial K) (D : Polynomial K) :=
  ↥(Koszul.oc (Affine.uvDeg (Affine.outDeg d (biRoots B).natDegree) D))

abbrev chainOut (d : X → ℕ) (B : ι → Polynomial K) (D : Polynomial K) :=
  ↥(Koszul.oc (Affine.tagDeg (Affine.outDeg d (biRoots B).natDegree) D))

theorem plain (k : Slots U L) (e : Order U) (h : BlockEqs (loc k) B D P 0)
    (he : phaseForm b W = P) (hm : Masks k T R) (r : X ≃ Index L)
    (hr : ∀ x, total (r x) = d x)
    (hc : 0 < c) (hn : 0 < (biRoots B).natDegree) (hp : (biRoots B).Monic)
    (hP : Affine.GoodPoly c (c*(biRoots B).natDegree) (biRoots B)) (hd : Affine.Mono D) :
    ∃ E : U → Module.End K (plainOut d B D),
      Koszul.Reduces univ (Koszul.direction T R b W) (rest k) E 4 ∧
      ∀ i ∈ rest k, ∀ x : Koszul.OCV (Five L),
        (E i ⟨Affine.secondProj (dworkGamma 3) (biRoots B) D (asFive (ytx L) r x.val),
          Affine.OC.secondProj hc hn hp hP gamma_norm_three hd
            ((oc_asFive (ytx L) r hr hc x.val).mpr x.property)⟩).val =
          Affine.secondProj (dworkGamma 3) (biRoots B) D
            (asFive (ytx L) r (reduced k T R b W i x).val) := by
  have hz := afterZ_step k h he hm
  have hf := hz.flat (Koszul.direction_flat T R b W e)
  obtain ⟨E,hE,hact⟩ := Koszul.yvw_reduces hf (hy k) (hv k) (hw k) hc hn hp hP hd
    gamma_norm_three (fiveEquiv (ytx L) r hr hc)
    (afterZ_y k h he hm r) (afterZ_v k h he hm r) (afterZ_w k h he hm r)
  exact ⟨E,hz.reduces.trans hE,hact⟩

abbrev extra (k : Slots U (Option L)) := k (some (hLoc (ytx (Option L))))

open MvPolynomial

abbrev edge (k : Slots U (Option L)) (M : ℕ) : MvPolynomial U K :=
  MvPolynomial.X (extra k) * ((1:K) • pderiv (loc k 4) (MvPolynomial.X (loc k 4)^M))

lemma afterZ_chainW (k : Slots U (Option L)) (M : ℕ) (hM : 0 < M)
    (h : BlockEqs (loc k) B D P (edge k M)) (he : phaseForm b W = P)
    (hm : Masks k T R) (x : Koszul.OCV (Five (Option L))) :
    asFive (ytx (Option L)) residual (reduced k T R b W (loc k 4) x).val =
      Affine.preChainW (dworkGamma 3) D M (asFive (ytx (Option L)) residual x.val) := by
  rw [show loc k 4 = k (some (minor (vtw (Option L)))) from rfl,trim_rest]
  exact five_chainW (ytx (Option L)) _ _ _ _ _ M hM (mt (masks_trim k _ _).mp hm.w)
    (mt (masks_trim k _ _).mp hm.wr) (trim_WDataChain k _
      (h.wDataChain 1 M (extra k) he _ rfl rfl rfl)) x.val

theorem chain (k : Slots U (Option L)) (e : Order U) (M : ℕ) (hM : 0 < M)
    (h : BlockEqs (loc k) B D P (edge k M)) (he : phaseForm b W = P) (hm : Masks k T R)
    (hc : 0 < c) (hn : 0 < (biRoots B).natDegree) (hp : (biRoots B).Monic)
    (hP : Affine.GoodPoly c (c*(biRoots B).natDegree) (biRoots B)) (hd : Affine.Mono D) :
    ∃ E : U → Module.End K (chainOut (total (I := L)) B D),
      Koszul.Reduces univ (Koszul.direction T R b W) (rest k) E 4 ∧
      ∀ i ∈ rest k, ∀ x : Koszul.OCV (Five (Option L)),
        (E i ⟨Affine.chainProj (dworkGamma 3) (biRoots B) D M
          (asFive (ytx (Option L)) residual x.val),
          Affine.OC.chainProj hc hn hp hP gamma_norm_three hd
            ((oc_asFive (ytx (Option L)) residual (total_line (Equiv.refl _)) hc x.val).mpr
              x.property) M⟩).val =
          Affine.chainProj (dworkGamma 3) (biRoots B) D M
            (asFive (ytx (Option L)) residual (reduced k T R b W i x).val) := by
  have hz := afterZ_step k h he hm
  have hf := hz.flat (Koszul.direction_flat T R b W e)
  obtain ⟨E,hE,hact⟩ := Koszul.chain_reduces hf (hy k) (hv k) (hw k) hc hn hp hP hd
    gamma_norm_three M (fiveEquiv (ytx (Option L)) residual (total_line (Equiv.refl _)) hc)
    (afterZ_y k h he hm residual) (afterZ_v k h he hm residual)
    (afterZ_chainW k M hM h he hm)
  exact ⟨E,hz.reduces.trans hE,hact⟩

end
end FullMoment.Forms.Slots
