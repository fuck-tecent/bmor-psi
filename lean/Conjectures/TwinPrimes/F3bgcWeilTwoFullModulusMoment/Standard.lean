import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Directions


noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}

def srcZeroH (f : Src (I × ℕ) → K) : Src I → K :=
  fun z => f (((z.1.1,0),z.1.2),z.2)

def srcLiftH (f : Src I → K) : Src (I × ℕ) → K :=
  fun z => if z.1.1.2 = 0 then f ((z.1.1.1,z.1.2),z.2) else 0

def tagZeroH (D : Polynomial K) (q : VTag I D → K) : UVCore I D → K :=
  fun z => q ((z.1,0),z.2)

def tagLiftH (D : Polynomial K) (q : UVCore I D → K) : VTag I D → K :=
  fun z => if z.1.2 = 0 then q (z.1.1,z.2) else 0

lemma srcZeroH_lift (f : Src I → K) : srcZeroH (srcLiftH f) = f := by
  funext z
  simp [srcZeroH,srcLiftH]

lemma tagZeroH_lift (q : UVCore I D → K) : tagZeroH D (tagLiftH D q) = q := by
  funext z
  simp [tagZeroH,tagLiftH]

lemma OC.srcZeroH {f : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f) :
    OC (srcDeg d 1) (srcZeroH f) :=
  hf.select (e := srcDeg d 1) (fun z => (((z.1.1,0),z.1.2),z.2)) 0
    (by intro z; simp [srcDeg,pairWt,lineDeg])

lemma OC.srcLiftH {f : Src I → K} (hf : OC (srcDeg d 1) f) :
    OC (srcDeg (lineDeg d) 1) (srcLiftH f) := by
  obtain ⟨ρ,C,hρ,hρ',hC,h⟩ := hf
  refine ⟨ρ,C,hρ,hρ',hC,fun z => ?_⟩
  by_cases hz : z.1.1.2 = 0
  · simpa only [FullMoment.Affine.srcLiftH,hz,ite_true,srcDeg,pairWt,lineDeg,add_zero]
      using h ((z.1.1.1,z.1.2),z.2)
  rw [FullMoment.Affine.srcLiftH,ite_eq_right hz,norm_zero]
  positivity

lemma OC.tagZeroH {q : VTag I D → K} (hq : OC (tagDeg d D) q) :
    OC (uvDeg d D) (tagZeroH D q) :=
  hq.select (e := uvDeg d D) (fun z => ((z.1,0),z.2)) 0
    (by intro z; simp [uvDeg,tagDeg,gaugeDeg,laurentDeg,lineDeg])

lemma OC.tagLiftH {q : UVCore I D → K} (hq : OC (uvDeg d D) q) :
    OC (tagDeg d D) (tagLiftH D q) := by
  obtain ⟨ρ,C,hρ,hρ',hC,h⟩ := hq
  refine ⟨ρ,C,hρ,hρ',hC,fun z => ?_⟩
  by_cases hz : z.1.2 = 0
  · simpa only [FullMoment.Affine.tagLiftH,hz,ite_true,uvDeg,tagDeg,gaugeDeg,
      laurentDeg,lineDeg,add_zero] using h (z.1.1,z.2)
  rw [FullMoment.Affine.tagLiftH,ite_eq_right hz,norm_zero]
  positivity

lemma srcZeroH_mul (A : Polynomial K) (f : Src (I × ℕ) → K) :
    srcZeroH (baseMul A f) = baseMul A (srcZeroH f) := rfl

lemma srcZeroH_t (π : K) (D : Polynomial K) (f : Src (I × ℕ) → K) :
    srcZeroH (sourceT π D f) = sourceT π D (srcZeroH f) := rfl

lemma normal_zeroH (π : K) (D : Polynomial K) (f : Src (I × ℕ) → K)
    (z : UVCore I D) :
    normal π D 1 f (byTag D ((z.1,0),z.2),0) =
      normal π D 1 (srcZeroH f) (z,0) := by
  have h : (fun n => normal π D 1 f (byTag D ((z.1,0),z.2),n)) =
      (fun n => normal π D 1 (srcZeroH f) (z,n)) := by
    rw [normal_apply,normal_apply]
    rfl
  exact congrFun h 0

theorem chainVWProj_zeroH (π : K) (D : Polynomial K) (M : ℕ) (f : Src (I × ℕ) → K) :
    tagZeroH D (chainVWProj π D M f) = sourceVWProj π D (srcZeroH f) := by
  have hn : sourceVWProj π D (srcZeroH f) = res0 (normal π D 1 (srcZeroH f)) := by
    have h : factor 1 = (fun p : UVCore I D => negPart p - 1) := by
      funext p
      simp only [factor,negPart]
      omega
    rw [normal,h]
    rfl
  rw [hn]
  funext z
  simp [tagZeroH,chainVWProj,res0,twistV,expTwist,expTerm,gCoeff,expCoeff,slide_zero,
    getS,vTag,normal_zeroH]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial Function

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}

def plainPart (D : Polynomial K) (r s : Fin D.natDegree) (q : UVCore I D → K) :
    UVCore I D → K :=
  fun p => if p.1.2 = r then q ((p.1.1,s),p.2) else 0

def plainShift (D : Polynomial K) (q : UVCore I D → K) :
    UVCore I D → K := fun p => q (p.1,p.2-1)

def plainUnshift (D : Polynomial K) (q : UVCore I D → K) :
    UVCore I D → K := fun p => q (p.1,p.2+1)

def plainMulPart (hd : Mono D) (r : Fin D.natDegree) (q : UVCore I D → K) :
    UVCore I D → K :=
  if h : r.val+1 < D.natDegree then plainPart D ⟨r.val+1,h⟩ r q else
    plainShift D (plainPart D (firstFin hd) r q) -
      ∑ s : Fin D.natDegree, D.coeff s.val • plainPart D s r q

def plainMulT (hd : Mono D) (q : UVCore I D → K) : UVCore I D → K :=
  ∑ r : Fin D.natDegree, plainMulPart hd r q

def plainPoly (hd : Mono D) (A : Polynomial K) (q : UVCore I D → K) : UVCore I D → K :=
  ∑ r ∈ Finset.range (A.natDegree+1), (A.coeff r) • (plainMulT hd)^[r] q

def plainLower (D : Polynomial K) (q : UVCore I D → K) : UVCore I D → K :=
  fun z => if h : z.1.2.val+1 < D.natDegree then
    ((z.1.2.val+1:ℕ):K)*q ((z.1.1,⟨z.1.2.val+1,h⟩),z.2) else 0

def plainLog (D : Polynomial K) (q : UVCore I D → K) : UVCore I D → K :=
  fun z => (z.2:K) * q z

def plainT (hd : Mono D) (q : UVCore I D → K) : UVCore I D → K :=
  plainLower D q + plainUnshift D (plainPoly hd (derivative D) (plainLog D q))

lemma tagZeroH_sum {J : Type} (s : Finset J) (f : J → VTag I D → K) :
    tagZeroH D (∑ i ∈ s, f i) = ∑ i ∈ s, tagZeroH D (f i) := by
  funext z
  simp [tagZeroH,Finset.sum_apply]

lemma tagZeroH_mulTpart (hd : Mono D) (r : Fin D.natDegree) (q : VTag I D → K) :
    tagZeroH D (mulTpart hd r q) = plainMulPart hd r (tagZeroH D q) := by
  unfold mulTpart plainMulPart
  split
  · rfl
  funext z
  simp [tagZeroH,Finset.sum_apply,part,plainPart,shiftU,plainShift]

lemma tagZeroH_mulT (hd : Mono D) (q : VTag I D → K) :
    tagZeroH D (mulTcoord hd q) = plainMulT hd (tagZeroH D q) := by
  rw [mulTcoord,plainMulT,tagZeroH_sum]
  exact Finset.sum_congr rfl (fun i _ => tagZeroH_mulTpart hd i q)

lemma tagZeroH_poly (hd : Mono D) (A : Polynomial K) (q : VTag I D → K) :
    tagZeroH D (polyAct hd A q) = plainPoly hd A (tagZeroH D q) := by
  have hi : Semiconj (tagZeroH (I := I) D) (mulTcoord hd) (plainMulT hd) := tagZeroH_mulT hd
  rw [polyAct,plainPoly,tagZeroH_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← hi.iterate_right r q]
  rfl

lemma tagZeroH_log (π : K) (M : ℕ) (q : VTag I D → K) :
    tagZeroH D (redLog π D M q) = plainLog D (tagZeroH D q) := by
  funext z
  simp [tagZeroH,redLog,plainLog]

lemma tagZeroH_rational (π : K) (hd : Mono D) (M : ℕ) (q : VTag I D → K) :
    tagZeroH D (rationalT π hd M q) = plainT hd (tagZeroH D q) := by
  change plainLower D (tagZeroH D q) +
    plainUnshift D (tagZeroH D (polyAct hd (derivative D) (redLog π D M q))) = _
  rw [tagZeroH_poly hd,tagZeroH_log,plainT]

theorem sourceVWProj_poly (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {f : Src I → K} (hf : OC (srcDeg d 1) f) (A : Polynomial K) :
    sourceVWProj π D (baseMul A f) = plainPoly hd A (sourceVWProj π D f) := by
  have h := congrArg (tagZeroH D) (chainVWProj_poly hd hπ 0 hf.srcLiftH A)
  rwa [chainVWProj_zeroH,srcZeroH_mul,srcZeroH_lift,tagZeroH_poly,
    chainVWProj_zeroH,srcZeroH_lift] at h

theorem sourceVWProj_rational (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {f : Src I → K} (hf : OC (srcDeg d 1) f) :
    sourceVWProj π D (sourceT π D f) = plainT hd (sourceVWProj π D f) := by
  have h := congrArg (tagZeroH D) (chainVWProj_rational hd hπ 0 hf.srcLiftH)
  rwa [chainVWProj_zeroH,srcZeroH_t,srcZeroH_lift,tagZeroH_rational,
    chainVWProj_zeroH,srcZeroH_lift] at h

lemma sourceVWProj_component (π : K) (D : Polynomial K) (f g : Src I → K)
    (i j : I × Fin D.natDegree) (a : K)
    (h : ∀ b u w : ℕ, toU D f ((i,b),u,w) = a * toU D g ((j,b),u,w)) (ℓ : ℤ) :
    sourceVWProj π D f (i,ℓ) = a * sourceVWProj π D g (j,ℓ) := by
  have ht : factor 1 = (fun p : UVCore I D => negPart p - 1) := by
    funext p
    simp only [factor,negPart]
    omega
  have hn := congrFun (normal_component π D f g i j ℓ a fun b u w _ => h b u w) 0
  rw [normal,normal,ht] at hn
  exact hn

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial Function

abbrev StdCore (I : Type) (e : ℕ) (D : Polynomial K) := UVCore (Out I e) D
abbrev stdDeg {I : Type} (d : I → ℕ) (e : ℕ) (D : Polynomial K) := uvDeg (outDeg d e) D

variable {I : Type} {e : ℕ} {D : Polynomial K}

def stdPartX (r s : Fin e) (q : StdCore I e D → K) : StdCore I e D → K :=
  fun z => if z.1.1.1.2 = r then q ((((z.1.1.1.1,s),z.1.1.2),z.1.2),z.2) else 0

def stdShiftG (q : StdCore I e D → K) : StdCore I e D → K :=
  fun z => q (((z.1.1.1,z.1.1.2-1),z.1.2),z.2)

def stdMulXpart (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D)
    (r : Fin P.natDegree) (q : StdCore I P.natDegree D → K) : StdCore I P.natDegree D → K :=
  if h : r.val+1 < P.natDegree then stdPartX ⟨r.val+1,h⟩ r q else
    stdShiftG (stdPartX (firstX he) r q) -
      ∑ s : Fin P.natDegree, plainPoly hd (P.coeff s.val) (stdPartX s r q)

def stdMulX (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D)
    (q : StdCore I P.natDegree D → K) : StdCore I P.natDegree D → K :=
  ∑ r : Fin P.natDegree, stdMulXpart P he hd r q

def stdBiAct (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D) (A : BiPoly)
    (q : StdCore I P.natDegree D → K) : StdCore I P.natDegree D → K :=
  ∑ r ∈ Finset.range (A.natDegree+1), plainPoly hd (A.coeff r) ((stdMulX P he hd)^[r] q)

def stdLog (q : StdCore I e D → K) : StdCore I e D → K :=
  fun z => ((z.1.1.2:K)+1/2) * q (((z.1.1.1,z.1.1.2+1),z.1.2),z.2)

def stdOutX (q : StdCore I e D → K) : StdCore I e D → K := fun z =>
  if h : z.1.1.1.2.val+1 < e then ((z.1.1.1.2.val+1:ℕ):K) *
    q ((((z.1.1.1.1,⟨z.1.1.1.2.val+1,h⟩),z.1.1.2),z.1.2),z.2) else 0

def standardDX (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D)
    (q : StdCore I P.natDegree D → K) : StdCore I P.natDegree D → K :=
  stdOutX q + stdBiAct P he hd (derivative P) (stdLog q)

def standardDT (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D)
    (q : StdCore I P.natDegree D → K) : StdCore I P.natDegree D → K :=
  plainT hd q + stdBiAct P he hd (dt P) (stdLog q)

end FullMoment.Affine
end

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Polynomial K} {D : Polynomial K}
    {a : J → K} {W : J → Index (Fin 6)} {c : ℕ}

abbrev firstSpace (b : ι → Polynomial K) :=
  ↥(Koszul.oc (Affine.srcDeg (Affine.outDeg Affine.noDeg (biRoots b).natDegree) 1))

def Good.plainFirst (h : Good b D c) : plainSource →ₗ[K] firstSpace b :=
  (Affine.firstMap Affine.noDeg h.weight h.deg (Connection.roots_monic b) h.bound
    gamma_norm_three).comp (fiveEquiv (ytx Empty) noIndex noIndex_total h.weight).toLinearMap

def Good.plainSecond (h : Good b D c) : firstSpace b →ₗ[K] plainSpace b D :=
  Affine.vwMap (Affine.outDeg Affine.noDeg (biRoots b).natDegree) h.main gamma_norm_three

lemma Good.plainFirst_surj (h : Good b D c) : Function.Surjective h.plainFirst :=
  (Affine.firstMap_surj Affine.noDeg h.weight h.deg (Connection.roots_monic b) h.bound
    gamma_norm_three).comp (fiveEquiv (ytx Empty) noIndex noIndex_total h.weight).surjective

lemma Good.plainSecond_surj (h : Good b D c) : Function.Surjective h.plainSecond :=
  Affine.vwMap_surj (Affine.outDeg Affine.noDeg (biRoots b).natDegree) h.main gamma_norm_three

lemma Good.plainSecond_apply (h : Good b D c) (x : firstSpace b) :
    (h.plainSecond x).val = Affine.sourceVWProj (dworkGamma 3) D x.val := rfl

lemma Good.plainMap_eq (h : Good b D c) (x : plainSource) :
    h.plainMap x = h.plainSecond (h.plainFirst x) := rfl

lemma Good.plainView_oc (h : Good b D c) (x : plainSource) :
    Affine.OC (Affine.srcDeg (Affine.AuxDeg Affine.noDeg) c) (plainView x) :=
  (oc_asFive (ytx Empty) noIndex noIndex_total h.weight x.val).mpr x.property

lemma Good.plainFirst_apply (h : Good b D c) (x : plainSource) :
    (h.plainFirst x).val = Affine.firstProj (dworkGamma 3) (biRoots b) (plainView x) := rfl

lemma Good.plainFirst_dx (h : Good b D c) (he : phaseForm a W = sixOver b D)
    (x : plainSource) :
    (h.plainFirst (onPlain a W 1 x)).val =
      Affine.firstDX (dworkGamma 3) (biRoots b) h.deg (h.plainFirst x).val := by
  rw [h.plainFirst_apply,plain_dx he,Affine.firstProj_dx h.weight h.deg
    (Connection.roots_monic b) h.bound gamma_norm_three (h.plainView_oc x)]
  rfl

lemma Good.plainFirst_dt (h : Good b D c) (he : phaseForm a W = sixOver b D)
    (x : plainSource) :
    (h.plainFirst (onPlain a W 0 x)).val =
      Affine.firstDT (dworkGamma 3) (biRoots b) h.deg D (h.plainFirst x).val := by
  rw [h.plainFirst_apply,plain_dt he,Affine.firstProj_dt h.weight h.deg
    (Connection.roots_monic b) h.bound (h.plainView_oc x)]
  rfl

theorem Good.six_actual (h : Good b D c) (e : Order (Fin 6)) (he : phaseForm a W = sixOver b D) :
    ∃ E : Fin 6 → Module.End K (plainSpace b D),
      Koszul.Reduces univ (Koszul.direction sixMask ∅ a W) {0,1} E 4 ∧
      (∀ y : firstSpace b, (E 1 (h.plainSecond y)).val = Affine.sourceVWProj (dworkGamma 3) D
        (Affine.firstDX (dworkGamma 3) (biRoots b) h.deg y.val)) ∧
      (∀ y : firstSpace b, (E 0 (h.plainSecond y)).val = Affine.sourceVWProj (dworkGamma 3) D
        (Affine.firstDT (dworkGamma 3) (biRoots b) h.deg D y.val)) := by
  obtain ⟨E,hE,hact⟩ := h.six e he
  refine ⟨E,hE,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := h.plainFirst_surj y
    rw [← h.plainMap_eq,hact _ (by simp),← h.plainFirst_dx he]
    rfl
  · intro y
    obtain ⟨x,rfl⟩ := h.plainFirst_surj y
    rw [← h.plainMap_eq,hact _ (by simp),← h.plainFirst_dt he]
    rfl

end
end FullMoment.Forms.Slots
