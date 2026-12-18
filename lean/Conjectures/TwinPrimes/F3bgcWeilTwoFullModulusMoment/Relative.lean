import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Reduction
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Mixed
import Mathlib.RingTheory.PowerSeries.Basic

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {A : Finset I} {i j : I} {D : I → Module.End K V} {E : I → Module.End K W}
    {p : V →ₗ[K] W} {e : Order I}

lemma Flat.commute (h : Flat e A D) (hi : i ∈ A) (hj : j ∈ A) (x : V) :
    D i (D j x) = D j (D i x) := by
  by_cases hn : i = j
  · rw [hn]
  have hn' : i ∉ ({j} : Finset I) := by simpa using hn
  have hh := h (fun _ => x) {i,j} (insert_subset hi (singleton_subset_iff.mpr hj))
  have hs := sign_cross e hn' (mem_singleton_self j)
  rw [erase_insert_of_ne hn,erase_singleton] at hs
  have hz (i : I) : sign e ∅ i = 1 := by simp [sign]
  rw [hz,hz,one_mul,Finset.insert_empty] at hs
  have hsgn : sign e {i} j = -sign e {j} i := by
    rw [← one_mul (sign e {i} j),← sign_sq e {j} i,mul_assoc,hs,mul_neg_one]
  rw [delta_apply,sum_insert hn',sum_singleton,erase_insert hn',erase_insert_of_ne hn,
    erase_singleton,Finset.insert_empty,delta_apply,sum_singleton,erase_singleton,delta_apply,sum_singleton,
    erase_singleton,hz,hz,one_smul,one_smul,hsgn,neg_smul,← sub_eq_add_neg,← smul_sub] at hh
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

structure Pair (A : Finset I) (i j : I) (D : I → Module.End K V) (E : I → Module.End K W)
    (p : V →ₗ[K] W) : Prop where
  first : i ∈ A
  second : j ∈ A.erase i
  inj : Function.Injective (D i)
  regular : ∀ x y, D i x + D j y = 0 → ∃ z, D i z = y
  surj : Function.Surjective p
  exact : ∀ x, p x = 0 ↔ ∃ u v, D i u + D j v = x
  commute : ∀ k ∈ (A.erase i).erase j, ∀ x, p (D k x) = E k (p x)

lemma Pair.steps (h : Pair A i j D E p) (hf : Flat e A D) :
    ∃ (F : I → Module.End K (V ⧸ LinearMap.range (D i)))
      (q : (V ⧸ LinearMap.range (D i)) →ₗ[K] W),
      Step A i D F (LinearMap.range (D i)).mkQ ∧ Step (A.erase i) j F E q := by
  let S := LinearMap.range (D i)
  have hk (k : I) (hk : k ∈ A.erase i) : S ≤ S.comap (D k) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨D k x,hf.commute h.first (mem_of_mem_erase hk) x⟩
  let F (k : I) : Module.End K (V ⧸ S) :=
    if hm : k ∈ A.erase i then S.mapQ S (D k) (hk k hm) else 0
  have hF : Step A i D F S.mkQ := by
    refine ⟨h.first,h.inj,Submodule.mkQ_surjective _,?_,?_⟩
    · intro x
      rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
      rfl
    · intro k hm x
      dsimp only [F]
      rw [dite_eq_left hm]
      rfl
  have hp : S ≤ LinearMap.ker p := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr ((h.exact _).mpr ⟨x,0,by rw [map_zero,add_zero]⟩)
  let q := S.liftQ p hp
  have hq (x : V) : q (S.mkQ x) = p x := rfl
  refine ⟨F,q,hF,h.second,?_,?_,?_,?_⟩
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [← hF.commute _ h.second,hF.exact] at hx
    obtain ⟨z,hz⟩ := hx
    exact (hF.exact _).mpr (h.regular (-z) y (by rw [map_neg,hz,neg_add_cancel]))
  · intro x
    obtain ⟨y,rfl⟩ := h.surj x
    exact ⟨S.mkQ y,rfl⟩
  · intro x
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [hq,h.exact]
    constructor
    · rintro ⟨u,v,rfl⟩
      exact ⟨S.mkQ v,by rw [← hF.commute _ h.second,map_add,
        (hF.exact _).mpr ⟨u,rfl⟩,zero_add]⟩
    · rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := S.mkQ_surjective v
      rw [← hF.commute _ h.second] at hv
      have hz : S.mkQ (y - D j w) = 0 := by rw [map_sub,hv,sub_self]
      obtain ⟨u,hu⟩ := (hF.exact _).mp hz
      exact ⟨u,w,by rw [hu,sub_add_cancel]⟩
  · intro k hk x
    obtain ⟨y,rfl⟩ := S.mkQ_surjective x
    rw [← hF.commute _ (mem_of_mem_erase hk),hq,hq,h.commute _ hk]

lemma Pair.reduces (h : Pair A i j D E p) :
    Reduces A D ((A.erase i).erase j) E 2 where
  flat := by
    intro e hf
    obtain ⟨_,_,h1,h2⟩ := h.steps hf
    exact h2.flat (h1.flat hf)
  clear := by
    intro e d hf hc
    obtain ⟨_,_,h1,h2⟩ := h.steps hf
    exact h1.clear hf (h2.clear (h1.flat hf) hc)
  inj := by
    intro e hf d
    obtain ⟨_,_,h1,h2⟩ := h.steps hf
    exact (h1.reduces.trans h2.reduces).inj hf d

end
end FullMoment.Forms.Koszul

namespace FullMoment.Affine
open FullMoment.Forms.Koszul
open scoped Classical
noncomputable section

variable {I : Type} {d : I → ℕ} {P : BiPoly} {π : K} {c : ℕ} {D : Polynomial K}

lemma sourceVWProj_normal (π : K) (D : Polynomial K) (f : Src I → K) :
    sourceVWProj π D f = res0 (normal π D 1 f) := by
  have h : factor 1 = (fun p : UVCore I D => negPart p - 1) := by
    funext p
    simp only [factor,negPart]
    omega
  rw [normal,h]
  rfl

lemma sourceVWProj_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) {f g : Src I → K}
    (hf : OC (srcDeg d 1) f) (hg : OC (srcDeg d 1) g) :
    sourceVWProj π D (f+g) = sourceVWProj π D f + sourceVWProj π D g := by
  simp only [sourceVWProj_normal,normal_add hd hπ 1 hf hg]
  rfl

lemma sourceVWProj_const (π : K) (D : Polynomial K) (a : K) (f : Src I → K) :
    sourceVWProj π D (a • f) = a • sourceVWProj π D f := by
  simp only [sourceVWProj_normal,normal_const]
  rfl

lemma firstProj_const (π : K) (P : BiPoly) (a : K) (f : Src (Aux I) → K) :
    firstProj π P (a • f) = a • firstProj π P f :=
  funext fun z => congrFun (sourceYProj_const π P a f) (packOut z)

def firstMap (d : I → ℕ) (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) :
    oc (srcDeg (AuxDeg d) c) →ₗ[K] oc (srcDeg (outDeg d P.natDegree) 1) where
  toFun x := ⟨firstProj π P x.val,OC.firstProj hc he hp hP hπ x.property⟩
  map_add' x y := Subtype.ext (firstProj_add hc he hp hP hπ x.property y.property)
  map_smul' a x := Subtype.ext (firstProj_const π P a x.val)

def vwMap (d : I → ℕ) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) :
    oc (srcDeg d 1) →ₗ[K] oc (uvDeg d D) where
  toFun x := ⟨sourceVWProj π D x.val,OC.sourceVWProj hd hπ x.property⟩
  map_add' x y := Subtype.ext (sourceVWProj_add hd hπ x.property y.property)
  map_smul' a x := Subtype.ext (sourceVWProj_const π D a x.val)

lemma firstMap_surj (d : I → ℕ) (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) :
    Function.Surjective (firstMap d hc he hp hP hπ) := by
  intro y
  obtain ⟨f,hf,hfy⟩ := firstProj_surj hc he hp hP hπ y.property
  exact ⟨⟨f,hf⟩,Subtype.ext hfy⟩

lemma vwMap_surj (d : I → ℕ) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) :
    Function.Surjective (vwMap d hd hπ) := by
  intro y
  obtain ⟨f,hf,hfy⟩ := sourceVW_surj hd hπ y.property
  exact ⟨⟨f,hf⟩,Subtype.ext hfy⟩

end
end FullMoment.Affine

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K}

lemma expTwist_const (π : K) (M : ℕ) (a : K) (f : Line (Tag I)) :
    expTwist π M (a • f) = a • expTwist π M f := by
  have ht (p : Tag I) : getS (a • f) p = a • getS f p := rfl
  funext z
  unfold expTwist
  change (∑ j ∈ Finset.range (z.1.1.2+1), expTerm π M (a • f) z.1 j) z.2 =
    (a • (∑ j ∈ Finset.range (z.1.1.2+1), expTerm π M f z.1 j)) z.2
  rw [Finset.smul_sum]
  refine congrFun (Finset.sum_congr rfl (fun j _ => ?_)) z.2
  rw [expTerm,expTerm,ht,map_smul,smul_comm]

lemma vTag_const (π : K) (D : Polynomial K) (k : ℤ) (a : K) (f : Src (I × ℕ) → K) :
    vTag π D k (a • f) = a • vTag π D k f :=
  funext fun z => congrFun (normal_const π D k a f) (byTag D z.1,z.2)

lemma chainVWProj_const (π : K) (D : Polynomial K) (M : ℕ) (a : K)
    (f : Src (I × ℕ) → K) :
    chainVWProj π D M (a • f) = a • chainVWProj π D M f := by
  unfold chainVWProj twistV
  rw [vTag_const,expTwist_const]
  rfl

lemma chainVWProj_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {f g : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f)
    (hg : OC (srcDeg (lineDeg d) 1) g) :
    chainVWProj π D M (f+g) = chainVWProj π D M f + chainVWProj π D M g := by
  unfold chainVWProj
  rw [twistV_add hd hπ M 1 hf hg]
  rfl

lemma chainVWProj_sub (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    {f g : Src (I × ℕ) → K} (hf : OC (srcDeg (lineDeg d) 1) f)
    (hg : OC (srcDeg (lineDeg d) 1) g) :
    chainVWProj π D M (f-g) = chainVWProj π D M f - chainVWProj π D M g := by
  unfold chainVWProj
  rw [twistV_sub hd hπ M 1 hf hg]
  rfl

lemma mulD_series (D : Polynomial K) (f : Seq) (n : ℕ) :
    mulD D f n = PowerSeries.coeff n ((D : PowerSeries K) * PowerSeries.mk f) := by
  simp only [PowerSeries.coeff_mul,PowerSeries.coeff_mk,Polynomial.coeff_coe,mulD]

lemma mulD_mul (A D : Polynomial K) (f : Seq) :
    mulD A (mulD D f) = mulD (A*D) f := by
  have he : PowerSeries.mk (mulD D f) = (D : PowerSeries K) * PowerSeries.mk f := by
    ext n
    rw [PowerSeries.coeff_mk,mulD_series]
  funext n
  rw [mulD_series,mulD_series,he,Polynomial.coe_mul,mul_assoc]

lemma baseMul_mul (A D : Polynomial K) (f : Src I → K) :
    baseMul A (baseMul D f) = baseMul (A*D) f :=
  funext fun z => congrFun (mulD_mul A D (fun k => f (z.1,k,z.2.2))) z.2.1

lemma baseMul_comm (A D : Polynomial K) (f : Src I → K) :
    baseMul A (baseMul D f) = baseMul D (baseMul A f) := by
  rw [baseMul_mul,baseMul_mul,mul_comm]

lemma baseMul_plus (A : Polynomial K) (f g : Src I → K) :
    baseMul A (f+g) = baseMul A f + baseMul A g :=
  funext fun z => mulD_plus A (fun k => f (z.1,k,z.2.2)) (fun k => g (z.1,k,z.2.2)) z.2.1

lemma baseMul_const (A : Polynomial K) (a : K) (f : Src I → K) :
    baseMul A (a • f) = a • baseMul A f :=
  funext fun z => mulD_const A (fun k => f (z.1,k,z.2.2)) a z.2.1

lemma baseMul_minus (A : Polynomial K) (f g : Src I → K) :
    baseMul A (f-g) = baseMul A f - baseMul A g := by
  rw [sub_eq_add_neg,← neg_one_smul K g,baseMul_plus,baseMul_const,neg_one_smul,sub_eq_add_neg]

end FullMoment.Affine
end
