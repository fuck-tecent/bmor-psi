import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Standard
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Window
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Directions

namespace FullMoment.Window
open Polynomial Finset FullMoment.Affine FullMoment.Connection
open scoped Classical
noncomputable section

variable {I : Type} {G : BiPoly} {D : RingT} {a b : ℕ}

def ready {e : ℕ} (a b : ℕ) (z : StdCore I e D) : Prop :=
  0 ≤ z.1.1.2 + (a:ℤ) ∧ 0 ≤ z.2 + (b:ℤ)

def term (G : BiPoly) (D : RingT) (a b : ℕ) (z : StdCore I G.natDegree D) : BiPoly :=
  C (X^z.1.2.val * D^(z.2+(b:ℤ)).toNat) * X^z.1.1.1.2.val * G^(z.1.1.2+(a:ℤ)).toNat

inductive Rep (G : BiPoly) (D : RingT) (a b : ℕ) :
    (StdCore I G.natDegree D → K) → (I → BiPoly) → Prop
  | zero : Rep G D a b 0 0
  | atom (z : StdCore I G.natDegree D) (hz : ready a b z) :
      Rep G D a b (Pi.single z 1) (Pi.single z.1.1.1.1 (term G D a b z))
  | add {f g : StdCore I G.natDegree D → K} {p q : I → BiPoly} :
      Rep G D a b f p → Rep G D a b g q → Rep G D a b (f+g) (p+q)
  | smul (c : K) {f : StdCore I G.natDegree D → K} {p : I → BiPoly} :
      Rep G D a b f p → Rep G D a b (c • f) (c • p)

namespace Rep
variable {f g : StdCore I G.natDegree D → K} {p q : I → BiPoly}

lemma sub (hf : Rep G D a b f p) (hg : Rep G D a b g q) :
    Rep G D a b (f-g) (p-q) := by
  have hn : (-1:K) • q = -q := by module
  simpa only [hn,neg_one_smul, sub_eq_add_neg] using hf.add (hg.smul (-1))

lemma sum {J : Type} (s : Finset J) (f : J → StdCore I G.natDegree D → K)
    (p : J → I → BiPoly) (h : ∀ j ∈ s, Rep G D a b (f j) (p j)) :
    Rep G D a b (∑ j ∈ s, f j) (∑ j ∈ s, p j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

end Rep

end
end FullMoment.Window

namespace FullMoment.Affine
open Dwork Polynomial Finset
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {e : ℕ} {π : K}

abbrev OutForm (I : Type) (e : ℕ) := Laurent (Core (Aux I) e)
abbrev outFormDeg (d : I → ℕ) (e : ℕ) := laurentDeg (coreDeg (AuxDeg d) e)
abbrev packForm (q : OutForm I e) : Src (Out I e) → K := q ∘ packOut
abbrev projOutForm (π : K) (D : Polynomial K) (q : OutForm I e) :=
  sourceVWProj π D (packForm q)

variable {q g : OutForm I e}

lemma OC.packForm (h : OC (outFormDeg d e) q) :
    OC (srcDeg (outDeg d e) 1) (packForm q) :=
  h.select packOut 0 (by intro z; rw [outDeg_eq,add_zero])

lemma OC.unpackForm {f : Src (Out I e) → K} (h : OC (srcDeg (outDeg d e) 1) f) :
    OC (outFormDeg d e) (f ∘ unpackOut) :=
  h.select unpackOut 0 (by intro z; rw [outDeg_eq,add_zero]; exact le_rfl)

lemma OC.outForm_outMul (h : OC (outFormDeg d e) q) (A : Polynomial K) :
    OC (outFormDeg d e) (outMul A q) := (h.packForm.baseMul A).unpackForm

lemma OC.outForm_shift (h : OC (outFormDeg d e) q) :
    OC (outFormDeg d e) (shiftG q) :=
  h.select (e := outFormDeg d e) (fun z => (z.1,z.2-1)) 1 (by intro z; simp only [outFormDeg,laurentDeg]; omega)

lemma OC.outForm_dx (h : OC (outFormDeg d e) q) :
    OC (outFormDeg d e) (outX q) := by
  let f : Core (Aux I) e × ℤ → Core (Aux I) e × ℤ :=
    fun z => if hx : z.1.2.val+1 < e then ((z.1.1,⟨z.1.2.val+1,hx⟩),z.2) else z
  have hf : OC (outFormDeg d e) (q ∘ f) := h.select f 0 (by
    intro z
    unfold f
    split
    · simp only [outFormDeg,laurentDeg,coreDeg]; omega
    · exact le_rfl)
  have hg := (hf.moves (fun z => z.1.2.val+1)).zero_if (fun z => ¬ z.1.2.val+1 < e)
  convert hg using 1
  funext z
  by_cases hx : z.1.2.val+1 < e <;> simp [outX,hx,f]

lemma projOutForm_add (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (outFormDeg d e) q) (hg : OC (outFormDeg d e) g) :
    projOutForm π D (q+g) = projOutForm π D q + projOutForm π D g :=
  sourceVWProj_add hd hπ hq.packForm hg.packForm

lemma projOutForm_sub (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (outFormDeg d e) q) (hg : OC (outFormDeg d e) g) :
    projOutForm π D (q-g) = projOutForm π D q - projOutForm π D g := by
  rw [sub_eq_add_neg,projOutForm_add hd hπ hq (g := -g) hg.neg,sub_eq_add_neg,← neg_one_smul K g]
  change _ + sourceVWProj π D ((-1:K) • packForm g) = _
  rw [sourceVWProj_const,neg_one_smul]

lemma projOutForm_sum (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {J : Type} {s : Finset J} {f : J → OutForm I e}
    (h : ∀ j ∈ s, OC (outFormDeg d e) (f j)) :
    projOutForm π D (∑ j ∈ s, f j) = ∑ j ∈ s, projOutForm π D (f j) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    have hz := projOutForm_add hd hπ (OC.zero (outFormDeg d e)) (OC.zero _)
    rw [add_zero] at hz
    exact add_eq_left.mp hz.symm
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, OC (outFormDeg d e) (f j) := fun j hj => h j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,projOutForm_add hd hπ (h _ (mem_insert_self ..)) (OC.fsum hs),ih hs]

lemma toU_const_on (D : Polynomial K) (f g : Src I → K) (i j : I) (a : K)
    (h : ∀ b t w, f ((i,b),t,w) = a * g ((j,b),t,w))
    (r : Fin D.natDegree) (b u w : ℕ) :
    toU D f (((i,r),b),u,w) = a * toU D g (((j,r),b),u,w) := by
  have ht : tRow f (i,b) w = fun t => a * tRow g (j,b) w t := funext fun t => h b t w
  simp only [toU,bundle,ungroupT,actT,ht,actN_mul]

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {e : ℕ} {π : K}
    {q g : OutForm I e}

lemma projOutForm_local (π : K) (D : Polynomial K) (q g : OutForm I e) (i j : Out I e)
    (a : K) (h : ∀ b t w, packForm q ((i,b),t,w) = a * packForm g ((j,b),t,w))
    (r : Fin D.natDegree) (ℓ : ℤ) :
    projOutForm π D q ((i,r),ℓ) = a * projOutForm π D g ((j,r),ℓ) :=
  sourceVWProj_component π D _ _ (i,r) (j,r) a
    (toU_const_on D (packForm q) (packForm g) i j a h r) ℓ

lemma projOutForm_part (π : K) (D : Polynomial K) (r s : Fin e) (q : OutForm I e) :
    projOutForm π D (partX r s q) = stdPartX r s (projOutForm π D q) := by
  funext z
  obtain ⟨⟨⟨⟨i,u⟩,b⟩,v⟩,ℓ⟩ := z
  by_cases h : u = r
  · rw [stdPartX,ite_eq_left h,← one_mul (projOutForm π D q _)]
    exact projOutForm_local π D _ _ ((i,u),b) ((i,s),b) 1
      (by intro t m w; simp [packForm,packOut,partX,h]) v ℓ
  · rw [stdPartX,ite_eq_right h]
    have hh := projOutForm_local π D (partX r s q) q ((i,u),b) ((i,s),b) 0
      (by intro t m w; simp [packForm,packOut,partX,h]) v ℓ
    rwa [zero_mul] at hh

lemma projOutForm_shift (π : K) (D : Polynomial K) (q : OutForm I e) :
    projOutForm π D (shiftG q) = stdShiftG (projOutForm π D q) := by
  funext z
  obtain ⟨⟨⟨⟨i,u⟩,b⟩,v⟩,ℓ⟩ := z
  have hh := projOutForm_local π D (shiftG q) q ((i,u),b) ((i,u),b-1) 1
    (by intro t m w; rw [one_mul]; rfl) v ℓ
  rw [one_mul] at hh
  exact hh

lemma projOutForm_log (π : K) (D : Polynomial K) (q : OutForm I e) :
    projOutForm π D (laurentConn q) = stdLog (projOutForm π D q) := by
  funext z
  obtain ⟨⟨⟨⟨i,u⟩,b⟩,v⟩,ℓ⟩ := z
  exact projOutForm_local π D (laurentConn q) q ((i,u),b) ((i,u),b+1) ((b:K)+1/2)
    (fun _ _ _ => rfl) v ℓ

lemma projOutForm_dx (π : K) (D : Polynomial K) (q : OutForm I e) :
    projOutForm π D (outX q) = stdOutX (projOutForm π D q) := by
  funext z
  obtain ⟨⟨⟨⟨i,u⟩,b⟩,v⟩,ℓ⟩ := z
  by_cases h : u.val+1 < e
  · rw [stdOutX,dite_eq_left h]
    exact projOutForm_local π D (outX q) q ((i,u),b) ((i,⟨u.val+1,h⟩),b)
      ((u.val+1:ℕ):K) (by intro t m w; simp [packForm,packOut,outX,h]) v ℓ
  · rw [stdOutX,dite_eq_right h]
    have hh := projOutForm_local π D (outX q) q ((i,u),b) ((i,u),b) 0
      (by intro t m w; simp [packForm,packOut,outX,h]) v ℓ
    rwa [zero_mul] at hh

lemma projOutForm_poly (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hq : OC (outFormDeg d e) q) (A : Polynomial K) :
    projOutForm π D (outMul A q) = plainPoly hd A (projOutForm π D q) :=
  sourceVWProj_poly hd hπ hq.packForm A

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset Function
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K} {P : BiPoly}
    {q : OutForm I P.natDegree}

lemma OC.outForm_mulXpart (hq : OC (outFormDeg d P.natDegree) q) (he : 0 < P.natDegree)
    (r : Fin P.natDegree) : OC (outFormDeg d P.natDegree) (mulXpart P he r q) := by
  rw [mulXpart]
  split
  · exact hq.partX _ _
  · exact ((hq.partX _ _).outForm_shift).sub
      (OC.fsum fun s _ => (hq.partX s r).outForm_outMul _)

lemma OC.outForm_mulX (hq : OC (outFormDeg d P.natDegree) q) (he : 0 < P.natDegree) :
    OC (outFormDeg d P.natDegree) (mulXcoord P he q) :=
  OC.fsum fun r _ => hq.outForm_mulXpart he r

lemma OC.outForm_iterate (hq : OC (outFormDeg d P.natDegree) q) (he : 0 < P.natDegree)
    (n : ℕ) : OC (outFormDeg d P.natDegree) ((mulXcoord P he)^[n] q) := by
  induction n with
  | zero => exact hq
  | succ n ih => rw [iterate_succ_apply']; exact ih.outForm_mulX he

lemma OC.outForm_bi (hq : OC (outFormDeg d P.natDegree) q) (he : 0 < P.natDegree)
    (A : BiPoly) : OC (outFormDeg d P.natDegree) (FullMoment.Affine.biAct P he A q) :=
  OC.fsum fun r _ => (hq.outForm_iterate he r).outForm_outMul _

lemma projOutForm_mulXpart (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (he : 0 < P.natDegree)
    (hq : OC (outFormDeg d P.natDegree) q) (r : Fin P.natDegree) :
    projOutForm π D (mulXpart P he r q) = stdMulXpart P he hd r (projOutForm π D q) := by
  rw [mulXpart,stdMulXpart]
  split
  · exact projOutForm_part _ _ _ _ _
  have hs (s : Fin P.natDegree) (_ : s ∈ univ) :=
    (hq.partX s r).outForm_outMul (P.coeff s.val)
  rw [projOutForm_sub hd hπ ((hq.partX (firstX he) r).outForm_shift) (OC.fsum hs),
    projOutForm_shift,projOutForm_part,projOutForm_sum hd hπ hs]
  congr 1
  exact sum_congr rfl fun s _ => by
    rw [projOutForm_poly hd hπ (hq.partX s r),projOutForm_part]

lemma projOutForm_mulX (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (he : 0 < P.natDegree)
    (hq : OC (outFormDeg d P.natDegree) q) :
    projOutForm π D (mulXcoord P he q) = stdMulX P he hd (projOutForm π D q) := by
  rw [mulXcoord,stdMulX,projOutForm_sum hd hπ (fun r _ => hq.outForm_mulXpart he r)]
  exact sum_congr rfl fun r _ => projOutForm_mulXpart hd hπ he hq r

lemma projOutForm_iterate (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (he : 0 < P.natDegree)
    (hq : OC (outFormDeg d P.natDegree) q) (n : ℕ) :
    projOutForm π D ((mulXcoord P he)^[n] q) =
      (stdMulX P he hd)^[n] (projOutForm π D q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',
      projOutForm_mulX hd hπ he (hq.outForm_iterate he n),ih]

lemma projOutForm_bi (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (he : 0 < P.natDegree)
    (hq : OC (outFormDeg d P.natDegree) q) (A : BiPoly) :
    projOutForm π D (biAct P he A q) = stdBiAct P he hd A (projOutForm π D q) := by
  rw [biAct,stdBiAct,projOutForm_sum hd hπ
    (fun r _ => (hq.outForm_iterate he r).outForm_outMul (A.coeff r))]
  exact sum_congr rfl fun r _ => by
    rw [projOutForm_poly hd hπ (hq.outForm_iterate he r),projOutForm_iterate hd hπ he hq]

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {π : K} {P : BiPoly}
    {c : ℕ} {f : Src (Out I P.natDegree) → K}

theorem sourceVWProj_firstDX (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (outDeg d P.natDegree) 1) f) :
    sourceVWProj π D (firstDX π P he f) = standardDX P he hd (sourceVWProj π D f) := by
  let q : OutForm I P.natDegree := f ∘ unpackOut
  have hq : OC (outFormDeg d P.natDegree) q := hf.unpackForm
  have hl : OC (outFormDeg d P.natDegree) (laurentConn q) := hq.laurentConn hπ
  change projOutForm π D (outX q + redBi π P he (derivative P) (laurentConn q)) = _
  rw [redBi_act hc he hp hP hπ hl,
    projOutForm_add hd hπ hq.outForm_dx (hl.outForm_bi he _),
    projOutForm_dx,projOutForm_bi hd hπ he hl,projOutForm_log]
  rfl

theorem sourceVWProj_firstDT (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (outDeg d P.natDegree) 1) f) :
    sourceVWProj π D (firstDT π P he D f) = standardDT P he hd (sourceVWProj π D f) := by
  let q : OutForm I P.natDegree := f ∘ unpackOut
  have hq : OC (outFormDeg d P.natDegree) q := hf.unpackForm
  have hl : OC (outFormDeg d P.natDegree) (laurentConn q) := hq.laurentConn hπ
  change sourceVWProj π D (sourceT π D f + packForm (redBi π P he (dt P) (laurentConn q))) = _
  rw [redBi_act hc he hp hP hπ hl,sourceVWProj_add hd hπ (hf.sourceT π D)
    ((hl.outForm_bi he (dt P)).packForm),sourceVWProj_rational hd hπ hf]
  change _ + projOutForm π D (biAct P he (dt P) (laurentConn q)) = _
  rw [projOutForm_bi hd hπ he hl,projOutForm_log]
  rfl

end
end FullMoment.Affine

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Polynomial K} {D : Polynomial K}
    {a : J → K} {W : J → Index (Fin 6)} {c : ℕ}

theorem Good.six_standard (h : Good b D c) (e : Order (Fin 6)) (he : phaseForm a W = sixOver b D) :
    ∃ E : Fin 6 → Module.End K (plainSpace b D),
      Koszul.Reduces univ (Koszul.direction sixMask ∅ a W) {0,1} E 4 ∧
      (∀ x, (E 1 x).val = Affine.standardDX (biRoots b) h.deg h.main x.val) ∧
      (∀ x, (E 0 x).val = Affine.standardDT (biRoots b) h.deg h.main x.val) := by
  obtain ⟨E,hE,hx,ht⟩ := h.six_actual e he
  refine ⟨E,hE,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := h.plainSecond_surj x
    rw [hx,Affine.sourceVWProj_firstDX h.weight h.deg (Connection.roots_monic b)
      h.bound h.main gamma_norm_three y.property]
    rfl
  · intro x
    obtain ⟨y,rfl⟩ := h.plainSecond_surj x
    rw [ht,Affine.sourceVWProj_firstDT h.weight h.deg (Connection.roots_monic b)
      h.bound h.main gamma_norm_three y.property]
    rfl

theorem Good.six_clear (h : Good b D c) (e : Order (Fin 6)) (he : phaseForm a W = sixOver b D)
    (hi : ∀ x : plainSpace b D, Affine.standardDX (biRoots b) h.deg h.main x.val = 0 → x.val = 0) :
    ClearBelow sixMask ∅ a W e 5 := by
  obtain ⟨E,hE,hx,_⟩ := h.six_standard e he
  refine hE.below_succ e (fun x hu => Subtype.ext (hi x ?_))
  rw [← hx,hu 1 (by simp)]
  rfl

end
end FullMoment.Forms.Slots

noncomputable section
namespace FullMoment.Affine

open Polynomial Function Finset

variable {I : Type} {d : I → ℕ} {D : Polynomial K} {e : ℕ}

def stdH (e : ℕ) (D : Polynomial K) : StdCore (I × ℕ) e D ≃ VTag (Out I e) D where
  toFun z := (((((z.1.1.1.1.1,z.1.1.1.2),z.1.1.2),z.1.2),z.1.1.1.1.2),z.2)
  invFun z := (((((z.1.1.1.1.1,z.1.2),z.1.1.1.1.2),z.1.1.1.2),z.1.1.2),z.2)
  left_inv _ := rfl
  right_inv _ := rfl

def toStd (e : ℕ) (D : Polynomial K) (q : VTag (Out I e) D → K) :
    StdCore (I × ℕ) e D → K := q ∘ stdH e D

def fromStd (e : ℕ) (D : Polynomial K) (q : StdCore (I × ℕ) e D → K) :
    VTag (Out I e) D → K := q ∘ (stdH e D).symm

lemma stdH_deg (d : I → ℕ) (z : StdCore (I × ℕ) e D) :
    stdDeg (lineDeg d) e D z = tagDeg (outDeg d e) D (stdH e D z) := by
  simp only [stdDeg,uvDeg,tagDeg,gaugeDeg,lineDeg,outDeg,laurentDeg,frontDeg,stdH,Equiv.coe_fn_mk]
  omega

lemma OC.toStd {q : VTag (Out I e) D → K} (hq : OC (tagDeg (outDeg d e) D) q) :
    OC (stdDeg (lineDeg d) e D) (toStd e D q) :=
  hq.select (stdH e D) 0 (by intro z; rw [stdH_deg,add_zero])

lemma OC.fromStd {q : StdCore (I × ℕ) e D → K} (hq : OC (stdDeg (lineDeg d) e D) q) :
    OC (tagDeg (outDeg d e) D) (fromStd e D q) :=
  hq.select (stdH e D).symm 0 (by intro z; rw [stdH_deg,Equiv.apply_symm_apply,add_zero])

lemma toStd_sum {J : Type} (s : Finset J) (f : J → VTag (Out I e) D → K) :
    toStd e D (∑ i ∈ s, f i) = ∑ i ∈ s, toStd e D (f i) := by
  funext z
  simp [toStd,Finset.sum_apply]

lemma toStd_mulTpart (hd : Mono D) (r : Fin D.natDegree) (q : VTag (Out I e) D → K) :
    toStd e D (mulTpart hd r q) = plainMulPart hd r (toStd e D q) := by
  unfold mulTpart plainMulPart
  split
  · rfl
  funext z
  simp [toStd,stdH,Finset.sum_apply,part,plainPart,shiftU,plainShift]

lemma toStd_mulT (hd : Mono D) (q : VTag (Out I e) D → K) :
    toStd e D (mulTcoord hd q) = plainMulT hd (toStd e D q) := by
  rw [mulTcoord,plainMulT,toStd_sum]
  exact Finset.sum_congr rfl (fun i _ => toStd_mulTpart hd i q)

lemma toStd_poly (hd : Mono D) (A : Polynomial K) (q : VTag (Out I e) D → K) :
    toStd e D (polyAct hd A q) = plainPoly hd A (toStd e D q) := by
  have hi : Semiconj (toStd (I := I) e D) (mulTcoord hd) (plainMulT hd) := toStd_mulT hd
  rw [polyAct,plainPoly,toStd_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← hi.iterate_right r q]
  rfl

def stdHPrev (M : ℕ) (q : StdCore (I × ℕ) e D → K) : StdCore (I × ℕ) e D → K :=
  fun z => if z.1.1.1.1.2 = 0 then 0 else
    q (((((z.1.1.1.1.1,z.1.1.1.1.2-1),z.1.1.1.2),z.1.1.2),z.1.2),z.2+M)

def stdHLog (π : K) (M : ℕ) (q : StdCore (I × ℕ) e D → K) : StdCore (I × ℕ) e D → K :=
  plainLog D q + (π * (-(M:K))) • stdHPrev M q

lemma toStd_log (π : K) (M : ℕ) (q : VTag (Out I e) D → K) :
    toStd e D (redLog π D M q) = stdHLog π M (toStd e D q) := by
  funext z
  by_cases h : z.1.1.1.1.2 = 0 <;>
    simp [stdHLog,plainLog,stdHPrev,toStd,stdH,redLog,slide,h,mul_assoc]

def stdHT (π : K) (hd : Mono D) (M : ℕ) (q : StdCore (I × ℕ) e D → K) :
    StdCore (I × ℕ) e D → K :=
  plainLower D q + plainUnshift D (plainPoly hd (derivative D) (stdHLog π M q))

lemma toStd_rational (π : K) (hd : Mono D) (M : ℕ) (q : VTag (Out I e) D → K) :
    toStd e D (rationalT π hd M q) = stdHT π hd M (toStd e D q) := by
  change plainLower D (toStd e D q) +
    plainUnshift D (toStd e D (polyAct hd (derivative D) (redLog π D M q))) = _
  rw [toStd_poly hd,toStd_log,stdHT]

def standardHDT (π : K) (P : BiPoly) (he : 0 < P.natDegree) (hd : Mono D) (M : ℕ)
    (q : StdCore (I × ℕ) P.natDegree D → K) : StdCore (I × ℕ) P.natDegree D → K :=
  stdHT π hd M q + stdBiAct P he hd (dt P) (stdLog q)

end FullMoment.Affine
end
