import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Horizontal
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Representation
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BandOp
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ActionX

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

structure XRegular {G : BiPoly} (_he : 0 < G.natDegree) (c : ℕ) : Prop where
  pos : 0 < c
  monic : G.Monic
  good : GoodPoly c (c*G.natDegree) G

lemma OC.lift_std (hd : Mono D) {f : StdCore I e D → K} (hf : OC (stdDeg d e D) f) :
    ∃ q, OC (outFormDeg d e) q ∧ projOutForm (dworkGamma 3) D q = f := by
  obtain ⟨q,hq,hqf⟩ := sourceVW_surj hd gamma_norm_three hf
  exact ⟨q ∘ unpackOut,hq.unpackForm,hqf⟩

namespace XRegular
variable (h : XRegular he c) (hd : Mono D) {f : StdCore I G.natDegree D → K}
include h

lemma push {q : OutForm I G.natDegree} (hq : OC (outFormDeg d G.natDegree) q) (A : BiPoly) :
    projOutForm (dworkGamma 3) D (redBi (dworkGamma 3) G he A q) =
      stdBiAct G he hd A (projOutForm (dworkGamma 3) D q) := by
  rw [redBi_act h.pos he h.monic h.good gamma_norm_three hq,projOutForm_bi hd gamma_norm_three he hq]

lemma act (hf : OC (stdDeg d G.natDegree D) f) (A : BiPoly) :
    OC (stdDeg d G.natDegree D) (stdBiAct G he hd A f) := by
  obtain ⟨q,hq,rfl⟩ := hf.lift_std hd
  rw [← h.push hd hq]
  exact (hq.redBi h.pos he h.monic h.good gamma_norm_three A).packForm.sourceVWProj hd gamma_norm_three

lemma act_mul (hf : OC (stdDeg d G.natDegree D) f) (A B : BiPoly) :
    stdBiAct G he hd (A*B) f = stdBiAct G he hd A (stdBiAct G he hd B f) := by
  obtain ⟨q,hq,rfl⟩ := hf.lift_std hd
  rw [← h.push hd hq,redBi_mul h.pos he h.monic h.good gamma_norm_three hq,
    h.push hd (hq.redBi h.pos he h.monic h.good gamma_norm_three B),h.push hd hq]

lemma act_add (hf : OC (stdDeg d G.natDegree D) f) (A B : BiPoly) :
    stdBiAct G he hd (A+B) f = stdBiAct G he hd A f + stdBiAct G he hd B f := by
  obtain ⟨q,hq,rfl⟩ := hf.lift_std hd
  rw [← h.push hd hq,redBi_add h.pos he h.monic h.good gamma_norm_three hq,
    projOutForm_add hd gamma_norm_three (hq.redBi h.pos he h.monic h.good gamma_norm_three A)
      (hq.redBi h.pos he h.monic h.good gamma_norm_three B),h.push hd hq,h.push hd hq]

lemma act_self (hf : OC (stdDeg d G.natDegree D) f) :
    stdBiAct G he hd G f = stdShiftG f := by
  obtain ⟨q,hq,rfl⟩ := hf.lift_std hd
  rw [← h.push hd hq,redBi_self h.pos he h.monic h.good gamma_norm_three hq,projOutForm_shift]

lemma act_C (hf : OC (stdDeg d G.natDegree D) f) (A : Polynomial K) :
    stdBiAct G he hd (C A) f = plainPoly hd A f := by
  obtain ⟨q,hq,rfl⟩ := hf.lift_std hd
  rw [← h.push hd hq,redBi_C h.pos he h.monic h.good gamma_norm_three hq,
    projOutForm_poly hd gamma_norm_three hq]

lemma act_comm (hf : OC (stdDeg d G.natDegree D) f) (A : BiPoly) (S : Polynomial K) :
    plainPoly hd S (stdBiAct G he hd A f) = stdBiAct G he hd A (plainPoly hd S f) := by
  rw [← h.act_C hd (h.act hd hf A),← h.act_mul hd hf,mul_comm,h.act_mul hd hf,h.act_C hd hf]

end XRegular

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open Function
variable {J : Type} (hd : Mono D)

lemma xPlain_part (r : Fin D.natDegree) (f : UVCore I D → K) (g : UVCore J D → K)
    (i : I) (j : J) (a : K) (h : ∀ s m, f ((i,s),m) = a * g ((j,s),m)) (s m) :
    plainMulPart hd r f ((i,s),m) = a * plainMulPart hd r g ((j,s),m) := by
  unfold plainMulPart
  split
  · simp only [plainPart,h,mul_ite,mul_zero]
  simp only [Pi.sub_apply,plainShift,plainPart,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h,
    mul_sub,Finset.mul_sum,mul_ite,mul_zero]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  split <;> ring

lemma xPlain_iter (n : ℕ) (f : UVCore I D → K) (g : UVCore J D → K)
    (i : I) (j : J) (a : K) (h : ∀ s m, f ((i,s),m) = a * g ((j,s),m)) (s m) :
    (plainMulT hd)^[n] f ((i,s),m) = a * (plainMulT hd)^[n] g ((j,s),m) := by
  induction n generalizing s m with
  | zero => exact h s m
  | succ n ih =>
    simp only [iterate_succ_apply',plainMulT,Finset.sum_apply,Finset.mul_sum]
    exact sum_congr rfl fun r _ => xPlain_part hd r _ _ i j a ih s m

lemma xPlain_local (A : Polynomial K) (f : UVCore I D → K) (g : UVCore J D → K)
    (i : I) (j : J) (a : K) (h : ∀ s m, f ((i,s),m) = a * g ((j,s),m)) (s m) :
    plainPoly hd A f ((i,s),m) = a * plainPoly hd A g ((j,s),m) := by
  simp only [plainPoly,Finset.sum_apply,Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,xPlain_iter hd r f g i j a h]
  ring

lemma xPlain_t (f : UVCore I D → K) (g : UVCore J D → K)
    (i : I) (j : J) (a : K) (h : ∀ s m, f ((i,s),m) = a * g ((j,s),m)) (s m) :
    plainT hd f ((i,s),m) = a * plainT hd g ((j,s),m) := by
  rw [plainT,plainT,Pi.add_apply,Pi.add_apply,mul_add]
  congr 1
  · unfold plainLower
    split
    · rw [h]; ring
    · rw [mul_zero]
  exact xPlain_local hd _ _ _ i j a (fun s m => by simp only [plainLog,h]; ring) s (m+1)

def xPlain_map (I : Type) (A : Polynomial K) : Module.End K (UVCore I D → K) where
  toFun := plainPoly hd A
  map_add' f g := by
    simp only [plainPoly,fun n => ((band_plainMulT (fun _ : I => 0) hd).iter n).add f g,
      smul_add,Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [plainPoly,fun n => ((band_plainMulT (fun _ : I => 0) hd).iter n).smul a f,
      RingHom.id_apply,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

lemma xPlain_oc (A : Polynomial K) {f : UVCore I D → K} (hf : OC (uvDeg d D) f) :
    OC (uvDeg d D) (plainPoly hd A f) := by
  obtain ⟨y,hy,rfl⟩ := sourceVW_surj hd gamma_norm_three hf
  rw [← sourceVWProj_poly hd gamma_norm_three hy]
  exact (hy.baseMul A).sourceVWProj hd gamma_norm_three

lemma xPlain_zero (f : UVCore I D → K) : plainPoly hd 0 f = 0 := by simp [plainPoly]

lemma xPlain_C (a : K) (f : UVCore I D → K) : plainPoly hd (C a) f = a • f := by
  simp [plainPoly]


end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

variable (hd : Mono D)

lemma xPlain_mul_C (A : Polynomial K) (a : K) (f : UVCore I D → K) :
    plainPoly hd (A * C a) f = a • plainPoly hd A f := by
  by_cases ha : a = 0
  · rw [ha,map_zero,mul_zero,xPlain_zero,zero_smul]
  rw [plainPoly,plainPoly,natDegree_mul_C ha,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_mul_C,mul_comm,smul_smul]

lemma xPlain_neg (A : Polynomial K) (f : UVCore I D → K) :
    plainPoly hd (-A) f = -plainPoly hd A f := by
  simp only [plainPoly,natDegree_neg,coeff_neg,neg_smul,sum_neg_distrib]

lemma xPlain_add (A : Polynomial K) (f g : UVCore I D → K) :
    plainPoly hd A (f+g) = plainPoly hd A f + plainPoly hd A g :=
  map_add (xPlain_map hd I A) f g

lemma xPlain_const (A : Polynomial K) (a : K) (f : UVCore I D → K) :
    plainPoly hd A (a • f) = a • plainPoly hd A f :=
  map_smul (xPlain_map hd I A) a f

lemma xPlain_empty (A : Polynomial K) :
    plainPoly hd A (0 : UVCore I D → K) = 0 := map_zero (xPlain_map hd I A)

lemma xPlain_out (A : Polynomial K) (f : StdCore I e D → K) :
    plainPoly hd A (stdOutX f) = stdOutX (plainPoly hd A f) := by
  funext z
  rcases z with ⟨⟨⟨⟨i,r⟩,b⟩,s⟩,m⟩
  conv_rhs => unfold stdOutX
  split
  · rename_i h
    exact xPlain_local hd A (stdOutX f) f ((i,r),b) ((i,⟨r.val+1,h⟩),b) (((r.val+1 : ℕ) : K))
      (by intros; simp [stdOutX,h]) s m
  · rename_i h
    simpa only [zero_mul] using xPlain_local hd A (stdOutX f) f ((i,r),b) ((i,r),b) 0
      (by intros; simp [stdOutX,h]) s m

lemma xPlain_log (A : Polynomial K) (f : StdCore I e D → K) :
    plainPoly hd A (stdLog f) = stdLog (plainPoly hd A f) := by
  funext z
  exact xPlain_local hd A (stdLog f) f _ _ _ (by intros; rfl) z.1.2 z.2

namespace XRegular
variable (h : XRegular he c) {f : StdCore I G.natDegree D → K}
include h

def actMap (h : XRegular he c) (I : Type) (A : BiPoly) : Module.End K (StdCore I G.natDegree D → K) where
  toFun := stdBiAct G he hd A
  map_add' f g := by
    simp only [stdBiAct,fun n => ((band_stdMulX (fun _ : I => 0) he hd h.good).iter n).add f g,
      xPlain_add,Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [stdBiAct,fun n => ((band_stdMulX (fun _ : I => 0) he hd h.good).iter n).smul a f,
      xPlain_const,RingHom.id_apply,Finset.smul_sum]

lemma act_scale (hf : OC (stdDeg d G.natDegree D) f) (a : K) (A : BiPoly) :
    stdBiAct G he hd (a • A) f = a • stdBiAct G he hd A f := by
  have ht : C (C a) * A = a • A := by
    ext i j
    rw [coeff_C_mul,C_mul']
    simp only [AddMonoidAlgebra.coeff_smul_apply]
  rw [← ht,h.act_mul hd hf,h.act_C hd (h.act hd hf A),xPlain_C]

lemma dx_poly (hf : OC (stdDeg d G.natDegree D) f) (S : Polynomial K) :
    plainPoly hd S (standardDX G he hd f) = standardDX G he hd (plainPoly hd S f) := by
  rw [standardDX,standardDX,xPlain_add,h.act_comm hd ((band_stdLog d _ D).oc hf),
    xPlain_out,xPlain_log]

end XRegular

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open Function
variable (hd : Mono D)

def xAtom (r : Fin e) (b : ℤ) (f : UVCore I D → K) : StdCore I e D → K :=
  fun z => if z.1.1.1.2 = r ∧ z.1.1.2 = b then f ((z.1.1.1.1,z.1.2),z.2) else 0

lemma xAtom_oc {f : UVCore I D → K} (hf : OC (uvDeg d D) f) (r : Fin e) (b : ℤ) :
    OC (stdDeg d e D) (xAtom r b f) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  refine ⟨ρ,C/ρ^(r.val+b.natAbs),hρ,hρ1,by positivity,fun z => ?_⟩
  rw [xAtom]
  split
  · rename_i h
    refine (hf _).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    have he : uvDeg d D ((z.1.1.1.1,z.1.2),z.2) + (r.val+b.natAbs) = stdDeg d e D z := by
      simp only [stdDeg,uvDeg,laurentDeg,outDeg,frontDeg,h.1,h.2]; omega
    rw [he]
  · rw [norm_zero]; positivity

lemma xAtom_poly (A : Polynomial K) (r : Fin e) (b : ℤ) (f : UVCore I D → K) :
    plainPoly hd A (xAtom r b f) = xAtom r b (plainPoly hd A f) := by
  funext z
  conv_rhs => unfold xAtom
  split
  · rename_i h
    simpa only [one_mul] using xPlain_local hd A (xAtom r b f) f z.1.1 z.1.1.1.1 1
      (by intros; simp [xAtom,h]) z.1.2 z.2
  · rename_i h
    simpa only [zero_mul] using xPlain_local hd A (xAtom r b f) f z.1.1 z.1.1.1.1 0
      (by intros; simp [xAtom,h]) z.1.2 z.2

lemma xAtom_step (r : Fin G.natDegree) (hr : r.val+1 < G.natDegree) (b : ℤ)
    (f : UVCore I D → K) :
    stdMulX G he hd (xAtom r b f) = xAtom ⟨r.val+1,hr⟩ b f := by
  rw [stdMulX,sum_eq_single_of_mem r (mem_univ _)]
  · rw [stdMulXpart,dite_eq_left hr]
    funext z
    simp [stdPartX,xAtom,ite_and]
  intro s _ hs
  have hu (t : Fin G.natDegree) : stdPartX t s (xAtom r b f) = 0 := by
    funext z
    simp [stdPartX,xAtom,hs]
  rw [stdMulXpart]
  split
  · exact hu _
  · simp [hu,xPlain_empty,show stdShiftG (0 : StdCore I G.natDegree D → K) = 0 from rfl]

lemma xAtom_iter (n : ℕ) (hn : n < G.natDegree) (b : ℤ) (f : UVCore I D → K) :
    (stdMulX G he hd)^[n] (xAtom (firstX he) b f) = xAtom ⟨n,hn⟩ b f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih (by omega),xAtom_step hd _ hn]

def xSeries (hd : Mono D) (e : ℕ) (b : ℤ) (A : BiPoly) (f : UVCore I D → K) :
    StdCore I e D → K := fun z =>
  if z.1.1.2 = b then plainPoly hd (A.coeff z.1.1.1.2.val) f ((z.1.1.1.1,z.1.2),z.2) else 0

lemma xSeries_act {A : BiPoly} (hA : A.natDegree < G.natDegree) (b : ℤ)
    (f : UVCore I D → K) :
    stdBiAct G he hd A (xAtom (firstX he) b f) = xSeries hd G.natDegree b A f := by
  funext z
  simp only [stdBiAct,Finset.sum_apply]
  rw [sum_eq_single z.1.1.1.2.val]
  · rw [xAtom_iter hd _ z.1.1.1.2.isLt,xAtom_poly]
    simp [xAtom,xSeries]
  · intro n hn hne
    have hlt : n < G.natDegree := by rw [mem_range] at hn; omega
    rw [xAtom_iter hd _ hlt,xAtom_poly]
    have hne' : z.1.1.1.2 ≠ ⟨n,hlt⟩ := fun h => hne (congrArg Fin.val h.symm)
    simp [xAtom,hne']
  · intro hh
    have hi : A.natDegree < z.1.1.1.2.val := by rw [mem_range] at hh; omega
    rw [coeff_eq_zero_of_natDegree_lt hi,xPlain_zero]
    rfl


end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open FullMoment.Connection
variable (hd : Mono D)

lemma xSeries_log (A : BiPoly) (f : UVCore I D → K) :
    stdLog (xSeries hd e 0 A f) = halfShift 1 • xSeries hd e (-1) A f := by
  funext z
  by_cases hb : z.1.1.2 = -1
  · simp only [stdLog,xSeries,Pi.smul_apply,smul_eq_mul,hb,neg_add_cancel,ite_true,halfShift,
      Int.cast_neg,Int.cast_one,Nat.cast_one]
    ring
  · have he : z.1.1.2+1 ≠ 0 := by omega
    simp [stdLog,xSeries,hb,he]

lemma xSeries_dx {A : BiPoly} (ha : A.natDegree < e) (f : UVCore I D → K) :
    stdOutX (xSeries hd e 0 A f) = xSeries hd e 0 (derivative A) f := by
  funext z
  simp only [stdOutX,xSeries,coeff_derivative]
  rw [← Nat.cast_add_one,← C_eq_natCast,xPlain_mul_C]
  split
  · simp only [Pi.smul_apply,smul_eq_mul,mul_ite,mul_zero]
  · rename_i h
    have ha' : A.natDegree < z.1.1.1.2.val+1 := by omega
    rw [coeff_eq_zero_of_natDegree_lt ha',xPlain_zero]
    simp

lemma xSeries_mono (i : Fin e) (b : ℤ) (f : UVCore I D → K) :
    xSeries hd e b (X^i.val) f = xAtom i b f := by
  funext z
  simp only [xSeries,xAtom,coeff_X_pow]
  by_cases h : z.1.1.1.2 = i
  · simp only [h,↓reduceIte,true_and,← map_one (C : K →+* Polynomial K),xPlain_C,one_smul]
  · have hn : i.val ≠ z.1.1.1.2.val := fun hx => h (Fin.ext hx.symm)
    simp [h,Ne.symm hn,xPlain_zero]

lemma xAtom_shift (i : Fin e) (f : UVCore I D → K) :
    stdShiftG (xAtom i (-1) f) = xAtom i 0 f := by
  funext z
  have hh : z.1.1.2-1 = -1 ↔ z.1.1.2 = 0 := by omega
  simp [stdShiftG,xAtom,hh]

namespace XRegular
variable (h : XRegular he c) {f : UVCore I D → K}
include h

lemma act_smul (A : BiPoly) (a : K) (g : StdCore I G.natDegree D → K) :
    stdBiAct G he hd A (a • g) = a • stdBiAct G he hd A g :=
  map_smul (h.actMap hd I A) a g

lemma series_oc (hf : OC (uvDeg d D) f) {A : BiPoly} (ha : A.natDegree < G.natDegree) (b : ℤ) :
    OC (stdDeg d G.natDegree D) (xSeries hd G.natDegree b A f) := by
  rw [← xSeries_act (he := he) hd ha]
  exact h.act hd (xAtom_oc hf _ _) A

lemma act_g (hf : OC (uvDeg d D) f) {A : BiPoly} (ha : A.natDegree < G.natDegree) :
    stdBiAct G he hd (G*A) (xAtom (firstX he) (-1) f) = xSeries hd G.natDegree 0 A f := by
  have hm := xAtom_oc hf (firstX he) (-1)
  rw [mul_comm,h.act_mul hd hm,h.act_self hd hm,xAtom_shift,xSeries_act hd ha]

lemma dx_kov (hf : OC (uvDeg d D) f) {A : BiPoly} (ha : A.natDegree < G.natDegree) :
    standardDX G he hd (xSeries hd G.natDegree 0 A f) =
      stdBiAct G he hd (kov G 1 A) (xAtom (firstX he) (-1) f) := by
  have hm := xAtom_oc hf (firstX he) (-1)
  have hdA : (derivative A).natDegree < G.natDegree :=
    (natDegree_derivative_le A).trans_lt (by omega)
  rw [standardDX,xSeries_dx hd ha,xSeries_log,h.act_smul,kov,
    h.act_add hd hm,h.act_g hd hf hdA,h.act_scale hd hm,h.act_mul hd hm,xSeries_act hd ha]

end XRegular


end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open FullMoment.Connection
variable (hd : Mono D)

def xRow (e : ℕ) (j : Fin (e-1)) (v : XCore I e D → K) : UVCore I D → K :=
  fun z => v (((z.1.1,j),z.1.2),z.2)

def rowAct (hd : Mono D) (e : ℕ) (u : BiPoly) (f : UVCore I D → K) : XCore I e D → K :=
  fun z => plainPoly hd (u.coeff z.1.1.2.val) f ((z.1.1.1,z.1.2),z.2)

def xExtend (e : ℕ) (j : Fin (e-1)) : Fin e := ⟨j.val,lt_of_lt_of_le j.isLt (Nat.sub_le _ _)⟩

lemma xRow_oc {v : XCore I e D → K} (hv : OC (xDeg d e D) v) (j : Fin (e-1)) :
    OC (uvDeg d D) (xRow e j v) :=
  hv.select (e := uvDeg d D) (fun z : UVCore I D => (((z.1.1,j),z.1.2),z.2)) 0
    (by intro z; simp only [xDeg,uvDeg,frontDeg,laurentDeg]; omega)

lemma xEmbed_oc {v : XCore I e D → K} (hv : OC (stdDeg d e D) (embed v)) :
    OC (xDeg d e D) v := by
  have h : OC (xDeg d e D) (embed v ∘
      (fun z : XCore I e D => ((((z.1.1.1,xExtend e z.1.1.2),0),z.1.2),z.2))) :=
    hv.select (e := xDeg d e D) (fun z : XCore I e D => ((((z.1.1.1,xExtend e z.1.1.2),0),z.1.2),z.2)) 0 (by intro z; simp only [stdDeg,xDeg,uvDeg,outDeg,frontDeg,laurentDeg,xExtend]; omega)
  simpa [Function.comp_def,embed,xExtend] using h

lemma rowAct_embed {u : BiPoly} (hu : u.natDegree < e-1) (f : UVCore I D → K) :
    embed (rowAct hd e u f) = xSeries hd e 0 u f := by
  funext z
  by_cases h : z.1.1.1.2.val < e-1
  · simp [embed,rowAct,xSeries,h]
  · have hlt : u.natDegree < z.1.1.1.2.val := by omega
    simp [embed,xSeries,h,coeff_eq_zero_of_natDegree_lt hlt,xPlain_zero]

lemma xEmbed_sum (v : XCore I e D → K) :
    embed (e := e) v = ∑ j : Fin (e-1), xAtom (xExtend e j) 0 (xRow e j v) := by
  funext z
  simp only [Finset.sum_apply]
  by_cases h : z.1.1.1.2.val < e-1
  · let j : Fin (e-1) := ⟨z.1.1.1.2.val,h⟩
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · by_cases hb : z.1.1.2 = 0 <;> simp [xAtom,xRow,embed,xExtend,j,h,hb]
    · intro k _ hk
      have ht : z.1.1.1.2 ≠ xExtend e k := fun hv => hk (Fin.ext (congrArg (@Fin.val e) hv.symm))
      simp [xAtom,ht]
  · rw [sum_eq_zero]
    · simp [embed,h]
    · intro k _
      have ht : z.1.1.1.2 ≠ xExtend e k := fun hv => h (by rw [hv]; exact k.isLt)
      simp [xAtom,ht]

lemma xEmbed_poly (A : Polynomial K) (v : XCore I e D → K) :
    plainPoly hd A (embed (e := e) v) = embed (plainPoly hd A v) := by
  funext z
  conv_rhs => unfold embed
  split
  · rename_i h
    simpa only [one_mul] using xPlain_local hd A (embed (e := e) v) v z.1.1
      (z.1.1.1.1,⟨z.1.1.1.2.val,h.1⟩) 1 (by intros; simp [embed,h]) z.1.2 z.2
  · rename_i h
    simpa only [zero_mul] using xPlain_local hd A (embed (e := e) v) (embed (e := e) v) z.1.1
      z.1.1 0 (by intros; simp [embed,h]) z.1.2 z.2

lemma xEmbed_t (v : XCore I e D → K) :
    plainT hd (embed (e := e) v) = embed (plainT hd v) := by
  funext z
  conv_rhs => unfold embed
  split
  · rename_i h
    simpa only [one_mul] using xPlain_t hd (embed (e := e) v) v z.1.1
      (z.1.1.1.1,⟨z.1.1.1.2.val,h.1⟩) 1 (by intros; simp [embed,h]) z.1.2 z.2
  · rename_i h
    simpa only [zero_mul] using xPlain_t hd (embed (e := e) v) (embed (e := e) v) z.1.1
      z.1.1 0 (by intros; simp [embed,h]) z.1.2 z.2


end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open FullMoment.Connection
variable (hd : Mono D)

lemma xEmbed_fin {J : Type} [Fintype J] (v : J → XCore I e D → K) :
    embed (e := e) (∑ j, v j) = ∑ j, embed (v j) := by
  funext z
  simp only [embed,Finset.sum_apply]
  split <;> simp

lemma xLog_fin {J : Type} [Fintype J] (v : J → StdCore I e D → K) :
    stdLog (∑ j, v j) = ∑ j, stdLog (v j) := by
  funext z
  simp only [stdLog,Finset.sum_apply,Finset.mul_sum]

lemma xPlain_fin {J : Type} [Fintype J] (S : Polynomial K) (v : J → UVCore I D → K) :
    plainPoly hd S (∑ j, v j) = ∑ j, plainPoly hd S (v j) :=
  map_sum (xPlain_map hd I S) _ _

namespace XRegular
variable (h : XRegular he c) {f : UVCore I D → K}
include h

lemma act_fin {J : Type} [Fintype J] (A : BiPoly) (v : J → StdCore I G.natDegree D → K) :
    stdBiAct G he hd A (∑ j, v j) = ∑ j, stdBiAct G he hd A (v j) :=
  map_sum (h.actMap hd I A) _ _

lemma dx_fin {J : Type} [Fintype J] (v : J → StdCore I G.natDegree D → K) :
    standardDX G he hd (∑ j, v j) = ∑ j, standardDX G he hd (v j) :=
  map_sum (stdDXMap I he hd h.good) _ _

lemma column (hf : OC (uvDeg d D) f) (S : Polynomial K) (j : Fin (G.natDegree-1)) {q u : BiPoly}
    (hq : q.natDegree < G.natDegree) (hu : u.natDegree < G.natDegree-1)
    (hr : C S * (halfShift 1 • (dt G * X^j.val)) = kov G 1 q + G*u) :
    plainPoly hd S (stdBiAct G he hd (dt G) (stdLog (xAtom (xExtend G.natDegree j) 0 f))) =
      standardDX G he hd (xSeries hd G.natDegree 0 q f) + embed (rowAct hd G.natDegree u f) := by
  have hm := xAtom_oc hf (firstX he) (-1)
  have hj : (X^(xExtend G.natDegree j).val : BiPoly).natDegree < G.natDegree :=
    (natDegree_X_pow_le _).trans_lt (xExtend G.natDegree j).isLt
  have hA := h.act hd hm (halfShift 1 • (dt G * X^j.val))
  have ht := h.act_mul hd hm (C S) (halfShift 1 • (dt G * X^j.val))
  rw [hr,h.act_C hd hA,h.act_add hd hm,h.act_g hd hf (lt_of_lt_of_le hu (Nat.sub_le _ _)),
    h.act_scale hd hm,h.act_mul hd hm (dt G) _] at ht
  rw [← xSeries_mono hd,xSeries_log,h.act_smul,← xSeries_act (he := he) hd hj,
    h.dx_kov hd hf hq,rowAct_embed hd hu]
  exact ht.symm

lemma residual (S : Polynomial K) {v : XCore I G.natDegree D → K}
    (hv : OC (xDeg d G.natDegree D) v) (q u : Fin (G.natDegree-1) → BiPoly)
    (hq : ∀ j, (q j).natDegree < G.natDegree) (hu : ∀ j, (u j).natDegree < G.natDegree-1)
    (hr : ∀ j : Fin (G.natDegree-1), C S * (halfShift 1 • (dt G * X^j.val)) = kov G 1 (q j) + G*(u j)) :
    plainPoly hd S (standardDT G he hd (embed v)) =
      standardDX G he hd (∑ j, xSeries hd G.natDegree 0 (q j) (xRow G.natDegree j v)) +
      embed (plainPoly hd S (plainT hd v) + ∑ j, rowAct hd G.natDegree (u j) (xRow G.natDegree j v)) := by
  rw [standardDT,xPlain_add,xEmbed_t,xEmbed_poly,h.dx_fin hd,embed_add,xEmbed_fin]
  conv_lhs =>
    rhs
    rw [xEmbed_sum,xLog_fin,h.act_fin hd,xPlain_fin]
  have hs := Finset.sum_congr (s₁ := (univ : Finset (Fin (G.natDegree-1)))) rfl fun j _ =>
    h.column hd (xRow_oc hv j) S j (hq j) (hu j) (hr j)
  rw [sum_add_distrib] at hs
  rw [hs]
  abel

end XRegular

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open FullMoment.Connection
variable (hd : Mono D)

namespace XRegular
variable (h : XRegular he c)
include h

lemma horizontal (hx : ExactX d G he hd) {v : XCore I G.natDegree D → K}
    (hv : OC (xDeg d G.natDegree D) v) (hw : XHorizontal d G he hd v) (S : Polynomial K)
    (q u : Fin (G.natDegree-1) → BiPoly) (hq : ∀ j, (q j).natDegree < G.natDegree)
    (hu : ∀ j, (u j).natDegree < G.natDegree-1)
    (hr : ∀ j : Fin (G.natDegree-1), C S * (halfShift 1 • (dt G * X^j.val)) =
      kov G 1 (q j) + G*(u j)) :
    plainPoly hd S (plainT hd v) + (∑ j, rowAct hd G.natDegree (u j) (xRow G.natDegree j v)) = 0 := by
  obtain ⟨f,hf,hft⟩ := hw
  let w := ∑ j, xSeries hd G.natDegree 0 (q j) (xRow G.natDegree j v)
  let z := plainPoly hd S (plainT hd v) + ∑ j, rowAct hd G.natDegree (u j) (xRow G.natDegree j v)
  have hw' : OC (stdDeg d G.natDegree D) w :=
    (Koszul.oc (stdDeg d G.natDegree D)).sum_mem fun j _ =>
      h.series_oc hd (xRow_oc hv j) (hq j) 0
  have hy : OC (stdDeg d G.natDegree D) (w - plainPoly hd S f) := hw'.sub (xPlain_oc hd S hf)
  have ht : standardDX G he hd (plainPoly hd S f) = standardDX G he hd w + embed z := by
    rw [← h.dx_poly hd hf,hft]
    exact h.residual hd S hv q u hq hu hr
  have hb : standardDX G he hd (w - plainPoly hd S f) + embed z = 0 := by
    have hm : standardDX G he hd (w - plainPoly hd S f) =
        standardDX G he hd w - standardDX G he hd (plainPoly hd S f) :=
      map_sub (stdDXMap I he hd h.good) _ _
    rw [hm,ht]
    abel
  have hz : OC (xDeg d G.natDegree D) z := by
    apply xEmbed_oc
    rw [eq_neg_of_add_eq_zero_right hb]
    exact (hy.standardDX he hd h.good).neg
  exact (hx.zero _ _ hy hz hb).2

lemma matrix (hx : ExactX d G he hd) (hg : 1 < G.natDegree) (hs : Separator G (D^2)) :
    ∃ u : Fin (G.natDegree-1) → BiPoly, ∀ v : XCore I G.natDegree D → K,
      OC (xDeg d G.natDegree D) v → XHorizontal d G he hd v →
      plainPoly hd (D^2) (plainT hd v) +
        (∑ j, rowAct hd G.natDegree (u j) (xRow G.natDegree j v)) = 0 := by
  choose q u hq hu hr using reduce_dt h.monic hg hs
  exact ⟨u,fun _ hv hw => h.horizontal hd hx hv hw (D^2) q u hq hu hr⟩

lemma plain (hx : ExactX noDeg G he hd) (hg : 1 < G.natDegree) (hs : Separator G (D^2)) :
    ∃ A : Unit × Fin (G.natDegree-1) → Unit × Fin (G.natDegree-1) → Polynomial K,
      ∀ v : XCore Unit G.natDegree D → K, OC (xDeg noDeg G.natDegree D) v →
      XHorizontal noDeg G he hd v → PlainHorizontal hd 2 A v := by
  obtain ⟨u,hu⟩ := h.matrix hd hx hg hs
  refine ⟨fun i j => -(u j.2).coeff i.2.val,fun v hv hw i r m => ?_⟩
  have ht := congrFun (hu v hv hw) ((i,r),m)
  simp only [Pi.add_apply,Finset.sum_apply,Pi.zero_apply] at ht
  rw [eq_neg_of_add_eq_zero_left ht,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,xPlain_neg,Pi.neg_apply,sum_neg_distrib]
  apply congrArg Neg.neg
  refine sum_congr rfl fun j _ => ?_
  simpa only [rowAct,one_mul] using xPlain_local hd ((u j).coeff i.2.val)
    (xRow G.natDegree j v) v i.1 ((),j) 1 (by intros; simp [xRow]) r m

end XRegular

end
end FullMoment.Affine

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Polynomial K} {D : Polynomial K}
    {a : J → K} {W : J → Index (Fin 6)} {c : ℕ}

theorem Good.six_rank_exact (h : Good b D c) (e : Order (Fin 6))
    (he : phaseForm a W = sixOver b D)
    (hb : Function.Injective b) (hd : ∀ i, Connection.delta b i ∣ D)
    (hx : Affine.ExactX Affine.noDeg (biRoots b) h.deg h.main) :
    RanksFor (sixOver b D) (Fintype.card ι * (D.natDegree+1)) (Fintype.card ι) := by
  have hr : Affine.XRegular h.deg c := ⟨h.weight,Connection.roots_monic b,h.bound⟩
  obtain ⟨j,hj⟩ := Affine.plain_horizontal_inj
    (Affine.frontDeg Affine.noDeg ((biRoots b).natDegree-1)) h.main
  refine h.six_rank e he hb hd hx j ?_ ?_
  · intro v hv hw hz
    by_cases hg : 1 < (biRoots b).natDegree
    · obtain ⟨A,hA⟩ := hr.plain h.main hx hg (Connection.sep_delta hb h.nonempty hd)
      exact hj 2 A v hv (hA v hv hw) hz
    · funext z
      have := z.1.1.2.isLt
      omega
  · simp [Connection.roots_degree]

end
end FullMoment.Forms.Slots
