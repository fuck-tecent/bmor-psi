import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.PhaseLift
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Coordinates
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Cohomology

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {P : BiPoly} {π : K} {c e : ℕ}

def delayT (m : ℕ) (f : BSeq) : BSeq := fun z =>
  if z.1 < m then 0 else f (z.1-m,z.2)

def incT (m : ℕ) (z : IDX) : IDX := (z.1+m,z.2)

lemma incT_inj (m : ℕ) : Function.Injective (incT m) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  simpa [incT] using h

lemma basisM_inc (P : BiPoly) (m : ℕ) (j i : IDX) :
    basisM P j (incT m i) = delayT m (fun k => basisM P k i) j := by
  obtain ⟨t,x⟩ := j
  simp only [basisM,basisT,coeff_C_mul,incT,delayT,pow_add]
  rw [mul_right_comm]
  by_cases ht : t < m
  · rw [ite_eq_left ht,coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_X_pow,ite_eq_right (by omega : p.2 ≠ m),mul_zero]
  rw [ite_eq_right ht]
  have he := Nat.sub_add_cancel (le_of_not_gt ht)
  conv_lhs => rhs; rw [← he]
  rw [coeff_mul_X_pow]

lemma act_delayT (P : BiPoly) (m : ℕ) (f : BSeq) :
    act (basisM P) (delayT m f) = delayT m (act (basisM P) f) := by
  funext j
  have hs : Function.support (fun i => basisM P j i * delayT m f i) ⊆ Set.range (incT m) := by
    rintro ⟨a,b⟩ h
    by_cases ha : a < m
    · simp [Function.mem_support,delayT,ha] at h
    exact ⟨(a-m,b),by simp [incT,Nat.sub_add_cancel (le_of_not_gt ha)]⟩
  unfold act
  rw [← (incT_inj m).tsum_eq hs]
  simp_rw [basisM_inc]
  by_cases h : j.1 < m
  · simp [delayT,h]
  simp [delayT,h,incT]

def tDelay (m : ℕ) (f : Src I → K) : Src I → K :=
  fun z => if z.2.1 < m then 0 else f (z.1,z.2.1-m,z.2.2)

def coreDelay (m : ℕ) (g : Row (Core I e)) : Row (Core I e) :=
  fun z => if z.1.1.2 < m then 0 else g (((z.1.1.1,z.1.1.2-m),z.1.2),z.2)

def laurentDelay (m : ℕ) (g : Laurent (Core I e)) : Laurent (Core I e) :=
  fun z => if z.1.1.2 < m then 0 else g (((z.1.1.1,z.1.1.2-m),z.1.2),z.2)

lemma OC.tDelay {g : Src I → K} (m : ℕ) (hg : OC (srcDeg d c) g) :
    OC (srcDeg d c) (tDelay m g) :=
  (hg.select (e := srcDeg d c) (fun z => (z.1,z.2.1-m,z.2.2)) m
    (by intro z; simp only [srcDeg,pairWt,xdeg]; omega)).zero_if (fun z => z.2.1 < m)

lemma OC.coreDelay {g : Row (Core I e)} (m : ℕ) (hg : OC (pairDeg (coreDeg d e)) g) :
    OC (pairDeg (coreDeg d e)) (coreDelay m g) :=
  (hg.select (e := pairDeg (coreDeg d e)) (fun z => (((z.1.1.1,z.1.1.2-m),z.1.2),z.2)) m
    (by intro z; simp only [pairDeg,coreDeg]; omega)).zero_if (fun z => z.1.1.2 < m)

lemma toOrig_delay (he : 0 < P.natDegree) (m : ℕ) (f : Row (Core I P.natDegree)) :
    toOrig P he (coreDelay m f) = tDelay m (toOrig P he f) := by
  funext z
  exact congrFun (act_delayT P m (fun j => expandX he f (z.1,j))) z.2

lemma yProj_delay (π : K) (m : ℕ) (f : Row (Core I e)) :
    yProj π (coreDelay m f) = laurentDelay m (yProj π f) := by
  funext z
  by_cases h : z.1.1.2 < m <;>
    simp [yProj,coreDelay,laurentDelay,tailD,toAxis,along,Scale,lastIdx,h]

lemma sourceY_delay (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (π : K)
    {g : Src I → K} (hg : OC (srcDeg d c) g) (m : ℕ) :
    sourceYProj π P (tDelay m g) = laurentDelay m (sourceYProj π P g) := by
  have h := hg.toPower hc he hp hP
  have hm := toOrig_delay he m (toPower P g)
  rw [toOrig_power hc he hp hP hg] at hm
  unfold sourceYProj
  rw [← hm,toPower_orig hc he hp hP (h.coreDelay m),yProj_delay]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {P : BiPoly} {π : K} {c e : ℕ}
variable {f g : Src I → K}

lemma toPower_add (hc : 0 < c) (hp : P.Monic) (hP : GoodPoly c (c*P.natDegree) P)
    (hf : OC (srcDeg d c) f) (hg : OC (srcDeg d c) g) :
    toPower P (f+g) = toPower P f + toPower P g := by
  have hn := (basisM_tri hp hP).inverse.columns
  have hf' : OC (pairWt (lineDeg d) (xdeg c)) f := hf
  have hg' : OC (pairWt (lineDeg d) (xdeg c)) g := hg
  funext z
  let a := ungroupX z
  have hs := (hn.row_oc (hf'.atFiber a.1) a.2).summable (xdeg_large hc)
  have ht := (hn.row_oc (hg'.atFiber a.1) a.2).summable (xdeg_large hc)
  simp only [toPower,compressX,actFib,act,Pi.add_apply,mul_add]
  exact hs.tsum_add ht

lemma yProj_add {f g : Row I} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (pairDeg d) f) (hg : OC (pairDeg d) g) :
    yProj π (f+g) = yProj π f + yProj π g := by
  funext z
  have hs := (hf.scale (kummer_regular hπ).bound (lastIdx_le d)).along_sum (toAxis z)
  have ht := (hg.scale (kummer_regular hπ).bound (lastIdx_le d)).along_sum (toAxis z)
  simp only [yProj,Pi.add_apply,tailD,Scale,mul_add]
  exact hs.tsum_add ht

lemma sourceYProj_add (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg d c) f) (hg : OC (srcDeg d c) g) :
    sourceYProj π P (f+g) = sourceYProj π P f + sourceYProj π P g := by
  unfold sourceYProj
  rw [toPower_add hc hp hP hf hg,
    yProj_add hπ (hf.toPower hc he hp hP) (hg.toPower hc he hp hP)]

lemma toPower_const (P : BiPoly) (a : K) (f : Src I → K) :
    toPower P (a • f) = a • toPower P f := by
  funext z
  let w := ungroupX z
  exact act_const (triInv Prod.snd (basisM P)) a (fun k => f (w.1,k)) w.2

lemma sourceYProj_const (π : K) (P : BiPoly) (a : K) (f : Src I → K) :
    sourceYProj π P (a • f) = a • sourceYProj π P f := by
  unfold sourceYProj
  rw [toPower_const]
  funext z
  simp only [yProj,tailD,Scale,Pi.smul_apply,smul_eq_mul]
  rw [← tsum_mul_left]
  exact tsum_congr fun k => mul_left_comm _ _ _

lemma mulD_mono (m : ℕ) (a : K) (x : ℕ → K) (n : ℕ) :
    mulD (monomial m a) x n = a * shiftD m x n := by
  unfold mulD shiftD
  by_cases h : n < m
  · rw [ite_eq_left h,mul_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right (by omega : m ≠ p.1),zero_mul]
  rw [ite_eq_right h,Finset.sum_eq_single (m,n-m)]
  · simp
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hh : m ≠ p.1 := by
      intro he
      exact hne (Prod.ext he.symm (by omega))
    rw [coeff_monomial,Finsupp.single_apply,ite_eq_right hh,zero_mul]
  intro he
  exact (he (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega))).elim

lemma mulD_add (A B : Polynomial K) (x : ℕ → K) (n : ℕ) :
    mulD (A+B) x n = mulD A x n + mulD B x n := by
  simp only [mulD,coeff_add,add_mul,Finset.sum_add_distrib]

def baseMul (D : Polynomial K) (f : Src I → K) : Src I → K :=
  fun z => mulD D (fun n => f (z.1,n,z.2.2)) z.2.1

def outMul (D : Polynomial K) (q : Laurent (Core I e)) : Laurent (Core I e) :=
  fun z => mulD D (fun n => q (((z.1.1.1,n),z.1.2),z.2)) z.1.1.2

lemma baseMul_mono (m : ℕ) (a : K) (f : Src I → K) :
    baseMul (monomial m a) f = a • tDelay m f := by
  funext z
  rw [baseMul,mulD_mono]
  rfl

lemma outMul_mono (m : ℕ) (a : K) (g : Laurent (Core I e)) :
    outMul (monomial m a) g = a • laurentDelay m g := by
  funext z
  rw [outMul,mulD_mono]
  rfl

lemma baseMul_add (A B : Polynomial K) (f : Src I → K) :
    baseMul (A+B) f = baseMul A f + baseMul B f := by
  funext z
  exact mulD_add _ _ _ _

lemma outMul_add (A B : Polynomial K) (q : Laurent (Core I e)) :
    outMul (A+B) q = outMul A q + outMul B q := by
  funext z
  exact mulD_add _ _ _ _

lemma OC.baseMul (D : Polynomial K) (hf : OC (srcDeg d c) f) :
    OC (srcDeg d c) (baseMul D f) := by
  induction D using Polynomial.induction_on' with
  | add A B ha hb =>
    rw [baseMul_add]
    exact ha.add hb
  | monomial m a =>
    rw [baseMul_mono]
    exact (hf.tDelay m).const a

theorem sourceYProj_base (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg d c) f) (D : Polynomial K) :
    sourceYProj π P (baseMul D f) = outMul D (sourceYProj π P f) := by
  induction D using Polynomial.induction_on' with
  | add A B ha hb =>
    rw [baseMul_add,outMul_add,sourceYProj_add hc he hp hP hπ (hf.baseMul A) (hf.baseMul B),
      ha,hb]
  | monomial m a =>
    rw [baseMul_mono,outMul_mono,sourceYProj_const,sourceY_delay hc he hp hP π hf]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

abbrev Aux (I : Type) := (I × ℕ) × ℕ
abbrev AuxDeg {I : Type} (d : I → ℕ) := lineDeg (lineDeg d)
abbrev Out (I : Type) (e : ℕ) := (I × Fin e) × ℤ
abbrev outDeg {I : Type} (d : I → ℕ) (e : ℕ) := laurentDeg (frontDeg d e)

variable {I : Type} {d : I → ℕ} {P : BiPoly} {π : K} {c e : ℕ}
variable {f g : Src (Aux I) → K}

def packOut (z : Src (Out I e)) : Core (Aux I) e × ℤ :=
  (((((z.1.1.1.1,z.1.2),z.2.2),z.2.1),z.1.1.1.2),z.1.1.2)

def unpackOut (z : Core (Aux I) e × ℤ) : Src (Out I e) :=
  ((((z.1.1.1.1.1,z.1.2),z.2),z.1.1.1.1.2),z.1.1.2,z.1.1.1.2)

lemma outDeg_eq (d : I → ℕ) (z : Src (Out I e)) :
    srcDeg (outDeg d e) 1 z = laurentDeg (coreDeg (AuxDeg d) e) (packOut z) := by
  simp only [packOut,srcDeg,pairWt,outDeg,AuxDeg,lineDeg,xdeg,laurentDeg,frontDeg,coreDeg,
    one_mul]
  omega

def firstProj (π : K) (P : BiPoly) (f : Src (Aux I) → K) :
    Src (Out I P.natDegree) → K := fun z => sourceYProj π P f (packOut z)

lemma OC.firstProj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) :
    OC (srcDeg (outDeg d P.natDegree) 1) (firstProj π P f) :=
  (hf.sourceYProj hc he hp hP hπ).select (e := srcDeg (outDeg d P.natDegree) 1)
    packOut 0 (by intro z; rw [outDeg_eq,add_zero])

lemma firstProj_surj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {q : Src (Out I P.natDegree) → K} (hq : OC (srcDeg (outDeg d P.natDegree) 1) q) :
    ∃ f, OC (srcDeg (AuxDeg d) c) f ∧ firstProj π P f = q := by
  have hs := hq.select (e := laurentDeg (coreDeg (AuxDeg d) P.natDegree)) unpackOut 0
    (by intro z; rw [add_zero,outDeg_eq]; exact le_rfl)
  obtain ⟨f,hf,hh⟩ := sourceY_surj hc he hp hP hπ hs
  exact ⟨f,hf,funext fun z => congrFun hh (packOut z)⟩

lemma firstProj_exact (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) :
    (∃ h, OC (srcDeg (AuxDeg d) c) h ∧ sourceY π P h = f) ↔ firstProj π P f = 0 := by
  rw [sourceY_exact hc he hp hP hπ hf]
  exact ⟨fun h => funext fun z => congrFun h (packOut z),
    fun h => funext fun z => congrFun h (unpackOut z)⟩

def cut (i : I) (v w : ℕ) (f : Src (Aux I) → K) : Src Unit → K :=
  fun z => f ((((i,v),w),z.1.2),z.2)

def noDeg (_ : Unit) := 0

lemma OC.cut (hf : OC (srcDeg (AuxDeg d) c) f) (i : I) (v w : ℕ) :
    OC (srcDeg noDeg c) (cut i v w f) :=
  hf.select (e := srcDeg noDeg c) (fun z => ((((i,v),w),z.1.2),z.2)) 0
    (by intro z; simp only [srcDeg,pairWt,lineDeg,AuxDeg,noDeg]; omega)

lemma firstProj_cut (π : K) (P : BiPoly) (f : Src (Aux I) → K)
    (i : I) (r : Fin P.natDegree) (ℓ : ℤ) (v w t : ℕ) :
    firstProj π P f ((((i,r),ℓ),v),t,w) =
      sourceYProj π P (cut i v w f) ((((),t),r),ℓ) := rfl

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {P : BiPoly} {π : K} {c : ℕ}
variable {f g : Src (Aux I) → K}

def atVW (z : Src (Aux I)) (v w : ℕ) : Src (Aux I) :=
  ((((z.1.1.1.1,v),w),z.1.2),z.2)

def vPrev (f : Src (Aux I) → K) : Src (Aux I) → K :=
  fun z => if z.1.1.1.2 = 0 then 0 else f (atVW z (z.1.1.1.2-1) z.1.1.2)

def wPrev (f : Src (Aux I) → K) : Src (Aux I) → K :=
  fun z => if z.1.1.2 = 0 then 0 else f (atVW z z.1.1.1.2 (z.1.1.2-1))

def vDeriv (f : Src (Aux I) → K) : Src (Aux I) → K :=
  fun z => ((z.1.1.1.2+1:ℕ):K) * f (atVW z (z.1.1.1.2+1) z.1.1.2)

def wDeriv (f : Src (Aux I) → K) : Src (Aux I) → K :=
  fun z => ((z.1.1.2+1:ℕ):K) * f (atVW z z.1.1.1.2 (z.1.1.2+1))

def preV (π : K) (D : Polynomial K) (f : Src (Aux I) → K) : Src (Aux I) → K :=
  vDeriv f + π • (wPrev (baseMul D f) - f)

def preW (π : K) (D : Polynomial K) (f : Src (Aux I) → K) : Src (Aux I) → K :=
  wDeriv f + π • vPrev (baseMul D f)

lemma OC.vPrev (hf : OC (srcDeg (AuxDeg d) c) f) :
    OC (srcDeg (AuxDeg d) c) (vPrev f) :=
  (hf.select (e := srcDeg (AuxDeg d) c) (fun z => atVW z (z.1.1.1.2-1) z.1.1.2) 1
    (by intro z; simp only [srcDeg,pairWt,lineDeg,AuxDeg,atVW]; omega)).zero_if
      (fun z => z.1.1.1.2 = 0)

lemma OC.wPrev (hf : OC (srcDeg (AuxDeg d) c) f) :
    OC (srcDeg (AuxDeg d) c) (wPrev f) :=
  (hf.select (e := srcDeg (AuxDeg d) c) (fun z => atVW z z.1.1.1.2 (z.1.1.2-1)) 1
    (by intro z; simp only [srcDeg,pairWt,lineDeg,AuxDeg,atVW]; omega)).zero_if
      (fun z => z.1.1.2 = 0)

lemma OC.vDeriv (hf : OC (srcDeg (AuxDeg d) c) f) :
    OC (srcDeg (AuxDeg d) c) (vDeriv f) :=
  (hf.select (e := srcDeg (AuxDeg d) c) (fun z => atVW z (z.1.1.1.2+1) z.1.1.2) 0
    (by intro z; simp only [srcDeg,pairWt,lineDeg,AuxDeg,atVW]; omega)).moves
      (fun z => z.1.1.1.2+1)

lemma OC.wDeriv (hf : OC (srcDeg (AuxDeg d) c) f) :
    OC (srcDeg (AuxDeg d) c) (wDeriv f) :=
  (hf.select (e := srcDeg (AuxDeg d) c) (fun z => atVW z z.1.1.1.2 (z.1.1.2+1)) 0
    (by intro z; simp only [srcDeg,pairWt,lineDeg,AuxDeg,atVW]; omega)).moves
      (fun z => z.1.1.2+1)

lemma OC.preV (π : K) (D : Polynomial K) (hf : OC (srcDeg (AuxDeg d) c) f) :
    OC (srcDeg (AuxDeg d) c) (preV π D f) :=
  hf.vDeriv.add ((((hf.baseMul D).wPrev).sub hf).const π)

lemma OC.preW (π : K) (D : Polynomial K) (hf : OC (srcDeg (AuxDeg d) c) f) :
    OC (srcDeg (AuxDeg d) c) (preW π D f) :=
  hf.wDeriv.add (((hf.baseMul D).vPrev).const π)

lemma cut_preV (π : K) (D : Polynomial K) (f : Src (Aux I) → K) (i : I) (v w : ℕ) :
    cut i v w (preV π D f) = ((v+1:ℕ):K) • cut i (v+1) w f +
      π • ((if w = 0 then 0 else baseMul D (cut i v (w-1) f)) - cut i v w f) := by
  funext z
  by_cases h : w = 0 <;>
    simp only [cut,preV,vDeriv,wPrev,atVW,baseMul,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      Pi.zero_apply,smul_eq_mul,h,ite_true,ite_false]

lemma cut_preW (π : K) (D : Polynomial K) (f : Src (Aux I) → K) (i : I) (v w : ℕ) :
    cut i v w (preW π D f) = ((w+1:ℕ):K) • cut i v (w+1) f +
      π • (if v = 0 then 0 else baseMul D (cut i (v-1) w f)) := by
  funext z
  by_cases h : v = 0 <;>
    simp only [cut,preW,wDeriv,vPrev,atVW,baseMul,Pi.smul_apply,Pi.add_apply,
      Pi.zero_apply,smul_eq_mul,h,ite_true,ite_false]

lemma sourceYProj_zero (π : K) (P : BiPoly) :
    sourceYProj π P (0 : Src I → K) = 0 := by
  simpa using sourceYProj_const π P 0 (0 : Src I → K)

lemma sourceYProj_sub (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    {x y : Src I → K} (hx : OC (srcDeg d c) x) (hy : OC (srcDeg d c) y) :
    sourceYProj π P (x-y) = sourceYProj π P x - sourceYProj π P y := by
  have hn : OC (srcDeg d c) ((-1:K) • y) := hy.const _
  rw [sub_eq_add_neg,← neg_one_smul K y,sourceYProj_add hc he hp hP hπ hx hn,
    sourceYProj_const,neg_one_smul,sub_eq_add_neg]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Polynomial

variable {I : Type} {d : I → ℕ} {P : BiPoly} {π : K} {c : ℕ} {D : Polynomial K}
variable {f g : Src (Aux I) → K}

lemma firstProj_add (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) (hg : OC (srcDeg (AuxDeg d) c) g) :
    firstProj π P (f+g) = firstProj π P f + firstProj π P g :=
  funext fun z => congrFun (sourceYProj_add hc he hp hP hπ hf hg) (packOut z)

lemma firstProj_sub (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) (hg : OC (srcDeg (AuxDeg d) c) g) :
    firstProj π P (f-g) = firstProj π P f - firstProj π P g :=
  funext fun z => congrFun (sourceYProj_sub hc he hp hP hπ hf hg) (packOut z)

lemma firstProj_V (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) (D : Polynomial K) :
    firstProj π P (preV π D f) = sourceV π D (firstProj π P f) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,ℓ⟩,v⟩,t,w⟩ := z
  let u := if w = 0 then 0 else baseMul D (cut i v (w-1) f)
  have hu : OC (srcDeg noDeg c) u := by
    unfold u
    split
    · exact OC.zero _
    exact (hf.cut i v _).baseMul D
  have h₁ : OC (srcDeg noDeg c) (((v+1:ℕ):K) • cut i (v+1) w f) :=
    (hf.cut _ _ _).const _
  have h₂ : OC (srcDeg noDeg c) (π • (u - cut i v w f)) :=
    (hu.sub (hf.cut _ _ _)).const _
  rw [firstProj_cut,cut_preV,sourceYProj_add hc he hp hP hπ h₁ h₂,
    sourceYProj_const,sourceYProj_const,sourceYProj_sub hc he hp hP hπ hu (hf.cut i v w)]
  by_cases hw : w = 0
  · simp only [u,ite_eq_left hw,sourceYProj_zero,sourceV,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,Pi.zero_apply,smul_eq_mul,firstProj_cut]
  simp only [u,ite_eq_right hw,sourceYProj_base hc he hp hP hπ (hf.cut i v (w-1)),
    sourceV,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,firstProj_cut,outMul]

lemma firstProj_W (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (srcDeg (AuxDeg d) c) f) (D : Polynomial K) :
    firstProj π P (preW π D f) = sourceW π D (firstProj π P f) := by
  funext z
  obtain ⟨⟨⟨⟨i,r⟩,ℓ⟩,v⟩,t,w⟩ := z
  let u := if v = 0 then 0 else baseMul D (cut i (v-1) w f)
  have hu : OC (srcDeg noDeg c) u := by
    unfold u
    split
    · exact OC.zero _
    exact (hf.cut i _ _).baseMul D
  have h₁ : OC (srcDeg noDeg c) (((w+1:ℕ):K) • cut i v (w+1) f) :=
    (hf.cut _ _ _).const _
  have h₂ : OC (srcDeg noDeg c) (π • u) := hu.const _
  rw [firstProj_cut,cut_preW,sourceYProj_add hc he hp hP hπ h₁ h₂,
    sourceYProj_const,sourceYProj_const]
  by_cases hv : v = 0
  · simp only [u,ite_eq_left hv,sourceYProj_zero,sourceW,Pi.add_apply,
      Pi.smul_apply,Pi.zero_apply,smul_eq_mul,firstProj_cut,mul_zero]
  simp only [u,ite_eq_right hv,sourceYProj_base hc he hp hP hπ (hf.cut i (v-1) w),
    sourceW,Pi.add_apply,Pi.smul_apply,smul_eq_mul,firstProj_cut,outMul]

def secondProj (π : K) (P : BiPoly) (D : Polynomial K) (f : Src (Aux I) → K) :
    UVCore (Out I P.natDegree) D → K := sourceVWProj π D (firstProj π P f)

lemma OC.secondProj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hd : Mono D) (hf : OC (srcDeg (AuxDeg d) c) f) :
    OC (uvDeg (outDeg d P.natDegree) D) (secondProj π P D f) :=
  (hf.firstProj hc he hp hP hπ).sourceVWProj hd hπ

theorem secondProj_surj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hd : Mono D) {q : UVCore (Out I P.natDegree) D → K}
    (hq : OC (uvDeg (outDeg d P.natDegree) D) q) :
    ∃ f, OC (srcDeg (AuxDeg d) c) f ∧ secondProj π P D f = q := by
  obtain ⟨h,hh,heq⟩ := sourceVW_surj hd hπ hq
  obtain ⟨f,hf,hf'⟩ := firstProj_surj hc he hp hP hπ hh
  exact ⟨f,hf,by rw [secondProj,hf',heq]⟩

theorem secondProj_exact (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hd : Mono D) (hf : OC (srcDeg (AuxDeg d) c) f) :
    (∃ a b c', OC (srcDeg (AuxDeg d) c) a ∧ OC (srcDeg (AuxDeg d) c) b ∧
      OC (srcDeg (AuxDeg d) c) c' ∧ sourceY π P a + (preV π D b + preW π D c') = f) ↔
      secondProj π P D f = 0 := by
  rw [secondProj,← sourceVW_exact hd hπ (hf.firstProj hc he hp hP hπ)]
  have hsum {b c'} (hb : OC (srcDeg (AuxDeg d) c) b) (hc' : OC (srcDeg (AuxDeg d) c) c') :
      firstProj π P (preV π D b + preW π D c') =
        sourceV π D (firstProj π P b) + sourceW π D (firstProj π P c') := by
    rw [firstProj_add hc he hp hP hπ (hb.preV π D) (hc'.preW π D),
      firstProj_V hc he hp hP hπ hb, firstProj_W hc he hp hP hπ hc']
  constructor
  · rintro ⟨a,b,c',ha,hb,hc',rfl⟩
    have hy := ha.sourceY hc he hp hP hπ
    have hz := (firstProj_exact hc he hp hP hπ hy).mp ⟨a,ha,rfl⟩
    have hb' : OC (srcDeg (AuxDeg d) c) (preV π D b + preW π D c') :=
      (hb.preV π D).add (hc'.preW π D)
    rw [firstProj_add hc he hp hP hπ hy hb',hz,zero_add,hsum hb hc']
    exact ⟨_,_,hb.firstProj hc he hp hP hπ,hc'.firstProj hc he hp hP hπ,rfl⟩
  rintro ⟨v,w,hv,hw,heq⟩
  obtain ⟨b,hb,hb'⟩ := firstProj_surj hc he hp hP hπ hv
  obtain ⟨c',hc',hc''⟩ := firstProj_surj hc he hp hP hπ hw
  have hs : OC (srcDeg (AuxDeg d) c) (preV π D b + preW π D c') :=
    (hb.preV π D).add (hc'.preW π D)
  have hu : OC (srcDeg (AuxDeg d) c) (f - (preV π D b + preW π D c')) := hf.sub hs
  have hu' : firstProj π P (f - (preV π D b + preW π D c')) = 0 := by
    rw [firstProj_sub hc he hp hP hπ hf hs,hsum hb hc',hb',hc'',heq,sub_self]
  obtain ⟨a,ha,ha'⟩ := (firstProj_exact hc he hp hP hπ hu).mpr hu'
  exact ⟨a,b,c',ha,hb,hc',by rw [ha',sub_add_cancel]⟩

end FullMoment.Affine
end

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

lemma rawMixed_oc (T R : Finset I) (b : J → K) (W : J → Index I) (i : I)
    {f : PowerSeriesCoeffs I} (hf : Affine.OC total f) :
    Affine.OC total (rawMixed T R b W i f) := by
  obtain ⟨r,x,hx⟩ := exists_series hf
  have he : (fun u => mixed r T R b W i x u) = rawMixed T R b W i f := by
    funext u
    rw [rawMixed_compat,funext hx]
  rw [← he]
  exact weighted_OC _

lemma rawPlain_hasSum (T : Finset I) (b : J → K) (W : J → Index I) (i : I)
    {g : ℕ → PowerSeriesCoeffs I} {f : PowerSeriesCoeffs I}
    (h : ∀ u, HasSum (fun n => g n u) (f u)) (u : Index I) :
    HasSum (fun n => rawPlain T b W i (g n) u) (rawPlain T b W i f u) := by
  simp only [rawPlain_apply]
  refine ((h u).mul_left _).add (hasSum_sum fun j _ => ?_)
  by_cases hj : W j ≤ u
  · simp only [ite_eq_left hj]
    exact (h _).mul_left _
  · simp only [ite_eq_right hj,mul_zero]
    exact hasSum_zero

lemma rawMixed_hasSum (T R : Finset I) (b : J → K) (W : J → Index I) (i : I)
    {g : ℕ → PowerSeriesCoeffs I} {f : PowerSeriesCoeffs I}
    (h : ∀ u, HasSum (fun n => g n u) (f u)) (u : Index I) :
    HasSum (fun n => rawMixed T R b W i (g n) u) (rawMixed T R b W i f u) := by
  unfold rawMixed
  split
  · exact rawPlain_hasSum T b W i h u
  split
  · exact rawPlain_hasSum T b W i h u
  · exact rawPlain_hasSum T b W i h (u+coord i)

variable (e : Option L ≃ I)

def trimMask (T : Finset I) : Finset L := univ.filter fun t => e (some t) ∈ T
def trimIndex (u : Index I) : Index L := fun i => u (e (some i))

omit [Fintype I] [Fintype L] in
lemma on_other (u : Index L) (n : ℕ) (i : L) : lineIndex e (u,n) (e (some i)) = u i := by
  simp [lineIndex]

omit [Fintype I] [Fintype L] in
lemma line_raise (u : Index L) (n : ℕ) (i : L) :
    lineIndex e (u,n) + coord (e (some i)) = lineIndex e (u + coord i,n) := by
  funext t
  obtain ⟨j,rfl⟩ := e.surjective t
  cases j <;> simp [lineIndex,coord]

omit [Fintype I] [Fintype L] in
lemma line_sub_other {m : Index I} (hm : m (e none) = 0) (u : Index L) (n : ℕ) :
    lineIndex e (u,n) - m = lineIndex e (u-trimIndex e m,n) := by
  funext t
  obtain ⟨j,rfl⟩ := e.surjective t
  cases j <;> simp [lineIndex,trimIndex,hm]

omit [Fintype I] [Fintype L] in
lemma line_le_other {m : Index I} (hm : m (e none) = 0) (u : Index L) (n : ℕ) :
    m ≤ lineIndex e (u,n) ↔ trimIndex e m ≤ u := by
  constructor
  · exact fun h i => (h (e (some i))).trans_eq (on_other e u n i)
  · intro h t
    obtain ⟨j,rfl⟩ := e.surjective t
    cases j with
    | none => rw [hm]; exact Nat.zero_le _
    | some j => rw [on_other]; exact h j

def zSlice (n : ℕ) (f : PowerSeriesCoeffs I) : PowerSeriesCoeffs L :=
  fun u => f (lineIndex e (u,n))

lemma zSlice_plain (T : Finset I) (b : J → K) (W : J → Index I) (i : L)
    (h : ∀ j, W j (e (some i)) ≠ 0 → W j (e none) = 0)
    (n : ℕ) (f : PowerSeriesCoeffs I) :
    zSlice e n (rawPlain T b W (e (some i)) f) =
      rawPlain (trimMask e T) b (fun j => trimIndex e (W j)) i (zSlice e n f) := by
  have ht : half 3 T (e (some i)) = half 3 (trimMask e T) i := by simp [half,trimMask]
  funext u
  rw [zSlice,rawPlain_apply,rawPlain_apply,on_other,ht]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : W j (e (some i)) = 0
  · simp [trimIndex,hj]
  · simp only [line_le_other e (h j hj),line_sub_other e (h j hj)]
    rfl

lemma zSlice_mixed (T R : Finset I) (b : J → K) (W : J → Index I) (i : L)
    (h : ∀ j, W j (e (some i)) ≠ 0 → W j (e none) = 0)
    (n : ℕ) (f : PowerSeriesCoeffs I) :
    zSlice e n (rawMixed T R b W (e (some i)) f) =
      rawMixed (trimMask e T) (trimMask e R) b (fun j => trimIndex e (W j)) i (zSlice e n f) := by
  have hm (T : Finset I) : i ∈ trimMask e T ↔ e (some i) ∈ T := by simp [trimMask]
  simp only [rawMixed,hm]
  split
  · exact zSlice_plain e T b W i h n f
  split
  · exact zSlice_plain e T b W i h n f
  funext u
  change rawPlain T b W (e (some i)) f (lineIndex e (u,n)+coord (e (some i))) = _
  rw [line_raise]
  exact congrFun (zSlice_plain e T b W i h n f) (u + coord i)

def dropZ (f : PowerSeriesCoeffs I) : PowerSeriesCoeffs L :=
  Affine.zProj (-(dworkGamma 3)) (asLine e f)

lemma dropZ_oc {f : PowerSeriesCoeffs I} (hf : Affine.OC total f) :
    Affine.OC total (dropZ e f) :=
  ((line_oc e f).mpr hf).zProj (by rw [norm_neg,gamma_norm_three])

abbrev zWeighted (f : PowerSeriesCoeffs I) (n : ℕ) :=
  Affine.kummerCoeff (-(dworkGamma 3)) n • zSlice e n f

lemma dropZ_hasSum {f : PowerSeriesCoeffs I} (hf : Affine.OC total f) (u : Index L) :
    HasSum (fun n => zWeighted e f n u) (dropZ e f u) := by
  have hγ : ‖-(dworkGamma 3)‖^2 = (3 : ℝ)⁻¹ := by rw [norm_neg,gamma_norm_three]
  have hs := (((line_oc e f).mpr hf).scale (Affine.kummer_regular hγ).bound
    (Affine.lineDeg_le total)).line_sum u 0
  simpa only [dropZ,Affine.zProj,Affine.res0,Affine.tailL,Affine.Scale,Nat.zero_add,
    zWeighted,zSlice,asLine,Pi.smul_apply,smul_eq_mul] using hs.hasSum

theorem dropZ_mixed (T R : Finset I) (b : J → K) (W : J → Index I) (i : L)
    (h : ∀ j, W j (e (some i)) ≠ 0 → W j (e none) = 0)
    {f : PowerSeriesCoeffs I} (hf : Affine.OC total f) :
    dropZ e (rawMixed T R b W (e (some i)) f) =
      rawMixed (trimMask e T) (trimMask e R) b (fun j => trimIndex e (W j)) i (dropZ e f) := by
  funext u
  rw [← (dropZ_hasSum e (rawMixed_oc T R b W (e (some i)) hf) u).tsum_eq,
    ← (rawMixed_hasSum (trimMask e T) (trimMask e R) b (fun j => trimIndex e (W j)) i
      (g := zWeighted e f) (dropZ_hasSum e hf) u).tsum_eq]
  apply tsum_congr
  intro n
  rw [zWeighted,zWeighted,zSlice_mixed e T R b W i h,map_smul]

end
end FullMoment.Forms

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
variable (e : Grouping I L)

def WDataChain (b : J → K) (W : J → Index I) (D : Polynomial K) (h : I) (M : ℕ) (a : K) : Prop :=
  ∀ F : Index I → K, (∑ j, b j * ((W j (minor e) : K) * F (W j))) =
    (∑ t ∈ D.support, D.coeff t * F (srcExponent e 1 t 1)) +
      a * ((M:K) * F (coord h + M • coord (minor e)))

def wPerturb (h : I) (M : ℕ) (a : K) : Module.End K (PowerSeriesCoeffs I) :=
  (dworkGamma 3 * a * (M:K)) • rawMov (coord h + (M-1) • coord (minor e))

omit [Fintype L] in
lemma mixed_w_chain (T R : Finset I) (b : J → K) (W : J → Index I) (D : Polynomial K)
    (h : I) (M : ℕ) (a : K) (hm : 0 < M) (ht : minor e ∉ T) (hr : minor e ∉ R)
    (hp : WDataChain e b W D h M a) (f : PowerSeriesCoeffs I) :
    asSrc e (rawMixed T R b W (minor e) f) =
      Affine.sourceW (dworkGamma 3) D (asSrc e f) + asSrc e (wPerturb e h M a f) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  funext z
  rw [asSrc,plain_shifted T R b W _ ht hr,Pi.add_apply,asSrc,wPerturb,
    LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul]
  rw [hp (fun p => if p ≤ srcIndex e z + coord (minor e) then
    f (srcIndex e z + coord (minor e) - p) else 0),mul_add,← add_assoc]
  congr 1
  · rw [Affine.sourceW,plus_minor]
    have h1 : srcIndex e z (minor e) = z.2.2 := by simp [srcIndex,minor,srcCoord]
    rw [h1]
    by_cases hz : z.1.2 = 0
    · simp [src_le,hz,asSrc]
    rw [ite_eq_right hz,← mulD_support]
    simp only [src_le,src_sub,Nat.add_sub_cancel,Nat.one_le_iff_ne_zero.mpr hz,
      Nat.le_add_left,true_and,and_true,asSrc]
  · rw [Nat.succ_sub_one,succ_nsmul,← add_assoc]
    simp only [add_le_add_iff_right,add_tsub_add_eq_tsub_right]
    simp only [rawMov,LinearMap.coe_mk,AddHom.coe_mk]
    ring

end
end FullMoment.Forms

noncomputable section
namespace FullMoment.Affine

variable {I : Type}

def shiftHW (q : ℕ) (g : Src (I × ℕ) → K) : Src (I × ℕ) → K :=
  fun z => if z.1.1.2 = 0 ∨ z.2.2 < q then 0 else
    g (((z.1.1.1,z.1.1.2-1),z.1.2),z.2.1,z.2.2-q)

def chainW (π : K) (D : Polynomial K) (M : ℕ) (g : Src (I × ℕ) → K) : Src (I × ℕ) → K :=
  sourceW π D g + (π * (M:K)) • shiftHW (M-1) g

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Function

abbrev SeqEnd := Module.End K Seq

def U : SeqEnd where
  toFun := plus
  map_add' := plus_add
  map_smul' := by
    intro a x
    funext n
    simp [plus,mul_add]

def B (M : ℕ) : SeqEnd := U^M - 1
def Cstep (M : ℕ) : SeqEnd := (M:K) • U^(M-1)

def negDer : SeqEnd where
  toFun := seqDer
  map_add' := by
    intro x y
    funext n
    simp [seqDer,mul_add]
  map_smul' := by
    intro a x
    funext n
    simp [seqDer,mul_left_comm]

lemma U_pow (M : ℕ) (x : Seq) : (U^M) x = plus^[M] x := pow_apply_eq_iterate U M x

lemma U_bound (M : ℕ) : tailBound (U^M : SeqEnd) := by
  intro x n C hC h
  rw [U_pow]
  exact plus_bound.iter M x n C hC h

lemma B_succ (M : ℕ) (x : Seq) (n : ℕ) :
    B (M+1) x n = B M x n + (U^M) x (n+1) := by
  simp only [B,LinearMap.sub_apply,one_apply_eq_self,Pi.sub_apply,
    pow_succ',mul_apply_eq_comp]
  change ((U^M) x n + (U^M) x (n+1)) - x n = _
  ring

lemma B_bound (M : ℕ) (x : Seq) (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k, n+1 ≤ k → ‖x k‖ ≤ C) : ‖B M x n‖ ≤ C := by
  induction M with
  | zero => simpa [B] using hC
  | succ M ih =>
    rw [B_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ih (U_bound M x (n+1) C hC h))

lemma B_pow_bound (M a : ℕ) (x : Seq) (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ k, n+a ≤ k → ‖x k‖ ≤ C) : ‖(B M ^ a) x n‖ ≤ C := by
  induction a generalizing n with
  | zero => exact h n (by omega)
  | succ a ih =>
    rw [pow_succ',mul_apply_eq_comp]
    refine B_bound _ _ n C hC (fun j hj => ih j (fun k hk => h k ?_))
    omega

lemma B_comm_U (M N : ℕ) : Commute (B M) (U^N) :=
  (Commute.pow_pow (Commute.refl U) M N).sub_left (Commute.one_left _)

lemma B_comm_C (M : ℕ) (x : Seq) : B M (Cstep M x) = Cstep M (B M x) := by
  simp only [Cstep,LinearMap.smul_apply,map_smul]
  exact congrArg ((M:K) • ·) (DFunLike.congr_fun (B_comm_U M (M-1)).eq x)

lemma negDer_U (M : ℕ) (x : Seq) :
    negDer ((U^M) x) = (U^M) (negDer x) + Cstep M x := by
  cases M with
  | zero => simp [Cstep]
  | succ M =>
    rw [U_pow,U_pow]
    change seqDer (plus^[M+1] x) = _
    rw [seqDer_iter,iter_plus_add]
    congr 1
    rw [← U_pow,map_smul,Cstep,LinearMap.smul_apply,Nat.succ_sub_one]

lemma negDer_B (M : ℕ) (x : Seq) :
    negDer (B M x) = B M (negDer x) + Cstep M x := by
  simp only [B,LinearMap.sub_apply,one_apply_eq_self,map_sub,negDer_U]
  exact add_sub_right_comm _ _ _

lemma negDer_B_pow (M k : ℕ) (x : Seq) :
    negDer ((B M ^ k) x) = (B M ^ k) (negDer x) +
      (k:K) • ((B M ^ (k-1)) (Cstep M x)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_apply_eq_comp,ih,negDer_B,map_add,mul_apply_eq_comp,
      Nat.succ_sub_one,Nat.cast_succ,add_smul,one_smul]
    cases k with
    | zero => simp
    | succ k =>
      rw [← B_comm_C,Nat.succ_sub_one,← mul_apply_eq_comp (B M^k) (B M),← pow_succ]
      rw [add_assoc,add_comm ((B M ^ (k+1)) (Cstep M x))]

end FullMoment.Affine
end

noncomputable section
namespace FullMoment.Affine

open Finset

abbrev Tag (I : Type) := (I × ℕ) × ℤ
abbrev gaugeDeg {I : Type} (d : I → ℕ) := laurentDeg (lineDeg d)

variable {I : Type} {d : I → ℕ} {π : K}

def slide (M a : ℕ) (p : Tag I) : Tag I :=
  ((p.1.1,p.1.2-a),p.2+((M*a : ℕ):ℤ))

def getS (f : Line (Tag I)) (p : Tag I) : Seq := fun n => f (p,n)

def gCoeff (π : K) (a : ℕ) := expCoeff (-π) a

def expTerm (π : K) (M : ℕ) (f : Line (Tag I)) (p : Tag I) (a : ℕ) : Seq :=
  gCoeff π a • (B M ^ a) (getS f (slide M a p))

def expTwist (π : K) (M : ℕ) (f : Line (Tag I)) : Line (Tag I) :=
  fun z => (∑ a ∈ range (z.1.1.2+1), expTerm π M f z.1 a) z.2

lemma getS_twist (π : K) (M : ℕ) (f : Line (Tag I)) (p : Tag I) :
    getS (expTwist π M f) p = ∑ a ∈ range (p.1.2+1), expTerm π M f p a := rfl

lemma slide_add (M a b : ℕ) (p : Tag I) :
    slide M b (slide M a p) = slide M (a+b) p := by
  simp only [slide,Nat.mul_add,Nat.cast_add,add_assoc,Nat.sub_sub]

lemma slide_zero (M : ℕ) (p : Tag I) : slide M 0 p = p := by
  simp [slide]

lemma slide_weight (d : I → ℕ) (M a n t : ℕ) (p : Tag I) (ht : n+a ≤ t) :
    lineDeg (gaugeDeg d) (p,n) ≤ (M+2)*lineDeg (gaugeDeg d) (slide M a p,t) := by
  simp only [lineDeg,gaugeDeg,laurentDeg,slide]
  have h₁ := Nat.mul_le_mul_left M (show a ≤ t by omega)
  have h₂ : M*t ≤ M * (d p.1.1 + (p.1.2-a) + (p.2 + ((M*a:ℕ):ℤ)).natAbs + t) :=
    Nat.mul_le_mul_left M (by omega)
  rw [Nat.add_mul]
  omega

lemma OC.expTwist {f : Line (Tag I)} (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (M : ℕ)
    (hf : OC (lineDeg (gaugeDeg d)) f) :
    OC (lineDeg (gaugeDeg d)) (expTwist π M f) := by
  obtain ⟨ρ,C,hρ,hρ1,hC,hf⟩ := hf
  obtain ⟨σ,hσ,hσ1,he⟩ := shrink_exp hρ hρ1 (by omega : 0 < M+2)
  have hπ' : ‖-π‖^2 = (3 : ℝ)⁻¹ := by rwa [norm_neg]
  refine ⟨σ,C,hσ,hσ1,hC,fun z => ?_⟩
  obtain ⟨p,n⟩ := z
  unfold FullMoment.Affine.expTwist
  rw [Finset.sum_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro a _
  rw [expTerm,Pi.smul_apply,smul_eq_mul,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (expCoeff_norm_le hπ' a)).trans ?_
  refine B_pow_bound M a _ n _ (by positivity) (fun t ht => ?_)
  refine (hf _).trans ?_
  rw [← he,← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hσ.le hσ1.le
    (slide_weight d M a n t p ht)) hC

lemma tri_sum {A : Type} [AddCommMonoid A] (n : ℕ) (f : ℕ → ℕ → A) :
    (∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1), f a b) =
      ∑ m ∈ range (n+1), ∑ a ∈ range (m+1), f a (m-a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun m => ∑ a ∈ range (m+1), f a (m-a)),
      sum_range_succ (fun a => f a (n+1-a)),← ih,← add_assoc,← sum_add_distrib]
    congr 1
    · refine sum_congr rfl (fun a ha => ?_)
      rw [Finset.mem_range] at ha
      rw [sum_range_succ,show n+1-a = n-a+1 by omega]
    simp

lemma gCoeff_formula (π : K) (k : ℕ) : gCoeff π k = π^k / (k.factorial:K) := by
  rw [gCoeff,expCoeff,neg_neg]

lemma gCoeff_add (π τ : K) (m : ℕ) :
    (∑ a ∈ range (m+1), gCoeff π a * gCoeff τ (m-a)) = gCoeff (π+τ) m := by
  rw [gCoeff_formula,add_pow,div_eq_mul_inv,Finset.sum_mul]
  refine sum_congr rfl (fun a ha => ?_)
  have he : (m.choose a : K) * (a.factorial:K) * ((m-a).factorial:K) =
      (m.factorial:K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp ha))
  have hm : (m.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha' : (a.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : ((m-a).factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [gCoeff_formula,gCoeff_formula]
  field_simp
  rw [← he]
  ring

lemma expTwist_add (π τ : K) (M : ℕ) (f : Line (Tag I)) :
    expTwist π M (expTwist τ M f) = expTwist (π+τ) M f := by
  funext z
  obtain ⟨p,n⟩ := z
  change getS (expTwist π M (expTwist τ M f)) p n = getS (expTwist (π+τ) M f) p n
  rw [getS_twist,getS_twist]
  have ht (a : ℕ) (p : Tag I) :
      expTerm π M (expTwist τ M f) p a =
        ∑ b ∈ range (p.1.2-a+1), (gCoeff π a * gCoeff τ b) •
          (B M ^ (a+b)) (getS f (slide M (a+b) p)) := by
    rw [expTerm,getS_twist,map_sum,Finset.smul_sum]
    refine sum_congr rfl (fun b _ => ?_)
    rw [expTerm,map_smul,smul_smul,slide_add,pow_add,mul_apply_eq_comp]
  simp_rw [ht]
  rw [tri_sum]
  refine congrArg (fun x : Seq => x n) ?_
  refine sum_congr rfl (fun m _ => ?_)
  rw [expTerm,← gCoeff_add,Finset.sum_smul]
  refine sum_congr rfl (fun a ha => ?_)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.mp ha))]

lemma expTwist_zero (M : ℕ) (f : Line (Tag I)) : expTwist 0 M f = f := by
  funext z
  obtain ⟨p,n⟩ := z
  unfold expTwist
  rw [sum_eq_single 0]
  · simp [expTerm,gCoeff_formula,slide_zero,getS]
  · intro b _ hb
    simp [expTerm,gCoeff_formula,zero_pow hb]
  simp

lemma expTwist_inv (π : K) (M : ℕ) (f : Line (Tag I)) :
    expTwist (-π) M (expTwist π M f) = f := by
  rw [expTwist_add,neg_add_cancel,expTwist_zero]

end FullMoment.Affine
end

namespace FullMoment.Forms.Koszul
open Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {A : Finset I} {i : I}
    {D : I → Module.End K V} {E : I → Module.End K W} {e : Order I} {d : ℕ}

abbrev Sheet (I V : Type) := Finset I → V

def delta (e : Order I) (D : I → Module.End K V) : Module.End K (Sheet I V) where
  toFun x s := ∑ i ∈ s, sign e (s.erase i) i • D i (x (s.erase i))
  map_add' _ _ := by funext s; simp [smul_add,sum_add_distrib]
  map_smul' c x := by
    funext s
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..

lemma delta_apply (e : Order I) (D : I → Module.End K V) (x : Sheet I V) (s : Finset I) :
    delta e D x s = ∑ i ∈ s, sign e (s.erase i) i • D i (x (s.erase i)) := rfl

def Closed (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ)
    (x : Sheet I V) : Prop := ∀ s ⊆ A, s.card = d + 1 → delta e D x s = 0

def Boundary (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ)
    (x : Sheet I V) : Prop := ∃ y, ∀ s ⊆ A, s.card = d → delta e D y s = x s

def Exact (e : Order I) (A : Finset I) (D : I → Module.End K V) (d : ℕ) : Prop :=
  ∀ x, Closed e A D d x → Boundary e A D d x

def Clear (e : Order I) (A : Finset I) (D : I → Module.End K V) (m : ℕ) : Prop :=
  ∀ d < m, Exact e A D d

def Flat (e : Order I) (A : Finset I) (D : I → Module.End K V) : Prop :=
  ∀ x s, s ⊆ A → delta e D (delta e D x) s = 0

structure Step (A : Finset I) (i : I) (D : I → Module.End K V) (E : I → Module.End K W)
    (p : V →ₗ[K] W) : Prop where
  mem : i ∈ A
  inj : Function.Injective (D i)
  surj : Function.Surjective p
  exact : ∀ x, p x = 0 ↔ ∃ y, D i y = x
  commute : ∀ j ∈ A.erase i, ∀ x, p (D j x) = E j (p x)

lemma sign_sq (e : Order I) (s : Finset I) (i : I) : sign e s i * sign e s i = 1 := by
  rw [sign,← mul_pow]
  simp

lemma sign_cross (e : Order I) {s : Finset I} {i j : I} (hi : i ∉ s) (hj : j ∈ s) :
    sign e s i * sign e ((insert i s).erase j) j =
      -(sign e (s.erase j) j * sign e (s.erase j) i) := by
  have hn : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
  have h := sign_swap e (show i ∉ s.erase j from fun h => hi (mem_of_mem_erase h))
    (notMem_erase j s) hn
  rw [insert_erase hj] at h
  rw [erase_insert_of_ne hn]
  apply mul_right_cancel₀ (show sign e (s.erase j) i ≠ 0 from
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  rw [mul_assoc,h,neg_mul,mul_assoc (sign e (s.erase j) j),sign_sq,mul_one,mul_neg,
    ← mul_assoc,sign_sq,one_mul]

def project (e : Order I) (i : I) (p : V →ₗ[K] W) : Sheet I V →ₗ[K] Sheet I W where
  toFun x s := sign e s i • p (x (insert i s))
  map_add' _ _ := by funext s; simp [smul_add]
  map_smul' c x := by funext s; simp [smul_comm c]

lemma project_apply (e : Order I) (i : I) (p : V →ₗ[K] W) (x : Sheet I V) (s : Finset I) :
    project e i p x s = sign e s i • p (x (insert i s)) := rfl

variable {p : V →ₗ[K] W}

lemma Step.project_delta (h : Step A i D E p) (e : Order I) (x : Sheet I V)
    {s : Finset I} (hs : s ⊆ A.erase i) :
    project e i p (delta e D x) s = -delta e E (project e i p x) s := by
  have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
  rw [project_apply,delta_apply,sum_insert hi,map_add,map_smul,
    (h.exact _).mpr ⟨_,rfl⟩,smul_zero,zero_add,map_sum,smul_sum,
    delta_apply,← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hn : i ≠ j := (ne_of_mem_of_not_mem hj hi).symm
  rw [map_smul,h.commute j (hs hj),project_apply,map_smul,
    smul_smul,smul_smul,sign_cross e hi hj,neg_smul,erase_insert_of_ne hn]

lemma Step.closed (h : Step A i D E p) {x : Sheet I V}
    (hx : Closed e A D (d+1) x) : Closed e (A.erase i) E d (project e i p x) := by
  intro s hs hd
  have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
  have hm := hx (insert i s) (insert_subset h.mem (hs.trans (erase_subset ..)))
    (by rw [card_insert_of_notMem hi,hd])
  rw [← neg_eq_zero,← h.project_delta e x hs,project_apply,hm,map_zero,smul_zero]

lemma Step.onto (h : Step A i D E p) (e : Order I) (y : Sheet I W) :
    ∃ x : Sheet I V, ∀ s ⊆ A.erase i, project e i p x s = y s := by
  choose g hg using h.surj
  refine ⟨fun s => g (sign e (s.erase i) i • y (s.erase i)),fun s hs => ?_⟩
  have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
  rw [project_apply,hg,erase_insert hi,smul_smul,sign_sq,one_smul]

lemma delta_congr (e : Order I) (D : I → Module.End K V)
    {s : Finset I} {x y : Sheet I V}
    (h : ∀ j ∈ s, x (s.erase j) = y (s.erase j)) :
    delta e D x s = delta e D y s :=
  sum_congr rfl fun j hj => by rw [h j hj]

lemma Step.flat (h : Step A i D E p) (hf : Flat e A D) : Flat e (A.erase i) E := by
  intro y s hs
  obtain ⟨x,hx⟩ := h.onto e y
  have h1 : project e i p (delta e D (delta e D x)) s = 0 := by
    rw [project_apply,hf _ _ (insert_subset h.mem (hs.trans (erase_subset ..))),map_zero,smul_zero]
  have h2 : delta e E (project e i p (delta e D x)) s = delta e E (-delta e E y) s := by
    refine delta_congr e E fun j _ => ?_
    have hs' := (erase_subset j s).trans hs
    rw [h.project_delta e x hs',Pi.neg_apply]
    exact congrArg Neg.neg (delta_congr e E fun l _ => hx _ ((erase_subset l _).trans hs'))
  rwa [h.project_delta e _ hs,h2,map_neg,Pi.neg_apply,neg_neg] at h1

lemma Step.clean (h : Step A i D E p) {x : Sheet I V} (hx : Closed e A D d x)
    (ht : ∀ s ⊆ A, s.card = d → i ∈ s → x s = 0) :
    ∀ s ⊆ A, s.card = d → x s = 0 := by
  intro s hs hd
  by_cases hi : i ∈ s
  · exact ht s hs hd hi
  have hz := hx (insert i s) (insert_subset h.mem hs) (by rw [card_insert_of_notMem hi,hd])
  rw [delta_apply,sum_insert hi,erase_insert hi] at hz
  have hm (j : I) (hj : j ∈ s) : x ((insert i s).erase j) = 0 := by
    have he : j ∈ insert i s := mem_insert_of_mem hj
    refine ht _ ((erase_subset j _).trans (insert_subset h.mem hs)) ?_
      (mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj hi).symm,mem_insert_self ..⟩)
    rw [card_erase_of_mem he,card_insert_of_notMem hi,Nat.add_sub_cancel,hd]
  rw [sum_eq_zero (fun j hj => by rw [hm j hj,map_zero,smul_zero]),add_zero] at hz
  have hn : sign e s i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact h.inj (((smul_eq_zero.mp hz).resolve_left hn).trans (map_zero _).symm)

lemma Step.exact_zero (h : Step A i D E p) (e : Order I) : Exact e A D 0 := by
  intro x hx
  have hv := h.clean hx (fun s _ hd hi =>
    (Nat.ne_of_gt (card_pos.mpr ⟨i,hi⟩) hd).elim)
  exact ⟨0,fun s hs hd => by rw [hv s hs hd,map_zero,Pi.zero_apply]⟩

lemma Step.kernel (h : Step A i D E p) (hf : Flat e A D) {x : Sheet I V}
    (hx : Closed e A D (d+1) x)
    (hr : ∀ s ⊆ A.erase i, s.card = d → project e i p x s = 0) :
    Boundary e A D (d+1) x := by
  let v : Sheet I V := fun s =>
    if i ∈ s then 0 else sign e s i • Function.invFun (D i) (x (insert i s))
  have hv {s : Finset I} (hs : s ⊆ A.erase i) (hd : s.card = d) :
      delta e D v (insert i s) = x (insert i s) := by
    have hi : i ∉ s := fun hm => notMem_erase _ _ (hs hm)
    have hz := hr s hs hd
    rw [project_apply] at hz
    have hn : sign e s i ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have he := (h.exact _).mp ((smul_eq_zero.mp hz).resolve_left hn)
    have hk : D i (Function.invFun (D i) (x (insert i s))) = x (insert i s) :=
      Function.invFun_eq he
    rw [delta_apply,sum_insert hi,erase_insert hi,sum_eq_zero,add_zero]
    · dsimp only [v]
      rw [ite_eq_right hi,map_smul,hk,smul_smul,sign_sq,one_smul]
    · intro j hj
      have ht : i ∈ (insert i s).erase j :=
        mem_erase.mpr ⟨(ne_of_mem_of_not_mem hj hi).symm,mem_insert_self ..⟩
      have he' : v ((insert i s).erase j) = 0 := ite_eq_left ht
      rw [he',map_zero,smul_zero]
  have hc : Closed e A D (d+1) (x - delta e D v) := by
    intro s hs hd
    rw [map_sub,Pi.sub_apply,hx s hs hd,hf v s hs,sub_self]
  have hz : ∀ s ⊆ A, s.card = d+1 → i ∈ s → (x - delta e D v) s = 0 := by
    intro s hs hd hi
    have h₁ : s.erase i ⊆ A.erase i := erase_subset_erase i hs
    have h₂ : (s.erase i).card = d := by rw [card_erase_of_mem hi,hd,Nat.add_sub_cancel]
    have hh := hv h₁ h₂
    rw [insert_erase hi] at hh
    exact sub_eq_zero.mpr hh.symm
  exact ⟨v,fun s hs hd => (sub_eq_zero.mp (h.clean hc hz s hs hd)).symm⟩

theorem Step.reflect (h : Step A i D E p) (hf : Flat e A D) {x : Sheet I V}
    (hx : Closed e A D (d+1) x)
    (hp : Boundary e (A.erase i) E d (project e i p x)) :
    Boundary e A D (d+1) x := by
  obtain ⟨y,hy⟩ := hp
  obtain ⟨z,hz⟩ := h.onto e y
  have hc : Closed e A D (d+1) (x + delta e D z) := by
    intro s hs hd
    rw [map_add,Pi.add_apply,hx s hs hd,hf z s hs,zero_add]
  have hr : ∀ s ⊆ A.erase i, s.card = d → project e i p (x + delta e D z) s = 0 := by
    intro s hs hd
    have hh : delta e E (project e i p z) s = delta e E y s :=
      delta_congr e E fun j _ => hz _ ((erase_subset j s).trans hs)
    rw [map_add,Pi.add_apply,h.project_delta e z hs,hh,hy s hs hd,add_neg_cancel]
  obtain ⟨w,hw⟩ := h.kernel hf hc hr
  exact ⟨w-z,fun s hs hd => by rw [map_sub,Pi.sub_apply,hw s hs hd,Pi.add_apply,add_sub_cancel_right]⟩

theorem Step.clear (h : Step A i D E p) (hf : Flat e A D) {m : ℕ}
    (he : Clear e (A.erase i) E m) : Clear e A D (m+1) := by
  intro n hn
  cases n with
  | zero => exact h.exact_zero e
  | succ n =>
    exact fun x hx => h.reflect hf hx (he n (Nat.lt_of_succ_lt_succ hn) _ (h.closed hx))

end
end FullMoment.Forms.Koszul
