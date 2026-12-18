import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FirstX
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BaseRank

noncomputable section
namespace FullMoment.Affine

open Polynomial
open scoped Classical

variable {I : Type} {d : I → ℕ} {c e : ℕ} {D : Polynomial K} {f : Src (Aux (I × ℕ)) → K}

def xMove (e : ℕ) (op : I → Option I) (a : I → K) (m : ℕ)
    (q : XCore (I × ℕ) e D → K) : XCore (I × ℕ) e D → K := fun z =>
  let i := z.1.1.1.1
  let n := z.1.1.1.2
  (op i).elim 0 fun j => if n < m then 0 else a i * q
    ((((j,n-m),z.1.1.2),z.1.2),z.2)

lemma embed_move (op : I → Option I) (a : I → K) (m : ℕ) (q : XCore (I × ℕ) e D → K) :
    stdMove op a m (embed q) = embed (xMove e op a m q) := by
  funext z
  obtain ⟨⟨⟨⟨⟨i,h⟩,r⟩,ℓ⟩,s⟩,k⟩ := z
  cases hy : op i <;> simp only [stdMove,xMove,embed,hy,Option.elim_none,Option.elim_some]
  all_goals split_ifs <;> simp

lemma OC.rowMove (hf : OC (srcDeg (AuxDeg (lineDeg d)) c) f)
    (op : I → Option I) (a : I → K) (m k : ℕ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (h : ∀ i j, op i = some j → d i ≤ d j + k) :
    OC (srcDeg (AuxDeg (lineDeg d)) c) (rowMove op a m f) := by
  obtain ⟨r,C,hr,hr',hC,hf⟩ := hf
  refine ⟨r,C / r^(k+m),hr,hr',by positivity,fun z => ?_⟩
  obtain ⟨⟨⟨⟨⟨i,n⟩,v⟩,w⟩,y⟩,t,x⟩ := z
  cases hy : op i with
  | none =>
    simp only [FullMoment.Affine.rowMove,hy,Option.elim_none,norm_zero]
    positivity
  | some j =>
    simp only [FullMoment.Affine.rowMove,hy,Option.elim_some]
    split
    · rw [norm_zero]; positivity
    rw [norm_mul]
    refine ((mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans ((hf _).trans ?_))
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,← pow_add]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le ?_) hC
    have := h i j hy
    simp only [srcDeg,AuxDeg,pairWt,lineDeg]
    omega

end FullMoment.Affine
end

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I]

def downBy (a : Index I) (i : Index I) : Option (Index I) :=
  if a ≤ i then some (i - a) else none

lemma downBy_le (a i j : Index I) (h : downBy a i = some j) :
    total i ≤ total j + total a := by
  unfold downBy at h
  split at h
  · rename_i ha
    obtain rfl := Option.some.inj h
    rw [total,total,total,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun u _ => Nat.sub_add_cancel (ha u) |>.symm)
  contradiction

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ
open scoped Classical
noncomputable section

variable {n : ℕ}
abbrev FSlot (n : ℕ) := Option (ChainBlock (n+1))
abbrev FInput (n : ℕ) := Five (Option (ChainBlock n))
abbrev FBase (n : ℕ) := Affine.Src (Affine.Aux (Index (ChainBlock n) × ℕ))

def freeIdx (m : Index (FSlot n)) : Prop :=
  m (blockLoc 0 1) = 0 ∧ m (blockLoc 0 2) = 0 ∧
    m (blockLoc 0 4) = 0 ∧ m (blockLoc 0 5) = 0

def freeTail (m : Index (FSlot n)) : Index (ChainBlock n) :=
  fun i => m (blockLoc i.1.succ i.2)

abbrev auxIdx (z : FBase n) := srcIndex (fGroup n) (auxH z)

lemma freeIdx_le (m : Index (FSlot n)) (hm : freeIdx m) (z : FBase n) :
    trimIndex (first n) m ≤ auxIdx z ↔
      freeTail m ≤ z.1.1.1.1.1 ∧ m none ≤ z.1.1.1.1.2 ∧ m (blockLoc 0 0) ≤ z.2.1 := by
  constructor
  · intro h
    refine ⟨?_,h (some (some (some (some (some none))))),h (some none)⟩
    rintro ⟨i,l⟩
    exact h (some (some (some (some (some (some (i,l)))))))
  rintro ⟨hi,hh,ht⟩ u
  match u with
  | none => exact hm.2.1.le.trans (Nat.zero_le _)
  | some none => exact ht
  | some (some none) => exact hm.1.le.trans (Nat.zero_le _)
  | some (some (some none)) => exact hm.2.2.1.le.trans (Nat.zero_le _)
  | some (some (some (some none))) => exact hm.2.2.2.le.trans (Nat.zero_le _)
  | some (some (some (some (some none)))) => exact hh
  | some (some (some (some (some (some (i,l)))))) => exact hi (i,l)

def subFree (m : Index (FSlot n)) (z : FBase n) : FBase n :=
  (((((z.1.1.1.1.1-freeTail m,z.1.1.1.1.2-m none),z.1.1.1.2),z.1.1.2),z.1.2),
    z.2.1-m (blockLoc 0 0),z.2.2)

lemma freeIdx_sub (m : Index (FSlot n)) (hm : freeIdx m) (z : FBase n) :
    auxIdx z - trimIndex (first n) m = auxIdx (subFree m z) := by
  funext u
  match u with
  | none => exact (congrArg (z.1.2 - ·) hm.2.1).trans (Nat.sub_zero _)
  | some none => rfl
  | some (some none) => exact (congrArg (z.2.2 - ·) hm.1).trans (Nat.sub_zero _)
  | some (some (some none)) => exact (congrArg (z.1.1.2 - ·) hm.2.2.1).trans (Nat.sub_zero _)
  | some (some (some (some none))) =>
    exact (congrArg (z.1.1.1.2 - ·) hm.2.2.2).trans (Nat.sub_zero _)
  | some (some (some (some (some none)))) => rfl
  | some (some (some (some (some (some (i,l)))))) => rfl

def freeSrcAct (m : Index (FSlot n)) (f : FBase n → K) : FBase n → K :=
  Affine.baseMul (Polynomial.X^(m (blockLoc 0 0)))
    (Affine.rowMove (downBy (freeTail m)) (fun _ => 1) (m none) f)

lemma freeSrcAct_eq (m : Index (FSlot n)) (hm : freeIdx m)
    (f : PowerSeriesCoeffs (FInput n)) (z : FBase n) :
    (if trimIndex (first n) m ≤ auxIdx z then f (auxIdx z - trimIndex (first n) m) else 0) =
      freeSrcAct m (f ∘ auxIdx) z := by
  have hx : (Polynomial.X ^ m (blockLoc 0 0) : Polynomial K) =
      Polynomial.monomial (m (blockLoc 0 0)) 1 := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_one,one_mul]
  simp only [freeIdx_le m hm,freeIdx_sub m hm,freeSrcAct,hx,Affine.baseMul_mono,one_smul]
  by_cases hi : freeTail m ≤ z.1.1.1.1.1
  · simp only [Affine.tDelay,Affine.rowMove,downBy,hi,true_and,ite_true,Option.elim_some,
      Function.comp_apply,subFree,one_mul]
    split_ifs <;> try rfl
    all_goals try omega
  simp [Affine.tDelay,Affine.rowMove,downBy,hi]

end
end FullMoment.Forms.Slots

noncomputable section
namespace FullMoment.Affine

open Finset Polynomial
variable {I : Type} {d : I → ℕ} {P : BiPoly} {D : Polynomial K} {c : ℕ} {π : K}

lemma projectChain_sum (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (M : ℕ) {J : Type} (s : Finset J) (f : J → Src (Aux (I × ℕ)) → K)
    (hf : ∀ i ∈ s, OC (srcDeg (AuxDeg (lineDeg d)) c) (f i)) :
    projectChain π P D M (∑ i ∈ s, f i) = ∑ i ∈ s, projectChain π P D M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have hz := projectChain_add hc he hp hP hd hπ
      (OC.zero (srcDeg (AuxDeg (lineDeg d)) c)) (OC.zero _) M
    rw [add_zero] at hz
    exact add_eq_left.mp hz.symm
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, OC (srcDeg (AuxDeg (lineDeg d)) c) (f j) :=
      fun j hj => hf j (mem_insert_of_mem hj)
    rw [sum_insert hi,sum_insert hi,
      projectChain_add hc he hp hP hd hπ (hf _ (mem_insert_self _ _)) (OC.fsum hs) M,ih hs]

end FullMoment.Affine
end

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section
variable {n c e : ℕ} {D : Polynomial K} {P : BiPoly} {π : K}
    {f : FBase n → K}
abbrev fDeg (n c : ℕ) := srcDeg (AuxDeg (lineDeg (total (I := ChainBlock n)))) c
abbrev StdBody (n e : ℕ) (D : Polynomial K) :=
  StdCore (Index (ChainBlock n) × ℕ) e D → K
abbrev XBody (n e : ℕ) (D : Polynomial K) :=
  XCore (Index (ChainBlock n) × ℕ) e D → K

def freeStdAct (hd : Mono D) (m : Index (FSlot n)) (q : StdBody n e D) : StdBody n e D :=
  plainPoly hd (Polynomial.X^(m (blockLoc 0 0)))
    (stdMove (downBy (freeTail m)) (fun _ => 1) (m none) q)

def freeXAct (hd : Mono D) (e : ℕ) (m : Index (FSlot n)) (q : XBody n e D) : XBody n e D :=
  plainPoly hd (Polynomial.X^(m (blockLoc 0 0)))
    (xMove e (downBy (freeTail m)) (fun _ => 1) (m none) q)

lemma freeAct_embed (hd : Mono D) (m : Index (FSlot n)) (q : XBody n e D) :
    freeStdAct hd m (embed q) = embed (freeXAct hd e m q) := by
  rw [freeStdAct,embed_move,xEmbed_poly,freeXAct]

lemma freeMove_oc (hf : OC (fDeg n c) f) (m : Index (FSlot n)) :
    OC (fDeg n c) (rowMove (downBy (freeTail m)) (fun _ => 1) (m none) f) :=
  hf.rowMove _ _ _ (total (freeTail m)) (by simp) (downBy_le _)

lemma freeAct_oc (hf : OC (fDeg n c) f) (m : Index (FSlot n)) :
    OC (fDeg n c) (freeSrcAct m f) := (freeMove_oc hf m).baseMul _

lemma freeAct_proj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (fDeg n c) f) (M : ℕ) (m : Index (FSlot n)) :
    projectChain π P D M (freeSrcAct m f) = freeStdAct hd m (projectChain π P D M f) := by
  rw [freeSrcAct,projectChain_poly hc he hp hP hd hπ (freeMove_oc hf m),
    projectChain_move,freeStdAct]

abbrev BPoly (n : ℕ) := MvPolynomial (FSlot n) K

def actsFreely (Q : BPoly n) : Prop :=
  ∀ m ∈ Q.support, freeIdx (n := n) m

def freeSrc (Q : BPoly n) (f : FBase n → K) : FBase n → K :=
  ∑ m ∈ Q.support, Q.coeff m • freeSrcAct m f

def freeStd (hd : Mono D) (Q : BPoly n) (q : StdBody n e D) : StdBody n e D :=
  ∑ m ∈ Q.support, Q.coeff m • freeStdAct hd m q

def freeX (hd : Mono D) (e : ℕ) (Q : BPoly n) (q : XBody n e D) : XBody n e D :=
  ∑ m ∈ Q.support, Q.coeff m • freeXAct hd e m q

lemma freeSrc_test (Q : BPoly n) (hQ : actsFreely Q)
    (f : PowerSeriesCoeffs (FInput n)) (z : FBase n) :
    trimmedTest (first n) f (auxIdx z) Q = freeSrc Q (f ∘ auxIdx) z := by
  conv_lhs => rw [Q.as_sum,map_sum]
  rw [freeSrc,Finset.sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [trimmedTest,polyTest_monomial,freeSrcAct_eq _ (hQ _ hm),Pi.smul_apply,smul_eq_mul]

lemma freeSrc_oc (hf : OC (fDeg n c) f) (Q : BPoly n) :
    OC (fDeg n c) (freeSrc Q f) :=
  OC.fsum fun m _ => (freeAct_oc hf m).const _

lemma freeSrc_proj (hc : 0 < c) (he : 0 < P.natDegree) (hp : P.Monic)
    (hP : GoodPoly c (c*P.natDegree) P) (hd : Mono D) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hf : OC (fDeg n c) f) (M : ℕ) (Q : BPoly n) :
    projectChain π P D M (freeSrc Q f) = freeStd hd Q (projectChain π P D M f) := by
  rw [freeSrc,projectChain_sum hc he hp hP hd hπ M Q.support
    (fun m => Q.coeff m • freeSrcAct m f) (fun m _ => (freeAct_oc hf m).const (Q.coeff m))]
  unfold freeStd
  exact Finset.sum_congr rfl (fun m _ => by
    rw [projectChain_smul,freeAct_proj hc he hp hP hd hπ hf])

lemma freeStd_embed (hd : Mono D) (Q : BPoly n) (q : XBody n e D) :
    freeStd hd Q (embed q) = embed (freeX hd e Q q) := by
  have h (s : Finset (FSlot n →₀ ℕ)) :
      (∑ m ∈ s, Q.coeff m • freeStdAct hd m (embed q)) =
      embed (e := e) (∑ m ∈ s, Q.coeff m • freeXAct hd e m q) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty,embed_zero]
    | insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi,ih,freeAct_embed,embed_add,embed_const]
  exact h _

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ MvPolynomial
open scoped Classical
noncomputable section

variable {n k : ℕ}

def timeEdge (k M : ℕ) : MvPolynomial (Fin k) K :=
  (∑ i : Fin k, X i ^ (M+2)) + chainAdjacent (fun i : Fin k => X i)

def tLoc (i : Fin k) : ChainBlock k := (i,0)

lemma edgeOver_split (k M : ℕ) :
    edgeOver K k M = rename tLoc (timeEdge k M) +
      ∑ i : Fin k, X (i,4)^M := by
  have hh : rename tLoc (chainAdjacent (fun i : Fin k => X i) : MvPolynomial (Fin k) K) =
      chainAdjacent (fun i : Fin k => X (i,0)) := by
    cases k with
    | zero => simp [chainAdjacent]
    | succ k => simp [chainAdjacent,map_sum,tLoc]
  simp only [edgeOver,timeEdge,Finset.sum_add_distrib,map_add,hh,map_sum,map_pow,rename_X]
  unfold tLoc
  abel

lemma edgeOver_t (i : Fin k) (M : ℕ) :
    pderiv (i,0) (edgeOver K k M) = rename tLoc (pderiv i (timeEdge k M)) := by
  have hi : Function.Injective (tLoc (k := k)) :=
    fun _ _ h => (Prod.mk.inj h).1
  rw [edgeOver_split,map_add,map_sum,show (i,(0:Fin 6)) = tLoc i from rfl,
    pderiv_rename hi,Finset.sum_eq_zero,add_zero]
  intro j _
  rw [pderiv_pow,pderiv_X_of_ne (show (j,(4:Fin 6)) ≠ tLoc i by simp [tLoc]),mul_zero]

def timePotential (i : Fin (n+1)) (M : ℕ) : BPoly n :=
  X none * rename some (pderiv (i,0) (edgeOver K (n+1) M))

lemma act_notMem {Q : BPoly n}
    (h : ∀ l : Fin 6, l ≠ 0 → blockLoc 0 l ∉ Q.vars) : actsFreely Q := by
  intro m hm
  exact ⟨mem_support_notMem_vars_zero hm (h 1 (by decide)),
    mem_support_notMem_vars_zero hm (h 2 (by decide)),
    mem_support_notMem_vars_zero hm (h 4 (by decide)),
    mem_support_notMem_vars_zero hm (h 5 (by decide))⟩

lemma timePotential_free (i : Fin (n+1)) (M : ℕ) : actsFreely (timePotential i M) := by
  apply act_notMem
  intro l hl h
  rw [timePotential,edgeOver_t] at h
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
  · simp [blockLoc] at h
  obtain ⟨j,hj,he⟩ := mem_vars_rename _ _ h
  obtain ⟨r,_,hr⟩ := mem_vars_rename _ _ hj
  rw [← hr] at he
  simp [tLoc,blockLoc,hl.symm] at he

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c M : ℕ}
    {a : J → K} {W : J → Index (FSlot n)} {z : K}

theorem fView_dt (he : phaseForm a W = firstPhase b Δ n M z) (x : chainSource n) :
    fView (fRest n a W (blockLoc 0 0) x) =
      (Affine.horizSrc (dworkGamma 3) (Affine.dt (biRoots (liftUni ∘ b)))
        Affine.sT Prod.fst (fView x) + timeExtra (Polynomial.derivative (liftUni Δ)) (fView x)) +
      dworkGamma 3 • freeSrc (timePotential (n := n) 0 M) (fView x) := by
  have ht : first n (some (base (fGroup n))) ∉ chainPlusMask (n+1) := by
    change blockLoc 0 0 ∉ chainPlusMask (n+1)
    simp [blockLoc,chainPlusMask,chainBodyMask,sixMask]
  have hr : first n (some (base (fGroup n))) ∉ ({none} : Finset _) := by
    change blockLoc 0 0 ∉ ({none} : Finset (FSlot n))
    simp [blockLoc]
  let u := withZ (first n) (fGroup n)
  let v := withZ (first n) (vwGroup (fGroup n))
  have hh : pderiv (first n (some (base (fGroup n)))) (phaseForm a W) =
      X (major u) * biForm u (Affine.dt (biRoots (liftUni ∘ b))) +
      X (major v) * (X (minor v) * Polynomial.aeval (X (base v)) (Polynomial.derivative (liftUni Δ))) +
      timePotential (n := n) 0 M := by
    change pderiv (blockLoc 0 0) (phaseForm a W) = _
    rw [he,firstPhase,fullChain_deriv,fullSixForm_eq,sixOver_t,map_add,map_mul,
      rename_X,biEval_first,map_mul,rename_X,map_mul,rename_X,
      ← Polynomial.aeval_algHom_apply,rename_X,one_smul]
    rfl
  have heq : fRest n a W (blockLoc 0 0) =
      Koszul.direction (trimMask (first n) (chainPlusMask (n+1))) (trimMask (first n) {none}) a
        (fun j => trimIndex (first n) (W j)) (base (fGroup n)) :=
    trim_rest (first n) (chainPlusMask (n+1)) {none} a W (base (fGroup n))
  rw [heq]
  funext u
  have hs := five_t (first n) (fGroup n) residual ht hr _ _ _ (b := a) (W := W) hh x.val u
  exact hs.trans (by
    rw [freeSrc_test _ (timePotential_free _ _)]
    rfl)

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c n M : ℕ}
    {a : J → K} {W : J → Index (FSlot n)} {z : K}

def firstTime (π : K) (P : BiPoly) (he : 0 < P.natDegree) {D : Polynomial K}
    (hd : Mono D) (M : ℕ) (q : StdBody n P.natDegree D) :=
  standardHDT π P he hd M q + π • freeStd hd (timePotential (n := n) 0 M) q

theorem Good.fProj_dt (h : Good (liftUni ∘ b) (liftUni Δ) c)
    (he : phaseForm a W = firstPhase b Δ n M z) (x : chainSource n) :
    toStd _ (liftUni Δ) (h.chainMap n M (fRest n a W (blockLoc 0 0) x)).val =
      firstTime (dworkGamma 3) (biRoots (liftUni ∘ b)) h.deg h.main M
        (toStd _ (liftUni Δ) (h.chainMap n M x).val) := by
  have hx := fView_oc h.weight x
  let P := biRoots (liftUni ∘ b)
  let D := liftUni Δ
  let π := dworkGamma 3
  let u := horizSrc π (dt P) sT Prod.fst (fView x) +
    timeExtra (Polynomial.derivative D) (fView x)
  let Q := timePotential (n := n) 0 M
  have hu : OC (fDeg n c) u :=
    (hx.horizSrc _ _ _ _).add (((hx.baseMul _).wPrev.vPrev).const _)
  have hq : OC (fDeg n c) (π • freeSrc Q (fView x)) := (freeSrc_oc hx Q).const _
  change projectChain π P D M (fView (fRest n a W (blockLoc 0 0) x)) = _
  rw [fView_dt he,projectChain_add h.weight h.deg (Connection.roots_monic _) h.bound h.main
    gamma_norm_three hu hq M,projectChain_smul,freeSrc_proj h.weight h.deg (Connection.roots_monic _)
    h.bound h.main gamma_norm_three hx,firstTime]
  congr 1
  change chainStandard π D M (firstProj π P
    (horizSrc π (dt P) sT Prod.fst (fView x) + timeExtra (Polynomial.derivative D) (fView x))) = _
  rw [firstProj_dt h.weight h.deg (Connection.roots_monic _) h.bound hx,
    chainStandard_firstDT h.weight h.deg (Connection.roots_monic _) h.bound h.main
      gamma_norm_three M (hx.firstProj h.weight h.deg (Connection.roots_monic _) h.bound gamma_norm_three)]
  rfl

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ MvPolynomial
open scoped Classical
noncomputable section

variable {U I J : Type} [Fintype U] [Fintype I] [Fintype J] (k : Option I ≃ U)
    (T R : Finset U) (a : J → K) (W : J → Index U)

lemma trimmed_log (i : I) (hl : k (some i) ∈ R ∨ k (some i) ∈ T)
    (f : PowerSeriesCoeffs I) (u : Index I) :
    rawMixed (trimMask k T) (trimMask k R) a (fun j => trimIndex k (W j)) i f u =
      ((u i:K) + half 3 (trimMask k T) i) * f u +
      dworkGamma 3 * trimmedTest k f u (X (k (some i)) * pderiv (k (some i)) (phaseForm a W)) := by
  have hh : rawMixed (trimMask k T) (trimMask k R) a (fun j => trimIndex k (W j)) i =
      rawPlain (trimMask k T) a (fun j => trimIndex k (W j)) i := by
    rw [rawMixed]
    split
    · rfl
    rename_i hr
    have h' : k (some i) ∉ R := by simpa [trimMask] using hr
    rw [ite_eq_left (by simpa [trimMask] using hl.resolve_left h')]
  rw [hh,rawPlain_apply,trimmedTest,← phase_test,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [trimIndex]
  ring

namespace Slots
variable {n M : ℕ}

lemma trimmed_h_w (f : PowerSeriesCoeffs (FInput n)) (u : FBase n) (M : ℕ) :
    trimmedTest (first n) f (auxIdx u) (X none * X (blockLoc 0 4)^M) =
      Affine.preHW M (f ∘ auxIdx) u := by
  have hh : first n (some (hLoc (fGroup n))) = none := rfl
  have hw : first n (some (minor (vwGroup (fGroup n)))) = blockLoc 0 4 := rfl
  have he : trimIndex (first n) (coord none + M • coord (blockLoc 0 4)) =
      termHW (fGroup n) M := by
    funext i
    rw [← hh,← hw]
    simp [trimIndex,termHW,coord]
  rw [trimmedTest,polyTest_power,he]
  unfold auxIdx
  simp only [auxHW_sub,auxHW_le,Affine.preHW,Function.comp_apply]
  split_ifs <;> first | rfl | omega

variable {ι : Type} [Fintype ι]

def hPotential (n M : ℕ) (z : K) : MvPolynomial (FSlot n) K :=
  X none * (C z + rename some (edgeOver K (n+1) M))

lemma firstPhase_h (b : ι → Poly) (Δ : Poly) (n M : ℕ) (z : K) :
    X none * pderiv none (firstPhase b Δ n M z) = hPotential n M z := by
  rw [firstPhase,fullChainForm,map_add,map_sum,sum_eq_zero,pderiv_mul,pderiv_X_self,
    one_mul,map_add,pderiv_C,pderiv_rename_zero _ _ (fun i => by simp),add_zero,
    mul_zero,add_zero,zero_add,one_smul,hPotential]
  intro i _
  exact pderiv_rename_zero _ _ (fun j => by simp [blockLoc]) _

end Slots
end
end FullMoment.Forms

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ MvPolynomial
open scoped Classical
noncomputable section

variable {n M : ℕ}

def freeH (n M : ℕ) (z : K) : BPoly n :=
  X none * (C z + rename some (rename tLoc (timeEdge (n+1) M) +
    ∑ i : Fin n, X (i.succ,4)^M))

lemma hPotential_split (n M : ℕ) (z : K) :
    hPotential n M z = X none * X (blockLoc 0 4)^M + freeH n M z := by
  rw [hPotential,edgeOver_split,Fin.sum_univ_succ,freeH]
  simp only [map_add,map_pow,rename_X,blockLoc]
  ring

lemma freeH_ok (n M : ℕ) (z : K) : actsFreely (freeH n M z) := by
  apply act_notMem
  intro l hl h
  rw [freeH] at h
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
  · simp [blockLoc] at h
  rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h | h
  · simp at h
  obtain ⟨j,hj,he⟩ := mem_vars_rename _ _ h
  rcases Finset.mem_union.mp (vars_add_subset _ _ hj) with hj | hj
  · obtain ⟨r,_,hr⟩ := mem_vars_rename _ _ hj
    rw [← hr] at he
    simp [tLoc,blockLoc,hl.symm] at he
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hj)
  have hh := vars_pow _ _ hi
  rw [vars_X,Finset.mem_singleton] at hh
  rw [hh] at he
  simp [blockLoc] at he

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c : ℕ}
    {a : J → K} {W : J → Index (FSlot n)} {z : K}

theorem fView_h (he : phaseForm a W = firstPhase b Δ n M z) (x : chainSource n) :
    fView (fRest n a W none x) = Affine.preChainH (dworkGamma 3) M (fView x) +
      dworkGamma 3 • freeSrc (freeH n M z) (fView x) := by
  let i := hLoc (fGroup n)
  have hi : first n (some i) = none := rfl
  have ht : i ∉ trimMask (first n) (chainPlusMask (n+1)) := by
    rw [masks_trim,hi]
    simp [chainPlusMask]
  have hr : first n (some i) ∈ ({none} : Finset _) := by rw [hi]; simp
  have heq : fRest n a W none =
      Koszul.direction (trimMask (first n) (chainPlusMask (n+1))) (trimMask (first n) {none}) a
        (fun j => trimIndex (first n) (W j)) i :=
    trim_rest (first n) (chainPlusMask (n+1)) {none} a W i
  rw [heq]
  funext u
  have hh := trimmed_log (first n) (chainPlusMask (n+1)) {none} a W i (.inl hr) x.val (auxIdx u)
  rw [hi,he,firstPhase_h,hPotential_split,map_add,trimmed_h_w,freeSrc_test _ (freeH_ok _ _ _),
    mul_add,← add_assoc,show half 3 (trimMask (first n) (chainPlusMask (n+1))) i = 0 by
      simp [half,ht],add_zero] at hh
  exact hh

end
end FullMoment.Forms.Slots
