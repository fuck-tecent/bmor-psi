import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackBlock
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackTransfer

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots

variable {n : ℕ}

abbrev Tail (n : ℕ) := Index (ChainBlock n)
abbrev Full (n : ℕ) := Index (Option (ChainBlock n))
abbrev Cell (I : Type) (n : ℕ) := I × Full n
abbrev IndexWt (d : I → ℕ) (n : ℕ) := pairWt d (total (I := Option (ChainBlock n)))
abbrev MidWt (d : I → ℕ) (n : ℕ) := pairWt d (total (I := ChainBlock n))
abbrev Body (I : Type) (n : ℕ) := Src (Aux ((I × Tail n) × ℕ))
abbrev State (d : I → ℕ) (n : ℕ) := ↥(oc (IndexWt d n))

def takeBody (I : Type) (n : ℕ) : Body I n ≃ I × FBase n where
  toFun z := (z.1.1.1.1.1.1,(((((z.1.1.1.1.1.2,z.1.1.1.1.2),z.1.1.1.2),z.1.1.2),z.1.2),z.2))
  invFun z := ((((((z.1,z.2.1.1.1.1.1),z.2.1.1.1.1.2),z.2.1.1.1.2),z.2.1.1.2),z.2.1.2),z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def fullBase (n : ℕ) : FBase n ≃ Index (FInput n) :=
  (packAux residual).trans (srcIndex (fGroup n))

def gather (I : Type) (n : ℕ) : Body I n × ℕ ≃ Cell I (n+1) :=
  (Equiv.prodCongr (takeBody I n) (Equiv.refl ℕ)).trans
    ((Equiv.prodAssoc I (FBase n) ℕ).trans (Equiv.prodCongr (Equiv.refl I)
      ((Equiv.prodCongr (fullBase n) (Equiv.refl ℕ)).trans (lineIndex (first n)))))

lemma gather_apply (z : Body I n) (k : ℕ) :
    gather I n (z,k) =
      ((takeBody I n z).1,lineIndex (first n) (auxIdx (takeBody I n z).2,k)) := rfl

lemma fullBase_total (z : FBase n) : total (auxIdx z) = fDeg n 1 z := by
  have hg := deg_packAux residual (total_line (Equiv.refl (Option (ChainBlock n)))) z 1
  rw [auxIdx,total_src]
  unfold fDeg
  rw [← hg]
  simp only [srcDeg,pairWt,lineDeg,xdeg,one_mul,auxH,add_assoc]

lemma gather_total (d : I → ℕ) (z : Body I n × ℕ) :
    IndexWt d (n+1) (gather I n z) = lineDeg (SrcWt (MidWt d n) 1) z := by
  obtain ⟨z,k⟩ := z
  unfold IndexWt pairWt
  rw [gather_apply,total_line]
  unfold lineDeg
  rw [fullBase_total]
  simp only [takeBody,Equiv.coe_fn_mk,SrcWt,MidWt,fDeg,srcDeg,pairWt,AuxDeg,lineDeg,xdeg,
    one_mul,add_assoc]

def reframe {L N : Type} {a : L → ℕ} {b : N → ℕ} (e : N ≃ L)
    {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hl : ∀ i, b i ≤ m * a (e i)) (hu : ∀ i, a (e i) ≤ p * b i) :
    oc a ≃ₗ[K] oc b where
  toFun f := ⟨f.val ∘ e,f.property.dilate e hm hl⟩
  invFun g := ⟨g.val ∘ e.symm,g.property.dilate e.symm hp (by
    intro i; simpa only [Equiv.apply_symm_apply] using hu (e.symm i))⟩
  left_inv f := Subtype.ext (funext fun i => congrArg f.val (e.apply_symm_apply i))
  right_inv g := Subtype.ext (funext fun i => congrArg g.val (e.symm_apply_apply i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gatherChart (d : I → ℕ) (n : ℕ) (hc : 0 < c) :
    Chart (State d (n+1)) (MidWt d n) c :=
  reframe (gather I n) hc (show 0 < 1 by decide)
    (by
      intro z
      rw [gather_total]
      simp only [SrcWt,srcDeg,pairWt,lineDeg,xdeg,one_mul,mul_add]
      have h1 := Nat.le_mul_of_pos_left (AuxDeg (lineDeg (MidWt d n)) z.1.1.1) hc
      simp only [AuxDeg,lineDeg,MidWt,pairWt,mul_add] at h1
      have h2 := Nat.le_mul_of_pos_left z.1.1.2 hc
      have h3 := Nat.le_mul_of_pos_left z.1.2.1 hc
      have h4 := Nat.le_mul_of_pos_left z.2 hc
      omega)
    (by
      intro z
      rw [gather_total,one_mul]
      simp only [SrcWt,srcDeg,pairWt,lineDeg,xdeg,one_mul]
      have h1 := Nat.le_mul_of_pos_left z.1.2.2 hc
      omega)

def expose (I : Type) (n e : ℕ) (D : Polynomial K) :
    Cell (XCore I e D) n ≃ XCore ((I × Tail n) × ℕ) e D where
  toFun z := (((((z.1.1.1.1,(residual.symm z.2).1),(residual.symm z.2).2),z.1.1.1.2),
    z.1.1.2),z.1.2)
  invFun z := ((((z.1.1.1.1.1,z.1.1.2),z.1.2),z.2),residual (z.1.1.1.1.2,z.1.1.1.2))
  left_inv z := by simp
  right_inv z := by simp

lemma expose_total (d : I → ℕ) (e : ℕ) (D : Polynomial K) (z : Cell (XCore I e D) n) :
    xDeg (lineDeg (MidWt d n)) e D (expose I n e D z) =
      IndexWt (xDeg d e D) n z := by
  obtain ⟨i,x⟩ := z
  obtain ⟨⟨u,k⟩,rfl⟩ := (residual (L := ChainBlock n)).surjective x
  simp only [expose,Equiv.coe_fn_mk,Equiv.symm_apply_apply,xDeg,uvDeg,laurentDeg,frontDeg,
    IndexWt,MidWt,pairWt,residual,total_line,lineDeg]
  omega

def exposeChart (d : I → ℕ) (n : ℕ) (G : BiPoly) (D : Polynomial K) :
    RowOut (MidWt d n) G D ≃ₗ[K] State (xDeg d G.natDegree D) n :=
  reframe (expose I n G.natDegree D) (show 0 < 1 by decide) (show 0 < 1 by decide)
    (fun z => by rw [expose_total,one_mul]) (fun z => by rw [expose_total,one_mul])

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Filter

abbrev Op (I : Type) := (I → K) → I → K

variable {h : Data c G D} {P : Op I}

lemma finite_row (hd : Tendsto d cofinite atTop) (hp : BandOp d P) (i : I) :
    ∃ (s : Finset I) (a : I → K), ∀ f, P f i = ∑ j ∈ s, a j * f j := by
  obtain ⟨k,hk⟩ := hp.band
  have hs := eventually_cofinite.mp (tendsto_atTop.mp hd (d i+k+1))
  let s := hs.toFinset
  let L : (I → K) →ₗ[K] (I → K) :=
    { toFun := P, map_add' := hp.add, map_smul' := hp.smul }
  refine ⟨s,fun j => P (Pi.single j 1) i,fun f => ?_⟩
  let g := ∑ j ∈ s, f j • (Pi.single j 1 : I → K)
  have he (j : I) (hj : d j ≤ d i+k) : g j = f j := by
    have hm : j ∈ s := hs.mem_toFinset.mpr (show ¬ d i+k+1 ≤ d j by omega)
    simp [g,Finset.sum_apply,Pi.single_apply,hm]
  have hz : ‖L (f-g) i‖ ≤ 0 :=
    hk (f-g) i 0 le_rfl (fun j _ hj => by simp [he j hj])
  rw [map_sub,Pi.sub_apply,norm_le_zero_iff,sub_eq_zero] at hz
  change L f i = _
  rw [hz]
  unfold g
  rw [map_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]; rfl

def remoteIn (P : Op I) (f : Inputs I) : Inputs I :=
  fun z => P (fun i => f (((((i,z.1.1.1.1.2),z.1.1.1.2),z.1.1.2),z.1.2),z.2)) z.1.1.1.1.1

def remoteOut (e : ℕ) (P : Op I) (v : XCore (I × ℕ) e D → K) : XCore (I × ℕ) e D → K :=
  fun z => P (fun i => v ((((i,z.1.1.1.2),z.1.1.2),z.1.2),z.2)) z.1.1.1.1

lemma remoteIn_band (hp : BandOp d P) : BandOp (SrcWt d c) (remoteIn P) := by
  refine ⟨fun f g => ?_,fun a f => ?_,?_⟩
  · funext z
    exact congrFun (hp.add (fun i => f (((((i,z.1.1.1.1.2),z.1.1.1.2),z.1.1.2),z.1.2),z.2))
      (fun i => g (((((i,z.1.1.1.1.2),z.1.1.1.2),z.1.1.2),z.1.2),z.2))) z.1.1.1.1.1
  · funext z
    exact congrFun (hp.smul a (fun i => f (((((i,z.1.1.1.1.2),z.1.1.1.2),z.1.1.2),z.1.2),z.2)))
      z.1.1.1.1.1
  obtain ⟨k,hk⟩ := hp.band
  refine ⟨k,fun f z L hL hh => ?_⟩
  unfold remoteIn
  refine hk _ _ L hL (fun j hj hj' => hh _ ?_ ?_)
  all_goals simp only [SrcWt,srcDeg,pairWt,lineDeg,AuxDeg]; omega

def restrictRow (i j l : I) := if l = i then some j else none

abbrev pickIn (i j : I) := rowMove (restrictRow i j) (fun _ => 1) 0
abbrev pickOut (e : ℕ) (D : Polynomial K) (i j : I) :=
  xMove (D := D) e (restrictRow i j) (fun _ => 1) 0

lemma Outer.restrictRow (i j : I) :
    Outer d h M (pickIn i j) (pickOut G.natDegree D i j) := by
  apply Outer.move _ _ _ (d i) (by simp)
  intro l t hl
  by_cases hi : l = i
  · subst l; omega
  simp [Stack.restrictRow,hi] at hl

lemma Outer.remoteRow (hd : Tendsto d cofinite atTop) (hp : BandOp d P) (i : I) :
    Outer d h M (pickIn i i ∘ remoteIn P)
      (pickOut G.natDegree D i i ∘ remoteOut G.natDegree P) := by
  obtain ⟨s,a,he⟩ := finite_row hd hp i
  let p (j : I) := a j • pickIn i j
  let q (j : I) := a j • pickOut G.natDegree D i j
  have hi : pickIn i i ∘ remoteIn P = ∑ j ∈ s, p j := by
    funext f z
    by_cases hzi : z.1.1.1.1.1 = i <;>
      simp [p,Finset.sum_apply,pickIn,rowMove,Stack.restrictRow,hzi,remoteIn,he]
  have ho : pickOut G.natDegree D i i ∘ remoteOut G.natDegree P = ∑ j ∈ s, q j := by
    funext f z
    by_cases hzi : z.1.1.1.1 = i <;>
      simp [q,Finset.sum_apply,pickOut,xMove,Stack.restrictRow,hzi,remoteOut,he]
  rw [hi,ho]
  exact Outer.sum s fun j _ => (Outer.restrictRow i j).smul _

lemma pickIn_ext {f g : Inputs I} (he : ∀ i, pickIn i i f = pickIn i i g) : f = g := by
  funext z
  simpa [pickIn,rowMove,restrictRow] using congrFun (he z.1.1.1.1.1) z

lemma pickStd_ext {e : ℕ} {f g : StdCore (I × ℕ) e D → K}
    (he : ∀ i, stdMove (restrictRow i i) (fun _ => 1) 0 f =
      stdMove (restrictRow i i) (fun _ => 1) 0 g) : f = g := by
  funext z
  simpa [stdMove,restrictRow] using congrFun (he z.1.1.1.1.1) z

lemma Outer.remote (hd : Tendsto d cofinite atTop) (hp : BandOp d P) :
    Outer d h M (remoteIn P) (remoteOut G.natDegree P) := by
  refine ⟨⟨fun hf => (remoteIn_band hp).oc hf,?_⟩,(remoteIn_band hp (c := c)).add,?_,?_⟩
  · intro f v hf e
    apply pickStd_ext
    intro i
    rw [← projectChain_move,embed_move]
    exact (Outer.remoteRow (h := h) hd hp i).proj hf e
  · intro f
    apply pickIn_ext
    intro i
    exact ((Outer.remoteRow (h := h) (M := M) hd hp i).dx f).trans
      ((Outer.restrictRow (d := d) (h := h) (M := M) i i).dx (remoteIn P f)).symm
  · intro f g hf hg e
    apply pickStd_ext
    intro i
    rw [← projectChain_move,← projectChain_move]
    exact (Outer.remoteRow (h := h) hd hp i).link hf hg e

variable {R : Type}

def onLeft (R : Type) (P : Op I) : Op (I × R) :=
  fun f z => P (fun i => f (i,z.2)) z.1

def onRight (I : Type) (P : Op R) : Op (I × R) :=
  fun f z => P (fun i => f (z.1,i)) z.2

lemma left_band (r : R → ℕ) (hp : BandOp d P) :
    BandOp (pairWt d r) (onLeft R P) := by
  refine ⟨fun f g => ?_,fun a f => ?_,?_⟩
  · funext z
    exact congrFun (hp.add (fun i => f (i,z.2)) (fun i => g (i,z.2))) z.1
  · funext z
    exact congrFun (hp.smul a (fun i => f (i,z.2))) z.1
  obtain ⟨k,hk⟩ := hp.band
  refine ⟨k,fun f z L hL hh => hk (fun i => f (i,z.2)) z.1 L hL (fun j hj hj' =>
    hh (j,z.2) ?_ ?_)⟩
  all_goals simp only [pairWt]; omega

lemma right_band (r : R → ℕ) (hp : BandOp d P) :
    BandOp (pairWt r d) (onRight R P) := by
  refine ⟨fun f g => ?_,fun a f => ?_,?_⟩
  · funext z
    exact congrFun (hp.add (fun i => f (z.1,i)) (fun i => g (z.1,i))) z.2
  · funext z
    exact congrFun (hp.smul a (fun i => f (z.1,i))) z.2
  obtain ⟨k,hk⟩ := hp.band
  refine ⟨k,fun f z L hL hh => hk (fun i => f (z.1,i)) z.2 L hL (fun j hj hj' =>
    hh (z.1,j) ?_ ?_)⟩
  all_goals simp only [pairWt]; omega

lemma matrix_band (d : I → ℕ) (hd : Mono D) (e : ℕ) (A : Fin (e-1) → BiPoly)
    (hb : ∀ i j r, ‖((A i).coeff j).coeff r‖ ≤ 1) :
    BandOp (xDeg d e D) (xMatrix hd e A) := by
  refine BandOp.sum _ (fun j f => rowAct hd e (A j) (xRow e j f)) (fun j _ => ?_)
  refine ⟨fun f g => ?_,fun a f => ?_,?_⟩
  · funext z
    change plainPoly hd ((A j).coeff z.1.1.2.val) (xRow e j f + xRow e j g)
      ((z.1.1.1,z.1.2),z.2) = _
    rw [xPlain_add]; rfl
  · funext z
    change plainPoly hd ((A j).coeff z.1.1.2.val) (a • xRow e j f) ((z.1.1.1,z.1.2),z.2) = _
    rw [xPlain_const]; rfl
  choose k hk using fun l : Fin (e-1) => (band_plainPoly d hd (hb j l.val)).band
  refine ⟨univ.sup k + e,fun f z L hL hh => hk z.1.1.2 (xRow e j f) ((z.1.1.1,z.1.2),z.2)
    L hL (fun b h1 h2 => hh (((b.1.1,j),b.1.2),b.2) ?_ ?_)⟩
  all_goals
    have := Finset.le_sup (f := k) (mem_univ z.1.1.2)
    simp only [xDeg,uvDeg,laurentDeg,frontDeg] at *
    omega

end
end FullMoment.Forms.Stack
