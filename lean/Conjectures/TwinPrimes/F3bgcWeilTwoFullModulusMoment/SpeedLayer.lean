import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackIndex
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SpeedVW
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.PhaseRate
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackRows
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.SpeedX
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.RowPlan
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.ExactX

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Affine Koszul Filter Slots
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d a : I → ℕ}
  {G : BiPoly} {D : Polynomial K} {c M n l B : ℕ} {q : ℝ}
def nextCost (a : I → ℕ) (n c l M : ℕ) :=
  pairWt a (wt (chainCost n (blockCost c (c*l) 2 M)))

def innerCost (a : I → ℕ) (n c l M : ℕ) :=
  pairWt a (wt (fun z : ChainBlock n => blockCost c (c*l) 2 M z.2))

lemma later_gather (z : Body I n × ℕ) (j : Fin n) (t : Fin 6) :
    (gather I n z).2 (some (j.succ,t)) = z.1.1.1.1.1.1.2 (j,t) := by
  change lineIndex (first n) (auxIdx (takeBody I n z.1).2,z.2) (fIndex (j,t)) = _
  rw [← first_fCoord]
  simp only [lineIndex,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
  rfl

lemma next_gather (a : I → ℕ) (c l M : ℕ) (z : Body I n × ℕ) :
    nextCost a (n+1) c l M (gather I n z) =
      lineDeg (inputBlock (innerCost a n c l M) c l M) z := by
  have h (i : Fin 6) : (gather I n z).2 (some (0,i)) =
      ![z.1.2.1,z.1.2.2,z.1.1.2,z.2,z.1.1.1.2,z.1.1.1.1.2] i := by
    fin_cases i <;> rfl
  have hh : (gather I n z).2 none = z.1.1.1.1.1.2 := rfl
  have hi : (gather I n z).1 = z.1.1.1.1.1.1.1 := rfl
  simp only [nextCost,pairWt,wt,Fintype.sum_option,Fintype.sum_prod_type,Fin.sum_univ_succ,
    chainCost,hh,hi,h,later_gather,blockCost,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,
    lineDeg,inputBlock,inputY,innerCost,xdeg]
  simp
  omega

lemma next_expose (a : I → ℕ) (c l M : ℕ) (D : Polynomial K)
    (z : Cell (XCore I l D) n) :
    xCharge (lineDeg (innerCost a n c l M)) l D (expose I n l D z) =
      nextCost (xCharge a l D) n c l M z := by
  obtain ⟨i,x⟩ := z
  obtain ⟨⟨u,k⟩,rfl⟩ := (residual (L := ChainBlock n)).surjective x
  simp only [expose,Equiv.coe_fn_mk,Equiv.symm_apply_apply,xCharge,tCharge,
    innerCost,nextCost,pairWt,lineDeg,wt,Fintype.sum_option,chainCost,one_mul]
  change a i.1.1.1 + (∑ j : ChainBlock n, blockCost c (c*l) 2 M j.2 * u j) + k + _ =
    a i.1.1.1 + _ + (k + ∑ j : ChainBlock n, blockCost c (c*l) 2 M j.2 * u j)
  omega

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Affine Koszul Filter Slots
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [AddCommGroup V] [Module K V] {d a : I → ℕ}
  {G : BiPoly} {D : Polynomial K} {c M n l B : ℕ} {q : ℝ}
structure Weighs (d a : I → ℕ) : Prop where
  proper : Tendsto a cofinite atTop
  cap : ∃ L : ℕ, 0 < L ∧ ∀ i, a i ≤ L*d i

lemma Weighs.prod {R : J → ℕ} {S : J → ℕ}
    (h : Weighs d a) (h' : Weighs R S) : Weighs (pairWt d R) (pairWt a S) := by
  obtain ⟨L,hL,hl⟩ := h.cap
  obtain ⟨N,hN,hn⟩ := h'.cap
  refine ⟨deg_prod h.proper h'.proper, L+N, by omega,fun i => ?_⟩
  simp only [pairWt,Nat.add_mul,Nat.mul_add]
  have h₁ := hl i.1
  have h₂ := hn i.2
  omega

lemma Weighs.line (h : Weighs d a) : Weighs (lineDeg d) (lineDeg a) :=
  h.prod (show Weighs id id from ⟨nat_proper,1,by omega,by simp⟩)

lemma Weighs.front (h : Weighs d a) (n : ℕ) :
    Weighs (frontDeg d n) (frontDeg a n) :=
  h.prod (show Weighs (Fin.val (n := n)) Fin.val from
    ⟨Window.finite_tail _,1,by omega,by simp⟩)

lemma Weighs.log (h : Weighs d a) : Weighs (laurentDeg d) (laurentDeg a) :=
  h.prod (show Weighs Int.natAbs Int.natAbs from
    ⟨Window.int_tail,1,by omega,by simp⟩)

lemma Weighs.oc {f : I → K} (h : Weighs d a) (hf : OC d f) : OC a f := by
  obtain ⟨L,hl,h⟩ := h.cap
  exact hf.dilate id hl h

lemma Weighs.weight {L : Type} [Fintype L] (w : L → ℕ) (hw : ∀ i, 0 < w i) :
    Weighs total (wt w) := by
  refine ⟨tendsto_atTop_mono ?_ (total_tendsto L), (∑ i, w i)+1,by omega,?_⟩
  · exact fun u => Finset.sum_le_sum (fun i _ => Nat.le_mul_of_pos_left _ (hw i))
  · intro u
    rw [total,wt,mul_sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _
      ((single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (by omega))

lemma Weighs.inner (h : Weighs d a) (n : ℕ) (hc : 0 < c) (hl : 0 < l) (M : ℕ) :
    Weighs (MidWt d n) (innerCost a n c l M) := by
  refine h.prod (Weighs.weight _ ?_)
  rintro ⟨i,j⟩
  fin_cases j <;> simp [blockCost,hc,hl]

end
end FullMoment.Forms.Stack

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Affine Koszul Filter Slots
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d a : I → ℕ}
  {G : BiPoly} {D : Polynomial K} {c M n l B : ℕ} {q : ℝ}

section
variable {E : J → Module.End K (RowTag d G D)} {i : J} {h : Data c G D}

omit [Fintype J] in
lemma speed_push (ha : Weighs d a) (hX : Window.Swift G D c B h.he h.hd)
    (hq : 1 < q) (hb : q^B ≤ 3) (Q : Chart V d c)
    (u : Complement (E i) (embedChain d G.natDegree D)) (hu : DX h E i)
    (v : V) (hv : Rapid q (lineDeg (inputBlock a c G.natDegree M)) (Q v).val) :
    Rapid q (xCharge (lineDeg a) G.natDegree D) (h.push Q M u v).val := by
  let z := projZ _ gamma_neg (Q v)
  have hz : Rapid q (inputBlock a c G.natDegree M) z.val :=
    hv.zProj hq gamma_neg
  let t := h.midMap d M z
  have ht : Rapid q (Window.inSpeed (lineDeg a) c G.natDegree D) (toStd _ D t.val) :=
    hz.block hq h.hc h.he h.hp h.hG h.hd gamma_norm_three
  obtain ⟨x,y,hxy⟩ := u.onto t
  have hp : h.push Q M u v = y := by
    change u.push t = y
    rw [← hxy,u.push_eq]
  rw [hp]
  have hw := ha.line
  have hw' : Weighs (stdDeg (lineDeg d) G.natDegree D)
      (stdDeg (lineDeg a) G.natDegree D) :=
    (((hw.front G.natDegree).log).front D.natDegree).log
  have hw'' : Weighs (xDeg (lineDeg d) G.natDegree D)
      (xDeg (lineDeg a) G.natDegree D) :=
    ((hw.front (G.natDegree-1)).front D.natDegree).log
  apply hX hw.proper hq hb (hw'.oc x.property.toStd) (hw''.oc y.property)
  rw [← hu]
  have heq : toStd _ D (E i x).val + embed y.val = toStd _ D t.val :=
    congrArg (fun w => toStd _ D w.val) hxy
  rw [heq]
  exact ht
end

theorem speed_layer (a : I → ℕ) (ha : Weighs d a) {h : Data c G D}
    (hX : Window.Swift G D c B h.he h.hd) (hq : 1 < q) (hb : q^B ≤ 3)
    (p : Layer V d (n+1)) {E : J → Module.End K (RowTag (MidWt d n) G D)} {i : J}
    (u : Complement (E i) (embedChain (MidWt d n) G.natDegree D)) (hu : DX h E i)
    (v : V) (hv : Rapid q (nextCost a (n+1) c G.natDegree M) (p v).val) :
    Rapid q (nextCost (xCharge a G.natDegree D) n c G.natDegree M)
      ((exposeChart d n G D) (h.push (p.chart h.hc) M u v)).val := by
  have hf : Rapid q (lineDeg (inputBlock (innerCost a n c G.natDegree M) c G.natDegree M))
      ((p.chart h.hc) v).val :=
    hv.select hq (gather I n) (fun z => (next_gather _ _ _ _ z).ge)
  have hz := speed_push (ha.inner n h.hc h.he M) hX hq hb (p.chart h.hc) u hu v hf
  exact hz.select hq (expose I n G.natDegree D) (fun z => (next_expose _ _ _ _ _ z).ge)

end
end FullMoment.Forms.Stack

namespace FullMoment.Affine.HVar
open Filter Topology Finset FullMoment.Window
open scoped Classical
noncomputable section

variable {e n : ℕ} {D : Polynomial K} {ρ : ℝ}

lemma rowDegree_le (i : Rows e D n) :
    rowDegree e D n i ≤ rowWeight e D n i + n * (e + D.natDegree) := by
  induction n with
  | zero => simp [rowDegree,rowWeight]
  | succ n ih =>
    let u : XCore (Rows e D n) e D := i
    have h := ih u.1.1.1
    change rowDegree e D n u.1.1.1 + u.1.1.2.val + u.1.2.val + u.2.natAbs ≤
      rowWeight e D n u.1.1.1 + TBlock.deg u.1.2 u.2 + (n+1)*(e+D.natDegree)
    rw [Nat.add_mul,Nat.one_mul,TBlock.deg]
    split
    · have hm := Nat.le_mul_of_pos_left u.2.toNat (show 0 < D.natDegree by
        exact lt_of_le_of_lt (Nat.zero_le _) u.1.2.isLt)
      omega
    · omega

lemma rowWeight_le (i : Rows e D n) :
    rowWeight e D n i ≤ (D.natDegree+1) * rowDegree e D n i := by
  induction n with
  | zero => simp [rowDegree,rowWeight]
  | succ n ih =>
    let u : XCore (Rows e D n) e D := i
    have h := ih u.1.1.1
    change rowWeight e D n u.1.1.1 + TBlock.deg u.1.2 u.2 ≤
      (D.natDegree+1) * (rowDegree e D n u.1.1.1 + u.1.1.2.val + u.1.2.val + u.2.natAbs)
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul] at h ⊢
    rw [TBlock.deg]
    split
    · rw [show u.2.toNat = u.2.natAbs by omega]
      omega
    · omega

lemma rowDegree_tail (e : ℕ) (D : Polynomial K) (n : ℕ) :
    Tendsto (rowDegree e D n) cofinite atTop := by
  induction n with
  | zero => exact finite_tail (fun _ : Unit => 0)
  | succ n ih =>
    exact deg_prod (deg_prod (deg_prod ih (finite_tail (Fin.val (n:=e-1))))
      (finite_tail (Fin.val (n:=D.natDegree)))) int_tail

lemma rowWeight_tail (e : ℕ) (D : Polynomial K) (n : ℕ) :
    Tendsto (rowWeight e D n) cofinite atTop := by
  rw [tendsto_atTop]
  intro k
  filter_upwards [(rowDegree_tail e D n).eventually (eventually_ge_atTop (k+n*(e+D.natDegree)))]
    with i hi
  have := rowDegree_le i
  omega


end
end FullMoment.Affine.HVar
