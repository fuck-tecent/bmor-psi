import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackTerms


namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots HVar FullMoment.Kummer
variable {m k n : ℕ} {S : Polynomial K} {B : Fin (G.natDegree-1) → BiPoly}
    {h : Data c G D} {ι : Type} [Fintype ι] {b : ι → Poly} {Δ : Poly} {z : K}

def evoSum (hd : Mono D) (M : ℕ) (z : K) (e k n : ℕ) (v : Basis e D (k+1) n → K) :=
  scaleH v + Gamma • onRight (Rows e D (k+1)) (fullMul (eulerPoly n M z)) v +
    linked hd e M (k+1) n v



lemma combine_euler (hd : Mono D) (M : ℕ) (z : K) (e k : ℕ)
    (v : XCore ((Rows e D k × Tail n) × ℕ) e D → K) :
    exposeRow n e D (xEuler Gamma e M v) +
      Gamma • freshFree hd e (freeH n M z) v +
      (show Cell (XCore (Rows e D k) e D) n → K from linkAfter hd e M k n (exposeRow n e D v)) =
    evoSum hd M z e k n (exposeRow n e D v) := by
  rw [expose_euler,freeH_head,fresh_add,fresh_add,fresh_tail,fresh_pow,fresh_cross,
    plain_move,plain_move]
  let x : Basis e D (k+1) n → K := exposeRow n e D v
  let a : Stack.Op (Basis e D (k+1) n) := pull n (rowLift e D (potential hd e M k))
  let b : Stack.Op (Basis e D (k+1) n) :=
    onLeft (Full n) (plainPoly (I := Rows e D k × Fin (e-1)) hd (Polynomial.X^(M+2)))
  let q : Stack.Op (Basis e D (k+1) n) := onLeft (Full n) ((plainUnshift (I := Rows e D k × Fin (e-1)) D)^[M])
  let t : Stack.Op (Basis e D (k+1) n) := onLeft (Full n) (plainPoly (I := Rows e D k × Fin (e-1)) hd Polynomial.X)
  let y := onRight (Rows e D (k+1)) (fullMul (eulerPoly n M z)) x
  let l := pull n (rowLift e D (leftX hd e k)) x
  have he : rowX hd e (k+1) (Fin.last k) = @plainPoly (Rows e D k × Fin (e-1)) D hd Polynomial.X := by
    rw [rowX,rowPoly,rowOn_last]
  have hp : pull n (potential hd e M (k+1)) x = a x + b x + q x + t l := by
    rw [potential,rowPoly,rowInv,he,rowOn_last,rowOn_last];rfl
  have hl : pull n (leftX hd e (k+1)) x = t x := by rw [leftX,he];rfl
  have ht : lead n (t x) = t (lead n x) := by
    cases n with
    | zero =>
      funext j
      change 0 = plainPoly hd Polynomial.X (0 : XCore (Rows e D k) e D → K) j.1
      rw [show plainPoly hd Polynomial.X (0 : XCore (Rows e D k) e D → K) = 0 from
        map_zero (xPlain_map hd _ _)]
      rfl
    | succ n =>
      funext j
      simp only [t,onLeft,lead]
      split
      · exact (congrFun (map_zero (xPlain_map hd _ Polynomial.X)) j.1).symm
      rfl
  have ha : linkAfter hd e M k n x = Gamma • shiftH (a x + t l) := by
    unfold linkAfter;rw [he];rfl
  change scaleH x + Gamma • shiftH (q x) +
      Gamma • (y + shiftH (b x) + shiftH (t (lead n x))) + linkAfter hd e M k n x =
    scaleH x + Gamma • y + Gamma • shiftH
      (pull n (potential hd e M (k+1)) x + lead n (pull n (leftX hd e (k+1)) x))
  rw [hp,hl,ht,ha]
  simp only [shift_add,smul_add]
  abel

variable {hm : k+(n+1)=m} {p : RowLayer V G.natDegree D k (n+1)}
    {F : Label m → Module.End K V}
    {E : Label m → Module.End K (RowTag (MidWt (rowDegree G.natDegree D k) n) G D)}
    {u : Complement (E (places hm).x)
      (embedChain (MidWt (rowDegree G.natDegree D k) n) G.natDegree D)}

lemma Stage.move_euler (hs : Stage h b Δ M z S B hm p F)
    (hi : Intertwine h (p.chart h.hc) (places hm) F M E)
    (i : Rows G.natDegree D (k+1))
    (v : RowOut (MidWt (rowDegree G.natDegree D k) n) G D) :
    let p' : RowLayer _ G.natDegree D (k+1) n := exposeChart (rowDegree G.natDegree D k) n G D
    (column p' i (reducedOp E u none v)).val =
      (action (phase b Δ n M z) none (column p' i v)).val +
        fun w => linked h.hd G.natDegree M (k+1) n (p' v).val (i,w) := by
  obtain ⟨L,R,hL,hR,hr⟩ := relay_linked h k n M
  have he (f : Raw (MidWt (rowDegree G.natDegree D k) n) c) :
      (strip (p.chart h.hc) F none f).val =
       preChainH Gamma M f.val + Gamma • rawFree (freeH n M z) f.val + L f.val := by
    apply byColumn
    intro i
    rw [slice_add h.hc (canonical_first b Δ n M z) (l := none) (by simp [blockLoc])
      hL hs.euler,fView_h (canonical_first b Δ n M z),unpack_extend]
    change _ = preChainH Gamma M (unpack i f.val) +
      Gamma • unpack i (rawFree (freeH n M z) f.val) + unpack i (L f.val)
    rw [unpack_free]
  have hl := hi.act (u := u) (places_euler hm)
    ((Transfer.euler.add ((Transfer.free (freeH n M z)).smul Gamma)).add hR) he v
  dsimp only
  funext w
  rw [Pi.add_apply,action_h]
  change exposeRow n G.natDegree D (reducedOp E u none v).val (i,w) =
    evoSum h.hd M z G.natDegree k n (exposeRow n G.natDegree D v.val) (i,w)
  rw [hl]
  have heq : exposeRow n G.natDegree D (xEuler Gamma G.natDegree M v.val) +
      Gamma • freshFree h.hd G.natDegree (freeH n M z) v.val +
      exposeRow n G.natDegree D (R v.val) =
      evoSum h.hd M z G.natDegree k n (exposeRow n G.natDegree D v.val) := by
    rw [hr]
    exact combine_euler _ _ _ _ _ _
  exact congrFun heq (i,w)

end
end FullMoment.Forms.Stack
