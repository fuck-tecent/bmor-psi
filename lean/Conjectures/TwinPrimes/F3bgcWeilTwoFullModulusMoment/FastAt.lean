import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.LayerEnds
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Advance

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Affine Koszul Filter Slots
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d a : I → ℕ}
  {G : BiPoly} {D : Polynomial K} {c M n l B : ℕ} {q : ℝ}
open HVar

def FastAt (e : ℕ) (D : Polynomial K) (c M : ℕ) (q : ℝ)
    (k n : ℕ) (x : State (rowDegree e D k) n) : Prop :=
  Rapid q (nextCost (rowWeight e D k) n c e M) x.val

variable {e m k : ℕ} {h : Data c G D}

lemma fast_start (hq : 1 < q) (x : OCV (Option (ChainBlock m)))
    (hx : Fast (chainCost m (blockCost c (c*e) 2 M)) q x.val) :
    FastAt e D c M q 0 m (initLayer m e D x) := by
  obtain ⟨C,hC,hx⟩ := hx
  have ht : Rapid q (wt (chainCost m (blockCost c (c*e) 2 M))) x.val :=
    Rapid.of_bound hq hC hx
  exact ht.select hq Prod.snd (by intro i; simp [nextCost,pairWt,rowWeight])

lemma fast_finish (hq : 1 < q) (x : State (rowDegree e D m) 0) (hx : FastAt e D c M q m 0 x) :
    Rapid q (lineDeg (rowWeight e D m)) (finishLayer m e D x).val := by
  exact Rapid.select hq hx (finishCoord _) (by
    intro i
    simp only [finishCoord,Equiv.coe_fn_mk,nextCost,pairWt,wt,Fintype.sum_option,
      chainCost,lineDeg,one_mul]
    simp [ChainBlock]
    exact le_rfl)

lemma fast_next (hX : Window.Swift G D c B h.he h.hd) (hq : 1 < q) (hb : q^B ≤ 3)
    (p : Layer V (rowDegree G.natDegree D k) (n+1))
    {T : Module.End K (RowTag (MidWt (rowDegree G.natDegree D k) n) G D)}
    (u : Complement T (embedChain (MidWt (rowDegree G.natDegree D k) n) G.natDegree D))
    (hu : ∀ x, toStd _ D (T x).val = standardDX G h.he h.hd (toStd _ D x.val))
    (v : V) (hv : FastAt G.natDegree D c M q k (n+1) (p v)) :
    FastAt G.natDegree D c M q (k+1) n (exposeChart _ n G D (h.push (p.chart h.hc) M u v)) := by
  have hw : Weighs (rowDegree G.natDegree D k) (rowWeight G.natDegree D k) :=
    ⟨rowWeight_tail _ _ _,D.natDegree+1,by omega, rowWeight_le⟩
  exact speed_layer (E := fun _ : Unit => T) (i := ()) (h := h) (M := M) _ hw hX hq hb p u hu v hv

end
end FullMoment.Forms.Stack
