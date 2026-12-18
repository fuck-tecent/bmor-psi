import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackIndex
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.RowPlan
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.RegularX
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Gradient

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open Slots
variable {n : ℕ} {ι L : Type} [Fintype ι] [Fintype L] {b : ι → Poly} {Δ : Poly}
  {a : L → K} {W : L → Full (n+1)} {z : K}

abbrev Layer (V : Type) [AddCommGroup V] [Module K V] (d : I → ℕ) (n : ℕ) :=
  V ≃ₗ[K] State d n

abbrev Layer.chart (p : Layer V d (n+1)) (hc : 0 < c) : Chart V (MidWt d n) c :=
  p.trans (gatherChart d n hc)

def column (p : Layer V d n) (i : I) (v : V) : OCV (Option (ChainBlock n)) :=
  ⟨_,(show OC (IndexWt d n) (p v).val from (p v).property).atFiber i⟩

def unpack (i : I) (f : Body I n → K) : FBase n → K :=
  fun u => f ((takeBody I n).symm (i,u))

lemma byColumn {f g : Body I n → K} (h : ∀ i, unpack i f = unpack i g) : f = g := by
  funext u
  obtain ⟨⟨i,b⟩,rfl⟩ := (takeBody I n).symm.surjective u
  exact congrFun (h i) b

lemma unpack_z (p : Layer V d (n+1)) (hc : 0 < c) (i : I) (v : V) :
    unpack i (projZ _ gamma_neg (p.chart hc v)).val =
      fView (zMap (first n) (column p i v)) := by
  funext u
  rfl

lemma unpack_extend (p : Layer V d (n+1)) (hc : 0 < c) (i : I) (f : Raw (MidWt d n) c) :
    fView (zMap (first n) (column p i (extend (p.chart hc) f))) = unpack i f.val := by
  rw [← unpack_z p hc]
  change unpack i (zProj _ ((p.chart hc) (extend _ f)).val) = _
  rw [extend_apply,zProj_incl0]

lemma headBlock (b : ι → Poly) (Δ : Poly) (n M : ℕ) (z : K) :
    BlockEqs (loc (first n)) (liftUni ∘ b) (liftUni Δ) (firstPhase b Δ n M z)
      (edge (first n) M) := by
  rw [edge,first_loc]
  exact fullChain_block_integer b Δ 1 z M 0

abbrev actLayer (n : ℕ) (a : L → K) (W : L → Full n) :=
  direction (chainPlusMask n) {none} a W

omit [Fintype J] in
lemma slice_strip (p : Layer V d (n+1)) (hc : 0 < c)
    (he : phaseForm a W = firstPhase b Δ n M z)
    {l : FullMoment.Forms.Slots.FSlot n} (hl : l ≠ blockLoc 0 3)
    (h : ∀ i x, column p i (F j x) = actLayer (n+1) a W l (column p i x))
    (i : I) (f : Raw (MidWt d n) c) :
    unpack i (strip (p.chart hc) F j f).val = fView
      (fRest n a W l (zMap (first n) (column p i (extend (p.chart hc) f)))) := by
  have hs := afterZ_step (first n) (headBlock b Δ n M z) he (first_masks n)
  rw [strip,unpack_z,h]
  refine congrArg fView (hs.commute l ?_ _)
  rw [first_loc]
  exact (@Finset.mem_erase _ (fun a b => Classical.propDecidable (a = b)) _ _ _).mpr ⟨hl,mem_univ _⟩

omit [Fintype J] in
lemma slice_z (p : Layer V d (n+1)) (hc : 0 < c)
    (he : phaseForm a W = firstPhase b Δ n M z)
    (h : ∀ i x, column p i (F j x) = actLayer (n+1) a W (blockLoc 0 3) (column p i x))
    (x : V) :
    (p.chart hc (F j x)).val = rawZ (-Gamma) (p.chart hc x).val := by
  have hz : ZData a W (first n none) := (headBlock b Δ n M z).zData he
  obtain ⟨u,U,hu,hU,hs,hg⟩ := hz.split
  funext r
  obtain ⟨r,k⟩ := r
  obtain ⟨⟨i,l⟩,rfl⟩ := (takeBody I n).symm.surjective r
  change asLine (first n) (column p i (F j x)).val (auxIdx l,k) =
    rawZ (-Gamma) (asLine (first n) (column p i x).val) (auxIdx l,k)
  rw [h]
  change asLine (first n)
    (rawMixed (chainPlusMask (n+1)) {none} a W (first n none) (column p i x).val) _ = _
  rw [test_mixed hg,mixed_z (first n) _ _ _ _ (first_masks n).z _ hU hu hs]

structure Aligned (p : Layer V d (n+1)) (r : Positions A)
    (F : J → Module.End K V) (a : L → K) (W : L → Full (n+1)) : Prop where
  z : ∀ i x, column p i (F r.z x) = actLayer (n+1) a W (blockLoc 0 3) (column p i x)
  y : ∀ i x, column p i (F r.y x) = actLayer (n+1) a W (blockLoc 0 2) (column p i x)
  v : ∀ i x, column p i (F r.v x) = actLayer (n+1) a W (blockLoc 0 5) (column p i x)
  w : ∀ i x, column p i (F r.w x) = actLayer (n+1) a W (blockLoc 0 4) (column p i x)
  x : ∀ i x, column p i (F r.x x) = actLayer (n+1) a W (blockLoc 0 1) (column p i x)

omit [Fintype J] in
theorem Aligned.input {p : Layer V d (n+1)} {r : Positions A}
    (hs : Aligned p r F a W) (hc : 0 < c) (hM : 0 < M)
    (he : phaseForm a W = firstPhase b Δ n M z) :
    Input (p.chart hc) r F (fRoots b) (liftUni Δ) M := by
  have h := headBlock b Δ n M z
  refine ⟨slice_z p hc he hs.z,?_,?_,?_,?_⟩
  · intro f
    apply byColumn
    intro i
    rw [slice_strip p hc he (l := blockLoc 0 2) (by simp [blockLoc]) hs.y]
    have hy (x : chainSource n) : fView (fRest n a W (blockLoc 0 2) x) =
        sourceY Gamma (fRoots b) (fView x) := by
      have H := afterZ_y (first n) h he (first_masks n) residual x
      rw [first_loc] at H
      exact H
    rw [hy,unpack_extend]; rfl
  · intro f
    apply byColumn
    intro i
    rw [slice_strip p hc he (l := blockLoc 0 5) (by simp [blockLoc]) hs.v]
    have hv (x : chainSource n) : fView (fRest n a W (blockLoc 0 5) x) =
        preV Gamma (liftUni Δ) (fView x) := by
      have H := afterZ_v (first n) h he (first_masks n) residual x
      rw [first_loc] at H
      exact H
    rw [hv,unpack_extend]; rfl
  · intro f
    apply byColumn
    intro i
    rw [slice_strip p hc he (l := blockLoc 0 4) (by simp [blockLoc]) hs.w]
    have hw (x : chainSource n) : fView (fRest n a W (blockLoc 0 4) x) =
        preChainW Gamma (liftUni Δ) M (fView x) := by
      have H := afterZ_chainW (first n) M hM h he (first_masks n) x
      rw [first_loc] at H
      exact H
    rw [hw,unpack_extend]; rfl
  · intro f
    apply byColumn
    intro i
    rw [slice_strip p hc he (l := blockLoc 0 1) (by simp [blockLoc]) hs.x,
      fView_dx he,unpack_extend]
    rfl

end
end FullMoment.Forms.Stack

namespace FullMoment.Affine.HVar
open Polynomial Filter Topology Finset FullMoment.Kummer
open scoped Classical
noncomputable section
variable {D : Polynomial K} {e n : ℕ} {ρ σ : ℝ}


abbrev RowSystem (e : ℕ) (D : Polynomial K) (n : ℕ) :=
  (Rows e D n → K) → Rows e D n → K

abbrev XFamily (e : ℕ) (D : Polynomial K) :=
  ∀ {I : Type}, (XCore I e D → K) → XCore I e D → K

def rowOn (e : ℕ) (D : Polynomial K) (p : XFamily e D) :
    ∀ n, Fin n → RowSystem e D n
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.lastCases (@p (Rows e D n))
      (fun j => liftRow e D (rowOn e D (@p) n j)) i

lemma rowOn_last (e : ℕ) (D : Polynomial K) (p : XFamily e D) (n : ℕ) :
    rowOn e D (@p) (n+1) (Fin.last n) = @p (Rows e D n) := by
  rw [rowOn]
  exact Fin.lastCases_last (motive := fun _ : Fin (n+1) => RowSystem e D (n+1))

lemma rowOn_cast (e : ℕ) (D : Polynomial K) (p : XFamily e D) {n : ℕ} (i : Fin n) :
    rowOn e D (@p) (n+1) i.castSucc = liftRow e D (rowOn e D (@p) n i) := by
  rw [rowOn]
  exact Fin.lastCases_castSucc (motive := fun _ : Fin (n+1) => RowSystem e D (n+1)) i

def rowPoly (hd : Mono D) (e : ℕ) (P : Polynomial K) :=
  rowOn e D (fun {_} => plainPoly hd P)

def rowInv (e : ℕ) (D : Polynomial K) (M : ℕ) :=
  rowOn e D (fun {_} => (plainUnshift D)^[M])

def rowGrad (hd : Mono D) (e M : ℕ) :=
  rowOn e D (fun {_} => TBlock.gradient hd M)

abbrev rowS (hd : Mono D) (e : ℕ) (S : Polynomial K) := rowPoly hd e S

def rowA (hd : Mono D) (e : ℕ) (S : Polynomial K) (A : Fin (e-1) → BiPoly) :=
  rowOn e D (fun {_} x => plainPoly hd S (plainT hd x) + xMatrix hd e A x)

def rowReg (hd : Mono D) (e : ℕ) (S U : Polynomial K) (N : ℕ) (A : Fin (e-1) → BiPoly) :=
  rowOn e D (fun {_} => TBlock.regularX hd S U N e A)

abbrev rowX (hd : Mono D) (e : ℕ) := rowPoly hd e X

def leftX (hd : Mono D) (e : ℕ) : ∀ n, RowSystem e D n
  | 0 => 0
  | n+1 => rowX hd e (n+1) (Fin.last n)

def rowLift (e : ℕ) (D : Polynomial K) {n : ℕ} (p : RowSystem e D n) : RowSystem e D (n+1) :=
  liftRow e D p

def neighbors (hd : Mono D) (e : ℕ) : ∀ n, Fin n → RowSystem e D n
  | 0, i => Fin.elim0 i
  | n+1, i => Fin.lastCases (rowLift e D (leftX hd e n))
    (fun j => rowLift e D (neighbors hd e n j) +
      if j.val+1 = n then rowX hd e (n+1) (Fin.last n) else 0) i

lemma neighbors_last (hd : Mono D) (e n : ℕ) :
    neighbors hd e (n+1) (Fin.last n) = rowLift e D (leftX hd e n) := by
  rw [neighbors]
  exact Fin.lastCases_last (motive := fun _ : Fin (n+1) => RowSystem e D (n+1))

lemma neighbors_cast (hd : Mono D) (e : ℕ) {n : ℕ} (i : Fin n) :
    neighbors hd e (n+1) i.castSucc = rowLift e D (neighbors hd e n i) +
      if i.val+1 = n then rowX hd e (n+1) (Fin.last n) else 0 := by
  rw [neighbors]
  exact Fin.lastCases_castSucc (motive := fun _ : Fin (n+1) => RowSystem e D (n+1)) i

def potential (hd : Mono D) (e M : ℕ) : ∀ n, RowSystem e D n
  | 0 => 0
  | n+1 => ((rowLift e D (potential hd e M n) +
      rowPoly hd e (X^(M+2)) (n+1) (Fin.last n)) +
      rowInv e D M (n+1) (Fin.last n)) +
      rowX hd e (n+1) (Fin.last n) ∘ rowLift e D (leftX hd e n)

end
end FullMoment.Affine.HVar

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms FullMoment.Connection
open scoped Classical
noncomputable section

variable {G : BiPoly} {he : 0 < G.natDegree} {c : ℕ}

open FullMoment.Kummer

lemma XRegular.uniform_bounded {ι : Type} [Fintype ι] {b : ι → Poly}
    (hb : Function.Injective b) (hG : G = biRoots (liftUni ∘ b)) (h : XRegular he c) (hg : 1 < G.natDegree)
    {S : Polynomial K} (hs : Separator G S) (hs₁ : Bound S 1) :
    ∃ u : Fin (G.natDegree-1) → BiPoly, (∀ j i, Bound ((u j).coeff i) 1) ∧ TProjection G he S u := by
  choose q u hq hu hr using reduce_dt h.monic hg hs
  refine ⟨u,?_,?_⟩
  · intro j
    subst G
    exact column_integral hb h.good hs₁ j.val (hq j) (hr j)
  intro I d D hd hx v a w f hv hf heq
  let g := ∑ j, xSeries hd G.natDegree 0 (q j) (xRow G.natDegree j v)
  have hg' : OC (stdDeg d G.natDegree D) g :=
    (Koszul.oc (stdDeg d G.natDegree D)).sum_mem fun j _ =>
      h.series_oc hd (xRow_oc hv j) (hq j) 0
  apply h.compare hd hx (xPlain_oc hd S hf) hg'
  have ht := congrArg (plainPoly hd S) heq
  rw [xPlain_add,xPlain_add,h.dx_poly hd hf,xEmbed_poly,xEmbed_poly,
    h.residual hd S hv q u hq hu hr] at ht
  rw [ht,xPlain_add,xMatrix,embed_add,embed_add,embed_add]
  unfold g
  abel

end
end FullMoment.Affine

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

open HVar FullMoment.Kummer Polynomial Filter

variable {l n : ℕ} {P : Op I} {S : Polynomial K}

lemma lift_band (e : ℕ) (D : Polynomial K) (hp : BandOp d P) :
    BandOp (xDeg d e D) (liftRow e D P) :=
  left_band Int.natAbs (left_band Fin.val (left_band Fin.val hp))

lemma row_tail (e : ℕ) (D : Polynomial K) (n : ℕ) :
    Tendsto (rowDegree e D n) cofinite atTop := by
  induction n with
  | zero => exact Window.finite_tail (fun _ : Unit => 0)
  | succ n ih =>
    exact deg_prod (deg_prod (deg_prod ih (Window.finite_tail (Fin.val (n := e-1))))
      (Window.finite_tail (Fin.val (n := D.natDegree)))) Window.int_tail

lemma row_band (e : ℕ) (D : Polynomial K) (p : XFamily e D)
    (hp : ∀ {U : Type} (d : U → ℕ), BandOp (xDeg d e D) (@p U)) (n : ℕ) (i : Fin n) :
    BandOp (rowDegree e D n) (rowOn e D (@p) n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => rw [rowOn_last]; exact hp _
    | cast j => rw [rowOn_cast]; exact lift_band _ _ (ih j)

lemma poly_band (hd : Mono D) (e : ℕ) (hS : Bound S 1) (n : ℕ) (i : Fin n) :
    BandOp (rowDegree e D n) (rowPoly hd e S n i) :=
  row_band e D (fun {_} => plainPoly hd S) (fun _ => band_plainPoly _ hd hS) n i

lemma inv_band (e : ℕ) (D : Polynomial K) (M n : ℕ) (i : Fin n) :
    BandOp (rowDegree e D n) (rowInv e D M n i) :=
  row_band e D (fun {_} => (plainUnshift D)^[M])
    (fun _ => (band_plainUnshift _ D).iter M) n i

lemma a_band (hd : Mono D) (e : ℕ) (hS : Bound S 1) {A : Fin (e-1) → BiPoly}
    (ha : ∀ j i, Bound ((A j).coeff i) 1) (n : ℕ) (i : Fin n) :
    BandOp (rowDegree e D n) (rowA hd e S A n i) :=
  row_band e D (fun {_} x => plainPoly hd S (plainT hd x) + xMatrix hd e A x)
    (fun d => ((band_plainPoly _ hd hS).comp (band_plainT _ hd)).plus
      (matrix_band d hd e A ha)) n i

lemma grad_band (hd : Mono D) (e M n : ℕ) (i : Fin n) :
    BandOp (rowDegree e D n) (rowGrad hd e M n i) := by
  refine row_band e D (fun {_} => TBlock.gradient hd M) ?_ n i
  intro U d
  have ht : ‖(M:K)+2‖ ≤ 1 := by
    simpa using IsUltrametricDist.norm_natCast_le_one K (M+2)
  have hp : Bound (X^(M+1)) 1 := by
    intro l; rw [coeff_X_pow]; split <;> simp
  exact ((band_plainPoly _ hd hp).scale _ ht).plus
    ((((band_plainUnshift _ D).iter (M+1)).comp (band_plainPoly _ hd (deriv_norm hd.norm))).scale _
      (by rw [norm_neg]; exact IsUltrametricDist.norm_natCast_le_one K M))

lemma leftX_band (hd : Mono D) (e n : ℕ) :
    BandOp (rowDegree e D n) (leftX hd e n) := by
  cases n with
  | zero => exact BandOp.zero _
  | succ n => exact poly_band hd e Bound.var _ _

lemma neighbors_band (hd : Mono D) (e n : ℕ) (i : Fin n) :
    BandOp (rowDegree e D n) (neighbors hd e n i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => rw [neighbors_last]; exact lift_band _ _ (leftX_band hd e n)
    | cast j =>
      rw [neighbors_cast]
      refine (lift_band e D (ih j)).plus ?_
      split
      · exact poly_band hd e Bound.var (n+1) (Fin.last n)
      exact BandOp.zero _

lemma potential_band (hd : Mono D) (e M n : ℕ) :
    BandOp (rowDegree e D n) (potential hd e M n) := by
  induction n with
  | zero => exact BandOp.zero _
  | succ n ih =>
    have hp : Bound (X^(M+2) : Polynomial K) 1 := by
      intro l; rw [coeff_X_pow]; split <;> simp
    exact (((lift_band e D ih).plus (poly_band hd e hp _ (Fin.last n))).plus
      (inv_band e D M _ (Fin.last n))).plus
        ((poly_band hd e Bound.var _ (Fin.last n)).comp (lift_band e D (leftX_band hd e n)))

end
end FullMoment.Forms.Stack

namespace FullMoment.Affine.HVar
open Filter Topology Finset Polynomial
open scoped Classical
noncomputable section

variable {I : Type} {D : Polynomial K} {e n : ℕ}

lemma band_liftRow {d : I → ℕ} {F : (I → K) → I → K}
    (hf : BandOp d F) (e : ℕ) (D : Polynomial K) :
    BandOp (xDeg d e D) (liftRow e D F) := by
  obtain ⟨k,hk⟩ := hf.band
  refine ⟨?_,?_,k,?_⟩
  · intro f g
    funext z
    exact congrFun (hf.add (fun i => f (((i,z.1.1.2),z.1.2),z.2))
      (fun i => g (((i,z.1.1.2),z.1.2),z.2))) z.1.1.1
  · intro c f
    funext z
    exact congrFun (hf.smul c (fun i => f (((i,z.1.1.2),z.1.2),z.2))) z.1.1.1
  · intro f z L hL h
    apply hk (fun i => f (((i,z.1.1.2),z.1.2),z.2)) z.1.1.1 L hL
    intro i hi hi'
    apply h (((i,z.1.1.2),z.1.2),z.2)
    all_goals simp only [xDeg,uvDeg,laurentDeg,frontDeg];omega

lemma band_rowLift {F : RowSystem e D n} (hf : BandOp (rowDegree e D n) F) :
    BandOp (rowDegree e D (n+1)) (rowLift e D F) :=
  band_liftRow hf e D

lemma band_rowPoly_last (hd : Mono D) (e n : ℕ) {A : Polynomial K} (hA : ∀ i, ‖A.coeff i‖ ≤ 1) :
    BandOp (rowDegree e D (n+1)) (rowPoly hd e A (n+1) (Fin.last n)) := by
  rw [rowPoly,rowOn_last]
  exact band_plainPoly (frontDeg (rowDegree e D n) (e-1)) hd hA

lemma band_rowX_last (hd : Mono D) (e n : ℕ) :
    BandOp (rowDegree e D (n+1)) (rowX hd e (n+1) (Fin.last n)) :=
  band_rowPoly_last hd e n (A := X) (by intro i;rw [coeff_X];split <;> simp)

lemma band_leftX (hd : Mono D) (e n : ℕ) :
    BandOp (rowDegree e D n) (leftX hd e n) := by
  cases n with
  | zero => exact BandOp.zero _
  | succ n => exact band_rowX_last hd e n

lemma band_rowInv_last (D : Polynomial K) (e M n : ℕ) :
    BandOp (rowDegree e D (n+1)) (rowInv e D M (n+1) (Fin.last n)) := by
  rw [rowInv,rowOn_last]
  exact (band_plainUnshift (frontDeg (rowDegree e D n) (e-1)) D).iter M

theorem band_potential (hd : Mono D) (e M n : ℕ) :
    BandOp (rowDegree e D n) (potential hd e M n) := by
  induction n with
  | zero => exact BandOp.zero _
  | succ n ih =>
    have hp : ∀ i, ‖((X : Polynomial K)^(M+2)).coeff i‖ ≤ 1 := by
      intro i
      rw [coeff_X_pow]
      split <;> simp
    exact (((band_rowLift ih).plus (band_rowPoly_last hd e n hp)).plus
      (band_rowInv_last D e M n)).plus
      ((band_rowX_last hd e n).comp (band_rowLift (band_leftX hd e n)))

theorem band_potential_const (hd : Mono D) (e M n : ℕ) (c : K) (hc : ‖c‖ ≤ 1) :
    BandOp (rowDegree e D n) (fun x => potential hd e M n x + c • x) :=
  (band_potential hd e M n).plus ((BandOp.identity _).scale c hc)


end
end FullMoment.Affine.HVar
