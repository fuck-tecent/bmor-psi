import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FreePhase
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.XRegular

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Germ MvPolynomial
open scoped Classical
noncomputable section

variable {n : ℕ} {ι : Type} [Fintype ι]

def fIndex (j : ChainBlock n) : FSlot n := blockLoc j.1.succ j.2

def fCoord (j : ChainBlock n) : FInput n := some (some (some (some (some (some j)))))

lemma first_fCoord (j : ChainBlock n) : first n (some (fCoord j)) = fIndex j := by
  cases j
  rfl

lemma fCoord_index (j : ChainBlock n) (u : FBase n) : auxIdx u (fCoord j) = u.1.1.1.1.1 j := rfl

lemma fCoord_add (j : ChainBlock n) (u : FBase n) :
    auxIdx u + coord (fCoord j) =
      auxIdx (((((u.1.1.1.1.1 + coord j,u.1.1.1.1.2),u.1.1.1.2),u.1.1.2),u.1.2),u.2) := by
  funext i
  match i with
  | none | some none | some (some none) | some (some (some none)) |
    some (some (some (some none))) | some (some (some (some (some none)))) =>
      simp only [Pi.add_apply,coord,fCoord,Option.some.injEq,reduceCtorEq,ite_false,add_zero]
      rfl
  | some (some (some (some (some (some l))))) =>
      simp [auxIdx,fCoord,srcIndex,packAux,stackAux,srcCoord,auxH,fGroup,ytx,
        lineIndex,residual,coord]

def fEdge (j : ChainBlock n) (M : ℕ) : BPoly n :=
  X none * rename some (pderiv (j.1.succ,j.2) (edgeOver K (n+1) M))

def fBaseP (P : MvPolynomial (Fin 6) K) (j : ChainBlock n) (M : ℕ) : BPoly n :=
  rename (blockLoc j.1.succ) (pderiv j.2 P) + fEdge j M

def fPotential (P : MvPolynomial (Fin 6) K) (j : ChainBlock n) (M : ℕ) : BPoly n :=
  if j.2 ∈ sixMask then X (fIndex j) * fBaseP P j M else fBaseP P j M

lemma fEdge_safe (j : ChainBlock n) (M : ℕ) (l : Fin 6) (hl : l ≠ 0) :
    blockLoc 0 l ∉ (fEdge j M).vars := by
  intro h
  rw [fEdge] at h
  rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
  · simp [blockLoc] at h
  obtain ⟨u,hu,he⟩ := mem_vars_rename _ _ h
  have hu' : u = (0,l) := Option.some.inj he
  subst u
  by_cases ht : j.2 = 0
  · rw [ht,edgeOver_t] at hu
    obtain ⟨i,_,hi⟩ := mem_vars_rename _ _ hu
    exact hl (Prod.mk.inj hi).2.symm
  rw [edgeOver_deriv _ _ ht] at hu
  split at hu
  · rw [pderiv_pow,pderiv_X_self,mul_one] at hu
    rcases Finset.mem_union.mp (vars_mul _ _ hu) with hh | hh
    · have hx : (M : MvPolynomial (ChainBlock (n+1)) K) = C (M:K) := (map_natCast C M).symm
      rw [hx,vars_C] at hh
      exact notMem_empty _ hh
    have hm := vars_pow _ _ hh
    simp at hm
    exact Fin.succ_ne_zero j.1 hm.1.symm
  simp at hu

lemma fPotential_free (P : MvPolynomial (Fin 6) K) (j : ChainBlock n) (M : ℕ) :
    actsFreely (fPotential P j M) := by
  apply act_notMem
  intro l hl h
  have h₁ : blockLoc 0 l ∉ (fBaseP P j M).vars := by
    intro h
    rw [fBaseP] at h
    rcases Finset.mem_union.mp (vars_add_subset _ _ h) with h | h
    · obtain ⟨i,_,hi⟩ := mem_vars_rename _ _ h
      simp [blockLoc] at hi
    exact fEdge_safe _ _ _ hl h
  rw [fPotential] at h
  split at h
  · rcases Finset.mem_union.mp (vars_mul _ _ h) with h | h
    · simp [fIndex,blockLoc] at h
      exact Fin.succ_ne_zero j.1 h.1.symm
    exact h₁ h
  exact h₁ h

lemma fBaseP_deriv (b : ι → Poly) (Δ : Poly) (M : ℕ) (z : K) (j : ChainBlock n) :
    pderiv (fIndex j) (firstPhase b Δ n M z) = fBaseP (fullSixForm b Δ) j M := by
  rw [firstPhase,fIndex,fullChain_deriv,one_smul]
  rfl

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c n M : ℕ}
    {a : J → K} {W : J → Index (FSlot n)} {z : K}

def firstH (π : K) {D : Polynomial K} (hd : Mono D) (M : ℕ) (z : K)
    {e : ℕ} (q : StdBody n e D) :=
  standardHDH π M q + π • freeStd hd (freeH n M z) q

theorem Good.fProj_h (h : Good (liftUni ∘ b) (liftUni Δ) c)
    (he : phaseForm a W = firstPhase b Δ n M z) (x : chainSource n) :
    toStd _ (liftUni Δ) (h.chainMap n M (fRest n a W none x)).val =
      firstH (dworkGamma 3) h.main M z
        (toStd _ (liftUni Δ) (h.chainMap n M x).val) := by
  have hx := fView_oc h.weight x
  let P := biRoots (liftUni ∘ b)
  let D := liftUni Δ
  let π := dworkGamma 3
  have hu : OC (fDeg n c) (preChainH π M (fView x)) :=
    hx.preEulerH.add ((hx.preHW M).const _)
  have hq : OC (fDeg n c) (π • freeSrc (freeH n M z) (fView x)) :=
    (freeSrc_oc hx _).const _
  change projectChain π P D M (fView (fRest n a W none x)) = _
  rw [fView_h he,projectChain_add h.weight h.deg (Connection.roots_monic _) h.bound h.main
    gamma_norm_three hu hq M,projectChain_smul,freeSrc_proj h.weight h.deg (Connection.roots_monic _)
    h.bound h.main gamma_norm_three hx,projectChain_h h.weight h.deg (Connection.roots_monic _)
    h.bound h.main gamma_norm_three hx,firstH]
  rfl

end
end FullMoment.Forms.Slots

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms FullMoment.Forms.Koszul FullMoment.Connection
open scoped Classical
noncomputable section
variable {I J : Type} {d : I → ℕ} {D : Polynomial K} {c : ℕ}
    {G : BiPoly} {he : 0 < G.natDegree} {hd : Mono D} {i t : J}
    {E : J → Module.End K (oc (tagDeg (outDeg d G.natDegree) D))}

lemma chainDecompose (u : Complement (E i) (embedChain d G.natDegree D))
    (hF : ∀ x, toStd _ D (E i x).val = standardDX G he hd (toStd _ D x.val))
    (t : J) (v : oc (xDeg (lineDeg d) G.natDegree D)) :
    ∃ f, OC (stdDeg (lineDeg d) G.natDegree D) f ∧
      standardDX G he hd f + embed (reducedOp E u t v).val =
        toStd _ D (E t (embedChain d G.natDegree D v)).val := by
  let w := E t (embedChain d G.natDegree D v)
  obtain ⟨x,y,hxy⟩ := u.onto w
  have hw : reducedOp E u t v = y := by
    change u.push w = y
    rw [← hxy,u.push_eq]
  refine ⟨_,x.property.toStd,?_⟩
  rw [hw,← hF]
  exact congrArg (fun z => toStd _ D z.val) hxy

lemma chainReplace (u : Complement (E i) (embedChain d G.natDegree D))
    (v : oc (xDeg (lineDeg d) G.natDegree D)) {w : XCore (I × ℕ) G.natDegree D → K}
    (ht : toStd _ D (E t (embedChain d G.natDegree D v)).val = embed w) :
    (reducedOp E u t v).val = w := by
  have hw : OC (xDeg (lineDeg d) G.natDegree D) w := by
    apply xEmbed_oc
    rw [← ht]
    exact (E t (embedChain d G.natDegree D v)).property.toStd
  let w' : oc (xDeg (lineDeg d) G.natDegree D) := ⟨w,hw⟩
  have hz : E t (embedChain d G.natDegree D v) =
      embedChain d G.natDegree D w' := Subtype.ext (toStd_inj ht)
  change (u.push (E t (embedChain d G.natDegree D v))).val = w
  rw [hz,u.retract]

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms FullMoment.Connection
open scoped Classical
noncomputable section

variable {G : BiPoly} {he : 0 < G.natDegree} {c : ℕ}

def TProjection (G : BiPoly) (he : 0 < G.natDegree) (S : Polynomial K)
    (u : Fin (G.natDegree-1) → BiPoly) : Prop :=
  ∀ {I : Type} {d : I → ℕ} {D : Polynomial K} {hd : Mono D},
  ExactX d G he hd → ∀ (v a w : XCore I G.natDegree D → K)
    (f : StdCore I G.natDegree D → K),
    OC (xDeg d G.natDegree D) v → OC (stdDeg d G.natDegree D) f →
    standardDX G he hd f + embed w = standardDT G he hd (embed v) + embed a →
    plainPoly hd S w = plainPoly hd S (plainT hd v + a) + xMatrix hd G.natDegree u v

lemma XRegular.uniform_proj (h : XRegular he c) (hg : 1 < G.natDegree)
    {S : Polynomial K} (hs : Separator G S) :
    ∃ u : Fin (G.natDegree-1) → BiPoly, TProjection G he S u := by
  choose q u hq hu hr using reduce_dt h.monic hg hs
  refine ⟨u,?_⟩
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

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {J : Type} {n e M : ℕ} {D : Polynomial K} {P : BiPoly} {π z : K}
    {he : 0 < P.natDegree} {hd : Mono D}
    {i t : J}
    {E : J → Module.End K (oc (tagDeg (outDeg (total (I := ChainBlock n)) P.natDegree) D))}

abbrev bodyDeg (n e : ℕ) (D : Polynomial K) :=
  xDeg (lineDeg (total (I := ChainBlock n))) e D

def firstTimeExtra (π : K) (hd : Mono D) (e M : ℕ) (v : XBody n e D) : XBody n e D :=
  xTwist π hd e M v + π • freeX hd e (timePotential (n := n) 0 M) v

def firstXH (π : K) (hd : Mono D) (e M : ℕ) (z : K) (v : XBody n e D) : XBody n e D :=
  xEuler π e M v + π • freeX hd e (freeH n M z) v

lemma firstTime_embed (π : K) (hd : Mono D) (M : ℕ) (v : XBody n P.natDegree D) :
    firstTime π P he hd M (embed v) =
      standardDT P he hd (embed v) + embed (firstTimeExtra π hd P.natDegree M v) := by
  rw [firstTime,firstTimeExtra,xEmbed_twist,freeStd_embed,embed_add,embed_const,add_assoc]

lemma firstH_embed (π : K) (hd : Mono D) (M : ℕ) (z : K) (v : XBody n e D) :
    firstH π hd M z (embed v) = embed (firstXH π hd e M z v) := by
  rw [firstH,firstXH,xEmbed_euler,freeStd_embed,embed_add,embed_const]

lemma reduced_firstTime (u : Complement (E i) (embedChain _ P.natDegree D))
    (hx : ExactX (lineDeg (total (I := ChainBlock n))) P he hd)
    (hF : ∀ x, toStd _ D (E i x).val = standardDX P he hd (toStd _ D x.val))
    (ht : ∀ x, toStd _ D (E t x).val = firstTime π P he hd M (toStd _ D x.val))
    {S : Polynomial K} {A : Fin (P.natDegree-1) → BiPoly} (hp : TProjection P he S A)
    (v : oc (bodyDeg n P.natDegree D)) :
    plainPoly hd S (reducedOp E u t v).val =
      plainPoly hd S (plainT hd v.val + firstTimeExtra π hd P.natDegree M v.val) +
        xMatrix hd P.natDegree A v.val := by
  obtain ⟨f,hf,hft⟩ := chainDecompose u hF t v
  rw [ht] at hft
  exact hp hx _ _ _ f v.property hf (hft.trans (firstTime_embed π hd M v.val))

lemma reduced_firstH (u : Complement (E i) (embedChain _ P.natDegree D))
    (ht : ∀ x, toStd _ D (E t x).val = firstH π hd M z (toStd _ D x.val))
    (v : oc (bodyDeg n P.natDegree D)) :
    (reducedOp E u t v).val = firstXH π hd P.natDegree M z v.val :=
  chainReplace (G := P) u v ((ht _).trans (firstH_embed π hd M z v.val))

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {n : ℕ}

def fNext (j : ChainBlock n) (i : Index (ChainBlock n)) : Option (Index (ChainBlock n)) :=
  if j.2 ∈ sixMask then some i else some (i + coord j)

def fCoeff (j : ChainBlock n) (i : Index (ChainBlock n)) : K :=
  if j.2 ∈ sixMask then (i j:K)+1/2 else ((i j+1:ℕ):K)

lemma fNext_le (u : ChainBlock n) (i j : Index (ChainBlock n)) (h : fNext u i = some j) :
    total i ≤ total j + 0 := by
  rw [fNext] at h
  split at h
  · rw [Option.some.inj h,add_zero]
  · obtain rfl := Option.some.inj h
    exact Finset.sum_le_sum (fun k _ => Nat.le_add_right _ _)

lemma fCoeff_norm (u : ChainBlock n) (i : Index (ChainBlock n)) : ‖fCoeff u i‖ ≤ 1 := by
  rw [fCoeff]
  split
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (IsUltrametricDist.norm_natCast_le_one K _) ?_)
    have ht : ‖(2:K)‖ = 1 := by
      rw [← Nat.cast_ofNat (n:=2),norm_nat_three]
      exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
    rw [norm_div,norm_one,ht,div_one]
  exact IsUltrametricDist.norm_natCast_le_one K _

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c M : ℕ}
    {a : J → K} {W : J → Index (FSlot n)} {z : K}

theorem fView_tail (he : phaseForm a W = firstPhase b Δ n M z)
    (j : ChainBlock n) (x : chainSource n) :
    fView (fRest n a W (fIndex j) x) =
      rowMove (fNext j) (fCoeff j) 0 (fView x) +
      dworkGamma 3 • freeSrc (fPotential (fullSixForm b Δ) j M) (fView x) := by
  have hr : first n (some (fCoord j)) ∉ ({none} : Finset _) := by
    rw [first_fCoord]
    simp [fIndex,blockLoc]
  have ht : first n (some (fCoord j)) ∈ chainPlusMask (n+1) ↔ j.2 ∈ sixMask := by
    rw [first_fCoord]
    simp [fIndex,blockLoc,chainPlusMask,chainBodyMask]
  have heq : fRest n a W (fIndex j) =
      Koszul.direction (trimMask (first n) (chainPlusMask (n+1))) (trimMask (first n) {none}) a
        (fun j => trimIndex (first n) (W j)) (fCoord j) :=
    trim_rest (first n) (chainPlusMask (n+1)) {none} a W (fCoord j)
  rw [heq]
  funext u
  have hs := freeSrc_test _ (fPotential_free (fullSixForm b Δ) j M) x.val u
  by_cases hl : j.2 ∈ sixMask
  · have hh := trimmed_log (first n) (chainPlusMask (n+1)) {none} a W (fCoord j)
      (.inr (ht.mpr hl)) x.val (auxIdx u)
    have hm := (masks_trim _ _ _).mpr (ht.mpr hl)
    rw [first_fCoord,he,fBaseP_deriv,fCoord_index,show half 3 _ (fCoord j) = 1/2 by simp [half,hm]] at hh
    rw [fPotential,ite_eq_left hl] at hs
    rw [hs] at hh
    simp only [Pi.add_apply,rowMove,fNext,fCoeff,fPotential,ite_eq_left hl,Option.elim_some,
      Nat.not_lt_zero,ite_false,Nat.sub_zero]
    exact hh
  have hh := trimmed_shifted (first n) (chainPlusMask (n+1)) {none} a W (fCoord j)
    (mt ht.mp hl) hr x.val (auxIdx u)
  rw [first_fCoord,he,fBaseP_deriv,fCoord_index,fCoord_add] at hh
  rw [fPotential,ite_eq_right hl] at hs
  rw [hs] at hh
  simp only [Pi.add_apply,rowMove,fNext,fCoeff,fPotential,ite_eq_right hl,Option.elim_some,
    Nat.not_lt_zero,ite_false,Nat.sub_zero]
  exact hh

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c n M : ℕ}
    {a : J → K} {W : J → Index (FSlot n)} {z : K}

def extStd (π : K) {D : Polynomial K} (hd : Mono D) (M : ℕ)
    (P : MvPolynomial (Fin 6) K) (j : ChainBlock n) {e : ℕ} (q : StdBody n e D) :=
  stdMove (fNext j) (fCoeff j) 0 q + π • freeStd hd (fPotential P j M) q

def extX (π : K) {D : Polynomial K} (hd : Mono D) (e M : ℕ)
    (P : MvPolynomial (Fin 6) K) (j : ChainBlock n) (v : XBody n e D) :=
  xMove e (fNext j) (fCoeff j) 0 v + π • freeX hd e (fPotential P j M) v

lemma extStd_embed (π : K) {D : Polynomial K} (hd : Mono D) (e M : ℕ)
    (P : MvPolynomial (Fin 6) K) (j : ChainBlock n) (v : XBody n e D) :
    extStd π hd M P j (embed v) = embed (extX π hd e M P j v) := by
  rw [extStd,extX,embed_move,freeStd_embed,embed_add,embed_const]

theorem Good.fProj_tail (h : Good (liftUni ∘ b) (liftUni Δ) c)
    (he : phaseForm a W = firstPhase b Δ n M z) (j : ChainBlock n) (x : chainSource n) :
    toStd _ (liftUni Δ) (h.chainMap n M (fRest n a W (fIndex j) x)).val =
      extStd (dworkGamma 3) h.main M (fullSixForm b Δ) j
        (toStd _ (liftUni Δ) (h.chainMap n M x).val) := by
  have hx := fView_oc h.weight x
  let P := biRoots (liftUni ∘ b)
  let D := liftUni Δ
  let π := dworkGamma 3
  have hu := hx.rowMove (fNext j) (fCoeff j) 0 0 (fCoeff_norm j) (fNext_le j)
  have hq : OC (fDeg n c) (π • freeSrc (fPotential (fullSixForm b Δ) j M) (fView x)) :=
    (freeSrc_oc hx _).const _
  change projectChain π P D M (fView (fRest n a W (fIndex j) x)) = _
  rw [fView_tail he,projectChain_add h.weight h.deg (Connection.roots_monic _) h.bound h.main
    gamma_norm_three hu hq M,projectChain_smul,freeSrc_proj h.weight h.deg (Connection.roots_monic _)
    h.bound h.main gamma_norm_three hx,projectChain_move,extStd]
  rfl

lemma first_mem_t (n : ℕ) : blockLoc 0 0 ∈ rest (first n) := by
  simp [rest,afterV,afterY,afterZ,first_loc,blockLoc]

lemma first_mem_h (n : ℕ) : none ∈ rest (first n) := by
  simp [rest,afterV,afterY,afterZ,first_loc,blockLoc]

lemma first_mem_tail (j : ChainBlock n) : fIndex j ∈ rest (first n) := by
  simp [rest,afterV,afterY,afterZ,first_loc,fIndex,blockLoc]

end
end FullMoment.Forms.Slots

namespace FullMoment.Forms.Slots
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {J ι : Type} [Fintype J] [Fintype ι] {b : ι → Poly} {Δ : Poly} {c n M : ℕ}
    {a : J → K} {W : J → Index (FSlot n)} {z : K}

abbrev fRoots (b : ι → Poly) := biRoots (liftUni ∘ b)
abbrev fRank (b : ι → Poly) := (fRoots b).natDegree
abbrev fSpace (n : ℕ) (b : ι → Poly) (Δ : Poly) :=
  ↥(oc (bodyDeg n (fRank b) (liftUni Δ)))

structure FirstActions (b : ι → Poly) (Δ : Poly) (hd : Mono (liftUni Δ)) (M : ℕ) (z : K)
    (S : Polynomial K) (A : Fin (fRank b-1) → BiPoly)
    (E : FSlot n → Module.End K (fSpace n b Δ)) : Prop where
  time : ∀ v, plainPoly hd S (E (blockLoc 0 0) v).val =
    plainPoly hd S (plainT hd v.val + firstTimeExtra (dworkGamma 3) hd (fRank b) M v.val) +
      xMatrix hd (fRank b) A v.val
  euler : ∀ v, (E none v).val = firstXH (dworkGamma 3) hd (fRank b) M z v.val
  tail : ∀ j : ChainBlock n, ∀ v, (E (fIndex j) v).val =
    extX (dworkGamma 3) hd (fRank b) M (fullSixForm b Δ) j v.val

theorem Good.firstActions (h : Good (liftUni ∘ b) (liftUni Δ) c)
    (e : Order (FSlot n)) (hM : 0 < M)
    (he : phaseForm a W = firstPhase b Δ n M z)
    (hx : ExactX (lineDeg (total (I := ChainBlock n))) (fRoots b) h.deg h.main)
    {S : Polynomial K} {A : Fin (fRank b-1) → BiPoly}
    (hp : TProjection (fRoots b) h.deg S A) :
    ∃ F : FSlot n → Module.End K (fSpace n b Δ),
      Reduces univ (direction (chainPlusMask (n+1)) {none} a W)
        (afterFirstX n) F 5 ∧ FirstActions b Δ h.main M z S A F := by
  obtain ⟨E,u,hE,hfx,hact⟩ := h.firstBlock_X e hM he hx
  have ht (x : chainSpace n b Δ) :
      toStd _ (liftUni Δ) (E (blockLoc 0 0) x).val =
      firstTime (dworkGamma 3) (fRoots b) h.deg h.main M (toStd _ (liftUni Δ) x.val) := by
    obtain ⟨y,rfl⟩ := h.chainMap_surj n M x
    rw [hact _ (first_mem_t n)]
    exact h.fProj_dt he y
  have hh (x : chainSpace n b Δ) :
      toStd _ (liftUni Δ) (E none x).val =
      firstH (dworkGamma 3) h.main M z (toStd _ (liftUni Δ) x.val) := by
    obtain ⟨y,rfl⟩ := h.chainMap_surj n M x
    rw [hact _ (first_mem_h n)]
    exact h.fProj_h he y
  have hr (j : ChainBlock n) (x : chainSpace n b Δ) :
      toStd _ (liftUni Δ) (E (fIndex j) x).val =
      extStd (dworkGamma 3) h.main M (fullSixForm b Δ) j (toStd _ (liftUni Δ) x.val) := by
    obtain ⟨y,rfl⟩ := h.chainMap_surj n M x
    rw [hact _ (first_mem_tail j)]
    exact h.fProj_tail he j y
  refine ⟨_,hE,⟨reduced_firstTime u hx hfx ht hp,reduced_firstH (P := fRoots b) u hh,?_⟩⟩
  intro j v
  exact chainReplace (G := fRoots b) u v ((hr j _).trans
    (extStd_embed (dworkGamma 3) h.main (fRank b) M (fullSixForm b Δ) j v.val))

end
end FullMoment.Forms.Slots
