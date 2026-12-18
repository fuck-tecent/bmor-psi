import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.BaseRank

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open FullMoment.Connection
variable (hd : Mono D)

def xPrev (e M : ℕ) (v : XCore (I × ℕ) e D → K) : XCore (I × ℕ) e D → K :=
  fun z => if z.1.1.1.2 = 0 then 0 else
    v ((((z.1.1.1.1,z.1.1.1.2-1),z.1.1.2),z.1.2),z.2+M)

def xTwist (π : K) (hd : Mono D) (e M : ℕ) (v : XCore (I × ℕ) e D → K) :
    XCore (I × ℕ) e D → K :=
  (π * (-(M:K))) • plainUnshift D (plainPoly hd (derivative D) (xPrev e M v))

def xEuler (π : K) (e M : ℕ) (v : XCore (I × ℕ) e D → K) : XCore (I × ℕ) e D → K :=
  (fun z => (z.1.1.1.2:K) * v z) + π • xPrev e M v

lemma xEmbed_prev (M : ℕ) (v : XCore (I × ℕ) e D → K) :
    stdHPrev M (embed (e := e) v) = embed (xPrev e M v) := by
  funext z
  by_cases h : z.1.1.1.1.2 = 0 <;> simp [stdHPrev,embed,xPrev,h]

lemma xEmbed_unshift (v : XCore I e D → K) :
    plainUnshift D (embed (e := e) v) = embed (plainUnshift D v) := rfl

lemma xEmbed_twist (π : K) (M : ℕ) (v : XCore (I × ℕ) G.natDegree D → K) :
    standardHDT π G he hd M (embed v) =
      standardDT G he hd (embed v) + embed (xTwist π hd G.natDegree M v) := by
  rw [standardHDT_eq,xEmbed_prev,xEmbed_poly,xEmbed_unshift,xTwist,embed_const]

lemma xEmbed_euler (π : K) (M : ℕ) (v : XCore (I × ℕ) e D → K) :
    standardHDH π M (embed (e := e) v) = embed (xEuler π e M v) := by
  rw [standardHDH,xEmbed_prev,xEuler,embed_add,embed_const]
  congr 1
  funext z
  simp only [stdHEuler,embed]
  split <;> simp

lemma embed_sub (v w : XCore I e D → K) :
    embed (e := e) (v-w) = embed v - embed w := by
  funext z
  simp only [embed,Pi.sub_apply]
  split <;> simp

def xMatrix (hd : Mono D) (e : ℕ) (u : Fin (e-1) → BiPoly) (v : XCore I e D → K) :
    XCore I e D → K := ∑ j, rowAct hd e (u j) (xRow e j v)

namespace XRegular
variable (h : XRegular he c)
include h

lemma compare (hx : ExactX d G he hd)
    {f g : StdCore I G.natDegree D → K} {v w : XCore I G.natDegree D → K}
    (hf : OC (stdDeg d G.natDegree D) f) (hg : OC (stdDeg d G.natDegree D) g)
    (ht : standardDX G he hd f + embed v = standardDX G he hd g + embed w) : v = w := by
  have hyr : standardDX G he hd (f-g) + embed (v-w) = 0 := by
    have hs : standardDX G he hd (f-g) = standardDX G he hd f - standardDX G he hd g :=
      map_sub (stdDXMap I he hd h.good) _ _
    rw [hs,embed_sub,sub_add_sub_comm,ht,sub_self]
  have hy : OC (stdDeg d G.natDegree D) (f-g) := hf.sub hg
  have hz : OC (xDeg d G.natDegree D) (v-w) := by
    apply xEmbed_oc
    rw [eq_neg_of_add_eq_zero_right hyr]
    exact (hy.standardDX he hd h.good).neg
  exact sub_eq_zero.mp (hx.zero _ _ hy hz hyr).2

lemma projected (hx : ExactX d G he hd) (hg : 1 < G.natDegree)
    {S : Polynomial K} (hs : Separator G S) :
    ∃ u : Fin (G.natDegree-1) → BiPoly, ∀ (v a w : XCore I G.natDegree D → K)
      (f : StdCore I G.natDegree D → K),
      OC (xDeg d G.natDegree D) v → OC (stdDeg d G.natDegree D) f →
      standardDX G he hd f + embed w = standardDT G he hd (embed v) + embed a →
      plainPoly hd S w = plainPoly hd S (plainT hd v + a) + xMatrix hd G.natDegree u v := by
  choose q u hq hu hr using reduce_dt h.monic hg hs
  refine ⟨u,fun v a w f hv hf heq => ?_⟩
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

end XRegular

end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open FullMoment.Connection FullMoment.Forms.Koszul
variable {J : Type} {hd : Mono D} {i t : J}

lemma ExactX.decompose (hx : ExactX d G he hd)
    {E : J → Module.End K (oc (stdDeg d G.natDegree D))}
    (hF : ∀ x, (E i x).val = standardDX G he hd x.val) (t : J)
    (v : oc (xDeg d G.natDegree D)) :
    ∃ f, OC (stdDeg d G.natDegree D) f ∧
      standardDX G he hd f + embed (reducedOp E (hx.complement hF) t v).val =
        (E t (embedMap d G.natDegree D v)).val := by
  let w := E t (embedMap d G.natDegree D v)
  obtain ⟨y,z,hy⟩ := (hx.complement hF).onto w
  have hw : reducedOp E (hx.complement hF) t v = z := by
    change (hx.complement hF).push w = z
    rw [← hy,(hx.complement hF).push_eq]
  refine ⟨y.val,y.property,?_⟩
  rw [hw,← hF]
  exact congrArg Subtype.val hy

lemma ExactX.replace (hx : ExactX d G he hd)
    {E : J → Module.End K (oc (stdDeg d G.natDegree D))}
    (hF : ∀ x, (E i x).val = standardDX G he hd x.val)
    (v : oc (xDeg d G.natDegree D)) {w : XCore I G.natDegree D → K}
    (ht : (E t (embedMap d G.natDegree D v)).val = embed w) :
    (reducedOp E (hx.complement hF) t v).val = w := by
  have hw : OC (xDeg d G.natDegree D) w := by
    apply xEmbed_oc
    rw [← ht]
    exact (E t (embedMap d G.natDegree D v)).property
  let w' : oc (xDeg d G.natDegree D) := ⟨w,hw⟩
  have hz : E t (embedMap d G.natDegree D v) = embedMap d G.natDegree D w' := Subtype.ext ht
  change ((hx.complement hF).push (E t (embedMap d G.natDegree D v))).val = w
  rw [hz,(hx.complement hF).retract]

lemma ExactX.euler (hx : ExactX (lineDeg d) G he hd)
    {E : J → Module.End K (oc (stdDeg (lineDeg d) G.natDegree D))}
    (hF : ∀ x, (E i x).val = standardDX G he hd x.val)
    {π : K} {M : ℕ} (ht : ∀ x, (E t x).val = standardHDH π M x.val)
    (v : oc (xDeg (lineDeg d) G.natDegree D)) :
    (reducedOp E (hx.complement hF) t v).val = xEuler π G.natDegree M v.val :=
  hx.replace hF v ((ht _).trans (xEmbed_euler π M v.val))

lemma XRegular.t_connection (h : XRegular he c) (hx : ExactX (lineDeg d) G he hd)
    (hg : 1 < G.natDegree) {S : Polynomial K} (hs : Separator G S)
    {E : J → Module.End K (oc (stdDeg (lineDeg d) G.natDegree D))}
    (hF : ∀ x, (E i x).val = standardDX G he hd x.val)
    {π : K} {M : ℕ} (ht : ∀ x, (E t x).val = standardHDT π G he hd M x.val) :
    ∃ u : Fin (G.natDegree-1) → BiPoly, ∀ v : oc (xDeg (lineDeg d) G.natDegree D),
      plainPoly hd S (reducedOp E (hx.complement hF) t v).val =
        plainPoly hd S (plainT hd v.val + xTwist π hd G.natDegree M v.val) +
        xMatrix hd G.natDegree u v.val := by
  obtain ⟨u,hu⟩ := h.projected hd hx hg hs
  refine ⟨u,fun v => ?_⟩
  obtain ⟨f,hf,hft⟩ := hx.decompose hF t v
  rw [ht] at hft
  exact hu _ _ _ f v.property hf (hft.trans (xEmbed_twist hd π M v.val))


end
end FullMoment.Affine

namespace FullMoment.Affine
open Dwork Polynomial Finset FullMoment.Forms
open scoped Classical
noncomputable section
variable {I : Type} {d : I → ℕ} {D : Polynomial K} {c e : ℕ} {G : BiPoly} {he : 0 < G.natDegree}

open FullMoment.Connection FullMoment.Forms.Koszul

lemma XRegular.uniform (h : XRegular he c) (hg : 1 < G.natDegree)
    {S : Polynomial K} (hs : Separator G S) :
    ∃ u : Fin (G.natDegree-1) → BiPoly, ∀ {I J : Type} {d : I → ℕ} {D : Polynomial K}
      {hd : Mono D} (hx : ExactX (lineDeg d) G he hd)
      {E : J → Module.End K (oc (stdDeg (lineDeg d) G.natDegree D))} {i t : J}
      (hF : ∀ x, (E i x).val = standardDX G he hd x.val)
      {π : K} {M : ℕ}, (∀ x, (E t x).val = standardHDT π G he hd M x.val) →
      ∀ v : oc (xDeg (lineDeg d) G.natDegree D),
        plainPoly hd S (reducedOp E (hx.complement hF) t v).val =
          plainPoly hd S (plainT hd v.val + xTwist π hd G.natDegree M v.val) +
          xMatrix hd G.natDegree u v.val := by
  choose q u hq hu hr using reduce_dt h.monic hg hs
  refine ⟨u,?_⟩
  intro I J d D hd hx E i t hF π M ht v
  obtain ⟨f,hf,hft⟩ := hx.decompose hF t v
  rw [ht] at hft
  let g := ∑ j, xSeries hd G.natDegree 0 (q j) (xRow G.natDegree j v.val)
  have hv : OC (xDeg (lineDeg d) G.natDegree D) v.val := v.property
  have hg' : OC (stdDeg (lineDeg d) G.natDegree D) g :=
    (Koszul.oc (stdDeg (lineDeg d) G.natDegree D)).sum_mem fun j _ =>
      h.series_oc hd (xRow_oc hv j) (hq j) 0
  apply h.compare hd hx (xPlain_oc hd S hf) hg'
  have hz := congrArg (plainPoly hd S) (hft.trans (xEmbed_twist hd π M v.val))
  rw [xPlain_add,xPlain_add,h.dx_poly hd hf,xEmbed_poly,xEmbed_poly,
    h.residual hd S hv q u hq hu hr] at hz
  rw [hz,xPlain_add,xMatrix,embed_add,embed_add,embed_add]
  unfold g
  abel


end
end FullMoment.Affine
