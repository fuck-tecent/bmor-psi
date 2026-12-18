import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.StackBlock


namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

abbrev Inputs (I : Type) := Src (Aux (I × ℕ)) → K
abbrev Outputs (I : Type) (G : BiPoly) (D : Polynomial K) := XCore (I × ℕ) G.natDegree D → K
abbrev DX0 (G : BiPoly) (f : Inputs I) :=
  horizSrc Gamma (Polynomial.derivative G) sX Prod.snd f
abbrev DT0 (G : BiPoly) (D : Polynomial K) (f : Inputs I) :=
  horizSrc Gamma (dt G) sT Prod.fst f + timeExtra (Polynomial.derivative D) f

structure Transfer (d : I → ℕ) (h : Data c G D) (M : ℕ)
    (P : Inputs I → Inputs I) (Q : Outputs I G D → Outputs I G D) : Prop where
  oc : ∀ {f : Inputs I}, OC (SrcWt d c) f → OC (SrcWt d c) (P f)
  proj : ∀ {f : Inputs I} {v : Outputs I G D}, OC (SrcWt d c) f →
    projectChain Gamma G D M f = embed v → projectChain Gamma G D M (P f) = embed (Q v)

variable {h : Data c G D}
    {P R : Inputs I → Inputs I} {Q T : Outputs I G D → Outputs I G D}

lemma Transfer.id : Transfer d h M id id := ⟨fun hf => hf,fun _ e => e⟩

lemma Transfer.comp (hp : Transfer d h M P Q) (hr : Transfer d h M R T) :
    Transfer d h M (P ∘ R) (Q ∘ T) :=
  ⟨fun hf => hp.oc (hr.oc hf),fun hf e => hp.proj (hr.oc hf) (hr.proj hf e)⟩

lemma Transfer.smul (hp : Transfer d h M P Q) (a : K) :
    Transfer d h M (a • P) (a • Q) := by
  refine ⟨fun hf => (hp.oc hf).const a,?_⟩
  intro f v hf e
  rw [Pi.smul_apply,Pi.smul_apply,projectChain_smul,hp.proj hf e,embed_const]

lemma Transfer.add (hp : Transfer d h M P Q) (hr : Transfer d h M R T) :
    Transfer d h M (P+R) (Q+T) := by
  refine ⟨fun hf => (hp.oc hf).add (hr.oc hf),?_⟩
  intro f v hf e
  rw [Pi.add_apply,Pi.add_apply,
    projectChain_add h.hc h.he h.hp h.hG h.hd gamma_norm_three (hp.oc hf) (hr.oc hf),
    hp.proj hf e,hr.proj hf e,embed_add]

lemma Transfer.zero : Transfer d h M 0 0 := by
  simpa using (Transfer.id (d := d) (h := h) (M := M)).smul 0

lemma Transfer.sum {L : Type} (s : Finset L) {p : L → Inputs I → Inputs I}
    {q : L → Outputs I G D → Outputs I G D} (hs : ∀ i ∈ s, Transfer d h M (p i) (q i)) :
    Transfer d h M (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Transfer.zero
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (hs a (mem_insert_self a s)).add (ih fun i hi => hs i (mem_insert_of_mem hi))

lemma Transfer.move (op : I → Option I) (a : I → K) (m k : ℕ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hb : ∀ i j, op i = some j → d i ≤ d j + k) :
    Transfer d h M (rowMove op a m) (xMove G.natDegree op a m) := by
  refine ⟨fun hf => hf.rowMove op a m k ha hb,?_⟩
  intro f v hf e
  rw [projectChain_move,e,embed_move]

lemma Transfer.poly (A : Polynomial K) :
    Transfer d h M (baseMul A) (plainPoly h.hd A) := by
  refine ⟨fun hf => hf.baseMul A,?_⟩
  intro f v hf e
  rw [projectChain_poly h.hc h.he h.hp h.hG h.hd gamma_norm_three hf,e,xEmbed_poly]

lemma Transfer.euler :
    Transfer d h M (preChainH Gamma M) (xEuler Gamma G.natDegree M) := by
  refine ⟨fun hf => hf.preEulerH.add ((hf.preHW M).const Gamma),?_⟩
  intro f v hf e
  rw [projectChain_h h.hc h.he h.hp h.hG h.hd gamma_norm_three hf,e,xEmbed_euler]

variable {q : Chart V d c} {r : Positions A} {E : J → Module.End K (RowTag d G D)}
    {u : Complement (E r.x) (embedChain d G.natDegree D)}

omit [Fintype J] in
lemma Intertwine.act (hi : Intertwine h q r F M E) (hj : j ∈ r.middle)
    (hp : Transfer d h M P Q) (he : ∀ f, (strip q F j f).val = P f.val)
    (v : RowOut d G D) : (reducedOp E u j v).val = Q v.val := by
  apply chainReplace (G := G) u v
  obtain ⟨f,hf⟩ := h.midMap_surj d M (embedChain d G.natDegree D v)
  rw [← hf,hi j hj]
  have hf' : projectChain Gamma G D M f.val = embed v.val :=
    congrArg (fun w : RowTag d G D => toStd G.natDegree D w.val) hf
  change projectChain Gamma G D M (strip q F j f).val = _
  rw [he]
  exact hp.proj f.property hf'

omit [Fintype J] in
lemma Intertwine.time (hi : Intertwine h q r F M E) (hj : j ∈ r.middle)
    (hx : ExactX (lineDeg d) G h.he h.hd) (hdx : DX h E r.x)
    (hp : Transfer d h M P Q) (he : ∀ f, (strip q F j f).val = DT0 G D f.val + P f.val)
    {S : Polynomial K} {B : Fin (G.natDegree-1) → BiPoly} (hB : TProjection G h.he S B)
    (v : RowOut d G D) :
    plainPoly h.hd S (reducedOp E u j v).val =
      plainPoly h.hd S (plainT h.hd v.val + (xTwist Gamma h.hd G.natDegree M v.val + Q v.val)) +
        xMatrix h.hd G.natDegree B v.val := by
  obtain ⟨w,hw,hwe⟩ := chainDecompose u hdx j v
  refine hB hx _ _ _ _ v.property hw (hwe.trans ?_)
  obtain ⟨f,hf⟩ := h.midMap_surj d M (embedChain d G.natDegree D v)
  have hf' : projectChain Gamma G D M f.val = embed v.val :=
    congrArg (fun w : RowTag d G D => toStd G.natDegree D w.val) hf
  rw [← hf,hi j hj]
  have ht : OC (SrcWt d c) (DT0 G D f.val) :=
    (f.property.horizSrc _ _ _ _).add (((f.property.baseMul _).wPrev.vPrev).const _)
  change projectChain Gamma G D M (strip q F j f).val = _
  rw [he,projectChain_add h.hc h.he h.hp h.hG h.hd gamma_norm_three ht (hp.oc f.property),
    hp.proj f.property hf',embed_add,← add_assoc,← xEmbed_twist,← hf']
  change chainStandard Gamma D M (firstProj Gamma G (DT0 G D f.val)) + _ = _
  rw [DT0,firstProj_dt h.hc h.he h.hp h.hG f.property,
    chainStandard_firstDT h.hc h.he h.hp h.hG h.hd gamma_norm_three M
      (f.property.firstProj h.hc h.he h.hp h.hG gamma_norm_three)]
  rfl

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

variable {h : Data c G D}
    {P R : Inputs I → Inputs I} {Q T : Outputs I G D → Outputs I G D}

structure Outer (d : I → ℕ) (h : Data c G D) (M : ℕ)
    (P : Inputs I → Inputs I) (Q : Outputs I G D → Outputs I G D) : Prop extends
    Transfer d h M P Q where
  preserve_add : ∀ f g, P (f+g) = P f + P g
  dx : ∀ f, P (DX0 G f) = DX0 G (P f)
  link : ∀ {f g : Inputs I}, OC (SrcWt d c) f → OC (SrcWt d c) g →
    projectChain Gamma G D M f = projectChain Gamma G D M g →
      projectChain Gamma G D M (P f) = projectChain Gamma G D M (P g)

lemma dx_add (G : BiPoly) (f g : Inputs I) : DX0 G (f+g) = DX0 G f + DX0 G g := by
  have hv : byV (f+g) = byV f + byV g := by funext z; simp [byV]; split <;> simp
  have hs : stepSrc sX Prod.snd (f+g) = stepSrc sX Prod.snd f + stepSrc sX Prod.snd g := by
    funext z; simp [stepSrc,stepDer,mul_add]
  simp only [DX0,horizSrc,hs,hv,smul_add,biMul_plus]
  abel

lemma dx_const (G : BiPoly) (a : K) (f : Inputs I) : DX0 G (a • f) = a • DX0 G f := by
  have hv : byV (a • f) = a • byV f := by funext z; simp [byV]
  have hs : stepSrc sX Prod.snd (a • f) = a • stepSrc sX Prod.snd f := by
    funext z; simp [stepSrc,stepDer,mul_left_comm]
  rw [DX0,DX0,horizSrc,horizSrc,hv,hs,smul_comm Gamma a,biMul_const,smul_add]

lemma Outer.id : Outer d h M id id :=
  ⟨Transfer.id,fun _ _ => rfl,fun _ => rfl,fun _ _ e => e⟩

lemma Outer.comp (hp : Outer d h M P Q) (hr : Outer d h M R T) :
    Outer d h M (P ∘ R) (Q ∘ T) := by
  refine ⟨hp.toTransfer.comp hr.toTransfer,?_,?_,?_⟩
  · intro f g; simp only [Function.comp_apply,hr.preserve_add,hp.preserve_add]
  · intro f; simp only [Function.comp_apply,hr.dx,hp.dx]
  · exact fun hf hg e => hp.link (hr.oc hf) (hr.oc hg) (hr.link hf hg e)

lemma Outer.smul (hp : Outer d h M P Q) (a : K) : Outer d h M (a • P) (a • Q) := by
  refine ⟨hp.toTransfer.smul a,?_,?_,?_⟩
  · intro f g; simp only [Pi.smul_apply,hp.preserve_add,smul_add]
  · intro f; simp only [Pi.smul_apply,hp.dx,dx_const]
  · intro f g hf hg e
    simp only [Pi.smul_apply,projectChain_smul,hp.link hf hg e]

lemma Outer.add (hp : Outer d h M P Q) (hr : Outer d h M R T) :
    Outer d h M (P+R) (Q+T) := by
  refine ⟨hp.toTransfer.add hr.toTransfer,?_,?_,?_⟩
  · intro f g; simp only [Pi.add_apply,hp.preserve_add,hr.preserve_add]; abel
  · intro f; simp only [Pi.add_apply,hp.dx,hr.dx,dx_add]
  · intro f g hf hg e
    simp only [Pi.add_apply,
      projectChain_add h.hc h.he h.hp h.hG h.hd gamma_norm_three (hp.oc hf) (hr.oc hf),
      projectChain_add h.hc h.he h.hp h.hG h.hd gamma_norm_three (hp.oc hg) (hr.oc hg),
      hp.link hf hg e,hr.link hf hg e]

lemma Outer.zero : Outer d h M 0 0 := by
  simpa using (Outer.id (d := d) (h := h) (M := M)).smul 0

lemma Outer.sum {L : Type} (s : Finset L) {p : L → Inputs I → Inputs I}
    {q : L → Outputs I G D → Outputs I G D} (hs : ∀ i ∈ s, Outer d h M (p i) (q i)) :
    Outer d h M (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Outer.zero
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (hs a (mem_insert_self a s)).add (ih fun i hi => hs i (mem_insert_of_mem hi))

lemma Outer.move (op : I → Option I) (a : I → K) (m k : ℕ) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hb : ∀ i j, op i = some j → d i ≤ d j + k) :
    Outer d h M (rowMove op a m) (xMove G.natDegree op a m) := by
  refine ⟨Transfer.move op a m k ha hb,?_,?_,?_⟩
  · intro f g
    funext z
    cases he : op z.1.1.1.1.1 <;> simp [rowMove,he,mul_add]
    split <;> simp
  · intro f
    funext z
    obtain ⟨⟨⟨⟨⟨i,n⟩,v⟩,w⟩,y⟩,t,x⟩ := z
    cases he : op i with
    | none => simp [DX0,horizSrc,rowMove,he,stepSrc,stepDer,biMul,mulBy,byV]
    | some j =>
      by_cases hn : n < m
      · simp [DX0,horizSrc,rowMove,he,hn,stepSrc,stepDer,biMul,mulBy,byV]
      by_cases hy : y = 0
      · simp [DX0,horizSrc,rowMove,he,hn,stepSrc,stepDer,biMul,mulBy,byV,hy,mul_left_comm]
      simp only [DX0,horizSrc,rowMove,he,Option.elim_some,ite_eq_right hn,stepSrc,stepDer,
        biMul,mulBy,byV,ite_eq_right hy,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
      congr 1
      · exact mul_left_comm _ _ _
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · intro f g hf hg e
    rw [projectChain_move,e,projectChain_move]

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

variable {h : Data c G D}
    {P R : Inputs I → Inputs I} {Q T : Outputs I G D → Outputs I G D}
    {q : Chart V d c} {r : Positions A} {E : J → Module.End K (RowTag d G D)}
    {u : Complement (E r.x) (embedChain d G.natDegree D)}

def Transfer.toRaw (hp : Transfer d h M P Q) (f : Raw d c) : Raw d c :=
  ⟨P f.val,hp.oc f.property⟩

lemma Transfer.embed_map (hp : Transfer d h M P Q) {f : Raw d c} {v : RowOut d G D}
    (hf : h.midMap d M f = embedChain d G.natDegree D v) :
    ∃ w : RowOut d G D, h.midMap d M (hp.toRaw f) = embedChain d G.natDegree D w ∧
      w.val = Q v.val := by
  have he : projectChain Gamma G D M f.val = embed v.val :=
    congrArg (fun x : RowTag d G D => toStd G.natDegree D x.val) hf
  have ht := hp.proj f.property he
  have hoc : OC (stdDeg (lineDeg d) G.natDegree D) (projectChain Gamma G D M (P f.val)) :=
    (h.midMap d M (hp.toRaw f)).property.toStd
  rw [ht] at hoc
  exact ⟨⟨_,xEmbed_oc hoc⟩,Subtype.ext (toStd_inj ht),rfl⟩

lemma Outer.link_map (hp : Outer d h M P Q) {f g : Raw d c}
    (hf : h.midMap d M f = h.midMap d M g) :
    h.midMap d M (hp.toRaw f) = h.midMap d M (hp.toRaw g) :=
  Subtype.ext (toStd_inj (hp.link f.property g.property
    (congrArg (fun x : RowTag d G D => toStd G.natDegree D x.val) hf)))

omit [Fintype J] in
lemma Outer.push (hp : Outer d h M P Q) (hi : Intertwine h q r F M E)
    (hs : Input q r F G D M) (u : Complement (E r.x) (embedChain d G.natDegree D))
    (f : Raw d c) :
    (u.push (h.midMap d M (hp.toRaw f))).val = Q (u.push (h.midMap d M f)).val := by
  obtain ⟨x,v,hx⟩ := u.onto (h.midMap d M f)
  obtain ⟨a,rfl⟩ := h.midMap_surj d M x
  obtain ⟨b,hb⟩ := h.midMap_surj d M (embedChain d G.natDegree D v)
  obtain ⟨w,hw,hwv⟩ := hp.embed_map hb
  have he : h.midMap d M (strip q F r.x a + b) = h.midMap d M f := by
    rw [map_add,← hi r.x r.hx,hb,hx]
  have ha : hp.toRaw (strip q F r.x a + b) =
      strip q F r.x (hp.toRaw a) + hp.toRaw b := by
    apply Subtype.ext
    change P ((strip q F r.x a).val + b.val) = (strip q F r.x (hp.toRaw a)).val + P b.val
    rw [hp.preserve_add,hs.x,hs.x]
    exact congrArg (· + P b.val) (hp.dx a.val)
  have hh := hp.link_map he
  rw [ha,map_add,← hi r.x r.hx,hw] at hh
  rw [← hh,u.push_eq,← hx,u.push_eq,hwv]

omit [Fintype J] in
lemma Intertwine.cross (hi : Intertwine h q r F M E) (hj : j ∈ r.middle)
    (hs : Input q r F G D M) (hp : Outer d h M P Q) (hr : Transfer d h M R T)
    (he : ∀ f, P (strip q F j f).val = R f.val)
    (v : RowOut d G D) : Q (reducedOp E u j v).val = T v.val := by
  obtain ⟨f,hf⟩ := h.midMap_surj d M (embedChain d G.natDegree D v)
  obtain ⟨w,hw,hwv⟩ := hr.embed_map hf
  have hh : hp.toRaw (strip q F j f) = hr.toRaw f := Subtype.ext (he f)
  change Q (u.push (E j (embedChain d G.natDegree D v))).val = _
  rw [← hf,hi j hj,← hp.push hi hs u,hh,hw,u.retract,hwv]

end
end FullMoment.Forms.Stack
