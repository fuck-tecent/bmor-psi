import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.FirstActions
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Projected

namespace FullMoment.Forms.Stack
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset FullMoment.Affine Koszul
open FullMoment.Germ hiding K
open scoped Classical
noncomputable section

variable {I J V : Type} [Fintype J] [AddCommGroup V] [Module K V] {d : I → ℕ}
  {A : Finset J} {e : Order J} {F : J → Module.End K V} {j : J}
  {G : BiPoly} {D : Polynomial K} {c M : ℕ} {π : K}

lemma zSum (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) (f : oc (lineDeg d)) (i : I) :
    HasSum (fun n => kummerCoeff π n * f.val (i,n)) (zProj π f.val i) := by
  have hs := (f.property.scale (kummer_regular hπ).bound (lineDeg_le d)).line_sum i 0
  simpa only [zProj,res0,tailL,Scale,Nat.zero_add] using hs.hasSum

def projZ (d : I → ℕ) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹) : oc (lineDeg d) →ₗ[K] oc d where
  toFun f := ⟨zProj π f.val,f.property.zProj hπ⟩
  map_add' f g := by
    apply Subtype.ext
    funext i
    exact (zSum hπ (f+g) i).unique (((zSum hπ f i).add (zSum hπ g i)).congr_fun
      (fun n => by simp [mul_add]))
  map_smul' a f := by
    apply Subtype.ext
    funext i
    exact (zSum hπ (a • f) i).unique (((zSum hπ f i).mul_left a).congr_fun
      (fun n => by simp [mul_left_comm]))

def extend (q : V ≃ₗ[K] oc (lineDeg d)) (v : oc d) : V :=
  q.symm ⟨incl0 v.val,v.property.incl0⟩

lemma extend_apply (q : V ≃ₗ[K] oc (lineDeg d)) (v : oc d) :
    (q (extend q v)).val = incl0 v.val := by simp [extend]

lemma stepZ (hf : Flat e A F) (hj : j ∈ A)
    (q : V ≃ₗ[K] oc (lineDeg d)) (hπ : ‖π‖^2 = (3 : ℝ)⁻¹)
    (hz : ∀ x, (q (F j x)).val = rawZ π (q x).val) :
    ∃ E : J → Module.End K (oc d), Step A j F E ((projZ d hπ).comp q.toLinearMap) ∧
      ∀ l ∈ A.erase j, ∀ x, (E l x).val = zProj π (q (F l (extend q x))).val := by
  let p := (projZ d hπ).comp q.toLinearMap
  have hp (x : oc d) : p (extend q x) = x := by
    apply Subtype.ext
    change zProj π (q (extend q x)).val = x.val
    rw [extend_apply,zProj_incl0]
  have hs : Function.Surjective p := fun x => ⟨_,hp x⟩
  have hi : Function.Injective (F j) := by
    intro x y hxy
    apply q.injective
    apply Subtype.ext
    apply rawZ_inj hπ (q x).property (q y).property
    rw [← hz,← hz,hxy]
  have he (x : V) : p x = 0 ↔ ∃ y, F j y = x := by
    rw [← Subtype.val_inj]
    change zProj π (q x).val = 0 ↔ _
    rw [← zProj_exact hπ (q x).property]
    constructor
    · rintro ⟨y,hy,hxy⟩
      refine ⟨q.symm ⟨y,hy⟩,q.injective (Subtype.ext ?_)⟩
      rw [hz,LinearEquiv.apply_symm_apply]
      exact hxy
    · rintro ⟨y,rfl⟩
      exact ⟨_,(q y).property,(hz y).symm⟩
  have ht := induced_step hf hj hi hs he
  refine ⟨_,ht,fun l hl x => ?_⟩
  have hw := ht.commute l hl (extend q x)
  rw [hp] at hw
  exact congrArg Subtype.val hw.symm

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

abbrev Gamma := dworkGamma 3

lemma gamma_neg : ‖-Gamma‖^2 = (3 : ℝ)⁻¹ := by rw [norm_neg,gamma_norm_three]

abbrev SrcWt (d : I → ℕ) (c : ℕ) := srcDeg (AuxDeg (lineDeg d)) c
abbrev Chart (V : Type) [AddCommGroup V] [Module K V] (d : I → ℕ) (c : ℕ) :=
  V ≃ₗ[K] oc (lineDeg (SrcWt d c))
abbrev Raw (d : I → ℕ) (c : ℕ) := ↥(oc (SrcWt d c))
abbrev RowTag (d : I → ℕ) (G : BiPoly) (D : Polynomial K) :=
  ↥(oc (tagDeg (outDeg d G.natDegree) D))
abbrev RowOut (d : I → ℕ) (G : BiPoly) (D : Polynomial K) :=
  ↥(oc (xDeg (lineDeg d) G.natDegree D))

def strip (q : Chart V d c) (F : J → Module.End K V) (j : J) (f : Raw d c) : Raw d c :=
  projZ _ gamma_neg (q (F j (extend q f)))

structure Positions (A : Finset J) where
  z : J
  y : J
  v : J
  w : J
  x : J
  hz : z ∈ A
  hy : y ∈ A.erase z
  hv : v ∈ (A.erase z).erase y
  hw : w ∈ ((A.erase z).erase y).erase v
  hx : x ∈ (((A.erase z).erase y).erase v).erase w

abbrev Positions.middle (r : Positions A) := (((A.erase r.z).erase r.y).erase r.v).erase r.w
abbrev Positions.done (r : Positions A) := r.middle.erase r.x

structure Input (q : Chart V d c) (r : Positions A) (F : J → Module.End K V)
    (G : BiPoly) (D : Polynomial K) (M : ℕ) : Prop where
  z : ∀ f, (q (F r.z f)).val = rawZ (-Gamma) (q f).val
  y : ∀ f, (strip q F r.y f).val = sourceY Gamma G f.val
  v : ∀ f, (strip q F r.v f).val = preV Gamma D f.val
  w : ∀ f, (strip q F r.w f).val = preChainW Gamma D M f.val
  x : ∀ f, (strip q F r.x f).val =
    horizSrc Gamma (Polynomial.derivative G) sX Prod.snd f.val

structure Data (c : ℕ) (G : BiPoly) (D : Polynomial K) : Prop where
  hc : 0 < c
  he : 0 < G.natDegree
  hp : G.Monic
  hG : GoodPoly c (c*G.natDegree) G
  hd : Mono D

def Data.midMap (h : Data c G D) (d : I → ℕ) (M : ℕ) : Raw d c →ₗ[K] RowTag d G D :=
  (chainMapVW (outDeg d G.natDegree) h.hd gamma_norm_three M).comp
    ((shuffleMap d G.natDegree).toLinearMap.comp
      (firstMap (lineDeg d) h.hc h.he h.hp h.hG gamma_norm_three))

set_option maxHeartbeats 1000000 in
lemma Data.midMap_surj (h : Data c G D) (d : I → ℕ) (M : ℕ) :
    Function.Surjective (h.midMap d M) :=
  (chainMapVW_surj _ h.hd gamma_norm_three M).comp
    ((shuffleMap d G.natDegree).surjective.comp
      (firstMap_surj (lineDeg d) h.hc h.he h.hp h.hG gamma_norm_three))

variable {q : Chart V d c} {r : Positions A} {h : Data c G D}

def DX (h : Data c G D) (E : J → Module.End K (RowTag d G D)) (j : J) : Prop :=
  ∀ f, toStd _ D (E j f).val = standardDX G h.he h.hd (toStd _ D f.val)

def Intertwine (h : Data c G D) (q : Chart V d c) (r : Positions A)
    (F : J → Module.End K V) (M : ℕ) (E : J → Module.End K (RowTag d G D)) : Prop :=
  ∀ j ∈ r.middle, ∀ f, E j (h.midMap d M f) = h.midMap d M (strip q F j f)

omit [Fintype J] in
lemma Input.dx (hi : Input q r F G D M) {E : J → Module.End K (RowTag d G D)}
    (hu : Intertwine h q r F M E) : DX h E r.x := by
  intro f
  obtain ⟨x,rfl⟩ := h.midMap_surj d M f
  rw [hu _ r.hx]
  change chainStandard Gamma D M (firstProj Gamma G (strip q F r.x x).val) = _
  rw [hi.x,firstProj_dx h.hc h.he h.hp h.hG gamma_norm_three x.property,
    chainStandard_firstDX h.hc h.he h.hp h.hG h.hd gamma_norm_three M
      (x.property.firstProj h.hc h.he h.hp h.hG gamma_norm_three)]
  rfl

def Data.push (h : Data c G D) (q : Chart V d c) (M : ℕ)
    {T : Module.End K (RowTag d G D)}
    (u : Complement T (embedChain d G.natDegree D)) : V →ₗ[K] RowOut d G D :=
  u.push.comp ((h.midMap d M).comp ((projZ _ gamma_neg).comp q.toLinearMap))

theorem Input.reduce (hi : Input q r F G D M) (h : Data c G D)
    (hf : Flat e A F) (hx : ExactX (lineDeg d) G h.he h.hd) :
    ∃ (E : J → Module.End K (RowTag d G D))
      (u : Complement (E r.x) (embedChain d G.natDegree D)),
      ReducesBy A F r.done (reducedOp E u) 5 (h.push q M u) ∧ DX h E r.x ∧
      Intertwine h q r F M E := by
  obtain ⟨L,hL,hLl⟩ := stepZ hf r.hz q gamma_neg hi.z
  obtain ⟨E,p,hE,hp,hEl⟩ := chain_reducesBy (hL.flat hf) r.hy r.hv r.hw
    h.hc h.he h.hp h.hG h.hd gamma_norm_three M (LinearEquiv.refl K (oc (SrcWt d c)))
    (fun x => (hLl _ r.hy x).trans (hi.y x))
    (fun x => (hLl _ (mem_of_mem_erase r.hv) x).trans (hi.v x))
    (fun x => (hLl _ (mem_of_mem_erase (mem_of_mem_erase r.hw)) x).trans (hi.w x))
  have hu : Intertwine h q r F M E := by
    intro j hj f
    have heq : L j f = strip q F j f :=
      Subtype.ext (hLl _ (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hj))) f)
    rw [← heq]
    exact Subtype.ext (hEl j hj f)
  have hdx := hi.dx hu
  have u := hx.complement_chain (F := E r.x) hdx
  have hs := u.step (hE.flat (hL.flat hf)) r.hx
  have hm : p = h.midMap d M := LinearMap.ext fun x => Subtype.ext (hp x)
  rw [hm] at hE
  exact ⟨E,u,(hL.reducesBy.trans hE).trans hs.reducesBy,hdx,hu⟩

end
end FullMoment.Forms.Stack
