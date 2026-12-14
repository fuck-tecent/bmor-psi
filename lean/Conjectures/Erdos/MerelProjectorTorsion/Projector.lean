import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Diagram

namespace MerelProjNorm
open AlgebraicGeometry CategoryTheory

variable {S : Scheme.{0}} {X Y Z : Over S}

lemma by_surj [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Z.hom] (s : X ⟶ Y)
    [Surjective s.left] {a b : Y ⟶ Z} (h : s ≫ a = s ≫ b) : a = b := by
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated Z.hom ((Over.w a).trans (Over.w b).symm)
    s.left (congrArg (fun k : X ⟶ Z => k.left) h)

lemma complement (G : GroupLaw X) (g : Pulls G) (n : ℕ) (f : X ⟶ X) (hf : Linear G G f) :
    let _ := G X
    f ≫ f = n • f → f ≠ 0 → f ≠ n • 𝟙 X →
    let p := n • 𝟙 X - f
    Linear G G p ∧ p ≫ p = n • p ∧ p ≠ 0 ∧ p ≠ n • 𝟙 X ∧ f ≫ p = 0 := by
  let _ : ∀ T : Over S, AddCommGroup (T ⟶ X) := G
  intro _ he hn hm p
  have eqn {T : Over S} (u : T ⟶ X) : u ≫ p = n • u - u ≫ f := by
    unfold p
    rw [pre_sub G g,pre_n G g]
  have hl : Linear G G p := by
    intro T x y
    change (x + y) ≫ p = x ≫ p + y ≫ p
    rw [eqn,eqn,eqn,post_add hf,smul_add]
    abel
  have hz : f ≫ p = 0 := by rw [eqn,he,sub_self]
  refine ⟨hl,?_,fun hp0 => hm (sub_eq_zero.mp hp0).symm,?_,hz⟩
  · exact (post_sub hl (n • 𝟙 X) f).trans (by rw [post_n hl,Category.id_comp,hz,sub_zero])
  · intro h
    exact hn (sub_eq_self.mp h)

set_option maxHeartbeats 1200000 in
lemma for_diagram (n : ℕ) (G : GroupLaw X) (H : GroupLaw Y) (D : GroupLaw Z)
    (g : Pulls G) (h : Pulls H) (d : Pulls D)
    (i : Y ⟶ X) (j : Z ⟶ X) (s : X ⟶ Y) (r : X ⟶ Z)
    (hi : Linear H G i) (hj : Linear D G j) (hs : Linear G H s) (hr : Linear G D r)
    [IsSeparated X.hom] [AlgebraicGeometry.IsReduced Y.left] [AlgebraicGeometry.IsReduced Z.left]
    [Surjective s.left] [Surjective r.left]
    (ci : IsClosedImmersion i.left) (cj : IsClosedImmersion j.left)
    (f p : X ⟶ X) (hf : s ≫ i = f) (hp : r ≫ j = p) :
    let _ := G X
    p = n • 𝟙 X - f → p ≫ p = n • p → f ≫ p = 0 →
    ∃ P : Diagram X Y Z n, P.G = G ∧ P.H = H ∧ P.D = D ∧ Surjective P.r.left := by
  let _ : ∀ T : Over S, AddCommGroup (T ⟶ X) := G
  let _ : ∀ T : Over S, AddCommGroup (T ⟶ Z) := D
  intro _ hpf hpp hfp
  have : Mono j := Over.mono_of_mono_left j
  have hzero : i ≫ p = 0 := by
    apply by_surj s
    rw [← Category.assoc,hf,hfp,pre_zero G g]
  have hn : j ≫ p = n • j := by
    apply by_surj r
    rw [← Category.assoc,hp,hpp]
    exact (map_nsmul (pull G g r) n j |>.trans (congrArg (fun z => n • z) hp)).symm
  refine ⟨⟨G,H,D,g,h,d,i,j,s,r,hi,hj,hs,hr,ci,cj,?_,?_,?_⟩,rfl,rfl,rfl,‹Surjective r.left›⟩
  · intro T y
    apply (cancel_mono j).mp
    rw [Category.assoc,hp,Category.assoc,hzero,pre_zero G g,post_zero hj]
  · intro T z
    apply (cancel_mono j).mp
    rw [Category.assoc,hp,Category.assoc,hn,post_n hj]
    exact map_nsmul (pull G g z) n j
  · intro T x
    rw [hf,hp,hpf,pre_sub G g,pre_n G g]
    abel

end MerelProjNorm
