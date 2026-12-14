import Mathlib
import Conjectures.Erdos.MerelEndomorphismInvariance.Jet

namespace EIDLocalCompact

open Filter AlgebraicGeometry CategoryTheory
open scoped Topology

noncomputable section

variable {K B : CommRingCat.{0}} (κ : K ⟶ C) (X : Over (Spec K)) [IsProper X.hom]
    (G : ∀ Y : Over (Spec K), AddCommGroup (Y ⟶ X))
    (hG : ∀ (Y Z : Over (Spec K)) (f : Y ⟶ Z) (u v : Z ⟶ X),
      f ≫ (@Add.add _ (G Z).toAdd u v) =
      @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))
    (j : Spec B ⟶ X.left) [IsOpenImmersion j] {E : Finset B}
    (hE : Spanning X j E) (e : B ⟶ C)
    (he : Spec.map e ≫ j = (let _ := G (test κ); (0 : Pt κ X).left))


include hE he hG in
set_option maxHeartbeats 1500000 in
lemma displacement (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    let _ := G (test κ)
    ∃ r : ℝ, 0 < r ∧ ∀ x, Near κ X j E e r x →
      (p • x = 0 → x = 0) ∧
      ∀ t : ℝ, 0 < t → Near κ X j E e t (p • x) →
        Near κ X j E e (t / ((p:ℝ)-ε)) x := by
  classical
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  obtain ⟨δ,hδ,hb⟩ := tangent κ X G hG j hE e he p ε hε
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ha : 0 < (p:ℝ)-ε := by linarith
  refine ⟨δ,hδ,?_⟩
  intro x hx
  obtain ⟨a,hax,hsmall⟩ := hx
  by_cases hi : ∀ z ∈ E, a z = e z
  · have hae : a = e := by
      apply Spanning.supported X hE a e _ hi
      rw [← Category.assoc,← Category.assoc,hax,he,Over.w,Over.w]
    have hxo : x = 0 := by
      apply Over.OverMorphism.ext
      rw [← hax,hae,he]
    refine ⟨fun _ => hxo,fun t ht _ => ?_⟩
    rw [hxo]
    exact ⟨e,he,fun _ _ => by rw [sub_self,norm_zero]; exact div_pos ht ha⟩
  push Not at hi
  obtain ⟨u,hu,hne⟩ := hi
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image E (fun z => ‖a z-e z‖) ⟨u,hu⟩
  have hvp := (norm_pos_iff.mpr (sub_ne_zero.mpr hne)).trans_le (hmax u hu)
  obtain ⟨b,hbx,hbound⟩ := hb _ hvp (hsmall v hv).le x a hax hmax
  have hvb : ‖a v - e v‖ * ((p:ℝ)-ε) < ‖b v-e v‖ := by
    linarith only [(abs_lt.mp (hbound v hv)).1]
  constructor
  · intro ho
    have hbe : b = e := by
      apply coords_ext X j
      rw [hbx,ho,he]
    rw [hbe,sub_self,norm_zero] at hvb
    exact False.elim ((mul_pos hvp ha).not_ge hvb.le)
  · rintro t _ ⟨b',hbx',ht⟩
    have heq : b' = b := coords_ext X j (hbx'.trans hbx.symm)
    subst b'
    exact ⟨a,hax,fun z hz =>
      (hmax z hz).trans_lt ((lt_div_iff₀ ha).mpr (hvb.trans (ht v hv)))⟩

include hE he hG in
set_option maxHeartbeats 1500000 in
lemma ker_iso (p : ℕ) (hp : 2 ≤ p) :
    let _ := G (test κ)
    ∃ r : ℝ, 0 < r ∧ ∀ x, Near κ X j E e r x → p • x = 0 → x = 0 := by
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  obtain ⟨δ,hδ,hb⟩ := displacement κ X G hG j hE e he p hp (1/2) (by norm_num) (by norm_num)
  exact ⟨δ,hδ,fun x hx => (hb x hx).1⟩

include hE he hG in
set_option maxHeartbeats 1500000 in
lemma ker_expand (p : ℕ) (hp : 2 ≤ p) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    let _ := G (test κ)
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → ∀ x : Pt κ X,
    (Near κ X j E e t x → Near κ X j E e (((p:ℝ)+ε)*t) (p • x)) ∧
    (Near κ X j E e t (p • x) → ∃ y : Pt κ X, p • y = 0 ∧
      Near κ X j E e (t/((p:ℝ)-ε)) (x-y)) := by
  let _ : ∀ W : Over (Spec K), AddCommGroup (W ⟶ X) := G
  obtain ⟨δ,hδ,hb⟩ := displacement κ X G hG j hE e he p hp ε hε hε'
  obtain ⟨η,hη,hf⟩ := tangent κ X G hG j hE e he p ε hε
  have ha : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      ∀ x : Pt κ X, Near κ X j E e t (p • x) →
      ∃ y : Pt κ X, p • y = 0 ∧ Near κ X j E e δ (x-y) := by
    apply at_small_exact (fun t x => Near κ X j E e t (p • x))
      (fun _ x => ∃ y : Pt κ X, p • y = 0 ∧ Near κ X j E e δ (x-y))
    intro V r s f hs
    let y := limPt V κ X f
    have hy : p • y = 0 := by
      have hv : limPt V κ X (p • f) = p • y := map_nsmul (limHom V κ X G hG) p f
      rw [← hv]
      exact (vanishes s κ X G hG j hE e he _ hs).2
    have hz : limPt V κ X (f-(fun _ => y)) = 0 := by
      have hv : limPt V κ X (f-(fun _ => y)) = y - limPt V κ X (fun _ => y) :=
        map_sub (limHom V κ X G hG) f (fun _ => y)
      rw [hv,lim_const,sub_self]
    have hr := near_limit V κ X j E (f-(fun _ => y)) e (by rw [hz]; exact he) hδ
    exact hr.mono fun i hi => ⟨y,hy,hi⟩
  obtain ⟨ρ,hρ,hu⟩ := ha
  refine ⟨min ρ η,lt_min hρ hη,?_⟩
  intro t ht hle x
  constructor
  · rintro ⟨a,ha,h₁⟩
    obtain ⟨b,hb',h₂⟩ := hf t ht (le_min_iff.mp hle).2 x a ha (fun z hz => (h₁ z hz).le)
    refine ⟨b,hb',?_⟩
    intro z hz
    have hv := (abs_lt.mp (h₂ z hz)).2
    have h₃ := mul_le_mul_of_nonneg_left (h₁ z hz).le (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    linarith only [hv,h₃]
  · intro hz
    obtain ⟨y,hy,hu'⟩ := hu t ht (le_min_iff.mp hle).1 x hz
    refine ⟨y,hy,(hb (x-y) hu').2 t ht ?_⟩
    rw [smul_sub,hy,sub_zero]
    exact hz

end
end EIDLocalCompact
