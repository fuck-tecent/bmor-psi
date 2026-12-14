import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Jet

namespace MERLocalCompact

open Filter AlgebraicGeometry CategoryTheory

noncomputable section

abbrev chartBase (K : Type) [Field K] [Algebra K ℂ] : CommRingCat.of K ⟶ C :=
  CommRingCat.ofHom (algebraMap K ℂ)

variable {K A : Type} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
  (X : Over (Spec (CommRingCat.of K)))
  (j : Spec (CommRingCat.of A) ⟶ X.left)
  (hj : j ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K A)))

private def chartMap (a : A →ₐ[K] ℂ) : CommRingCat.of A ⟶ C :=
  CommRingCat.ofHom a.toRingHom

def mk (a : A →ₐ[K] ℂ) : Pt (chartBase K) X :=
  Over.homMk (Spec.map (chartMap a) ≫ j) (by
    change (Spec.map (chartMap a) ≫ j) ≫ X.hom = Spec.map (chartBase K)
    have h : CommRingCat.ofHom (algebraMap K A) ≫ chartMap a = (chartBase K) :=
      CommRingCat.hom_ext (RingHom.ext fun z => a.commutes z)
    rw [Category.assoc,hj,← Spec.map_comp,h])

variable [IsOpenImmersion j]

set_option maxHeartbeats 1500000 in
lemma mk_injective : Function.Injective (mk X j hj) := by
  intro a b hab
  have h : chartMap a = chartMap b := coords_ext X j
    (congrArg (fun f : Pt (chartBase K) X => f.left) hab)
  exact AlgHom.ext fun z => congrArg (fun f : CommRingCat.of A ⟶ C => f z) h

variable [IsProper X.hom]
  (G : ∀ Y : Over (Spec (CommRingCat.of K)), AddCommGroup (Y ⟶ X))
  (hG : ∀ (Y Z : Over (Spec (CommRingCat.of K))) (f : Y ⟶ Z) (u v : Z ⟶ X),
    f ≫ (@Add.add _ (G Z).toAdd u v) =
    @Add.add _ (G Y).toAdd (f ≫ u) (f ≫ v))

include hG in
set_option maxHeartbeats 1500000 in
lemma chart_cover :
    let _ := G (test (chartBase K))
    ∀ a : A →ₐ[K] ℂ, ∀ (R : Finset A) (δ : ℝ), 0 < δ →
      ∃ F : Finset (Pt (chartBase K) X), ∀ x : Pt (chartBase K) X, ∃ u ∈ F,
        x-u ∈ mk X j hj '' {b : A →ₐ[K] ℂ | ∀ z ∈ R, ‖b z-a z‖ < δ} := by
  let _ := G (test (chartBase K))
  intro _ a R δ hδ
  obtain ⟨F,hF⟩ := near_cover (chartBase K) X j R G hG (mk X j hj a) (chartMap a) rfl hδ
  refine ⟨F,?_⟩
  intro x
  obtain ⟨u,hu,b,hb,ht⟩ := hF x
  have hw : CommRingCat.ofHom (algebraMap K A) ≫ b = (chartBase K) := by
    apply Spec.map_inj.mp
    rw [Spec.map_comp,← hj,← Category.assoc,hb]
    exact Over.w (x-u)
  let b' : A →ₐ[K] ℂ :=
    { toRingHom := b.hom
      commutes' := fun z => congrArg (fun f : CommRingCat.of K ⟶ C => f z) hw }
  exact ⟨u,hu,b',ht,Over.OverMorphism.ext hb⟩

omit [IsOpenImmersion j] in
set_option maxHeartbeats 1500000 in
private lemma chart_lift {I : Type} (V : Ultrafilter I)
    {Z : Finset A} (hZ : Spanning X j Z) (f : I → (A →ₐ[K] ℂ))
    (hb : ∀ z ∈ Z, ∃ M : ℝ, ∀ i, ‖f i z‖ ≤ M) :
    ∃ a : CommRingCat.of A ⟶ CommRingCat.of (bounded V),
      Spec.map a ≫ j = (realize V (chartBase K) X (fun i => mk X j hj (f i))).left ∧
      ∀ z, Tracks V (a z) (fun i => f i z) := by
  apply lift_bounded (U := V) (chartBase K) X j hZ (fun i => mk X j hj (f i))
    (fun i => chartMap (f i)) (fun _ => rfl)
  intro z hz
  obtain ⟨M,hM⟩ := hb z hz
  exact ⟨M,Eventually.of_forall hM⟩

variable {B : CommRingCat.{0}} (j₀ : Spec B ⟶ X.left) [IsOpenImmersion j₀]
  {E : Finset B} (hE : Spanning X j₀ E) (e : B ⟶ C)
  (he : Spec.map e ≫ j₀ = (let _ := G (test (chartBase K)); (0 : Pt (chartBase K) X).left))

include hE he hG in
set_option maxHeartbeats 1500000 in
lemma chart_forward :
    let _ := G (test (chartBase K))
    ∃ Z : Finset A, ∀ W : Set (A →ₐ[K] ℂ), (∀ z ∈ Z, ∃ M : ℝ, ∀ a ∈ W, ‖a z‖ ≤ M) →
      ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a ∈ W, ∀ b ∈ W, ∀ t : ℝ, 0 < t → t ≤ r →
      (∀ z ∈ Z, ‖a z-b z‖ < t) → Near (chartBase K) X j₀ E e (C*t) (mk X j hj a - mk X j hj b) := by
  let _ : ∀ Y : Over (Spec (CommRingCat.of K)), AddCommGroup (Y ⟶ X) := G
  obtain ⟨Z,hZ⟩ := spanning X j
  refine ⟨Z,?_⟩
  intro W hW
  let P := fun (t : ℝ) (p : (A →ₐ[K] ℂ) × (A →ₐ[K] ℂ)) =>
    p.1 ∈ W ∧ p.2 ∈ W ∧ ∀ z ∈ Z, ‖p.1 z - p.2 z‖ < t
  let Q := fun (C t : ℝ) (p : (A →ₐ[K] ℂ) × (A →ₐ[K] ℂ)) =>
    0 < t → Near (chartBase K) X j₀ E e (C*t) (mk X j hj p.1 - mk X j hj p.2)
  have h : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      ∀ p, P t p → Q C t p := by
    apply at_small
    · intro t b c p hbc hb ht
      exact near_mono (chartBase K) X j₀ E e (mul_le_mul_of_nonneg_right hbc ht.le) (hb ht)
    · intro V ρ s f hf
      obtain ⟨a,ha,hta⟩ := chart_lift X j hj V hZ (fun i => (f i).1) (by
        intro z hz
        obtain ⟨M,hM⟩ := hW z hz
        exact ⟨M,fun i => hM _ (hf i).1⟩)
      obtain ⟨b,hb,htb⟩ := chart_lift X j hj V hZ (fun i => (f i).2) (by
        intro z hz
        obtain ⟨M,hM⟩ := hW z hz
        exact ⟨M,fun i => hM _ (hf i).2.1⟩)
      let x := fun i => mk X j hj (f i).1
      let y := fun i => mk X j hj (f i).2
      have hxy : reduceHom s (chartBase K) X G hG x = reduceHom s (chartBase K) X G hG y := by
        apply (affine_congr (R := CommRingCat.of (bounded V)) X s.ideal ((chartBase K) ≫ embed V) j (Spanning.supported X hZ)
          (realize V (chartBase K) X x) (realize V (chartBase K) X y) a b ha hb).mpr
        intro z hz
        refine (s.mem_iff (track_sub V (hta z) (htb z))).mpr ⟨1,zero_lt_one,?_⟩
        exact Eventually.of_forall fun i => by rw [one_mul]; exact ((hf i).2.2 z hz).le
      have hz : reduceHom s (chartBase K) X G hG (x-y) = 0 := by rw [map_sub,hxy,sub_self]
      obtain ⟨c,hc,hs⟩ := recover s (chartBase K) X G hG j₀ hE e he _ hz
      exact ⟨c,hc,hs.mono fun _ hi _ => hi⟩
  obtain ⟨r,C,hr,hC,hh⟩ := h
  exact ⟨r,C,hr,hC,fun a ha b hb t ht ht' hp => hh t ht ht' (a,b) ⟨ha,hb,hp⟩ ht⟩

include hE he hG in
set_option maxHeartbeats 1500000 in
lemma chart_reverse :
    let _ := G (test (chartBase K))
    ∀ W : Set (A →ₐ[K] ℂ), (∀ z : A, ∃ M : ℝ, ∀ a ∈ W, ‖a z‖ ≤ M) →
      ∀ Z : Finset A, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a ∈ W, ∀ b ∈ W, ∀ t : ℝ, 0 < t → t ≤ r →
      Near (chartBase K) X j₀ E e t (mk X j hj a - mk X j hj b) → ∀ z ∈ Z, ‖a z-b z‖ < C*t := by
  classical
  let _ : ∀ Y : Over (Spec (CommRingCat.of K)), AddCommGroup (Y ⟶ X) := G
  intro _ W hW Z
  obtain ⟨S,hS⟩ := spanning X j
  have hZ : Supported X j (Z ∪ S) := by
    intro R a b hab hz
    exact Spanning.supported X hS a b hab fun z h => hz z (Finset.mem_union_right _ h)
  let P := fun (t : ℝ) (p : (A →ₐ[K] ℂ) × (A →ₐ[K] ℂ)) =>
    p.1 ∈ W ∧ p.2 ∈ W ∧ Near (chartBase K) X j₀ E e t (mk X j hj p.1 - mk X j hj p.2)
  let Q := fun (C t : ℝ) (p : (A →ₐ[K] ℂ) × (A →ₐ[K] ℂ)) =>
    0 < t → ∀ z ∈ Z, ‖p.1 z - p.2 z‖ < C*t
  have h : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      ∀ p, P t p → Q C t p := by
    apply at_small
    · intro t b c p hbc hb ht z hz
      exact (hb ht z hz).trans_le (mul_le_mul_of_nonneg_right hbc ht.le)
    · intro V ρ s f hf
      obtain ⟨a,ha,hta⟩ := chart_lift X j hj V hS (fun i => (f i).1) (by
        intro z _
        obtain ⟨M,hM⟩ := hW z
        exact ⟨M,fun i => hM _ (hf i).1⟩)
      obtain ⟨b,hb,htb⟩ := chart_lift X j hj V hS (fun i => (f i).2) (by
        intro z _
        obtain ⟨M,hM⟩ := hW z
        exact ⟨M,fun i => hM _ (hf i).2.1⟩)
      let x := fun i => mk X j hj (f i).1
      let y := fun i => mk X j hj (f i).2
      have hxy : reduceHom s (chartBase K) X G hG (x-y) = 0 :=
        (vanishes s (chartBase K) X G hG j₀ hE e he (x-y) (fun i => (hf i).2.2)).1
      rw [map_sub,sub_eq_zero] at hxy
      have hu := (affine_congr (R := CommRingCat.of (bounded V)) X s.ideal ((chartBase K) ≫ embed V) j hZ
        (realize V (chartBase K) X x) (realize V (chartBase K) X y) a b ha hb).mp hxy
      have hv (z : A) (hz : z ∈ Z) : ∃ M : ℝ, 0 < M ∧
          ∀ᶠ i in V, ‖(f i).1 z - (f i).2 z‖ ≤ M*ρ i :=
        (s.mem_iff (track_sub V (hta z) (htb z))).mp (hu z (Finset.mem_union_left _ hz))
      obtain ⟨c,hc,hs⟩ := finite_control s Z (fun z i => (f i).1 z - (f i).2 z) hv
      exact ⟨c,hc,hs.mono fun _ hi _ => hi⟩
  obtain ⟨r,C,hr,hC,hh⟩ := h
  exact ⟨r,C,hr,hC,fun a ha b hb t ht ht' hp => hh t ht ht' (a,b) ⟨ha,hb,hp⟩ ht⟩

end
end MERLocalCompact
