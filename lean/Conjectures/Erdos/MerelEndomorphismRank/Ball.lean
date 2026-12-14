import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Towers
import Conjectures.Erdos.MerelEndomorphismRank.ComplexCount
import Conjectures.Erdos.MerelEndomorphismRank.Divisible
import Conjectures.Erdos.MerelEndomorphismRank.Continuous
import Conjectures.Erdos.MerelEndomorphismRank.Family
import Conjectures.Erdos.MerelEndomorphismRank.Apply

namespace MerelTower

open CategoryTheory AlgebraicGeometry Filter MERLocalCompact

variable {S : Scheme.{0}} {X q : Over S}

def Sees (G : ∀ T, AddCommGroup (T ⟶ X)) (T : Over S) (p : T ⟶ q)
    (D : @Gauge _ (G T)) (n : ℕ) : Prop :=
  let _ := G T
  Nat.card {x : T ⟶ X // (3 : ℕ) • x = 0} = 3^n ∧
  ∀ f : Family q X, Good G f →
    (∀ x : ℕ → (T ⟶ X), D.Decay x → D.Decay (fun i => f T p (x i))) ∧
    ((∀ m : ℕ, ∀ x : T ⟶ X, (3^m : ℕ) • x = 0 → f T p x = 0) → Trivial G f)

set_option maxHeartbeats 2200000 in
private lemma gauge_exists {K : CommRingCat.{0}} (κ : K ⟶ C)
    (X : Over (Spec K)) [IsProper X.hom] (q : Over (Spec K))
    (p : test κ ⟶ q) (G : ∀ Y, AddCommGroup (Y ⟶ X)) (hG : NaturalGroup G)
    (hdiv : let _ := G (test κ)
            ∀ n : ℕ, 1 ≤ n →
              Function.Surjective (fun x : Pt κ X => n • x) ∧ Finite {x : Pt κ X // n • x = 0}) :
    let _ := G (test κ)
    ∃ B : Gauge (Pt κ X), ∀ f : Family q X, Good G f →
      ∀ x : ℕ → Pt κ X, B.Decay x → B.Decay (fun i => f _ p (x i)) := by
  classical
  let _ : AddCommGroup (Pt κ X) := G (test κ)
  let D := X.left.affineOpenCover
  let t : Spec C := Classical.arbitrary _
  let y := (0 : Pt κ X).left t
  let j : Spec (D.X (D.idx y)) ⟶ X.left := D.f (D.idx y)
  have hr : Set.range (0 : Pt κ X).left ⊆ Set.range j := by
    rintro _ ⟨u,rfl⟩
    have uniq : ∀ a b : Spec C, a = b := fun _ _ => Subsingleton.elim _ _
    rw [uniq u t]
    exact D.covers y
  obtain ⟨e,he⟩ := liftToAffine j (0 : Pt κ X).left hr
  obtain ⟨E,hE⟩ := spanning X j
  obtain ⟨r,hp,hb⟩ := ker_expand κ X G hG j hE e he 3
      (by decide) (1/2) (by norm_num) (by norm_num)
  obtain ⟨ρ,c,hρ,hc,hd⟩ := sub_control κ X G hG j hE e he
  have sep (v : Pt κ X) (hv : v ≠ 0) : ∃ a : ℝ, 0 < a ∧ ¬ Near κ X j E e a v := by
    obtain ⟨a,ha,h⟩ := at_small_exact (fun s x => Near κ X j E e s x ∧ x = v)
      (fun _ _ => False) (by
        intro U b h x hx
        have h0 := (vanishes h κ X G hG j hE e he x (fun i => (hx i).1)).2
        have h1 : x = fun _ => v := funext fun i => (hx i).2
        rw [h1,lim_const] at h0
        exact (hv h0).elim)
    exact ⟨a,ha,fun ha' => h a ha le_rfl v ⟨ha',rfl⟩⟩
  have lift (a : ℝ) (ha : 0 < a) (ha' : a ≤ r) (x : Pt κ X)
      (hx : Near κ X j E e a x) :
      ∃ v : Pt κ X, Near κ X j E e (a/(((3:ℕ):ℝ)-1/2)) v ∧ (3 : ℕ) • v = x := by
    obtain ⟨w,hw⟩ := (hdiv 3 (by decide)).1 x
    change (3 : ℕ) • w = x at hw
    obtain ⟨z,hz,hsmall⟩ := (hb a ha ha' w).2 (hw.symm ▸ hx)
    exact ⟨w-z,hsmall,by rw [smul_sub,hz,sub_zero,hw]⟩
  refine ⟨⟨(fun a => {x | Near κ X j E e a x}),near_mono κ X j E e,
    (fun _ ha => ⟨e,he,fun _ _ => by simpa using ha⟩),sep,
    (fun _ ha => near_cover κ X j E G hG 0 e he ha),c,ρ,r,((3:ℕ):ℝ)-1/2,
    hc,hρ,hp,by norm_num,hd,fun n hn => (hdiv n hn).1,lift,fun n hn => (hdiv n hn).2⟩,?_⟩
  intro f hf x hx a ha
  obtain ⟨b,hb',hm⟩ := at_small_exact (fun s z => Near κ X j E e s z)
      (fun _ z => Near κ X j E e a (f _ p z)) (by
        intro U b h z hz
        have h0 := (vanishes h κ X G hG j hE e he z hz).2
        have h1 := lim_natural κ X f hf.1 U p z
        have h2 : f _ p 0 = 0 := map_zero (linear G f hf _ p)
        rw [h0,h2] at h1
        exact near_limit U κ X j E (fun i => f _ p (z i)) e (by rw [h1]; exact he) ha)
  exact (hx b hb').mono (fun i hi => hm b hb' le_rfl (x i) hi)

set_option maxHeartbeats 2200000 in
lemma detectable {K : Type} [Field K] [NumberField K] (g : ℕ) (hg : 1 ≤ g)
    (X : Over (Spec (CommRingCat.of K))) [IsProper X.hom] [Smooth X.hom]
    [GeometricallyConnected X.hom]
    (G : ∀ Y, AddCommGroup (Y ⟶ X)) (hG : NaturalGroup G)
    (hd : topologicalKrullDim X.left = g) :
    let q := MERLocalSeparated.base K (AlgebraicClosure K)
    ∃ (U : Over (Spec (CommRingCat.of K))) (p : U ⟶ q) (D : @Gauge _ (G U)),
      Sees G U p D (2*g) := by
  classical
  let _ : ∀ Y, AddCommGroup (Y ⟶ X) := G
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.isAlgebraic_iff_isIntegral.mpr (Algebra.IsIntegral.trans K)
  let Ω := AlgebraicClosure K
  let q := MERLocalSeparated.base K Ω
  let j : Ω →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let β := CommRingCat.ofHom j.toRingHom
  let κ := CommRingCat.ofHom (algebraMap K Ω) ≫ β
  let _ : Algebra K ℂ := κ.hom.toAlgebra
  let U := test κ
  let u : U ⟶ q := link (CommRingCat.ofHom (algebraMap K Ω)) κ β rfl
  have hdiv (n : ℕ) (hn : 1 ≤ n) :
      Function.Surjective (fun x : Pt κ X => n • x) ∧ Finite {x : Pt κ X // n • x = 0} :=
    complex_div K g n hg hn X G ⟨inferInstance,inferInstance,inferInstance,hG⟩ hd κ
  obtain ⟨D,hD⟩ := gauge_exists κ X q u G hG hdiv
  refine ⟨U,u,D,complex_count X G hG g 3 hd (by decide)
    (hdiv 3 (by decide)).2 (hdiv 3 (by decide)).1,fun f hf => ⟨hD f hf,?_⟩⟩
  intro hk
  have hall (v : U ⟶ X) : f U u v = 0 :=
    kill_dense κ X f hf.1 G hG u (hf.2 U u) (fun n hn => (hdiv n hn).1) hk v
  have : AlgebraicGeometry.Surjective (Spec.map β) := by
    apply (surjective_iff _).mpr
    intro t
    exact ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩
  have : Epi (Spec.map β) := Flat.epi_of_flat_of_surjective _
  have : Epi u.left := inferInstanceAs (Epi (Spec.map β))
  have : Epi u := Over.epi_of_epi_left u
  have hq (v : q ⟶ X) : f q (𝟙 q) v = 0 := by
    apply (cancel_epi u).mp
    have hu := hf.1 U q u (𝟙 q) v
    rw [hu,Category.comp_id,hall]
    exact (map_zero (pullGrp G hG u)).symm
  let o : Family q X := fun _ _ _ => 0
  have ho : Natural o := fun _ _ v _ _ => map_zero (pullGrp G hG v)
  exact MERLocalSeparated.determined (Ω := AlgebraicClosure K) X f o hf.1 ho hq

end MerelTower
