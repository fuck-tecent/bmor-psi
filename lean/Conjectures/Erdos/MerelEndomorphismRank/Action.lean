import Mathlib
import Conjectures.Erdos.MerelEndomorphismRank.Ball
import Conjectures.Erdos.MerelEndomorphismRank.Rank
import Conjectures.Erdos.MerelEndomorphismRank.Direct

namespace MerelTower

open CategoryTheory AlgebraicGeometry Module

noncomputable section

variable {S : Scheme.{0}} {q X : Over S} [G : ∀ T : Over S, AddCommGroup (T ⟶ X)]
    (hG : NaturalGroup G)

def Independent (q : Over S) (G' : ∀ T, AddCommGroup (T ⟶ X)) (j : ℕ) : Prop :=
  ∃ F : Fin j → Family q X, (∀ i, Good G' (F i)) ∧
    ∀ c : Fin j → ℤ, (∀ (T : Over S) (p : T ⟶ q) (x : T ⟶ X),
      let _ := G' T
      (∑ i, c i • F i T p x) = 0) → ∀ i, c i = 0

def familySpace (q : Over S) : AddSubgroup (Family q X) := by
  refine AddSubgroup.ofSub {f | Good G f} ?_ ?_
  · refine ⟨0,?_,?_⟩
    · exact fun _ _ u _ _ => map_zero (pullGrp G hG u)
    · intro T p x y
      exact (zero_add _).symm
  · intro f hf g hg
    rw [← sub_eq_add_neg]
    constructor
    · intro T U u p x
      change pullGrp G hG u (f U p x - g U p x) =
        f T (u ≫ p) (u ≫ x) - g T (u ≫ p) (u ≫ x)
      rw [map_sub]
      exact congrArg₂ (· - ·) (hf.1 _ _ _ _ _) (hg.1 _ _ _ _ _)
    · intro T p x y
      exact map_add (linear G f hf T p - linear G g hg T p) x y

def ev (T : Over S) (p : T ⟶ q) (x : T ⟶ X) : familySpace hG q →+ (T ⟶ X) :=
  AddMonoidHom.mk' (fun f => f.val T p x) (fun _ _ => rfl)

lemma trivial_iff (f : familySpace hG q) : Trivial G f.val ↔ f = 0 := by
  constructor
  · intro h
    exact Subtype.ext (funext fun T => funext fun p => funext fun x => h T p x)
  · rintro rfl
    exact fun _ _ _ => rfl

lemma independence (j : ℕ) :
    Independent q G j ↔ ∃ F : Fin j → familySpace hG q, LinearIndependent ℤ F := by
  have hi (F : Fin j → familySpace hG q) :
      LinearIndependent ℤ F ↔ ∀ c : Fin j → ℤ, (∀ (T : Over S) (p : T ⟶ q) (x : T ⟶ X),
        (∑ i, c i • (F i).val T p x) = 0) → ∀ i, c i = 0 := by
    rw [Fintype.linearIndependent_iff]
    have eq (c : Fin j → ℤ) : (∑ i, c i • F i) = 0 ↔
        ∀ (T : Over S) (p : T ⟶ q) (x : T ⟶ X), (∑ i, c i • (F i).val T p x) = 0 := by
      rw [← trivial_iff]
      unfold Trivial
      refine forall_congr' fun T => forall_congr' fun p => forall_congr' fun x => ?_
      change ev hG T p x (∑ i, c i • F i) = 0 ↔ _
      rw [map_sum]
      simp only [map_zsmul]
      exact Iff.rfl
    simp only [eq]
  constructor
  · rintro ⟨F,hF,h⟩
    exact ⟨fun i => ⟨F i,hF i⟩,(hi _).mpr h⟩
  · rintro ⟨F,h⟩
    exact ⟨fun i => (F i).val,fun i => (F i).property,(hi F).mp h⟩

variable {T : Over S} {p : T ⟶ q} {D : Gauge (T ⟶ X)} {n : ℕ}
    (hd : Sees G T p D n)

def act (f : familySpace hG q) : Module.End ℤ D.L := by
  let F := linear G f.val f.property T p
  have mem (x : D.L) : (fun i => F (x.val i)) ∈ D.L := by
    refine ⟨⟨(hd.2 f.val f.property).1 _ (D.decay x),?_⟩,?_⟩
    · intro i
      change (3 : ℕ) • F (x.val (i+1)) = F (x.val i)
      rw [← map_nsmul,D.step]
    · change F (x.val 0) = 0
      rw [D.base,map_zero]
  let a : D.L →+ D.L := AddMonoidHom.mk' (fun x => ⟨_,mem x⟩) (by
    intro x y
    apply Subtype.ext
    exact funext fun i => map_add F (x.val i) (y.val i))
  exact a.toIntLinearMap

def action : familySpace hG q →ₗ[ℤ] Module.End ℤ D.L :=
  (AddMonoidHom.mk' (act hG hd) (by
    intro f g
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun _ => rfl))).toIntLinearMap

lemma faithful : Function.Injective (action hG hd) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply (trivial_iff hG f).mp
  apply (hd.2 f.val f.property).2
  intro m z hz
  obtain ⟨x,rfl⟩ := D.complete m z hz
  exact congrArg (fun a : Module.End ℤ D.L => (a x).val m) hf

def times (a b : familySpace hG q) : familySpace hG q := by
  let h := fun (T : Over S) (p : T ⟶ q) (x : T ⟶ X) => a.val T p (b.val T p x)
  have ha : Good G a.val := a.property
  have hb : Good G b.val := b.property
  refine ⟨h,?_,?_⟩
  · intro U V u p x
    unfold h
    rw [ha.1,hb.1]
  · intro U p x y
    exact map_add ((linear G a.val ha U p).comp (linear G b.val hb U p)) x y

def un (q : Over S) : familySpace hG q :=
  ⟨(fun _ _ x => x),(fun _ _ _ _ _ => rfl),(fun _ _ _ _ => rfl)⟩

lemma action_mul (a b : familySpace hG q) :
    action hG hd (times hG a b) = action hG hd a * action hG hd b := by
  apply LinearMap.ext
  intro x
  exact Subtype.ext (funext fun _ => rfl)

include hG hd in
set_option maxHeartbeats 1700000 in
lemma classify (hn : 0 < n)
    (hc : ∀ a b : Family q X, Good G a → Good G b → ¬ Trivial G b →
      Trivial G (fun T p x => a T p (b T p x)) → Trivial G a) :
    ∃ r : ℕ, 1 ≤ r ∧ r ∣ n ∧ ∀ j : ℕ, (Independent q G j ↔ j ≤ r) := by
  classical
  have _ := D.finite
  have _ := D.torsion_free
  have _ : Module.Free ℤ D.L := inferInstance
  let E := LinearMap.range (action hG hd)
  let e : familySpace hG q ≃ₗ[ℤ] E := LinearEquiv.ofInjective _ (faithful hG hd)
  have _ : Module.Finite ℤ E := inferInstance
  have _ : Module.Free ℤ E := inferInstance
  have _ : Module.Finite ℤ (familySpace hG q) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have _ : Module.Free ℤ (familySpace hG q) := Module.Free.of_equiv e.symm
  have one : (1 : Module.End ℤ D.L) ∈ E := by
    refine ⟨un hG q,?_⟩
    apply LinearMap.ext
    intro x
    exact Subtype.ext (funext fun _ => rfl)
  have mul (a b : E) : a.val * b.val ∈ E := by
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    exact ⟨times hG x y,action_mul hG hd _ _⟩
  have nozd (a b : E) (hb : b ≠ 0) (hab : a.val*b.val = 0) : a = 0 := by
    obtain ⟨x,rfl⟩ := e.surjective a
    obtain ⟨y,rfl⟩ := e.surjective b
    have hy : ¬ Trivial G y.val := fun h => hb (by rw [(trivial_iff hG _).mp h,map_zero])
    have hxy : action hG hd (times hG x y) = 0 := (action_mul hG hd _ _).trans hab
    have hxy' := (trivial_iff hG (times hG x y)).mpr
      ((faithful hG hd) (hxy.trans (map_zero _).symm))
    have hx := hc x.val y.val x.property y.property hy hxy'
    rw [(trivial_iff hG _).mp hx,map_zero]
  have hdv : finrank ℤ (familySpace hG q) ∣ n := by
    rw [e.finrank_eq,← D.rank hd.1]
    have hL : Nontrivial D.L := (Module.finrank_pos_iff_of_free ℤ D.L).mp (by rw [D.rank hd.1]; exact hn)
    have he : Nontrivial E := by
      obtain ⟨x,y,hxy⟩ := hL
      refine ⟨⟨⟨1,one⟩,0,?_⟩⟩
      intro h
      have heq : (1 : Module.End ℤ D.L) = 0 := congrArg Subtype.val h
      have kill (z : D.L) : z = 0 := congrArg (fun a : Module.End ℤ D.L => a z) heq
      exact hxy ((kill x).trans (kill y).symm)
    exact divides E ((Module.finrank_pos_iff_of_free ℤ E).mpr he) one mul nozd
  refine ⟨_,Nat.pos_of_dvd_of_pos hdv hn,hdv,fun j => ?_⟩
  rw [independence hG]
  constructor
  · rintro ⟨F,hF⟩
    simpa only [Fintype.card_fin] using hF.fintype_card_le_finrank
  · intro hj
    let b := Module.finBasis ℤ (familySpace hG q)
    exact ⟨fun i => b (Fin.castLE hj i),b.linearIndependent.comp _ (Fin.castLE_injective hj)⟩

end
end MerelTower
