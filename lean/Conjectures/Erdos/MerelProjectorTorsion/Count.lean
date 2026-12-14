import Mathlib

namespace MerelProjNorm

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

lemma count_exact {X Y W : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W]
    (i : Y →+ X) (q : X →+ W) (hi : Function.Injective i) (hq : Function.Surjective q)
    (hker : ∀ x, q x = 0 ↔ ∃ y, i y = x)
    (hd : Function.Surjective (fun y : Y => (2 : ℕ) • y)) :
    Set.encard {x : X | (2 : ℕ) • x = 0} =
      Set.encard {y : Y | (2 : ℕ) • y = 0} * Set.encard {w : W | (2 : ℕ) • w = 0} := by
  classical
  have hqi (y : Y) : q (i y) = 0 := (hker _).mpr ⟨y, rfl⟩
  have lift (w : W) : ∃ x : X, q x = w ∧ ((2 : ℕ) • w = 0 → (2 : ℕ) • x = 0) := by
    obtain ⟨x, hx⟩ := hq w
    by_cases hw : (2 : ℕ) • w = 0
    · obtain ⟨y, hy⟩ := (hker ((2 : ℕ) • x)).mp (by rw [map_nsmul, hx, hw])
      obtain ⟨u, hu⟩ := hd y
      change (2 : ℕ) • u = y at hu
      exact ⟨x - i u, by rw [map_sub, hx, hqi, sub_zero], fun _ => by
        rw [smul_sub, ← map_nsmul, hu, hy, sub_self]⟩
    · exact ⟨x, hx, fun h => absurd h hw⟩
  choose s hs using lift
  let f : Y × W → X := fun z => i z.1 + s z.2
  have hf (z : Y × W) : q (f z) = z.2 := by
    dsimp only [f]
    rw [map_add, hqi, (hs z.2).1, zero_add]
  have inj : Function.Injective f := by
    rintro ⟨y,w⟩ ⟨y',w'⟩ he
    have hw : w = w' := (hf (y,w)).symm.trans ((congrArg q he).trans (hf (y',w')))
    subst w'
    change i y + s w = i y' + s w at he
    exact Prod.ext (hi (add_right_cancel he)) rfl
  let T := {y : Y | (2 : ℕ) • y = 0} ×ˢ {w : W | (2 : ℕ) • w = 0}
  have he : f '' T = {x : X | (2 : ℕ) • x = 0} := by
    ext x
    constructor
    · rintro ⟨⟨y,w⟩, ⟨hy, hw⟩, rfl⟩
      change (2 : ℕ) • y = 0 at hy
      change (2 : ℕ) • (i y + s w) = 0
      rw [smul_add, ← map_nsmul, hy, map_zero, (hs w).2 hw, zero_add]
    · intro hx
      change (2 : ℕ) • x = 0 at hx
      have hw : (2 : ℕ) • q x = 0 := by rw [← map_nsmul, hx, map_zero]
      obtain ⟨y, hy⟩ := (hker (x - s (q x))).mp (by rw [map_sub, (hs _).1, sub_self])
      have ht : (2 : ℕ) • y = 0 := hi (by
        rw [map_nsmul, hy, smul_sub, hx, (hs _).2 hw, sub_self, map_zero])
      refine ⟨(y,q x), ⟨ht, hw⟩, ?_⟩
      change i y + s (q x) = x
      rw [hy, sub_add_cancel]
  rw [← he, inj.encard_image]
  exact Set.encard_prod

private lemma lift_closed {F : Type} [Field F] [IsAlgClosed F] {A B : Scheme.{0}}
    (f : A ⟶ B) [LocallyOfFiniteType f] [Surjective f]
    (x : Spec (CommRingCat.of F) ⟶ B) :
    ∃ u : Spec (CommRingCat.of F) ⟶ A, u ≫ f = x := by
  let p := pullback.snd f x
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨z, _⟩ := p.surjective (IsLocalRing.closedPoint F)
  have hne : (Set.univ : Set ↥(pullback f x)).Nonempty := ⟨z, Set.mem_univ z⟩
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints hne isClosed_univ.isLocallyClosed
  let s := pointOfClosedPoint p y hy
  have hs : s ≫ pullback.snd f x = 𝟙 _ := pointOfClosedPoint_comp p y hy
  exact ⟨s ≫ pullback.fst f x, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]⟩

lemma surj_point {K : Type} [Field K] {X W : Over (Spec (CommRingCat.of K))}
    (q : X ⟶ W) [LocallyOfFiniteType q.left] [Surjective q.left] :
    let a := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    Function.Surjective (fun x : a ⟶ X => x ≫ q) := by
  intro a y
  obtain ⟨u, hu⟩ := lift_closed (F := AlgebraicClosure K) q.left y.left
  exact ⟨Over.homMk u (by rw [← Over.w q, ← Category.assoc, hu, Over.w]),
    Over.OverMorphism.ext hu⟩

end MerelProjNorm
