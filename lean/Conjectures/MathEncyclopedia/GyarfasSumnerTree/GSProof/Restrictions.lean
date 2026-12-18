import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Controls

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Changes: module paths and headers, comment normalization and policy compatibility.

namespace GS.Records
open SimpleGraph
open scoped Classical
noncomputable section
variable {g : Graph} {r d h K H a σ : ℕ} {p : Blocks g r} {w : ℕ → ℕ}
    {I : Finset (Fin r)}

namespace On
variable (b : On p I H a) (U : Set g.V) (sub : U ⊆ b.Y)

def reduced (sub : U ⊆ b.Y) : Blocks g r := by
  letI := p.fin
  let pos : b.W × Fin r ↪ g.V := ⟨fun z => p.pos (z.1.val,z.2),by
    intro x y e
    have h := p.pos.injective e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.mk.inj h).2⟩
  refine ⟨U,b.W,inferInstance,pos,fun _ h => p.outside _ (b.sy (sub h)),
    fun i x y => p.independent i x.val y.val,
    fun D => p.ρ (Subtype.val '' D),fun _ _ h => p.mono (Set.image_mono h),?_,?_⟩
  · intro D E
    rw [Set.image_union]
    exact p.subadd _ _
  · intro D
    exact (p.card _).trans (Set.ncard_image_le)

theorem regular (reg : p.Regular σ w) : (b.reduced U sub).Regular σ w := by
  let := p.fin
  let q := b.reduced U sub
  constructor
  · intro x hx
    refine (chi_mono _ ?_).trans (reg.1 x (b.sy (sub hx)))
    rintro y ⟨hy,u,⟨i,e⟩,⟨j,e'⟩⟩
    exact ⟨b.sy (sub hy),u.val,⟨i,e⟩,j,e'⟩
  constructor
  · intro D i
    refine (chi_mono _ ?_).trans (reg.2.1 (Subtype.val '' D) i)
    rintro y ⟨⟨hy,u,hu,j,e⟩,no⟩
    refine ⟨⟨b.sy (sub hy),u.val,⟨u,hu,rfl⟩,j,e⟩,?_⟩
    rintro ⟨_,_,⟨v,hv,rfl⟩,e'⟩
    exact no ⟨hy,v,hv,e'⟩
  · intro t D gt
    obtain ⟨E,hE,sz,big⟩ := reg.2.2 t (Subtype.val '' D) gt
    let F := {u : b.W | u.val ∈ E}
    have fe : Subtype.val '' F = E := by
      ext u
      constructor
      · rintro ⟨v,hv,rfl⟩
        exact hv
      · intro hu
        obtain ⟨v,_,rfl⟩ := hE hu
        exact ⟨v,hu,rfl⟩
    refine ⟨F,?_,?_,?_⟩
    · intro v hv
      obtain ⟨u,hu,eq⟩ := hE hv
      exact (Subtype.ext eq : u = v) ▸ hu
    · exact le_trans (Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h)
        Subtype.val_injective.injOn) sz
    · change t < p.ρ (Subtype.val '' F)
      rw [fe]
      exact big

theorem support (x : g.V) :
    (b.reduced U sub).ρ ((b.reduced U sub).support x) = p.ρ (b.W ∩ p.support x) := by
  apply congrArg p.ρ
  ext u
  constructor
  · rintro ⟨v,⟨i,e⟩,rfl⟩
    exact ⟨v.property,i,e⟩
  · rintro ⟨hw,i,e⟩
    exact ⟨⟨u,hw⟩,⟨i,e⟩,rfl⟩

theorem liftResult (res : (b.reduced U sub).Result d h K) : p.Result d h K := by
  obtain ⟨i,f,inside,leaves⟩ := res
  refine ⟨i,f,?_,?_⟩
  · intro x
    rcases inside x with hx|⟨v,eq⟩
    · exact Or.inl (b.sy (sub hx))
    · exact Or.inr ⟨v.val,eq⟩
  intro x hx
  obtain ⟨hu,gt⟩ := leaves x hx
  refine ⟨b.sy (sub hu),?_⟩
  let q := b.reduced U sub
  change K < p.ρ (Subtype.val '' q.kept (Set.range f ∩ U) (f x)) at gt
  refine gt.trans_le (p.mono ?_)
  rintro _ ⟨v,⟨⟨j,e⟩,no⟩,rfl⟩
  refine ⟨⟨j,e⟩,?_⟩
  rintro y ⟨⟨z,rfl⟩,hy⟩ ne ⟨l,he⟩
  rcases inside z with hz|⟨u,eq⟩
  · exact no (f z) ⟨⟨z,rfl⟩,hz⟩ ne ⟨l,he⟩
  · exact p.outside (u.val,i) (eq ▸ hy)

theorem transfer (D : Set b.W) (E : Set p.B) (V : Set g.V)
    (inc : ∀ u ∈ D, u.val ∈ E) : (b.reduced U sub).κ D V ≤ p.κ E V := by
  apply ((b.reduced U sub).kappa_le _ _ _).mpr
  apply (chi_mono _ _).trans ((p.kappa_le E V _).mp le_rfl)
  rintro y ⟨hy,gt⟩
  refine ⟨hy,?_⟩
  change _ < p.ρ (Subtype.val '' (D ∩ (b.reduced U sub).support y)) at gt
  refine gt.trans_le (p.mono ?_)
  rintro _ ⟨v,⟨hv,i,e⟩,rfl⟩
  exact ⟨inc v hv,i,e⟩
end On

theorem reducedMarks (b : On p Finset.univ H a) (U : Set g.V) (sub : U ⊆ b.Y) :
    Nonempty (Marks (b.reduced U sub) H a) := by
  let q := b.reduced U sub
  let J := fun v : b.W => b.J v.val
  refine ⟨⟨b.A,J,fun v => b.names _,fun v => b.width _,?_,?_⟩⟩
  · intro z
    refine (b.transfer U sub _ _ _ ?_).trans
      ((p.kappa_mono (Set.Subset.refl _) sub).trans (b.tr z))
    exact fun u hu => ⟨u.property,hu⟩
  intro i S hS ind Y hY anti M hall
  let A := Subtype.val '' M
  have am : A ⊆ b.W := by rintro _ ⟨u,_,rfl⟩; exact u.property
  have lift : ∀ z ∈ S, ∃ D, Eligible b.J (A ∩ p.slice i z) D ∧ D.card = H := by
    intro z hz
    obtain ⟨B,hB,sz⟩ := hall z hz
    let f : b.W ↪ p.B := Function.Embedding.subtype _
    refine ⟨B.map f,⟨?_,?_⟩,by erw [Finset.card_map,sz]⟩
    · intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hu
      exact ⟨⟨v,(hB.1 hv).1,rfl⟩,(hB.1 hv).2⟩
    · intro u hu v hv ne
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hv
      exact hB.2 x hx y hy (fun e => ne (congrArg f e))
  have low := b.drain i (Finset.mem_univ _) S (hS.trans sub) ind Y (hY.trans sub) anti A am lift
  refine (b.transfer U sub _ (b.W ∩ touchedAt p i S) _ ?_).trans
    ((p.kappa_mono (Set.Subset.refl _) ?_).trans low)
  · rintro u ⟨z,hz,e⟩
    exact ⟨u.property,z,hz,e⟩
  · rintro y ⟨hy,no⟩
    refine ⟨hy,?_⟩
    rintro ⟨_,_,⟨v,hv,rfl⟩,e⟩
    exact no ⟨hy,v,hv,e⟩

theorem markedOfRestriction {F : Graph → Prop} (mk : RestrictionMark F) :
    MarkedSequence F := by
  intro h d hd r hr σ K w s
  obtain ⟨H,a,large⟩ := mk h d hd r hr σ K w s
  have pick (n : ℕ) : ∃ i, ∃ p : Blocks (s.g i) r,
      p.Regular σ w ∧ n < χ (s.g i).G p.X ∧
      (∀ x ∈ p.X, n < p.ρ (p.support x)) ∧
      ¬ p.Result d (h+2) K ∧ Nonempty (Marks p H a) := by
    obtain ⟨i,b,big⟩ := large n
    obtain ⟨U,sub,gt,rho⟩ := ((s.p i).kappa_large _ _ _).mp big
    refine ⟨i,b.reduced U sub,b.regular U sub (s.reg i),gt,?_,
      fun h => s.fails i (b.liftResult U sub h),reducedMarks b U sub⟩
    intro x hx
    rw [b.support U sub]
    exact rho x hx
  choose i p reg large mass fail marks using pick
  exact ⟨H,a,⟨fun j => s.g (i j),fun j => s.member (i j),p,reg,large,mass,fail⟩,marks⟩
end
end GS.Records
