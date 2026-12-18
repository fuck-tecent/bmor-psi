import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Frame
import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.Relative

namespace FullMoment.Affine.HVar
open Filter Topology Finset FullMoment.Forms FullMoment.Forms.Koszul Dwork
open scoped Classical
noncomputable section

variable {I U J : Type} {a : I → ℝ} {b : U → ℝ} {ρ σ τ : ℝ} {π : K}

variable {ha : ∀ i, 0 < a i} {hb : ∀ u, 0 < b u} {hr : 1 < ρ}
    {F κ : ROp I} {P : Row I → Row U} {η : Row U → Row I}

lemma Split.shift_proj (hs : Split (radial a ρ) (radial b ρ) F σ κ η P)
    (ha : ∀ i, 0 < a i) (hb : ∀ u, 0 < b u) (hr : 1 < ρ)
    (hS : ∀ x, Dom (radial b ρ) x → η (slideH 1 x) = slideH 1 (η x))
    (hF : ∀ x, Dom (radial a ρ) x → F (slideH 1 x) = slideH 1 (F x))
    (x : Row I) (hx : Dom (radial a ρ) x) : P (slideH 1 x) = slideH 1 (P x) := by
  rw [hs.intertwine (slideH_op ha hr 1) (fun z hz => (hF z hz).symm) hx]
  exact hs.compress_incl (slideH_op hb hr 1) (fun z hz => (hS z hz).symm) (hs.proj.dom hx)

section
variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype J] {A : Finset J} {e : Order J} {i : J} {D : J → Module.End K V}

lemma step_section (hi : i ∈ A) (hflat : Flat e A D) (p : V →ₗ[K] W) (s : W →ₗ[K] V)
    (hs : ∀ y, p (s y) = y) (hinj : Function.Injective (D i))
    (hex : ∀ x, p x = 0 ↔ ∃ y, D i y = x) :
    Step A i D (fun j => p.comp ((D j).comp s)) p := by
  refine ⟨hi,hinj,fun y => ⟨s y,hs y⟩,hex,?_⟩
  intro j hj x
  obtain ⟨y,hy⟩ := (hex (x - s (p x))).mp (by rw [map_sub,hs,sub_self])
  change p (D j x) = p (D j (s (p x)))
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,← hy,hflat.commute (mem_of_mem_erase hj) hi]
  exact (hex _).mpr ⟨_,rfl⟩

end

lemma Split.step (hs : Split (radial a ρ) (radial b ρ) F σ κ η P)
    [Fintype J] {A : Finset J} {e : Order J} {i : J}
    {D : J → Module.End K (RV ha hr)} (hb : ∀ u, 0 < b u) (hi : i ∈ A)
    (hflat : Flat e A D) (hπ : π ≠ 0)
    (hS : ∀ x, Dom (radial b ρ) x → η (slideH 1 x) = slideH 1 (η x))
    (hF : ∀ x, Dom (radial a ρ) x → F (slideH 1 x) = slideH 1 (F x))
    (hD : ∀ x : RV ha hr, (D i x).val = π • slideH 1 (F x.val)) :
    let p := hs.proj.toDom (radial_pos ha hr) (radial_pos hb hr)
    let s := hs.incl.toDom (radial_pos hb hr) (radial_pos ha hr)
    Step A i D (fun j => p.comp ((D j).comp s)) p := by
  apply step_section (W := RV hb hr) hi hflat
    (hs.proj.toDom (radial_pos ha hr) (radial_pos hb hr))
    (hs.incl.toDom (radial_pos hb hr) (radial_pos ha hr))
    (fun x => Subtype.ext (hs.proj_incl x.property))
  · intro x y h
    have ht := congrArg Subtype.val h
    rw [hD,hD] at ht
    have he := congrArg (fun u : Row I => π⁻¹ • slideH (-1) u) ht
    change π⁻¹ • π • slideH (-1) (slideH 1 (F x.val)) =
      π⁻¹ • π • slideH (-1) (slideH 1 (F y.val)) at he
    rw [slideH_add,slideH_add,neg_add_cancel,slideH_zero,slideH_zero,
      inv_smul_smul₀ hπ,inv_smul_smul₀ hπ] at he
    exact Subtype.ext (hs.injective x.property y.property he)
  · intro x
    rw [Subtype.ext_iff]
    change P x.val = 0 ↔ _
    constructor
    · intro hx
      let y := κ x.val
      have hy : Dom (radial a ρ) y := hs.back.dom x.property
      let z : RV ha hr := ⟨π⁻¹ • slideH (-1) y,((slideH_op ha hr _).dom hy).smul _⟩
      refine ⟨z,Subtype.ext ?_⟩
      rw [hD]
      have hc := CommutingH.of_one ha hr hF
      change π • slideH 1 (F (π⁻¹ • slideH (-1) y)) = x.val
      rw [hs.main.smul _ ((slideH_op ha hr _).dom hy),hc (-1) _ hy,
        (slideH_op ha hr _).smul _ ((slideH_op ha hr _).dom (hs.main.dom hy)),
        slideH_add,add_neg_cancel,slideH_zero,smul_inv_smul₀ hπ]
      exact hs.exact x.property hx
    · rintro ⟨y,rfl⟩
      rw [hD,hs.proj.smul _ ((slideH_op ha hr _).dom (hs.main.dom y.property)),
        hs.shift_proj ha hb hr hS hF _ (hs.main.dom y.property),hs.proj_main y.property,
        (slideH_op hb hr _).zero,smul_zero]


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Finset FullMoment.Forms FullMoment.Forms.Koszul Dwork
open scoped Classical
noncomputable section

variable {I U J : Type} {a : I → ℝ} {b : U → ℝ} {ρ σ τ : ℝ} {π : K}

variable {ha : ∀ i, 0 < a i} {hb : ∀ u, 0 < b u} {hr : 1 < ρ}
    {κ : ROp I} {P : Row I → Row U} {η : Row U → Row I}

variable [Fintype J] {A : Finset J} {e : Order J} {i h : J}
    {D : K → J → Module.End K (RV ha hr)} {F L : J → ROp I} {Q : ROp I}

lemma Frame.actual (hf : Frame h A e ha hr π σ L F Q D)
    (hi : i ∈ A.erase h) (hs : Split (radial a ρ) (radial b ρ) (L i) σ κ η P) :
    ∃ κ' P', Split (radial a ρ) (radial b ρ) (F i) σ κ' η P' := by
  obtain ⟨τ,ht,he⟩ := hf.correct i hi
  exact ⟨_,_,hs.perturb (radial_pos ha hr) he ht (fun x _ => by abel)⟩

lemma Frame.incl_dom (hf : Frame h A e ha hr π σ L F Q D)
    (hs : Split (radial a ρ) (radial b ρ) (F i) σ κ η P)
    {j : J} (hj : j ∈ A.erase h)
    {M : ROp U} (hm : Op (radial b ρ) (radial b ρ) σ M)
    (hl : ∀ x, Dom (radial b ρ) x → L j (η x) = η (M x))
    {x : Row U} (hx : Dom (radial b ρ) x) : Dom (radial a ρ) (F j (η x)) := by
  obtain ⟨_,_,he⟩ := hf.correct j hj
  have ht := (he.dom (hs.incl.dom hx)).add (hs.incl.dom (hm.dom hx)) (radial_pos ha hr)
  rwa [hl x hx,sub_add_cancel] at ht

lemma Frame.reduce (hf : Frame h A e ha hr π σ L F Q D)
    (hi : i ∈ A.erase h) (hb : ∀ u, 0 < b u) (hπ : π ≠ 0)
    (hs : Split (radial a ρ) (radial b ρ) (F i) σ κ η P)
    (hS : ∀ x, Dom (radial b ρ) x → η (slideH 1 x) = slideH 1 (η x))
    (hE : ∀ x, Dom (radial b ρ) x → η (radialEuler x) = radialEuler (η x))
    {M : J → ROp U}
    (hM : ∀ j ∈ (A.erase i).erase h, Op (radial b ρ) (radial b ρ) σ (M j))
    (hL : ∀ j ∈ (A.erase i).erase h, ∀ x, Dom (radial b ρ) x → L j (η x) = η (M j x)) :
    let p := hs.proj.toDom (radial_pos ha hr) (radial_pos hb hr)
    let s := hs.incl.toDom (radial_pos hb hr) (radial_pos ha hr)
    Frame h (A.erase i) e hb hr π σ M (fun j => compress P η (F j)) (compress P η Q)
      (fun c j => p.comp ((D c j).comp s)) := by
  have hj' (j : J) (hj : j ∈ (A.erase i).erase h) : j ∈ A.erase h :=
    mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_of_mem_erase (mem_of_mem_erase hj)⟩
  have hshift := hs.shift_proj ha hb hr hS (hf.shift i hi)
  have hstep (c : K) := hs.step hb (mem_of_mem_erase hi) (hf.flat c) hπ hS
    (hf.shift i hi) (hf.tdir c i hi)
  obtain ⟨_,hq⟩ := hf.coeff
  refine ⟨fun c => (hstep c).flat (hf.flat c),?_,?_,⟨_,hs.compressed hq⟩,?_,?_,?_⟩
  · intro j hj
    obtain ⟨τ,ht,he⟩ := hf.correct j (hj' j hj)
    refine ⟨τ,ht,hs.compress_error (hM j hj) he ?_ (radial_pos hb hr)⟩
    intro x hx
    rw [hL j hj x hx]
    abel
  · intro j hj x hx
    simp only [compress,Function.comp_apply]
    rw [hS x hx,hf.shift j (hj' j hj) _ (hs.incl.dom hx)]
    exact hshift _ (hf.incl_dom hs (hj' j hj) (hM j hj) (hL j hj) hx)
  · intro x hx
    simp only [compress,Function.comp_apply]
    rw [hS x hx,hf.hshift _ (hs.incl.dom hx)]
    exact hshift _ (hq.dom (hs.incl.dom hx))
  · intro c j hj x
    let y : RV ha hr := ⟨η x.val,hs.incl.dom x.property⟩
    have hfy := hf.incl_dom hs (hj' j hj) (hM j hj) (hL j hj) x.property
    change P (D c j y).val = π • slideH 1 (P (F j y.val))
    rw [hf.tdir c j (hj' j hj) y,hs.proj.smul π ((slideH_op ha hr _).dom hfy),
      hshift _ hfy]
  · intro c x
    let y : RV ha hr := ⟨η x.val,hs.incl.dom x.property⟩
    have hy : Dom (radial a ρ) y.val := y.property
    have hd := (radialEuler_op ha hr).dom hy
    have hq' := hq.dom hy
    have hs' := (slideH_op ha hr 1).dom hy
    change P (D c h y).val = radialEuler x.val + P (Q y.val) + (π*c) • slideH 1 x.val
    have hye : radialEuler y.val = η (radialEuler x.val) := (hE _ x.property).symm
    have hyp : P y.val = x.val := hs.proj_incl x.property
    rw [hf.hdir c y,hs.proj.add (hd.add hq' (radial_pos ha hr)) (hs'.smul _),
      hs.proj.add hd hq',hs.proj.smul _ hs',hshift _ hy,hyp,hye,
      hs.proj_incl ((radialEuler_op hb hr).dom x.property)]


end
end FullMoment.Affine.HVar

namespace FullMoment.Affine.HVar
open Filter Topology Finset FullMoment.Forms FullMoment.Forms.Koszul Dwork
open scoped Classical
noncomputable section

variable {I U J : Type} {a : I → ℝ} {b : U → ℝ} {ρ σ τ : ℝ} {π : K}

open TgfqtLongProof TgfqtLongProof.EvalSum

variable [Fintype J] {A : Finset J} {e : Order J} {h : J}

lemma singleton_clear {V : Type} [AddCommGroup V] [Module K V] {D : J → Module.End K V}
    (hinj : Function.Injective (D h)) : Clear e {h} D ({h} : Finset J).card := by
  intro n hn
  rw [card_singleton] at hn
  have he : n = 0 := by omega
  subst n
  intro x hx
  have hz := hx {h} (Subset.refl _) (card_singleton _)
  have hm : x ∅ = 0 := by
    apply hinj
    simpa [delta_apply,FullMoment.Forms.sign] using hz
  refine ⟨0,fun s _ hs => ?_⟩
  rw [card_eq_zero.mp hs,hm,map_zero,Pi.zero_apply]

theorem Plan.clear {ha : ∀ i, 0 < a i} {hr : 1 < ρ} {D : K → J → Module.End K (RV ha hr)}
    {F L : J → ROp I} {Q : ROp I} (hp : Plan h ρ σ A a L)
    (hf : Frame h A e ha hr π σ L F Q D) (hπ : ‖π‖^2 = (3:ℝ)⁻¹) :
    ∃ (d : ℕ) (c : FF 3 d 1), 0 < d ∧ Clear e A (D (lift 3 d 1 c)) A.card := by
  induction hp with
  | @done I inst a L =>
    obtain ⟨_,hq⟩ := hf.coeff
    obtain ⟨d,c,hd,hc⟩ := hq.generic_same ha hr ha hr hf.hshift hπ
    refine ⟨d,c,hd,singleton_clear ?_⟩
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hh := hf.hdir (lift 3 d 1 c) x
    rw [hx] at hh
    apply Subtype.ext
    apply hc x.val x.property
    intro i z
    exact congrFun hh.symm (i,z)
  | @step I U A a b L M i hi hb κ η P hs hS hE hM hL next ih =>
    obtain ⟨κ',P',hs'⟩ := hf.actual hi hs
    have hπ' := FullMoment.Affine.pi_ne hπ
    have hf' := hf.reduce hi hb hπ' hs' hS hE hM hL
    obtain ⟨d,c,hd,hc⟩ := ih hf'
    have hi' := mem_of_mem_erase hi
    have hstep := hs'.step hb hi' (hf.flat (lift 3 d 1 c)) hπ' hS (hf.shift i hi)
      (hf.tdir _ i hi)
    refine ⟨d,c,hd,?_⟩
    have ht := hstep.clear (hf.flat _) hc
    rw [card_erase_add_one hi'] at ht
    exact ht


end
end FullMoment.Affine.HVar
