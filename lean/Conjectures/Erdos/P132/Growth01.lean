import Mathlib
import Conjectures.Erdos.P132.Growth00
-- Adapted from Jiacheng Shi (shijc25), revision 8cf88198, Apache-2.0.
-- Reorganized for 4.36. See P132 for credits and license.

section

namespace Erdos132
open Finset
noncomputable section
open Classical

structure ParameterBlocks (A : Finset ℝ) (s : ℕ) where
  ids : Finset ℕ
  label : ℝ → ℕ
  (lo hi : ℕ → ℝ)
  count : ids.card ≤ A.card/s+1
  assigned : ∀ x ∈ A, label x ∈ ids
  ends : ∀ i ∈ ids, (lo i ∈ A ∧ label (lo i)=i) ∧ (hi i ∈ A ∧ label (hi i)=i)
  inside : ∀ x ∈ A, x ∈ Set.Icc (lo (label x)) (hi (label x))
  capacity : ∀ i, (A.filter (fun x => label x=i)).card ≤ s
  disjoint : (ids : Set ℕ).PairwiseDisjoint (fun i => Set.Icc (lo i) (hi i))

theorem parameter_blocks (A : Finset ℝ) (s : ℕ) (hs : 0 < s) : Nonempty (ParameterBlocks A s) := by
  let rank (x : ℝ) := (A.filter (·<x)).card
  let label (x : ℝ) := rank x / s
  let I := A.image label
  let T (i : ℕ) := A.filter (fun x => label x=i)
  have full (i : ℕ) (hi : i ∈ I) : (T i).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  let lo (i : ℕ) := if h : (T i).Nonempty then (T i).min' h else 0
  let hi (i : ℕ) := if h : (T i).Nonempty then (T i).max' h else 0
  have ends (i : ℕ) (hm : i ∈ I) : lo i ∈ T i ∧ hi i ∈ T i := by
    simp only [lo,hi,dif_pos (full i hm)]
    exact ⟨min'_mem ..,max'_mem ..⟩
  have subRank {x y : ℝ} (xy : x ≤ y) : A.filter (·<x) ⊆ A.filter (·<y) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans_le xy⟩
  have mono {x y : ℝ} (xy : x ≤ y) : rank x ≤ rank y := card_le_card (subRank xy)
  have strict {x y : ℝ} (hx : x∈A) (xy : x < y) : rank x < rank y := by
    apply card_lt_card
    apply (ssubset_iff_of_subset (subRank xy.le)).mpr
    exact ⟨x,mem_filter.mpr ⟨hx,xy⟩,fun h => lt_irrefl x (mem_filter.mp h).2⟩
  have caps (i : ℕ) : (T i).card ≤ s := by
    have incl : Set.MapsTo rank (T i) (Ico (i*s) ((i+1)*s) : Finset ℕ) := by
      intro x hx
      have hz : rank x / s=i := (mem_filter.mp hx).2
      exact mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hs).mp hz.ge,
        (Nat.div_lt_iff_lt_mul hs).mp (by omega)⟩
    have inj : Set.InjOn rank (T i : Set ℝ) := by
      intro x hx y hy eq
      rcases lt_trichotomy x y with h|h|h
      · exact ((strict (mem_filter.mp hx).1 h).ne eq).elim
      · exact h
      · exact ((strict (mem_filter.mp hy).1 h).ne eq.symm).elim
    simpa [Nat.card_Ico,Nat.add_mul] using card_le_card_of_injOn rank incl inj
  have increasing {i j : ℕ} (him : i∈I) (hjm : j∈I) (ij : i < j) : hi i < lo j := by
    by_contra! bad
    have order : label (lo j) ≤ label (hi i) := Nat.div_le_div_right (mono bad)
    rw [(mem_filter.mp (ends j hjm).1).2,(mem_filter.mp (ends i him).2).2] at order
    omega
  refine ⟨⟨I,label,lo,hi,?_,fun x hx => mem_image_of_mem _ hx,
    fun i hm => ⟨mem_filter.mp (ends i hm).1,mem_filter.mp (ends i hm).2⟩,?_,caps,?_⟩⟩
  · have sub : I ⊆ range (A.card/s+1) := by
      rintro i hm
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
      exact mem_range.mpr ((Nat.div_le_div_right (card_filter_le ..)).trans_lt (Nat.lt_succ_self _))
    simpa using card_le_card sub
  · intro x hx
    have mem : x ∈ T (label x) := mem_filter.mpr ⟨hx,rfl⟩
    simp only [lo,hi,dif_pos (show (T (label x)).Nonempty from ⟨x,mem⟩)]
    exact ⟨min'_le _ _ mem,le_max' _ _ mem⟩
  · intro i him j hjm diff
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne diff with h|h
    · exact (increasing him hjm h).not_ge (hy.1.trans hx.2)
    · exact (increasing hjm him h).not_ge (hx.1.trans hy.2)

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem value_ranges {A : Finset ℝ} {s : ℕ} (V : ParameterBlocks A s)
    (Ω : Set ℝ) (within : ∀ i ∈ V.ids, Set.Icc (V.lo i) (V.hi i) ⊆ Ω)
    (f : ℝ → ℝ) (cont : ContinuousOn f Ω) (D : ℕ)
    (fibres : ∀ v (T : Finset ℝ), (∀ z ∈ T, z ∈ Ω ∧ f z=v) → T.card ≤ D) :
    ∃ l h : ℕ → ℝ, (∀ x ∈ A, l (V.label x) ≤ f x ∧ f x ≤ h (V.label x)) ∧
      ∀ v, (V.ids.filter (fun i => l i ≤ v ∧ v ≤ h i)).card ≤ D := by
  let T (i : ℕ) := A.filter (fun x => V.label x=i)
  have ne (i : ℕ) (hi : i∈V.ids) : (T i).Nonempty := ⟨V.lo i,mem_filter.mpr (V.ends i hi).1⟩
  choose! a ha small using fun i hi => exists_min_image (T i) f (ne i hi)
  choose! b hb big using fun i hi => exists_max_image (T i) f (ne i hi)
  have dom {x : ℝ} {i : ℕ} (hx : x∈T i) : x∈Set.Icc (V.lo i) (V.hi i) := by
    obtain ⟨hm,lab⟩ := mem_filter.mp hx
    simpa only [lab] using V.inside x hm
  refine ⟨fun i => f (a i),fun i => f (b i),?_,?_⟩
  · intro x hx
    have indexed := V.assigned x hx
    have mem : x∈T (V.label x) := mem_filter.mpr ⟨hx,rfl⟩
    exact ⟨small _ indexed x mem,big _ indexed x mem⟩
  · intro v
    apply depth_of_disjoint_parameter_sets V.ids _ f _ _ V.disjoint _ D _ v
    · intro i hi
      exact isPreconnected_Icc.intermediate_value (dom (ha i hi)) (dom (hb i hi))
        (cont.mono (within i hi))
    · intro w S h
      apply fibres w S
      intro x hx
      obtain ⟨⟨i,hi,hd⟩,eq⟩ := h x hx
      exact ⟨within i hi hd,eq⟩

theorem separable_grid_incidence {β : Type*} (A B : Finset ℝ) (P : Finset (ℝ × ℝ))
    (C : Finset β) (F G : β → ℝ → ℝ) (s d e m : ℕ) (hs : 0 < s)
    (grid : P ⊆ A ×ˢ B) (Ω Λ : Set ℝ) (oa : Set.OrdConnected Ω) (ob : Set.OrdConnected Λ)
    (inA : (A:Set ℝ) ⊆ Ω) (inB : (B:Set ℝ) ⊆ Λ)
    (fc : ∀ c ∈ C, ContinuousOn (F c) Ω) (gc : ∀ c ∈ C, ContinuousOn (G c) Λ)
    (fd : ∀ c ∈ C, ∀ v (T : Finset ℝ), (∀ z ∈ T, z ∈ Ω ∧ F c z=v) → T.card ≤ d)
    (gd : ∀ c ∈ C, ∀ v (T : Finset ℝ), (∀ z ∈ T, z ∈ Λ ∧ G c z=v) → T.card ≤ e)
    (overlap : ∀ p ∈ P, ∀ q ∈ P, p≠q →
      (C.filter (fun c => F c p.1=G c p.2 ∧ F c q.1=G c q.2)).card ≤ m) :
    ∑ c ∈ C, (P.filter (fun p => F c p.1=G c p.2)).card ≤
      C.card*((A.card/s+1)*e+(B.card/s+1)*d) + P.card*(s*s)*m := by
  classical
  obtain ⟨X⟩ := parameter_blocks A s hs
  obtain ⟨Y⟩ := parameter_blocks B s hs
  let cell (p : ℝ × ℝ) := (X.label p.1,Y.label p.2)
  apply incidence_bound_from_cells P C _ cell
  · intro c hc
    obtain ⟨l,h,inc,depth⟩ := value_ranges X Ω (fun i hi =>
      oa.out (inA (X.ends i hi).1.1) (inA (X.ends i hi).2.1)) (F c) (fc c hc) d (fd c hc)
    obtain ⟨left,right,inc',depth'⟩ := value_ranges Y Λ (fun i hi =>
      ob.out (inB (Y.ends i hi).1.1) (inB (Y.ends i hi).2.1)) (G c) (gc c hc) e (gd c hc)
    apply le_trans _ (Nat.add_le_add (Nat.mul_le_mul_right e X.count) (Nat.mul_le_mul_right d Y.count))
    apply le_trans _ (intersecting_value_ranges X.ids Y.ids l h left right d e depth depth')
    apply card_le_card
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨hp,eq⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp (grid hp)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨X.assigned _ hx,Y.assigned _ hy⟩,
      F c p.1,inc _ hx,eq ▸ inc' _ hy⟩
  · intro p hp
    have sub : P.filter (fun q => cell q=cell p) ⊆
        A.filter (fun x => X.label x=X.label p.1) ×ˢ B.filter (fun y => Y.label y=Y.label p.2) := by
      intro q hq
      obtain ⟨hm,eq⟩ := mem_filter.mp hq
      obtain ⟨ha,hb⟩ := mem_product.mp (grid hm)
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ha,congrArg Prod.fst eq⟩,
        mem_filter.mpr ⟨hb,congrArg Prod.snd eq⟩⟩
    exact (card_le_card sub).trans (by rw [card_product]; exact Nat.mul_le_mul (X.capacity _) (Y.capacity _))
  · exact fun p hp q hq diff _ => overlap p hp q hq diff

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

abbrev PhaseInterval : Set ℝ := Set.Ioc (-Real.pi) Real.pi

private def mulPhase (u : ℂ) (t : ℝ) : ℝ := (u*(Circle.exp t : ℂ)).re

theorem phase_projection_fibre (u : ℂ) (hu : u≠0) (a v : ℝ) (T : Finset ℝ)
    (onLevel : ∀ z ∈ T, z ∈ PhaseInterval ∧ a + mulPhase u z=v) : T.card ≤ 2 := by
  let f (z : ℝ) := (Circle.exp z : ℂ)
  have inj : Set.InjOn f (T : Set ℝ) := by
    intro x hx y hy eq
    exact Circle.exp_injOn_Ioc (by linarith : Real.pi-(-Real.pi) ≤ 2*Real.pi)
      (onLevel x hx).1 (onLevel y hy).1 (Circle.ext eq)
  rw [←card_image_of_injOn inj]
  apply nonconstant_projection _ u (conj u) ((2*(a-v):ℝ):ℂ) hu
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Circle.norm_coe _
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have val := (onLevel x hx).2
    change a+(u*f x).re=v at val
    rw [←map_mul,Complex.add_conj]
    exact_mod_cast (by linarith : 2*(u*f x).re+2*(a-v)=0)

theorem circle_grid_incidence {β : Type*} (X Y : Finset Circle) (P : Finset (Circle × Circle))
    (C : Finset β) (a b : β → ℝ) (u v : β → ℂ) (s m : ℕ) (hs : 0 < s)
    (grid : P ⊆ X ×ˢ Y) (nu : ∀ c ∈ C, u c≠0) (nv : ∀ c ∈ C, v c≠0)
    (overlap : ∀ p ∈ P, ∀ q ∈ P, p≠q →
      (C.filter (fun c => a c+(u c*(p.1:ℂ)).re=b c+(v c*(p.2:ℂ)).re ∧
        a c+(u c*(q.1:ℂ)).re=b c+(v c*(q.2:ℂ)).re)).card ≤ m) :
    ∑ c ∈ C, (P.filter (fun p => a c+(u c*(p.1:ℂ)).re=b c+(v c*(p.2:ℂ)).re)).card ≤
      C.card*((X.card/s+1)*2+(Y.card/s+1)*2) + P.card*(s*s)*m := by
  let arg (z : Circle) := (z:ℂ).arg
  let toPair (p : Circle × Circle) := (arg p.1,arg p.2)
  have inj : Function.Injective arg := Circle.leftInverse_exp_arg.injective
  have pinj : Function.Injective toPair := fun _ _ eq =>
    Prod.ext (inj (congrArg Prod.fst eq)) (inj (congrArg Prod.snd eq))
  have inside (Z : Finset Circle) : (Z.image arg : Set ℝ) ⊆ PhaseInterval := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
  have restore (w : ℂ) (z : Circle) : mulPhase w (arg z)=(w*(z:ℂ)).re := by
    simp only [mulPhase,arg,Circle.exp_arg]
  let F (c : β) (x : ℝ) := a c+mulPhase (u c) x
  let G (c : β) (x : ℝ) := b c+mulPhase (v c) x
  have embed : P.image toPair ⊆ X.image arg ×ˢ Y.image arg := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_product.mp (grid hq)).1,
      mem_image_of_mem _ (mem_product.mp (grid hq)).2⟩
  have lifted := separable_grid_incidence (X.image arg) (Y.image arg) (P.image toPair)
    C F G s 2 2 m hs embed PhaseInterval PhaseInterval inferInstance inferInstance
    (inside _) (inside _) (fun c _ => by dsimp [F,mulPhase]; fun_prop)
    (fun c _ => by dsimp [G,mulPhase]; fun_prop)
    (fun c hc => phase_projection_fibre (u c) (nu c hc) (a c))
    (fun c hc => phase_projection_fibre (v c) (nv c hc) (b c)) (by
      intro p hp q hq diff
      obtain ⟨p₀,hp₀,rfl⟩ := mem_image.mp hp
      obtain ⟨q₀,hq₀,rfl⟩ := mem_image.mp hq
      simpa only [F,G,toPair,restore] using overlap p₀ hp₀ q₀ hq₀ (fun eq => diff (congrArg toPair eq)))
  rw [card_image_of_injective _ inj,card_image_of_injective _ inj,card_image_of_injective _ pinj] at lifted
  apply le_trans _ lifted
  apply sum_le_sum
  intro c _
  apply card_le_card_of_injOn toPair _ pinj.injOn
  intro p hp
  obtain ⟨hp,eq⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_image_of_mem _ hp,by simpa only [F,G,toPair,restore] using eq⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

theorem projection_pair_cap (T : Finset (Circle × Circle)) (u v h k : ℂ) (δ ε : ℝ)
    (nu : u≠0) (nv : v≠0) (delta : δ≠0 ∨ ‖u‖≠‖v‖)
    (ind : v*conj k-k*conj v≠0 ∨ (v=k ∧ u≠h))
    (one : ∀ p ∈ T, (u*(p.1:ℂ)).re-(v*(p.2:ℂ)).re=δ)
    (two : ∀ p ∈ T, (h*(p.1:ℂ)).re-(k*(p.2:ℂ)).re=ε) : T.card ≤ 4 := by
  let F (p : Circle × Circle) := ((p.1:ℂ),(p.2:ℂ))
  have inj : Function.Injective F := fun _ _ eq =>
    Prod.ext (Circle.ext (congrArg Prod.fst eq)) (Circle.ext (congrArg Prod.snd eq))
  let S := T.image F
  have unit : ∀ p ∈ S, ‖p.1‖=1 ∧ ‖p.2‖=1 := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact ⟨Circle.norm_coe _,Circle.norm_coe _⟩
  have lift (a b : ℂ) (d : ℝ) (given : ∀ p ∈ T, (a*(p.1:ℂ)).re-(b*(p.2:ℂ)).re=d) :
      ∀ p ∈ S, a*p.1+conj a*conj p.1-(b*p.2+conj b*conj p.2)=(2*d:ℝ) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [←map_mul,←map_mul,Complex.add_conj,Complex.add_conj]
    dsimp only [F]
    exact_mod_cast (by linarith [given x hx] :
      2*(a*(x.1:ℂ)).re-2*(b*(x.2:ℂ)).re=2*d)
  rw [←card_image_of_injective T inj]
  rcases ind with noncol | ⟨rfl,neq⟩
  · exact two_unit_equations S u v h k _ _ nu
      (delta.imp (fun hn => by exact_mod_cast mul_ne_zero (by norm_num : (2:ℝ)≠0) hn) id)
      noncol unit (lift _ _ _ one) (lift _ _ _ two)
  · exact two_unit_equations_same_side S u v h _ _ neq nv unit (lift _ _ _ one) (lift _ _ _ two)

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

private def half (z : ℂ) := 0 < z.im ∨ z.im=0 ∧ 0 < z.re

private theorem opposite_half {z : ℂ} (nz : z≠0) : half (-z) ↔ ¬half z := by
  have point : z.re≠0 ∨ z.im≠0 := by
    by_contra! h
    exact nz (Complex.ext (by simpa using h.1) (by simpa using h.2))
  simp only [half,Complex.neg_im,Complex.neg_re]
  grind

private theorem projection_independent (b : ℂ) (nb : b≠0) (x y : Circle)
    (diff : x≠y) (sameHalf : half (x:ℂ) ↔ half (y:ℂ)) :
    (b*(x:ℂ))*conj (b*(y:ℂ))-(b*(y:ℂ))*conj (b*(x:ℂ))≠0 := by
  intro eq
  have nonzero : b*conj b≠0 := mul_ne_zero nb (by simpa using nb)
  have cross : (x:ℂ)*conj (y:ℂ)=(y:ℂ)*conj (x:ℂ) := by
    apply mul_left_cancel₀ nonzero
    simp only [map_mul] at eq
    linear_combination eq
  have unit (z : Circle) : (z:ℂ)*conj (z:ℂ)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]; norm_num
  have squares : (x:ℂ)^2=(y:ℂ)^2 := by
    calc _ = (x:ℂ)^2*((y:ℂ)*conj (y:ℂ)) := by rw [unit,mul_one]
         _ = (y:ℂ)^2*((x:ℂ)*conj (x:ℂ)) := by linear_combination (x:ℂ)*(y:ℂ)*cross
         _ = _ := by rw [unit,mul_one]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with same|opp
  · exact diff (Circle.ext same)
  · have ny : (y:ℂ)≠0 := by intro h; have hn := Circle.norm_coe y; simp [h] at hn
    rw [opp,opposite_half ny] at sameHalf
    tauto

theorem translated_table_overlap (Z W U V : Finset Circle) (T : Finset ℝ)
    (a b : ℝ) (u v : ℂ) (nu : u≠0) (nv : v≠0)
    (different : a≠b ∨ ‖u‖≠‖v‖) (s : ℕ) (hs : 0 < s)
    (witness : ∀ t ∈ T, (∃ z ∈ Z, t=a+(u*(z:ℂ)).re) ∧ (∃ w ∈ W, t=b+(v*(w:ℂ)).re)) :
    U.card*V.card*T.card ≤
      2*(U.card*V.card)*(((Z/U).card/s+1)*2+((W/V).card/s+1)*2) +
      (Z/U).card*(W/V).card*(s*s)*4 := by
  let X := Z/U
  let Y := W/V
  let grid := X ×ˢ Y
  let C := U ×ˢ V
  let left (c : Circle × Circle) := u*(c.1:ℂ)
  let right (c : Circle × Circle) := v*(c.2:ℂ)
  let hit (p c : Circle × Circle) := a+(left c*(p.1:ℂ)).re=b+(right c*(p.2:ℂ)).re
  let S (p : Circle × Circle) := half (p.2:ℂ)
  have nz (x : Circle) : (x:ℂ)≠0 := by intro h; have hn := Circle.norm_coe x; simp [h] at hn
  have counted (c : Circle × Circle) (hc : c ∈ C) : T.card ≤ (grid.filter (hit · c)).card := by
    apply card_le_card_of_surjOn (fun p : Circle × Circle => a+(left c*(p.1:ℂ)).re)
    intro t ht
    obtain ⟨⟨z,hz,eq⟩,w,hw,eq'⟩ := witness t ht
    have ze : left c*((z/c.1:Circle):ℂ)=u*(z:ℂ) := by
      simp [left,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]
    have we : right c*((w/c.2:Circle):ℂ)=v*(w:ℂ) := by
      simp [right,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc]
    refine ⟨(z/c.1,w/c.2),mem_filter.mpr ⟨mem_product.mpr
      ⟨div_mem_div hz (mem_product.mp hc).1,div_mem_div hw (mem_product.mp hc).2⟩,?_⟩,?_⟩
    · change a+(left c*(_ : ℂ)).re=b+(right c*(_ : ℂ)).re
      rw [ze,we,←eq,←eq']
    · change a+(left c*(_ : ℂ)).re=t
      rw [ze,←eq]
  let B := (X.card/s+1)*2+(Y.card/s+1)*2
  have upper (P : Finset (Circle × Circle)) (sub : P ⊆ grid)
      (arc : ∀ p ∈ P, ∀ q ∈ P, S p ↔ S q) :
      ∑ c ∈ C, (P.filter (hit · c)).card ≤ C.card*B+P.card*(s*s)*4 := by
    apply circle_grid_incidence X Y P C (fun _ => a) (fun _ => b) left right s 4 hs sub
      (fun c _ => mul_ne_zero nu (nz c.1)) (fun c _ => mul_ne_zero nv (nz c.2))
    intro p hp q hq diff
    have delta : b-a≠0 ∨ ‖u*(p.1:ℂ)‖≠‖v*(p.2:ℂ)‖ := by
      rcases different with h|h
      · exact Or.inl (sub_ne_zero.mpr h.symm)
      · exact Or.inr (by simpa only [norm_mul,Circle.norm_coe,mul_one] using h)
    apply projection_pair_cap _ (u*(p.1:ℂ)) (v*(p.2:ℂ)) (u*(q.1:ℂ)) (v*(q.2:ℂ)) (b-a) (b-a)
      (mul_ne_zero nu (nz _)) (mul_ne_zero nv (nz _)) delta
    · by_cases same : p.2=q.2
      · exact Or.inr ⟨by rw [same],fun eq => diff (Prod.ext (Circle.ext (mul_left_cancel₀ nu eq)) same)⟩
      · exact Or.inl (projection_independent v nv _ _ same (arc p hp q hq))
    · intro c hc
      have h := (mem_filter.mp hc).2.1
      change a+(u*(c.1:ℂ)*(p.1:ℂ)).re=b+(v*(c.2:ℂ)*(p.2:ℂ)).re at h
      rw [mul_right_comm u,mul_right_comm v] at h
      linarith
    · intro c hc
      have h := (mem_filter.mp hc).2.2
      change a+(u*(c.1:ℂ)*(q.1:ℂ)).re=b+(v*(c.2:ℂ)*(q.2:ℂ)).re at h
      rw [mul_right_comm u,mul_right_comm v] at h
      linarith
  let P := grid.filter S
  let Q := grid.filter (fun p => ¬S p)
  have uP := upper P (filter_subset ..) (fun p hp q hq => iff_of_true (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have uQ := upper Q (filter_subset ..) (fun p hp q hq => iff_of_false (mem_filter.mp hp).2 (mem_filter.mp hq).2)
  have eq (c : Circle × Circle) : (P.filter (hit · c)).card + (Q.filter (hit · c)).card =
      (grid.filter (hit · c)).card := by
    have h := card_filter_add_card_filter_not (s:=grid.filter (hit · c)) S
    simpa only [P,Q,filter_filter,and_comm] using h
  have cnt := sum_le_sum counted
  rw [sum_const,nsmul_eq_mul,←sum_congr rfl (fun c (_ : c∈C) => eq c),sum_add_distrib] at cnt
  have csz : C.card=U.card*V.card := card_product ..
  have psz : P.card+Q.card=X.card*Y.card := (card_filter_add_card_filter_not (s:=grid) S).trans (card_product ..)
  change U.card*V.card*T.card ≤ 2*(U.card*V.card)*B+X.card*Y.card*(s*s)*4
  rw [←csz]
  have bound := cnt.trans (Nat.add_le_add uP uQ)
  nlinarith only [bound,congrArg (fun n : ℕ => n*(s*s)*4) psz]

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

theorem twice_divide_card {G : Type*} [CommGroup G] [DecidableEq G]
    (A B : Finset G) (J K w : ℕ) (ne : B.Nonempty)
    (cross : (A/B).card ≤ K*w) (small : (B/B).card ≤ J*B.card) :
    ((A/B)/B).card ≤ K*J^3*w := by
  have pos : (0:ℚ≥0) < B.card := by exact_mod_cast ne.card_pos
  have ratio : ((B/B).card:ℚ≥0)/B.card ≤ J :=
    (div_le_iff₀ pos).mpr (by exact_mod_cast small)
  have triple : (B^2/B).card ≤ J^3*B.card := by
    have pl := pluennecke_ruzsa_inequality_pow_div_pow_div ne B 2 1
    rw [pow_one] at pl
    have h := pl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ratio 3) (by positivity))
    exact_mod_cast h
  have triangle := ruzsa_triangle_inequality_div_div_div A B (B^2)
  have same : (A/B)/B=A/(B^2) := by simp [pow_two,div_eq_mul_inv,mul_inv_rev,mul_assoc]
  rw [same]
  apply Nat.le_of_mul_le_mul_left (c:=B.card) _ ne.card_pos
  calc
    _ = (A/B^2).card*B.card := Nat.mul_comm ..
    _ ≤ (A/B).card*(B^2/B).card := triangle
    _ ≤ (K*w)*(J^3*B.card) := Nat.mul_le_mul cross triple
    _ = _ := by ring

theorem sparse_translated_overlap (Z W U V : Finset Circle) (T : Finset ℝ)
    (a b : ℝ) (u v : ℂ) (nu : u≠0) (nv : v≠0) (different : a≠b ∨ ‖u‖≠‖v‖)
    (w H D k : ℕ) (hw : 0 < w) (hH : 0 < H) (large : angularThreshold H D k ≤ w)
    (us : w ≤ D*U.card) (vs : w ≤ D*V.card) (xs : (Z/U).card ≤ H*w) (ys : (W/V).card ≤ H*w)
    (witness : ∀ t ∈ T, (∃ z ∈ Z, t=a+(u*(z:ℂ)).re) ∧ (∃ z ∈ W, t=b+(v*(z:ℂ)).re)) :
    k*T.card ≤ w := by
  let s := 16*k*H+1
  have hs : 0 < s := Nat.zero_lt_succ _
  have report := translated_table_overlap Z W U V T a b u v nu nv different s hs witness
  have high : (Z/U).card*(W/V).card ≤ H^2*D^2*(U.card*V.card) := by
    calc
      _ ≤ (H*w)*(H*w) := Nat.mul_le_mul xs ys
      _ ≤ (H*(D*U.card))*(H*(D*V.card)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ us) (Nat.mul_le_mul_left _ vs)
      _ = _ := by ring
  have pos : 0 < U.card*V.card := Nat.mul_pos (by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at us; omega)
    (by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at vs; omega)
  let q := (H*w)/s
  have core : T.card ≤ 8*(q+1)+4*H^2*D^2*s^2 := by
    apply Nat.le_of_mul_le_mul_left (c:=U.card*V.card) _ pos
    apply report.trans
    calc
      _ ≤ 2*(U.card*V.card)*((q+1)*2+(q+1)*2) + (H^2*D^2*(U.card*V.card))*(s*s)*4 := by
        gcongr <;> first | exact high | exact Nat.div_le_div_right xs | exact Nat.div_le_div_right ys
      _ = _ := by ring
  have little : 16*k*q ≤ w := by
    apply Nat.le_of_mul_le_mul_left (c:=H) _ hH
    calc H*(16*k*q) = q*(16*k*H) := by ring
         _ ≤ q*s := Nat.mul_le_mul_left q (Nat.le_succ _)
         _ ≤ _ := Nat.div_mul_le_self _ _
  change 16*k+8*k*D^2*H^2*s^2 ≤ w at large
  have total := Nat.mul_le_mul_left k core
  nlinarith only [little,large,total]

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

theorem compare_finite_tables (A B C E : Finset Circle) (T : Finset ℝ)
    (a b : ℝ) (u v : ℂ) (nu : u≠0) (nv : v≠0) (different : a≠b ∨ ‖u‖≠‖v‖)
    (w J K D k : ℕ) (hw : 0 < w) (hJ : 0 < J) (hK : 0 < K)
    (large : angularThreshold (K*J^3) D k ≤ w)
    (bs : w ≤ D*B.card) (es : w ≤ D*E.card)
    (bsmall : (B/B).card ≤ J*B.card) (esmall : (E/E).card ≤ J*E.card)
    (ab : (A/B).card ≤ K*w) (ce : (C/E).card ≤ K*w)
    (witness : ∀ t ∈ T, (∃ z ∈ A/B, t=a+(u*(z:ℂ)).re) ∧
      (∃ z ∈ C/E, t=b+(v*(z:ℂ)).re)) : k*T.card ≤ w := by
  have bn : B.Nonempty := card_pos.mp (by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at bs; omega)
  have en : E.Nonempty := card_pos.mp (by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at es; omega)
  exact sparse_translated_overlap _ _ B E T a b u v nu nv different w (K*J^3) D k hw
    (by positivity) large bs es (twice_divide_card A B J K w bn ab bsmall)
    (twice_divide_card C E J K w en ce esmall) witness

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise ComplexConjugate
noncomputable section
open Classical

private theorem polar_eq (x : ℂ) {r : ℝ} (rad : ‖x‖=r) : (r:ℂ)*(phase x:ℂ)=x := by
  rw [←rad]; exact Complex.norm_mul_exp_arg_mul_I x

theorem radial_phase_card (Q : Finset ℂ) (r : ℝ) (rad : ∀ x ∈ Q, ‖x‖=r) :
    (Q.image phase).card=Q.card := by
  apply card_image_of_injOn
  intro x hx y hy same
  have h := congrArg (fun z : Circle => (r:ℂ)*(z:ℂ)) same
  exact (polar_eq x (rad x hx)).symm.trans (h.trans (polar_eq y (rad y hy)))

theorem radial_chord {x y : ℂ} {r : ℝ} (hx : ‖x‖=r) (hy : ‖y‖=r) :
    sqDist x y=table r r (phase y/phase x) := by
  rw [sq_formula,hx,hy]
  rw [show conj x*y=conj ((r:ℂ)*(phase x:ℂ))*((r:ℂ)*(phase y:ℂ)) by rw [polar_eq x hx,polar_eq y hy]]
  simp [table,div_eq_mul_inv,Circle.coe_inv_eq_conj,Complex.mul_re,Complex.mul_im]; ring

theorem radial_diff_card {X Q : Finset ℂ} (sub : Q ⊆ X) {r : ℝ} (hr : 0 < r)
    (rad : ∀ x ∈ Q, ‖x‖=r) (count : (sqLengths X X).card ≤ X.card) :
    ((Q.image phase)/(Q.image phase)).card ≤ 2*X.card := by
  let A := Q.image phase
  have inc : ((A/A).image (table r r)) ⊆ sqLengths X X := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_div.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [←radial_chord (rad x hx) (rad y hy)]
    exact sq_mem (sub hx) (sub hy)
  have h := phase_card_le_twice_image _ _ hr hr (A/A)
  have h' := (card_le_card inc).trans count
  change (A/A).card ≤ _
  omega

def pinCoef (p : ℂ) (r : ℝ) : ℂ := -2*conj p*(r:ℂ)

theorem pinCoef_norm {p : ℂ} {r : ℝ} (hr : 0 < r) : ‖pinCoef p r‖=2*‖p‖*r := by
  simp [pinCoef,norm_mul,abs_of_pos hr]

theorem pinCoef_ne {p : ℂ} {r : ℝ} (hp : p≠0) (hr : 0 < r) : pinCoef p r≠0 := by
  apply norm_ne_zero_iff.mp; rw [pinCoef_norm hr]; positivity

theorem pinned_witness {Q : Finset ℂ} {r t : ℝ} (rad : ∀ x ∈ Q, ‖x‖=r)
    (p : ℂ) (ht : t∈pinned Q p) : ∃ z ∈ Q.image phase, t=‖p‖^2+r^2+(pinCoef p r*(z:ℂ)).re := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  refine ⟨_,mem_image_of_mem _ hx,?_⟩
  rw [sq_formula,rad x hx]
  have h : pinCoef p r*(phase x:ℂ)=-2*(conj p*x) := by
    dsimp only [pinCoef]
    rw [mul_assoc,polar_eq x (rad x hx)]; ring
  rw [h]; simp [Complex.mul_re]; ring

theorem chord_witness {Q : Finset ℂ} {t : ℝ} (unit : ∀ x ∈ Q, ‖x‖=1) (ht : t∈sqLengths Q Q) :
    ∃ z ∈ Q.image phase/Q.image phase, t=2+((-2:ℂ)*(z:ℂ)).re := by
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp h
  refine ⟨_,div_mem_div (mem_image_of_mem _ hy) (mem_image_of_mem _ hx),?_⟩
  rw [radial_chord (unit x hx) (unit y hy)]
  simp [table,Complex.mul_re]; ring

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

theorem few_radii_of_dense_rim {X Q : Finset ℂ} (sQ : Q ⊆ X)
    (unit : ∀ x ∈ Q, ‖x‖=1) (count : (sqLengths X X).card ≤ X.card)
    (k : ℕ) (hk : 0 < k) (dense : X.card < k*Q.card)
    (large : angularThreshold 2 k ((8*k)^2) ≤ X.card) :
    ((X.erase 0).image (fun z => ‖z‖)).card < 8*k := by
  let Z := Q.image phase
  let j := 8*k
  have npos : 0 < X.card := by
    by_contra! bad
    have sz := card_le_card sQ
    have qz : Q.card=0 := by omega
    simp [qz] at dense
  have zsize : Z.card=Q.card := radial_phase_card Q 1 unit
  have zs : X.card ≤ k*Z.card := zsize ▸ dense.le
  have diff := radial_diff_card sQ (by norm_num : (0:ℝ) < 1) unit count
  by_contra! lots
  obtain ⟨J,sub,size⟩ := exists_subset_card_eq lots
  choose! p hm rad using fun r (hr : r∈J) => mem_image.mp (sub hr)
  have nz (r) (hr : r∈J) := (mem_erase.mp (hm r hr)).1
  let T (r : ℝ) := pinned Q (p r)
  have Tsub (r) (hr : r∈J) : T r ⊆ sqLengths X X := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact sq_mem (mem_erase.mp (hm r hr)).2 (sQ hx)
  have sep (r) (hr : r∈J) (s) (hs : s∈J) (ne : r≠s) :
      (T r ∩ T s).card ≤ X.card/j^2 := by
    apply (Nat.le_div_iff_mul_le (by dsimp [j]; positivity)).mpr
    rw [Nat.mul_comm]
    have params : ‖p r‖^2+(1:ℝ)^2 ≠ ‖p s‖^2+1^2 := by
      intro eq
      apply ne
      rw [←rad r hr,←rad s hs]
      nlinarith [norm_nonneg (p r),norm_nonneg (p s)]
    apply sparse_translated_overlap Z Z Z Z _ _ _ _ _ (pinCoef_ne (nz r hr) zero_lt_one)
      (pinCoef_ne (nz s hs) zero_lt_one) (Or.inl params) X.card 2 k (j^2) npos
      (by decide) large zs zs diff diff
    exact fun _ ht => ⟨pinned_witness unit _ (mem_inter.mp ht).1,pinned_witness unit _ (mem_inter.mp ht).2⟩
  have high := overlap_in J T (sqLengths X X) (X.card/j^2) Tsub sep
  have low := sum_floor J (fun r => (T r).card*2) Q.card (fun r hr => circle_pins Q 1 unit _ (nz r hr))
  rw [←sum_mul,size] at low
  rw [size] at high
  have room := Nat.mul_div_le X.card (j^2)
  change _ ≤ (sqLengths X X).card+j^2*(X.card/j^2) at high
  change j*Q.card ≤ _ at low
  dsimp only [j] at low
  nlinarith only [low,high,count,room,dense]

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private def edgesOf (S : Finset ℂ) (D : Finset ℝ) : Finset (Sym2 ℂ) :=
  S.sym2.filter fun e => pairSq e ∈ D

private theorem total_edges (S : Finset ℂ) (D : Finset ℝ) :
    (edgesOf S D).card = ∑ t ∈ D, sqMult S t := by
  rw [card_eq_sum_card_fiberwise (s:=edgesOf S D) (t:=D) (f:=pairSq)
    (fun _ h => (mem_filter.mp h).2)]
  apply sum_congr rfl
  intro t ht
  congr 1
  ext e
  simp only [edgesOf,sqMult,mem_filter]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · exact fun h => ⟨⟨h.1,h.2 ▸ ht⟩,h.2⟩

private theorem chord_cap (S : Finset ℂ) (rad : ∀ x ∈ S, ‖x‖=1) (t : ℝ) (nz : t≠0) :
    sqMult S t ≤ S.card := by
  let E := S.sym2.filter (fun e => pairSq e=t)
  have double_count (e : Sym2 ℂ) (he : e ∈ E) : (S.filter fun p => p ∈ e).card=2 := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hm,h⟩ := mem_filter.mp he
      obtain ⟨hu,hv⟩ := mk_mem_sym2_iff.mp hm
      have ne : u ≠ v := fun eq => nz (by simpa [←h,eq,sqDist])
      have eq : S.filter (fun p => p ∈ s(u,v)) = {u,v} := by
        ext p
        simp only [mem_filter,Sym2.mem_iff,mem_insert,mem_singleton]
        exact ⟨And.right,fun s => ⟨s.elim (fun e => e ▸ hu) (fun e => e ▸ hv),s⟩⟩
      rw [eq,card_pair ne]
  have degree (x) (hx : x ∈ S) : (E.filter fun e => x ∈ e).card ≤ 2 := by
    let B := S.filter (fun y => sqDist x y=t)
    have sub : E.filter (fun e => x ∈ e) ⊆ B.image (fun y => s(x,y)) := by
      intro e he
      obtain ⟨member,xmem⟩ := mem_filter.mp he
      obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp xmem
      obtain ⟨vertices,label⟩ := mem_filter.mp member
      exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(mk_mem_sym2_iff.mp vertices).2,label⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (circle_degree S 1 rad x
      (fun h => by have r := rad x hx; simp [h] at r) t))
  have change_order : (∑ e ∈ E, (S.filter fun x => x ∈ e).card) =
      ∑ x ∈ S, (E.filter fun e => x ∈ e).card := by
    simp only [card_eq_sum_ones,sum_filter]
    exact sum_comm
  have cap := sum_cap S _ _ degree
  rw [←change_order,sum_congr rfl double_count] at cap
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at cap
  change E.card ≤ S.card
  omega

private theorem insert_cost (S : Finset ℂ) (D : Finset ℝ) (x : ℂ) (nz : 0 ∉ D) :
    (edgesOf (insert x S) D).card ≤ (edgesOf S D).card + (S.filter fun y => sqDist x y ∈ D).card := by
  let N := S.filter fun y => sqDist x y ∈ D
  have cover : edgesOf (insert x S) D ⊆ edgesOf S D ∪ N.image (fun y => s(x,y)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨m,h⟩ := mem_filter.mp he
      have h' : sqDist a b ∈ D := h
      rcases mk_mem_sym2_iff.mp m with ⟨ha,hb⟩
      rcases mem_insert.mp ha with ax | oldA
      · subst a
        rcases mem_insert.mp hb with bx | oldB
        · exact (nz (by simpa [bx,sqDist] using h')).elim
        · exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨oldB,h'⟩,rfl⟩)
      · rcases mem_insert.mp hb with bx | oldB
        · subst b
          exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨oldA,by simpa only [sqDist,dist_comm x a] using h'⟩,Sym2.eq_swap⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨oldA,oldB⟩,h⟩)
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

theorem ambient_chords_except {X : Finset ℂ} (exceptions : Finset ℝ)
    (popular : ∀ t ∈ sqLengths X X, t ≠ 0 → t ∉ exceptions → X.card < sqMult X t) {H : ℕ}
    (degree : ∀ p ∈ X, p≠0 → ‖p‖≠1 →
      (X.filter (fun y => sqDist p y ∈ sqLengths (unitRim X) (unitRim X))).card ≤ H)
    (base : (1:ℂ) ∈ unitRim X) : (unitRim X).card ≤ 2*(H+exceptions.card+2) := by
  let Q := unitRim X
  let D := ((pinned Q 1 \ exceptions).erase 1).erase 0
  have qsub : Q ⊆ X := filter_subset ..
  have unit (p) (h : p ∈ Q) : ‖p‖=1 := (mem_filter.mp h).2
  have good {t} (h : t ∈ D) : t≠0 ∧ t≠1 ∧ t ∈ sqLengths Q Q ∧ t ∉ exceptions := by
    obtain ⟨nz,h'⟩ := mem_erase.mp h
    obtain ⟨one,h'⟩ := mem_erase.mp h'
    obtain ⟨pin,allowed⟩ := mem_sdiff.mp h'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp pin
    exact ⟨nz,one,sq_mem base hu,allowed⟩
  have need : D.card*(X.card+1) ≤ (edgesOf X D).card := by
    rw [total_edges]
    exact sum_floor D _ _ (fun t ht => popular t
      (image_subset_image (product_subset_product qsub qsub) (good ht).2.2.1) (good ht).1 (good ht).2.2.2)
  let C := X.filter (fun x => x=0 ∨ ‖x‖=1)
  have core : (edgesOf C D).card ≤ D.card*Q.card := by
    have sub : edgesOf C D ⊆ edgesOf Q D := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨both,label⟩ := mem_filter.mp he
        rcases mk_mem_sym2_iff.mp both with ⟨hx,hy⟩
        obtain ⟨xin,xor⟩ := mem_filter.mp hx
        obtain ⟨yin,yor⟩ := mem_filter.mp hy
        have g := good label
        change sqDist x y≠0 ∧ sqDist x y≠1 ∧ _ at g
        have qboth : x ∈ Q ∧ y ∈ Q := by
          rcases xor with rfl | dx <;> rcases yor with rfl | dy
          · exact (g.1 (by simp [sqDist])).elim
          · exact (g.2.1 (by simp [sqDist,dy])).elim
          · exact (g.2.1 (by simp [sqDist,dx])).elim
          · exact ⟨mem_filter.mpr ⟨xin,dx⟩,mem_filter.mpr ⟨yin,dy⟩⟩
        exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr qboth,label⟩
    exact (card_le_card sub).trans ((total_edges Q D).le.trans
      (sum_cap D _ _ (fun t ht => chord_cap _ unit t (good ht).1)))
  have insert_all (T : Finset ℂ) (sub : T ⊆ X \ C) :
      (edgesOf (T ∪ C) D).card ≤ D.card*Q.card + T.card*H := by
    induction T using Finset.induction_on with
    | empty => simpa using core
    | @insert x T fresh ih =>
      obtain ⟨hx,out⟩ := mem_sdiff.mp (sub (mem_insert_self ..))
      have clean : ¬(x=0 ∨ ‖x‖=1) := fun h => out (mem_filter.mpr ⟨hx,h⟩)
      have incl : T ⊆ X \ C := fun y h => sub (mem_insert_of_mem h)
      have inX : T ∪ C ⊆ X := union_subset (incl.trans sdiff_subset) (filter_subset ..)
      have cost := insert_cost (T ∪ C) D x (fun z => (good z).1 rfl)
      have count : ((T ∪ C).filter fun y => sqDist x y ∈ D).card ≤ H := by
        apply le_trans _ (degree x hx (fun h => clean (.inl h)) (fun h => clean (.inr h)))
        apply card_le_card
        exact fun y h => mem_filter.mpr ⟨inX (mem_filter.mp h).1,(good (mem_filter.mp h).2).2.2.1⟩
      rw [insert_union,card_insert_of_notMem fresh,Nat.add_mul,one_mul]
      have prev := ih incl
      omega
  have total := insert_all (X \ C) (Subset.rfl)
  have cx : C ⊆ X := filter_subset ..
  rw [sdiff_union_of_subset cx] at total
  have loss : (X \ C).card + Q.card ≤ X.card := by
    have q : Q ⊆ C := fun p h => mem_filter.mpr ⟨qsub h,Or.inr (unit p h)⟩
    have eq := card_sdiff_add_card_eq_card cx
    have le := card_le_card q
    omega
  have count : D.card ≤ H := by
    by_contra! gt
    have a := Nat.mul_le_mul_right D.card loss
    have b := Nat.mul_le_mul_left (X \ C).card gt.le
    nlinarith only [need,total,a,b,gt,Nat.zero_le H]
  have rem := card_le_card_sdiff_add_card (s:=pinned Q 1) (t:=exceptions)
  have e := pred_card_le_card_erase (s:=pinned Q 1 \ exceptions) (a:=(1:ℝ))
  have f := pred_card_le_card_erase (s:=(pinned Q 1 \ exceptions).erase 1) (a:=(0:ℝ))
  have pinsCap := circle_pins _ _ unit 1 one_ne_zero
  change Q.card ≤ _
  dsimp only [D] at count
  omega

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

private def enlargedChord (k : ℕ) := 2*(2*k)^3+2

private theorem radial_neighbours {X Q S : Finset ℂ} (sQ : Q⊆X) (sS : S⊆X)
    (unit : ∀ x ∈ Q, ‖x‖=1) {r : ℝ} (hr : 0 < r) (rad : ∀ x ∈ S, ‖x‖=r)
    (count : (sqLengths X X).card ≤ X.card) (k d : ℕ) (hk : 0 < k) (kd : k ≤ d)
    (dense : X.card < k*Q.card) (big : angularThreshold (enlargedChord k) d (2*d) ≤ X.card)
    (p : ℂ) (np : p≠0) (off : ‖p‖≠1) (chord : ∀ x ∈ S, sqDist p x ∈ sqLengths Q Q) :
    d*S.card ≤ X.card := by
  by_contra! many
  let Z := Q.image phase
  let W := S.image phase
  have wsize : W.card=S.card := radial_phase_card S r rad
  have zsize : Z.card=Q.card := radial_phase_card Q 1 unit
  have cardZ : X.card ≤ k*Z.card := zsize ▸ dense.le
  have zpos : Z.Nonempty := by
    apply card_pos.mp
    rw [zsize]
    by_contra! bad
    simp [Nat.eq_zero_of_le_zero bad] at dense
  have npos : 0 < X.card := (zsize ▸ zpos.card_pos).trans_le (card_le_card sQ)
  have dz := radial_diff_card sQ zero_lt_one unit count
  have dw := radial_diff_card sS hr rad count
  have smallZ : (Z/Z).card ≤ (2*k)*Z.card :=
    dz.trans (by nlinarith only [cardZ])
  have tri := twice_divide_card Z Z (2*k) 2 X.card zpos dz smallZ
  have dZ : X.card ≤ d*Z.card := cardZ.trans (Nat.mul_le_mul_right _ kd)
  have dW : X.card ≤ d*W.card := wsize ▸ many.le
  have params : ‖p‖^2+r^2≠2 ∨ ‖pinCoef p r‖≠‖(-2:ℂ)‖ := by
    by_contra! eq
    rw [pinCoef_norm hr] at eq
    norm_num at eq
    have eqr : ‖p‖=r := by nlinarith only [eq.1,eq.2,sq_nonneg (‖p‖-r)]
    rw [←eqr] at eq
    exact off (by nlinarith [eq.1,norm_nonneg p])
  have h := sparse_translated_overlap W (Z/Z) W Z (pinned S p) _ _ _ _ (pinCoef_ne np hr)
    (by norm_num) params X.card (enlargedChord k) d (2*d) npos (by dsimp [enlargedChord]; omega)
    big dW dZ (dw.trans (Nat.mul_le_mul_right _ (by dsimp [enlargedChord]; omega)))
    (tri.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 2))) (by
      intro t ht
      refine ⟨pinned_witness rad p ht,?_⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact chord_witness unit (chord x hx))
  have sz := Nat.mul_le_mul_left d (circle_pins S r rad p np)
  nlinarith only [h,sz,many]

def finiteCircleCutoff (k b : ℕ) :=
  let j := 8*k
  let d := 16*k*j
  angularThreshold 2 k (j^2) + angularThreshold (enlargedChord k) d (2*d) + 8*k*(b+3)+1

theorem finite_normalized_occupancy (k b : ℕ) (hk : 0 < k) (X : Finset ℂ)
    (fail : BoundedFailureCounts X b) (big : finiteCircleCutoff k b ≤ X.card)
    (base : (1:ℂ)∈unitRim X) : k*(unitRim X).card ≤ X.card := by
  by_contra! dense
  let j := 8*k
  let d := 16*k*j
  let Q := unitRim X
  let R := (X.erase 0).image (fun z => ‖z‖)
  have sQ : Q⊆X := filter_subset ..
  have unit (x) (hx : x∈Q) : ‖x‖=1 := (mem_filter.mp hx).2
  change angularThreshold 2 k (j^2) + angularThreshold (enlargedChord k) d (2*d) + 8*k*(b+3)+1 ≤ X.card at big
  have few : R.card < j := few_radii_of_dense_rim sQ unit fail.count k hk dense
    (by change angularThreshold 2 k (j^2) ≤ X.card; omega)
  have jp : 0 < j := by dsimp [j]; positivity
  have dp : 0 < d := by dsimp [d]; positivity
  have kd : k ≤ d := by
    change k ≤ 16*k*j
    nlinarith only [Nat.mul_le_mul_left k jp]
  obtain ⟨exc,sz,pop⟩ := fail.popular
  have cap := ambient_chords_except exc pop (H:=1+j*(X.card/d)) (by
    intro p hp np off
    let N := X.filter (fun y => sqDist p y ∈ sqLengths Q Q)
    let S := fun r : ℝ => N.filter (fun x => ‖x‖=r)
    have sub : N ⊆ insert 0 (R.biUnion S) := by
      intro x hx
      by_cases xz : x=0
      · simp [xz]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨‖x‖,mem_image_of_mem _ (mem_erase.mpr
        ⟨xz,(mem_filter.mp hx).1⟩),mem_filter.mpr ⟨hx,rfl⟩⟩)
    have sum := sum_cap R (fun r => (S r).card) (X.card/d) (by
      intro r hr
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
      apply (Nat.le_div_iff_mul_le dp).mpr
      rw [Nat.mul_comm]
      exact radial_neighbours sQ ((filter_subset ..).trans (filter_subset ..)) unit
        (norm_pos_iff.mpr (mem_erase.mp hy).1) (fun x hx => (mem_filter.mp hx).2)
        fail.count k d hk kd dense (by omega) p np off (fun x hx => (mem_filter.mp (mem_filter.mp hx).1).2))
    have h := (card_le_card sub).trans (card_insert_le ..)
    have u := card_biUnion_le (s:=R) (t:=S)
    have z := Nat.mul_le_mul_right (X.card/d) few.le
    change N.card ≤ _
    omega) base
  have room := Nat.mul_div_le X.card d
  change 16*k*j*(X.card/d) ≤ X.card at room
  have scaled := Nat.mul_le_mul_left k cap
  have esc := Nat.mul_le_mul_left k sz
  nlinarith only [dense,scaled,room,big,esc,
    Nat.zero_le (angularThreshold 2 k (j^2)),Nat.zero_le (angularThreshold (enlargedChord k) d (2*d))]

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private def polynomial (f : Quad) (x y : ℝ) : ℝ := f.atPoint ⟨x,y⟩

private theorem graph_cap (S : Finset ℕ) (X Y : ℕ → ℝ) (f : Quad) (s t : ℝ)
    (line : ∀ x, polynomial f x (s*x+t)=0)
    (nonzero : ∃ x y, polynomial f x y≠0)
    (cap : ∀ a b c : ℝ, a ≠ 0 ∨ b ≠ 0 →
      (S.filter (fun i => a*X i+b*Y i+c=0)).card ≤ 2) :
    (S.filter (fun i => polynomial f (X i) (Y i)=0)).card ≤ 4 := by
  let a := f.xy + f.yy*s
  let c := f.y + f.yy*t
  have factor (x y : ℝ) :
      polynomial f x y = ((-s)*x+1*y+(-t))*(a*x+f.yy*y+c) := by
    have onGraph := line x
    dsimp only [polynomial,Quad.atPoint] at onGraph ⊢
    dsimp only [a,c]
    linear_combination onGraph
  let B := S.filter (fun i => (-s)*X i+1*Y i+(-t)=0)
  let C := S.filter (fun i => a*X i+f.yy*Y i+c=0)
  have left : B.card ≤ 2 := cap _ _ _ (Or.inr one_ne_zero)
  have right : C.card ≤ 2 := by
    by_cases linear : a ≠ 0 ∨ f.yy ≠ 0
    · exact cap _ _ _ linear
    push_neg at linear
    obtain ⟨u,v,non⟩ := nonzero
    have nc : c ≠ 0 := by
      intro z
      exact non (by simp [factor,linear.1,linear.2,z])
    simp [C,linear.1,linear.2,nc]
  have sub : S.filter (fun i => polynomial f (X i) (Y i)=0) ⊆ B ∪ C := by
    intro i h
    obtain ⟨iS,zero⟩ := mem_filter.mp h
    rcases mul_eq_zero.mp ((factor _ _).symm.trans zero) with u|v
    · exact mem_union_left _ (mem_filter.mpr ⟨iS,u⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨iS,v⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (by omega))

theorem line_locus {X} (H : AcuteChain X) (f : Quad) (nonzero : ∃ p, f.atPoint p≠0)
    (line : f.hasLine) : ((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ 4 := by
  obtain ⟨o,v,nv,along⟩ := line
  obtain ⟨p,np⟩ := nonzero
  by_cases x : v.re=0
  · have y : v.im ≠ 0 := fun e => nv (Complex.ext (by simpa using x) (by simpa using e))
    let g : Quad := ⟨f.yy,f.xy,f.xx,f.y,f.x,f.k⟩
    have swap (a b : ℝ) : polynomial g a b = polynomial f b a := by
      dsimp [g,polynomial,Quad.atPoint]; ring
    have axis (u : ℝ) : (⟨o.re,u⟩ : ℂ) = o + (((u-o.im)/v.im : ℝ):ℂ)*v := by
      apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,x,div_mul_cancel₀ _ y]
    have h := graph_cap (range H.ell) (fun i => (H.P i).im) (fun i => (H.P i).re) g 0 o.re
      (fun u => by rw [swap,zero_mul,zero_add]; unfold polynomial; rw [axis]; exact along _)
      ⟨p.im,p.re,by rw [swap]; exact np⟩ (by
        intro a b c nz
        simpa only [add_comm (a*_) (b*_)] using H.line_count b a c nz.symm)
    change ((range H.ell).filter fun i => polynomial g (H.P i).im (H.P i).re = 0).card ≤ 4 at h
    simp_rw [swap] at h
    exact h
  · let s := v.im/v.re
    let t := o.im-s*o.re
    have axis (u : ℝ) : (⟨u,s*u+t⟩ : ℂ) = o + (((u-o.re)/v.re : ℝ):ℂ)*v := by
      apply Complex.ext <;> simp [s,t,Complex.mul_re,Complex.mul_im] <;> field_simp [x] <;> ring
    exact graph_cap (range H.ell) (fun i => (H.P i).re) (fun i => (H.P i).im) f s t
      (fun u => by unfold polynomial; rw [axis]; exact along _) ⟨p.re,p.im,np⟩ H.line_count

theorem circle_locus (f : Quad) (nonzero : ∃ p, f.atPoint p≠0) (circ : f.hasCircle) :
    ∃ o : ℂ, ∃ R : ℝ, 0 < R ∧ ∀ p, f.atPoint p=0 → dist p o=R := by
  obtain ⟨o,R,pos,onCircle⟩ := circ
  let l : Form := ⟨R,0,o.re⟩
  let r : Form := ⟨0,R,o.im⟩
  let g := f.affinePull l r
  have eval (u v : ℝ) : polynomial g u v = f.atPoint (o+(R:ℂ)*(⟨u,v⟩:ℂ)) := by
    unfold polynomial
    rw [show g=f.affinePull l r from rfl, Quad.affinePull_eval]
    congr 1
    apply Complex.ext <;> simp [affinePoint,Form.eval,l,r,Complex.mul_re,Complex.mul_im,add_comm]
  have transport (z : ℂ) : o+(R:ℂ)*((z-o)/(R:ℂ))=z := by
    field_simp [show (R:ℂ)≠0 by exact_mod_cast pos.ne']; ring
  have unit (u v : ℝ) (eq : u^2+v^2=1) : polynomial g u v=0 := by
    rw [eval]
    apply onCircle
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    have norm : ‖(⟨u,v⟩ : ℂ)‖=1 := by
      have h := Complex.sq_norm (⟨u,v⟩ : ℂ)
      simp only [Complex.normSq_apply] at h
      nlinarith only [h,eq,norm_nonneg (⟨u,v⟩ : ℂ)]
    rw [norm,mul_one]
  have a := unit 1 0 (by norm_num); have b := unit (-1) 0 (by norm_num)
  have c := unit 0 1 (by norm_num); have d := unit 0 (-1) (by norm_num)
  have e := unit (3/5) (4/5) (by norm_num)
  dsimp only [polynomial,Quad.atPoint] at a b c d e
  have formula (u v : ℝ) : polynomial g u v = g.xx*(u^2+v^2-1) := by
    dsimp only [polynomial,Quad.atPoint]
    have h1 : g.x=0 := by linarith
    have h2 : g.y=0 := by linarith
    have h3 : g.yy=g.xx := by linarith
    have h4 : g.k= -g.xx := by linarith
    have h5 : g.xy=0 := by linarith
    rw [h1,h2,h3,h4,h5]; ring
  have value (z : ℂ) : f.atPoint z =
      g.xx * (((z-o)/(R:ℂ)).re^2+((z-o)/(R:ℂ)).im^2-1) := by
    let u := (z-o)/(R:ℂ)
    calc f.atPoint z = f.atPoint (o+(R:ℂ)*u) := congrArg f.atPoint (transport z).symm
         _ = polynomial g u.re u.im := (eval ..).symm
         _ = _ := formula ..
  obtain ⟨p,np⟩ := nonzero
  have scalar : g.xx≠0 := fun h => np (by rw [value,h,zero_mul])
  refine ⟨o,R,pos,?_⟩
  intro z zero
  have eq := (mul_eq_zero.mp ((value z).symm.trans zero)).resolve_left scalar
  let u := (z-o)/(R:ℂ)
  have h := Complex.sq_norm u
  have one : ‖u‖=1 := by
    change u.re^2+u.im^2-1=0 at eq
    simp only [Complex.normSq_apply] at h
    nlinarith only [h,eq,norm_nonneg u]
  rw [← transport z,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,one,mul_one]

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped Pointwise
noncomputable section
open Classical

private theorem distinct_centres_cost {A B : Finset ℂ} {o p : ℂ} {r t : ℝ}
    {k s C G : ℕ} (room : C*k^3*G^4 < s)
    (pdz : ∀ (X Y : Finset ℂ) (a b : ℂ) (u v : ℝ), a≠b → 0 < u → 0 < v →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=u) →
      (∀ y ∈ Y, dist y b=v) → X.card^4 ≤ C*(lengths X Y).card^3)
    (left : s ≤ G*A.card) (right : s ≤ G*B.card) (sep : Disjoint A B)
    (pr : 0 < r) (pt : 0 < t) (ra : ∀ x ∈ A, dist x o=r) (rb : ∀ x ∈ B, dist x p=t)
    (palette : (lengths A B).card ≤ k*s) : o=p := by
  by_contra ne
  let n := min A.card B.card
  have need : s ≤ G*n := by
    rcases le_total A.card B.card with h | h
    · simpa only [n,min_eq_left h] using left
    · simpa only [n,min_eq_right h] using right
  obtain ⟨X,xsub,hx⟩ := exists_subset_card_eq (min_le_left A.card B.card)
  obtain ⟨Y,ysub,hy⟩ := exists_subset_card_eq (min_le_right A.card B.card)
  have est := pdz X Y o p r t ne pr pt (sep.mono xsub ysub) (hx.trans hy.symm)
    (fun _ h => ra _ (xsub h)) (fun _ h => rb _ (ysub h))
  have smaller : lengths X Y ⊆ lengths A B := image_subset_image (product_subset_product xsub ysub)
  have upper := est.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left ((card_le_card smaller).trans palette) 3))
  rw [hx] at upper
  have lower := Nat.pow_le_pow_left need 4
  have bound := Nat.mul_le_mul_left (G^4) upper
  have spos : 0 < s := by omega
  have contradiction := Nat.mul_lt_mul_of_pos_right room (pow_pos spos 3)
  dsimp only [n] at lower
  nlinarith only [lower,bound,contradiction]

private theorem circle_nonzero {A : Finset ℂ} {o : ℂ} {r : ℝ}
    (many : 1 < A.card) (onCircle : ∀ p ∈ A, dist p o=r) : 0 < r := by
  by_contra! neg
  have singleton : A ⊆ {o} := by
    intro p hp
    exact mem_singleton.mpr (dist_le_zero.mp ((onCircle p hp).le.trans neg))
  have small := card_le_card singleton
  simp only [card_singleton] at small; omega

theorem assign_circles (V : ℕ → Finset ℂ) (b k s J Q F : ℕ)
    (qeq : Q=(k*J)^2) (posQ : 0 < Q) (posJ : 0 < J) (room : 4096*Q^19*J < s)
    (two : 4*Q^2*J < s) (budget : 100000*F^4 < b)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j))
    (line : ∀ a d : ℂ, a≠d → (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2)
    (I : Finset ℕ) (subI : I ⊆ range b) (dense : b ≤ 2*I.card) (M : Finset Motion) (sizeM : M.card ≤ F)
    (p : ℕ → ℂ) (S : ℕ → Finset Motion)
    (orbit : ∀ i ∈ I, p i ∈ V i ∧ S i ⊆ M ∧ s ≤ J*(S i).card ∧
      Set.InjOn (fun u : Motion => u.act (p i)) (S i) ∧
      (∀ u ∈ S i, u.act (p i) ∈ V i) ∧ Set.InjOn Motion.rot (S i)) :
    ∃ T : Finset ℕ, T ⊆ range b ∧ b ≤ 4*T.card ∧
      ∀ i ∈ T, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ (4*Q^2*J)*A.card ∧ ∃ o : ℂ, ∃ r : ℝ,
        0 < r ∧ ∀ x ∈ A, dist x o=r := by
  let motionSet := M⁻¹*M
  let distinct (i j : ℕ) := Set.InjOn (fun g : Motion => dist (p i) (g.act (p j))) motionSet
  let bad := blockPairs (range b) (fun i j => ¬admissible V k s i j)
  let ambiguous := blockPairs I (fun i j => ¬distinct i j)
  let G := blockPairs I (fun i j => admissible V k s i j ∧ distinct i j)
  let T := G.image Prod.fst
  have pin : Set.InjOn p I := by
    intro i hi j hj eq
    by_contra ne
    exact disjoint_left.mp (dis i (mem_range.mp (subI hi)) j (mem_range.mp (subI hj)) ne)
      (eq ▸ (orbit i hi).1) (orbit j hj).1
  have bis (a d : ℂ) (ne : a≠d) : (I.filter fun i => dist (p i) a=dist (p i) d).card ≤ 2 := by
    apply le_trans _ (line a d ne)
    apply card_le_card_of_injOn p
    · intro i hi
      obtain ⟨mem,eq⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,subI mem,(orbit i mem).1⟩,eq⟩
    · exact pin.mono (by intro i h; exact (mem_filter.mp h).1)
  have motionCap : motionSet.card ≤ F^2 := by
    calc _ ≤ (M⁻¹).card*M.card := card_mul_le
         _ ≤ F^2 := by simpa [pow_two] using Nat.mul_le_mul sizeM sizeM
  have nI : I.card ≤ b := by simpa using card_le_card subI
  have collisions : ambiguous.card ≤ F^4*(3*b) := by
    apply (collision_count I p motionSet pin bis).trans
    have sqCap := Nat.pow_le_pow_left motionCap 2
    exact Nat.mul_le_mul (by simpa [←pow_mul] using sqCap) (Nat.mul_le_mul_left 3 nI)
  have cover : I ×ˢ I ⊆ (T ×ˢ I) ∪ (bad ∪ ambiguous) := by
    intro e h
    by_cases good : admissible V k s e.1 e.2
    · by_cases faithful : distinct e.1 e.2
      · have edge : e ∈ G := mem_blockPairs.mpr ⟨h,good,faithful⟩
        exact mem_union_left _ (mem_product.mpr ⟨mem_image_of_mem _ edge,(mem_product.mp h).2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_blockPairs.mpr ⟨h,faithful⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_blockPairs.mpr
        ⟨product_subset_product subI subI h,good⟩))
  have nT : b ≤ 4*T.card := by
    by_contra! short
    have h := (card_le_card cover).trans (card_union_le ..)
    simp only [card_product] at h
    have extra := card_union_le bad ambiguous
    have use := Nat.mul_le_mul_left I.card (show 4*T.card ≤ b by omega)
    have higher := Nat.mul_le_mul dense dense
    have middle := Nat.mul_le_mul_left I.card dense
    have lower := Nat.mul_le_mul_right I.card (show 4*T.card ≤ 2*I.card by omega)
    change 10000*bad.card < b^2 at few
    have rar := Nat.mul_lt_mul_of_pos_right budget (show 0 < b by omega)
    nlinarith only [h,extra,higher,lower,collisions,few,rar,Nat.zero_le bad.card,Nat.zero_le (F^4*b)]
  have leftOK {e : ℕ×ℕ} (he : e ∈ G) := (mem_product.mp (mem_blockPairs.mp he).1).1
  refine ⟨T,?_,nT,?_⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact subI (leftOK he)
  · intro i hi
    obtain ⟨⟨i',j⟩,edge,rfl⟩ := mem_image.mp hi
    obtain ⟨vertices,good,faithful⟩ := mem_blockPairs.mp edge
    obtain ⟨iMem,jMem⟩ := mem_product.mp vertices
    obtain ⟨_,sm,ss,inject,images,rots⟩ := orbit i' iMem
    obtain ⟨_,tm,ts,_,imT,_⟩ := orbit j jMem
    have cross := relative_count sm tm _ _ _ _ images imT faithful
    obtain ⟨W,sub,size,o,r,sphere⟩ := small_products (S i') (S j) k J Q s qeq posQ posJ room
      ss ts (cross.trans good.2) rots (p i')
    let A := W.image (fun g : Motion => g.act (p i'))
    have pointCount : A.card = W.card := card_image_of_injOn (inject.mono (by exact_mod_cast sub))
    have inSphere : ∀ x ∈ A, dist x o=r := by
      intro x hx
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
      exact sphere g hg
    have more : 1 < A.card := by
      by_contra! one
      rw [pointCount] at one
      have bound := Nat.mul_le_mul_left (4*Q^2*J) one
      omega
    refine ⟨A,?_,pointCount ▸ size,o,r,circle_nonzero more inSphere,inSphere⟩
    intro x hx
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
    exact images g (sub hg)

theorem common_centre (V : ℕ → Finset ℂ) (b k s J Q F C : ℕ)
    (qeq : Q=(k*J)^2) (qp : 0 < Q) (jp : 0 < J) (room : 4096*Q^19*J < s)
    (two : 4*Q^2*J < s) (budget : 100000*F^4 < b) (coll : 200*F^2 ≤ b)
    (separate : C*k^3*(4*Q^2*J)^4 < s)
    (pdz : ∀ (X Y : Finset ℂ) (a d : ℂ) (r t : ℝ), a≠d → 0 < r → 0 < t →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=r) →
      (∀ y ∈ Y, dist y d=t) → X.card^4 ≤ C*(lengths X Y).card^3)
    (few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2)
    (dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j))
    (line : ∀ a d : ℂ, a≠d → (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2)
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b)
    (once : ∀ v : ℂ, v≠0 → ((range b).filter (fun i =>
      ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1)
    (anchor : Anchors V b k s J F) :
    ∃ o : ℂ, ∃ U : Finset ℕ, U ⊆ range b ∧ b ≤ 8*U.card ∧
      ∀ i ∈ U, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ (4*Q^2*J)*A.card ∧ ∃ r : ℝ,
        0 < r ∧ ∀ x ∈ A, dist x o=r := by
  obtain ⟨I,inI,bigI,M,small,p,S,data⟩ := select_motions V b k s J F (by omega)
    coll few locus once anchor
  obtain ⟨T,inT,bigT,circles⟩ := assign_circles V b k s J Q F qeq qp jp room two budget few
    dis line I inI bigI M small p S data
  choose! A inside enough o r positive radius using circles
  let cls i := T.filter (fun j => o i=o j)
  obtain ⟨a,_,largest⟩ := T.exists_max_image (fun i => (cls i).card)
    (card_pos.mp (by omega : 0 < T.card))
  let equal := blockPairs T (fun i j => o i=o j)
  let bad := blockPairs (range b) (fun i j => ¬admissible V k s i j)
  have insideClass {i j} (hi : i ∈ T) (hj : j ∈ T) (ad : admissible V k s i j) : o i=o j := by
    have sub : lengths (A i) (A j) ⊆ lengths (V i) (V j) :=
      image_subset_image (product_subset_product (inside i hi) (inside j hj))
    have dij := dis i (mem_range.mp (inT hi)) j (mem_range.mp (inT hj)) ad.1
    exact distinct_centres_cost separate pdz (enough i hi) (enough j hj)
      (dij.mono (inside i hi) (inside j hj)) (positive i hi) (positive j hj)
      (radius i hi) (radius j hj) ((card_le_card sub).trans ad.2)
  have cover : T ×ˢ T ⊆ equal ∪ bad := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    by_cases good : admissible V k s i j
    · exact mem_union_left _ (mem_blockPairs.mpr ⟨h,insideClass hi hj good⟩)
    · exact mem_union_right _ (mem_blockPairs.mpr ⟨mem_product.mpr ⟨inT hi,inT hj⟩,good⟩)
  have nequal : equal.card ≤ T.card*(cls a).card := by
    rw [show equal=blockPairs T _ from rfl,rows_count]
    exact sum_cap T _ _ largest
  have bigClass : b ≤ 8*(cls a).card := by
    by_contra! tiny
    have gap := Nat.mul_le_mul_left T.card (show 8*(cls a).card ≤ 4*T.card by omega)
    have sq := Nat.pow_le_pow_left bigT 2
    have count := (card_le_card cover).trans (card_union_le ..)
    rw [card_product] at count
    change 10000*bad.card < b^2 at few
    nlinarith only [gap,sq,count,nequal,few,Nat.zero_le bad.card]
  refine ⟨o a,cls a,(filter_subset ..).trans inT,bigClass,?_⟩
  intro i h
  obtain ⟨hi,eq⟩ := mem_filter.mp h
  exact ⟨A i,inside i hi,enough i hi,r i,positive i hi,by rw [eq]; exact radius i hi⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

structure OrderedRadii (P : ℕ → ℂ) (ell n s density : ℕ) where
  L : ℕ
  o : ℂ
  idx : ℕ → ℕ
  R : ℕ → ℝ
  z : ℕ → Circle
  ordered : StrictMonoOn idx (range L : Finset ℕ)
  inside : ∀ i < L, idx i < ell
  polar : ∀ i < L, P (idx i) = o + (R i : ℂ) * (z i : ℂ)
  chain : n ≤ density * L ∧ (changes R L).card * (2*s) ≤ n
  points : (∀ i < L, 0 < R i) ∧ Set.InjOn (fun i => (R i,z i)) (range L : Finset ℕ)

private theorem jumps_of_labels (L b : ℕ) (f : ℕ → ℕ) (R : ℕ → ℝ)
    (incr : Monotone f) (last : f L ≤ b)
    (factor : ∀ i < L, ∀ j < L, f i = f j → R i = R j) : (changes R L).card ≤ b := by
  have count : (changes R L).card =
      ∑ i ∈ range L, if i+1 < L ∧ R i ≠ R (i+1) then 1 else 0 := by
    simpa only [changes,Nat.cast_id] using
      (Finset.natCast_card_filter (R:=ℕ) (fun i => i+1 < L ∧ R i ≠ R (i+1)) (range L))
  rw [count]
  apply le_trans _ ((Finset.sum_range_tsub incr L).le.trans ((Nat.sub_le ..).trans last))
  apply sum_le_sum
  intro i hi
  split_ifs with jump
  · have ne : f i ≠ f (i+1) := fun h => jump.2 (factor i (mem_range.mp hi) (i+1) jump.1 h)
    have strict := lt_of_le_of_ne (show f i ≤ f (i+1) from incr (Nat.le_succ i)) ne
    exact Nat.sub_pos_of_lt strict
  · exact Nat.zero_le _

theorem ordered_radii (P : ℕ → ℂ) (ell n s b G C : ℕ) (hs : 0 < s)
    (full : b*(2*s) ≤ ell) (ambient : ell ≤ n) (density : n ≤ C*(b*s))
    (hinj : Set.InjOn P (range ell : Finset ℕ))
    (V : ℕ → Finset ℂ) (within : ∀ i < b, V i ⊆ (block (2*s) i).image P)
    (o : ℂ) (U : Finset ℕ) (sU : U ⊆ range b) (cU : b ≤ 8*U.card)
    (assigned : ∀ i ∈ U, ∃ A : Finset ℂ, A ⊆ V i ∧ s ≤ G*A.card ∧ ∃ r : ℝ,
      0 < r ∧ ∀ x ∈ A, dist x o=r) : Nonempty (OrderedRadii P ell n s (8*C*G)) := by
  choose! A subA size rad positive radial using assigned
  let label (m : ℕ) := m / (2*s)
  let selected := (range ell).filter (fun m => label m ∈ U ∧ dist (P m) o = rad (label m))
  have row (i : ℕ) (hi : i ∈ U) :
      (A i).card ≤ (selected.filter (fun m => label m = i)).card := by
    apply card_le_card_of_surjOn P
    intro x hx
    obtain ⟨m,hm,pm⟩ := mem_image.mp (within i (mem_range.mp (sU hi)) (subA i hi hx))
    have bounds := mem_Ico.mp hm
    have qi : label m = i := Nat.div_eq_of_lt_le bounds.1 bounds.2
    have ml := bounds.2.trans_le ((Nat.mul_le_mul_right (2*s)
      (show i+1 ≤ b from mem_range.mp (sU hi))).trans full)
    have selected_m : m ∈ selected := by
      apply mem_filter.mpr
      exact ⟨mem_range.mpr ml,qi.symm ▸ hi,by rw [qi,pm]; exact radial i hi x hx⟩
    exact ⟨m,mem_filter.mpr ⟨selected_m,qi⟩,pm⟩
  have covers : selected.card = ∑ i ∈ U, (selected.filter (label · = i)).card :=
    card_eq_sum_card_fiberwise fun _ h => (mem_filter.mp h).2.1
  have mass : U.card*s ≤ G*selected.card := by
    rw [covers,mul_sum]
    simpa using sum_le_sum (fun i hi => (size i hi).trans (Nat.mul_le_mul_left G (row i hi)))
  let e := selected.orderEmbOfFin (rfl : selected.card=selected.card)
  let idx (i : ℕ) := if h : i < selected.card then e ⟨i,h⟩ else ell
  have index {i : ℕ} (h : i < selected.card) : idx i ∈ selected := by
    simpa only [idx,dif_pos h,e] using selected.orderEmbOfFin_mem rfl ⟨i,h⟩
  have strict : StrictMonoOn idx (range selected.card : Finset ℕ) := by
    intro i hi j hj ij
    simp only [idx,dif_pos (mem_range.mp hi),dif_pos (mem_range.mp hj)]
    exact e.strictMono (show (⟨i,mem_range.mp hi⟩ : Fin selected.card) < ⟨j,mem_range.mp hj⟩ from ij)
  let rank (i : ℕ) := if i < selected.card then label (idx i) else b
  have bounded {i} (hi : i < selected.card) : label (idx i) < b :=
    mem_range.mp (sU (mem_filter.mp (index hi)).2.1)
  have inc : Monotone rank := by
    intro i j ij
    by_cases hj : j < selected.card
    · have hi := ij.trans_lt hj
      simp only [rank,if_pos hi,if_pos hj]
      exact Nat.div_le_div_right (strict.monotoneOn (mem_range.mpr hi) (mem_range.mpr hj) ij)
    · simp only [rank,if_neg hj]
      split_ifs with hi
      · exact (bounded hi).le
      · exact le_rfl
  let R (i : ℕ) := dist (P (idx i)) o
  let z (i : ℕ) := Circle.exp (Complex.arg (P (idx i)-o))
  have polar (i : ℕ) : P (idx i) = o+(R i:ℂ)*(z i:ℂ) := by
    have identity := Complex.norm_mul_exp_arg_mul_I (P (idx i) - o)
    change P (idx i) = o + (dist (P (idx i)) o : ℂ) * ↑(Circle.exp (Complex.arg (P (idx i)-o)))
    rw [dist_eq_norm]
    exact (eq_add_of_sub_eq' (by simpa using identity.symm))
  have radius {i} (hi : i < selected.card) : R i = rad (label (idx i)) := (mem_filter.mp (index hi)).2.2
  have lim {i} (hi : i < selected.card) := (mem_filter.mp (index hi)).1
  refine ⟨⟨selected.card,o,idx,R,z,strict,(fun _ hi => mem_range.mp (lim hi)),
    (fun i _ => polar i),⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · calc n ≤ C*((8*U.card)*s) := density.trans (Nat.mul_le_mul_left C (Nat.mul_le_mul_right s cU))
         _ = 8*C*(U.card*s) := by ring
         _ ≤ 8*C*(G*selected.card) := Nat.mul_le_mul_left _ mass
         _ = _ := by ring
  · apply (Nat.mul_le_mul_right (2*s) (jumps_of_labels _ b rank R inc (by simp [rank]) ?_)).trans
      (full.trans ambient)
    intro i hi j hj h
    rw [radius hi,radius hj]
    exact congrArg rad (by simpa only [rank,if_pos hi,if_pos hj] using h)
  · intro i hi
    rw [radius hi]
    exact positive _ (mem_filter.mp (index hi)).2.1
  · intro i hi j hj eq
    apply strict.injOn hi hj
    apply hinj (lim (mem_range.mp hi)) (lim (mem_range.mp hj))
    rw [polar i,polar j,Prod.mk.inj eq |>.1,Prod.mk.inj eq |>.2]

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

structure BlockInputs (P : ℕ → ℂ) (ell n s b k J F : ℕ) (V : ℕ → Finset ℂ) : Prop where

  full : b*(2*s) ≤ ell
  ambient : ell ≤ n
  density : n ≤ 72*(b*s)
  injective : Set.InjOn P (range ell : Finset ℕ)
  within : ∀ i < b, V i ⊆ (block (2*s) i).image P

  few : 10000*(blockPairs (range b) (fun i j => ¬admissible V k s i j)).card < b^2

  dis : ∀ i < b, ∀ j < b, i≠j → Disjoint (V i) (V j)
  line : ∀ a d : ℂ, a ≠ d →
    (((range b).biUnion V).filter (fun x => dist x a=dist x d)).card ≤ 2

  locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
    200*F*((range b).filter (fun i => ∃ x ∈ V i, f.atPoint x=0)).card ≤ b

  once : ∀ v : ℂ, v ≠ 0 → ((range b).filter (fun i =>
    ∃ x ∈ V i, ∃ y ∈ V i, x-y=v)).card ≤ 1

  anchors : Anchors V b k s J F

theorem section7 {P ell n s b k J F V Q C}
    (H : BlockInputs P ell n s b k J F V)
    (hQ : Q=(k*J)^2) (hq : 0 < Q) (hJ : 0 < J) (large : 4096*Q^19*J < s)
    (two : 4*Q^2*J < s) (budget : 100000*F^4 < b) (budget₂ : 200*F^2 ≤ b)
    (pdzRoom : C*k^3*(4*Q^2*J)^4 < s)
    (pdz : ∀ (X Y : Finset ℂ) (a d : ℂ) (r t : ℝ), a≠d → 0 < r → 0 < t →
      Disjoint X Y → X.card=Y.card → (∀ x ∈ X, dist x a=r) →
      (∀ y ∈ Y, dist y d=t) → X.card^4 ≤ C*(lengths X Y).card^3) :
    Nonempty (OrderedRadii P ell n s (8*72*(4*Q^2*J))) := by
  have lift (o : ℂ) (U : Finset ℕ) (contained : U ⊆ range b) (mass : b ≤ 8*U.card) :=
    ordered_radii P ell n s b (4*Q^2*J) 72 (by omega) H.full H.ambient H.density H.injective
      V H.within o U contained mass
  obtain ⟨o,U,contained,mass,data⟩ := common_centre V b k s J Q F C hQ hq hJ large two
    budget budget₂ pdzRoom pdz H.few H.dis H.line H.locus H.once H.anchors
  exact lift o U contained mass data

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def distanceRank (X : Finset ℂ) (d : ℝ) := ((distances X).filter (·≤d)).card

theorem rank_mono (X : Finset ℂ) : Monotone (distanceRank X) := by
  intro d e order
  exact card_le_card (fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1,le_trans (mem_filter.mp hx).2 order⟩)

theorem rank_inj (X : Finset ℂ) : Set.InjOn (distanceRank X) (lengths X X) := by
  apply StrictMonoOn.injOn
  intro d hd e he lt
  obtain ⟨p,hp,eq⟩ := mem_image.mp hd
  have positive : 0 < e := lt_of_le_of_lt (eq ▸ dist_nonneg) lt
  have mem : e ∈ distances X := mem_erase.mpr ⟨positive.ne',he⟩
  apply card_lt_card
  refine (ssubset_iff_of_subset (fun x hx => mem_filter.mpr
    ⟨(mem_filter.mp hx).1,le_trans (mem_filter.mp hx).2 lt.le⟩)).mpr ?_
  exact ⟨e,mem_filter.mpr ⟨mem,le_rfl⟩,fun h => lt.not_ge (mem_filter.mp h).2⟩

structure RankTable (L m : ℕ) where
  atCell : ℕ → ℕ → ℕ
  bound : ∀ i j, atCell i j ≤ m
  symm : ∀ i j, atCell i j=atCell j i
  right : ∀ i j k, i ≤ j → j ≤ k → k < L → atCell i j ≤ atCell i k
  left : ∀ i j k, i ≤ j → j ≤ k → k < L → atCell k j ≤ atCell k i

def AcuteChain.tableOf {X} (H : AcuteChain X) : RankTable H.ell (distances X).card where
  atCell i j := distanceRank X (dist (H.P i) (H.P j))
  bound _ _ := card_filter_le ..
  symm i j := by rw [dist_comm]
  right i j k ij jk lim := by
    rcases lt_or_eq_of_le jk with lt | rfl
    · exact rank_mono _ (H.far_right ij lt lim).le
    · rfl
  left i j k ij jk lim := by
    rcases lt_or_eq_of_le ij with lt | rfl
    · exact rank_mono _ (H.far_left lt jk lim).le
    · rfl

namespace RankTable
variable {L m : ℕ} (H : RankTable L m)

def labels (A B : Finset ℕ) := (A ×ˢ B).image (fun p => H.atCell p.1 p.2)

private def down (i j : ℕ) := m - H.atCell i (min i j)
private def up (i j : ℕ) := H.atCell i (max i (min (L-1) j))

def step (i j : ℕ) :=
  (H.down i (j+1)-H.down i j) + (H.up i (j+1)-H.up i j)

def weight (p : ℕ×ℕ) := H.step p.1 p.2 + H.step p.2 p.1

private theorem monotones (i : ℕ) (hi : i < L) : Monotone (H.down i) ∧ Monotone (H.up i) := by
  constructor
  · intro a b ab
    exact Nat.sub_le_sub_left (H.left _ _ i (min_le_min_left _ ab) (min_le_left ..) hi) _
  · intro a b ab
    exact H.right i _ _ (le_max_left ..) (max_le_max_left _ (min_le_min_left _ ab))
      (max_lt hi ((min_le_left ..).trans_lt (by omega)))

private theorem interval_increment (g : ℕ → ℕ) (mono : Monotone g) {a b : ℕ} (ab : a ≤ b) :
    (∑ j ∈ Ico a b, (g (j+1)-g j)) = g b-g a := by
  induction b,ab using Nat.le_induction with
  | base => simp
  | succ b ab ih =>
    rw [sum_Ico_succ_top ab,ih]
    have lo := mono ab
    have hi : g b ≤ g (b+1) := mono (Nat.le_succ b)
    omega

private theorem balance {i j : ℕ} (hj : j < L) :
    H.atCell i j + H.down i j + H.atCell i i = m + H.up i j := by
  have clip : min (L-1) j=j := min_eq_right (by omega)
  rcases le_total i j with ij | ji
  · simp only [up,down,clip,min_eq_left ij,max_eq_right ij]
    have h := H.bound i i; omega
  · simp only [up,down,clip,min_eq_right ji,max_eq_left ji]
    have h := H.bound i j; omega

private theorem row_total {i : ℕ} (hi : i < L) :
    ∑ j ∈ range L, H.step i j ≤ 2*m := by
  obtain ⟨downMono,upMono⟩ := H.monotones i hi
  simp only [step,sum_add_distrib,sum_range_tsub downMono,sum_range_tsub upMono]
  unfold down up
  have h := H.bound i (max i (min (L-1) L))
  omega

theorem variation : ∑ p ∈ range L ×ˢ range L, H.weight p ≤ 4*L*m := by
  have rows : (∑ i ∈ range L, ∑ j ∈ range L,H.step i j) ≤ L*(2*m) :=
    by simpa using sum_le_sum (fun i hi => H.row_total (mem_range.mp hi))
  simp only [weight,sum_add_distrib,sum_product]
  rw [sum_comm (f:=fun i j => H.step j i)]
  calc
    _ ≤ L*(2*m) + L*(2*m) := add_le_add rows rows
    _ = _ := by ring

theorem row_range {i a b l u : ℕ} (hi : i < L) (ha : l ≤ a) (hab : a ≤ b) (hb : b < u) (lim : u ≤ L) :
    H.atCell i b ≤ H.atCell i a + ∑ j ∈ Ico l u,H.step i j ∧
    H.atCell i a ≤ H.atCell i b + ∑ j ∈ Ico l u,H.step i j := by
  have small : (∑ j ∈ Ico a b,H.step i j) ≤ ∑ j ∈ Ico l u,H.step i j :=
    sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha hb.le) (fun _ _ _ => Nat.zero_le _)
  obtain ⟨downMono,upMono⟩ := H.monotones i hi
  have exactStep : (∑ j ∈ Ico a b,H.step i j) =
      (H.down i b-H.down i a) + (H.up i b-H.up i a) := by
    simp only [step,sum_add_distrib,interval_increment _ downMono hab,interval_increment _ upMono hab]
  rw [exactStep] at small
  have va := H.balance (i:=i) (j:=a) (by omega)
  have vb := H.balance (i:=i) (j:=b) (by omega)
  have d := downMono hab; have e := upMono hab
  omega

end RankTable

theorem rank_labels {X} (H : AcuteChain X) {I J : Finset ℕ} (si : I ⊆ range H.ell)
    (sj : J ⊆ range H.ell) :
    (H.tableOf.labels I J).card=(lengths (I.image H.P) (J.image H.P)).card := by
  let A := lengths (I.image H.P) (J.image H.P)
  have subImage (T : Finset ℕ) (q : T ⊆ range H.ell) : T.image H.P ⊆ X := by
    intro p hp; obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    exact H.mem _ (mem_range.mp (q hk))
  have sub : A ⊆ lengths X X := image_subset_image
    (product_subset_product (subImage _ si) (subImage _ sj))
  have eq : H.tableOf.labels I J = A.image (distanceRank X) := by
    ext label
    simp only [RankTable.labels,A,lengths,mem_image,mem_product,Prod.exists,AcuteChain.tableOf]
    aesop
  rw [eq,card_image_of_injOn ((rank_inj X).mono sub)]

end
end Erdos132
end

section

namespace Erdos132.RankTable
open Finset
noncomputable section
open Classical

variable {L m : ℕ}

private theorem nested_value (T : RankTable L m) {a x y b : ℕ}
    (ax : a ≤ x) (xy : x ≤ y) (yb : y ≤ b) (h : b < L) : T.atCell x y ≤ T.atCell a b := by
  have up := T.right x y b xy yb h
  have down := T.left a x b ax (xy.trans yb) h
  exact up.trans (by simpa only [T.symm b x,T.symm b a] using down)

private theorem margin_sum {f : ℕ → ℕ} {w a : ℕ} (Q : Finset ℕ)
    (inside : ∀ t < w, a+t ∈ Q) : (∑ t ∈ range w, f (a+t)) ≤ ∑ i ∈ Q, f i := by
  let J := (range w).image (a+·)
  have sub : J ⊆ Q := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact inside _ (mem_range.mp ht)
  have eq : ∑ j ∈ J, f j = ∑ t ∈ range w, f (a+t) :=
    sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)
  exact eq.ge.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))

private theorem crossing (T : RankTable L m) (w a b : ℕ)
    (apart : a+3*w ≤ b) (lim : b+3*w ≤ L) :
    w*((T.labels (Ico (a+w) (a+2*w)) (Ico (b+w) (b+2*w))).card-1) ≤
      ∑ p ∈ Ico a (a+3*w) ×ˢ Ico b (b+3*w), T.weight p := by
  let A := Ico a (a+3*w)
  let B := Ico b (b+3*w)
  let Z := T.labels (Ico (a+w) (a+2*w)) (Ico (b+w) (b+2*w))
  let h (t : ℕ) := ∑ j ∈ B, T.step (a+t) j
  let v (t : ℕ) := ∑ i ∈ A, T.step (b+t) i
  have slice (t : ℕ) (ht : t ∈ range w) : Z.card-1 ≤ h t + v t := by
    have tw := mem_range.mp ht
    let lo := T.atCell (a+2*w+t) (b+t)
    let hi := T.atCell (a+t) (b+2*w+t)
    have sub : Z ⊆ Icc lo hi := by
      intro r hr
      obtain ⟨⟨x,y⟩,indices,rfl⟩ := mem_image.mp hr
      obtain ⟨hx,hy⟩ := mem_product.mp indices
      obtain ⟨xa,xb⟩ := mem_Ico.mp hx
      obtain ⟨ya,yb⟩ := mem_Ico.mp hy
      apply mem_Icc.mpr
      exact ⟨nested_value T (by omega) (by omega) (by omega) (by omega),
        nested_value T (by omega) (by omega) (by omega) (by omega)⟩
    have size := card_le_card sub
    rw [Nat.card_Icc] at size
    have hor := (T.row_range (i:=a+t) (a:=b+t) (b:=b+2*w+t) (l:=b) (u:=b+3*w)
      (by omega) (by omega) (by omega) (by omega) lim).1
    have ver := (T.row_range (i:=b+t) (a:=a+t) (b:=a+2*w+t) (l:=a) (u:=a+3*w)
      (by omega) (by omega) (by omega) (by omega) (by omega)).2
    rw [T.symm (b+t) (a+t),T.symm (b+t) (a+2*w+t)] at ver
    dsimp only [h,v,hi,lo,A,B] at *
    omega
  have sumSlices := sum_le_sum slice
  simp only [sum_const,card_range,nsmul_eq_mul,sum_add_distrib] at sumSlices
  have horizontal := margin_sum (f:=fun i => ∑ j ∈ B, T.step i j) (w:=w) (a:=a) A
    (fun t ht => mem_Ico.mpr ⟨by omega,by omega⟩)
  have vertical := margin_sum (f:=fun j => ∑ i ∈ A, T.step j i) (w:=w) (a:=b) B
    (fun t ht => mem_Ico.mpr ⟨by omega,by omega⟩)
  apply sumSlices.trans
  have charge := Nat.add_le_add horizontal vertical
  change _ ≤ ∑ p ∈ A ×ˢ B, (T.step p.1 p.2 + T.step p.2 p.1)
  simpa only [sum_add_distrib,sum_product] using
    (charge.trans_eq (congrArg (fun u => (∑ i ∈ A, ∑ j ∈ B,T.step i j) + u) sum_comm))

private theorem margin_eq {i w L : ℕ} (hi : 0 < i) (hw : 0 < w) (bound : (i+2)*w ≤ L) :
    pad L w i = Ico ((i-1)*w) ((i+2)*w) := by
  ext j
  simp only [pad,mem_filter,mem_range,mem_Ico]
  have low : (i-1)*w ≤ j ↔ i-1 ≤ j/w := (Nat.le_div_iff_mul_le hw).symm
  have high : j < (i+2)*w ↔ j/w < i+2 := (Nat.div_lt_iff_lt_mul hw).symm
  omega

private theorem side (T : RankTable L m) {w i j : ℕ} (hw : 0 < w) (hi : 0 < i) (hj : 0 < j)
    (ei : (i+2)*w ≤ L) (ej : (j+2)*w ≤ L) (sep : i+3 ≤ j) :
    w*((T.labels (block w i) (block w j)).card-1) ≤
      ∑ q ∈ pad L w i ×ˢ pad L w j,T.weight q := by
  have span (t : ℕ) (ht : 0 < t) (k : ℕ) : (t-1)*w+(k+1)*w=(t+k)*w := by
    rw [← Nat.add_mul]; congr 1; omega
  have bound : (i-1)*w+3*w ≤ (j-1)*w := by
    rw [span i hi 2]
    exact Nat.mul_le_mul_right _ (by omega)
  have last : (j-1)*w+3*w ≤ L := by simpa only [span j hj 2] using ej
  have cut := crossing T w ((i-1)*w) ((j-1)*w) bound last
  rw [margin_eq hi hw ei,margin_eq hj hw ej]
  have first (t : ℕ) (ht : 0 < t) : (t-1)*w+w=t*w := by
    simpa using span t ht 0
  simpa only [block,first i hi,first j hj,span i hi 1,span i hi 2,span j hj 1,span j hj 2] using cut

theorem corner (T : RankTable L m) {w i j : ℕ} (hw : 0 < w) (hi : 0 < i) (hj : 0 < j)
    (ei : (i+2)*w ≤ L) (ej : (j+2)*w ≤ L) (sep : i+3 ≤ j ∨ j+3 ≤ i) :
    w*((T.labels (block w i) (block w j)).card-1) ≤
      ∑ q ∈ pad L w i ×ˢ pad L w j,T.weight q := by
  rcases sep with fwd|rev
  · exact side T hw hi hj ei ej fwd
  · have transpose (A B : Finset ℕ) : T.labels A B ⊆ T.labels B A := by
      intro r hr
      obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp hr
      obtain ⟨hx,hy⟩ := mem_product.mp pair
      exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,T.symm ..⟩
    have swapped := side T hw hj hi ej ei rev
    apply (Nat.mul_le_mul_left w (Nat.sub_le_sub_right (card_le_card (transpose _ _)) 1)).trans
    apply swapped.trans_eq
    rw [sum_product,sum_product,sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => Nat.add_comm ..))

end
end Erdos132.RankTable
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem in_outer_block {s i j : ℕ} (hj : j ∈ block s (2*i)) :
    j ∈ block (2*s) i := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  exact mem_Ico.mpr ⟨by simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using lo,
    hi.trans_le (by nlinarith only [Nat.zero_le s])⟩

private theorem recover_block {s i j : ℕ} (hj : j ∈ block s (2*i)) : j / (2*s) = i :=
  let h := mem_Ico.mp (in_outer_block hj)
  Nat.div_eq_of_lt_le h.1 h.2

theorem central_within (P : ℕ → ℂ) (s i : ℕ) :
    central P s i ⊆ (block (2*s) i).image P :=
  image_subset_image (fun _ hm => in_outer_block hm)

private theorem index_with_displacement {P : ℕ → ℂ} {s i : ℕ} {v : ℂ}
    (hit : ∃ x ∈ central P s i, ∃ y ∈ central P s i, x-y=v) :
    ∃ a ∈ block s (2*i), ∃ b ∈ block s (2*i), P b - P a = v := by
  obtain ⟨x,hx,y,hy,h⟩ := hit
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  exact ⟨a,ha,b,hb,h⟩

theorem chord_once {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s) ≤ H.ell)
    (v : ℂ) (nz : v≠0) :
    ((range b).filter (fun i => ∃ x ∈ central H.P s i, ∃ y ∈ central H.P s i, x-y=v)).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨gi,vi⟩ := mem_filter.mp hi
  obtain ⟨gj,vj⟩ := mem_filter.mp hj
  obtain ⟨a,ha,c,hc,eqi⟩ := index_with_displacement vi
  obtain ⟨d,hd,e,he,eqj⟩ := index_with_displacement vj
  have ne : a ≠ c := by rintro rfl; simp_all
  have pair := RarePlane.chord_unique H.reMono
    (fun _ _ _ _ _ last ij jk => H.turn _ _ _ ij jk (mem_range.mp last))
    (central_inside (mem_range.mp gi) full ha) (central_inside (mem_range.mp gi) full hc)
    (central_inside (mem_range.mp gj) full hd) (central_inside (mem_range.mp gj) full he)
    ne (eqi.trans eqj.symm)
  exact (recover_block ha).symm.trans ((congrArg (fun k => k/(2*s)) pair.1).trans (recover_block hd))

theorem central_indices {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s) ≤ H.ell)
    (p : ℂ → Prop) :
    (((range b).biUnion (central H.P s)).filter p).card ≤
      ((range H.ell).filter (fun i => p (H.P i))).card := by
  apply card_le_card_of_surjOn H.P
  intro x hx
  obtain ⟨hx,px⟩ := mem_filter.mp hx
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact ⟨j,mem_filter.mpr ⟨central_inside (mem_range.mp hi) full hj,px⟩,rfl⟩

theorem central_bisector {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s) ≤ H.ell)
    (a d : ℂ) (diff : a≠d) :
    (((range b).biUnion (central H.P s)).filter (fun x => dist x a=dist x d)).card ≤ 2 := by
  let A := a.re-d.re
  let B := a.im-d.im
  let C := (d.re^2+d.im^2-a.re^2-a.im^2)/2
  have nonzero : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    exact diff (Complex.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  apply (central_indices H s b full _).trans
  apply le_trans _ (H.line_count A B C nonzero)
  apply card_le_card
  intro i hi
  obtain ⟨mem,equal⟩ := mem_filter.mp hi
  have squares : euclidSq (H.P i) a = euclidSq (H.P i) d := by rw [euclidSq_eq,euclidSq_eq,equal]
  refine mem_filter.mpr ⟨mem,?_⟩
  dsimp [A,B,C]
  unfold euclidSq at squares
  linear_combination -squares/2

theorem hit_indices {X} (H : AcuteChain X) (s b : ℕ) (full : b*(2*s) ≤ H.ell) (f : Quad) :
    ((range b).filter (fun i => ∃ x ∈ central H.P s i, f.atPoint x=0)).card ≤
      ((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card := by
  apply card_le_card_of_surjOn (fun t : ℕ => t/(2*s))
  intro i hi
  obtain ⟨mem,x,hx,zero⟩ := mem_filter.mp hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ⟨j,mem_filter.mpr ⟨central_inside (mem_range.mp mem) full hj,zero⟩,recover_block hj⟩

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem window_cover (L s : ℕ) (I : Finset (ℕ×ℕ)) (cost : ℕ×ℕ → ℕ) :
    (∑ e ∈ I, ∑ p ∈ pad L s (2*e.1) ×ˢ pad L s (2*e.2), cost p) ≤
      4*∑ p ∈ range L ×ˢ range L, cost p := by
  apply weighted_cover I (range L ×ˢ range L) _ cost 4
  · exact fun _ _ => product_subset_product (filter_subset ..) (filter_subset ..)
  · intro p _
    let span (n : ℕ) := Icc ((n/s)/2) ((n/s)/2+1)
    have width (n : ℕ) : (span n).card = 2 := by simp only [span,Nat.card_Icc]; omega
    have hit {n j : ℕ} (h : n ∈ pad L s (2*j)) : j ∈ span n := by
      obtain ⟨_,lower,upper⟩ := mem_filter.mp h
      apply mem_Icc.mpr
      omega
    have cover : (I.filter fun e => p ∈ pad L s (2*e.1) ×ˢ pad L s (2*e.2)) ⊆
        span p.1 ×ˢ span p.2 := by
      intro e he
      rcases mem_product.mp (mem_filter.mp he).2 with ⟨a,b⟩
      exact mem_product.mpr ⟨hit a,hit b⟩
    have charge : (I.filter fun e => p ∈ pad L s (2*e.1) ×ˢ pad L s (2*e.2)).card ≤ 4 :=
      (card_le_card cover).trans (by simp [width])
    convert charge using 2; ext; simp

private theorem edge_strip (b : ℕ) (S : Finset (ℕ×ℕ))
    (inGrid : S ⊆ range b ×ˢ range b)
    (strip : ∀ p ∈ S, p.1=0 ∨ p.2=0 ∨ (p.1 ≤ p.2+1 ∧ p.2 ≤ p.1+1)) :
    S.card ≤ 5*b := by
  let band := blockPairs (range b) fun i j => i ≤ j+1 ∧ j ≤ i+1
  let axis := ({0}:Finset ℕ) ×ˢ range b ∪ range b ×ˢ ({0}:Finset ℕ)
  have cover : S ⊆ band ∪ axis := by
    intro p hp
    obtain ⟨a,c⟩ := mem_product.mp (inGrid hp)
    rcases strip p hp with l | r | t
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr l,c⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨a,mem_singleton.mpr r⟩))
    · exact mem_union_left _ (mem_blockPairs.mpr ⟨inGrid hp,t⟩)
  have bandCap : band.card ≤ b*3 := by
    rw [show band=blockPairs (range b) _ from rfl,rows_count]
    apply le_trans _ (by simp : (range b).card*3 ≤ b*3)
    apply sum_cap
    intro i _
    have bound : (Icc (i-1) (i+1)).card ≤ 3 := by rw [Nat.card_Icc]; omega
    apply le_trans (card_le_card ?_) bound
    intro j h
    obtain ⟨_,l,r⟩ := (@Finset.mem_filter ℕ (fun j => i ≤ j+1 ∧ j ≤ i+1)
      (fun _ => Classical.propDecidable _) (range b) j).mp h
    exact mem_Icc.mpr ⟨by omega,r⟩
  have axisCap : axis.card ≤ b+b := by
    simpa [axis] using (card_union_le (({0}:Finset ℕ) ×ˢ range b) (range b ×ˢ ({0}:Finset ℕ)))
  have pairCap := (card_le_card cover).trans (card_union_le ..)
  omega

theorem early_budget_of_density {X} (H : AcuteChain X) (s b k D : ℕ)
    (hs : 0 < s) (hb : 100000 < b) (scale : 720000*D^2 ≤ k) (hk : 0 < k)
    (full : b*(2*s) ≤ H.ell) (lengthCap : H.ell ≤ D*(b*s))
    (rankCap : (distances X).card ≤ D*(b*s)) :
    10000*(blockPairs (range b) (fun i j => ¬admissible (central H.P s) k s i j)).card < b^2 := by
  let bad := blockPairs (range b) fun i j => ¬admissible (central H.P s) k s i j
  let mid (p : ℕ×ℕ) := 0 < p.1 ∧ 0 < p.2 ∧ (p.1+2 ≤ p.2 ∨ p.2+2 ≤ p.1)
  let I := bad.filter mid
  have grid : bad ⊆ range b ×ˢ range b := fun _ h => (mem_blockPairs.mp h).1
  have fringe : (bad \ I).card ≤ 5*b := by
    apply edge_strip b _ (sdiff_subset.trans grid)
    intro p hp
    have nm : ¬mid p := fun h => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    dsimp only [mid] at nm
    omega
  let W (p : ℕ×ℕ) := ∑ x ∈ pad H.ell s (2*p.1) ×ˢ pad H.ell s (2*p.2), H.tableOf.weight x
  have fits {i : ℕ} (hi : i ∈ range b) : (2*i+2)*s ≤ H.ell := by
    have h := mem_range.mp hi
    have c := Nat.mul_le_mul_right s (show 2*i+2 ≤ 2*b by omega)
    nlinarith only [full,c]
  have chargePair (p : ℕ×ℕ) (hp : p ∈ I) : s*(k*s) ≤ W p := by
    obtain ⟨badPair,wind⟩ := mem_filter.mp hp
    obtain ⟨ab,ng⟩ := mem_blockPairs.mp badPair
    obtain ⟨a,b'⟩ := mem_product.mp ab
    obtain ⟨left,right,far⟩ := wind
    have n : k*s < (lengths (central H.P s p.1) (central H.P s p.2)).card :=
      Nat.lt_of_not_ge (fun lim => ng ⟨by omega,lim⟩)
    have dim := rank_labels H (central_inside (mem_range.mp a) full) (central_inside (mem_range.mp b') full)
    change (H.tableOf.labels (block s (2*p.1)) (block s (2*p.2))).card =
      (lengths (central H.P s p.1) (central H.P s p.2)).card at dim
    have charge := H.tableOf.corner hs (by omega : 0 < 2*p.1) (by omega : 0 < 2*p.2)
      (fits a) (fits b') (by omega)
    rw [dim] at charge
    exact (Nat.mul_le_mul_left s (by omega)).trans charge
  have gross := (sum_floor I W _ chargePair).trans (window_cover H.ell s I H.tableOf.weight)
  have budget := Nat.mul_le_mul lengthCap rankCap
  have variance := H.tableOf.variation
  have count : I.card*k*s^2 ≤ 16*(D*(b*s))^2 := by nlinarith only [gross,budget,variance]
  have small : 20000*I.card ≤ b^2 := by
    apply Nat.le_of_mul_le_mul_right (c:=k*s^2) _ (by positivity)
    have room := Nat.mul_le_mul_right ((b*s)^2) scale
    nlinarith only [Nat.mul_le_mul_left 20000 count,room,Nat.zero_le (D^2*(b*s)^2)]
  have split := card_sdiff_add_card_eq_card (show I ⊆ bad from filter_subset ..)
  change 10000*bad.card < b^2
  nlinarith only [split,fringe,small,Nat.mul_lt_mul_of_pos_right hb (show 0 < b by omega)]

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem popular_observer {α β : Type*} [DecidableEq β]
    (B : Finset α) (V : Finset β) (F : α → Finset β) {s k J : ℕ}
    (pop : B.card=s) (nonzero : 0 < s) (room : 2*J^2 < s) (large : k+1 ≤ J)
    (labels : V.card ≤ k*s) (sub : ∀ p ∈ B, F p ⊆ V) (uniform : ∀ p ∈ B, (F p).card=s) :
    ∃ p ∈ B, s ≤ J*(B.filter fun q => 3 ≤ (F p ∩ F q).card).card := by
  let N p := B.filter fun q => 3 ≤ (F p ∩ F q).card
  obtain ⟨p,hp,maximum⟩ := B.exists_max_image (fun p => (N p).card)
    (card_pos.mp (pop.trans_gt nonzero))
  let d := (N p).card
  let hit (a : α) (t : β) : ℕ := if t ∈ F a then 1 else 0
  let deg (t : β) := ∑ a ∈ B, hit a t
  have mass : ∑ t ∈ V, deg t = s*s := by
    unfold deg
    rw [sum_comm]
    have row (a) (ha : a ∈ B) : ∑ t ∈ V, hit a t = s := by
      simpa [hit,←card_eq_sum_ones,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub a ha)] using uniform a ha
    simpa [pop] using sum_congr rfl row
  have inter (a b : α) (ha : a ∈ B) :
      ∑ t ∈ V, hit a t * hit b t = (F a ∩ F b).card := by
    have indicator (t : β) : hit a t*hit b t = if t ∈ F a ∩ F b then 1 else 0 := by
      by_cases x : t ∈ F a <;> by_cases y : t ∈ F b <;> simp [hit,x,y]
    simp only [indicator,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (inter_subset_left.trans (sub a ha)),Nat.cast_id]
  have energy : (∑ t ∈ V, deg t ^ 2) = ∑ a ∈ B, ∑ b ∈ B, (F a ∩ F b).card := by
    simp only [deg,pow_two,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    exact sum_congr rfl (fun b _ => by simpa only [Nat.mul_comm] using inter a b ha)
  have each (a) (ha : a ∈ B) : (∑ b ∈ B, (F a ∩ F b).card) ≤ s*(2+d) := by
    have upper (b) (_ : b ∈ B) : (F a ∩ F b).card ≤ 2 + (if 3 ≤ (F a ∩ F b).card then s else 0) := by
      have h := (card_le_card (inter_subset_left : F a ∩ F b ⊆ F a)).trans_eq (uniform a ha)
      split <;> omega
    have h := sum_le_sum upper
    have eq : (∑ b ∈ B, if 3 ≤ (F a ∩ F b).card then s else 0) = (N a).card*s := by
      rw [←sum_filter]; simp [N]
    rw [sum_add_distrib,eq] at h
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,pop] at h
    have cap := Nat.mul_le_mul_right s (maximum a ha)
    change (N a).card*s ≤ d*s at cap
    nlinarith only [cap,h]
  have cs := sq_sum_le_card_mul_sum_sq (s:=V) (f:=deg)
  rw [mass,energy] at cs
  have total := Nat.mul_le_mul labels (sum_cap B _ _ each)
  rw [pop] at total
  have reduced : s ≤ k*(2+d) := by
    apply Nat.le_of_mul_le_mul_right (c:=s^3) _ (by positivity)
    nlinarith only [cs,total]
  refine ⟨p,hp,?_⟩
  change s ≤ J*d
  by_contra! bad
  have kd := Nat.mul_le_mul_right d large
  have dsmall : d < 2*k := by nlinarith only [kd,reduced,bad]
  have h := Nat.mul_le_mul_left k dsmall.le
  have h' := Nat.mul_le_mul large large
  nlinarith only [h,h',room,reduced,Nat.zero_le k]

theorem section6 {V b s k J F} (H : OrderedSamples V b s) (hs : 0 < s) (slots : 2*s^6 ≤ F)
    (buffer : k+1 ≤ J) (big : 2*J^2 < s) : Anchors V b k s J F := by
  intro i hi
  obtain ⟨M,Z,nM,nZ,proper,_,rule⟩ := lists H hs i hi
  refine ⟨M,Z,nM.trans slots,nZ.trans slots,proper,?_⟩
  intro j hj good clean
  let P := pins (V i)
  have size (p) (hp : p ∈ V j) : (P p).card = s := by
    have inj := (H.order i hi j hj good.1).elim (fun h => (h p hp).injective) (fun h => (h p hp).injective)
    simp [P,pin_enum (H.values i hi),card_image_of_injective _ inj]
  have sub (p) (hp : p ∈ V j) : P p ⊆ lengths (V i) (V j) := by
    rintro t ht
    obtain ⟨u,hu,eq⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨(u,p),mem_product.mpr ⟨hu,hp⟩,(dist_comm u p).trans eq⟩
  obtain ⟨p,hp,degree⟩ := popular_observer _ _ _ (H.card j hj) hs big buffer good.2 sub size
  let N := (V j).filter fun q => 3 ≤ (P p ∩ P q).card
  have witness (q : ↥N) := rule j hj good.1 p hp q.val (mem_filter.mp q.property).1
    (mem_filter.mp q.property).2 (fun f hf => clean f hf p hp)
  choose g listed acts using witness
  let S := univ.image g
  have split : Function.Injective g := fun a b eq => Subtype.ext <|
    (acts a).symm.trans ((congrArg (fun m : Motion => m.act p) eq).trans (acts b))
  have sz : S.card=N.card := by simp [S,card_image_of_injective _ split]
  refine ⟨p,hp,S,?_,sz ▸ degree,?_,?_⟩
  · intro m hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    exact listed a
  · intro m hm n hn eq
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    obtain ⟨b',_,rfl⟩ := mem_image.mp hn
    exact congrArg g (Subtype.ext ((acts a).symm.trans (eq.trans (acts b'))))
  · intro m hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    rw [acts]
    exact (mem_filter.mp a.property).1

end
end Erdos132
end

section

namespace Erdos132
open Finset
open scoped ComplexConjugate
noncomputable section
open Classical

theorem block_inputs_of_density {X} (H : AcuteChain X) {s b k J F n D : ℕ}
    (hs : 0 < s) (hb : 100000 < b) (scale : 720000*D^2 ≤ k) (hk : 0 < k)
    (slots : 2*s^6 ≤ F) (rows : k+1 ≤ J) (big : 2*J^2 < s) (fit : b*(2*s) ≤ H.ell)
    (ambient : H.ell ≤ n) (density : n ≤ 72*(b*s))
    (len : H.ell ≤ D*(b*s)) (count : (distances X).card ≤ D*(b*s))
    (locus : ∀ f : Quad, (∃ z, f.atPoint z≠0) →
      200*F*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ b) :
    BlockInputs H.P H.ell n s b k J F (central H.P s) where
  full := fit
  ambient := ambient
  density := density
  injective := H.injective
  few := early_budget_of_density H _ _ _ _ hs hb scale hk fit len count
  within i _ := central_within H.P s i
  dis _ hi _ hj := central_disjoint H hi hj fit
  line := central_bisector H s b fit
  locus f ne := (Nat.mul_le_mul_left _ (hit_indices H s b fit f)).trans (locus f ne)
  once := chord_once H s b fit
  anchors := section6 (sample_order H s b fit).some hs slots rows big

theorem sq_polar (o : ℂ) (a b : ℝ) (_ : 0 < a) (_ : 0 < b) (z w : Circle) :
    sqDist (o+(a:ℂ)*(z:ℂ)) (o+(b:ℂ)*(w:ℂ))=table a b (z/w) := by
  have hz := Circle.normSq_coe z
  have hw := Circle.normSq_coe w
  simp only [Complex.normSq_apply] at hz hw
  simp only [sqDist,dist_eq_norm,add_sub_add_left_eq_sub,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    table,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,Complex.conj_re,Complex.conj_im]
  linear_combination a^2*hz + b^2*hw

theorem polar_budget {X} (H : AcuteChain X) {n s density} (Y : OrderedRadii H.P H.ell n s density) :
    ∃ weight : ℕ × ℕ → ℕ, (∑ p ∈ range Y.L ×ˢ range Y.L, weight p) ≤ 4*Y.L*(distances X).card ∧
      ∀ w i j, 0 < w → 0 < i → 0 < j → (i+2)*w ≤ Y.L → (j+2)*w ≤ Y.L → (i+3 ≤ j ∨ j+3 ≤ i) →
      w*((palette Y.R Y.z (block w i) (block w j)).card-1) ≤
        ∑ p ∈ pad Y.L w i ×ˢ pad Y.L w j,weight p := by
  let T := H.subseq Y.idx Y.ordered Y.inside
  let gap (q : ℕ×ℕ) := dist (T.P q.1) (T.P q.2)
  have compare (A B : Finset ℕ) (hA : A ⊆ range Y.L) (hB : B ⊆ range Y.L) :
      (palette Y.R Y.z A B).card ≤ (T.tableOf.labels A B).card := by
    have squared : palette Y.R Y.z A B = ((A ×ˢ B).image gap).image (fun d => d^2) := by
      rw [image_image]
      apply image_congr
      intro q hq
      obtain ⟨qa,qb⟩ := mem_product.mp hq
      have ia := mem_range.mp (hA qa)
      have ib := mem_range.mp (hB qb)
      change _ = sqDist (H.P (Y.idx q.1)) (H.P (Y.idx q.2))
      rw [Y.polar q.1 ia,Y.polar q.2 ib,sq_polar _ _ _ (Y.points.1 _ ia) (Y.points.1 _ ib)]
    have pairs : (A ×ˢ B).image gap = lengths (A.image T.P) (B.image T.P) := by
      ext d
      simp only [lengths,gap,mem_image,mem_product,Prod.exists]
      aesop
    rw [squared,rank_labels T hA hB,←pairs]
    exact card_image_le
  refine ⟨T.tableOf.weight,T.tableOf.variation,?_⟩
  intro w i j pos left right endI endJ sep
  have fits {k} (bound : (k+2)*w ≤ Y.L) : block w k ⊆ range Y.L :=
    block_in ((Nat.mul_le_mul_right w (Nat.le_succ _)).trans bound)
  exact (Nat.mul_le_mul_left w (Nat.sub_le_sub_right (compare _ _ (fits endI) (fits endJ)) 1)).trans
    (T.tableOf.corner pos left right endI endJ sep)

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

theorem circle_occupancy_from_normalized (k b N : ℕ)
    (normalized : ∀ Y : Finset ℂ, BoundedFailureCounts Y b → N ≤ Y.card →
      (1:ℂ) ∈ unitRim Y → k*(unitRim Y).card ≤ Y.card)
    (X : Finset ℂ) (fail : BoundedFailureCounts X b) (big : N ≤ X.card) (o : ℂ) (R : ℝ) (pos : 0 < R) :
    k*(X.filter (fun p => dist p o=R)).card ≤ X.card := by
  let A := X.filter (fun p => dist p o=R)
  by_cases empty : A=∅
  · change k*A.card ≤ _; simp [empty]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨inX,onR⟩ := mem_filter.mp ha
  let d := a-o
  have size : ‖d‖=R := by simpa only [dist_eq_norm] using onR
  have nz : d≠0 := norm_ne_zero_iff.mp (size.trans_ne pos.ne')
  let f (z : ℂ) := d⁻¹*(z-o)
  have iso : Function.Injective f := fun x y eq => sub_left_injective (mul_left_cancel₀ (inv_ne_zero nz) eq)
  have len (x y : ℂ) : dist (f x) (f y)=R⁻¹*dist x y := by
    simp only [f,dist_eq_norm,←mul_sub,sub_sub_sub_cancel_right,norm_mul,norm_inv,size]
  have sphere (x : ℂ) : ‖f x‖=1 ↔ dist x o=R := by
    rw [show ‖f x‖ = R⁻¹*dist x o by simp [f,norm_mul,dist_eq_norm,size]]
    rw [←div_eq_inv_mul,div_eq_iff pos.ne',one_mul]
  have eq : A.image f=unitRim (X.image f) := by
    ext y
    simp only [A,unitRim,mem_filter,mem_image]
    constructor
    · rintro ⟨x,⟨hx,rad⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,(sphere x).mpr rad⟩
    · rintro ⟨⟨x,hx,rfl⟩,unit⟩
      exact ⟨x,⟨hx,(sphere x).mp unit⟩,rfl⟩
  have one : f a=1 := inv_mul_cancel₀ nz
  have base : (1:ℂ) ∈ unitRim (X.image f) := eq ▸ (one ▸ mem_image_of_mem f ha)
  have transferred := fail.similarity f (R⁻¹^2) iso (fun x y => by simp only [sqDist,len,mul_pow])
  have cardinal := card_image_of_injective X iso
  have count := normalized _ transferred (cardinal ▸ big) base
  rw [←eq,card_image_of_injective A iso,cardinal] at count
  exact count

theorem radial_occupancy_from_circles {k : ℕ} {X : Finset ℂ}
    (circles : ∀ (o : ℂ) (R : ℝ), 0 < R → k*(X.filter (fun p => dist p o=R)).card ≤ X.card)
    {P : ℕ → ℂ} {ell n s density : ℕ} (Y : OrderedRadii P ell n s density)
    (ambient : ∀ i < ell, P i ∈ X) (inj : Set.InjOn P (range ell : Finset ℕ)) (a : ℝ) :
    k*((range Y.L).filter (Y.R · = a)).card ≤ X.card := by
  let I := (range Y.L).filter (Y.R · = a)
  let point i := P (Y.idx i)
  have maps : Set.MapsTo Y.idx (range Y.L : Finset ℕ) (range ell : Finset ℕ) :=
    fun i hi => mem_range.mpr (Y.inside i (mem_range.mp hi))
  have one : Set.InjOn point I :=
    (inj.comp Y.ordered.injOn maps).mono (by intro i hi; exact (mem_filter.mp hi).1)
  by_cases positive : 0 < a
  · have imageIn : Set.MapsTo point I (X.filter fun p => dist p Y.o=a) := by
      intro i hi
      obtain ⟨hi,lab⟩ := mem_filter.mp hi
      have inside := mem_range.mp hi
      refine mem_filter.mpr ⟨ambient _ (Y.inside i inside),?_⟩
      simp only [point,Y.polar i inside,dist_eq_norm,add_sub_cancel_left,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,Circle.norm_coe,mul_one,lab,abs_of_pos positive]
    exact (Nat.mul_le_mul_left k (card_le_card_of_injOn point imageIn one)).trans (circles _ _ positive)
  · have empty : I=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi =>
      positive ((Y.points.1 i (mem_range.mp (mem_filter.mp hi).1)).trans_eq (mem_filter.mp hi).2))
    change k*I.card ≤ X.card
    simp [empty]

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

def AcuteNoncircleSparsity : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ X : Finset ℂ, N ≤ X.card →
    (distances X).card ≤ X.card → ∀ (H : AcuteChain X) (f : Quad), ¬f.hasLine → ¬f.hasCircle →
    k*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ X.card

theorem finite_circle_occupancy (k b : ℕ) (hk : 0 < k) (X : Finset ℂ)
    (fail : BoundedFailureCounts X b) (big : finiteCircleCutoff k b ≤ X.card) (o : ℂ) (R : ℝ) (pos : 0 < R) :
    k*(X.filter (fun p => dist p o=R)).card ≤ X.card :=
  circle_occupancy_from_normalized k b _ (finite_normalized_occupancy k b hk) X fail big o R pos

theorem finite_locus_from_conic (conic : AcuteNoncircleSparsity) (k b : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ X : Finset ℂ, N ≤ X.card → BoundedFailureCounts X b → (distances X).card ≤ X.card →
      ∀ (H : AcuteChain X) (f : Quad), (∃ z, f.atPoint z≠0) →
      k*((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ≤ X.card := by
  obtain ⟨N,thin⟩ := conic k hk
  refine ⟨N+4*k+finiteCircleCutoff k b,?_⟩
  intro X big fail rank H f nz
  by_cases ln : f.hasLine
  · exact (Nat.mul_le_mul_left k (line_locus H f nz ln)).trans (by omega)
  by_cases cir : f.hasCircle
  · obtain ⟨o,r,hr,eq⟩ := circle_locus f nz cir
    let I := (range H.ell).filter fun i => f.atPoint (H.P i)=0
    have sub : I.card ≤ (X.filter (fun p => dist p o=r)).card := by
      apply card_le_card_of_injOn H.P
      · intro i hi
        obtain ⟨mem,zero⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨H.mem _ (mem_range.mp mem),eq _ zero⟩
      · exact H.injective.mono (show (I : Set ℕ) ⊆ ↑(range H.ell) from filter_subset ..)
    exact (Nat.mul_le_mul_left k sub).trans (finite_circle_occupancy k b hk X fail (by omega) o r hr)
  exact thin X (by omega) rank H f ln cir

end
end Erdos132
end

section

namespace Erdos132
open Finset
noncomputable section
open Classical

private theorem subchain_on_locus {X} (H : AcuteChain X) (f : Quad) :
    ∃ G : AcuteChain X, G.ell=((range H.ell).filter (fun i => f.atPoint (H.P i)=0)).card ∧
      ∀ i < G.ell, f.atPoint (G.P i)=0 := by
  let I := (range H.ell).filter fun i => f.atPoint (H.P i)=0
  let e := I.orderEmbOfFin (rfl : I.card=I.card)
  let idx (i : ℕ) := if h : i < I.card then e ⟨i,h⟩ else 0
  have belongs i (hi : i < I.card) : idx i ∈ I := by
    rw [show idx i=e ⟨i,hi⟩ from dif_pos hi]; exact I.orderEmbOfFin_mem ..
  have ord : StrictMonoOn idx (range I.card : Finset ℕ) := by
    intro i hi j hj lt
    have u := mem_range.mp hi; have v := mem_range.mp hj
    simp only [idx,dif_pos u,dif_pos v]
    exact e.strictMono (show (⟨i,u⟩:Fin I.card)<⟨j,v⟩ from lt)
  let G := H.subseq idx ord (fun i hi => mem_range.mp (mem_filter.mp (belongs i hi)).1)
  exact ⟨G,rfl,fun i hi => (mem_filter.mp (belongs i hi)).2⟩

theorem acute_noncircle_sparsity : AcuteNoncircleSparsity := by
  intro k hk
  let s := 24*k
  let limit := 30*k+24*k*s^4
  refine ⟨3*k*limit+3*k+1,?_⟩
  intro X big rank H f ln cir
  obtain ⟨G,size,zero⟩ := subchain_on_locus H f
  rw [←size]
  by_contra! dense
  let n := G.ell/2
  have len : 2*n ≤ G.ell := Nat.mul_div_le _ 2
  have ceil : G.ell ≤ 2*n+1 := by dsimp only [n]; omega
  have np : 0 < n := by
    by_contra! bad
    have one : G.ell ≤ 1 := by omega
    have h := Nat.mul_le_mul_left k one
    omega
  have ambient : X.card < 3*k*n := dense.trans_le ((Nat.mul_le_mul_left k (show G.ell ≤ 3*n by omega)).trans_eq (by ring))
  have hs : 0 < s := by dsimp [s]; positivity
  let E := 4*(n/s+1)+1+4*s^4
  have energy := conic_chain_energy G f ln cir zero n s len hs
  have budget := chain_distance_budget G len rank
  have report : (n*n)^2 ≤ (3*k*n)*(n^2*E) := budget.trans (Nat.mul_le_mul ambient.le energy)
  have simple : n ≤ 3*k*E := by
    apply Nat.le_of_mul_le_mul_right (c:=n^3) _ (pow_pos np _)
    nlinarith only [report]
  have div := Nat.mul_div_le n s
  change 24*k*(n/s) ≤ n at div
  change n ≤ 3*k*(4*(n/s+1)+1+4*s^4) at simple
  have cap : n ≤ limit := by dsimp only [limit]; nlinarith only [simple,div]
  have bound := Nat.mul_le_mul_left (3*k) cap
  omega

end
end Erdos132
end

section

namespace OMA.S_erdos_132

open Filter
open scoped Topology Classical

theorem tendsto_minRareCount_iff_uniform :
    Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ A.card → k ≤ (rareDistances A).card := by
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 h (k : ℝ))
    refine ⟨N, fun A hA => ?_⟩
    have hmin : k ≤ minRareCount A.card := by exact_mod_cast hN A.card hA
    exact hmin.trans (Nat.sInf_le ⟨A, rfl, rfl⟩)
  · intro h
    apply tendsto_atTop.2
    intro r
    obtain ⟨k, hr⟩ := exists_nat_ge r
    obtain ⟨N, hN⟩ := h k
    apply eventually_atTop.2
    refine ⟨N, fun n hn => hr.trans ?_⟩
    have hmin : k ≤ minRareCount n := by
      have hex := Infinite.exists_subset_card_eq (EuclideanSpace ℝ (Fin 2)) n
      obtain ⟨A, hA⟩ := hex
      let values : Set ℕ := {v | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        S.card = n ∧ (rareDistances S).card = v}
      have mem : (rareDistances A).card ∈ values := ⟨A, hA, rfl⟩
      change k ≤ sInf values
      apply le_csInf (show values.Nonempty from ⟨_, mem⟩)
      rintro _ ⟨S, hS, rfl⟩
      exact hN S (hS.symm ▸ hn)
    exact_mod_cast hmin

theorem not_tendsto_minRareCount_iff :
    ¬ Tendsto (fun n : ℕ => (minRareCount n : ℝ)) atTop atTop ↔
      ∃ k : ℕ, ∀ N : ℕ, ∃ A : Finset (EuclideanSpace ℝ (Fin 2)),
        N ≤ A.card ∧ (rareDistances A).card ≤ k := by
  classical
  rw [tendsto_minRareCount_iff_uniform]
  simp only [not_forall, not_exists, not_le]
  constructor
  · rintro ⟨k, h⟩
    refine ⟨k, fun N => ?_⟩
    obtain ⟨A, hn, hk⟩ := h N
    exact ⟨A, hn, hk.le⟩
  · rintro ⟨k, h⟩
    refine ⟨k + 1, fun N => ?_⟩
    obtain ⟨A, hn, hk⟩ := h N
    exact ⟨A, hn, Nat.lt_succ_of_le hk⟩

end OMA.S_erdos_132
end
