import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part036

open MvPolynomial

namespace Port322
section Source370
section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (s : S) (x y : X) :
    let _vs := @View.supData; let _vb := @View.botData; (t.sup V).rel s x y ↔ ∀ j ∈ t, (V j).rel s x y := by
  let _vs := @View.supData
  let _vb := @View.botData
  classical
  induction t using Finset.induction_on with
  | empty => simp [rel_bot]
  | insert j t _ ih => simp [ih, rel_sup]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_le_iff [Finite I] {V : I → View S X} {W : View S X} :
    let _vs := @View.supData; join V ≤ W ↔ ∀ i, V i ≤ W :=
  ⟨fun h i _ _ _ k => h k i, fun h _ _ _ k i => h i k⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_join [Finite I] (V : I → View S X) (i : I) :
    let _vs := @View.supData; V i ≤ join V :=
  fun _ _ _ h => h i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_le [Finite I] {V : I → View S X} {W : View S X}
    (h : let _vs := @View.supData; ∀ i, V i ≤ W) :
    let _vs := @View.supData; join V ≤ W :=
  join_le_iff.mpr h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_mono [Finite I] {V W : I → View S X} (h : let _vs := @View.supData; ∀ i, V i ≤ W i) :
    let _vs := @View.supData; join V ≤ join W :=
  let _vs := @View.supData
  join_le fun i => (h i).trans (le_join _ i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_eq_sup {J : Type*} [Fintype J] (V : J → View S X) :
    let _vs := @View.supData; let _vb := @View.botData; join V = Finset.univ.sup V := by
  let _vs := @View.supData
  let _vb := @View.botData
  apply View.ext
  intro s x y
  simp [rel_join, rel_finset_sup]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_const [Finite I] [Nonempty I] (V : View S X) :
    join (fun _ : I => V) = V := by
  apply View.ext
  intro s x y
  simp [rel_join]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_surjective {J : Sort*} [Finite I] [Finite J] (V : I → View S X)
    (r : J → I) (hr : Function.Surjective r) :
    join (fun j => V (r j)) = join V := by
  apply View.ext
  intro s x y
  simp only [rel_join, hr.forall]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_join_comm {J : Sort*} [Finite I] [Finite J] (V : I → J → View S X) :
    (join fun i => join (V i)) = join fun j => join fun i => V i j :=
  ext fun _ _ _ => forall_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem join_sup [Finite I] (V W : I → View S X) :
    let _vs := @View.supData; (join fun i => V i ⊔ W i) = join V ⊔ join W :=
  ext fun _ _ _ => forall_and
variable {V W : View S X} {s : S} {f : X → A} {g : X → B}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copy_le_iff :
    let _vs := @View.supData; copy s f ≤ V ↔ V.Has s f :=
  ⟨fun h _ _ k => h k rfl, fun h _ _ _ k e => h (e ▸ k)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copies_le_iff {t : Finset S} :
    let _vs := @View.supData; copies t f ≤ V ↔ ∀ s ∈ t, V.Has s f :=
  ⟨fun h _ hs _ _ k => h k hs, fun h _ _ _ k e => h _ e k⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_copy (s : S) (f : X → A) : (copy s f).Has s f :=
  let _vs := @View.supData
  copy_le_iff.mp le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_copies {t : Finset S} (hs : s ∈ t) (f : X → A) : (copies t f).Has s f :=
  let _vs := @View.supData
  copies_le_iff.mp le_rfl _ hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_atom (s : S) (f : X → A) : (atom s X).Has s f :=
  fun _ _ h => congrArg f (h rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_const (V : View S X) (s : S) (a : A) : V.Has s (fun _ => a) :=
  fun _ _ _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.copy_le (h : V.Has s f) :
    let _vs := @View.supData; copy s f ≤ V :=
  copy_le_iff.mpr h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.mono (h : V.Has s f) (he : let _vs := @View.supData; V ≤ W) : W.Has s f :=
  fun _ _ k => h (he k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.sup_left (h : V.Has s f) :
    let _vs := @View.supData; (V ⊔ W).Has s f :=
  let _vs := @View.supData
  h.mono le_sup_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.sup_right (h : W.Has s f) :
    let _vs := @View.supData; (V ⊔ W).Has s f :=
  let _vs := @View.supData
  h.mono le_sup_right
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.comp (h : V.Has s f) (a : A → B) : V.Has s (fun x => a (f x)) :=
  fun _ _ k => congrArg a (h k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ h => Prod.ext (hf h) (hg h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_pi {I : Type*} {D : I → Type*} {f : X → ∀ i, D i}
    (h : ∀ i, V.Has s (fun x => f x i)) : V.Has s f :=
  fun _ _ k => funext fun i => h i k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.comap (h : V.Has s f) (r : Y → X) : (V.comap r).Has s (fun y => f (r y)) :=
  fun _ _ k => h k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.map (h : V.Has s f) (r : S → S') : (V.map r).Has (r s) f :=
  fun _ _ k => h (k s rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copies_mono {t u : Finset S} (htu : t ⊆ u) (f : X → A) :
    let _vs := @View.supData; copies t f ≤ copies u f :=
  fun _ _ _ k hs => k (htu hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copies_eq_sup (t : Finset S) (f : X → A) :
    let _vs := @View.supData; let _vb := @View.botData; copies t f = t.sup (copy · f) := by
  let _vs := @View.supData
  let _vb := @View.botData
  apply View.ext
  intro s x y
  simp only [rel_copies, rel_finset_sup, rel_copy]
  exact ⟨fun h _ hs e => h (e ▸ hs), fun h hs => h s hs rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copies_empty (f : X → A) :
    let _vs := @View.supData; let _vb := @View.botData; copies (∅ : Finset S) f = ⊥ := by
  let _vs := @View.supData
  let _vb := @View.botData
  apply View.ext
  intro s x y
  simp [rel_copies, rel_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copies_singleton (s : S) (f : X → A) : copies {s} f = copy s f := by
  apply View.ext
  intro s x y
  simp [rel_copies, rel_copy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copies_union [DecidableEq S] (t u : Finset S) (f : X → A) :
    let _vs := @View.supData; copies (t ∪ u) f = copies t f ⊔ copies u f := by
  let _vs := @View.supData
  let _vb := @View.botData
  simp [copies_eq_sup, Finset.sup_union]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copy_injective (s : S) (f : X → A) (hf : Function.Injective f) :
    copy s f = atom s X := by
  apply View.ext
  intro s x y
  simp [rel_copy, rel_atom, hf.eq_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem copy_const (s : S) (a : A) :
    let _vs := @View.supData; let _vb := @View.botData; copy s (fun _ : X => a) = ⊥ := by
  let _vs := @View.supData
  let _vb := @View.botData
  apply View.ext
  intro s x y
  simp [rel_copy, rel_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_mono (h : let _vs := @View.supData; V ≤ W) (r : Y → X) :
    let _vs := @View.supData; V.comap r ≤ W.comap r :=
  fun _ _ _ k => h k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_id (V : View S X) : V.comap id = V := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_comap (V : View S X) (r : Y → X) (q : Z → Y) :
    (V.comap r).comap q = V.comap (r ∘ q) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_bot (r : Y → X) :
    let _vs := @View.supData; let _vb := @View.botData; (⊥ : View S X).comap r = ⊥ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_sup (V W : View S X) (r : Y → X) :
    let _vs := @View.supData; (V ⊔ W).comap r = V.comap r ⊔ W.comap r := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_join [Finite I] (V : I → View S X) (r : Y → X) :
    (join V).comap r = join fun i => (V i).comap r := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (r : Y → X) :
    let _vs := @View.supData; let _vb := @View.botData; (t.sup V).comap r = t.sup fun j => (V j).comap r := by
  let _vs := @View.supData
  let _vb := @View.botData
  apply View.ext
  intro s x y
  simp [rel_comap, rel_finset_sup]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_copy (s : S) (f : X → A) (r : Y → X) :
    (copy s f).comap r = copy s (f ∘ r) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_copies (t : Finset S) (f : X → A) (r : Y → X) :
    (copies t f).comap r = copies t (f ∘ r) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_atom (s : S) (r : Y → X) : (atom s X).comap r = copy s r := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_map (V : View S X) (p : S → S') (r : Y → X) :
    (V.map p).comap r = (V.comap r).map p := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_mono (h : let _vs := @View.supData; V ≤ W) (p : S → S') :
    let _vs := @View.supData; V.map p ≤ W.map p :=
  fun _ _ _ k s e => h (k s e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_id (V : View S X) : V.map id = V := by
  apply View.ext
  intro s x y
  simp [rel_map]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  apply View.ext
  intro t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_bot (p : S → S') :
    let _vs := @View.supData; let _vb := @View.botData; (⊥ : View S X).map p = ⊥ := by
  let _vs := @View.supData
  let _vb := @View.botData
  apply View.ext
  intro s x y
  simp [rel_map, rel_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_sup (V W : View S X) (p : S → S') :
    let _vs := @View.supData; (V ⊔ W).map p = V.map p ⊔ W.map p := by
  let _vs := @View.supData
  apply View.ext
  intro s x y
  simp [rel_map, rel_sup, forall_and]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_join [Finite I] (V : I → View S X) (p : S → S') :
    (join V).map p = join fun i => (V i).map p :=
  ext fun _ _ _ => ⟨fun h i s e => h s e i, fun h s e i => h i s e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_finset_sup {J : Type*} (t : Finset J) (V : J → View S X) (p : S → S') :
    let _vs := @View.supData; let _vb := @View.botData; (t.sup V).map p = t.sup fun j => (V j).map p := by
  let _vs := @View.supData
  let _vb := @View.botData
  apply View.ext
  intro s x y
  simp only [rel_map, rel_finset_sup]
  exact ⟨fun h _ hj s e => h s e _ hj, fun h s e _ hj => h _ hj s e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_copy (s : S) (f : X → A) (p : S → S') :
    (copy s f).map p = copy (p s) f :=
  ext fun _ _ _ =>
    ⟨fun h e => h s e.symm rfl,
     fun h _ e es => h (e.symm.trans (congrArg p es))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_copies [DecidableEq S'] (t : Finset S) (f : X → A) (p : S → S') :
    (copies t f).map p = copies (t.image p) f := by
  let _vs := @View.supData
  let _vb := @View.botData
  simp [copies_eq_sup, map_finset_sup, map_copy, Function.comp_def]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_atom (s : S) (X : Type) (p : S → S') :
    (atom s X).map p = atom (p s) X :=
  map_copy s _ p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prod_mono (h : let _vs := @View.supData; V ≤ W) {V' W' : View S Y} (h' : let _vs := @View.supData; V' ≤ W') :
    let _vs := @View.supData; V.prod V' ≤ W.prod W' :=
  let _vs := @View.supData
  sup_le_sup (comap_mono h _) (comap_mono h' _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_prod (V : View S X) (W : View S Y) (p : S → S') :
    (V.prod W).map p = (V.map p).prod (W.map p) :=
  map_sup _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_prod (V : View S X) (W : View S Y) (r : Z → X × Y) :
    let _vs := @View.supData; (V.prod W).comap r = V.comap (Prod.fst ∘ r) ⊔ W.comap (Prod.snd ∘ r) := rfl
section
variable {J : Type} [Finite J] {D : J → Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pi_mono {V W : ∀ j, View S (D j)} (h : let _vs := @View.supData; ∀ j, V j ≤ W j) :
    let _vs := @View.supData; pi V ≤ pi W :=
  join_mono fun j => comap_mono (h j) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_pi (V : ∀ j, View S (D j)) (p : S → S') :
    (pi V).map p = pi fun j => (V j).map p :=
  map_join _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_pi (V : ∀ j, View S (D j)) (r : X → ∀ j, D j) :
    (pi V).comap r = join fun j => (V j).comap (fun x => r x j) := rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow_mono (h : let _vs := @View.supData; V ≤ W) (n : ℕ) :
    let _vs := @View.supData; V.pow n ≤ W.pow n :=
  pi_mono fun _ => h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_pow (V : View S X) (n : ℕ) (p : S → S') :
    (V.pow n).map p = (V.map p).pow n :=
  map_pi _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_pow (V : View S X) (n : ℕ) (r : Y → Fin n → X) :
    (V.pow n).comap r = join fun i => V.comap (fun y => r y i) := rfl
section
variable [Zero S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_center (V : View S X) :
    let _vs := @View.supData; V ≤ V.center :=
  let _vs := @View.supData
  le_sup_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem atom_le_center (V : View S X) :
    let _vs := @View.supData; atom 0 X ≤ V.center :=
  let _vs := @View.supData
  le_sup_right
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_center_zero (V : View S X) (f : X → A) : V.center.Has 0 f :=
  (has_atom 0 f).mono V.atom_le_center
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.center (h : V.Has s f) : V.center.Has s f :=
  h.mono V.le_center
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_mono (h : let _vs := @View.supData; V ≤ W) :
    let _vs := @View.supData; V.center ≤ W.center :=
  let _vs := @View.supData
  sup_le_sup_right h _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_bot :
    let _vs := @View.supData; let _vb := @View.botData; (⊥ : View S X).center = atom 0 X :=
  let _vs := @View.supData
  let _vb := @View.botData
  bot_sup_eq _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_center (V : View S X) : V.center.center = V.center :=
  let _vs := @View.supData
  sup_eq_left.mpr V.atom_le_center
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_sup (V W : View S X) :
    let _vs := @View.supData; (V ⊔ W).center = V.center ⊔ W.center := by
  let _vs := @View.supData
  simp only [center]
  rw [sup_sup_sup_comm V (atom 0 X) W, sup_idem]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_sup_left (V W : View S X) :
    let _vs := @View.supData; (V ⊔ W).center = V.center ⊔ W :=
  let _vs := @View.supData
  sup_right_comm ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_sup_right (V W : View S X) :
    let _vs := @View.supData; (V ⊔ W).center = V ⊔ W.center :=
  let _vs := @View.supData
  sup_assoc ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_center_le (V : View S X) (r : Y → X) :
    let _vs := @View.supData; V.center.comap r ≤ (V.comap r).center :=
  let _vs := @View.supData
  sup_le_sup le_rfl (has_atom 0 r).copy_le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_center (V : View S X) (r : Y → X) (hr : Function.Injective r) :
    V.center.comap r = (V.comap r).center := by
  let _vs := @View.supData
  rw [center, comap_sup, comap_atom, copy_injective _ _ hr]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_comap_center (V : View S X) (r : Y → X) :
    (V.center.comap r).center = (V.comap r).center :=
  let _vs := @View.supData
  le_antisymm (sup_le (comap_center_le _ _) (atom_le_center _))
    (center_mono (comap_mono V.le_center r))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_center [Zero S'] (V : View S X) (p : S → S') (hp : p 0 = 0) :
    V.center.map p = (V.map p).center := by
  let _vs := @View.supData
  simp [center, map_sup, map_atom, hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_prod (V : View S X) (W : View S Y) :
    (V.prod W).center = V.center.prod W.center :=
  ext fun _ _ _ =>
    ⟨fun ⟨⟨l, r⟩, h⟩ =>
      ⟨⟨l, fun e => congrArg Prod.fst (h e)⟩, ⟨r, fun e => congrArg Prod.snd (h e)⟩⟩,
     fun ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ => ⟨⟨l, r⟩, fun e => Prod.ext (hl e) (hr e)⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_pi {J : Type} [Finite J] {D : J → Type}
    (V : ∀ j, View S (D j)) :
    (pi V).center = pi fun j => (V j).center :=
  ext fun _ _ _ =>
    ⟨fun h j => ⟨h.1 j, fun e => congrFun (h.2 e) j⟩,
     fun h => ⟨fun j => (h j).1, fun e => funext fun j => (h j).2 e⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem center_pow (V : View S X) (n : ℕ) :
    (V.pow n).center = V.center.pow n :=
  center_pi _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Separates.mono (h : V.Separates) (he : let _vs := @View.supData; V ≤ W) : W.Separates :=
  fun _ _ k => h fun s => he (k s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separates_atom (s : S) (X : Type) : (atom s X).Separates :=
  fun _ _ h => h s rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separates_center [Zero S] (V : View S X) : V.center.Separates :=
  (separates_atom _ _).mono V.atom_le_center
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separates_map_iff (V : View S X) (p : S → S') :
    (V.map p).Separates ↔ V.Separates :=
  ⟨fun h _ _ k => h fun _ s _ => k s, fun h _ _ k => h fun s => k (p s) s rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Separates.map (h : V.Separates) (p : S → S') : (V.map p).Separates :=
  (separates_map_iff ..).mpr h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Separates.comap (h : V.Separates) (r : Y → X) (hr : Function.Injective r) :
    (V.comap r).Separates :=
  fun _ _ k => hr (h k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Separates.prod (h : V.Separates) {W : View S Y} (h' : W.Separates) :
    (V.prod W).Separates :=
  fun _ _ k => Prod.ext (h fun s => (k s).1) (h' fun s => (k s).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separates_pi {J : Type} [Finite J] {D : J → Type}
    {V : ∀ j, View S (D j)} (h : ∀ j, (V j).Separates) :
    (pi V).Separates :=
  fun _ _ k => funext fun j => h j fun s => k s j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Separates.pow (h : V.Separates) (n : ℕ) : (V.pow n).Separates :=
  separates_pi fun _ => h
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y : Type} {A : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_bot :
    let _vs := @View.supData; let _vb := @View.botData; (⊥ : View S X).supp = ∅ := by
  let _vs := @View.supData
  let _vb := @View.botData
  simp [supp, rel_bot]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_mono {V W : View S X} (h : let _vs := @View.supData; V ≤ W) : V.supp ⊆ W.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨x, y, fun k => hn (h k)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_copy (s : S) (f : X → A) :
    (copy s f).supp ⊆ {s} := by
  rintro t ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_copies (t : Finset S) (f : X → A) :
    (copies t f).supp ⊆ t := by
  rintro s ⟨x, y, hn⟩
  exact (Classical.not_imp.mp hn).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_atom (s : S) (X : Type) :
    (atom s X).supp ⊆ {s} :=
  supp_copy s _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_sup (V W : View S X) :
    let _vs := @View.supData; (V ⊔ W).supp = V.supp ∪ W.supp := by
  let _vs := @View.supData
  refine Set.Subset.antisymm ?_
    (Set.union_subset (supp_mono le_sup_left) (supp_mono le_sup_right))
  rintro s ⟨x, y, hn⟩
  rcases not_and_or.mp hn with hn | hn
  · exact Or.inl ⟨x, y, hn⟩
  · exact Or.inr ⟨x, y, hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_join {I : Sort*} [Finite I] (V : I → View S X) :
    (join V).supp = ⋃ i, (V i).supp := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun i => supp_mono (le_join V i))
  rintro s ⟨x, y, hn⟩
  obtain ⟨i, hn⟩ := not_forall.mp hn
  exact Set.mem_iUnion.mpr ⟨i, x, y, hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_center [Zero S] (V : View S X) :
    V.center.supp ⊆ V.supp ∪ {0} := by
  let _vs := @View.supData
  rw [center, supp_sup]
  exact Set.union_subset_union (Set.Subset.refl _) (supp_atom ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_comap (V : View S X) (r : Y → X) :
    (V.comap r).supp ⊆ V.supp := by
  rintro s ⟨x, y, hn⟩
  exact ⟨r x, r y, hn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_map (V : View S X) (p : S → S') :
    (V.map p).supp = p '' V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, hn⟩
    obtain ⟨s, hn⟩ := not_forall.mp hn
    obtain ⟨e, hn⟩ := Classical.not_imp.mp hn
    exact ⟨s, ⟨x, y, hn⟩, e⟩
  · rintro ⟨s, ⟨x, y, hn⟩, rfl⟩
    exact ⟨x, y, fun h => hn (h s rfl)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_prod (V : View S X) (W : View S Y) :
    (V.prod W).supp ⊆ V.supp ∪ W.supp := by
  let _vs := @View.supData
  rw [prod, supp_sup]
  exact Set.union_subset_union (supp_comap ..) (supp_comap ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_pi {J : Type} [Finite J] {D : J → Type} (V : ∀ j, View S (D j)) :
    (pi V).supp ⊆ ⋃ j, (V j).supp := by
  rw [pi, supp_join]
  exact Set.iUnion_mono fun _ => supp_comap ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_pow (V : View S X) (n : ℕ) :
    (V.pow n).supp ⊆ V.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.refl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_congr (V : View S X) {p q : S → S'} (h : Set.EqOn p q V.supp) :
    V.map p = V.map q := by
  apply View.ext
  intro t x y
  constructor <;> intro k s e
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).trans e)
    · exact V.rel_of_notMem hs _ _
  · by_cases hs : s ∈ V.supp
    · exact k s ((h hs).symm.trans e)
    · exact V.rel_of_notMem hs _ _
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S S' X Y : Type} [Finite X] [Finite Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separates_view (L : Layout S X) : L.view.Separates := fun _ _ => L.separate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_view (L : Layout S X) : L.view.supp = L.supp := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem view_atom (s : S) (X : Type) [Finite X] :
    (atom s X).view = View.atom s X := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem view_subsingle (S X : Type) [Subsingleton X] :
    let _vs := @View.supData; let _vb := @View.botData; (subsingle S X).view = ⊥ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem view_prod (L : Layout S X) (M : Layout S Y) :
    (L.prod M).view = L.view.prod M.view := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem view_pi {I : Type} [Finite I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) :
    (pi L).view = View.pi (fun i => (L i).view) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem view_pow (L : Layout S X) (n : ℕ) :
    (L.pow n).view = L.view.pow n := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem view_comap (L : Layout S X) (e : Y ≃ X) :
    (L.comap e).view = L.view.comap e := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem view_map (L : Layout S X) (p : S → S') :
    (L.map p).view = L.view.map p := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem has_view_iff (L : Layout S X) (s : S) {A : Type} (f : X → A) :
    L.view.Has s f ↔ L.At s f := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end Source370
section Source371
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S X Y K : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def push [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ᶠ x : {x // f x = y}, T x
variable (V : View S X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def setoid (s : S) : Setoid X := ⟨V.rel s, V.equivalence s⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Space : Type := ∀ s, Quotient (V.setoid s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteSpace [Finite X] : Finite V.Space := by
  let g : V.Space → (∀ s : V.supp, Quotient (V.setoid s)) :=
    fun x s => x s
  have := V.finite_supp.fintype
  apply Finite.of_injective g
  intro x y h
  funext s
  by_cases hs : s ∈ V.supp
  · exact congrFun h ⟨s, hs⟩
  exact Quotient.inductionOn₂ (x s) (y s) fun _ _ => Quotient.sound (V.rel_of_notMem hs _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def encode (x : X) : V.Space := fun s => Quotient.mk (V.setoid s) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def layout : Layout S V.Space where
  rel s x y := x s = y s
  equivalence _ := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  separate h := funext h
  glue _ f := ⟨fun s => f s s, fun _ => rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rel_layout_encode (s : S) (x y : X) :
    V.layout.rel s (V.encode x) (V.encode y) ↔ V.rel s x y :=
  ⟨Quotient.exact, @Quotient.sound X (V.setoid s) x y⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def expand [AddCommMonoid K] (T : X → K) : V.Space → K :=
  push V.encode T
variable {V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IRes [CommRing K] (R : Subring K) (V : View S X) (T : X → K)
    (W : View S Y) (U : Y → K) : Prop :=
  V.layout.IRes R (V.expand T) W.layout (W.expand U)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Res [CommRing K] (V : View S X) (T : X → K) (W : View S Y) (U : Y → K) : Prop :=
  V.IRes ⊤ T W U
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end Source371
section Source372
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {X Y Z X' Y' K : Type}
section
variable [AddCommMonoid K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_apply_filter [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_apply [Fintype X] [DecidableEq Y] (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_zero (f : X → Y) : push f (0 : X → K) = 0 := by
  funext y
  simp [push]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_add [Finite X] (f : X → Y) (T U : X → K) :
    push f (T + U) = push f T + push f U := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [Pi.add_apply, push_apply_filter, Finset.sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_sum {I : Type*} [Finite X] (f : X → Y) (s : Finset I) (T : I → X → K) :
    push f (∑ i ∈ s, T i) = ∑ i ∈ s, push f (T i) :=
  map_sum (⟨⟨_, push_zero f⟩, push_add f⟩ : _ →+ _) T s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_hom {K' : Type} [AddCommMonoid K'] [Finite X]
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F)
    (f : X → Y) (T : X → K) :
    push f (h ∘ T) = h ∘ push f T := by
  classical
  let := Fintype.ofFinite X
  funext y
  simp only [push_apply_filter, Function.comp_apply, map_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_injective (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩ fun z h => (h (Subtype.ext (hf z.2))).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_apply_ne_zero {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_of_notMem (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_id (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_equiv (e : X ≃ Y) (T : X → K) :
    push e T = T ∘ e.symm := by
  funext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [push_injective e e.injective]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_push [Finite X] [Finite Y] (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_fst [Finite X] [Fintype Y] (T : X × Y → K) (x : X) :
    push Prod.fst T x = ∑ y, T (x, y) := by
  classical
  let := Fintype.ofFinite X
  rw [push_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_snd [Fintype X] [Finite Y] (T : X × Y → K) (y : Y) :
    push Prod.snd T y = ∑ x, T (x, y) := by
  classical
  let := Fintype.ofFinite Y
  rw [push_apply, Fintype.sum_prod_type]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_prod_left [Finite X] [Finite Y] (f : X → X') (T : X × Y → K)
    (p : X' × Y) :
    push (Prod.map f id) T p = push f (fun x => T (x, p.2)) p.1 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨a, b⟩ := p
  simp [push_apply, Fintype.sum_prod_type, ite_and]
end
section
variable [CommSemiring K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_smul [Finite X] (f : X → Y) (c : K) (T : X → K) :
    push f (c • T) = c • push f T :=
  push_hom (AddMonoidHom.mulLeft c) f T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_push_mul [Fintype X] [Fintype Y] (f : X → Y) (T : X → K) (g : Y → K) :
    ∑ y, push f T y * g y = ∑ x, T x * g (f x) := by
  classical
  simp_rw [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_tmul [Finite X] [Finite Y] (f : X → X') (g : Y → Y')
    (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy, tmul_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem push_tpi {I : Type} [Fintype I] {A B : I → Type} [∀ i, Finite (A i)]
    (f : ∀ i, A i → B i) (T : ∀ i, A i → K) :
    push (fun x i => f i (x i)) (tpi T) = tpi (fun i => push (f i) (T i)) := by
  classical
  let (i : I) := Fintype.ofFinite (A i)
  funext y
  simp only [push_apply, tpi_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : ∀ i, f i (x i) = y i
  · simp [h]
  · rw [ite_eq_right (fun e => h (congrFun e))]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
end
variable {S : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Separates.injective {V : View S X} (h : V.Separates) : Function.Injective V.encode :=
  fun x y he => h fun s => (V.rel_layout_encode s x y).mp (congrFun he s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_encode [Finite X] (V : View S X) :
    let _fs := @View.finiteSpace
    V.layout.view.comap V.encode = V := by
  intro _fs
  exact View.ext (fun s x y => V.rel_layout_encode s x y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supp_layout (V : View S X) : V.layout.supp = V.supp := by
  ext s
  constructor
  · rintro ⟨x, y, h⟩
    change x s ≠ y s at h
    generalize x s = a at h
    generalize y s = b at h
    revert h
    exact Quotient.inductionOn₂ a b fun x y h => ⟨x, y, fun k => h (Quotient.sound k)⟩
  · rintro ⟨x, y, h⟩
    exact ⟨V.encode x, V.encode y, fun k => h ((V.rel_layout_encode ..).mp k)⟩
section
variable [AddCommMonoid K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_zero (V : View S X) : V.expand (0 : X → K) = 0 :=
  push_zero _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Separates.expand_encode {V : View S X} (h : V.Separates) (T : X → K) (x : X) :
    V.expand T (V.encode x) = T x :=
  push_injective _ h.injective T x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Separates.expand_eq_zero {V : View S X} (h : V.Separates) (T : X → K) :
    V.expand T = 0 ↔ T = 0 := by
  constructor
  · intro he
    funext x
    rw [← h.expand_encode T x, he]
    rfl
  · rintro rfl
    exact V.expand_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_of_notMem (V : View S X) (T : X → K) {y : V.Space}
    (h : y ∉ Set.range V.encode) : V.expand T y = 0 :=
  push_of_notMem _ _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_apply_ne_zero (V : View S X) {T : X → K} {y : V.Space}
    (h : V.expand T y ≠ 0) : ∃ x, V.encode x = y ∧ T x ≠ 0 :=
  push_apply_ne_zero h
variable [Finite X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_add (V : View S X) (T U : X → K) :
    V.expand (T + U) = V.expand T + V.expand U :=
  push_add ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_sum (V : View S X) {I : Type*} (s : Finset I) (T : I → X → K) :
    V.expand (∑ i ∈ s, T i) = ∑ i ∈ s, V.expand (T i) :=
  push_sum ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_hom (V : View S X) {K' : Type} [AddCommMonoid K']
    {F : Type*} [FunLike F K K'] [AddMonoidHomClass F K K'] (h : F) (T : X → K) :
    V.expand (h ∘ T) = h ∘ V.expand T :=
  push_hom ..
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expand_smul [CommSemiring K] [Finite X] (V : View S X) (c : K) (T : X → K) :
    V.expand (c • T) = c • V.expand T :=
  push_smul ..
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
end
end Source372
section Source373
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
variable {S S' X Y K : Type} {V : View S X} {W : View S Y}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.exists_extend {A : Type*} [Nonempty A] {s : S}
    {f : X → Y} {g : X → A} (h : (W.comap f).Has s g) :
    ∃ g' : Y → A, W.Has s g' ∧ ∀ x, g' (f x) = g x := by
  classical
  let e (y : Y) : Quotient (W.setoid s) := W.encode y s
  have he (y z : Y) : e y = e z ↔ W.rel s y z := W.rel_layout_encode ..
  let k (q : Quotient (W.setoid s)) : A :=
    if hq : ∃ x, e (f x) = q then g hq.choose else Classical.ofNonempty
  refine ⟨fun y => k (e y), fun _ _ h => congrArg k ((he ..).mpr h), ?_⟩
  intro x
  have hx : ∃ x', e (f x') = e (f x) := ⟨x, rfl⟩
  exact (dite_eq_left hx : k (e (f x)) = g hx.choose).trans (h ((he ..).mp hx.choose_spec))
section Monoid
variable [CommMonoid K] {T U : X → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.congr (h : V.Pure T) (e : ∀ x, T x = U x) : V.Pure U :=
  funext e ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pure_const (V : View S X) (c : K) : V.Pure (fun _ => c) :=
  ⟨∅, c, fun _ _ => 1, fun _ => has_const .., by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Has.pure {s : S} (h : V.Has s T) : V.Pure T := by
  classical
  refine ⟨{s}, 1, fun i x => if i = s then T x else 1, ?_, by simp⟩
  intro i x y e
  dsimp only
  split
  · subst i; exact h e
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.mul (h : V.Pure T) (k : V.Pure U) :
    V.Pure (fun x => T x * U x) := by
  classical
  obtain ⟨s, c, f, hf, he⟩ := h
  obtain ⟨t, d, g, hg, he'⟩ := k
  refine ⟨s ∪ t, c * d, fun i x =>
    (if i ∈ s then f i x else 1) * (if i ∈ t then g i x else 1), ?_, ?_⟩
  · intro i x y e
    dsimp only
    rw [hf i e, hg i e]
  · intro x
    dsimp only
    rw [he, he', mul_mul_mul_comm, Finset.prod_mul_distrib,
      Finset.prod_ite_mem, Finset.prod_ite_mem]
    simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pure_prod {I : Type*} {s : Finset I} {T : I → X → K}
    (h : ∀ i ∈ s, V.Pure (T i)) : V.Pure (fun x => ∏ i ∈ s, T i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using V.pure_const (1 : K)
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.pow (h : V.Pure T) (n : ℕ) : V.Pure (fun x => T x ^ n) := by
  induction n with
  | zero => simpa using V.pure_const (1 : K)
  | succ n ih => simpa only [pow_succ] using ih.mul h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.mono (h : V.Pure T) {V' : View S X} (he : let _vs := @View.supData; V ≤ V') : V'.Pure T := by
  obtain ⟨s, c, f, hf, e⟩ := h
  exact ⟨s, c, f, fun i => (hf i).mono he, e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.comap (h : V.Pure T) (f : Y → X) :
    (V.comap f).Pure (fun y => T (f y)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, c, fun i y => g i (f y), fun i => (hg i).comap f, fun y => e (f y)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.pull (h : V.Pure T) {f : Y → X} (hf : let _vs := @View.supData; V.comap f ≤ W) :
    W.Pure (fun y => T (f y)) :=
  (h.comap f).mono hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.exists_extend {f : X → Y} (h : (W.comap f).Pure T) :
    ∃ T', W.Pure T' ∧ ∀ x, T' (f x) = T x := by
  obtain ⟨s, c, g, hg, e⟩ := h
  obtain ⟨g', hg'⟩ := Classical.axiomOfChoice fun i => (hg i).exists_extend
  refine ⟨fun y => c * ∏ i ∈ s, g' i y, ⟨s, c, g', fun i => (hg' i).1, fun _ => rfl⟩, ?_⟩
  intro x
  simp only [e, fun i => (hg' i).2 x]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.map (h : V.Pure T) (p : S → S') : (V.map p).Pure T := by
  obtain ⟨s, c, g, hg, e⟩ := h
  rw [funext e]
  exact (pure_const _ c).mul (pure_prod fun i _ => ((hg i).map p).pure)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.tmul (h : V.Pure T) {U : Y → K} (k : W.Pure U) :
    (V.prod W).Pure (tmul T U) :=
  let _vs := @View.supData
  ((h.comap Prod.fst).mono le_sup_left).mul ((k.comap Prod.snd).mono le_sup_right)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pure_tpi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {T : ∀ i, A i → K} (h : ∀ i, (V i).Pure (T i)) : (pi V).Pure (tpi T) :=
  pure_prod (fun i _ => ((h i).comap (fun x : ∀ i, A i => x i)).mono (le_join _ i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Pure.hom {K' : Type} [CommMonoid K'] {F : Type*} [FunLike F K K'] [MonoidHomClass F K K']
    (h : V.Pure T) (f : F) : V.Pure (fun x => f (T x)) := by
  obtain ⟨s, c, g, hg, e⟩ := h
  exact ⟨s, f c, fun i x => f (g i x), fun i => (hg i).comp f,
    fun x => by simp only [e, map_mul, Erdos322Aux.rootAlias27]⟩
end Monoid
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pure_eq [CommMonoidWithZero K] [DecidableEq Y] (hs : W.Separates)
    {f g : X → Y} (hf : let _vs := @View.supData; W.comap f ≤ V) (hg : let _vs := @View.supData; W.comap g ≤ V) :
    V.Pure (fun x => if f x = g x then (1 : K) else 0) := by
  classical
  let s := W.finite_supp.toFinset
  refine ⟨s, 1, fun i x => if W.rel i (f x) (g x) then 1 else 0, ?_, ?_⟩
  · intro i x y e
    have he : W.rel i (f x) (g x) ↔ W.rel i (f y) (g y) :=
      ⟨fun h => W.trans (W.symm (hf e)) (W.trans h (hg e)),
       fun h => W.trans (hf e) (W.trans h (W.symm (hg e)))⟩
    simp only [he]
  · intro x
    have he : (∀ i ∈ s, W.rel i (f x) (g x)) ↔ f x = g x := by
      constructor
      · intro h
        apply hs
        intro i
        by_cases hi : i ∈ W.supp
        · exact h i (by simpa [s])
        · exact W.rel_of_notMem hi _ _
      · intro h
        simp [h, View.refl]
    simp only [one_mul, Finset.prod_boole, he]
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pure_view_iff {S X K : Type} [CommMonoid K] [Finite X] (L : Layout S X) (T : X → K) :
    L.view.Pure T ↔ L.Pure T := Iff.rfl
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end Source373
section Source374
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
variable {S X Y Z K : Type} [CommRing K] {R : Subring K}
  {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {T : X → K} {U : Y → K} {V : Z → K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_iff [Fintype X] :
    L.IRes R T M U ↔ ∃ f : X × Y → R,
      (L.prod M).Pure f ∧ ∀ y, U y = ∑ x, T x * f (x, y) := by
  simp only [IRes, finsum_eq_sum_of_fintype]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IRes.trans [Finite X] [Finite Y]
    (h : L.IRes R T M U) (k : M.IRes R U N V) : L.IRes R T N V := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  rw [ires_iff] at h k ⊢
  obtain ⟨f, hf, e⟩ := h
  obtain ⟨g, hg, e'⟩ := k
  let a (p : (X × Z) × Y) := (p.1.1, p.2)
  let b (p : (X × Z) × Y) := (p.2, p.1.2)
  have ha : ((L.prod N).prod M).Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1, h.2⟩
  have hb : ((L.prod N).prod M).Local (M.prod N) b := fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine ⟨_, ((hf.pull ha).mul (hg.pull hb)).contract, ?_⟩
  intro z
  simp only [e', e, a, b, Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IRes.res (h : L.IRes R T M U) : L.Res T M U := by
  obtain ⟨_, hf, e⟩ := h
  exact ⟨_, hf.hom R.subtype, e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_top : L.IRes ⊤ T M U ↔ L.Res T M U := by
  refine ⟨IRes.res, ?_⟩
  rintro ⟨_, hf, e⟩
  let i : K →+* (⊤ : Subring K) := (RingHom.id K).codRestrict ⊤ (by simp)
  exact ⟨_, hf.hom i, e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IRes.map {S' : Type} (h : L.IRes R T M U) (p : S → S') :
    (L.map p).IRes R T (M.map p) U := by
  obtain ⟨f, hf, e⟩ := h
  exact ⟨f, by rw [← map_prod]; exact hf.map p, e⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IRes.pull [Finite X] (R : Subring K) (T : X → K)
    {f : Y → X} (hf : M.Local L f) : L.IRes R T M (fun y => T (f y)) := by
  classical
  let := Fintype.ofFinite X
  refine ires_iff.mpr ⟨_, pure_eq (L.local_fst M) (hf.comp (L.local_snd M)), fun y => ?_⟩
  simp [apply_ite (fun x : R => (x : K))]
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end Source374
section Source375
section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis View
variable {S X Y Z K : Type} [CommRing K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_push_kernel [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} {L : Layout S Y} {M : Layout S Z} {f : X → Y}
    {T : X → K} {U : Z → K} {k : X × Z → R}
    (hk : ((L.view.comap f).prod M.view).Pure k)
    (h : ∀ z, U z = ∑ x, T x * k (x, z)) :
    L.IRes R (push f T) M U := by
  let := Fintype.ofFinite Y
  change ((L.prod M).view.comap (Prod.map f id)).Pure k at hk
  obtain ⟨k', hk', h'⟩ := hk.exists_extend
  refine ires_iff.mpr ⟨k', hk', fun z => ?_⟩
  rw [sum_push_mul, h]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun c : R => T x * (c : K)) (h' (x, z)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_push_push [Finite X] [Finite Y] [Finite Z]
    (R : Subring K) {L : Layout S Y} {M : Layout S Z} {f : X → Y} {g : X → Z}
    (T : X → K) (h : let _vs := @View.supData; M.view.comap g ≤ L.view.comap f) :
    L.IRes R (push f T) M (push g T) := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  classical
  let := Fintype.ofFinite X
  apply ires_push_kernel (k := fun p => if g p.1 = p.2 then 1 else 0)
  · exact View.pure_eq M.separates_view (fun _ _ _ k => h k.1) le_sup_right
  · intro z
    rw [push_apply]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : g x = z <;> simp [hx]
end OAI.NumberTheory.Transcendence.Tensor.Layout
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View
open OAI.NumberTheory.Transcendence.Tensor
variable {S X Y Z K : Type} [CommRing K]
section
variable [Finite X] [Finite Y] {R : Subring K} {V : View S X} {W : View S Y}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_to_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : let _vs := @View.supData; V ≤ L.view.comap f) :
    L.IRes R (push f T) V.layout (V.expand T) :=
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  Layout.ires_push_push R T (by rwa [comap_encode])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_of_expand (R : Subring K) (T : X → K)
    (L : Layout S Y) (f : X → Y) (h : let _vs := @View.supData; L.view.comap f ≤ V) :
    V.layout.IRes R (V.expand T) L (push f T) :=
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  Layout.ires_push_push R T (by rwa [comap_encode])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IRes.trans {T : X → K} {U : Y → K} {P : View S Z} {u : Z → K}
    (h : V.IRes R T W U) (k : W.IRes R U P u) : V.IRes R T P u :=
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  Layout.IRes.trans h k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_mono (R : Subring K) (T : X → K) {V' : View S X} (h : let _vs := @View.supData; V' ≤ V) :
    V.IRes R T V' T :=
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  ires_of_expand R T V'.layout V'.encode (by rwa [comap_encode])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_refl (R : Subring K) (V : View S X) (T : X → K) : V.IRes R T V T :=
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  ires_mono R T le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_push (R : Subring K) (T : X → K) (f : X → Y) (h : let _vs := @View.supData; W.comap f ≤ V) :
    V.IRes R T W (push f T) := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  unfold IRes expand
  rw [push_push]
  exact ires_of_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_of_push (R : Subring K) (T : X → K) (f : X → Y) (h : let _vs := @View.supData; V ≤ W.comap f) :
    W.IRes R (push f T) V T := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  unfold IRes expand
  rw [push_push]
  exact ires_to_expand R T W.layout (W.encode ∘ f)
    (by rw [← comap_comap, comap_encode]; exact h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_equiv (R : Subring K) {T : X → K} {U : Y → K}
    (e : X ≃ Y) (h : let _vs := @View.supData; W.comap e ≤ V) (hT : ∀ x, U (e x) = T x) :
    V.IRes R T W U := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  have hU : U = push e T := by simp [← funext hT, push_equiv, Function.comp_def]
  rw [hU]
  exact ires_push R T e h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_mul (T : X → K) {m : X → R} (hm : V.Pure m) :
    V.IRes R T V (fun x => T x * m x) := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  classical
  let := Fintype.ofFinite X
  apply Layout.ires_push_kernel
    (k := fun p => m p.1 * if V.encode p.1 = p.2 then 1 else 0)
  · rw [comap_encode]
    exact (hm.pull le_sup_left).mul (pure_eq V.layout.separates_view
      (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1) le_sup_right)
  · intro z
    rw [expand, push_apply]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : V.encode x = z <;> simp [hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IRes.map {T : X → K} {U : Y → K} {S' : Type}
    (h : V.IRes R T W U) (p : S → S') :
    (V.map p).IRes R T (W.map p) U :=
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  Layout.IRes.trans
    (ires_of_expand R T (V.layout.map p) V.encode
      (by rw [Layout.view_map, comap_map, comap_encode]))
    ((Layout.IRes.map h p).trans
      (ires_to_expand R U (W.layout.map p) W.encode
        (by rw [Layout.view_map, comap_map, comap_encode])))
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_append [Finite X] [Finite Y] {R : Subring K} {V : View S X}
    (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    V.IRes R T (V.prod L.view) (fun p => T p.1 * k p) := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  classical
  let := Fintype.ofFinite X
  let M := V.layout.prod L
  let g := Prod.map V.encode (id : Y → Y)
  have hg : M.view.comap g = V.prod L.view := by
    apply View.ext
    intro s x y
    exact and_congr (V.rel_layout_encode s x.1 y.1) Iff.rfl
  refine Layout.IRes.trans ?_ (ires_to_expand R _ M g hg.ge)
  apply Layout.ires_push_kernel
    (k := fun p => k (p.1, p.2.2) * if V.encode p.1 = p.2.1 then 1 else 0)
  · rw [comap_encode]
    apply Pure.mul
    · exact hk.pull (fun _ _ _ h => ⟨h.1, h.2.2⟩)
    · exact pure_eq V.layout.separates_view
        (fun s _ _ h => (V.rel_layout_encode s _ _).mpr h.1)
        (fun _ _ _ h => h.2.1)
  · rintro ⟨x, y⟩
    rw [push_prod_left, push_apply]
    exact Finset.sum_congr rfl fun a _ => by by_cases ha : V.encode a = x <;> simp [ha]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_kernel_image [Fintype X] [Finite Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : let _vs := @View.supData; W.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    V.IRes R T (W.prod L.view) U := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  have e : U = push (Prod.map f id) (fun p => T p.1 * k p) := by
    funext ⟨y, z⟩
    rw [push_prod_left, push_apply_filter]
    exact h y z
  rw [e]
  exact (ires_append T hk).trans (ires_push R _ _ (prod_mono hf le_rfl))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_kernel [Finite X] [Fintype Y] [Finite Z] {R : Subring K}
    {V : View S X} {W : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (W.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    (V.prod W).IRes R T (V.prod L.view) U := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  classical
  let := Fintype.ofFinite X
  apply ires_kernel_image (f := Prod.fst) (k := fun p => k (p.1.1, p.1.2, p.2))
    le_sup_left (hk.pull (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩))
  intro x z
  rw [← push_apply_filter Prod.fst _ x, push_fst]
  exact h x z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_center_comap [Zero S] [Finite X] [Finite Y] (R : Subring K)
    (V : View S X) (f : Y → X) (T : X → K) :
    V.center.IRes R T (V.comap f).center (T ∘ f) := by
  classical
  let := Fintype.ofFinite Y
  let k (p : X × Y) : R := if f p.2 = p.1 then 1 else 0
  have hk : (V.center.prod (Layout.atom 0 Y).view).Pure k := by
    apply Has.pure (s := 0)
    intro p q h
    exact congrArg k (Prod.ext (h.1.2 rfl) (h.2 rfl))
  apply (ires_append T hk).trans
  have e : (fun p => T p.1 * k p) = push (fun y => (f y, y)) (T ∘ f) := by
    funext ⟨x, y⟩
    rw [push_apply, Finset.sum_eq_single y]
    · by_cases h : f y = x <;> simp [k, h]
    · intro b _ hb; simp [hb]
    · simp
  rw [e]
  exact ires_of_push R _ _ fun _ _ _ h => ⟨h.1.1, h.2⟩
end OAI.NumberTheory.ExtendedRiemannHypothesis.View
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open OAI.NumberTheory.ExtendedRiemannHypothesis View
variable {S X Y K : Type} [CommRing K] [Finite X] [Finite Y] {R : Subring K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_expand (R : Subring K) (L : Layout S X) (T : X → K) :
    L.IRes R T L.view.layout (L.view.expand T) := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  simpa only [push_id] using ires_to_expand R T L id (V := L.view) le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_of_expansion (R : Subring K) (L : Layout S X) (T : X → K) :
    L.view.layout.IRes R (L.view.expand T) L T := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  simpa only [push_id] using ires_of_expand R T L id (V := L.view) le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ires_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.IRes R T M.view U ↔ L.IRes R T M U := by
  let _vs := @View.supData
  let _fs := @View.finiteSpace
  unfold View.IRes
  exact ⟨fun h => (ires_expand ..).trans (h.trans (ires_of_expansion ..)),
         fun h => (ires_of_expansion ..).trans (h.trans (ires_expand ..))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res_view_iff {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} :
    L.view.Res T M.view U ↔ L.Res T M U :=
  ires_view_iff.trans ires_top
end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end Source375
section Source376
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
variable {S K X : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
    (p : Price W v) [Finite X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (V : View S X) (T : X → K) : WithBot ℝ :=
  let _fs := @View.finiteSpace
  p.val V.layout (V.expand T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def center [Zero S] (V : View S X) : ℝ :=
  (p.cost V.center 1).unbotD 0
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end Source376
section Source377
section
open OAI.NumberTheory.Transcendence.Tensor
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S X Y Z K : Type} [Field K] {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}
namespace FlexPrice
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem val_le_of_ires (p : FlexPrice S v) [Finite X] [Finite Y]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    (h : L.IRes R T M U) :
    p.val M U ≤ p.val L T := by
  let := Fintype.ofFinite X
  obtain ⟨k, hk, he⟩ := Layout.ires_iff.mp h
  exact p.mono_kernel (hk.hom R.subtype) (fun i => hR _ (k i).property) he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_bot (p : FlexPrice S v) : ∀ a ∈ (⊥ : Subring K), v a ≤ 1 := by
  intro a ha
  obtain ⟨n, rfl⟩ := Subring.mem_bot.mp ha
  exact p.ultra.apply_intCast_le_one (by simp) (map_one v) (by simp)
end FlexPrice
namespace Price
open View
variable (p : Price W v)
section
variable [Finite X] [Finite Y] {V : View S X} {V' : View S Y}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_le_of_ires {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {T : X → K} {U : Y → K} (h : V.IRes R T V' U) :
    p.cost V' U ≤ p.cost V T :=
  let _fs := @View.finiteSpace
  p.val_le_of_ires hR h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_le_of_res (p : Price W (trivAV K)) {T : X → K} {U : Y → K}
    (h : V.Res T V' U) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires (fun _ _ => trivAV_le_one _) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_mono {V' : View S X} (h : let _vs := @View.supData; V ≤ V') (T : X → K) :
    p.cost V T ≤ p.cost V' T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_mono _ T h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_push (T : X → K) (f : X → Y) (h : let _vs := @View.supData; V'.comap f ≤ V) :
    p.cost V' (push f T) ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_push _ T f h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_comap (V : View S Y) (f : X → Y) (T : X → K) :
    p.cost (V.comap f) T = p.cost V (push f T) :=
  let _vs := @View.supData
  le_antisymm
    (p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_of_push _ T f le_rfl))
    (p.cost_push T f le_rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_le_equiv (e : X ≃ Y) (h : let _vs := @View.supData; V'.comap e ≤ V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V' U ≤ p.cost V T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_equiv _ e h hT)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_equiv (e : X ≃ Y) (h : V'.comap e = V)
    {T : X → K} {U : Y → K} (hT : ∀ x, U (e x) = T x) :
    p.cost V T = p.cost V' U := by
  rw [← h, cost_comap, push_equiv]
  exact congrArg (p.cost V') (by simp [← funext hT, Function.comp_def])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_comap_equiv (V : View S Y) (e : X ≃ Y) (T : Y → K) :
    p.cost (V.comap e) (T ∘ e) = p.cost V T :=
  p.cost_equiv e rfl (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_center_comap [Zero S] (V : View S X) (f : Y → X) (T : X → K) :
    p.cost (V.comap f).center (T ∘ f) ≤ p.cost V.center T :=
  p.cost_le_of_ires p.toFlexPrice.integral_bot (ires_center_comap _ V f T)
end
section
variable [Finite X] [Finite Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_view (L : Layout S X) (T : X → K) :
    p.cost L.view T = p.val L T :=
  let _fs := @View.finiteSpace
  le_antisymm
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_expand _ L T))
    (p.val_le_of_ires p.toFlexPrice.integral_bot (Layout.ires_of_expansion _ L T))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_realize (L : Layout S Y) (f : X → Y) {V : View S X}
    (h : L.view.comap f = V) (T : X → K) :
    p.cost V T = p.val L (push f T) := by
  rw [← h, cost_comap, cost_view]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_map {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    let _fs := @View.finiteSpace
    p.cost (V.map q) T = p.val (V.layout.map q) (V.expand T) :=
  let _fs := @View.finiteSpace
  p.cost_realize _ V.encode (by rw [Layout.view_map, comap_map, comap_encode]) T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_map_eq_bot {I : Type} (V : View I X) (q : I → S) (T : X → K) :
    p.cost (V.map q) T = ⊥ ↔ V.expand T = 0 := by
  let _fs := @View.finiteSpace
  rw [cost_map, p.val_eq_bot]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_mul [Finite X] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {m : X → R} (hm : V.Pure m) :
    p.cost V (fun x => T x * m x) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_mul T hm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_append [Finite X] [Finite Y] {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} (T : X → K) {L : Layout S Y} {k : X × Y → R}
    (hk : (V.prod L.view).Pure k) :
    p.cost (V.prod L.view) (fun a => T a.1 * k a) ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_append T hk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_kernel_image [Fintype X] [Finite Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z} {f : X → Y} [DecidableEq Y]
    {T : X → K} {U : Y × Z → K} {k : X × Z → R}
    (hf : let _vs := @View.supData; V'.comap f ≤ V) (hk : (V.prod L.view).Pure k)
    (h : ∀ y z, U (y, z) = ∑ x with f x = y, T x * k (x, z)) :
    p.cost (V'.prod L.view) U ≤ p.cost V T :=
  p.cost_le_of_ires hR (ires_kernel_image hf hk h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_kernel [Finite X] [Fintype Y] [Finite Z]
    {R : Subring K} (hR : ∀ a ∈ R, v a ≤ 1)
    {V : View S X} {V' : View S Y} {L : Layout S Z}
    {T : X × Y → K} {U : X × Z → K} {k : X × Y × Z → R}
    (hk : (V.prod (V'.prod L.view)).Pure k)
    (h : ∀ x z, U (x, z) = ∑ y, T (x, y) * k (x, y, z)) :
    p.cost (V.prod L.view) U ≤ p.cost (V.prod V') T :=
  p.cost_le_of_ires hR (ires_kernel hk h)
section
variable [Finite X] {V : View S X}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_eq_bot {T : X → K} : p.cost V T = ⊥ ↔ V.expand T = 0 :=
  let _fs := @View.finiteSpace
  p.val_eq_bot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_eq_bot_of_separates (h : V.Separates) {T : X → K} :
    p.cost V T = ⊥ ↔ T = 0 :=
  p.cost_eq_bot.trans (h.expand_eq_zero T)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_zero (V : View S X) : p.cost V 0 = ⊥ :=
  p.cost_eq_bot.mpr V.expand_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_smul (V : View S X) (c : K) (T : X → K) :
    p.cost V (c • T) = logBot (v c) + p.cost V T := by
  let _fs := @View.finiteSpace
  rw [cost, expand_smul, p.val_smul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_le_cost (h : V.Separates) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.cost V T := by
  let _fs := @View.finiteSpace
  rw [← h.expand_encode T x]
  exact p.entry_le_val ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_atom (s : S) (T : X → K) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    p.cost (atom s X) T = logBot (v (T x)) := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_atom s T x hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_atom_one (s : S) (X : Type) [Finite X] [Nonempty X] :
    p.cost (atom s X) 1 = 0 := by
  rw [← Layout.view_atom, cost_view]
  exact p.val_one _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_nonneg (p : Price W (trivAV K)) (V : View S X) {T : X → K}
    (h : V.expand T ≠ 0) :
    0 ≤ p.cost V T :=
  let _fs := @View.finiteSpace
  p.val_nonneg V.layout h
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_tmul [Finite X] [Finite Y] (V : View S X) (V' : View S Y)
    (T : X → K) (U : Y → K) :
    p.cost (V.prod V') (tmul T U) = p.cost V T + p.cost V' U := by
  let _fs := @View.finiteSpace
  have h : (V.layout.prod V'.layout).view.comap (Prod.map V.encode V'.encode) =
      V.prod V' := by
    apply View.ext
    intro s x y
    exact and_congr (V.rel_layout_encode s x.1 y.1) (V'.rel_layout_encode s x.2 y.2)
  rw [cost_realize _ _ _ h, push_tmul, p.val_tmul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) (T : ∀ i, A i → K) :
    p.cost (View.pi V) (tpi T) = ∑ i, p.cost (V i) (T i) := by
  let _fs := @View.finiteSpace
  have h : (Layout.pi fun i => (V i).layout).view.comap
      (fun x i => (V i).encode (x i)) = View.pi V := by
    apply View.ext
    intro s x y
    exact forall_congr' fun i => (V i).rel_layout_encode s (x i) (y i)
  rw [cost_realize _ _ _ h, push_tpi, p.val_tpi]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_tpow [Finite X] (V : View S X) (T : X → K) (n : ℕ) :
    p.cost (V.pow n) (tpow T n) = n • p.cost V T := by
  simp [View.pow, tpow, cost_tpi]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_prod_one [Finite X] [Finite Y] (V : View S X) (V' : View S Y) :
    p.cost (V.prod V') 1 = p.cost V 1 + p.cost V' 1 := by
  simpa only [show tmul (1 : X → K) (1 : Y → K) = 1 from
    funext fun _ => one_mul _] using p.cost_tmul V V' 1 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cost_pi_one {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (V : ∀ i, View S (A i)) :
    p.cost (View.pi V) 1 = ∑ i, p.cost (V i) 1 := by
  rw [← p.cost_tpi]
  congr
  funext x
  simp [tpi_apply]
end Price
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end Source377
section Source378
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} (p : FlexPrice S v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Crude (s : Finset S) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
      L.supp ⊆ s →
      ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, p.val L (T i) ≤ b) →
        p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Fold (s : Finset S) (w : ℝ) : Prop :=
  ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
    L.supp ⊆ s →
    ∀ T : I → X → K, p.val L (∑ i, T i) ≤ soft w (fun i => p.val L (T i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Fold.crude {p : FlexPrice S v} {s : Finset S} {w : ℝ}
    (h : p.Fold s w) (hw : 0 ≤ w) : p.Crude s :=
  ⟨w, hw, fun hL T _ hub => (h hL T).trans (soft_le_add_log_card hw hub)⟩
variable {s : Finset S} {w : ℝ} {X I : Type} [Finite X] [Fintype I]
  {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma expBot_nsmul (x) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  simpa using expBot_sum (Finset.range n) (fun _ => x)
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply Flat.Profile.le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev word (T : I → X → K) (f : Fin n → I) := tpi (fun j => T (f j))
omit [Finite X] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pow_expand (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, tpi_apply, Fintype.prod_sum]
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma word_ires (R : Subring K) (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    (L.pow n).IRes R (word T f) (L.pow n) (word T g) := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h
  have hf : (L.pow n).Local (L.pow n) (fun x j => x (e j)) :=
    fun _ _ _ h j => h _
  have eq : (fun x => word T f (fun j => x (e j))) = word T g := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.IRes.pull _ _ hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private abbrev Fiber (a : I → Fin (n + 1)) := {f // wordType f = a}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def pot (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : Fiber a => p.val (L.pow n) (word T f.val)
open scoped Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma soft_expand (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => p.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => pot p w L T a) := by
  rw [nsmul_soft]
  simp only [pot, word, Layout.pow, p.val_tpi]
  exact soft_fiberwise w wordType _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pot_eq (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : Fiber a) :
    pot p w L T a = p.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card (Fiber a))) := by
  have : Nonempty (Fiber a) := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  exact le_antisymm (p.val_le_of_ires p.integral_bot (word_ires _ L T h))
    (p.val_le_of_ires p.integral_bot (word_ires _ L T h.symm))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Crude.fold_of_shared {p : FlexPrice S v} (h : p.Crude s)
    (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K) ≤
        ↑(w * Real.log (Fintype.card J))) :
    p.Fold s w := by
  classical
  obtain ⟨c, hc, h⟩ := h
  intro X I _ _ L hL T
  refine le_of_log_types I hc fun n => ?_
  rw [← p.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, soft_expand]
  have hLn := (L.supp_pow n).trans hL
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [Fintype.sum_empty, p.val_zero]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans ?_ (add_le_add le_rfl (hsh (Fiber a)))
  rw [← p.val_tmul]
  exact p.val_le_of_ires p.integral_bot (Layout.IRes.sum_shared hs hLn hLn fun g =>
    word_ires _ L T (f.property.trans g.property.symm))
omit [Finite X] [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma word_block {L : Layout S X} {T : I → X → K}
    (hb : IsBlock s L T) (n : ℕ) : IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma le_block_of_shared (hs : s.Nonempty) (hw : 0 ≤ w)
    (hsh : ∀ (J : Type) [Fintype J] [Nonempty J],
      ↑(w * Real.log (Fintype.card J)) ≤
        p.val (Layout.shared (Subtype.val : s → S) J) (shared s J K))
    {L : Layout S X} (hL : L.supp ⊆ s) {T : I → X → K} (hb : IsBlock s L T) :
    soft w (fun i => p.val L (T i)) ≤ p.val L (∑ i, T i) := by
  classical
  refine le_of_log_types I hw fun n => ?_
  rw [soft_expand, ← p.val_tpow, pow_expand]
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty (Fiber a) with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [pot_eq _ _ _ _ f]
  refine le_trans (add_le_add le_rfl (hsh (Fiber a))) ?_
  rw [← p.val_tmul]
  have hLn := (L.supp_pow n).trans hL
  exact p.val_le_of_ires p.integral_bot ((word_block hb n).extract hs hLn hLn
    Subtype.val Subtype.val_injective fun g =>
      word_ires _ L T (g.property.trans f.property.symm))
end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end Source378
end Port322
namespace Port322
section Source441
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PosPoly (I : Type) (m : ℕ) (R : Type) [CommRing R] :=
  MvPolynomial (I × Fin m) R
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
  {I : Type} [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Elementary (s : Set R) (M : Matrix I I R) : Prop :=
  (∃ d : I → Rˣ, M = Matrix.diagonal (fun i => (d i : R)) ∧
    ∀ i, ((d i : Rˣ) : R) ∈ s ∧ (((d i)⁻¹ : Rˣ) : R) ∈ s) ∨
  (∃ (i j : I) (a : R), i ≠ j ∧ M = Matrix.transvection i j a ∧ a ∈ s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def SmallMatrix (S : Finset R) (b : ℝ) : Matrix I I R → Prop :=
  Elementary (cost k S b : Set R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AdmitsPath (S : Finset R) {m : ℕ} (p D : ℕ) (H : ℝ) (len : ℕ)
    (u : I × Fin m → PosPoly I m R) (M : Matrix I I R) : Prop :=
  ∃ path : List (Module.End R (PosPoly I m R)),
    path.length ≤ len ∧
    (∀ t ∈ path, Move k S p D H t) ∧
    ∀ f, aeval u f = C (M.det ^ D) * path.prod f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def moveCost (b : ℝ) : ℝ := b*b + 4*b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ImplicitWittTransition : Prop :=
  let _wr := @W.ringData.{0}
  ∀ {I J A : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]
    {p m : ℕ} [Fact p.Prime]
    {k₀ R : Type} [Field k₀] [CommRing R] [CharP R p] [Algebra k₀ R]
    (S : Finset R) (b : ℝ) (_ : 1 ≤ b)
    (F : A → MvPolynomial J (W p (m + 1) k₀)) (_ : ∀ a, (F a).totalDegree ≤ b)
    (c : J → R) (_ : ∀ j, c j ∈ cost k₀ S b)
    (x y : I → J)
    (z : J → W p (m + 1) (PosPoly I m R))
    (_ : ∀ a, eval₂Hom (W.map (C.comp (algebraMap k₀ R))) z (F a) = 0)
    (_ : ∀ j, W.base (z j) = C (c j))
    (_ : ∀ i n, (z (x i)).slot n.succ = X (i, n))
    (B : J → I → R) (_ : ∀ j i, B j i ∈ cost k₀ S b)
    (L : J → A → R) (_ : ∀ j a, L j a ∈ cost k₀ S b)
    (_ : ∀ j t, (∑ a, L j a *
        eval₂Hom ((algebraMap k₀ R).comp W.base) c (pderiv t (F a))) =
      (if t = j then (1 : R) else 0) - ∑ i, if t = x i then B j i else 0)
    (g : I → R) (_ : ∀ i, g i ∈ cost k₀ S b)
    (M : Matrix I I R) (_ : ∀ i j, M i j = g i * B (y i) j)
    (N : Matrix I I R) (_ : M*N = 1) (_ : ∀ i j, N i j ∈ cost k₀ S b)
    (ls : List (Matrix I I R)) (_ : ls.prod = M) (_ : ∀ G ∈ ls, SmallMatrix k₀ S b G)
    (D : ℕ),
    AdmitsPath k₀ S p D (moveCost b) (ls.length + 1)
      (fun (i, n) => C (g i ^ (p ^ (n.val + 1))) * (z (y i)).slot n.succ) M
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end Source441
section Source442
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.WittDifferential
open MvPolynomial OAI.NumberTheory.ABC.Witt
universe u
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R : Type u} {A : Type*} [CommRing R] [CommRing A] {σ : Type*}
omit [NeZero s] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem witt_mem (S : Subring R) (x : W p s R) :
    let _wr := @W.ringData.{u}
    x ∈ (W.map (p := p) (s := s) S.subtype).range ↔ ∀ j, x.slot j ∈ S := by
  intro _wr
  constructor
  · rintro ⟨y, rfl⟩ j; exact (y.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨x.slot j, h j⟩, rfl⟩
section
variable [CharP R p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem slot_mul_starts {j : Fin s} (x y : W p s R) (hx : x.Starts j.val) :
    let _wr := @W.ringData.{u}
    (x*y).slot j = W.base y ^ (p ^ j.val) * x.slot j := by
  intro _wr
  have hy : W.Starts 1 (y - W.teich (W.base y)) := W.starts_one_iff.mpr (by simp [W.base_teich])
  have hs := hx.mul hy
  rw [← W.slot_teich_mul,
    show x*y = W.teich (W.base y) * x + x*(y-W.teich (W.base y)) by ring,
    W.slot_add_of_starts _ _ (hs.mono (Nat.le_succ _)), hs _ (Nat.lt_succ_self _), add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem symbol_aux [Fintype σ] (φ : let _wr := @W.ringData.{u}; A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x y : σ → W p s R) (h : let _wr := @W.ringData.{u}; ∀ i, (x i - y i).Starts j.val) (f : MvPolynomial σ A) :
    let _wr := @W.ringData.{u}
    (eval₂Hom φ x f - eval₂Hom φ y f).Starts j.val ∧
      (eval₂Hom φ x f - eval₂Hom φ y f).slot j =
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) *
        (x i - y i).slot j := by
  intro _wr
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [W.Starts.zero, W.slot_zero]
  | add f g hf hg =>
    rw [map_add, map_add, add_sub_add_comm]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [W.slot_add_of_starts _ _ hg.1, hf.2, hg.2]
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X f k hf =>
    have hxy : W.base (x k) = W.base (y k) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact h k 0 hj)
    rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X',
      show eval₂Hom φ x f * x k - eval₂Hom φ y f * y k =
        (eval₂Hom φ x f - eval₂Hom φ y f) * y k + (x k-y k) * eval₂Hom φ x f by ring]
    refine ⟨(hf.1.mul_right _).add ((h k).mul_right _), ?_⟩
    rw [W.slot_add_of_starts _ _ ((h k).mul_right _), slot_mul_starts _ _ hf.1,
      slot_mul_starts _ _ (h k), hf.2, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← hxy]
      exact Finset.sum_congr rfl fun _ _ => by rw [← iterateFrobenius_def]; ring
    · rw [Finset.sum_eq_single k]
      · simp [iterateFrobenius_def]
      · intro i _ ne; simp [Ne.symm ne]
      · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cut (j : Fin s) (x : W p s R) : W p s R :=
  W.mk (fun k => if k.val < j.val then x.slot k else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem symbol_cut [Fintype σ] (φ : let _wr := @W.ringData.{u}; A →+* W p s R) (j : Fin s) (hj : 0 < j.val)
    (x : σ → W p s R) (f : MvPolynomial σ A) :
    let _wr := @W.ringData.{u}
    (eval₂Hom φ (fun i => cut j (x i)) f).slot j =
    (eval₂Hom φ x f).slot j -
      ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j := by
  intro _wr
  have hsplit (i : σ) : x i - cut j (x i) =
      W.mk (fun k => if k.val < j.val then 0 else (x i).slot k) := by
    rw [sub_eq_iff_eq_add]
    apply W.ext
    intro k
    rw [W.slot_add_of_disjoint]
    · by_cases h : k < j <;> simp [cut, h]
    · intro l
      by_cases h : l < j <;> simp [cut, h]
  have hs := symbol_aux φ j hj x (fun i => cut j (x i)) (fun i => by
    rw [hsplit]
    exact fun k hk => ite_eq_left hk) f
  rw [eq_sub_iff_add_eq]
  calc
    _ = (eval₂Hom φ (fun i => cut j (x i)) f).slot j +
        (eval₂Hom φ x f - eval₂Hom φ (fun i => cut j (x i)) f).slot j := by
      simp only [hs.2, hsplit, lt_self_iff_false, ↓reduceIte]
    _ = _ := by rw [← W.slot_add_of_starts _ _ hs.1, add_sub_cancel]
end
end OAI.NumberTheory.Vojta.Geometry.WittDifferential
end
end
end Source442
section Source443
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure EnergyFiltration (R : Type*) [CommRing R] where
  has : ℝ → R → Prop
  zero {d} : has d 0
  weaken {d e x} : has d x → d ≤ e → has e x
  add {d x y} : has d x → has d y → has d (x + y)
  neg {d x} : has d x → has d (-x)
  one : has 0 1
  mul {d e x y} : has d x → has e y → has (d + e) (x * y)
namespace EnergyFiltration
universe u
variable {R : Type u} {A σ ι : Type*} [CommRing R] [CommRing A] (F : EnergyFiltration R) {d e : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sub {x y} (hx : F.has d x) (hy : F.has d y) : F.has d (x - y) :=
  sub_eq_add_neg x y ▸ F.add hx (F.neg hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow {x} (hx : F.has d x) (n : ℕ) : F.has (n * d) (x ^ n) := by
  induction n with
  | zero => simpa using F.one
  | succ n ih => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact F.mul ih hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum {x : ι → R} {s : Finset ι} (h : ∀ i ∈ s, F.has d (x i)) :
    F.has d (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => F.add) F.zero h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prod {x : ι → R} {d : ι → ℝ} {s : Finset ι} (h : ∀ i ∈ s, F.has (d i) (x i)) :
    F.has (∑ i ∈ s, d i) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using F.one
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact F.mul h.1 (ih h.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma powerProduct {x : σ → R} {w : σ → ℝ}
    (h : ∀ i, F.has (w i) (x i)) (m : σ →₀ ℕ) :
    F.has (Finsupp.weight w m) (∏ i ∈ m.support, x i ^ m i) := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact F.prod (fun i _ => by rw [nsmul_eq_mul]; exact F.pow (h i) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eval₂_of_degree (φ : A →+* R) (hc : ∀ a, F.has 0 (φ a)) {x : σ → R}
    (hd : 0 ≤ d) (hx : ∀ i, F.has d (x i)) {f : MvPolynomial σ A} (he : f.totalDegree ≤ e) :
    F.has (e * d) (eval₂Hom φ x f) := by
  change F.has _ (eval₂ ..)
  rw [eval₂_eq]
  refine F.sum fun m hm => F.weaken (F.mul (hc _) (F.powerProduct hx m)) ?_
  simpa [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_mul] using
    mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (le_totalDegree hm)).trans he) hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def poly (w : σ → ℝ) : EnergyFiltration (MvPolynomial σ R) where
  has d f := ∀ m, F.has (d - Finsupp.weight w m) (f.coeff m)
  zero _ := by rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact F.zero
  weaken h le m := F.weaken (h m) (by gcongr)
  add h g m := by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact F.add (h m) (g m)
  neg h m := by rw [coeff_neg]; exact F.neg (h m)
  one m := by
    classical
    rw [coeff_one]
    split
    · subst m; simpa using F.one
    · exact F.zero
  mul h g m := by
    classical
    rw [coeff_mul]
    refine F.sum ?_
    rintro ⟨a, b⟩ hab
    obtain rfl : a+b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    exact F.weaken (F.mul (h a) (g b)) (by rw [map_add]; linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma poly_C (w : σ → ℝ) {x} (h : F.has d x) : (F.poly w).has d (C x) := by
  classical
  intro m
  rw [coeff_C]
  split
  · subst m; simpa using h
  · exact F.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma poly_X (w : σ → ℝ) (i : σ) : (F.poly w).has (w i) (X i) := by
  classical
  intro m
  rw [coeff_X]
  split
  · subst m; simpa [Finsupp.weight_apply] using F.one
  · exact F.zero
section
open AddMonoidAlgebra
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma single_rees (x : R) :
    (∀ a, F.has a ((single d x).coeff a)) ↔ F.has d x := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact F.zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def rees : Subring (AddMonoidAlgebra R ℝ) := {
  carrier := {x | ∀ a, F.has a (x.coeff a)}
  zero_mem' := fun _ => F.zero
  one_mem' := (F.single_rees (d := 0) 1).mpr F.one
  , add_mem' hx hy a := F.add (hx a) (hy a)
  neg_mem' hx a := F.neg (hx a)
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine F.sum fun b _ => ?_
    simpa using F.mul (hx b) (hy (-b+a)) }
variable {p s : ℕ} [Fact p.Prime]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem witt_rees {x : W p s R} :
    let _wr := @W.ringData.{u}
    (∀ j : Fin s, F.has (d * p ^ j.val) (x.slot j)) ↔
    W.teich (single d (1 : R)) * W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) F.rees.subtype).range := by
  intro _wr
  refine Iff.trans ?_ (Iff.symm (WittDifferential.witt_mem (p := p) (s := s) F.rees _))
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul, single_pow, one_pow, W.slot_map]
  change _ ↔ single _ 1 * single 0 _ ∈ _
  rw [single_mul_single, add_zero, one_mul, nsmul_eq_mul, Nat.cast_pow, mul_comm _ d]
  exact (F.single_rees _).symm
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Allowance where
  val : ℕ → ℝ
  nn : 0 ≤ val 0
  mono : Monotone val
  supadd : ∀ i j, val i + val j ≤ val (i+j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Allowance.nonneg (a : Allowance) (i : ℕ) :
    0 ≤ a.val i := a.nn.trans (a.mono i.zero_le)
variable {p s : ℕ} [Fact p.Prime]
open AddMonoidAlgebra in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem witt_allowance {x : W p s R} (a : Allowance) :
    let _wr := @W.ringData.{u}
    (∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)) ↔
    ∀ i : Fin s, W.teich (single (d + a.val i.val) (1 : R)) *
      W.map (singleZeroRingHom (M := ℝ)) (W.trunc (t := i.val + 1) i.isLt x) ∈
        (W.map (p := p) (s := i.val + 1) F.rees.subtype).range := by
  intro _wr
  simp only [← witt_rees, W.slot_trunc]
  constructor
  · intro h i j
    refine F.weaken (h _) ?_
    rw [Fin.val_castLE]
    have : a.val j.val ≤ a.val i.val := a.mono (Nat.le_of_lt_succ j.isLt)
    gcongr
  · intro h j; exact h j (Fin.last _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem witt_sum {a : Allowance} {x : ι → W p s R} {u : Finset ι}
    (h : ∀ b ∈ u, ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((x b).slot j)) :
    let _wr := @W.ringData.{u}
    ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) ((∑ b ∈ u, x b).slot j) := by
  intro _wr
  simp only [witt_allowance] at h ⊢
  intro i
  rw [map_sum, map_sum, Finset.mul_sum]
  exact sum_mem fun b hb => h b hb i
variable [CharP R p]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def witt (a : Allowance) :
    let _wr := @W.ringData.{u}
    EnergyFiltration (W p s R) :=
  let _wr := @W.ringData.{u}
  {
  has d x := ∀ j : Fin s, F.has ((d + a.val j.val) * p ^ j.val) (x.slot j)
  zero j := by rw [W.slot_zero]; exact F.zero
  weaken h le j := F.weaken (h j) (by gcongr)
  add hx hy := by
    simp only [witt_allowance] at hx hy ⊢
    intro i; rw [map_add, map_add, mul_add]; exact add_mem (hx i) (hy i)
  neg hx := by
    simp only [witt_allowance] at hx ⊢
    intro i; rw [map_neg, map_neg, mul_neg]; exact neg_mem (hx i)
  one j := by
    rw [← map_one W.teich, W.slot_teich]
    split
    · exact F.weaken F.one (by have := a.nonneg j.val; positivity)
    · exact F.zero
  mul {d e x y} hx hy := by
    rw [← W.sum_single x, ← W.sum_single y, Finset.sum_mul]
    refine F.witt_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine F.witt_sum fun j _ k => ?_
    rw [W.single_mul_single, W.slot_single]
    split
    · rename_i hk
      refine F.weaken (F.mul (F.pow (hx i) (p ^ j.val)) (F.pow (hy j) (p ^ i.val))) ?_
      rw [hk, pow_add]
      push_cast
      linarith only [mul_nonneg (sub_nonneg.mpr (a.supadd i.val j.val))
        (show 0 ≤ (p : ℝ)^i.val * p^j.val by positivity)]
    · exact F.zero
  }
end EnergyFiltration
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end Source443
section Source444
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
    (S : Finset R) {σ I : Type} {p m : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def costFil : EnergyFiltration R where
  has d x := x ∈ cost k S d
  zero := Submodule.zero_mem _
  weaken h le := cost_mono le h
  add := Submodule.add_mem _
  neg := Submodule.neg_mem _
  one := one_mem_cost le_rfl
  mul := mul_mem_cost
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exps_induction {P : (σ →₀ ℕ) → Prop} (e : σ →₀ ℕ)
    (zero : P 0) (step : ∀ e i, P e → P (e + Finsupp.single i 1)) : P e := by
  refine Finsupp.induction₂ e zero ?_
  intro i n e _ hn ih
  clear hn
  induction n with
  | zero => simpa using ih
  | succ n ih' =>
    rw [Finsupp.single_add, ← add_assoc]
    exact step _ _ ih'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma monomial_succ (e : σ →₀ ℕ) (i : σ) :
    monomial (e + Finsupp.single i 1) (1 : R) = monomial e 1 * X i := by
  rw [X, monomial_mul_monomial, mul_one]
section
variable (w : σ → ℝ) (u : σ → MvPolynomial σ R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma subst_monomial_cost (hu : ∀ i, ((EnergyFiltration.poly (costFil k S) w)).has (w i) (u i)) (e : σ →₀ ℕ) :
    ((EnergyFiltration.poly (costFil k S) w)).has (Finsupp.weight w e) (aeval (R := R) u (monomial e 1)) := by
  induction e using exps_induction with
  | zero => simpa using ((EnergyFiltration.poly (costFil k S) w)).one
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    exact ((EnergyFiltration.poly (costFil k S) w)).mul ih (by simpa [Finsupp.weight_apply] using hu i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma subst_diff (hu : ∀ i, ((EnergyFiltration.poly (costFil k S) w)).has (w i - 1) (u i - X i)) (e : σ →₀ ℕ) :
    ((EnergyFiltration.poly (costFil k S) w)).has (Finsupp.weight w e - 1) (aeval (R := R) u (monomial e 1) - monomial e 1) := by
  have hu' (i) : ((EnergyFiltration.poly (costFil k S) w)).has (w i) (u i) := by
    rw [← sub_add_cancel (u i) (X i)]
    exact ((EnergyFiltration.poly (costFil k S) w)).add (((EnergyFiltration.poly (costFil k S) w)).weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)
  induction e using exps_induction with
  | zero =>
    rw [monomial_zero', C_1, map_one, sub_self]
    exact ((EnergyFiltration.poly (costFil k S) w)).zero
  | step e i ih =>
    rw [monomial_succ, map_mul, aeval_X, map_add]
    have h := subst_monomial_cost k S w u hu' e
    rw [show Finsupp.weight w (Finsupp.single i 1) = w i by simp [Finsupp.weight_apply],
      ← sub_add_sub_cancel _ (aeval (R := R) u (monomial e 1) * (X i : MvPolynomial _ R)),
      ← mul_sub, ← sub_mul]
    exact ((EnergyFiltration.poly (costFil k S) w)).add (((EnergyFiltration.poly (costFil k S) w)).weaken (((EnergyFiltration.poly (costFil k S) w)).mul h (hu i)) (by linarith))
      (((EnergyFiltration.poly (costFil k S) w)).weaken (((EnergyFiltration.poly (costFil k S) w)).mul ih ((costFil k S).poly_X _ _)) (by linarith))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma subst_injective (hu : ∀ i, ((EnergyFiltration.poly (costFil k S) w)).has (w i - 1) (u i - X i)) :
    Function.Injective (aeval (R := R) u) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra hn
  classical
  obtain ⟨m, hm, hmax⟩ := f.support.exists_max_image (Finsupp.weight w)
    (Finset.nonempty_iff_ne_empty.mpr (by simpa))
  have h : (aeval u f - f).coeff m = 0 := by
    rw [f.as_sum, map_sum, ← Finset.sum_sub_distrib, coeff_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hb := subst_diff k S w u hu e m
    change _ ∈ cost k S _ at hb
    rw [cost_eq_bot, Submodule.mem_bot] at hb
    swap
    · linarith [hmax e he]
    rw [show monomial e (f.coeff e) = f.coeff e • monomial e (1 : R) by
        rw [← map_smul, smul_eq_mul, mul_one],
      map_smul, ← smul_sub, coeff_smul, hb, smul_zero]
  rw [hf, zero_sub, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_eq_zero] at h
  exact mem_support_iff.mp hm h
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def price (p : ℕ) (H : ℝ) (s : I × Fin m) : ℝ :=
  H * ((2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma price_weight (p : ℕ) (H : ℝ) (e : Exps I m) :
    Finsupp.weight (price p H) e = H * shiftEn p e := by
  simp only [shiftEn, Finsupp.weight_apply, Finsupp.sum, price, nsmul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma dev_nn [Fintype I] (p : ℕ) (D : ℝ) (e : Exps I m) :
    0 ≤ dev p D e := Finset.sum_nonneg fun _ _ => abs_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma move_nonlinear [Fintype I] (D H : ℝ) (hH : 0 < H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i)) :
    Move k S p D H (aeval u).toLinearMap := by
  have hc (e f : Exps I m) : (aeval u (monomial e (1 : R))).coeff f ∈
      cost k S (H * (shiftEn p e - shiftEn p f)) := by
    let F := (costFil k S).poly (price (I := I) (m := m) p H)
    have hx (i) : F.has (price p H i) (u i) := by
      rw [← sub_add_cancel (u i) (X i)]
      exact F.add (F.weaken (hu i) (by linarith)) ((costFil k S).poly_X _ _)
    have hb := subst_monomial_cost k S _ u hx e f
    rw [price_weight, price_weight, ← mul_sub] at hb
    exact hb
  refine ⟨subst_injective k S _ u hu, ?_, ?_⟩
  · intro e f hf
    by_contra! he
    have := hc e f
    rw [cost_eq_bot (mul_neg_of_pos_of_neg hH (by linarith)), Submodule.mem_bot] at this
    exact mem_support_iff.mp hf this
  · intro e f
    refine cost_mono ?_ (hc e f)
    gcongr; linarith [dev_nn p D e, dev_nn p D f]
variable (p) [Fact p.Prime] [CharP R p] [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mix (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (s : I × Fin m) : PosPoly I m R :=
  ∑ j, C (iterateFrobenius R p (s.2.val + 1) (M s.1 j)) * u (j, s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mix_mul (M N : Matrix I I R) (u : I × Fin m → PosPoly I m R) :
    mix p (M * N) u = mix p M (mix p N u) := by
  funext s
  simp only [mix, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mix_aeval (M : Matrix I I R) (u : I × Fin m → PosPoly I m R)
    (f : PosPoly I m R) :
    aeval (mix p M u) f = aeval u (aeval (mix p M X) f) := by
  suffices aeval (R := R) (mix p M u) = (aeval u).comp (aeval (mix p M X)) by rw [this]; rfl
  ext s
  simp [mix]
open OAI.NumberTheory.ABC.Witt in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mix_energy (M : Matrix I I R) (e f : Exps I m)
    (hf : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support) :
    shiftEn p f ≤ shiftEn p e := by
  unfold shiftEn
  refine Deg.aeval (Deg.monomial le_rfl) ?_ _ hf
  intro s
  refine Deg.sum fun j _ => ?_
  simpa only [zero_add] using (Deg.mul (Deg.C le_rfl) (Deg.X le_rfl))
variable [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mix_one (u : I × Fin m → PosPoly I m R) : mix p 1 u = u := by
  funext s; simp [mix, Matrix.one_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mix_injective (M : Matrix I I R) (hd : IsUnit M.det) :
    Function.Injective (aeval (R := R) (mix (m := m) p M X)) := by
  suffices Function.LeftInverse (aeval (mix p M⁻¹ X)) (aeval (R := R) (mix (m := m) p M X))
    from this.injective
  intro f
  rw [← mix_aeval, ← mix_mul, Matrix.mul_nonsing_inv _ hd, mix_one]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma move_shear (D H : ℝ) (hH : 0 ≤ H)
    (i j : I) (hij : i ≠ j) (x : R) (hx : x ∈ cost k S H) :
    Move k S p D H
      (aeval (mix (m := m) p (Matrix.transvection i j x) X)).toLinearMap := by
  let M := Matrix.transvection i j x
  refine ⟨mix_injective p M (by rw [Matrix.det_transvection_of_ne _ _ hij]; exact isUnit_one),
    mix_energy p M, ?_⟩
  intro e f
  change (aeval (mix p M X) (monomial e (1 : R))).coeff f ∈ _
  by_cases hn : f ∈ (aeval (mix p M X) (monomial e (1 : R))).support
  swap
  · rw [mem_support_iff, not_not] at hn
    rw [hn]; exact Submodule.zero_mem _
  let w (s : I × Fin m) := H * (if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0)
  have ww (g) : Finsupp.weight w g = H * rowWt p i g := by
    simp only [rowWt, w, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  let F := (costFil k S).poly w
  have hu (s) : F.has (w s) (mix p M X s) := by
    have hrep : mix p M X s =
        (X s : PosPoly I m R) +
        ∑ a, C (iterateFrobenius R p (s.2.val + 1)
          ((Matrix.single i j x : Matrix I I R) s.1 a)) * X (a, s.2) := by
      simp [mix, M, Matrix.transvection, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
    rw [hrep]
    refine F.add ((costFil k S).poly_X _ _) (F.sum fun a _ => ?_)
    rw [Matrix.single, Matrix.of_apply]
    split
    next he =>
      rw [iterateFrobenius_def]
      exact F.weaken
        (F.mul ((costFil k S).poly_C _ (pow_mem_cost hx _)) ((costFil k S).poly_X _ _))
        (by simp [w, ←he.1, ←he.2, Ne.symm hij, mul_comm])
    · rw [map_zero, map_zero, zero_mul]; exact F.zero
  have h := subst_monomial_cost k S w _ hu e f
  rw [ww, ww, ← mul_sub] at h
  have hd (g) : |rowWt p i g - D| ≤ dev p D (m := m) g :=
    Finset.single_le_sum (f := fun j => |rowWt p j g - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine cost_mono ?_ h
  exact mul_le_mul_of_nonneg_left (by
    linarith only [(abs_le.mp (hd e)).2, (abs_le.mp (hd f)).1, mix_energy p M e f hn]) hH
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def zrow (i : I) : Exps I m →+ ℤ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℤ) ^ (s.2.val + 1) else 0
omit [Fact p.Prime] [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma zrow_cast (i : I) (e : Exps I m) :
    (zrow p i e : ℝ) = rowWt p i e := by
  simp [zrow, rowWt, Finsupp.weight_apply, Finsupp.sum]
variable (d : I → Rˣ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma diag_monomial (e : Exps I m) :
    aeval (mix p (Matrix.diagonal (fun i => (d i : R))) X)
      (monomial e (1 : R)) = monomial e (((∏ i, d i ^ zrow p i e) : Rˣ) : R) := by
  induction e using exps_induction with
  | zero => simp
  | step e s ih =>
    have h : mix p (Matrix.diagonal (fun i => (d i : R))) X s =
        monomial (Finsupp.single s 1)
          (((∏ i, d i ^ zrow p i (Finsupp.single s 1)) : Rˣ) : R) := by
      suffices C (iterateFrobenius R p (s.2.val + 1) (d s.1)) * X s =
          monomial (Finsupp.single s 1) ((d s.1 ^ ((p : ℤ) ^ (s.2.val + 1)) : Rˣ) : R) by
        simpa [mix, Matrix.diagonal_apply, zrow, Finsupp.weight_apply, apply_ite]
      rw [iterateFrobenius_def, ← Int.natCast_pow, zpow_natCast, Units.val_pow_eq_pow_val]
      rw [X, C_mul_monomial, mul_one]
    rw [monomial_succ, map_mul, ih, aeval_X, h, monomial_mul_monomial]
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp only [map_add, zpow_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma path_diag (D : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hd : ∀ i, (d i : R) ∈ cost k S H ∧ ((d i)⁻¹ : Rˣ).val ∈ cost k S H) :
    AdmitsPath k S p D H 1
      (mix (m := m) p (Matrix.diagonal (fun i => (d i : R))) X)
      (Matrix.diagonal (fun i => (d i : R))) := by
  let M := Matrix.diagonal (fun i => (d i : R))
  let u := ∏ i, d i
  have he : M.det = (u : R) := by simp [M, u, Units.coe_prod]
  let v : R := ((u ^ D)⁻¹ : Rˣ).val
  let t : Module.End R (PosPoly I m R) := v • (aeval (mix p M X)).toLinearMap
  have htrep (f : PosPoly I m R) : aeval (mix p M X) f = C (M.det ^ D) * t f := by
    rw [he, ← smul_eq_C_mul]
    dsimp [t]
    rw [smul_smul, show (u : R) ^ D * v = 1 from Units.mul_inv (u ^ D), one_smul]
  refine ⟨[t], le_rfl, ?_, by simpa only [List.prod_singleton] using htrep⟩
  simp only [List.mem_singleton, forall_eq]
  have htmon (e : Exps I m) :
      t (monomial e 1) = monomial e (((∏ i, d i ^ (zrow p i e - D)) : Rˣ) : R) := by
    change v • aeval (mix p M X) (monomial e (1 : R)) = _
    rw [diag_monomial, ← map_smul, smul_eq_mul, mul_comm]
    simp only [v, u, zpow_sub, zpow_natCast, Finset.prod_mul_distrib, ← Finset.prod_pow,
      Finset.prod_inv_distrib, Units.val_mul]
  classical
  constructor
  · intro f g h
    exact mix_injective p M (by rw [he]; exact u.isUnit)
      (by rw [htrep f, h, ← htrep g])
  · intro e f hf
    rw [mem_support_iff, htmon, coeff_monomial] at hf
    split at hf
    · subst f; exact le_rfl
    · exact (hf rfl).elim
  · intro e f
    rw [htmon, coeff_monomial]
    split
    swap
    · exact Submodule.zero_mem _
    subst f
    have hz (i) (z : ℤ) :
        ((d i ^ z : Rˣ) : R) ∈ cost k S (H * |(z : ℝ)|) := by
      rw [mul_comm]
      cases z with
      | ofNat n => simpa using pow_mem_cost (hd i).1 n
      | negSucc n =>
        rw [show (Int.negSucc n : ℝ) = -((n+1 : ℕ) : ℝ) by simp, abs_neg,
          abs_of_nonneg (Nat.cast_nonneg _)]
        simpa [zpow_negSucc, ← inv_pow] using pow_mem_cost (hd i).2 (n+1)
    refine cost_mono (show H * dev p D e ≤ _ from ?_) ?_
    · rw [sub_self, add_zero]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (dev_nn p D e)) hH
    · rw [dev, Finset.mul_sum, Units.coe_prod]
      exact prod_mem_cost fun i _ => by
        simpa only [Int.cast_sub, Int.cast_natCast, zrow_cast]
          using hz i (zrow p i e - D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma path_comp (D : ℕ) (H : ℝ) (n l : ℕ) (M N : Matrix I I R)
    (u : I × Fin m → PosPoly I m R)
    (hM : AdmitsPath k S p D H n (mix (m := m) p M X) M)
    (hN : AdmitsPath k S p D H l u N) :
    AdmitsPath k S p D H (n+l) (mix p M u) (M*N) := by
  obtain ⟨q, hq, mq, eq⟩ := hM
  obtain ⟨r, hr, mr, er⟩ := hN
  refine ⟨r ++ q, by rw [List.length_append]; omega, ?_, ?_⟩
  · intro t ht; exact (List.mem_append.mp ht).elim (mr _) (mq _)
  · intro f
    rw [mix_aeval, eq, map_mul, aeval_C, er, Matrix.det_mul, mul_pow, map_mul,
      List.prod_append, Module.End.mul_apply, mul_assoc]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma path_of_unitriangular (D : ℕ) (b H : ℝ) (hH : 0 < H) (hb : b ≤ H)
    (u : I × Fin m → PosPoly I m R)
    (hu : ∀ i, ((costFil k S).poly (price p H)).has (price p H i - 1) (u i - X i))
    (ls : List (Matrix I I R)) (hl : ∀ G ∈ ls, SmallMatrix k S b G) :
    AdmitsPath k S p D H (ls.length+1) (mix p ls.prod u) ls.prod := by
  induction ls with
  | nil =>
    rw [List.prod_nil, mix_one]
    refine ⟨[(aeval u).toLinearMap], le_rfl, ?_, ?_⟩
    · simpa using move_nonlinear k S D H hH u hu
    · simp
  | cons G ls ih =>
    simp only [List.prod_cons, List.length_cons, mix_mul]
    rw [show ls.length + 1 + 1 = 1 + (ls.length + 1) by omega]
    simp only [List.forall_mem_cons] at hl
    refine path_comp k S p D H _ _ _ _ _ ?_ (ih hl.2)
    rcases hl.1 with ⟨d, rfl, hd⟩ | ⟨i, j, x, hij, rfl, hx⟩
    · exact path_diag k S p d D H hH.le fun i =>
        ⟨cost_mono hb (hd i).1, cost_mono hb (hd i).2⟩
    · refine ⟨[(aeval (mix p (Matrix.transvection i j x) X)).toLinearMap], le_rfl, ?_, ?_⟩
      · simpa using move_shear k S p D H hH.le i j hij x (cost_mono hb hx)
      · simp [Matrix.det_transvection_of_ne _ _ hij]
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end Source444
section Source445
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open MvPolynomial OAI.NumberTheory.ABC.Witt WittDifferential
universe u
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {R : Type u} {A : Type*} [CommRing R] [CommRing A] {σ : Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def capped (j : ℕ) (M : ℝ) (hM : 0 ≤ M) (hj : 0 < j) : EnergyFiltration.Allowance where
  val i := M * ((2 * i - (if i = j then 2 else 1) : ℕ) : ℝ)
  nn := by positivity
  mono := by
    intro a b h
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega
  supadd a b := by
    rw [← mul_add, ← Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Nat.cast_le.mpr
    split_ifs <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shiftRate (j : ℕ) : ℝ := ((2 * j - 1 : ℕ) : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slot_residual [Fintype σ] [CharP R p] (H : EnergyFiltration R)
    (φ : let _wr := @W.ringData.{u}; A →+* W p s R) (hc : ∀ a i, H.has 0 ((φ a).slot i))
    (f : MvPolynomial σ A) (D : ℝ) (hd : f.totalDegree ≤ D)
    (j : Fin s) (hj : 0 < j.val) (M b : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (x : σ → W p s R)
    (hx : ∀ i k, k < j → H.has ((b + M * shiftRate k.val) * p ^ k.val) ((x i).slot k)) :
    let _wr := @W.ringData.{u}
    H.has ((D*b + M * (shiftRate j.val - 1)) * p ^ j.val)
      ((eval₂Hom φ x f).slot j -
        ∑ i, iterateFrobenius R p j.val (W.base (eval₂Hom φ x (pderiv i f))) * (x i).slot j) := by
  intro _wr
  rw [← symbol_cut φ j hj x f]
  let a := capped j.val M hM hj
  have hx' (i) : (H.witt a).has b (cut j (x i)) := by
    intro k
    change H.has ((b + M * ((2 * k.val - (if k.val = j.val then 2 else 1) : ℕ) : ℝ)) * _)
      (if _ then _ else _)
    split
    next he =>
      rw [ite_eq_right (by omega)]; exact H.zero
    next =>
      split
      next hkj => exact hx i k hkj
      · exact H.zero
  have hc' (c) : (H.witt a).has 0 (φ c) := by
    intro i; exact H.weaken (hc _ _) (by have := a.nonneg i.val; positivity)
  have hr : shiftRate j.val - 1 = ((2*j.val - 2 : ℕ) : ℝ) := by
    unfold shiftRate
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show 2*j.val-1 = 2*j.val-2+1 by omega))
  rw [hr, show M * ((2*j.val - 2 : ℕ) : ℝ) = a.val j.val by simp [a, capped]]
  exact (H.witt a).eval₂_of_degree φ hc' hb hx' hd j
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end Source445

end Port322
