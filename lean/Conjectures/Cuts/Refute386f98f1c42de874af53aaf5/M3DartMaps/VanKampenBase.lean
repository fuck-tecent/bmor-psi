import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps.LiftCycle

/-!
# Algebraic Van Kampen Base Constructions

Defines `followToEdges`, `CappedPicture`, and the core constructors:
- `cappedEmpty`: empty word
- `cappedRelator`: closed path relator in `Γ`
- `cappedMirror`: orientation reversal (`innerChain` negation)
- `cappedRotate`: cyclic shift of the outer word
- `cappedConcat`: concatenation of two capped pictures
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section FollowEdges

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Extract the sequence of oriented edges along a valid path `Γ.follow x w = some y`. -/
def followToEdges (Γ : LabeledGraph S V) :
    ∀ (x : V) (w : List (SignedLetter S)) (y : V),
      Γ.follow x w = some y → List (OrientedEdge Γ)
  | _, [], _, _ => []
  | x, l :: w, y, h =>
    match hs : Γ.step x l with
    | none => by simp [LabeledGraph.follow_cons, hs] at h
    | some z =>
      ⟨x, l, z, hs⟩ :: followToEdges Γ z w y (by simpa [LabeledGraph.follow_cons, hs] using h)

lemma followToEdges_cons (Γ : LabeledGraph S V) (x z y : V) (l : SignedLetter S)
    (w : List (SignedLetter S)) (hs : Γ.step x l = some z)
    (h : Γ.follow x (l :: w) = some y) :
    followToEdges Γ x (l :: w) y h =
      ⟨x, l, z, hs⟩ :: followToEdges Γ z w y (by simpa [LabeledGraph.follow_cons, hs] using h) := by
  conv_lhs => unfold followToEdges
  split
  · next hs' => rw [hs] at hs'; cases hs'
  · next z' hs' =>
    have hzz : z' = z := Option.some.inj (hs'.symm.trans hs)
    subst hzz
    rfl

lemma followToEdges_length (Γ : LabeledGraph S V) (x : V) (w : List (SignedLetter S)) (y : V)
    (h : Γ.follow x w = some y) :
    (followToEdges Γ x w y h).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    cases hs : Γ.step x l with
    | none => simp [LabeledGraph.follow_cons, hs] at h
    | some z =>
      rw [followToEdges_cons Γ x z y l w hs h, List.length_cons, List.length_cons]
      exact congrArg Nat.succ (ih z _)

lemma followToEdges_letter (Γ : LabeledGraph S V) (x : V) (w : List (SignedLetter S)) (y : V)
    (h : Γ.follow x w = some y) (i : ℕ) (hi : i < w.length) :
    ((followToEdges Γ x w y h)[i]'(by rw [followToEdges_length]; exact hi)).letter = w[i]'hi := by
  induction w generalizing x i with
  | nil => simp at hi
  | cons l w ih =>
    cases hs : Γ.step x l with
    | none => simp [LabeledGraph.follow_cons, hs] at h
    | some z =>
      have hcons := followToEdges_cons Γ x z y l w hs h
      cases i with
      | zero =>
        simp only [hcons, List.getElem_cons_zero]
      | succ i =>
        simp only [hcons, List.getElem_cons_succ]
        exact ih z _ i (Nat.lt_of_succ_lt_succ hi)

lemma followToEdges_head_src (Γ : LabeledGraph S V) (x : V) (w : List (SignedLetter S)) (y : V)
    (h : Γ.follow x w = some y) (hpos : 0 < w.length) :
    ((followToEdges Γ x w y h)[0]'(by rw [followToEdges_length]; exact hpos)).src = x := by
  cases w with
  | nil => simp at hpos
  | cons l w =>
    cases hs : Γ.step x l with
    | none => simp [LabeledGraph.follow_cons, hs] at h
    | some z =>
      have hcons := followToEdges_cons Γ x z y l w hs h
      simp only [hcons, List.getElem_cons_zero]

lemma followToEdges_last_dst (Γ : LabeledGraph S V) (x : V) (w : List (SignedLetter S)) (y : V)
    (h : Γ.follow x w = some y) (hpos : 0 < w.length) :
    ((followToEdges Γ x w y h)[w.length - 1]'(by rw [followToEdges_length]; omega)).dst = y := by
  induction w generalizing x with
  | nil => simp at hpos
  | cons l w ih =>
    cases hs : Γ.step x l with
    | none => simp [LabeledGraph.follow_cons, hs] at h
    | some z =>
      have hcons := followToEdges_cons Γ x z y l w hs h
      cases w with
      | nil =>
        simp only [LabeledGraph.follow_cons, hs, Option.bind_some, LabeledGraph.follow_nil,
          Option.some.injEq] at h
        simp only [hcons, List.length_singleton, Nat.sub_self, List.getElem_cons_zero, h]
      | cons l2 w2 =>
        have hidx : (l :: l2 :: w2).length - 1 = (l2 :: w2).length - 1 + 1 := by simp
        simp only [hcons, hidx, List.getElem_cons_succ]
        exact ih z _ (Nat.succ_pos _)

lemma followToEdges_chain (Γ : LabeledGraph S V) (x : V) (w : List (SignedLetter S)) (y : V)
    (h : Γ.follow x w = some y) (i : ℕ) (hi : i + 1 < w.length) :
    ((followToEdges Γ x w y h)[i + 1]'(by rw [followToEdges_length]; exact hi)).src =
      ((followToEdges Γ x w y h)[i]'(by rw [followToEdges_length]; omega)).dst := by
  induction w generalizing x i with
  | nil => simp at hi
  | cons l w ih =>
    cases hs : Γ.step x l with
    | none => simp [LabeledGraph.follow_cons, hs] at h
    | some z =>
      have hcons := followToEdges_cons Γ x z y l w hs h
      cases i with
      | zero =>
        simp only [hcons, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
        exact followToEdges_head_src Γ z w y _ (Nat.lt_of_succ_lt_succ hi)
      | succ i =>
        simp only [hcons, List.getElem_cons_succ]
        exact ih z _ i (Nat.lt_of_succ_lt_succ hi)

end FollowEdges

section CappedPictureDef

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- A planar connected capped cone picture whose outer disk reads word `w` from `outerDarts 0`. -/
structure CappedPicture {S V : Type} [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] (Γ : LabeledGraph S V) (w : List (SignedLetter S)) where
  map : DartMap
  planar : map.IsPlanar
  conn : map.numComponents = 1
  outer : map.V
  outerDarts : Fin w.length → map.D
  outerDarts_src : ∀ i, map.src (outerDarts i) = outer
  outerDarts_inj : Function.Injective outerDarts
  outerDarts_surj : ∀ d, map.src d = outer → ∃ i, outerDarts i = d
  outerDarts_σ : ∀ i : Fin w.length,
    map.σ (outerDarts i) =
      outerDarts ⟨(i.1 + 1) % w.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  letter : map.D → SignedLetter S
  outer_letter : ∀ i, letter (outerDarts i) = w[i.1]'i.2
  edge : ∀ d : map.D, map.src d ≠ outer → OrientedEdge Γ
  edge_letter : ∀ d (h : map.src d ≠ outer), (edge d h).letter = letter d
  follow_σ_inner : ∀ d (h : map.src d ≠ outer),
    (edge (map.σ d) (by rw [map.src_σ]; exact h)).src = (edge d h).dst
  g : map.D → ConeGroup Γ
  g_base : ∀ h : 0 < w.length, g (outerDarts ⟨0, h⟩) = 1
  g_σ : ∀ d : map.D, g (map.σ d) = g d * evalLetter Γ (letter d)
  match_α_letter : ∀ d : map.D, letter (map.α d) = invLetter (letter d)
  match_α_g : ∀ d : map.D, g (map.α d) = g d * evalLetter Γ (letter d)

/-- Total 2-chain contributed by the interior (cone-disk) darts of a capped picture. -/
noncomputable def CappedPicture.innerChain {Γ : LabeledGraph S V} {w : List (SignedLetter S)}
    (C : CappedPicture Γ w) : Chain2 Γ :=
  ∑ d : { d : C.map.D // C.map.src d ≠ C.outer }, triChain Γ (C.g d.1) (C.edge d.1 d.2)

/-- Transport a capped picture across an equality of outer words. -/
def CappedPicture.cast {Γ : LabeledGraph S V} {w₁ w₂ : List (SignedLetter S)}
    (h : w₁ = w₂) (C : CappedPicture Γ w₁) : CappedPicture Γ w₂ :=
  h ▸ C

lemma CappedPicture.g_outer_eq {Γ : LabeledGraph S V} {w : List (SignedLetter S)}
    (C : CappedPicture Γ w) (i : Fin w.length) :
    C.g (C.outerDarts i) = evalWord Γ (w.take i.1) := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero =>
    simp [C.g_base hk]
  | succ k ih =>
    have hk' : k < w.length := Nat.lt_of_succ_lt hk
    have hmod : (k + 1) % w.length = k + 1 := Nat.mod_eq_of_lt hk
    have hσ := C.outerDarts_σ ⟨k, hk'⟩
    have hidx : (⟨(k + 1) % w.length, Nat.mod_lt _ (by omega)⟩ : Fin w.length) = ⟨k + 1, hk⟩ :=
      Fin.ext hmod
    rw [hidx] at hσ
    rw [← hσ, C.g_σ, C.outer_letter, ih hk']
    have htake : w.take (k + 1) = w.take k ++ [w[k]'hk'] := List.take_succ_eq_append_getElem hk'
    rw [htake, evalWord_append, evalWord_singleton]

end CappedPictureDef

section BaseConstructors

variable {S V : Type} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- Single-vertex empty dart map. -/
def emptyDartMap : DartMap where
  V := Unit
  finV := inferInstance
  decV := inferInstance
  D := Empty
  finD := inferInstance
  decD := inferInstance
  src := Empty.elim
  α := 1
  σ := 1
  α_invol d := d.elim
  α_ne_self d := d.elim
  src_σ d := d.elim
  σ_trans d := d.elim

/-- Empty capped picture for the empty word `[]`. -/
def cappedEmpty (Γ : LabeledGraph S V) : CappedPicture Γ [] where
  map := emptyDartMap
  planar := by
    have hDF : emptyDartMap.numDartFaces = 0 := by
      unfold DartMap.numDartFaces
      have : IsEmpty (Quot emptyDartMap.SameFace) := ⟨fun q => by
        induction q using Quot.ind with
        | _ d => exact d.elim⟩
      have : Fintype (Quot emptyDartMap.SameFace) := Fintype.ofIsEmpty
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
    have hC : emptyDartMap.numComponents = 1 := by
      unfold DartMap.numComponents
      have : Unique (Quot emptyDartMap.SameComp) :=
        ⟨⟨Quot.mk emptyDartMap.SameComp ()⟩, fun q => by
          induction q using Quot.ind with
          | _ u => cases u; rfl⟩
      exact Nat.card_unique
    have hIso : emptyDartMap.numIsolated = 1 := by
      unfold DartMap.numIsolated
      have hset : Finset.univ.filter (fun v : emptyDartMap.V => ∀ d : emptyDartMap.D, emptyDartMap.src d ≠ v) =
          Finset.univ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro d; exact d.elim
      rw [hset, Finset.card_univ]
      exact Fintype.card_unit
    have hV : Fintype.card emptyDartMap.V = 1 := Fintype.card_unit
    have hE : emptyDartMap.numEdges = 0 := by
      unfold DartMap.numEdges
      change Fintype.card Empty / 2 = 0
      simp
    unfold DartMap.IsPlanar DartMap.numFaces
    rw [hV, hE, hDF, hIso, hC]
    norm_num
  conn := by
    unfold DartMap.numComponents
    have : Unique (Quot emptyDartMap.SameComp) :=
      ⟨⟨Quot.mk emptyDartMap.SameComp ()⟩, fun q => by
        induction q using Quot.ind with
        | _ u => cases u; rfl⟩
    exact Nat.card_unique
  outer := ()
  outerDarts i := Fin.elim0 i
  outerDarts_src i := Fin.elim0 i
  outerDarts_inj i := Fin.elim0 i
  outerDarts_surj d := d.elim
  outerDarts_σ i := Fin.elim0 i
  letter d := d.elim
  outer_letter i := Fin.elim0 i
  edge d _ := d.elim
  edge_letter d _ := d.elim
  follow_σ_inner d _ := d.elim
  g d := d.elim
  g_base h := by simp at h
  g_σ d := d.elim
  match_α_letter d := d.elim
  match_α_g d := d.elim

/-- Cyclic shift permutation `i ↦ (i + 1) % m` on `Fin m` (`m > 0`). -/
def finSuccPerm (m : ℕ) (hm : 0 < m) : Equiv.Perm (Fin m) where
  toFun i := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
  invFun i := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  left_inv i := by
    apply Fin.ext
    change ((i.1 + 1) % m + m - 1) % m = i.1
    by_cases h : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt h]
      have h1 : i.1 + 1 + m - 1 = i.1 + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · have h1 : i.1 + 1 = m := by omega
      rw [h1, Nat.mod_self]
      have h2 : 0 + m - 1 = m - 1 := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv i := by
    apply Fin.ext
    change ((i.1 + m - 1) % m + 1) % m = i.1
    by_cases h0 : i.1 = 0
    · rw [h0]
      have h1 : 0 + m - 1 = m - 1 := by omega
      have hlt : m - 1 < m := by omega
      rw [h1, Nat.mod_eq_of_lt hlt, Nat.sub_add_cancel hm, Nat.mod_self]
    · have h1 : i.1 + m - 1 = (i.1 - 1) + m := by omega
      have hlt : i.1 - 1 < m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      have h2 : i.1 - 1 + 1 = i.1 := by omega
      rw [h2, Nat.mod_eq_of_lt i.2]

lemma finSuccPerm_pow (m : ℕ) (hm : 0 < m) (k : ℕ) (i : Fin m) :
    ((finSuccPerm m hm ^ k) i).1 = (i.1 + k) % m := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((finSuccPerm m hm ^ k) i).1 + 1) % m = (i.1 + (k + 1)) % m
    rw [ih, Nat.mod_add_mod, add_assoc]

lemma finSuccPerm_trans (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    SameOrbit (finSuccPerm m hm) i j := by
  refine ⟨(j.1 + m - i.1) % m, Fin.ext ?_⟩
  rw [finSuccPerm_pow, Nat.add_mod_mod]
  have h1 : i.1 + (j.1 + m - i.1) = j.1 + m := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

/-- Capped picture for a closed path relator `Γ.follow x w = some x`. -/
noncomputable def cappedRelator (Γ : LabeledGraph S V) (x : V) (w : List (SignedLetter S))
    (hfollow : Γ.follow x w = some x) : CappedPicture Γ w := by
  by_cases hm0 : w.length = 0
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hm0
    exact (cappedEmpty Γ).cast hnil.symm
  · have hm : 0 < w.length := Nat.pos_of_ne_zero hm0
    let m := w.length
    let edges := followToEdges Γ x w x hfollow
    have helen : edges.length = m := followToEdges_length Γ x w x hfollow
    let σBool : Equiv.Perm (Bool × Fin m) :=
      { toFun := fun p => if p.1 then (true, (finSuccPerm m hm)⁻¹ p.2) else (false, finSuccPerm m hm p.2)
        invFun := fun p => if p.1 then (true, finSuccPerm m hm p.2) else (false, (finSuccPerm m hm)⁻¹ p.2)
        left_inv := fun ⟨b, i⟩ => by cases b <;> simp
        right_inv := fun ⟨b, i⟩ => by cases b <;> simp }
    let αBool : Equiv.Perm (Bool × Fin m) :=
      { toFun := fun p => (!p.1, p.2)
        invFun := fun p => (!p.1, p.2)
        left_inv := fun ⟨b, i⟩ => by cases b <;> rfl
        right_inv := fun ⟨b, i⟩ => by cases b <;> rfl }
    have hσ_pow_false : ∀ (k : ℕ) (i : Fin m),
        (σBool ^ k) (false, i) = (false, (finSuccPerm m hm ^ k) i) := by
      intro k
      induction k with
      | zero => intro i; rfl
      | succ k ih =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        rfl
    have hσ_pow_true : ∀ (k : ℕ) (i : Fin m),
        (σBool ^ k) (true, i) = (true, ((finSuccPerm m hm)⁻¹ ^ k) i) := by
      intro k
      induction k with
      | zero => intro i; rfl
      | succ k ih =>
        intro i
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        rfl
    let M : DartMap :=
      { V := Bool
        finV := inferInstance
        decV := inferInstance
        D := Bool × Fin m
        finD := inferInstance
        decD := inferInstance
        src := Prod.fst
        α := αBool
        σ := σBool
        α_invol := fun ⟨b, i⟩ => by cases b <;> rfl
        α_ne_self := fun ⟨b, i⟩ h => by cases b <;> simp [αBool] at h
        src_σ := fun ⟨b, i⟩ => by cases b <;> rfl
        σ_trans := fun ⟨b1, i1⟩ ⟨b2, i2⟩ hsrc => by
          simp only at hsrc
          subst hsrc
          cases b1
          · rcases finSuccPerm_trans m hm i1 i2 with ⟨k, hk⟩
            exact ⟨k, by rw [hσ_pow_false, hk]⟩
          · rcases (sameOrbit_inv (finSuccPerm m hm) i1 i2).mpr (finSuccPerm_trans m hm i1 i2) with ⟨k, hk⟩
            exact ⟨k, by rw [hσ_pow_true, hk]⟩ }
    have hM_conn : M.numComponents = 1 := by
      unfold DartMap.numComponents
      have hft : M.SameComp false true :=
        Relation.ReflTransGen.single ⟨(false, ⟨0, hm⟩), rfl, rfl⟩
      have : Unique (Quot M.SameComp) :=
        ⟨⟨Quot.mk M.SameComp false⟩, fun q => by
          induction q using Quot.ind with
          | _ b =>
            cases b
            · rfl
            · exact Quot.sound (dmSameCompSymm M hft)⟩
      exact Nat.card_unique
    have hM_DF : M.numDartFaces = m := by
      unfold DartMap.numDartFaces
      rw [← Fintype.card_fin m, ← Nat.card_eq_fintype_card]
      let f : Bool × Fin m → Fin m := fun p => if p.1 then p.2 else (finSuccPerm m hm)⁻¹ p.2
      have hf_φ : ∀ p : Bool × Fin m, f (M.φ p) = f p := by
        rintro ⟨b, i⟩
        cases b
        · change f (αBool (σBool⁻¹ (false, i))) = f (false, i)
          simp [f, αBool, σBool]
        · change f (αBool (σBool⁻¹ (true, i))) = f (true, i)
          simp [f, αBool, σBool]
      have hf_pow : ∀ (k : ℕ) (p : Bool × Fin m), f ((M.φ ^ k) p) = f p := by
        intro k
        induction k with
        | zero => intro p; rfl
        | succ k ih =>
          intro p
          rw [pow_succ', Equiv.Perm.mul_apply, hf_φ, ih]
      refine Nat.card_congr ?_
      refine
        { toFun := Quot.lift f (fun p1 p2 ⟨k, hk⟩ => by rw [← hk, hf_pow])
          invFun := fun i => Quot.mk M.SameFace (true, i)
          left_inv := fun q => by
            induction q using Quot.ind with
            | _ p =>
              rcases p with ⟨b, i⟩
              cases b
              · change Quot.mk M.SameFace (true, (finSuccPerm m hm)⁻¹ i) = Quot.mk M.SameFace (false, i)
                exact Quot.sound (sameOrbit_symm ⟨1, by
                  change αBool (σBool⁻¹ (false, i)) = (true, (finSuccPerm m hm)⁻¹ i)
                  rfl⟩)
              · rfl
          right_inv := fun i => rfl }
    have hM_iso : M.numIsolated = 0 := by
      unfold DartMap.numIsolated
      have hset : Finset.univ.filter (fun v : Bool => ∀ d : Bool × Fin m, d.1 ≠ v) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h
        exact h (b, ⟨0, hm⟩) rfl
      exact hset ▸ Finset.card_empty
    have hM_planar : M.IsPlanar := by
      unfold DartMap.IsPlanar DartMap.numFaces DartMap.numEdges
      have hcardV : Fintype.card M.V = 2 := Fintype.card_bool
      have hcardD : Fintype.card M.D = 2 * m := by
        change Fintype.card (Bool × Fin m) = 2 * m
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rw [hcardV, hcardD, hM_DF, hM_iso, hM_conn]
      have hdiv : 2 * m / 2 = m := by omega
      rw [hdiv]
      omega
    have hclosed : evalWord Γ w = 1 := evalWord_closed_eq_one Γ x w hfollow
    refine
      { map := M
        planar := hM_planar
        conn := hM_conn
        outer := false
        outerDarts := fun i => (false, i)
        outerDarts_src := fun _ => rfl
        outerDarts_inj := fun i j h => congrArg Prod.snd h
        outerDarts_surj := fun ⟨b, i⟩ h => by
          simp only [M] at h
          subst h
          exact ⟨i, rfl⟩
        outerDarts_σ := fun i => rfl
        letter := fun ⟨b, i⟩ => if b then invLetter (w[i.1]'i.2) else w[i.1]'i.2
        outer_letter := fun _ => rfl
        edge := fun ⟨b, i⟩ hb =>
          (edges[i.1]'(by rw [helen]; exact i.2)).rev
        edge_letter := fun ⟨b, i⟩ hb => by
          have hbt : b = true := by cases b; exact (hb rfl).elim; rfl
          subst hbt
          simp only [OrientedEdge.rev, ↓reduceIte]
          exact congrArg invLetter (followToEdges_letter Γ x w x hfollow i.1 i.2)
        follow_σ_inner := fun ⟨b, i⟩ hb => by
          have hbt : b = true := by cases b; exact (hb rfl).elim; rfl
          subst hbt
          change (edges[((finSuccPerm m hm)⁻¹ i).1]'(by rw [helen]; exact ((finSuccPerm m hm)⁻¹ i).2)).dst =
            (edges[i.1]'(by rw [helen]; exact i.2)).src
          by_cases hi0 : i.1 = 0
          · have hprev : ((finSuccPerm m hm)⁻¹ i).1 = m - 1 := by
              change (i.1 + m - 1) % m = m - 1
              rw [hi0]
              have : 0 + m - 1 = m - 1 := by omega
              rw [this, Nat.mod_eq_of_lt (by omega)]
            have hdst : (edges[((finSuccPerm m hm)⁻¹ i).1]'(by rw [helen]; exact ((finSuccPerm m hm)⁻¹ i).2)).dst = x := by
              simp only [hprev]
              exact followToEdges_last_dst Γ x w x hfollow hm
            have hsrc : (edges[i.1]'(by rw [helen]; exact i.2)).src = x := by
              simp only [hi0]
              exact followToEdges_head_src Γ x w x hfollow hm
            exact hdst.trans hsrc.symm
          · have hprev : ((finSuccPerm m hm)⁻¹ i).1 = i.1 - 1 := by
              change (i.1 + m - 1) % m = i.1 - 1
              have h1 : i.1 + m - 1 = (i.1 - 1) + m := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hstep := followToEdges_chain Γ x w x hfollow (i.1 - 1) (by omega)
            have hadd : i.1 - 1 + 1 = i.1 := by omega
            simp only [hprev]
            simpa [hadd] using hstep.symm
        g := fun ⟨b, i⟩ => if b then evalWord Γ (w.take (i.1 + 1)) else evalWord Γ (w.take i.1)
        g_base := fun h => by simp
        g_σ := fun ⟨b, i⟩ => by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            change evalWord Γ (w.take ((i.1 + 1) % m)) = evalWord Γ (w.take i.1) * evalLetter Γ (w[i.1]'i.2)
            by_cases hlt : i.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hlt, List.take_succ_eq_append_getElem i.2,
                evalWord_append, evalWord_singleton]
            · have heq : i.1 + 1 = m := by omega
              rw [heq, Nat.mod_self, List.take_zero, evalWord_nil]
              have htake : w = w.take i.1 ++ [w[i.1]'i.2] := by
                have h1 := List.take_succ_eq_append_getElem i.2
                rw [heq] at h1
                simpa [m] using h1
              rw [← evalWord_singleton, ← evalWord_append, ← htake, hclosed]
          · simp only [↓reduceIte]
            change evalWord Γ (w.take (((finSuccPerm m hm)⁻¹ i).1 + 1)) =
              evalWord Γ (w.take (i.1 + 1)) * evalLetter Γ (invLetter (w[i.1]'i.2))
            rw [List.take_succ_eq_append_getElem i.2, evalWord_append, evalWord_singleton,
              mul_assoc, evalLetter_mul_inv, mul_one]
            by_cases hi0 : i.1 = 0
            · have hprev : ((finSuccPerm m hm)⁻¹ i).1 = m - 1 := by
                change (i.1 + m - 1) % m = m - 1
                rw [hi0]
                have : 0 + m - 1 = m - 1 := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              rw [hprev, Nat.sub_add_cancel hm, hi0, List.take_zero, evalWord_nil]
              simpa [m] using hclosed
            · have hprev : ((finSuccPerm m hm)⁻¹ i).1 = i.1 - 1 := by
                change (i.1 + m - 1) % m = i.1 - 1
                have h1 : i.1 + m - 1 = (i.1 - 1) + m := by omega
                rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hprev, Nat.sub_add_cancel (by omega)]
        match_α_letter := fun ⟨b, i⟩ => by
          cases b <;> simp [M, αBool]
        match_α_g := fun ⟨b, i⟩ => by
          cases b
          · change evalWord Γ (w.take (i.1 + 1)) = evalWord Γ (w.take i.1) * evalLetter Γ (w[i.1]'i.2)
            rw [List.take_succ_eq_append_getElem i.2, evalWord_append, evalWord_singleton]
          · change evalWord Γ (w.take i.1) =
              evalWord Γ (w.take (i.1 + 1)) * evalLetter Γ (invLetter (w[i.1]'i.2))
            rw [List.take_succ_eq_append_getElem i.2, evalWord_append, evalWord_singleton,
              mul_assoc, evalLetter_mul_inv, mul_one] }

/-- Mirror image of a capped picture: reverses `w` to `invWord w` and negates `innerChain`. -/
noncomputable def cappedMirror {Γ : LabeledGraph S V} {w : List (SignedLetter S)}
    (C : CappedPicture Γ w) : CappedPicture Γ (invWord w) where
  map := mirrorMap C.map
  planar := (mirrorMap_isPlanar C.map).mpr C.planar
  conn := C.conn
  outer := C.outer
  outerDarts i :=
    C.outerDarts ⟨w.length - 1 - i.1, by
      have hlen : (invWord w).length = w.length := by simp [invWord]
      omega⟩
  outerDarts_src i := C.outerDarts_src _
  outerDarts_inj i j h := by
    have hlen : (invWord w).length = w.length := by simp [invWord]
    have h1 := congrArg Fin.val (C.outerDarts_inj h)
    dsimp only at h1
    apply Fin.ext
    omega
  outerDarts_surj d hd := by
    rcases C.outerDarts_surj d hd with ⟨j, rfl⟩
    have hlen : (invWord w).length = w.length := by simp [invWord]
    refine ⟨⟨w.length - 1 - j.1, by omega⟩, ?_⟩
    congr 1
    apply Fin.ext
    dsimp only
    omega
  outerDarts_σ i := by
    have hlen : (invWord w).length = w.length := by simp [invWord]
    have hi : i.1 < (invWord w).length := i.2
    have hm : 0 < w.length := by omega
    apply C.map.σ.injective
    have hinv : ∀ x : C.map.D, C.map.σ (C.map.σ⁻¹ x) = x := Equiv.apply_symm_apply C.map.σ
    change C.map.σ (C.map.σ⁻¹ (C.outerDarts ⟨w.length - 1 - i.1, by omega⟩)) =
      C.map.σ (C.outerDarts ⟨w.length - 1 - (i.1 + 1) % (invWord w).length, by
        have hlt := Nat.mod_lt (i.1 + 1) (by omega : 0 < (invWord w).length); omega⟩)
    rw [hinv, C.outerDarts_σ]
    congr 1
    apply Fin.ext
    change w.length - 1 - i.1 = (w.length - 1 - (i.1 + 1) % (invWord w).length + 1) % w.length
    have hmod : (i.1 + 1) % (invWord w).length = (i.1 + 1) % w.length :=
      congrArg ((i.1 + 1) % ·) hlen
    rw [hmod]
    by_cases hlt : i.1 + 1 < w.length
    · rw [Nat.mod_eq_of_lt hlt]
      have h1 : w.length - 1 - (i.1 + 1) + 1 = w.length - 1 - i.1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · have heq : i.1 + 1 = w.length := by omega
      rw [heq, Nat.mod_self]
      have h1 : w.length - 1 - 0 + 1 = w.length := by omega
      rw [h1, Nat.mod_self]
      omega
  letter d := invLetter (C.letter d)
  outer_letter i := by
    have hlen : (invWord w).length = w.length := by simp [invWord]
    change invLetter (C.letter (C.outerDarts ⟨w.length - 1 - i.1, by omega⟩)) = (invWord w)[i.1]'i.2
    rw [C.outer_letter]
    simp [invWord]
  edge d h := (C.edge d h).rev
  edge_letter d h := by
    simp [OrientedEdge.rev, C.edge_letter d h]
  follow_σ_inner d h := by
    let d' : C.map.D := d
    have hd' : C.map.src d' ≠ C.outer := h
    have hinv_src : C.map.src (C.map.σ⁻¹ d') ≠ C.outer := by
      rw [dmSrcσInv C.map d']; exact hd'
    have h1 := C.follow_σ_inner (C.map.σ⁻¹ d') hinv_src
    have h2 : C.map.σ (C.map.σ⁻¹ d') = d' := Equiv.apply_symm_apply C.map.σ d'
    have haux : ∀ (x : C.map.D) (hx : C.map.src x ≠ C.outer), x = d' →
        (C.edge (C.map.σ⁻¹ d') hinv_src).dst = (C.edge x hx).src →
        (C.edge (C.map.σ⁻¹ d') hinv_src).dst = (C.edge d' hd').src := by
      rintro _ _ rfl hEq; exact hEq
    exact haux (C.map.σ (C.map.σ⁻¹ d')) _ h2 h1.symm
  g d := C.g d * evalLetter Γ (C.letter d)
  g_base h := by
    have hlen : (invWord w).length = w.length := by simp [invWord]
    have hm : 0 < w.length := by omega
    have hσ := C.outerDarts_σ ⟨w.length - 1, by omega⟩
    have hmod : (w.length - 1 + 1) % w.length = 0 := by
      rw [Nat.sub_add_cancel hm, Nat.mod_self]
    have hidx : (⟨(w.length - 1 + 1) % w.length, Nat.mod_lt _ hm⟩ : Fin w.length) = ⟨0, hm⟩ :=
      Fin.ext hmod
    rw [hidx] at hσ
    change C.g (C.outerDarts ⟨w.length - 1 - 0, by omega⟩) *
        evalLetter Γ (C.letter (C.outerDarts ⟨w.length - 1 - 0, by omega⟩)) = 1
    rw [← C.g_σ]
    have hsub : (⟨w.length - 1 - 0, by omega⟩ : Fin w.length) = ⟨w.length - 1, by omega⟩ :=
      Fin.ext (Nat.sub_zero _)
    rw [hsub, hσ]
    exact C.g_base hm
  g_σ d := by
    let d' : C.map.D := d
    change C.g (C.map.σ⁻¹ d') * evalLetter Γ (C.letter (C.map.σ⁻¹ d')) =
      C.g d' * evalLetter Γ (C.letter d') * evalLetter Γ (invLetter (C.letter d'))
    rw [mul_assoc, evalLetter_mul_inv, mul_one, ← C.g_σ (C.map.σ⁻¹ d')]
    have h2 : C.map.σ (C.map.σ⁻¹ d') = d' := Equiv.apply_symm_apply C.map.σ d'
    rw [h2]
  match_α_letter d := by
    let d' : C.map.D := d
    change invLetter (C.letter (C.map.α d')) = invLetter (invLetter (C.letter d'))
    rw [C.match_α_letter d']
  match_α_g d := by
    let d' : C.map.D := d
    change C.g (C.map.α d') * evalLetter Γ (C.letter (C.map.α d')) =
      C.g d' * evalLetter Γ (C.letter d') * evalLetter Γ (invLetter (C.letter d'))
    rw [C.match_α_g d', C.match_α_letter d']

lemma cappedMirror_innerChain {Γ : LabeledGraph S V} {w : List (SignedLetter S)}
    (C : CappedPicture Γ w) :
    (cappedMirror C).innerChain = - C.innerChain := by
  unfold CappedPicture.innerChain cappedMirror
  change ∑ d : { d : C.map.D // C.map.src d ≠ C.outer },
      triChain Γ (C.g d.1 * evalLetter Γ (C.letter d.1)) (C.edge d.1 d.2).rev =
    - ∑ d : { d : C.map.D // C.map.src d ≠ C.outer }, triChain Γ (C.g d.1) (C.edge d.1 d.2)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have h := triChain_add_rev Γ (C.g d.1) (C.edge d.1 d.2)
  rw [C.edge_letter d.1 d.2] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Cyclic rotation of the outer word `l :: w ↦ w ++ [l]` by shifting base dart and left-translating `g`. -/
noncomputable def cappedRotate {Γ : LabeledGraph S V} {l : SignedLetter S} {w : List (SignedLetter S)}
    (C : CappedPicture Γ (l :: w)) : CappedPicture Γ (w ++ [l]) where
  map := C.map
  planar := C.planar
  conn := C.conn
  outer := C.outer
  outerDarts i :=
    C.outerDarts ⟨(i.1 + 1) % (w.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  outerDarts_src i := C.outerDarts_src _
  outerDarts_inj i j h := by
    have hlen : (w ++ [l]).length = w.length + 1 := by simp
    have h1 := congrArg Fin.val (C.outerDarts_inj h)
    dsimp only at h1
    apply Fin.ext
    by_cases hi : i.1 + 1 < w.length + 1 <;> by_cases hj : j.1 + 1 < w.length + 1
    · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1; omega
    · have hj' : j.1 + 1 = w.length + 1 := by omega
      rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at h1; omega
    · have hi' : i.1 + 1 = w.length + 1 := by omega
      rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at h1; omega
    · omega
  outerDarts_surj d hd := by
    rcases C.outerDarts_surj d hd with ⟨j, rfl⟩
    have hlen : (w ++ [l]).length = w.length + 1 := by simp
    refine ⟨⟨(j.1 + w.length) % (w.length + 1), by rw [hlen]; exact Nat.mod_lt _ (Nat.succ_pos _)⟩, ?_⟩
    congr 1
    apply Fin.ext
    change ((j.1 + w.length) % (w.length + 1) + 1) % (w.length + 1) = j.1
    rw [Nat.mod_add_mod]
    have h1 : j.1 + w.length + 1 = j.1 + (w.length + 1) := by omega
    have hj : j.1 < w.length + 1 := j.2
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  outerDarts_σ i := by
    have hlen : (w ++ [l]).length = w.length + 1 := by simp
    rw [C.outerDarts_σ]
    congr 1
    apply Fin.ext
    change ((i.1 + 1) % (w.length + 1) + 1) % (w.length + 1) =
      ((i.1 + 1) % (w ++ [l]).length + 1) % (w.length + 1)
    have hmod : (i.1 + 1) % (w ++ [l]).length = (i.1 + 1) % (w.length + 1) :=
      congrArg ((i.1 + 1) % ·) hlen
    rw [hmod]
  letter := C.letter
  outer_letter i := by
    have hlen : (w ++ [l]).length = w.length + 1 := by simp
    change C.letter (C.outerDarts ⟨(i.1 + 1) % (w.length + 1), _⟩) = (w ++ [l])[i.1]'i.2
    rw [C.outer_letter]
    by_cases hlt : i.1 < w.length
    · have hmod : (i.1 + 1) % (w.length + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : (l :: w)[(i.1 + 1) % (w.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _)) = w[i.1]'hlt := by
        simp only [hmod, List.getElem_cons_succ]
      rw [h1, List.getElem_append_left hlt]
    · have hi : i.1 = w.length := by omega
      have hmod : (i.1 + 1) % (w.length + 1) = 0 := by rw [hi, Nat.mod_self]
      have h1 : (l :: w)[(i.1 + 1) % (w.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _)) = l := by
        simp only [hmod, List.getElem_cons_zero]
      rw [h1, List.getElem_append_right (by omega)]
      have hsub : i.1 - w.length = 0 := by omega
      simp [hsub]
  edge := C.edge
  edge_letter := C.edge_letter
  follow_σ_inner := C.follow_σ_inner
  g d := (evalLetter Γ l)⁻¹ * C.g d
  g_base h := by
    have hσ := C.outerDarts_σ ⟨0, Nat.succ_pos _⟩
    have h01 : C.outerDarts ⟨(0 + 1) % (w.length + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ =
        C.map.σ (C.outerDarts ⟨0, Nat.succ_pos _⟩) := hσ.symm
    change (evalLetter Γ l)⁻¹ * C.g (C.outerDarts ⟨(0 + 1) % (w.length + 1), _⟩) = 1
    rw [h01, C.g_σ, C.g_base (Nat.succ_pos _), one_mul, C.outer_letter]
    simp
  g_σ d := by rw [C.g_σ, mul_assoc]
  match_α_letter := C.match_α_letter
  match_α_g d := by rw [C.match_α_g, mul_assoc]

/-- Concatenation of two capped pictures by merging their outer disks. -/
noncomputable def cappedConcat {Γ : LabeledGraph S V} {w₁ w₂ : List (SignedLetter S)}
    (C₁ : CappedPicture Γ w₁) (C₂ : CappedPicture Γ w₂) : CappedPicture Γ (w₁ ++ w₂) := by
  by_cases h1 : w₁.length = 0
  · have hnil : w₁ = [] := List.eq_nil_of_length_eq_zero h1
    exact C₂.cast (by rw [hnil, List.nil_append])
  · by_cases h2 : w₂.length = 0
    · have hnil : w₂ = [] := List.eq_nil_of_length_eq_zero h2
      exact C₁.cast (by rw [hnil, List.append_nil])
    · have hm1 : 0 < w₁.length := Nat.pos_of_ne_zero h1
      have hm2 : 0 < w₂.length := Nat.pos_of_ne_zero h2
      let a₁ : C₁.map.D := C₁.outerDarts ⟨w₁.length - 1, by omega⟩
      let a₂ : C₂.map.D := C₂.outerDarts ⟨w₂.length - 1, by omega⟩
      have hsrc_a1 : C₁.map.src a₁ = C₁.outer := C₁.outerDarts_src _
      have hsrc_a2 : C₂.map.src a₂ = C₂.outer := C₂.outerDarts_src _
      have hσa1 : C₁.map.σ a₁ = C₁.outerDarts ⟨0, hm1⟩ := by
        have h := C₁.outerDarts_σ ⟨w₁.length - 1, by omega⟩
        have hmod : (w₁.length - 1 + 1) % w₁.length = 0 := by rw [Nat.sub_add_cancel hm1, Nat.mod_self]
        simpa [a₁, hmod] using h
      have hσa2 : C₂.map.σ a₂ = C₂.outerDarts ⟨0, hm2⟩ := by
        have h := C₂.outerDarts_σ ⟨w₂.length - 1, by omega⟩
        have hmod : (w₂.length - 1 + 1) % w₂.length = 0 := by rw [Nat.sub_add_cancel hm2, Nat.mod_self]
        simpa [a₂, hmod] using h
      let Vsum := ({ v : C₁.map.V // v ≠ C₁.outer } ⊕ { v : C₂.map.V // v ≠ C₂.outer }) ⊕ Unit
      let mapV1 : C₁.map.V → Vsum := fun v =>
        if h : v = C₁.outer then Sum.inr () else Sum.inl (Sum.inl ⟨v, h⟩)
      let mapV2 : C₂.map.V → Vsum := fun v =>
        if h : v = C₂.outer then Sum.inr () else Sum.inl (Sum.inr ⟨v, h⟩)
      let srcNew : C₁.map.D ⊕ C₂.map.D → Vsum := fun d => match d with
        | Sum.inl d1 => mapV1 (C₁.map.src d1)
        | Sum.inr d2 => mapV2 (C₂.map.src d2)
      let αNew : Equiv.Perm (C₁.map.D ⊕ C₂.map.D) := Equiv.Perm.sumCongr C₁.map.α C₂.map.α
      let σBase : Equiv.Perm (C₁.map.D ⊕ C₂.map.D) := Equiv.Perm.sumCongr C₁.map.σ C₂.map.σ
      let σNew : Equiv.Perm (C₁.map.D ⊕ C₂.map.D) :=
        σBase * Equiv.swap (Sum.inl a₁) (Sum.inr a₂)
      have hpow_base_l : ∀ (n : ℕ) (x : C₁.map.D),
          (σBase ^ n) (Sum.inl x) = Sum.inl ((C₁.map.σ ^ n) x) := by
        intro n
        induction n with
        | zero => intro x; rfl
        | succ n ih =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl,
            pow_succ', Equiv.Perm.mul_apply]
      have hpow_base_r : ∀ (n : ℕ) (y : C₂.map.D),
          (σBase ^ n) (Sum.inr y) = Sum.inr ((C₂.map.σ ^ n) y) := by
        intro n
        induction n with
        | zero => intro y; rfl
        | succ n ih =>
          intro y
          rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inr,
            pow_succ', Equiv.Perm.mul_apply]
      have hdiff_σ : ¬ SameOrbit σBase (Sum.inl a₁) (Sum.inr a₂) := by
        rintro ⟨k, hk⟩
        rw [hpow_base_l] at hk
        cases hk
      have hmerge_σ := sameOrbit_mul_swap_diff σBase hdiff_σ
      have hspec_σ := mul_swap_sameOrbit_spec σNew (by simp) hmerge_σ
      have hid_σ : σNew * Equiv.swap (Sum.inl a₁) (Sum.inr a₂) = σBase := by
        simp [σNew, mul_assoc]
      rw [hid_σ] at hspec_σ
      let M : DartMap :=
        { V := Vsum
          finV := inferInstance
          decV := inferInstance
          D := C₁.map.D ⊕ C₂.map.D
          finD := inferInstance
          decD := inferInstance
          src := srcNew
          α := αNew
          σ := σNew
          α_invol := fun d => by
            cases d with
            | inl d1 => simp [αNew, C₁.map.α_invol]
            | inr d2 => simp [αNew, C₂.map.α_invol]
          α_ne_self := fun d h => by
            cases d with
            | inl d1 =>
              simp only [αNew, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at h
              exact C₁.map.α_ne_self d1 h
            | inr d2 =>
              simp only [αNew, Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.inr.injEq] at h
              exact C₂.map.α_ne_self d2 h
          src_σ := fun d => by
            by_cases hd1 : d = Sum.inl a₁
            · rw [hd1]
              have hstep : σNew (Sum.inl a₁) = Sum.inr (C₂.map.σ a₂) := by simp [σNew, σBase]
              rw [hstep]
              simp only [srcNew, mapV1, mapV2, C₂.map.src_σ, hsrc_a1, hsrc_a2, ↓reduceDIte]
            · by_cases hd2 : d = Sum.inr a₂
              · rw [hd2]
                have hstep : σNew (Sum.inr a₂) = Sum.inl (C₁.map.σ a₁) := by simp [σNew, σBase]
                rw [hstep]
                simp only [srcNew, mapV1, mapV2, C₁.map.src_σ, hsrc_a1, hsrc_a2, ↓reduceDIte]
              · have hstep : σNew d = σBase d := by
                  change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) d) = σBase d
                  rw [Equiv.swap_apply_of_ne_of_ne hd1 hd2]
                rw [hstep]
                cases d with
                | inl x => simp [srcNew, σBase, C₁.map.src_σ]
                | inr y => simp [srcNew, σBase, C₂.map.src_σ]
          σ_trans := fun x y hxy => by
            have hsrc_inr : ∀ z : C₁.map.D ⊕ C₂.map.D,
                srcNew z = Sum.inr () ↔
                  (∃ x1, z = Sum.inl x1 ∧ C₁.map.src x1 = C₁.outer) ∨
                  (∃ y2, z = Sum.inr y2 ∧ C₂.map.src y2 = C₂.outer) := by
              intro z
              cases z with
              | inl x1 =>
                simp only [srcNew, mapV1, Sum.inl.injEq, reduceCtorEq, false_and, exists_false,
                  or_false, exists_eq_left']
                by_cases h : C₁.map.src x1 = C₁.outer <;> simp [h]
              | inr y2 =>
                simp only [srcNew, mapV2, reduceCtorEq, false_and, exists_false, false_or,
                  Sum.inr.injEq, exists_eq_left']
                by_cases h : C₂.map.src y2 = C₂.outer <;> simp [h]
            by_cases hxo : srcNew x = Sum.inr ()
            · have hyo : srcNew y = Sum.inr () := hxy.symm.trans hxo
              have hx_orb : SameOrbit σNew x (Sum.inl a₁) := by
                rcases (hsrc_inr x).mp hxo with ⟨x1, rfl, hx1⟩ | ⟨y2, rfl, hy2⟩
                · rcases C₁.map.σ_trans x1 a₁ (hx1.trans hsrc_a1.symm) with ⟨k, hk⟩
                  exact (hspec_σ.2.1 _).mp (Or.inl ⟨k, by rw [hpow_base_l, hk]⟩)
                · rcases C₂.map.σ_trans y2 a₂ (hy2.trans hsrc_a2.symm) with ⟨k, hk⟩
                  exact (hspec_σ.2.1 _).mp (Or.inr ⟨k, by rw [hpow_base_r, hk]⟩)
              have hy_orb : SameOrbit σNew y (Sum.inl a₁) := by
                rcases (hsrc_inr y).mp hyo with ⟨x1, rfl, hx1⟩ | ⟨y2, rfl, hy2⟩
                · rcases C₁.map.σ_trans x1 a₁ (hx1.trans hsrc_a1.symm) with ⟨k, hk⟩
                  exact (hspec_σ.2.1 _).mp (Or.inl ⟨k, by rw [hpow_base_l, hk]⟩)
                · rcases C₂.map.σ_trans y2 a₂ (hy2.trans hsrc_a2.symm) with ⟨k, hk⟩
                  exact (hspec_σ.2.1 _).mp (Or.inr ⟨k, by rw [hpow_base_r, hk]⟩)
              exact sameOrbit_trans hx_orb (sameOrbit_symm hy_orb)
            · have hyo : srcNew y ≠ Sum.inr () := fun hy => hxo (hxy.trans hy)
              cases x with
              | inl x1 =>
                have hx1 : C₁.map.src x1 ≠ C₁.outer := fun h => hxo ((hsrc_inr _).mpr (Or.inl ⟨x1, rfl, h⟩))
                cases y with
                | inl y1 =>
                  have hy1 : C₁.map.src y1 ≠ C₁.outer := fun h => hyo ((hsrc_inr _).mpr (Or.inl ⟨y1, rfl, h⟩))
                  simp only [srcNew, mapV1, hx1, hy1, ↓reduceDIte] at hxy
                  have hxy' : C₁.map.src x1 = C₁.map.src y1 :=
                    congrArg Subtype.val (Sum.inl.inj (Sum.inl.inj hxy))
                  have hxa : ¬ SameOrbit σBase (Sum.inl x1) (Sum.inl a₁) := by
                    rintro ⟨k, hk⟩
                    rw [hpow_base_l] at hk
                    apply hx1
                    rw [← dmSrcσPow C₁.map k x1, Sum.inl.inj hk, hsrc_a1]
                  have hxb : ¬ SameOrbit σBase (Sum.inl x1) (Sum.inr a₂) := by
                    rintro ⟨k, hk⟩
                    rw [hpow_base_l] at hk
                    cases hk
                  rcases C₁.map.σ_trans x1 y1 hxy' with ⟨k, hk⟩
                  exact (sameOrbit_mul_swap_outside σBase hxa hxb).mpr ⟨k, by rw [hpow_base_l, hk]⟩
                | inr y2 =>
                  have hy2 : C₂.map.src y2 ≠ C₂.outer := fun h => hyo ((hsrc_inr _).mpr (Or.inr ⟨y2, rfl, h⟩))
                  simp only [srcNew, mapV1, mapV2, hx1, hy2, ↓reduceDIte] at hxy
                  cases hxy
              | inr x2 =>
                have hx2 : C₂.map.src x2 ≠ C₂.outer := fun h => hxo ((hsrc_inr _).mpr (Or.inr ⟨x2, rfl, h⟩))
                cases y with
                | inl y1 =>
                  have hy1 : C₁.map.src y1 ≠ C₁.outer := fun h => hyo ((hsrc_inr _).mpr (Or.inl ⟨y1, rfl, h⟩))
                  simp only [srcNew, mapV1, mapV2, hx2, hy1, ↓reduceDIte] at hxy
                  cases hxy
                | inr y2 =>
                  have hy2 : C₂.map.src y2 ≠ C₂.outer := fun h => hyo ((hsrc_inr _).mpr (Or.inr ⟨y2, rfl, h⟩))
                  simp only [srcNew, mapV2, hx2, hy2, ↓reduceDIte] at hxy
                  have hxy' : C₂.map.src x2 = C₂.map.src y2 :=
                    congrArg Subtype.val (Sum.inr.inj (Sum.inl.inj hxy))
                  have hxa : ¬ SameOrbit σBase (Sum.inr x2) (Sum.inl a₁) := by
                    rintro ⟨k, hk⟩
                    rw [hpow_base_r] at hk
                    cases hk
                  have hxb : ¬ SameOrbit σBase (Sum.inr x2) (Sum.inr a₂) := by
                    rintro ⟨k, hk⟩
                    rw [hpow_base_r] at hk
                    apply hx2
                    rw [← dmSrcσPow C₂.map k x2, Sum.inr.inj hk, hsrc_a2]
                  rcases C₂.map.σ_trans x2 y2 hxy' with ⟨k, hk⟩
                  exact (sameOrbit_mul_swap_outside σBase hxa hxb).mpr ⟨k, by rw [hpow_base_r, hk]⟩ }
      have hM_conn : M.numComponents = 1 := by
        have hcomp1 : ∀ u v : C₁.map.V, C₁.map.SameComp u v := by
          intro u v
          have : Finite (Quot C₁.map.SameComp) := Finite.of_surjective _ Quot.mk_surjective
          have := Fintype.ofFinite (Quot C₁.map.SameComp)
          have h1 : Fintype.card (Quot C₁.map.SameComp) = 1 := by
            have hc := C₁.conn
            unfold DartMap.numComponents at hc
            rwa [Nat.card_eq_fintype_card] at hc
          have hsub : Subsingleton (Quot C₁.map.SameComp) :=
            Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
          exact (dmQuotSameCompIff C₁.map).mp (Subsingleton.elim _ _)
        have hcomp2 : ∀ u v : C₂.map.V, C₂.map.SameComp u v := by
          intro u v
          have : Finite (Quot C₂.map.SameComp) := Finite.of_surjective _ Quot.mk_surjective
          have := Fintype.ofFinite (Quot C₂.map.SameComp)
          have h1 : Fintype.card (Quot C₂.map.SameComp) = 1 := by
            have hc := C₂.conn
            unfold DartMap.numComponents at hc
            rwa [Nat.card_eq_fintype_card] at hc
          have hsub : Subsingleton (Quot C₂.map.SameComp) :=
            Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
          exact (dmQuotSameCompIff C₂.map).mp (Subsingleton.elim _ _)
        have hmap1 : ∀ u v : C₁.map.V, C₁.map.SameComp u v → M.SameComp (mapV1 u) (mapV1 v) := by
          intro u v huv
          induction huv with
          | refl => exact dmSameCompRefl M _
          | tail _ hstep ih =>
            rcases hstep with ⟨d, rfl, rfl⟩
            exact dmSameCompTrans M ih (Relation.ReflTransGen.single ⟨Sum.inl d, rfl, rfl⟩)
        have hmap2 : ∀ u v : C₂.map.V, C₂.map.SameComp u v → M.SameComp (mapV2 u) (mapV2 v) := by
          intro u v huv
          induction huv with
          | refl => exact dmSameCompRefl M _
          | tail _ hstep ih =>
            rcases hstep with ⟨d, rfl, rfl⟩
            exact dmSameCompTrans M ih (Relation.ReflTransGen.single ⟨Sum.inr d, rfl, rfl⟩)
        unfold DartMap.numComponents
        have : Unique (Quot M.SameComp) :=
          ⟨⟨Quot.mk M.SameComp (Sum.inr ())⟩, fun q => by
            induction q using Quot.ind with
            | _ v =>
              cases v with
              | inr u => cases u; rfl
              | inl s =>
                cases s with
                | inl w1 =>
                  have h1 := hmap1 w1.1 C₁.outer (hcomp1 w1.1 C₁.outer)
                  simp only [mapV1, w1.2, ↓reduceDIte] at h1
                  exact Quot.sound h1
                | inr w2 =>
                  have h2 := hmap2 w2.1 C₂.outer (hcomp2 w2.1 C₂.outer)
                  simp only [mapV2, w2.2, ↓reduceDIte] at h2
                  exact Quot.sound h2⟩
        exact Nat.card_unique
      have hM_V : Fintype.card M.V + 1 = Fintype.card C₁.map.V + Fintype.card C₂.map.V := by
        change Fintype.card (({ v : C₁.map.V // v ≠ C₁.outer } ⊕
          { v : C₂.map.V // v ≠ C₂.outer }) ⊕ Unit) + 1 =
          Fintype.card C₁.map.V + Fintype.card C₂.map.V
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
          Fintype.card_subtype, Fintype.card_subtype]
        have hs1 : (Finset.univ.filter (fun v : C₁.map.V => v ≠ C₁.outer)).card + 1 =
            Fintype.card C₁.map.V := by
          have hset : Finset.univ.filter (fun v : C₁.map.V => v ≠ C₁.outer) =
              Finset.univ.erase C₁.outer := by ext v; simp
          rw [hset]
          simpa using Finset.card_erase_add_one (Finset.mem_univ C₁.outer)
        have hs2 : (Finset.univ.filter (fun v : C₂.map.V => v ≠ C₂.outer)).card + 1 =
            Fintype.card C₂.map.V := by
          have hset : Finset.univ.filter (fun v : C₂.map.V => v ≠ C₂.outer) =
              Finset.univ.erase C₂.outer := by ext v; simp
          rw [hset]
          simpa using Finset.card_erase_add_one (Finset.mem_univ C₂.outer)
        omega
      have hM_E : M.numEdges = C₁.map.numEdges + C₂.map.numEdges := by
        have h1 := dmTwoMulNumEdges M
        have h2 := dmTwoMulNumEdges C₁.map
        have h3 := dmTwoMulNumEdges C₂.map
        have hD : Fintype.card M.D = Fintype.card C₁.map.D + Fintype.card C₂.map.D :=
          Fintype.card_sum
        omega
      have hM_DF : M.numDartFaces + 1 = C₁.map.numDartFaces + C₂.map.numDartFaces := by
        change numOrbits M.φ + 1 = numOrbits C₁.map.φ + numOrbits C₂.map.φ
        have hφ_eq : M.φ = Equiv.swap (Sum.inl (C₁.map.α a₁)) (Sum.inr (C₂.map.α a₂)) *
            Equiv.Perm.sumCongr C₁.map.φ C₂.map.φ := by
          ext d
          change αNew (σNew⁻¹ d) = _
          have hinv : σNew⁻¹ = Equiv.swap (Sum.inl a₁) (Sum.inr a₂) * σBase⁻¹ := by
            simp [σNew, mul_inv_rev]
          rw [hinv]
          have hcomm : αNew * Equiv.swap (Sum.inl a₁) (Sum.inr a₂) =
              Equiv.swap (Sum.inl (C₁.map.α a₁)) (Sum.inr (C₂.map.α a₂)) * αNew := by
            ext x
            by_cases hx1 : x = Sum.inl a₁
            · rw [hx1]; simp [αNew]
            · by_cases hx2 : x = Sum.inr a₂
              · rw [hx2]; simp [αNew]
              · have hα1 : αNew x ≠ Sum.inl (C₁.map.α a₁) := fun h => hx1 (αNew.injective h)
                have hα2 : αNew x ≠ Sum.inr (C₂.map.α a₂) := fun h => hx2 (αNew.injective h)
                change αNew (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) x) =
                  Equiv.swap (Sum.inl (C₁.map.α a₁)) (Sum.inr (C₂.map.α a₂)) (αNew x)
                rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hα1 hα2]
          have hbase : αNew * σBase⁻¹ = Equiv.Perm.sumCongr C₁.map.φ C₂.map.φ := by
            ext x; cases x <;> rfl
          have hfull : αNew * (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) * σBase⁻¹) =
              Equiv.swap (Sum.inl (C₁.map.α a₁)) (Sum.inr (C₂.map.α a₂)) *
                Equiv.Perm.sumCongr C₁.map.φ C₂.map.φ := by
            rw [← mul_assoc, hcomm, mul_assoc, hbase]
          exact congrArg (fun π : Equiv.Perm _ => π d) hfull
        rw [hφ_eq]
        have hdiff_φ : ¬ SameOrbit (Equiv.Perm.sumCongr C₁.map.φ C₂.map.φ)
            (Sum.inl (C₁.map.α a₁)) (Sum.inr (C₂.map.α a₂)) := by
          rintro ⟨k, hk⟩
          have hpow : ∀ n : ℕ, ((Equiv.Perm.sumCongr C₁.map.φ C₂.map.φ) ^ n)
              (Sum.inl (C₁.map.α a₁)) = Sum.inl ((C₁.map.φ ^ n) (C₁.map.α a₁)) := by
            intro n
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.sumCongr_apply, Sum.map_inl,
                pow_succ', Equiv.Perm.mul_apply]
          rw [hpow] at hk
          cases hk
        rw [numOrbits_swap_mul_diff _ hdiff_φ, numOrbits_sumCongr]
      have hM_iso : M.numIsolated = C₁.map.numIsolated + C₂.map.numIsolated := by
        unfold DartMap.numIsolated
        have h1 : (Finset.univ.filter (fun v : C₁.map.V => ∀ d : C₁.map.D, C₁.map.src d ≠ v)).card =
            (Finset.univ.filter (fun v : { w : C₁.map.V // w ≠ C₁.outer } =>
              ∀ d : C₁.map.D, C₁.map.src d ≠ v.1)).card := by
          refine Finset.card_bij (fun v hv => ⟨v, fun heq =>
              (Finset.mem_filter.mp hv).2 a₁ (hsrc_a1.trans heq.symm)⟩) ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact hv
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, Subtype.eta w _⟩
        have h2 : (Finset.univ.filter (fun v : C₂.map.V => ∀ d : C₂.map.D, C₂.map.src d ≠ v)).card =
            (Finset.univ.filter (fun v : { w : C₂.map.V // w ≠ C₂.outer } =>
              ∀ d : C₂.map.D, C₂.map.src d ≠ v.1)).card := by
          refine Finset.card_bij (fun v hv => ⟨v, fun heq =>
              (Finset.mem_filter.mp hv).2 a₂ (hsrc_a2.trans heq.symm)⟩) ?_ ?_ ?_
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact hv
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, Subtype.eta w _⟩
        rw [h1, h2, ← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
          ← Fintype.card_sum]
        refine Fintype.card_congr ?_
        refine
          { toFun := fun ⟨v, hv⟩ =>
              match v, hv with
              | Sum.inr (), hv => (hv (Sum.inl a₁) (by simp [M, srcNew, mapV1, hsrc_a1])).elim
              | Sum.inl (Sum.inl w1), hv =>
                Sum.inl ⟨w1, fun d hd => hv (Sum.inl d) (by simp [M, srcNew, mapV1, hd, w1.2])⟩
              | Sum.inl (Sum.inr w2), hv =>
                Sum.inr ⟨w2, fun d hd => hv (Sum.inr d) (by simp [M, srcNew, mapV2, hd, w2.2])⟩
            invFun := fun s =>
              match s with
              | Sum.inl ⟨w1, hw1⟩ =>
                ⟨Sum.inl (Sum.inl w1), fun d hd => by
                  cases d with
                  | inl d1 =>
                    simp only [M, srcNew, mapV1] at hd
                    by_cases h : C₁.map.src d1 = C₁.outer
                    · simp [h] at hd
                    · simp only [h, ↓reduceDIte] at hd
                      have hd' : C₁.map.src d1 = w1.1 := by cases hd; rfl
                      exact hw1 d1 hd'
                  | inr d2 =>
                    simp only [M, srcNew, mapV2] at hd
                    by_cases h : C₂.map.src d2 = C₂.outer
                    · simp only [h, ↓reduceDIte] at hd; cases hd
                    · simp only [h, ↓reduceDIte] at hd; cases hd⟩
              | Sum.inr ⟨w2, hw2⟩ =>
                ⟨Sum.inl (Sum.inr w2), fun d hd => by
                  cases d with
                  | inl d1 =>
                    simp only [M, srcNew, mapV1] at hd
                    by_cases h : C₁.map.src d1 = C₁.outer
                    · simp only [h, ↓reduceDIte] at hd; cases hd
                    · simp only [h, ↓reduceDIte] at hd; cases hd
                  | inr d2 =>
                    simp only [M, srcNew, mapV2] at hd
                    by_cases h : C₂.map.src d2 = C₂.outer
                    · simp [h] at hd
                    · simp only [h, ↓reduceDIte] at hd
                      have hd' : C₂.map.src d2 = w2.1 := by cases hd; rfl
                      exact hw2 d2 hd'⟩
            left_inv := fun ⟨v, hv⟩ => by
              cases v with
              | inr u => cases u; exact (hv (Sum.inl a₁) (by simp [M, srcNew, mapV1, hsrc_a1])).elim
              | inl s => cases s <;> rfl
            right_inv := fun s => by cases s <;> rfl }
      have hM_planar : M.IsPlanar := by
        have hP1 := C₁.planar
        have hP2 := C₂.planar
        have hC1 := C₁.conn
        have hC2 := C₂.conn
        unfold DartMap.IsPlanar DartMap.numFaces at hP1 hP2 ⊢
        omega
      refine
        { map := M
          planar := hM_planar
          conn := hM_conn
          outer := Sum.inr ()
          outerDarts := fun i =>
            if hi : i.1 < w₁.length then Sum.inl (C₁.outerDarts ⟨i.1, hi⟩)
            else Sum.inr (C₂.outerDarts ⟨i.1 - w₁.length, by
              have hlen : (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
              omega⟩)
          outerDarts_src := fun i => by
            by_cases hi : i.1 < w₁.length
            · simp only [hi, ↓reduceDIte, M, srcNew, mapV1, C₁.outerDarts_src]
            · simp only [hi, ↓reduceDIte, M, srcNew, mapV2, C₂.outerDarts_src]
          outerDarts_inj := fun i j h => by
            dsimp only at h
            by_cases hi : i.1 < w₁.length <;> by_cases hj : j.1 < w₁.length <;>
              simp only [hi, hj, ↓reduceDIte] at h
            · have h1 := congrArg Fin.val (C₁.outerDarts_inj (Sum.inl.inj h))
              exact Fin.ext h1
            · cases h
            · cases h
            · have h1 := congrArg Fin.val (C₂.outerDarts_inj (Sum.inr.inj h))
              dsimp only at h1; apply Fin.ext; omega
          outerDarts_surj := fun d hd => by
            have hlen : (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
            cases d with
            | inl d1 =>
              have h1 : C₁.map.src d1 = C₁.outer := by
                by_contra hne
                simp [M, srcNew, mapV1, hne] at hd
              rcases C₁.outerDarts_surj d1 h1 with ⟨i1, rfl⟩
              refine ⟨⟨i1.1, by omega⟩, ?_⟩
              simp [i1.2]
            | inr d2 =>
              have h2 : C₂.map.src d2 = C₂.outer := by
                by_contra hne
                simp [M, srcNew, mapV2, hne] at hd
              rcases C₂.outerDarts_surj d2 h2 with ⟨i2, rfl⟩
              refine ⟨⟨w₁.length + i2.1, by omega⟩, ?_⟩
              have hnot : ¬ w₁.length + i2.1 < w₁.length := by omega
              simp only [hnot, ↓reduceDIte]
              congr 2
              apply Fin.ext
              dsimp only
              omega
          outerDarts_σ := fun i => by
            have hlen : (w₁ ++ w₂).length = w₁.length + w₂.length := List.length_append
            by_cases hi : i.1 < w₁.length
            · simp only [hi, ↓reduceDIte]
              by_cases hlast : i.1 + 1 < w₁.length
              · have hne1 : Sum.inl (C₁.outerDarts ⟨i.1, hi⟩) ≠ (Sum.inl a₁ : C₁.map.D ⊕ C₂.map.D) := by
                  intro h
                  have h1 := congrArg Fin.val (C₁.outerDarts_inj (Sum.inl.inj h))
                  dsimp only at h1; omega
                have hne2 : Sum.inl (C₁.outerDarts ⟨i.1, hi⟩) ≠ (Sum.inr a₂ : C₁.map.D ⊕ C₂.map.D) := by simp
                have hstep : M.σ (Sum.inl (C₁.outerDarts ⟨i.1, hi⟩)) =
                    Sum.inl (C₁.map.σ (C₁.outerDarts ⟨i.1, hi⟩)) := by
                  change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) (Sum.inl (C₁.outerDarts ⟨i.1, hi⟩))) = _
                  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; rfl
                rw [hstep, C₁.outerDarts_σ]
                have hmod1 : (i.1 + 1) % (w₁ ++ w₂).length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                have hmod2 : (i.1 + 1) % w₁.length = i.1 + 1 := Nat.mod_eq_of_lt hlast
                simp only [hmod1, hlast, ↓reduceDIte]
                congr 2; exact Fin.ext hmod2
              · have heq : i.1 = w₁.length - 1 := by omega
                have ha : C₁.outerDarts ⟨i.1, hi⟩ = a₁ := by
                  dsimp only [a₁]; congr 1; exact Fin.ext heq
                rw [ha]
                have hstep : M.σ (Sum.inl a₁) = Sum.inr (C₂.map.σ a₂) := by
                  change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) (Sum.inl a₁)) = _
                  simp [σBase]
                rw [hstep, hσa2]
                have hmod1 : (i.1 + 1) % (w₁ ++ w₂).length = w₁.length := by
                  rw [Nat.mod_eq_of_lt (by omega)]; omega
                have hnot : ¬ (i.1 + 1) % (w₁ ++ w₂).length < w₁.length := by omega
                simp only [hnot, ↓reduceDIte]
                congr 2; apply Fin.ext; dsimp only; omega
            · simp only [hi, ↓reduceDIte]
              by_cases hlast : i.1 + 1 < w₁.length + w₂.length
              · have hne1 : Sum.inr (C₂.outerDarts ⟨i.1 - w₁.length, by omega⟩) ≠
                    (Sum.inl a₁ : C₁.map.D ⊕ C₂.map.D) := by simp
                have hne2 : Sum.inr (C₂.outerDarts ⟨i.1 - w₁.length, by omega⟩) ≠
                    (Sum.inr a₂ : C₁.map.D ⊕ C₂.map.D) := by
                  intro h
                  have h1 := congrArg Fin.val (C₂.outerDarts_inj (Sum.inr.inj h))
                  dsimp only at h1; omega
                have hstep : M.σ (Sum.inr (C₂.outerDarts ⟨i.1 - w₁.length, by omega⟩)) =
                    Sum.inr (C₂.map.σ (C₂.outerDarts ⟨i.1 - w₁.length, by omega⟩)) := by
                  change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) _) = _
                  rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; rfl
                rw [hstep, C₂.outerDarts_σ]
                have hmod1 : (i.1 + 1) % (w₁ ++ w₂).length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
                have hnot : ¬ (i.1 + 1) % (w₁ ++ w₂).length < w₁.length := by omega
                simp only [hnot, ↓reduceDIte]
                congr 2; apply Fin.ext
                change (i.1 - w₁.length + 1) % w₂.length = (i.1 + 1) % (w₁ ++ w₂).length - w₁.length
                rw [hmod1, Nat.mod_eq_of_lt (by omega)]
                omega
              · have heq : i.1 - w₁.length = w₂.length - 1 := by omega
                have ha : C₂.outerDarts ⟨i.1 - w₁.length, by omega⟩ = a₂ := by
                  dsimp only [a₂]; congr 1; exact Fin.ext heq
                rw [ha]
                have hstep : M.σ (Sum.inr a₂) = Sum.inl (C₁.map.σ a₁) := by
                  change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) (Sum.inr a₂)) = _
                  simp [σBase]
                rw [hstep, hσa1]
                have hmod1 : (i.1 + 1) % (w₁ ++ w₂).length = 0 := by
                  have : i.1 + 1 = (w₁ ++ w₂).length := by omega
                  rw [this, Nat.mod_self]
                simp only [hmod1, hm1, ↓reduceDIte]
          letter := fun d => match d with
            | Sum.inl d1 => C₁.letter d1
            | Sum.inr d2 => C₂.letter d2
          outer_letter := fun i => by
            by_cases hi : i.1 < w₁.length
            · simp only [hi, ↓reduceDIte, C₁.outer_letter, List.getElem_append_left hi]
            · simp only [hi, ↓reduceDIte, C₂.outer_letter]
              rw [List.getElem_append_right (by omega)]
          edge := fun d hd =>
            match d, hd with
            | Sum.inl d1, hd => C₁.edge d1 (fun h => hd (by simp [M, srcNew, mapV1, h]))
            | Sum.inr d2, hd => C₂.edge d2 (fun h => hd (by simp [M, srcNew, mapV2, h]))
          edge_letter := fun d hd => by
            cases d with
            | inl d1 => exact C₁.edge_letter d1 _
            | inr d2 => exact C₂.edge_letter d2 _
          follow_σ_inner := fun d hd => by
            cases d with
            | inl d1 =>
              have hne : C₁.map.src d1 ≠ C₁.outer := fun h => hd (by simp [M, srcNew, mapV1, h])
              have hne1 : Sum.inl d1 ≠ (Sum.inl a₁ : C₁.map.D ⊕ C₂.map.D) := fun h =>
                hne (by rw [Sum.inl.inj h]; exact hsrc_a1)
              have hne2 : Sum.inl d1 ≠ (Sum.inr a₂ : C₁.map.D ⊕ C₂.map.D) := by simp
              have hstep : M.σ (Sum.inl d1) = Sum.inl (C₁.map.σ d1) := by
                change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) (Sum.inl d1)) = _
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; rfl
              have haux : ∀ (y : C₁.map.D ⊕ C₂.map.D) (hy : M.src y ≠ Sum.inr ()),
                  y = Sum.inl (C₁.map.σ d1) →
                  (match y, hy with
                    | Sum.inl x, h => C₁.edge x (fun h0 => h (by simp [M, srcNew, mapV1, h0]))
                    | Sum.inr x, h => C₂.edge x (fun h0 => h (by simp [M, srcNew, mapV2, h0]))).src =
                    (C₁.edge d1 hne).dst := by
                rintro _ _ rfl
                exact C₁.follow_σ_inner d1 hne
              exact haux (M.σ (Sum.inl d1)) _ hstep
            | inr d2 =>
              have hne : C₂.map.src d2 ≠ C₂.outer := fun h => hd (by simp [M, srcNew, mapV2, h])
              have hne1 : Sum.inr d2 ≠ (Sum.inl a₁ : C₁.map.D ⊕ C₂.map.D) := by simp
              have hne2 : Sum.inr d2 ≠ (Sum.inr a₂ : C₁.map.D ⊕ C₂.map.D) := fun h =>
                hne (by rw [Sum.inr.inj h]; exact hsrc_a2)
              have hstep : M.σ (Sum.inr d2) = Sum.inr (C₂.map.σ d2) := by
                change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) (Sum.inr d2)) = _
                rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; rfl
              have haux : ∀ (y : C₁.map.D ⊕ C₂.map.D) (hy : M.src y ≠ Sum.inr ()),
                  y = Sum.inr (C₂.map.σ d2) →
                  (match y, hy with
                    | Sum.inl x, h => C₁.edge x (fun h0 => h (by simp [M, srcNew, mapV1, h0]))
                    | Sum.inr x, h => C₂.edge x (fun h0 => h (by simp [M, srcNew, mapV2, h0]))).src =
                    (C₂.edge d2 hne).dst := by
                rintro _ _ rfl
                exact C₂.follow_σ_inner d2 hne
              exact haux (M.σ (Sum.inr d2)) _ hstep
          g := fun d => match d with
            | Sum.inl d1 => C₁.g d1
            | Sum.inr d2 => C₂.g d2
          g_base := fun _ => by
            simp only [hm1, ↓reduceDIte]
            exact C₁.g_base hm1
          g_σ := fun d => by
            by_cases hd1 : d = Sum.inl a₁
            · rw [hd1]
              have hstep : M.σ (Sum.inl a₁) = Sum.inr (C₂.map.σ a₂) := by
                change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) (Sum.inl a₁)) = _
                simp [σBase]
              rw [hstep, hσa2]
              change C₂.g (C₂.outerDarts ⟨0, hm2⟩) = C₁.g a₁ * evalLetter Γ (C₁.letter a₁)
              rw [C₂.g_base hm2, ← C₁.g_σ, hσa1, C₁.g_base hm1]
            · by_cases hd2 : d = Sum.inr a₂
              · rw [hd2]
                have hstep : M.σ (Sum.inr a₂) = Sum.inl (C₁.map.σ a₁) := by
                  change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) (Sum.inr a₂)) = _
                  simp [σBase]
                rw [hstep, hσa1]
                change C₁.g (C₁.outerDarts ⟨0, hm1⟩) = C₂.g a₂ * evalLetter Γ (C₂.letter a₂)
                rw [C₁.g_base hm1, ← C₂.g_σ, hσa2, C₂.g_base hm2]
              · have hstep : M.σ d = σBase d := by
                  change σBase (Equiv.swap (Sum.inl a₁) (Sum.inr a₂) d) = σBase d
                  rw [Equiv.swap_apply_of_ne_of_ne hd1 hd2]
                rw [hstep]
                cases d with
                | inl d1 => exact C₁.g_σ d1
                | inr d2 => exact C₂.g_σ d2
          match_α_letter := fun d => by
            cases d with
            | inl d1 => exact C₁.match_α_letter d1
            | inr d2 => exact C₂.match_α_letter d2
          match_α_g := fun d => by
            cases d with
            | inl d1 => exact C₁.match_α_g d1
            | inr d2 => exact C₂.match_α_g d2 }

end BaseConstructors

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M3DartMaps
