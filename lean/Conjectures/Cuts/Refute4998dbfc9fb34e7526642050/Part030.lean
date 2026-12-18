import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part029

open Matrix
open MvPolynomial

namespace Port322
section Source122
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix Port322.Matrix
open Function
section Orbit
variable {G X : Type*} [Group G] [MulAction G X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def freeOrbitEquiv (h : ∀ x : X, Injective fun g : G => g • x) :
    X ≃ (MulAction.orbitRel.Quotient G X) × G :=
  (Equiv.ofBijective (fun p : (MulAction.orbitRel.Quotient G X) × G => p.2 • p.1.out) (by
    let q := Quotient.mk (MulAction.orbitRel G X)
    have hq (ω : (MulAction.orbitRel.Quotient G X)) (g : G) : q (g • ω.out) = ω :=
      (Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩).trans ω.out_eq
    constructor
    · rintro ⟨ω, g⟩ ⟨ω', g'⟩ he
      change g • ω.out = g' • ω'.out at he
      have : ω = ω' := by simpa only [hq] using congrArg q he
      subst ω'
      exact Prod.ext rfl (h ω.out he)
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (q x).out_eq.symm
      exact ⟨(q x, g), hg⟩)).symm
variable (h : ∀ x : X, Injective fun g : G => g • x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem freeOrbitEquiv_symm_apply (p : (MulAction.orbitRel.Quotient G X) × G) :
    (freeOrbitEquiv h).symm p = p.2 • p.1.out := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem freeOrbitEquiv_smul (g : G) (x : X) :
    freeOrbitEquiv h (g • x) = ((freeOrbitEquiv h x).1, g * (freeOrbitEquiv h x).2) := by
  apply (freeOrbitEquiv h).symm.injective
  rw [Equiv.symm_apply_apply, freeOrbitEquiv_symm_apply, mul_smul, ← freeOrbitEquiv_symm_apply h]
  rw [Equiv.symm_apply_apply]
end Orbit
namespace AGL
open Matrix Port322.Matrix
variable {ι α R S : Type*}
section Slot
variable [Preorder α]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def isSlot (b : ι → α) (i : ι) : Option ι → Prop
  | some j => b i < b j
  | none => True
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Slot (b : ι → α) where
  i : ι
  j : Option ι
  h : isSlot b i j
variable {b : ι → α}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.ext {r q : Slot b} (hi : r.i = q.i) (hj : r.j = q.j) : r = q := by
  cases r
  cases q
  simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.injective : Injective fun r : Slot b => (r.i, r.j) :=
  fun _ _ e => Slot.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.finiteData [Finite ι] : Finite (Slot b) := .of_injective _ Slot.injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Slot.enum [Finite ι] : Fintype (Slot b) :=
  letI := @Slot.finiteData
  .ofFinite _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Slot.card_le [Fintype ι] (b : ι → α) :
  letI := @Slot.enum
  Fintype.card (Slot b) ≤ Fintype.card ι * (Fintype.card ι + 1) :=
  letI := @Slot.enum
  by
    simpa using Fintype.card_le_of_injective _ (Slot.injective (b := b))
end Slot
variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def entry (g : AGL ι R) (i : ι) : Option ι → R
  | some j => g.lin.val i j
  | none => g.offset i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_some (g : AGL ι R) (i j : ι) : g.entry i (some j) = g.lin.val i j := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_none (g : AGL ι R) (i : ι) : g.entry i none = g.offset i := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext_entry {f g : AGL ι R} (h : ∀ i j, f.entry i j = g.entry i j) : f = g :=
  AGL.ext (Units.ext (Matrix.ext fun i j => h i j)) (funext fun i => h i none)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_map (f : R →+* S) (g : AGL ι R) (i : ι) (j : Option ι) :
    (map f g).entry i j = f (g.entry i j) := by cases j <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_mul (f g : AGL ι R) (i : ι) (j : Option ι) :
  letI := groupData (ι := ι) (R := R)
  (f * g).entry i j = (∑ k, f.lin.val i k * g.entry k j) +
      (if j = none then f.offset i else 0) :=
  letI := groupData (ι := ι) (R := R)
  by
    cases j with
    | none => rw [ite_eq_left rfl]; rfl
    | some _ => rw [ite_eq_right (by simp), add_zero]; exact Matrix.mul_apply ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_mul_sub (f g : AGL ι R) (i : ι) (j : Option ι) :
  letI := groupData (ι := ι) (R := R)
  (f * g).entry i j - g.entry i j = (∑ k, (f.lin.val - 1) i k * g.entry k j) +
      (if j = none then f.offset i else 0) :=
  letI := groupData (ι := ι) (R := R)
  by
    simp [sub_mul, Matrix.one_apply, Finset.sum_sub_distrib, entry_mul, add_sub_right_comm]
variable {b : ι → α}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def upper (b : ι → α) (R : Type*) [CommRing R] :
  letI := groupData (ι := ι) (R := R)
  Subgroup (AGL ι R) :=
  letI := groupData (ι := ι) (R := R)
  {
      carrier := {g | BlockUnitriangular g.lin.val b}
      one_mem' := blockUnitriangular_one
      mul_mem' := BlockUnitriangular.mul
      inv_mem' := fun {g} hg => BlockUnitriangular.left_inverse hg g.lin.inv_mul }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_upper {g : AGL ι R} : g ∈ upper b R ↔ BlockUnitriangular g.lin.val b := Iff.rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_mem_upper (b : ι → α) (x : ι → R) : shift x ∈ upper b R := blockUnitriangular_one
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_mem_upper {g : AGL ι R} (f : R →+* S) (hg : g ∈ upper b R) :
    map f g ∈ upper b S := (mem_upper.mp hg).map f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mapUpper (b : ι → α) (f : R →+* S) :
  letI := groupData (ι := ι) (R := R)
  letI := groupData (ι := ι) (R := S)
  upper b R →* upper b S :=
  letI := groupData (ι := ι) (R := R)
  letI := groupData (ι := ι) (R := S)
  ((map f).comp (upper b R).subtype).codRestrict _ fun g => map_mem_upper f g.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coe_mapUpper (f : R →+* S) (g : upper b R) :
    (mapUpper b f g : AGL ι S) = map f g := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_of_not_isSlot {g : AGL ι R} (hg : g ∈ upper b R) {i : ι} {j : Option ι}
    (h : ¬ isSlot b i j) :
  letI := groupData (ι := ι) (R := R)
  g.entry i j = (1 : AGL ι R).entry i j :=
  letI := groupData (ι := ι) (R := R)
  by
    cases j with
    | some _ => exact mem_upper.mp hg h
    | none => exact (h trivial).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bijective_slots :
  Bijective fun g : upper b R => fun s : Slot b => g.val.entry s.i s.j :=
  letI := groupData (ι := ι) (R := R)
  by
    classical
    constructor
    · intro f g e
      refine Subtype.ext (ext_entry fun i j => ?_)
      by_cases h : isSlot b i j
      · exact congrFun e ⟨i, j, h⟩
      · rw [entry_of_not_isSlot f.2 h, entry_of_not_isSlot g.2 h]
    · intro v
      let M := Matrix.of fun i j : ι =>
        if h : b i < b j then v ⟨i, some j, h⟩ else (1 : Matrix ι ι R) i j
      have hM : BlockUnitriangular M b := fun _ _ h => dite_eq_right h
      refine ⟨⟨⟨hM.isUnit.unit, fun i => v ⟨i, none, trivial⟩⟩, hM⟩, funext ?_⟩
      rintro ⟨i, _ | j, h⟩
      · rfl
      · exact dite_eq_left h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def upperEquiv (b : ι → α) (R : Type*) [CommRing R] :
    upper b R ≃ (Slot b → R) :=
  Equiv.ofBijective _ bijective_slots
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upperEquiv_symm_entry (v : Slot b → R) {i : ι} {j : Option ι} (h : isSlot b i j) :
    ((upperEquiv b R).symm v).val.entry i j = v ⟨i, j, h⟩ :=
  congrFun ((upperEquiv b R).apply_symm_apply v) ⟨i, j, h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Tiling (b : ι → α) (V : ℕ) where
  w : ι → ℕ
  dvd (i : ι) : w i ∣ V
namespace Tiling
variable {V : ℕ} (T : Tiling b V)
omit [Fintype ι] [DecidableEq ι] [Preorder α] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pos [NeZero V] (i : ι) : 0 < T.w i :=
  Nat.pos_of_dvd_of_pos (T.dvd i) (NeZero.pos V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Box (m : ι → ℕ) (g : AGL ι ℤ) : Prop :=
  ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j →
    m i ≤ g.entry i j ∧ g.entry i j + m i < T.w i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_zero {g : AGL ι ℤ} : T.Box 0 g ↔
    ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j → 0 ≤ g.entry i j ∧ g.entry i j < T.w i := by
  simp [Box]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_mono {g : AGL ι ℤ} {m m' : ι → ℕ} (h : m ≤ m') (hg : T.Box m' g) :
    T.Box m g := by
  intro i j hij
  have := hg hij
  have hm : m i ≤ m' i := h i
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Fine := (s : Slot b) → Fin (T.w s.i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Coarse := (s : Slot b) → Fin (V / T.w s.i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fine (x : T.Fine) : upper b ℤ :=
  (upperEquiv b ℤ).symm fun s => (x s).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fine_entry (x : T.Fine) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.fine x).val.entry i j = (x ⟨i, j, h⟩).val :=
  upperEquiv_symm_entry _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fine_box (x : T.Fine) : T.Box 0 (T.fine x) := by
  rw [T.box_zero]
  intro i j h
  rw [T.fine_entry _ h]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x ⟨i, j, h⟩).isLt⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_fine (g : upper b ℤ) (hg : T.Box 0 g) : ∃ x, T.fine x = g := by
  rw [T.box_zero] at hg
  let x : T.Fine := fun s => ⟨(g.val.entry s.i s.j).toNat, by have := hg s.h; omega⟩
  refine ⟨x, bijective_slots.1 (funext fun s => ?_)⟩
  exact (T.fine_entry x s.h).trans (Int.toNat_of_nonneg (hg s.h).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coarse (y : T.Coarse) : upper b (ZMod V) :=
  (upperEquiv b _).symm fun s => (y s).val * (T.w s.i : ZMod V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coarse_entry (y : T.Coarse) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.coarse y).val.entry i j = (y ⟨i, j, h⟩).val * (T.w i : ZMod V) :=
  upperEquiv_symm_entry _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def combine (p : T.Fine × T.Coarse) :
  upper b (ZMod V) :=
  letI := groupData (ι := ι) (R := ℤ)
  letI := groupData (ι := ι) (R := ZMod V)
  mapUpper b (Int.castRingHom _) (T.fine p.1) * (T.coarse p.2)⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combine_mul_coarse (p : T.Fine × T.Coarse) :
  letI := groupData (ι := ι) (R := ZMod V)
  (T.combine p).val * (T.coarse p.2).val =
      map (Int.castRingHom _) (T.fine p.1) :=
  letI := groupData (ι := ι) (R := ZMod V)
  letI := groupData (ι := ι) (R := ℤ)
  by
    simp [combine, coe_mapUpper]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem digits_unique {w : ℕ} (hw : w ∣ V) {x x' : Fin w} {y y' : Fin (V/w)}
    (h : (x.val : ZMod V) - y.val * w = x'.val - y'.val * w) :
    x = x' ∧ y = y' := by
  have hx : (x.val : ZMod w) = x'.val := by
    simpa only [map_sub, map_mul, map_natCast, ZMod.natCast_self, mul_zero, sub_zero] using
      congrArg (ZMod.castHom hw (ZMod w)) h
  have he : x = x' := Fin.ext (by
    simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt x'.isLt] using
      congrArg ZMod.val hx)
  subst x'
  rw [sub_right_inj, ← Nat.cast_mul, ← Nat.cast_mul] at h
  have hw0 := x.pos
  have hy (y : Fin (V/w)) : y.val * w < V :=
    ((Nat.mul_lt_mul_right hw0).mpr y.isLt).trans_eq (Nat.div_mul_cancel hw)
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hy _), ZMod.val_natCast_of_lt (hy _)] at e
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_right hw0 e)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combine_inj_slot (p p' : T.Fine × T.Coarse)
    (hl : (T.combine p).val.lin = (T.combine p').val.lin)
    (j : Option ι)
    (ho : j = none → (T.combine p).val.offset = (T.combine p').val.offset)
    {i : ι} (hs : isSlot b i j) :
  p.1 ⟨i, j, hs⟩ = p'.1 ⟨i, j, hs⟩ ∧ p.2 ⟨i, j, hs⟩ = p'.2 ⟨i, j, hs⟩ :=
  letI := groupData (ι := ι) (R := ZMod V)
  by
    have wf : WellFounded fun i j => b j < b i := by
      let := Preorder.lift b
      exact wellFounded_gt (α := ι)
    induction i using wf.induction with
    | h i ih =>
      have he : ((T.combine p).val * (T.coarse p.2).val).entry i j - (T.coarse p.2).val.entry i j =
          ((T.combine p').val * (T.coarse p'.2).val).entry i j - (T.coarse p'.2).val.entry i j := by
        rw [entry_mul_sub, entry_mul_sub, hl]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
        · by_cases hk : b i < b k
          · by_cases hkj : isSlot b k j
            · rw [coarse_entry _ _ hkj, coarse_entry _ _ hkj, (ih k hk hkj).2]
            · rw [entry_of_not_isSlot (T.coarse p.2).2 hkj,
                entry_of_not_isSlot (T.coarse p'.2).2 hkj]
          · rw [(mem_upper.mp (T.combine p').2).sub_one hk, zero_mul, zero_mul]
        · split_ifs with hj
          · rw [ho hj]
          · rfl
      apply digits_unique (T.dvd i)
      simpa only [combine_mul_coarse, entry_map, fine_entry _ _ hs,
        coarse_entry _ _ hs, map_natCast] using he
variable [NeZero V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bijective_combine :
  Bijective T.combine :=
  letI := @Slot.enum
  letI := @AGL.enum
  letI := groupData (ι := ι) (R := ZMod V)
  by
    classical
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro p p' e
      have h (s : Slot b) : p.1 s = p'.1 s ∧ p.2 s = p'.2 s :=
        T.combine_inj_slot p p' (by rw [e]) s.j (fun _ => by rw [e]) s.h
      exact Prod.ext (funext fun s => (h s).1) (funext fun s => (h s).2)
    · rw [Fintype.card_congr (upperEquiv b (ZMod V)), Fintype.card_prod]
      simp only [Fine, Coarse, Fintype.card_pi, Fintype.card_fin, ← Finset.prod_mul_distrib, ZMod.card]
      exact Finset.prod_congr rfl fun s _ => Nat.mul_div_cancel' (T.dvd _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pairEquiv : upper b (ZMod V) ≃ T.Fine × T.Coarse :=
  (Equiv.ofBijective _ T.bijective_combine).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def parts :
  letI := groupData (ι := ι) (R := ZMod V)
  AGL ι (ZMod V) ≃ (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse :=
  letI := groupData (ι := ι) (R := ZMod V)
  (freeOrbitEquiv fun _ _ _ h => Subtype.ext (mul_right_cancel h)).trans
      (Equiv.prodCongr (Equiv.refl _) T.pairEquiv)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parts_symm (t : letI := groupData (ι := ι) (R := ZMod V); (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse) :
  letI := groupData (ι := ι) (R := ZMod V)
  T.parts.symm t = (T.combine t.2).val * t.1.out :=
  letI := groupData (ι := ι) (R := ZMod V)
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem combine_parts_mul {u : AGL ι (ZMod V)} (hu : u ∈ upper b (ZMod V))
    (a : AGL ι (ZMod V)) :
  letI := groupData (ι := ι) (R := ZMod V)
  (T.combine (T.parts (u*a)).2).val = u * (T.combine (T.parts a).2).val :=
  letI := groupData (ι := ι) (R := ZMod V)
  by
    let g : upper b (ZMod V) := ⟨u, hu⟩
    change (T.pairEquiv.symm (T.parts (g • a)).2).val = u * (T.pairEquiv.symm (T.parts a).2).val
    simp only [parts, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
      Equiv.symm_apply_apply]
    exact congrArg (fun p => p.2.val) (freeOrbitEquiv_smul _ g a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def tile (a : AGL ι (ZMod V)) : AGL ι ℤ :=
  T.fine (T.parts a).2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tile_mem_upper (a : AGL ι (ZMod V)) : T.tile a ∈ upper b ℤ :=
  (T.fine _).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tile_box (a : AGL ι (ZMod V)) : T.Box 0 (T.tile a) :=
  T.fine_box _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tile_entry (a : AGL ι (ZMod V)) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.tile a).entry i j = ((T.parts a).2.1 ⟨i, j, h⟩).val := T.fine_entry _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lin_tile_eq {a a' : AGL ι (ZMod V)} (h : a.lin = a'.lin) :
  (T.tile a).lin = (T.tile a').lin :=
  letI := groupData (ι := ι) (R := ZMod V)
  letI := groupData (ι := ι) (R := ℤ)
  by
    have hl : (T.combine (T.parts a).2).val.lin = (T.combine (T.parts a').2).val.lin := by
      have he : a = shift (a.offset - a'.offset) * a' := AGL.ext (by simp [lin_mul, lin_shift, h]) (by simp [offset_mul, act_shift])
      rw [he, T.combine_parts_mul (shift_mem_upper ..)]
      simp [lin_mul, lin_shift]
    refine Units.ext (Matrix.ext fun i j => ?_)
    change (T.tile a).entry i (some j) = (T.tile a').entry i (some j)
    by_cases hij : isSlot b i (some j)
    · rw [tile_entry _ _ hij, tile_entry _ _ hij, (T.combine_inj_slot _ _ hl _ (by simp) hij).1]
    · rw [entry_of_not_isSlot (T.tile_mem_upper a) hij,
        entry_of_not_isSlot (T.tile_mem_upper a') hij]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tile_mul {a : AGL ι (ZMod V)} {g : AGL ι ℤ}
    (hg : g ∈ upper b ℤ) (hm : letI := groupData (ι := ι) (R := ℤ); T.Box 0 (g * T.tile a)) :
  letI := groupData (ι := ι) (R := ZMod V)
  letI := groupData (ι := ι) (R := ℤ)
  T.tile (map (Int.castRingHom _) g * a) = g * T.tile a :=
  letI := groupData (ι := ι) (R := ZMod V)
  letI := groupData (ι := ι) (R := ℤ)
  by
    let p := (T.parts a).2
    let g' : upper b ℤ := ⟨g, hg⟩
    obtain ⟨x, hx⟩ := T.exists_fine (g' * T.fine p.1) hm
    have he : (T.parts (map (Int.castRingHom _) g * a)).2 = (x, p.2) := by
      apply T.bijective_combine.1
      apply Subtype.ext
      rw [T.combine_parts_mul (map_mem_upper _ hg)]
      simp only [combine, hx, map_mul, Subgroup.coe_mul, mul_assoc]
      rfl
    simp only [tile, he, hx]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_natAbs_tile (a : AGL ι (ZMod V)) (i : ι) (j : Option ι) :
  ((T.tile a).entry i j).natAbs ≤ T.w i :=
  letI := groupData (ι := ι) (R := ℤ)
  by
    by_cases h : isSlot b i j
    · have := T.box_zero.mp (T.tile_box a) h
      omega
    rw [entry_of_not_isSlot (T.tile_mem_upper a) h]
    apply le_trans (b := 1) _ (T.pos i)
    cases j <;> simp [Matrix.one_apply, entry_some, entry_none, lin_one, offset_one]
    split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (g : AGL ι ℤ) (i : ι) : ℕ :=
  (∑ k, ((g.lin.val - 1) i k).natAbs * T.w k) + (g.offset i).natAbs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_sub_natAbs_le (a : AGL ι (ZMod V)) (g : AGL ι ℤ) (i : ι) (j : Option ι) :
  letI := groupData (ι := ι) (R := ℤ)
  ((g * T.tile a).entry i j - (T.tile a).entry i j).natAbs ≤ T.cost g i :=
  letI := groupData (ι := ι) (R := ℤ)
  by
    rw [entry_mul_sub]
    refine (Int.natAbs_add_le ..).trans (add_le_add ?_ ?_)
    · refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul_left _ (T.entry_natAbs_tile ..)
    · split <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Interior (m : ι → ℕ) (t : ℕ) (a : AGL ι (ZMod V)) : Prop :=
  T.Box (fun i => t * m i) (T.tile a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interior_mono {m : ι → ℕ} {t t' : ℕ} (ht : t ≤ t') {a : AGL ι (ZMod V)}
    (ha : T.Interior m t' a) : T.Interior m t a :=
  T.box_mono (fun _ => Nat.mul_le_mul_right _ ht) ha
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interior_zero (m : ι → ℕ) (a : AGL ι (ZMod V)) : T.Interior m 0 a := by
  simpa only [Interior, zero_mul] using! T.tile_box a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem step {g : AGL ι ℤ} {m : ι → ℕ} (hg : g ∈ upper b ℤ) (hm : T.cost g ≤ m)
    {t : ℕ} {a : AGL ι (ZMod V)} (ha : T.Interior m (t+1) a) :
  letI := groupData (ι := ι) (R := ZMod V)
  letI := groupData (ι := ι) (R := ℤ)
  T.tile (map (Int.castRingHom _) g * a) = g * T.tile a ∧
      T.Interior m t (map (Int.castRingHom _) g * a) :=
  letI := groupData (ι := ι) (R := ZMod V)
  letI := groupData (ι := ι) (R := ℤ)
  by
    have h : T.Box (fun i => t * m i) (g * T.tile a) := by
      intro i j hij
      have hbound := (T.entry_sub_natAbs_le a g i j).trans (hm i)
      have := ha hij
      simp only [add_mul, one_mul] at this ⊢
      omega
    have he := T.tile_mul hg (T.box_mono (fun _ => Nat.zero_le _) h)
    exact ⟨he, by simpa only [Interior, he]⟩
end Tiling
end AGL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Rare {X : Type*} (A : ℕ) (p : X → Prop) : Prop :=
  A * Nat.card (Subtype p) ≤ Nat.card X
namespace Rare
variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono [Finite X] (h : Rare A p) (hq : ∀ x, q x → p x) : Rare A q := by
  change A * Nat.card (Subtype q) ≤ Nat.card X
  change A * Nat.card (Subtype p) ≤ Nat.card X at h
  have hcard : Nat.card (Subtype q) ≤ Nat.card (Subtype p) :=
    Nat.card_le_card_of_injective
      (fun x : Subtype q => (⟨x.val, hq x.val x.property⟩ : Subtype p))
      (fun x y e => Subtype.ext (congrArg (fun z : Subtype p => z.val) e))
  exact (Nat.mul_le_mul_left A hcard).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weaken (h : Rare A p) (hB : B ≤ A) : Rare B p :=
  (Nat.mul_le_mul_right _ hB).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem equiv (h : Rare A p) (e : Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e', Nat.card_congr e]
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fst (h : Rare A p) (Y : Type*) : Rare A (fun z : X × Y => p z.1) := by
  let e : {z : X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Rare, Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem snd (h : Rare A p) (Y : Type*) : Rare A (fun z : Y × X => p z.2) :=
  (h.fst Y).equiv (Equiv.prodComm ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem existsWitness [Finite X] [Fintype Y] {r : Y → X → Prop}
    (h : ∀ y, Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y, r y x) := by
  let f : (Σ y, Subtype (r y)) → {x // ∃ y, r y x} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hf : Surjective f := by rintro ⟨x, y, hy⟩; exact ⟨⟨y, x, hy⟩, rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc, mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.existsWitness (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)
end Rare
namespace AGL.Tiling
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
  {b : ι → α} {V : ℕ} [NeZero V] (T : Tiling b V)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rare_not_interior {m : ι → ℕ} {t A : ℕ}
    (hm : letI := @Slot.enum; ∀ i, A * Fintype.card (Slot b) * 2 * (t * m i) ≤ T.w i) :
  Rare A (fun a => ¬ T.Interior m t a) :=
  letI := @Slot.enum
  letI := @AGL.enum
  by
    have h : Rare A (fun f : T.Fine => ∃ s : Slot b,
        (f s).val < t * m s.i ∨ T.w s.i ≤ (f s).val + t * m s.i) :=
      Rare.existsWitness fun s => Rare.eval (Z := fun s : Slot b => Fin (T.w s.i))
        (y := s) (Rare.fin_boundary (hm s.i))
    refine (((h.fst _).snd _).equiv T.parts).mono fun a ha => ?_
    unfold Interior Box at ha
    push Not at ha
    obtain ⟨i, j, hij, hbad⟩ := ha
    refine ⟨⟨i, j, hij⟩, ?_⟩
    rw [T.tile_entry _ hij] at hbad
    dsimp at *
    omega
open Matrix Port322.Matrix
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Adequate (U H : ℕ) (m : ι → ℕ) : Prop where
  rare : Rare H (fun a => ¬ T.Interior m H a)
  cost_le : ∀ g : AGL ι ℤ, g ∈ upper b ℤ →
    (∀ i j, (g.lin.val i j).natAbs ≤ H) → (∀ i, (g.offset i).natAbs ≤ U * H) → T.cost g ≤ m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def stride (d C : ℕ) : ℕ :=
  C + C + C + d * (d+1) * 2 * (d+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exponent (d C : ℕ) : ℕ :=
  stride d C * d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_adequate (b : ι → α) (C U : ℕ) {A : ℕ} (hA : 2 ≤ A)
    (hV : U * A ^ exponent (Fintype.card ι) C ∣ V) :
  ∃ T : Tiling b V, ∃ m, T.Adequate U (A ^ C) m ∧
      (∀ i, T.w i ≤ U * A ^ exponent (Fintype.card ι) C) ∧
      (∀ i, (∀ j, ¬ b j < b i) → T.w i = U * A ^ exponent (Fintype.card ι) C) :=
  letI := @Slot.enum
  by
    let d := Fintype.card ι
    let H := A ^ C
    let B := A ^ stride d C
    have hB : 0 < B := Nat.pow_pos (by omega)
    have he : A ^ exponent (Fintype.card ι) C = B ^ d := pow_mul ..
    rw [he] at hV ⊢
    let k i := d - blockDepth b i
    have hk i : k i ≤ d := Nat.sub_le ..
    let T : Tiling b V := {
      w := fun i => U * B ^ k i
      dvd := fun i => (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hk i))).trans hV }
    let v i := U * B ^ (k i - 1)
    have hw i : T.w i = v i * B := by
      have hk1 : 1 ≤ k i := Nat.succ_le_of_lt (Nat.sub_pos_of_lt (blockDepth_lt_card b i))
      simp only [T, v, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
    let m i := (d+1) * (H * v i)
    refine ⟨T, m, ⟨?_, ?_⟩, fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hk i)), ?_⟩
    · apply T.rare_not_interior
      intro i
      rw [hw]
      calc
        _ = v i * (H * H * H * (Fintype.card (Slot b) * 2 * (d+1))) := by
          unfold m H
          ac_rfl
        _ ≤ v i * B := by
          simp only [B, stride, pow_add]
          refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
          exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Slot.card_le b))).trans
            (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
    · intro g hg hl ho i
      change T.cost g i ≤ (d+1) * (H * v i)
      rw [add_mul, one_mul]
      refine add_le_add ?_ ?_
      · refine Finset.sum_le_card_nsmul _ _ (H * v i) fun j _ => ?_
        by_cases hij : b i < b j
        · rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hij.ne), sub_zero]
          have hkij : k j ≤ k i - 1 := by
            have := blockDepth_lt hij
            unfold k
            omega
          exact Nat.mul_le_mul (hl i j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hkij))
        · rw [(mem_upper.mp hg).sub_one hij]
          simp
      · rw [mul_comm H]
        have hvi : U ≤ v i := Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
        exact (ho i).trans (Nat.mul_le_mul_right _ hvi)
    · intro i hi
      have he' : blockDepth b i = 0 := by simp [blockDepth, hi]
      simp [T, k, he']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_tile (z : ι → ZMod V) (hw : ∀ i, z i ≠ 0 → T.w i = V)
    (a : AGL ι (ZMod V)) :
  letI := groupData (ι := ι) (R := ℤ)
  letI := groupData (ι := ι) (R := ZMod V)
  ∃ y : ι → ℤ, (∀ i, z i = 0 → y i = 0) ∧ (∀ i, (y i).natAbs ≤ V) ∧
      T.tile (shift z * a) = shift y * T.tile a :=
  letI := groupData (ι := ι) (R := ℤ)
  letI := groupData (ι := ι) (R := ZMod V)
  by
    let o := (T.tile a).offset
    let y i := if z i = 0 then 0 else ((z i + (o i : ZMod V)).val : ℤ) - o i
    have hm : map (Int.castRingHom _) (shift y) = shift z := by
      rw [map_shift]; congr 1; funext i
      by_cases h : z i = 0 <;> simp [y, h]
    have ho (i : ι) : 0 ≤ o i ∧ o i < T.w i :=
      T.box_zero.mp (T.tile_box a) (j := none) trivial
    have hy (i : ι) : 0 ≤ o i + y i ∧ o i + y i < T.w i := by
      by_cases h : z i = 0
      · simpa [y, h] using ho i
      have := (z i + (o i : ZMod V)).val_lt
      simp only [y, ite_eq_right h, hw i h]
      omega
    refine ⟨y, fun _ h => ite_eq_left h, fun i => ?_, ?_⟩
    · have := Nat.le_of_dvd (NeZero.pos V) (T.dvd i)
      have := ho i; have := hy i; omega
    · rw [← hm]
      apply T.tile_mul (shift_mem_upper ..)
      rw [T.box_zero]
      rintro i (_ | j) hij
      · simpa [entry_none, offset_mul, act_shift] using hy i
      · simpa [entry_some, lin_mul, lin_shift] using T.box_zero.mp (T.tile_box a) hij
end AGL.Tiling
open Matrix Port322.Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem int_natAbs_det_bound (M : Matrix ι ι ℤ) (h : ∀ i j, (M i j).natAbs ≤ W) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  rw [det_apply', ← Fintype.card_perm]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
  let f : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  change f _ ≤ _
  rw [map_prod]
  exact Finset.prod_le_pow_card _ _ _ fun _ _ => h _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem int_natAbs_inv_mulVec_bound (g : GL ι ℤ) (hg : ∀ i j, (g.val i j).natAbs ≤ W)
    (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ W) (i : ι) :
    ((g⁻¹.val *ᵥ b) i).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have he : g.val.adjugate = g.val.det • g⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
  have hd : g.val.det.natAbs = 1 := Int.units_natAbs (GeneralLinearGroup.det g)
  have h : ∀ j k, ((g.val.updateCol i b) j k).natAbs ≤ W := by
    intro j k; rw [updateCol_apply]; split
    · exact hb _
    · exact hg _ _
  have := int_natAbs_det_bound _ h
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, he, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Int.natAbs_mul, hd, one_mul] at this
  exact this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem AGL.coord_natAbs_le (hW : 1 ≤ W) (g : AGL ι ℤ)
    (hg : ∀ i j, (g.entry i j).natAbs ≤ W) (r : Coord ι) :
  (g.coord r).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι :=
  letI := groupData (ι := ι) (R := ℤ)
  by
    have hd : 0 < Fintype.card ι := by
      cases r <;> exact Fintype.card_pos_iff.mpr ⟨by assumption⟩
    have h : W ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι :=
      (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
    cases r with
    | lin i j => exact (hg i (some j)).trans h
    | offset i => exact (hg i none).trans h
    | linInv i j =>
      simpa [coord, mulVec_single_one] using int_natAbs_inv_mulVec_bound g.lin
        (fun i j => hg i (some j)) (Pi.single j 1) (by
          intro k; by_cases h : k = j <;> simp [h, hW]) i
    | offsetInv i =>
      rw [coord, offset_inv, Pi.neg_apply, Int.natAbs_neg]
      exact int_natAbs_inv_mulVec_bound _ (fun i j => hg i (some j)) _ (fun i => hg i none) i
namespace AGL.Tiling
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def coordExponent (d C : ℕ) : ℕ :=
  d.factorial + exponent d C * d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem turnkey {α : Type*} [Preorder α] (b : ι → α) (C : ℕ) {A V : ℕ} [NeZero V]
    (hA : 2 ≤ A) (hV : A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate 1 (A ^ C) m ∧
      ∀ a r, ((T.tile a).coord r).natAbs ≤ A ^ coordExponent (Fintype.card ι) C := by
  obtain ⟨T, m, hm, hw, _⟩ := exists_adequate b C 1 (V := V) hA (by simpa)
  simp only [one_mul] at hw
  refine ⟨T, m, hm, fun a r =>
    (coord_natAbs_le ?_ (T.tile a) (fun i j => (T.entry_natAbs_tile a i j).trans (hw i)) r).trans ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [coordExponent, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
end AGL.Tiling
end OAI.NumberTheory.Transcendence
end
end
end Source122
section Source123
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Box
open Real Decoder BoxAux
variable {s : ℕ} {L d B : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_card_aux (s : ℕ) :
  letI := @Root.enum
  Fintype.card (Root s) ≤ (s + 1) ^ 2 :=
  letI := @Root.enum
  (Root.card_le s).trans (by gcongr; omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem width_le (hB : 0 ≤ B) (r : Root s) :
    (boxWidth B r : ℝ) ≤ exp (1 + s * B) :=
  (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hB)).trans (by
    gcongr
    exact r.step_le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_bound (sc : Scales s L d) :
  letI := @Box.enum
  Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L :=
  letI := @Box.enum
  letI := @Root.enum
  letI := @Root.eqDec
  letI := @Box.inh
  by
    have hc : 0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (Real.log_le_iff_le_exp hc).mpr
    rw [Fintype.card_congr equivCoord, Fintype.card_pi, Nat.cast_prod]
    simp only [Fintype.card_fin]
    have hL := sc.L_nonneg
    calc
      _ ≤ ∏ _r : Root s, exp (1 + s * L) :=
        Finset.prod_le_prod₀ (by intros; positivity) (fun r _ => width_le hL r)
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, ← exp_nat_mul, exp_le_exp]
        exact le_trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_aux s) (by positivity))
          (budget_card sc.s_ge sc.L_one)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem entry_val (g : Box s B) (r : Root s) :
    Decoder.entry g.val r = (g.coord r).val := by
  rw [val, entry_ofEntry]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem val_injective : Function.Injective (val : Box s B → _) := by
  intro x y h
  apply equivCoord.injective
  change x.coord = y.coord
  funext r
  apply Fin.ext
  have he := congrArg (fun g : G s ℤ => Decoder.entry g r) h
  simpa [entry_val] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coord_lt (g : Box s B) (r : Root s) :
    ((g.coord r).val : ℝ) < exp (r.step * B) :=
  Nat.lt_ceil.mp (g.coord r).isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem val_exists (g : G s ℤ)
    (h : ∀ r, 0 ≤ Decoder.entry g r ∧ Decoder.entry g r < boxWidth B r) :
    ∃ x : Box s B, x.val = g := by
  let x : Box s B := ⟨fun r => ⟨(Decoder.entry g r).toNat, by have := h r; omega⟩⟩
  refine ⟨x, entry_ext ?_⟩
  intro r
  rw [entry_val]
  exact Int.toNat_of_nonneg (h r).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bound_box_sub (x : Box s L) (h : L ≤ B) :
    Bound (dil B x.val - 1) (L - B) := by
  apply bound_dil_sub
  intro r
  rw [entry_val, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  apply (coord_lt x r).le.trans
  have hr : (1 : ℝ) ≤ r.step := by exact_mod_cast r.step_pos
  apply exp_le_exp.mpr
  nlinarith only [hr, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bound_box (x : Box s B) :
    Bound (dil B x.val) 0 := by
  have h := bound_box_sub x le_rfl
  rw [sub_self] at h
  exact h.of_sub le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def margin (B d : ℝ) (r : Root s) : ℕ :=
  ⌊exp (s - d + r.step * B)⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def boundary (d : ℝ) (x : Box s B) : Prop :=
  ∃ r, (x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val + margin B d r
open OAI.NumberTheory.Transcendence in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rare_boundary (sc : Scales s L d) :
  Rare ⌈exp (d / 2)⌉₊ (fun x : Box s B => boundary d x) :=
  letI := @Root.enum
  letI := @Root.eqDec
  by
    let A := ⌈exp (d / 2)⌉₊
    have h (r : Root s) :
        A * Fintype.card (Root s) * 2 * margin B d r ≤ boxWidth B r := by
      rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      calc
        _ ≤ A * ((s : ℝ) + 1) ^ 2 * 2 * exp (s - d + r.step * B) := by
          gcongr
          · exact_mod_cast root_card_aux s
          · exact Nat.floor_le (exp_pos _).le
        _ ≤ _ := le_trans (sc.boundary_budget _) (Nat.le_ceil _)
    have hall : Rare A (fun f : (r : Root s) → Fin (boxWidth B r) =>
        ∃ r, (f r).val < margin B d r ∨ boxWidth B r ≤ (f r).val + margin B d r) :=
      Rare.existsWitness fun r => Rare.eval (Z := fun r => Fin (boxWidth B r)) (y := r)
        (Rare.fin_boundary (h r))
    exact hall.equiv equivCoord
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem boundary_card (sc : Scales s L d) :
  letI := @Box.enum
  (Nat.card {x : Box s B // boundary d x} : ℝ) ≤
      exp (-(d / 2)) * Fintype.card (Box s B) :=
  letI := @Box.enum
  by
    apply le_of_mul_le_mul_left _ (exp_pos (d / 2))
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
      ← Nat.card_eq_fintype_card]
    exact le_trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
      (by rw [← Nat.cast_mul, Nat.cast_le]; exact rare_boundary sc)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem match_of_displacement (sc : Scales s L d)
    {f : Box s B → G s ℤ}
    (hi : Function.Injective f)
    (hf : ∀ x, Bound (dil B (f x) - dil B x.val) (s - d)) :
  letI := @Box.enum
  Match f val (exp (-(d / 2))) :=
  letI := @Box.enum
  by
    apply Match.of_partial hi _ (boundary_card sc)
    intro x hx
    apply val_exists
    intro r
    have near : (Decoder.entry (f x) r - Decoder.entry x.val r).natAbs ≤ margin B d r := by
      apply Nat.le_floor
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact (hf x).root_sub r
    rw [entry_val] at near
    unfold boundary at hx
    push Not at hx
    specialize hx r
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem match_left (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
  letI := @Box.enum
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  Match (fun x : Box s B => z * x.val) val (exp (-(d / 2))) :=
  letI := @Box.enum
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    apply match_of_displacement sc
    · exact (mul_right_injective z).comp val_injective
    intro x
    rw [map_mul, ← sub_one_mul, sub_eq_add_neg (s : ℝ)]
    simpa only [add_zero] using hz.mul (bound_box x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem match_right (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
  letI := @Box.enum
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  Match (fun x : Box s B => x.val * z) val (exp (-(d / 2))) :=
  letI := @Box.enum
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    apply match_of_displacement sc
    · exact (mul_left_injective z).comp val_injective
    intro x
    rw [map_mul, ← mul_sub_one, sub_eq_add_neg (s : ℝ)]
    simpa only [add_zero] using (bound_box x).mul hz
end OAI.NumberTheory.ABC.Transport.Box
end
end
end Source123
section Source124
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux
open scoped Pointwise
open Decoder OAI.LinearAlgebra
variable {s : ℕ}
section
variable {R : Type*} [CommRing R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem elem_commutator (r : Root s) (k : r.Mid) (x y : R) :
  letI := OAI.LinearAlgebra.Unitriangular.groupData (R := R) (n := s+1)
  (r.left k).elem x * (r.right k).elem y *
      ((r.left k).elem x)⁻¹ * ((r.right k).elem y)⁻¹ =
    r.elem (x * y) :=
  letI := OAI.LinearAlgebra.Unitriangular.groupData (R := R) (n := s+1)
  by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
    apply Unitriangular.toMatrix_injective
    simp only [Unitriangular.toMatrix_mul, Root.mat_elem, Matrix.transvection,
      Root.left_i, Root.left_j,
      Root.right_i, Root.right_j, mul_add, mul_one, add_mul, one_mul,
      Matrix.single_mul_single_same, ne_eq, k.property.2.ne', not_false_eq_true,
      Matrix.single_mul_single_of_ne, add_zero, r.lt.ne']
    ac_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_pow_card_root (S : Set (G s R)) (g : G s R)
    (h : ∀ r : Root s, r.elem (Decoder.entry g r) ∈ S) :
  letI := OAI.LinearAlgebra.Unitriangular.groupData (R := R) (n := s+1)
  letI := @Root.enum
  g ∈ S ^ Fintype.card (Root s) :=
  letI := OAI.LinearAlgebra.Unitriangular.groupData (R := R) (n := s+1)
  letI := @Root.enum
  letI := @Root.eqDec
  by
    let part (t : Finset (Root s)) : G s R :=
      G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
    suffices hall : ∀ t, part t ∈ S ^ t.card by
      simpa [part, ofEntry_entry] using hall Finset.univ
    intro t
    induction t using Finset.induction_on_max_value Root.i with
    | empty =>
      simp only [Finset.card_empty, pow_zero, Set.mem_one]
      apply entry_ext
      intro r
      simp [part, entry_ofEntry, entry_one]
    | insert r t hr hmax ih =>
      rw [Finset.card_insert_of_notMem hr, pow_succ']
      refine ⟨_, h r, _, ih, entry_ext ?_⟩
      intro q
      rw [entry_mul, Finset.sum_eq_zero, add_zero]
      · by_cases he : r = q
        · subst q; simp [part, entry_ofEntry, Root.entry_elem, hr]
        · simp [part, entry_ofEntry, Root.entry_elem, he, Ne.symm he]
      · intro k _
        rw [Root.entry_elem]
        split
        · subst r
          have hn : q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
          simp [part, entry_ofEntry, hn]
        · exact zero_mul _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem simple_of_step_one (r : Root s) (h : r.step = 1) :
    ∃ i, r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val, by omega⟩, Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val + 1
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem split_right (r : Root s) (h : 1 < r.step) :
    ∃ k : r.Mid, (r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1, by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def letters (s M : ℕ) : Set (G s ℤ) :=
  {z | ∃ (i : Fin s) (t : ℤ), t.natAbs ≤ M ∧ z = simple i t}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_letters (s M : ℕ) [NeZero s] :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  1 ∈ letters s M :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  ⟨0, 0, Nat.zero_le _, (simple_zero _).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inv_letters_pow {M n : ℕ} {z : G s ℤ} (h : letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; z ∈ letters s M ^ n) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  z⁻¹ ∈ letters s M ^ n :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    have hs : (letters s M)⁻¹ ⊆ letters s M := by
      rintro x ⟨i, t, ht, hz⟩
      exact ⟨i, -t, by simpa using ht, by rw [simple_neg, ← hz, inv_inv]⟩
    refine Set.pow_subset_pow_left hs ?_
    simpa only [inv_pow, Set.inv_mem_inv] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem comm_cost (r : Root s) (k : r.Mid) {M m : ℕ} {x y : ℤ}
    (hx : letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; (r.left k).elem x ∈ letters s M ^ m)
    (hy : letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; (r.right k).elem y ∈ letters s M ^ m) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  r.elem (x * y) ∈ letters s M ^ (4 * m) :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    rw [← elem_commutator r k, show 4 * m = m + m + m + m by omega,
      pow_add, pow_add, pow_add]
    exact Set.mul_mem_mul
      (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem elem_cost [NeZero s] {M : ℕ} (hM : 0 < M)
    (w : ℕ) (r : Root s) (hw : r.step ≤ w) (n : ℕ) (hn : n ≤ M ^ r.step) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  r.elem (n : ℤ) ∈ letters s M ^ (8 ^ w : ℕ) :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    induction w generalizing r n with
    | zero => have := r.step_pos; omega
    | succ w ih =>
      rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
      · obtain ⟨i, rfl⟩ := simple_of_step_one r he.symm
        apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
        exact ⟨i, n, by simpa [Root.step_simple] using hn, rfl⟩
      obtain ⟨k, hright⟩ := split_right r he
      have hpair (x y : ℕ) (hx : x ≤ M ^ (r.left k).step) (hy : y ≤ M) :
          r.elem ((x * y : ℕ) : ℤ) ∈ letters s M ^ (4 * 8 ^ w : ℕ) := by
        rw [Nat.cast_mul]
        exact comm_cost r k
          (ih _ (by have := r.step_left_lt k; omega) _ hx)
          (ih _ (by omega) _ (by simpa only [hright, pow_one] using hy))
      have hq : n / M ≤ M ^ (r.left k).step := Nat.div_le_of_le_mul (by
        rw [← pow_succ', ← hright, r.step_add]
        exact hn)
      rw [show n = n / M * M + 1 * (n % M) by rw [one_mul, Nat.div_add_mod'],
        Nat.cast_add, Root.elem_add,
        show (8 : ℕ) ^ (w + 1) = 4 * 8 ^ w + 4 * 8 ^ w by rw [pow_succ]; omega,
        pow_add]
      exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
        (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prefixes {α : Type*} [Monoid α] (S : Set α) (hone : 1 ∈ S)
    {x : α} {n : ℕ} (h : x ∈ S ^ n) :
    ∃ F : ℕ → α, F 0 = 1 ∧ F n = x ∧
      (∀ k, F k ∈ S ^ n) ∧ ∀ k, ∃ z ∈ S, F (k + 1) = F k * z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at h
    refine ⟨fun _ => 1, rfl, h.symm, fun _ => Set.one_mem_pow hone, fun _ => ?_⟩
    exact ⟨1, hone, (one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨F, h0, hn, he, hs⟩ := ih hb
    let F' : ℕ → α
      | 0 => 1
      | k + 1 => a * F k
    refine ⟨F', rfl, congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a, ha, by simp [F', h0]⟩
      obtain ⟨z, hz, hF⟩ := hs k
      exact ⟨z, hz, by simp [F', hF, mul_assoc]⟩
end OAI.NumberTheory.ABC.Transport.BoxAux
end
end
end Source124
section Source125
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open scoped Pointwise
open Real Decoder BoxAux
variable {s : ℕ} {L d : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem length_bound (hs : (1000 : ℝ) ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2) := by
  simpa [wordLength] using budget_length hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem mask_cost [NeZero s] (u : Box s L) :
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  u.val ∈ letters s ⌈exp L⌉₊ ^ wordLength s :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Root.enum
  by
    have hm : 0 < ⌈exp L⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
    unfold wordLength
    rw [mul_comm, pow_mul]
    apply Set.pow_subset_pow_right (Set.one_mem_pow (one_letters ..)) (Box.root_card_aux s)
    apply mem_pow_card_root
    intro r
    rw [Box.entry_val]
    apply elem_cost hm s r r.step_le
    rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
    apply (u.coord_lt r).le.trans
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bound_elem (hL : 0 ≤ L) {t : ℤ} {E : ℝ}
    (h : |(t : ℝ)| ≤ exp (E + L)) (r : Root s) :
  Bound (dil L (r.elem t) - 1) E :=
  letI := @Root.eqDec
  by
    apply bound_dil_sub
    intro q
    rw [Root.entry_elem]
    split
    · apply h.trans
      have : (1 : ℝ) ≤ q.step := by exact_mod_cast q.step_pos
      gcongr
      exact le_mul_of_one_le_left hL this
    · simp only [Int.cast_zero, abs_zero]
      positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem size_letter (sc : Scales s L d) {t : ℤ}
    (h : t.natAbs ≤ ⌈exp (L + d)⌉₊) :
    |(t : ℝ)| ≤ exp (1 + (L + d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem bound_prefix (sc : Scales s L d) {g : G s ℤ}
    (h : letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s) :
  Bound (dil L g) (L / 4) :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    apply bound_pow sc _ (length_bound sc.s_ge) h
    rintro _ ⟨i, t, ht, rfl⟩
    apply Bound.of_sub _ (add_nonneg zero_le_one sc.d_nonneg)
    apply bound_elem sc.L_nonneg
    rw [add_assoc, add_comm d]
    exact size_letter sc ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem node_match (sc : Scales s L d) {g : G s ℤ}
    (h : letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}; g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j : ℝ)| ≤ exp (L / 4)) :
  letI := @Box.enum
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  Match (fun x : Box s L => x.val * g) (fun x => x.val * g * simple i j)
      (exp (-(d / 2))) :=
  letI := @Box.enum
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  by
    have hb : Bound (dil L (g * simple i j * g⁻¹) - 1) (-d) := by
      apply bound_conj sc _ (bound_prefix sc h)
        (bound_prefix sc (inv_letters_pow h))
      apply bound_elem sc.L_nonneg
      rwa [show -L + L / 4 + L = L / 4 by ring]
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      ((Box.match_right sc hb).symm.map (· * g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem leak_eq : -L / (16 * s) = -(L / (8 * s) / 2) := by
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem step_eq :
    (1 + 1 / (8 * (s : ℝ))) * L = L + L / (8 * s) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boxTheorems : BoxTheorems :=
  letI := @OAI.LinearAlgebra.Unitriangular.groupData.{0}
  letI := @Box.enum
  {
    wordLength_le hs := length_bound (by exact_mod_cast hs)
    log_card hs hL := Box.card_bound (Scales.of_ge hs hL)
    match_central hs hL y hy := by
      rw [leak_eq]
      have sc := Scales.of_ge hs hL
      apply Match.symm
      apply Box.match_left sc
      apply bound_elem sc.L_nonneg
      exact hy.trans (exp_le_exp.mpr (by linarith only [sc.large_gap, sc.d_nonneg]))
    match_mul {s L L'} hs hL hL' g := by
      rw [leak_eq]
      have sc := Scales.of_ge hs hL
      apply Box.match_left sc
      rw [hL', step_eq]
      simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using
        g.bound_box_sub (le_add_of_nonneg_right sc.d_nonneg)
    exists_word {s L L'} hs hL hL' u := by
      have : NeZero s := ⟨by omega⟩
      have sc := Scales.of_ge hs hL
      rw [step_eq] at hL'
      subst L'
      obtain ⟨F, h0, hend, hmem, hstep⟩ :=
        prefixes _ (one_letters ..) (mask_cost u)
      refine ⟨F, h0, hend, ?_, ?_⟩
      · intro k
        obtain ⟨_, ⟨i, t, ht, rfl⟩, he⟩ := hstep k
        exact ⟨i, t, (size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size), he⟩
      · intro k i j hj
        rw [leak_eq]
        exact node_match sc (hmem k) i j hj }
end OAI.NumberTheory.ABC.Transport
end
end Source125
end Port322
namespace Port322
section Source430
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.Transcendence.Arith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def IntegerJacobianBound : Prop :=
  letI := @Gauge.placeSystem.{0}
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Nontrivial A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a i, N a i ≠ 0) → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (P : MvPolynomial I ℤ) (H₀ : ℝ), P ≠ 0 ∧
    ∀ (x : I → ℤ) (y : A → I → ℤ),
      MvPolynomial.eval x P ≠ 0 →
      (∀ i, x i ≠ 0) →
      (∀ a i, y a i ≠ 0) →
      MvPolynomial.eval x Z ≠ 0 →
      (∀ a, MvPolynomial.eval x (clearedJacobian Z (N a)) ≠ 0) →
      (∀ a i, MvPolynomial.eval x (N a i) = MvPolynomial.eval x Z * y a i) →
      ∀ H : ℝ, H₀ ≤ H →
      (∀ i, |(x i : ℝ)| ≤ Real.exp H) →
      (∀ a i, |(y a i : ℝ)| ≤ Real.exp H) →
      ∀ c : Place ℚ → A,
      Gauge.mean (fun v : Place ℚ =>
        Real.log (v.abv (MvPolynomial.eval x (clearedJacobian Z (N (c v))))) -
        Gauge.arch v (∑ i, Real.log |(y (c v) i : ℝ)|)) ≤ ε * H
end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end Source430
section Source431
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open MvPolynomial
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cost (S : Finset R) (t : ℝ) : Submodule k R :=
  if 0 ≤ t then (Submodule.span k (insert 1 (S : Set R))) ^ ⌊t⌋₊ else ⊥
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Exps (I : Type) (m : ℕ) := I × Fin m →₀ ℕ
variable {I : Type} {m : ℕ}
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def rowWt (p : ℕ) (i : I) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => if s.1 = i then (p : ℝ) ^ (s.2.val + 1) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def shiftEn (p : ℕ) : Exps I m →+ ℝ :=
  Finsupp.weight fun s => (2 * (s.2.val : ℝ) + 1) * (p : ℝ) ^ (s.2.val + 1)
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dev (p : ℕ) (D : ℝ) (e : Exps I m) : ℝ :=
  ∑ i : I, |rowWt p i e - D|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Move (S : Finset R) (p : ℕ) (D H : ℝ)
    (t : Module.End R (MvPolynomial (I × Fin m) R)) : Prop where
  inj : Function.Injective t
  energy (e f : Exps I m) (hf : f ∈ (t (monomial e 1)).support) :
    shiftEn p f ≤ shiftEn p e
  coeff_mem (e f : Exps I m) :
    (t (monomial e 1)).coeff f ∈ cost k S
      (H * (dev p D e + dev p D f + (shiftEn p e - shiftEn p f)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Typical (S : Finset R) (p : ℕ) (D δ : ℝ)
    (g : MvPolynomial (I × Fin m) R) : Prop where
  wt (e : Exps I m) (he : e ∈ g.support) (i : I) : |rowWt p i e - D| ≤ δ * D
  coeff_mem (e : Exps I m) : g.coeff e ∈ cost k S (δ * D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AtScale (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L) {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LongJets : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale I m p (T * (p : ℝ)^m) L H δ
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end Source431
section Source432
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Module
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def AtScale' (I : Type) [Fintype I] (m p : ℕ) (D : ℝ) (L : ℕ) (H δ : ℝ) : Prop :=
  ∀ (k : Type) [Field k] {R : Type} [CommRing R] [Nontrivial R] [Algebra k R]
    (S : Finset R) (_ : S.card ≤ L)
    (S' : Finset R) (_ : S' ⊆ S)
    (_ : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ)))
    {A : Type} [Fintype A] (_ : Fintype.card A ≤ L)
    (path : A → List (Module.End R (MvPolynomial (I × Fin m) R)))
    (_ : ∀ a, (path a).length ≤ L)
    (_ : ∀ a t, t ∈ path a → Move k S p D H t),
    ∃ f : MvPolynomial (I × Fin m) R, f ≠ 0 ∧ Typical k S' p D δ f ∧
      ∀ a, ∃ g, Typical k S p D δ g ∧ (path a).prod g = f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def LongJets' : Prop :=
  ∀ (I : Type) [Fintype I] (L : ℕ) (H : ℝ) (_ : 0 ≤ H) (δ : ℝ) (_ : 0 < δ),
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        AtScale' I m p (T * (p : ℝ)^m) L H δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma LongJets'.weaken (h : LongJets') : LongJets := by
  intro I _ L H hH δ hδ
  obtain ⟨m₀, h⟩ := h I L H hH δ hδ
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨T₀, h⟩ := h m hm
  refine ⟨T₀, ?_⟩
  intro T p hT hp k _ R _ _ _ S hS A _ hA
  exact h T p hT hp k S hS S (by exact subset_rfl) (by
    refine ⟨1, by omega, fun n => ?_⟩
    rw [one_mul, Nat.succ_mul]
    exact Nat.le_add_left _ _) hA
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end Source432
section Source433
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {I : Type} [Fintype I] {m : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def err (p : ℕ) (D E : ℝ) (e : Exps I m) : ℝ :=
  dev p D e + (E - shiftEn p e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def good (g : Finset (Exps I m)) (p : ℕ) (D E τ : ℝ) : Finset (Exps I m) :=
  g.filter fun e => err p D E e ≤ τ * D
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Concentrated (I : Type) [Fintype I] (m p : ℕ) (D b τ a c : ℝ) : Prop :=
  ∃ E : ℝ, ∃ g : Finset (Exps I m), (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
    a * ∑ e ∈ g, Real.exp (b * (err p D E e / D)) < c * (good g p D E τ).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Concentration : Prop :=
  ∀ (I : Type) [Fintype I] (b τ a c : ℝ), 0 ≤ b → 0 < τ → 0 ≤ a → a < c →
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ T₀ : ℕ, ∀ T p : ℕ, T₀ ≤ T → 0 < p →
        Concentrated I m p (T * (p : ℝ)^m) b τ a c
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end
end Source433
section Source434
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma hasSum_pair {ι κ : Type} {f : ι → ℝ} {g : κ → ℝ} {u v : ℝ}
    (hf : HasSum f u) (hg : HasSum g v) :
    HasSum (fun x : ι × κ => f x.1 * g x.2) (u * v) :=
  hf.mul hg (summable_mul_of_summable_norm hf.summable.abs hg.summable.abs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma hasSum_table {ι κ : Type} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (h : ∀ i, HasSum (f i) (a i)) :
    HasSum (fun x : ι → κ => ∏ i, f i (x i)) (∏ i, a i) := by
  classical
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
    · simp
    simp_rw [Fintype.prod_eq_mul_prod_subtype_ne (α := ι) _ i]
    have z := ih _ (hn ▸ Fintype.card_subtype_lt (x := i) (not_not.mpr rfl))
      (fun j : {j // j ≠ i} => h j) rfl
    have hh := (Equiv.piSplitAt i (fun _ => κ)).hasSum_iff.mpr (hasSum_pair (h i) z)
    exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Tilt {α : Type} (f g : α → ℝ) (c : ℝ) : Prop :=
  ∃ x y : ℝ, 0 < x ∧ HasSum (fun a => exp (f a)) x ∧
    HasSum (fun a => exp (f a + g a)) y ∧ y ≤ c * x
namespace Tilt
variable {α β : Type} {f g : α → ℝ} {c : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma mono {d : ℝ} (h : Tilt f g c) (hle : c ≤ d) : Tilt f g d := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  exact ⟨_, _, hx, hx', hy', h.trans (by gcongr)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pair {f' g' : β → ℝ} {c' : ℝ} (h : Tilt f g c) (h' : Tilt f' g' c') :
    Tilt (fun a : α × β => f a.1 + f' a.2) (fun a => g a.1 + g' a.2) (c * c') := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨u, v, hu, hu', hv', h'⟩ := h'
  refine ⟨_, _, mul_pos hx hu, ?_, (hasSum_pair hy' hv').congr_fun ?_, ?_⟩
  · simp_rw [exp_add]
    exact (hasSum_pair hx' hu' :)
  · intro a
    rw [add_add_add_comm, exp_add]
  · rw [mul_mul_mul_comm]
    exact mul_le_mul h h' (hv'.nonneg fun _ => (exp_pos _).le)
      ((hy'.nonneg fun _ => (exp_pos _).le).trans h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma table {ι : Type} [Fintype ι] {f g : ι → α → ℝ} {c : ι → ℝ}
    (h : ∀ i, Tilt (f i) (g i) (c i)) :
    Tilt (fun x : ι → α => ∑ i, f i (x i)) (fun x => ∑ i, g i (x i)) (∏ i, c i) := by
  choose x y hx hx' hy' h using h
  refine ⟨∏ i, x i, ∏ i, y i, Finset.prod_pos fun i _ => hx i, ?_, ?_, ?_⟩
  · simp_rw [exp_sum]
    exact (hasSum_table hx' :)
  · simp_rw [← Finset.sum_add_distrib, exp_sum]
    exact (hasSum_table hy' :)
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => (hy' i).nonneg fun _ => (exp_pos _).le)
      fun i _ => h i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma equiv (e : β ≃ α) {f' g' : β → ℝ} (h : Tilt f g c)
    (hf : ∀ b, f' b = f (e b)) (hg : ∀ b, g' b = g (e b)) : Tilt f' g' c := by
  obtain ⟨_, _, hx, hx', hy', h⟩ := h
  refine ⟨_, _, hx, ?_, ?_, h⟩
  · simp_rw [hf]
    exact (e.hasSum_iff.mpr hx' :)
  · simp_rw [hf, hg]
    exact (e.hasSum_iff.mpr hy' :)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma either {g₁ g₂ : α → ℝ} (h₁ : Tilt f g₁ c) (h₂ : Tilt f g₂ c)
    (hg : ∀ a, g a = g₁ a ∨ g a = g₂ a) : Tilt f g (2 * c) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h₁
  obtain ⟨u, v, _, hu', hv', h'⟩ := h₂
  obtain rfl := hx'.unique hu'
  have he : ∀ a, exp (f a + g a) ≤ exp (f a + g₁ a) + exp (f a + g₂ a) := by
    intro a
    rcases hg a with he|he
    · rw [he]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [he]; exact le_add_of_nonneg_left (exp_pos _).le
  have hs := hy'.add hv'
  have ht := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) he hs.summable
  refine ⟨_, _, hx, hx', ht.hasSum, (ht.tsum_le_tsum he hs.summable).trans ?_⟩
  rw [hs.tsum_eq, mul_assoc, two_mul]
  exact add_le_add h h'
end Tilt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def Z (a : ℝ) : ℝ := (1 - exp (-a))⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma base_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - exp (-a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ha))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Z_pos {a : ℝ} (ha : 0 < a) : 0 < Z a := inv_pos.mpr (base_pos ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma hasSum_Z {a : ℝ} (ha : 0 < a) : HasSum (fun n : ℕ => exp (-(n * a))) (Z a) := by
  simp_rw [← mul_neg, exp_nat_mul]
  exact hasSum_geometric_of_lt_one (exp_pos _).le (sub_pos.mp (base_pos ha))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Z_lo {a : ℝ} (ha : 0 < a) : 1/a ≤ Z a := by
  simpa only [Z, one_div] using one_div_le_one_div_of_le (base_pos ha)
    (show 1 - exp (-a) ≤ a by linarith [add_one_le_exp (-a)])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Z_hi {a : ℝ} (ha : 0 < a) : Z a ≤ exp a / a := by
  rw [Z, inv_eq_one_div, div_le_div_iff₀ (base_pos ha) ha, one_mul,
    mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero]
  exact le_sub_iff_add_le.mpr (add_one_le_exp a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tilt_correction (t : ℝ) (ht : t ≤ 1/2) :
    1 / (1 - t) ≤ exp (t + 2*t^2) := by
  apply le_trans _ (add_one_le_exp _)
  rw [div_le_iff₀ (by linarith : 0 < 1 - t)]
  have : 0 ≤ t^2 * (1 - 2*t) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tilt_slot {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1/2) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => t*(n*a-1)) (exp (2*t^2 + 2*a)) := by
  rw [abs_le] at ht
  have ht' : 0 < 1 - t := by linarith
  have ha' := mul_pos ha ht'
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, ((hasSum_Z ha').mul_left (exp (-t))).congr_fun ?_, ?_⟩
  · intro n
    rw [← exp_add]
    congr 1
    ring
  calc
    _ ≤ exp (-t) * (exp (a*(1-t)) / (a*(1-t))) := by gcongr; exact Z_hi ha'
    _ = exp (-t) * (exp (a*(1-t)) * (1/a) * (1/(1-t))) := by
      rw [div_mul_eq_div_div, mul_one_div, mul_one_div]
    _ ≤ exp (-t) * (exp (a*2) * Z a * exp (t + 2*t^2)) := by
      have := Z_pos ha
      gcongr
      · linarith
      · exact Z_lo ha
      · exact tilt_correction t ht.2
    _ = exp (2*t^2 + 2*a) * Z a := by
      rw [show 2*t^2 + 2*a = -t + (a*2 + (t + 2*t^2)) by ring, exp_add (-t), exp_add (a*2)]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma Z_half {a : ℝ} (ha : 0 < a) : Z (a/2) ≤ 2 * Z a := by
  rw [Z, Z, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (base_pos (by positivity)) (base_pos ha)]
  rw [show -a = -(a/2) + -(a/2) by ring, exp_add]
  linarith [sq_nonneg (1 - exp (-(a/2)))]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tilt_slack {a : ℝ} (ha : 0 < a) :
    Tilt (fun n : ℕ => -(n*a)) (fun n => n*a/2) 2 := by
  refine ⟨_, _, Z_pos ha, hasSum_Z ha, (hasSum_Z (half_pos ha)).congr_fun ?_, Z_half ha⟩
  intro n; congr 1; ring
variable {I : Type} [Fintype I] {m : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def oddH (m : ℕ) : ℝ := ∑ j : Fin m, 1 / (2*(j.val : ℝ) + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def signRate (s : ℝ) (j : Fin m) : ℝ := s / (2*(j.val : ℝ) + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def factor (q : ℝ) (p : ℕ) (j : Fin m) : ℝ :=
  q * (2*(j.val : ℝ) + 1) * (p : ℝ)^(j.val+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma signRate_le {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) : |signRate s j| ≤ 1/2 := by
  rw [signRate, abs_div]
  apply le_trans _ hs
  exact div_le_self (abs_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans (le_abs_self _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma signRate_sq {s : ℝ} (hs : |s| ≤ 1/2) (j : Fin m) :
    2 * signRate s j ^ 2 ≤ 1 / (j.val + 1 : ℝ) - 1 / (j.val + 2 : ℝ) := by
  rw [signRate, div_pow, ← mul_div_assoc]
  have hs' : 2 * s^2 ≤ 1/2 := by nlinarith [sq_abs s, abs_nonneg s]
  apply le_trans (div_le_div_of_nonneg_right hs' (sq_nonneg _))
  field_simp
  have : 0 ≤ (j.val : ℝ) := by positivity
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma signRate_sum {s : ℝ} (hs : |s| ≤ 1/2) :
    ∑ j : Fin m, 2 * signRate s j ^ 2 ≤ 1 := by
  let f : ℕ → ℝ := fun j => 1 / (j + 1 : ℝ)
  calc
    _ ≤ ∑ j : Fin m, (f j.val - f (j.val+1)) := Finset.sum_le_sum fun j _ => by
          simpa [f, add_assoc, one_add_one_eq_two] using signRate_sq hs j
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => f j - f (j+1)), Finset.sum_range_sub']
      exact (sub_le_self _ (by unfold f; positivity)).trans (by simp [f])
variable {p : ℕ} {q : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma factor_pos (hp : 0 < p) (hq : 0 < q) (j : Fin m) : 0 < factor q p j := by
  unfold factor; positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma factor_sum (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) : ∑ j : Fin m, 2 * factor q p j ≤ 4 := by
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ _j : Fin m, 2 * (q * (2*m) * (p : ℝ)^m) := Finset.sum_le_sum fun j _ => by
      have : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast j.isLt
      unfold factor
      gcongr
      · linarith
      · exact j.isLt
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def rowBase (q : ℝ) (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, -(x j * factor q p j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def rowVal (p : ℕ) (x : Fin m → ℕ) : ℝ := ∑ j, x j * (p : ℝ)^(j.val+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tilt_signed {D s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) (hs : |s| ≤ 1/2) :
    Tilt (rowBase (m := m) q p) (fun x => s * (q * (rowVal p x - D))) (exp 5) := by
  have h := Tilt.table fun j : Fin m => tilt_slot (factor_pos hp hq j) (signRate_le hs j)
  refine (Tilt.equiv (Equiv.refl _) h (fun _ => rfl) ?_).mono ?_
  · intro x
    rw [Equiv.refl_apply, mul_sub q, hD, rowVal, oddH, Finset.mul_sum,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold factor signRate
    field_simp
  · rw [← exp_sum, Finset.sum_add_distrib]
    exact exp_le_exp.mpr
      ((add_le_add (signRate_sum hs) (factor_sum hp hq small)).trans (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tilt_row {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (rowBase (m := m) q p) (fun x => q/2 * |rowVal p x - D|) (2 * exp 5) := by
  refine Tilt.either
    (tilt_signed hp hq small hD (s := 1/2) (by norm_num))
    (tilt_signed hp hq small hD (s := -1/2) (by norm_num)) ?_
  intro x
  rcases abs_choice (rowVal p x - D) with h|h
  · left; rw [h]; ring
  · right; rw [h]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def tableEquiv : Exps I m ≃ (I → Fin m → ℕ) :=
  Finsupp.equivFunOnFinite.trans (Equiv.curry _ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma row_as_val (i : I) (e : Exps I m) : rowWt p i e = rowVal p (tableEquiv e i) := by
  classical
  rw [rowWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [ite_eq_left, nsmul_eq_mul]
    rfl
  · intro i' _ hi; simp [hi]
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma tilt_exps {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun e : Exps I m => -q * shiftEn p e) (fun e => q/2 * dev p D e)
      ((2 * exp 5)^Fintype.card I) := by
  have h := Tilt.table fun _ : I => tilt_row hp hq small hD
  rw [Finset.prod_const, Finset.card_univ] at h
  apply Tilt.equiv tableEquiv h
  · intro e
    rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowBase, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show tableEquiv e i j = e (i, j) from rfl, nsmul_eq_mul, factor]
    ring
  · intro e
    simp only [dev, Finset.mul_sum, row_as_val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def natEnergy (p : ℕ) (e : Exps I m) : ℕ :=
  ∑ s, e s * ((2 * s.2.val + 1) * p^(s.2.val+1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cast_natEnergy (p : ℕ) (e : Exps I m) : (natEnergy p e : ℝ) = shiftEn p e := by
  rw [shiftEn, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [natEnergy]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def total (p : ℕ) (x : Exps I m × ℕ) : ℕ := natEnergy p x.1 + x.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bound (I : Type) [Fintype I] : ℝ := (2 * exp 5)^Fintype.card I * 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma tilt_total {D : ℝ} (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    Tilt (fun x : Exps I m × ℕ => -q * total p x)
      (fun x => q/2 * err p D (total p x) x.1) (bound I) := by
  have h := Tilt.pair (tilt_exps (I := I) hp hq small hD) (tilt_slack hq)
  apply Tilt.equiv (Equiv.refl _) h
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy]; ring
  · intro x; rw [Equiv.refl_apply, total, Nat.cast_add, cast_natEnergy, err]; ring
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end Source434
section Source435
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma positive_fiber {α β : Type} (g : α → β) {f : α → ℝ} {x : ℝ}
    (h : HasSum f x) (hx : 0 < x) :
    ∃ b, 0 < ∑' a : {a // g a = b}, f a := by
  by_contra! hn
  exact hx.not_ge ((h.tsum_fiberwise g).nonpos hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma condition {α β : Type} (w : α → β) (f : β → ℝ) (g : α → ℝ) {c : ℝ}
    (h : Tilt (fun a => f (w a)) g c) :
    ∃ b, ∃ _ : Fintype {a // w a = b},
      0 < ∑ a : {a // w a = b}, (c + 1 - exp (g a)) := by
  obtain ⟨x, y, hx, hx', hy', h⟩ := h
  obtain ⟨b, hb⟩ := positive_fiber w ((hx'.mul_left (c+1)).sub hy') (by linarith)
  have : Finite {a // w a = b} := by
    by_contra! hinf
    apply exp_ne_zero (f b)
    rw [← summable_const_iff (β := {a // w a = b})]
    refine (hx'.summable.subtype (fun a => w a = b)).congr fun a => ?_
    exact congrArg (fun y => exp (f y)) a.property
  let := Fintype.ofFinite {a // w a = b}
  refine ⟨b, inferInstance, (mul_pos_iff_of_pos_left (exp_pos (f b))).mp ?_⟩
  rw [Finset.mul_sum]
  rw [tsum_fintype] at hb
  apply lt_of_lt_of_eq hb
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [a.property, exp_add]
  ring
variable {I : Type} [Fintype I] {m p : ℕ} {D q : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def proj (t : ℕ) : {x : Exps I m × ℕ // total p x = t} ↪ Exps I m where
  toFun x := x.val.1
  inj' := by
    rintro ⟨⟨e, n⟩, hn⟩ ⟨⟨f, l⟩, hl⟩ (hef : e = f)
    subst f
    have : n = l := Nat.add_left_cancel (hn.trans hl.symm)
    subst l
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma moment_grid (I : Type) [Fintype I] (hp : 0 < p) (hq : 0 < q)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (hD : q * D = oddH m) :
    ∃ E : ℝ, ∃ g : Finset (Exps I m),
      (∀ e, e ∈ g ↔ shiftEn p e ≤ E) ∧
      0 < ∑ e ∈ g, (bound I + 1 - exp (q/2 * err p D E e)) := by
  obtain ⟨t, inst, h⟩ := condition (total p) (fun t => -q * t) _
    (tilt_total (I := I) hp hq small hD)
  refine ⟨t, Finset.univ.map (proj (p := p) t), ?_, ?_⟩
  · intro e
    rw [Finset.mem_map, ← cast_natEnergy, Nat.cast_le]
    constructor
    · rintro ⟨⟨⟨e, n⟩, h⟩, _, rfl⟩
      exact (Nat.le_add_right _ n).trans h.le
    · rintro h
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      exact ⟨⟨(e, n), hn.symm⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map]
    apply lt_of_lt_of_eq h
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [x.property]
    rfl
variable {a b c τ θ B : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma charge {x z : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hx : x ≤ θ * z) (y : ℝ) (hy : 1 ≤ y + θ * exp z) :
    (a+c) * θ * (B - exp z) ≤ c * y - a * exp x := by
  have hexp : exp x ≤ 1 + θ * exp z := by
    apply (exp_le_exp.mpr hx).trans
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ z)
      (sub_nonneg.mpr hθ') hθ.le (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
    exact h.trans (add_le_add_left (sub_le_self _ hθ.le) _)
  have h₁ := mul_le_mul_of_nonneg_left hy hc.le
  have h₂ := mul_le_mul_of_nonneg_left hexp ha
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma charge_err {r : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * B ≤ c - a) (hq : 0 < q) (hD : 0 < D)
    (hb : b ≤ θ * (q*D) / 2) (hτ : 1 ≤ θ * (q*D) / 2 * τ) (hr : 0 ≤ r) :
    (a+c) * θ * (B - exp (q/2 * r)) ≤
      c * (if r ≤ τ*D then 1 else 0) - a * exp (b * (r / D)) := by
  apply charge ha hc hθ hθ' hcost
  · calc
      _ ≤ θ * (q*D) / 2 * (r / D) := by gcongr
      _ = _ := by field_simp
  · split
    · exact le_add_of_nonneg_right (by positivity)
    · next hr =>
      rw [zero_add]
      calc
        _ ≤ θ * (q/2 * (τ*D)) := hτ.trans_eq (by ring)
        _ ≤ θ * (q/2 * r) := by gcongr; exact le_of_not_ge hr
        _ ≤ _ := by
          gcongr
          exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma concentrated_of_rate (ha : 0 ≤ a) (hc : 0 < c) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hcost : (a+c) * θ * (bound I + 1) ≤ c - a)
    (hp : 0 < p) (hq : 0 < q) (hD : 0 < D)
    (small : q * m^2 * (p : ℝ)^m ≤ 1) (rate : q * D = oddH m)
    (hb : b ≤ θ * oddH m / 2) (hτ : 1 ≤ θ * oddH m / 2 * τ) :
    Concentrated I m p D b τ a c := by
  obtain ⟨E, g, hg, hpos⟩ := moment_grid I hp hq small rate
  refine ⟨E, g, hg, ?_⟩
  have count : ((good g p D E τ).card : ℝ) =
      ∑ e ∈ g, if err p D E e ≤ τ * D then (1 : ℝ) else 0 := by
    rw [good, ← Finset.sum_filter]
    simp
  rw [count, ← sub_pos, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply lt_of_lt_of_le (mul_pos (show 0 < (a+c)*θ by positivity) hpos)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [← rate] at hb hτ
  apply charge_err ha hc hθ hθ' hcost hq hD hb hτ
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sub_nonneg.mpr ((hg e).mp he))
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma grows : Tendsto oddH atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (show (0 : ℝ) < 1/2 by norm_num))
  intro n
  rw [Finset.mul_sum, oddH, Fin.sum_univ_eq_sum_range (fun j => 1 / (2*(j : ℝ)+1))]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [div_mul_div_comm, one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma exists_theta (ha : 0 ≤ a) (hac : a < c) (hB : 0 < B) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ (a+c) * θ * B ≤ c - a := by
  have : 0 < a+c := by linarith
  have : 0 < c-a := by linarith
  refine ⟨min 1 ((c - a) / ((a+c)*B)), by positivity, min_le_left _ _, ?_⟩
  rw [mul_comm (a+c), mul_assoc, ← le_div_iff₀ (by positivity)]
  exact min_le_right _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem concentration : Concentration := by
  intro I _ b τ a c _ hτ ha hac
  obtain ⟨θ, hθ, hθ', hcost⟩ :=
    exists_theta ha hac (show 0 < bound I + 1 by unfold bound; positivity)
  have hb : Tendsto (fun m => θ * oddH m / 2) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact (grows.const_mul_atTop hθ).atTop_mul_const (by positivity)
  apply eventually_atTop.mp
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    hb.eventually (eventually_ge_atTop b),
    (hb.atTop_mul_const hτ).eventually (eventually_ge_atTop 1)] with m hm hm₁ hm₂
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (oddH m * m^2)
  refine ⟨T₀, fun T p hT hp => ?_⟩
  have hT' := hT₀.trans_le (Nat.cast_le.mpr hT)
  have : 0 < (T : ℝ) := lt_of_le_of_lt (by positivity) hT'
  have hD : 0 < T * (p : ℝ)^m := by positivity
  refine concentrated_of_rate ha (ha.trans_lt hac) hθ hθ' hcost hp (div_pos hm hD) hD
    ?_ (div_mul_cancel₀ _ hD.ne') hm₁ hm₂
  field_simp
  exact hT'.le
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end Source435
section Source436
section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
variable {S S' : Finset R} {r s : ℝ} {x y : R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_eq_pow (hr : 0 ≤ r) :
    cost k S r = Submodule.span k (insert 1 (S : Set R)) ^ ⌊r⌋₊ := ite_eq_left hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_eq_bot (hr : r < 0) : cost k S r = ⊥ :=
  ite_eq_right (not_le.mpr hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem costFinite : Module.Finite k (cost k S r) := by
  apply Module.Finite.iff_fg.mpr
  rcases le_or_gt 0 r with hr | hr
  · rw [cost_eq_pow hr]
    exact (Submodule.fg_span (S.finite_toSet.insert _)).pow _
  · rw [cost_eq_bot hr]; exact Submodule.fg_bot
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_zero : cost k S 0 = 1 := by
  rw [cost_eq_pow le_rfl, Nat.floor_zero, pow_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_one : cost k S 1 = Submodule.span k (insert 1 (S : Set R)) := by
  rw [cost_eq_pow zero_le_one, Nat.floor_one, pow_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_mono (h : r ≤ s) : cost k S r ≤ cost k S s := by
  rcases le_or_gt 0 r with hr | hr
  · rw [cost_eq_pow hr, cost_eq_pow (hr.trans h)]
    refine pow_le_pow_right' ?_ (Nat.floor_mono h)
    exact Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  · rw [cost_eq_bot hr]
    exact bot_le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_mono_gens (h : S ⊆ S') : cost k S r ≤ cost k S' r := by
  unfold cost
  split
  · exact pow_le_pow_left' (Submodule.span_mono (Set.insert_subset_insert h)) _
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma gen_mem_cost (hx : x ∈ S) : x ∈ cost k S 1 := by
  rw [cost_one]
  exact Submodule.subset_span (Set.mem_insert_of_mem _ hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_le_cost (hr : 0 ≤ r) : 1 ≤ cost k S r := by
  rw [← cost_zero]
  exact cost_mono hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_mem_cost (hr : 0 ≤ r) : (1 : R) ∈ cost k S r :=
  Submodule.one_le.mp (one_le_cost hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma algebraMap_mem_cost (hr : 0 ≤ r) (a : k) :
    algebraMap k R a ∈ cost k S r :=
  one_le_cost hr (Submodule.algebraMap_mem _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_mul_le : cost k S r * cost k S s ≤ cost k S (r + s) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr, Submodule.bot_mul]; exact bot_le
  rcases lt_or_ge s 0 with hs | hs
  · rw [cost_eq_bot hs, Submodule.mul_bot]; exact bot_le
  rw [cost_eq_pow hr, cost_eq_pow hs, ← pow_add, cost_eq_pow (add_nonneg hr hs)]
  refine pow_le_pow_right' ?_ (Nat.le_floor ?_)
  · exact Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
  · rw [Nat.cast_add]
    exact add_le_add (Nat.floor_le hr) (Nat.floor_le hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mul_mem_cost (hx : x ∈ cost k S r) (hy : y ∈ cost k S s) :
    x * y ∈ cost k S (r + s) :=
  cost_mul_le (Submodule.mul_mem_mul hx hy)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma pow_mem_cost (hx : x ∈ cost k S r) (n : ℕ) : x ^ n ∈ cost k S (n * r) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one_mem_cost le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_cost ih hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma prod_mem_cost {ι : Type*} {t : Finset ι} {w : ι → ℝ} {f : ι → R}
    (hf : ∀ i ∈ t, f i ∈ cost k S (w i)) : ∏ i ∈ t, f i ∈ cost k S (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact one_mem_cost le_rfl
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_cost (hf _ (Finset.mem_insert_self _ _))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end Source436
section Source437
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Module
variable (k : Type) [Field k] {R : Type} [CommRing R] [Algebra k R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def pencil (x : R) : Submodule k R := Submodule.span k {1, x}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def box (S : Finset R) (n : ℕ) : Submodule k R := (∏ x ∈ S, pencil k x) ^ n
variable {k}
variable {S : Finset R} {m n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma one_le_pencil (x : R) : 1 ≤ pencil k x :=
  Submodule.one_le.mpr (Submodule.subset_span (Set.mem_insert _ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma one_le_prod_pencil : 1 ≤ ∏ x ∈ S, pencil k x :=
  Finset.one_le_prod fun _ _ => one_le_pencil _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma one_le_box : 1 ≤ box k S n :=
  one_le_pow_of_one_le' one_le_prod_pencil _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma box_mono (h : m ≤ n) : box k S m ≤ box k S n :=
  pow_le_pow_right' one_le_prod_pencil h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma box_mul : box k S m * box k S n = box k S (m + n) :=
  (pow_add _ _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma cost_le_box (r : ℝ) : cost k S r ≤ box k S ⌊r⌋₊ := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [cost_eq_bot hr]; exact bot_le
  rw [cost_eq_pow hr]
  apply pow_le_pow_left'
  rw [Submodule.span_le]
  rintro x (rfl | hx)
  · exact Submodule.one_le.mp one_le_prod_pencil
  · have le : pencil k x ≤ ∏ y ∈ S, pencil k y :=
      Finset.single_le_prod (fun _ _ => one_le_pencil _) hx
    exact le (Submodule.subset_span (by simp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma box_le_cost : box k S n ≤ cost k S (S.card * (n : ℝ)) := by
  rw [cost_eq_pow (by positivity), ← Nat.cast_mul, Nat.floor_natCast, pow_mul]
  apply pow_le_pow_left'
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod
  intro x hx
  apply Submodule.span_mono
  exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boxFinite : Module.Finite k (box k S n) :=
  let _cf := @costFinite
  Submodule.finiteDimensional_of_le box_le_cost
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pencil_fg (x : R) : (pencil k x).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pencil_mul (x : R) (V : Submodule k R) :
    pencil k x * V = V ⊔ V.map (LinearMap.mulLeft k x) := by
  rw [pencil, Submodule.span_insert, ← Submodule.one_eq_span, Submodule.sup_mul,
    one_mul, Submodule.span_singleton_mul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma concavity {U V : Submodule k R} [Module.Finite k V] (f : R →ₗ[k] R)
    (h : U ≤ V) (hf : U.map f ≤ V) :
    finrank k ↥(V ⊔ V.map f) + finrank k U ≤ 2 * finrank k V := by
  obtain ⟨Q, hQ⟩ := U.exists_isCompl
  let C := Q ⊓ V
  have h1 : U ⊔ C = V := by rw [← sup_inf_assoc_of_le Q h, hQ.sup_eq_top, top_inf_eq]
  have h2 : U ⊓ C = ⊥ := (hQ.disjoint.mono_right inf_le_left).eq_bot
  have h3 : V ⊔ V.map f = V ⊔ C.map f := by
    nth_rw 2 [← h1]
    rw [Submodule.map_sup, ← sup_assoc, sup_eq_left.mpr hf]
  rw [h3]
  have := Submodule.finiteDimensional_of_le h
  have := Submodule.finiteDimensional_of_le (show C ≤ V from inf_le_right)
  have h4 : finrank k V = finrank k U + finrank k C := by
    have e := U.finrank_sup_add_finrank_inf_eq C
    rw [h1, h2] at e
    simpa using e
  have h5 := V.finrank_sup_add_finrank_inf_eq (C.map f)
  have h6 := Submodule.finrank_map_le f C
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma concave_ratio (a : ℕ → ℝ) (hz : a 1 ≤ 2 * a 0)
    (ha : ∀ i : ℕ, a (i+2) + a i ≤ 2 * a (i+1)) (hmn : m ≤ n) :
    a n ≤ ((n+1 : ℝ)/(m+1 : ℝ)) * a m := by
  have step (i : ℕ) : a (i+1) * (i+1) ≤ a i * ((i+1) + 1) := by
    induction i with
    | zero => push_cast; linear_combination hz
    | succ i ih =>
      push_cast
      linear_combination ((i : ℝ) + 2) * ha i + ih
  have anti : Antitone (fun i : ℕ => a i / (i+1 : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    exact step _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (a m)]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp (anti hmn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma pencil_ratio (x : R) (V : Submodule k R) (hV : V.FG) (hmn : m ≤ n) :
    (finrank k ↥(pencil k x ^ n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) * finrank k ↥(pencil k x ^ m * V) := by
  let W := fun i => pencil k x ^ i * V
  let f := LinearMap.mulLeft k x
  have (i : ℕ) : Module.Finite k (W i) :=
    Module.Finite.iff_fg.mpr (((pencil_fg x).pow _).mul hV)
  have succ (i : ℕ) : W (i+1) = W i ⊔ (W i).map f := by
    unfold W
    rw [pow_succ', mul_assoc, pencil_mul]
  refine concave_ratio (fun i => finrank k (W i)) ?_ ?_ hmn
  · rw [succ 0]
    have e := concavity (V := W 0) f (U := ⊥) bot_le (by simp)
    exact_mod_cast (Nat.le_add_right _ _).trans e
  · intro i
    rw [succ (i+1)]
    have w : W i ⊔ (W i).map f ≤ W (i+1) := (succ _).ge
    exact_mod_cast concavity f (sup_le_iff.mp w).1 (sup_le_iff.mp w).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma box_ratio_mul (hmn : m ≤ n) (V : Submodule k R) (hV : V.FG) :
    (finrank k ↥(box k S n * V) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k ↥(box k S m * V) := by
  classical
  induction S using Finset.induction_on generalizing V with
  | empty =>
    unfold box
    rw [Finset.prod_empty, one_pow, one_pow, Finset.card_empty, pow_zero, one_mul, one_mul]
  | @insert x S hx ih =>
    have e (i : ℕ) :
        box k (insert x S) i * V = pencil k x ^ i * (box k S i * V) := by
      unfold box
      rw [Finset.prod_insert hx, mul_pow, mul_assoc]
    rw [e, e, Finset.card_insert_of_notMem hx, pow_succ', mul_assoc]
    have h : (box k S n).FG := Module.Finite.iff_fg.mp boxFinite
    apply (pencil_ratio x _ (h.mul hV) hmn).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_left_comm (pencil _ _ ^ _) (box k S n),
      mul_left_comm (pencil _ _ ^ _) (box k S m)]
    exact ih _ (((pencil_fg x).pow m).mul hV)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma box_ratio (hmn : m ≤ n) :
    (finrank k (box k S n) : ℝ) ≤
    ((n+1 : ℝ)/(m+1 : ℝ)) ^ S.card * finrank k (box k S m) := by
  have h : (1 : Submodule k R).FG := by
    rw [Submodule.one_eq_span]
    exact Submodule.fg_span (Set.finite_singleton _)
  have e := box_ratio_mul (S := S) hmn _ h
  rw [mul_one, mul_one] at e
  exact e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma box_mono_gens {S' : Finset R} (h : S' ⊆ S) : box k S' n ≤ box k S n := by
  apply pow_le_pow_left'
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun _ _ _ => one_le_pencil _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma cost_le_box_nat : cost k S n ≤ box k S n := by
  apply le_trans (cost_le_box _)
  rw [Nat.floor_natCast]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma box_compare {L : ℕ} (hS : S.card ≤ L)
    {S' : Finset R} (hS' : S'.card ≤ L)
    (hc : ∃ c ≤ L + 1, ∀ d : ℕ, finrank k (cost k S d) ≤
      (L + 1) * finrank k (cost k S' (c * d : ℕ))) :
    finrank k (box k S n) ≤ (L + 1) ^ (2*L + 1) * finrank k (box k S' n) := by
  let _cf := @costFinite
  let _bf := @boxFinite
  obtain ⟨c, hcl, hc⟩ := hc
  let r := (L + 1) * n
  have hr : n ≤ (L + 1) * r := by
    unfold r; rw [← mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have h1 : box k S n ≤ cost k S r := by
    apply le_trans box_le_cost
    apply cost_mono
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.mul_le_mul_right n (hS.trans (Nat.le_succ _)))
  apply le_trans (Submodule.finrank_mono h1)
  apply le_trans (hc r)
  rw [pow_succ', mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Submodule.finrank_mono cost_le_box_nat)
  apply le_trans (Submodule.finrank_mono (box_mono (Nat.mul_le_mul_right _ hcl)))
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_trans (box_ratio hr)
  gcongr
  rw [pow_mul]
  have hl : 1 ≤ ((L : ℝ) + 1)^2 := one_le_pow₀ (by simp)
  apply le_trans _ (pow_le_pow_right₀ hl hS')
  gcongr
  rw [div_le_iff₀ (by positivity)]
  unfold r; push_cast
  linear_combination hl
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end Source437
section Source438
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open Module
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R]
section Path
variable {V : Type} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V]
variable {A B : Submodule k V} [Module.Finite k B]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma path_one (hAB : A ≤ B)
    (l : List (Module.End R V))
    (hl : ∀ t ∈ l, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + l.length * (finrank k B - finrank k A) ∧
      ∀ x ∈ C, ∃ y ∈ A, l.prod y = x := by
  induction l with
  | nil => exact ⟨A, le_rfl, Nat.le_add_right _ _, fun x hx => ⟨x, hx, rfl⟩⟩
  | cons t l ih =>
    obtain ⟨C, hCA, hr, hx⟩ := ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))
    obtain ⟨hinj, hm⟩ := hl t (List.mem_cons_self ..)
    let f := t.restrictScalars k
    let D := C.map f
    have hDB : D ≤ B := by
      rintro _ ⟨x, hxC, rfl⟩
      exact hm (hCA hxC)
    refine ⟨A ⊓ D, inf_le_left, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hAB
      have := Submodule.finiteDimensional_of_le hDB
      have h1 := A.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hAB hDB)
      have h3 : finrank k C = finrank k D := (C.equivMapOfInjective f hinj).finrank_eq
      rw [List.length_cons, Nat.succ_mul]
      omega
    · rintro _ ⟨-, x, hxC, rfl⟩
      obtain ⟨y, hyA, rfl⟩ := hx x hxC
      exact ⟨y, hyA, by rw [List.prod_cons]; rfl⟩
variable {ι : Type} {L : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma path_many (hAB : A ≤ B)
    (l : ι → List (Module.End R V))
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B)
    (s : Finset ι) :
    ∃ C : Submodule k V, C ≤ A ∧
      finrank k A ≤ finrank k C + s.card * (L * (finrank k B - finrank k A)) ∧
      ∀ i ∈ s, ∀ x ∈ C, ∃ y ∈ A, (l i).prod y = x := by
  classical
  have := Submodule.finiteDimensional_of_le hAB
  induction s using Finset.induction_on with
  | empty => exact ⟨A, le_rfl, Nat.le_add_right _ _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨C, hC, hr, hx⟩ := ih
    obtain ⟨D, hD, hr', hx'⟩ := path_one hAB (l i) (hl i)
    refine ⟨C ⊓ D, inf_le_left.trans hC, ?_, ?_⟩
    · have := Submodule.finiteDimensional_of_le hC
      have := Submodule.finiteDimensional_of_le hD
      have h1 := C.finrank_sup_add_finrank_inf_eq D
      have h2 := Submodule.finrank_mono (sup_le hC hD)
      have h3 := Nat.mul_le_mul_right (finrank k B - finrank k A) (hlen i)
      rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
      omega
    · intro j hj x hxCD
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hx' x hxCD.2
      · exact hx j hj x hxCD.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma glue [Fintype ι] (hAB : A ≤ B)
    {K : ℕ} {A' : Submodule k V} (hA' : A' ≤ A)
    (hsize : finrank k A ≤ K * finrank k A')
    (hgap : (K * L ^ 2) * finrank k B < (K * L ^ 2 + 1) * finrank k A)
    (l : ι → List (Module.End R V)) (hi : Fintype.card ι ≤ L)
    (hlen : ∀ i, (l i).length ≤ L)
    (hl : ∀ i, ∀ t ∈ l i, Function.Injective t ∧ Set.MapsTo t A B) :
    ∃ x : V, x ≠ 0 ∧ x ∈ A' ∧ ∀ i, ∃ y ∈ A, (l i).prod y = x := by
  obtain ⟨C, hC, hr, hx⟩ := path_many hAB l hlen hl Finset.univ
  have := Submodule.finiteDimensional_of_le hAB
  have := Submodule.finiteDimensional_of_le hA'
  have := Submodule.finiteDimensional_of_le hC
  have hc : 0 < finrank k ↥(A' ⊓ C) := by
    rw [Finset.card_univ, ← mul_assoc] at hr
    have hL : Fintype.card ι * L ≤ L ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_right _ hi
    have h1 : finrank k A ≤ finrank k C + L ^ 2 * (finrank k B - finrank k A) :=
      hr.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _)
    have h2 : L ^ 2 * (finrank k B - finrank k A) < finrank k A' := by
      have h3 := Nat.mul_le_mul_left (K * L ^ 2) (Submodule.finrank_mono hAB)
      by_contra! hh
      have h4 := hsize.trans (Nat.mul_le_mul_left K hh)
      rw [← mul_assoc, Nat.mul_sub] at h4
      rw [Nat.succ_mul] at hgap
      omega
    have h3 := Submodule.finrank_mono (sup_le hA' hC)
    have h4 := A'.finrank_sup_add_finrank_inf_eq C
    omega
  have := Module.finrank_pos_iff.mp hc
  obtain ⟨x, hx0⟩ := exists_ne (0 : ↥(A' ⊓ C))
  exact ⟨x, fun h => hx0 (Subtype.ext h), x.prop.1, fun i => hx i (Finset.mem_univ _) x x.prop.2⟩
end Path
section Spaces
open MvPolynomial
variable {σ : Type} (s : Finset (σ →₀ ℕ)) (b : (σ →₀ ℕ) → Submodule k R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def space : Submodule k (MvPolynomial σ R) := {
  carrier := {f | f.support ⊆ s ∧ ∀ e, f.coeff e ∈ b e}
  zero_mem' := by simp
  , add_mem' {x y} hx hy := by
    classical
    constructor
    · exact support_add.trans (Finset.union_subset hx.1 hy.1)
    · intro e
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact (b e).add_mem (hx.2 e) (hy.2 e)
  smul_mem' z x hx := by
    constructor
    · exact support_smul.trans hx.1
    · intro e
      rw [coeff_smul]
      exact (b e).smul_mem z (hx.2 e) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def coeffsL : (space s b) →ₗ[k] (∀ e : s, b e) where
  toFun f e := ⟨f.val.coeff e.val, f.prop.2 _⟩
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext (coeff_smul _ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def coeffsEquiv : (space s b) ≃ₗ[k] (∀ e : s, b e) :=
  LinearEquiv.ofBijective (coeffsL s b) (by
    classical
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro f h
      apply Subtype.ext
      apply MvPolynomial.ext
      intro e
      change _ = 0
      by_contra he
      exact he (congrArg Subtype.val (congrFun h ⟨e, f.prop.1 (mem_support_iff.mpr he)⟩))
    · intro z
      let Z (e) := if h : e ∈ s then (z ⟨e, h⟩).val else 0
      let f := ∑ e ∈ s, monomial e (Z e)
      have hf (e) : f.coeff e = Z e := by
        rw [coeff_sum, Finset.sum_eq_single e]
        · rw [coeff_monomial, ite_eq_left rfl]
        · intro y _ hy
          rw [coeff_monomial, ite_eq_right hy]
        · intro h
          rw [coeff_monomial, ite_eq_left rfl]
          exact dite_eq_right h
      refine ⟨⟨f, ?_⟩, ?_⟩
      · constructor
        · intro e he
          by_contra h
          exact mem_support_iff.mp he ((hf e).trans (dite_eq_right h))
        · intro e
          rw [hf]
          unfold Z
          split
          · exact (z ⟨e, ‹_›⟩).prop
          · exact (b e).zero_mem
      · exact funext fun e => Subtype.ext ((hf e.val).trans (dite_eq_left e.prop)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem spaceFinite [∀ e, Module.Finite k (b e)] : Module.Finite k (space s b) :=
  Module.Finite.equiv (coeffsEquiv s b).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finrank_space [∀ e, Module.Finite k (b e)] :
    finrank k (space s b) = ∑ e ∈ s, finrank k (b e) := by
  rw [(coeffsEquiv s b).finrank_eq, finrank_pi_fintype]
  exact Finset.sum_attach s (fun e => finrank k (b e))
end Spaces
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end Source438
section Source439
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
open MvPolynomial Module Real
variable {I : Type} [Fintype I] {m p : ℕ} {D E δ τ H : ℝ} {g : Finset (Exps I m)}
variable {k : Type} [Field k] {R : Type} [CommRing R] [Algebra k R] {S : Finset R}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma dev_le_err {e : Exps I m} (he : shiftEn p e ≤ E) :
    dev p D e ≤ err p D E e :=
  le_add_of_nonneg_right (sub_nonneg.mpr he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma err_nonneg {e : Exps I m} (he : shiftEn p e ≤ E) : 0 ≤ err p D E e := by
  refine le_trans ?_ (dev_le_err he)
  unfold dev
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def bump (p : ℕ) (D E H τ : ℝ) (e : Exps I m) : ℕ :=
  ⌊H * (τ * D + err p D E e)⌋₊
variable {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma move_maps {t : Module.End R (MvPolynomial (I × Fin m) R)}
    (ht : Move k S p D H t)
    (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E) (hH : 0 ≤ H) :
    Set.MapsTo t
      (space (good g p D E τ) (fun _ => box k S n))
      (space g (fun f => box k S (n + bump p D E H τ f))) := by
  intro x hx
  rw [x.as_sum, map_sum]
  apply Submodule.sum_mem
  intro e he
  obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
  have heE := (hg e).mp heg
  have sm : monomial e (x.coeff e) = x.coeff e • (monomial e 1) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [sm, map_smul]
  constructor
  · intro f hf
    exact (hg f).mpr ((ht.energy e f (support_smul hf)).trans heE)
  · intro f
    beta_reduce
    rw [coeff_smul, smul_eq_mul, ← box_mul]
    apply Submodule.mul_mem_mul (hx.2 e)
    apply cost_le_box
    refine cost_mono ?_ (ht.coeff_mem e f)
    apply mul_le_mul_of_nonneg_left _ hH
    unfold err
    have h := (dev_le_err heE).trans heτ
    linear_combination h + heE
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma space_typical (hg : ∀ e, e ∈ g ↔ shiftEn p e ≤ E)
    (hc : S.card * (n : ℝ) ≤ δ * D) (hw : τ * D ≤ δ * D)
    {x : MvPolynomial (I × Fin m) R}
    (hx : x ∈ space (good g p D E τ) (fun _ => box k S n)) :
    Typical k S p D δ x where
  wt e he i := by
    obtain ⟨heg, heτ⟩ := Finset.mem_filter.mp (hx.1 he)
    apply le_trans _ (heτ.trans hw)
    apply le_trans _ (dev_le_err ((hg e).mp heg))
    exact Finset.single_le_sum (f := fun i => |rowWt p i e - D|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  coeff_mem e := cost_mono hc (box_le_cost (hx.2 e))
variable {α b : ℝ} {L : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma ratio (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hb : b = L * H / α) (hn : α * D ≤ n + 1) (hS : S.card ≤ L)
    {e : Exps I m} (he : shiftEn p e ≤ E) :
    (finrank k (box k S (n + bump p D E H τ e)) : ℝ) ≤
      exp (b * τ) * exp (b * (err p D E e / D)) * finrank k (box k S n) := by
  have hp := err_nonneg (D := D) he
  let y := H * (τ * D + err p D E e)
  have hy : 0 ≤ y := mul_nonneg hH (add_nonneg (mul_nonneg hτ.le hD.le) hp)
  apply le_trans (box_ratio (Nat.le_add_right _ _))
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : ((n : ℝ) + bump p D E H τ e + 1)/(n+1) ≤ exp (y/(α*D)) := by
    rw [add_right_comm, add_div, div_self (by positivity), add_comm]
    apply le_trans _ (add_one_le_exp _)
    gcongr
    exact Nat.floor_le hy
  rw [Nat.cast_add]
  apply le_trans (pow_le_pow_left₀ (by positivity) h _)
  rw [← exp_nat_mul, ← exp_add]
  apply exp_le_exp.mpr
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity))
  rw [hb]
  unfold y
  exact le_of_eq (by field_simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def reserve (L : ℕ) := (L+1)^(2*L+1) * L^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma atScale (hD : 0 < D) (hτ : 0 < τ) (hH : 0 ≤ H) (hα : 0 < α)
    (hτδ : τ ≤ δ) (hαδ : L * α ≤ δ)
    (hb : b = L * H / α)
    (conc : Concentrated I m p D b τ ((reserve L : ℝ) * exp (b * τ)) ((reserve L : ℝ) + 1)) :
    AtScale' I m p D L H δ := by
  obtain ⟨E, g, hg, hgap⟩ := conc
  intro k _ R _ _ _ S hS S' hS' hc A _ hA l hlen hl
  let _bf := @boxFinite
  let _sf := @spaceFinite
  let n := ⌊α * D⌋₊
  have hn : α * D ≤ n + 1 := (Nat.lt_floor_add_one _).le
  have hcost : S.card * (n : ℝ) ≤ δ * D := calc
    _ ≤ L * (α * D) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; gcongr
  let U := space (good g p D E τ) (fun _ => box k S n)
  let V := space g (fun e => box k S (n + bump p D E H τ e))
  have hUV : U ≤ V := fun _ hx =>
    ⟨hx.1.trans (Finset.filter_subset _ _),
      fun e => box_mono (Nat.le_add_right _ _) (hx.2 e)⟩
  have hUVgap : reserve L * finrank k V < (reserve L + 1) * finrank k U := by
    have hpos : 0 < (finrank k (box k S n) : ℝ) := by
      rw [Nat.cast_pos, finrank_pos_iff]
      exact ⟨⟨⟨1, Submodule.one_le.mp one_le_box⟩, 0,
        fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    unfold V U
    rw [finrank_space, finrank_space, Finset.sum_const, smul_eq_mul]
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    have bound := Finset.sum_le_sum fun e he =>
      ratio (k := k) hD hτ hH hα hb hn hS ((hg e).mp he)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at bound
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (by positivity))
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right hgap hpos
  let U' := space (good g p D E τ) (fun _ => box k S' n)
  have hU' : U' ≤ U := fun _ hx => ⟨hx.1, fun e => box_mono_gens hS' (hx.2 e)⟩
  have hsize : finrank k U ≤ (L+1)^(2*L+1) * finrank k U' := by
    unfold U U'
    rw [finrank_space, finrank_space, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    exact box_compare hS ((Finset.card_le_card hS').trans hS) hc
  obtain ⟨x, hx0, hx, hy⟩ := glue hUV hU' hsize hUVgap l hA hlen fun i t ht =>
    ⟨(hl _ _ ht).inj, move_maps (hl _ _ ht) hg hH⟩
  have typ : ∀ z ∈ U, Typical k S p D δ z := fun _ =>
    space_typical hg hcost (mul_le_mul_of_nonneg_right hτδ hD.le)
  refine ⟨x, hx0, space_typical hg ?_ (mul_le_mul_of_nonneg_right hτδ hD.le) hx, fun i => ?_⟩
  · apply le_trans _ hcost
    gcongr
  obtain ⟨y, hy, h⟩ := hy i
  exact ⟨y, typ y hy, h⟩
open Filter Topology in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma of_concentration (hc : Concentration) : LongJets' := by
  intro I _ L H hH δ hδ
  let α := δ / (L + 1)
  have hα : 0 < α := by unfold α; positivity
  have hαδ : L * α ≤ δ := by
    unfold α
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm (L : ℝ)]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  let b := L * H / α
  have hb : 0 ≤ b := by unfold b; positivity
  have hc0 : Continuous (fun τ => (reserve L : ℝ) * exp (b * τ)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (reserve L : ℝ) * exp (b * τ) < (reserve L : ℝ) + 1 := by
    exact ((hc0.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (show _ < (reserve L : ℝ) + 1 from by simp))
  obtain ⟨τ, hltτ, hτ, hτδ⟩ := (hlt.and (Ioc_mem_nhdsGT hδ)).exists
  obtain ⟨m₀, h⟩ := hc I b τ _ _ hb hτ (by positivity) hltτ
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨T₀, h⟩ := h m hm
  refine ⟨max T₀ 1, fun T p hT hp => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := max_le_iff.mp hT
  exact atScale (by positivity) hτ hH hα hτδ hαδ rfl (h T p hT₁ hp)
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end
end Source439
section Source440
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem long_jets' : LongJets' := of_concentration concentration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem long_jets : LongJets := long_jets'.weaken
end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
end Source440
end Port322
namespace Port322
section Source500
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
variable {K ι : Type*} [Field K] [CharZero K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def jointDegree (x : ι → K) : ℕ :=
  Module.finrank ℚ (Erdos322Aux.rootAlias09 ℚ (Set.range x))
open Classical in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def projectiveHeight (x : ι → K) : ℝ :=
  let F := Erdos322Aux.rootAlias09 ℚ (Set.range x)
  if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    let y : ι → F := fun i ↦ ⟨x i, Erdos322Aux.rootAlias03 ℚ _ ⟨i, rfl⟩⟩
    Height.logHeight y / jointDegree x
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def affineHeight (x : ι → K) : ℝ :=
  projectiveHeight (fun i ↦ Option.elim i 1 x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def height (x : K) : ℝ := affineHeight (fun _ : Unit ↦ x)
end OAI.NumberTheory.Transcendence.Arith
end
end
end Source500

end Port322
