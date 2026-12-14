import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.OctDefs
import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base

/-!
Four-slot grid linear forms encoding from a single Green-Tao 10-linear-forms edge.
-/

namespace GBDiag.Oct
open Finset GreenTao
open scoped BigOperators

private theorem expect_surjective_hom {A B : Type*} [Fintype A] [Fintype B]
    [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (hφ : Function.Surjective φ)
    (f : B → ℝ) :
    (𝔼 u : A, f (φ u)) = 𝔼 v : B, f v := by
  have hshift : ∀ v : B, (𝔼 u : A, f (φ u + v)) = 𝔼 u : A, f (φ u) := by
    intro v
    obtain ⟨u0, rfl⟩ := hφ v
    refine Fintype.expect_equiv (Equiv.addRight u0)
      (fun u => f (φ u + φ u0)) (fun u => f (φ u)) fun u => ?_
    simp [map_add]
  calc
    (𝔼 u : A, f (φ u)) = 𝔼 _v : B, 𝔼 u : A, f (φ u) :=
      (expect_const univ_nonempty _).symm
    _ = 𝔼 v : B, 𝔼 u : A, f (φ u + v) := by
      refine expect_congr rfl fun v _ => (hshift v).symm
    _ = 𝔼 u : A, 𝔼 v : B, f (φ u + v) := expect_comm _ _ _
    _ = 𝔼 _u : A, 𝔼 v : B, f v := by
      refine expect_congr rfl fun u _ => ?_
      exact Fintype.expect_equiv (Equiv.addLeft (φ u))
        (fun v => f (φ u + v)) f fun _ => rfl
    _ = 𝔼 v : B, f v := expect_const univ_nonempty _

private def slotEquiv : Slot ≃ Option (Fin 3) where
  toFun
    | (false, false) => none
    | (false, true) => some 0
    | (true, false) => some 1
    | (true, true) => some 2
  invFun
    | none => (false, false)
    | some r =>
      match r.val with
      | 0 => (false, true)
      | 1 => (true, false)
      | _ => (true, true)
  left_inv := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> rfl
  right_inv := by
    rintro (_ | ⟨r, hr⟩)
    · rfl
    · interval_cases r <;> rfl

private def pairEquiv : Fin 3 × Fin 3 ≃ Fin 9 :=
  finProdFinEquiv

private def coordIdx (i r : Fin 3) : Fin 10 :=
  (pairEquiv (i, r)).succ

private def coeff (P : ℕ) (i r : Fin 3) : ZMod P :=
  -(((coordIdx i r : ℕ) : ZMod P))

private def encBool (a : Label) : Fin 10 → Bool :=
  Fin.cons false fun m : Fin 9 =>
    let p := pairEquiv.symm m
    decide (slotEquiv (a p.1) = some p.2)

private def encLabel (a : Label) : Fin 10 × (Fin 10 → Bool) :=
  (0, encBool a)

private theorem encBool_zero (a : Label) : encBool a 0 = false := rfl

private theorem encBool_coordIdx (a : Label) (i r : Fin 3) :
    encBool a (coordIdx i r) = decide (slotEquiv (a i) = some r) := by
  simp [encBool, coordIdx]

private theorem encLabel_injective : Function.Injective encLabel := by
  intro a b hab
  have hbool : encBool a = encBool b := congrArg Prod.snd hab
  funext i
  apply slotEquiv.injective
  have hiff : ∀ r : Fin 3, slotEquiv (a i) = some r ↔ slotEquiv (b i) = some r := by
    intro r
    have hr := congrFun hbool (coordIdx i r)
    rw [encBool_coordIdx, encBool_coordIdx] at hr
    have ht : decide (slotEquiv (a i) = some r) = true ↔
        decide (slotEquiv (b i) = some r) = true := by
      rw [hr]
    simpa only [decide_eq_true_eq] using ht
  cases ha : slotEquiv (a i) with
  | none =>
    cases hb : slotEquiv (b i) with
    | none => rfl
    | some r =>
      have hcontra := (hiff r).mpr hb
      rw [ha] at hcontra
      cases hcontra
  | some r =>
    exact ((hiff r).mp ha).symm

private theorem coeff_ne_zero {P : ℕ} (hp10 : 10 < P) (i r : Fin 3) :
    coeff P i r ≠ 0 := by
  unfold coeff
  rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  have hpos : 0 < (coordIdx i r : ℕ) := Nat.succ_pos _
  have hlt : (coordIdx i r : ℕ) < P := lt_trans (coordIdx i r).isLt hp10
  exact Nat.not_dvd_of_pos_of_lt hpos hlt

private def tableHom (P : ℕ) :
    ((Fin 10 → ZMod P) × (Fin 10 → ZMod P)) →+ Table (ZMod P) where
  toFun u p :=
    ∑ r : Fin 3, coeff P p.1 r *
      (if slotEquiv p.2 = some r then u.2 (coordIdx p.1 r) else u.1 (coordIdx p.1 r))
  map_zero' := by
    funext p
    simp
  map_add' u v := by
    funext p
    change (∑ r : Fin 3, coeff P p.1 r *
      (if slotEquiv p.2 = some r then u.2 (coordIdx p.1 r) + v.2 (coordIdx p.1 r)
        else u.1 (coordIdx p.1 r) + v.1 (coordIdx p.1 r))) =
      (∑ r : Fin 3, coeff P p.1 r *
        (if slotEquiv p.2 = some r then u.2 (coordIdx p.1 r) else u.1 (coordIdx p.1 r))) +
      (∑ r : Fin 3, coeff P p.1 r *
        (if slotEquiv p.2 = some r then v.2 (coordIdx p.1 r) else v.1 (coordIdx p.1 r)))
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> ring

private theorem gtForm_encBool {P : ℕ}
    (u : (Fin 10 → ZMod P) × (Fin 10 → ZMod P)) (a : Label) :
    gtForm 10 0 (selPt (encBool a) u.1 u.2) = ∑ i : Fin 3, tableHom P u (i, a i) := by
  unfold gtForm
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, sub_self, zero_mul, zero_add, zero_sub]
  rw [← Fintype.sum_equiv pairEquiv
    (fun p : Fin 3 × Fin 3 =>
      (-(((pairEquiv p).succ : ℕ) : ZMod P)) *
        selPt (encBool a) u.1 u.2 (pairEquiv p).succ)
    (fun m : Fin 9 =>
      (-((m.succ : ℕ) : ZMod P)) * selPt (encBool a) u.1 u.2 m.succ)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [tableHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine sum_congr rfl fun r _ => ?_
  change coeff P i r * cond (encBool a (coordIdx i r)) (u.2 (coordIdx i r)) (u.1 (coordIdx i r)) = _
  rw [encBool_coordIdx]
  by_cases h : slotEquiv (a i) = some r <;> simp [h]

private theorem tableHom_surjective {P : ℕ} (hp : P.Prime) (hp10 : 10 < P) :
    Function.Surjective (tableHom P) := by
  have : Fact P.Prime := ⟨hp⟩
  intro X
  let x0 : Fin 10 → ZMod P :=
    Fin.cons 0 fun m : Fin 9 =>
      let p := pairEquiv.symm m
      if p.2 = 0 then (coeff P p.1 0)⁻¹ * X (p.1, (false, false)) else 0
  let x1 : Fin 10 → ZMod P :=
    Fin.cons 0 fun m : Fin 9 =>
      let p := pairEquiv.symm m
      x0 m.succ + (coeff P p.1 p.2)⁻¹ *
        (X (p.1, slotEquiv.symm (some p.2)) - X (p.1, (false, false)))
  have hx0 : ∀ i r : Fin 3,
      x0 (coordIdx i r) = if r = 0 then (coeff P i 0)⁻¹ * X (i, (false, false)) else 0 := by
    intro i r
    simp [x0, coordIdx]
  have hx1 : ∀ i r : Fin 3,
      x1 (coordIdx i r) = x0 (coordIdx i r) +
        (coeff P i r)⁻¹ * (X (i, slotEquiv.symm (some r)) - X (i, (false, false))) := by
    intro i r
    simp [x1, coordIdx]
  have hbase : ∀ i : Fin 3,
      (∑ r : Fin 3, coeff P i r * x0 (coordIdx i r)) = X (i, (false, false)) := by
    intro i
    calc
      (∑ r : Fin 3, coeff P i r * x0 (coordIdx i r))
        = ∑ r : Fin 3, if r = 0 then coeff P i 0 * ((coeff P i 0)⁻¹ * X (i, (false, false)))
            else 0 := by
          refine sum_congr rfl fun r _ => ?_
          rw [hx0]
          split_ifs with hr
          · subst hr; rfl
          · simp
      _ = coeff P i 0 * ((coeff P i 0)⁻¹ * X (i, (false, false))) := by simp
      _ = X (i, (false, false)) := mul_inv_cancel_left₀ (coeff_ne_zero hp10 i 0) _
  refine ⟨(x0, x1), ?_⟩
  funext ⟨i, s⟩
  change (∑ r : Fin 3, coeff P i r *
    (if slotEquiv s = some r then x1 (coordIdx i r) else x0 (coordIdx i r))) = X (i, s)
  cases hs : slotEquiv s with
  | none =>
    have hsf : s = (false, false) :=
      (slotEquiv.symm_apply_apply s).symm.trans (congrArg slotEquiv.symm hs)
    subst hsf
    simpa only [reduceCtorEq, ↓reduceIte] using hbase i
  | some r0 =>
    have hsr : s = slotEquiv.symm (some r0) := by
      have hsym := congrArg slotEquiv.symm hs
      simpa using hsym
    have hsum :
        (∑ r : Fin 3, coeff P i r *
          (if some r0 = some r then x1 (coordIdx i r) else x0 (coordIdx i r))) =
        (∑ r : Fin 3, coeff P i r * x0 (coordIdx i r)) +
          ∑ r : Fin 3, if r = r0 then coeff P i r0 * (x1 (coordIdx i r0) - x0 (coordIdx i r0))
            else 0 := by
      rw [← Finset.sum_add_distrib]
      refine sum_congr rfl fun r _ => ?_
      by_cases hr : r = r0
      · subst hr; simp only [↓reduceIte]; ring
      · have hr' : ¬ (some r0 = some r) := fun h => hr (Option.some.inj h).symm
        simp [hr, hr']
    rw [hsum, hbase i]
    simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte, hx1, add_sub_cancel_left]
    rw [mul_inv_cancel_left₀ (coeff_ne_zero hp10 i r0), ← hsr]
    ring

private theorem grid_nu_of_lf {P : ℕ} [NeZero P] (hp : P.Prime) (hp10 : 10 < P)
    {ν : ZMod P → ℝ} {η : ℝ} (hlf : LinearForms 10 P ν η) :
    Grid ν η := by
  refine ⟨hlf.1, fun S => ?_⟩
  let T : Finset (Fin 10 × (Fin 10 → Bool)) := S.image encLabel
  have hT : ∀ s ∈ T, s.2 s.1 = false := by
    intro s hs
    rcases mem_image.mp hs with ⟨a, _, rfl⟩
    exact encBool_zero a
  have hbound := hlf.2 T hT
  have hexp :
      (𝔼 X : Table (ZMod P), ∏ a ∈ S, ν (∑ i, X (i, a i))) =
      (∑ x0 : Fin 10 → ZMod P, ∑ x1 : Fin 10 → ZMod P,
        ∏ s ∈ T, ν (gtForm 10 s.1 (selPt s.2 x0 x1))) / (P : ℝ) ^ (2 * 10) := by
    rw [← expect_surjective_hom (tableHom P) (tableHom_surjective hp hp10)]
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x0 _ => sum_congr rfl fun x1 _ => ?_
      rw [prod_image fun a _ b _ hab => encLabel_injective hab]
      refine prod_congr rfl fun a _ => ?_
      rw [← gtForm_encBool (x0, x1) a]
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_pow]
      ring
  rw [hexp]
  exact hbound

private theorem grid_avg_one {G : Type} [Fintype G] [AddCommGroup G]
    {ν : G → ℝ} {η : ℝ} (h : Grid ν η) :
    Grid (fun x => (ν x + 1) / 2) η := by
  refine ⟨fun x => by linarith [h.1 x], fun S => ?_⟩
  have hmix : ∀ T U : Finset Label, Disjoint T U →
      |(𝔼 X : Table G,
        (∏ a ∈ T, ((ν (∑ i, X (i, a i)) + 1) / 2)) *
          (∏ a ∈ U, ν (∑ i, X (i, a i)))) - 1| ≤ η := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro U _
      simpa using h.2 U
    | @insert b T hb ih =>
      intro U hdisj
      have hbU : b ∉ U := (Finset.disjoint_insert_left.mp hdisj).1
      have hTU : Disjoint T U := (Finset.disjoint_insert_left.mp hdisj).2
      have hTins : Disjoint T (insert b U) := Finset.disjoint_insert_right.mpr ⟨hb, hTU⟩
      have h1 := abs_le.mp (ih (insert b U) hTins)
      have h2 := abs_le.mp (ih U hTU)
      have heq :
          (𝔼 X : Table G,
            (∏ a ∈ insert b T, ((ν (∑ i, X (i, a i)) + 1) / 2)) *
              (∏ a ∈ U, ν (∑ i, X (i, a i)))) =
          ((𝔼 X : Table G,
            (∏ a ∈ T, ((ν (∑ i, X (i, a i)) + 1) / 2)) *
              (∏ a ∈ insert b U, ν (∑ i, X (i, a i)))) +
           (𝔼 X : Table G,
            (∏ a ∈ T, ((ν (∑ i, X (i, a i)) + 1) / 2)) *
              (∏ a ∈ U, ν (∑ i, X (i, a i))))) / 2 := by
        rw [← Finset.expect_add_distrib, Finset.expect_div]
        refine expect_congr rfl fun X _ => ?_
        rw [prod_insert hb, prod_insert hbU]
        ring
      rw [heq, abs_le]
      constructor <;> linarith
  simpa using hmix S ∅ (Finset.disjoint_empty_right S)

theorem grid_of_lf {P : ℕ} [NeZero P] (hp : P.Prime) (hp10 : 10 < P)
    {ν : ZMod P → ℝ} {η : ℝ} (hlf : LinearForms 10 P ν η) :
    Grid (fun x => (ν x + 1) / 2) η :=
  grid_avg_one (grid_nu_of_lf hp hp10 hlf)

end GBDiag.Oct
