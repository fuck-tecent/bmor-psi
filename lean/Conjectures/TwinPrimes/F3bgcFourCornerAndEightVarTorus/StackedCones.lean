import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.SubConeOps
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.GradedAdjoin
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.SimplexCones

/-
Stacked coupled subcones SCstkPartial k E Z obtained by adjoining quadratic
h-coupling rays (from simpFan.stack id k) together with negative rays
Y_{j,i} = k^{(j)} / z_i^{(j)} for (j,i) in E on the face Z = 0.
Base case E = empty is the homogeneous face fan stkFaceFan k Z, whose
nondegeneracy follows from (simpFan.stack id k).ND by zero-extension.
Inductive steps on E.card use free_adjoin_Y.
-/

noncomputable section

namespace F3bgcFourCorner

open Finset Module
open scoped Classical BigOperators
open Dwork TgfqtShortProof.HilbertStep TgfqtShortProof.Toric

section FstkRays

abbrev Fstk (k : ℕ) : Fan (Option (Fin (k + 1) × Fin 5)) (Fan.Pieces (Fin 5) (Fin 5) k) :=
  simpFan.stack id k

lemma Fstk_ray_inl (k : ℕ) (j : Fin (k + 1)) (v : Fin 5) (u : Option (Fin (k + 1) × Fin 5)) :
    (Fstk k).ray (.inl (j, v)) u = if u = some (j, v) then 1 else 0 := by
  change (simpFan.spread (Fin (k + 1))).enlarged (Fan.left id k) (Fan.right id k) (.inl (j, v)) u = _
  rw [Fan.enlarged_left]
  cases u with
  | none => rfl
  | some w =>
    rcases w with ⟨j', v'⟩
    change send (Fin 5) ℤ j (simpFan.ray v) (j', v') = _
    rw [send_at]
    simp only [simpFan, Pi.single_apply, Option.some.injEq, Prod.mk.injEq]
    by_cases hj : j = j'
    · subst hj
      by_cases hv : v' = v
      · subst hv; simp
      · simp [hv]
    · simp [hj, Ne.symm hj]

lemma Fstk_ray_sq (k : ℕ) (j : Fin (k + 1)) (v : Fin 5) (u : Option (Fin (k + 1) × Fin 5)) :
    (Fstk k).ray (.inr (.inl (j, v))) u =
      (if u = none then 1 else 0) + (if u = some (j, v) then 2 else 0) := by
  change (simpFan.spread (Fin (k + 1))).enlarged (Fan.left id k) (Fan.right id k) (.inr (.inl (j, v))) u = _
  rw [Fan.enlarged_right]
  cases u with
  | none =>
    rw [(attach_at _ _).1]; simp
  | some w =>
    rcases w with ⟨j', v'⟩
    rw [(attach_at _ _).2]
    change send (Fin 5) ℤ j (simpFan.ray v) (j', v') + send (Fin 5) ℤ j (simpFan.ray v) (j', v') = _
    rw [send_at]
    simp only [simpFan, Pi.single_apply, reduceCtorEq, ite_false, zero_add, Option.some.injEq,
      Prod.mk.injEq]
    by_cases hj : j = j'
    · subst hj
      by_cases hv : v' = v
      · subst hv; simp
      · simp [hv]
    · simp [hj, Ne.symm hj]

lemma Fstk_ray_cross (k : ℕ) (j : Fin k) (v : Fin 5) (u : Option (Fin (k + 1) × Fin 5)) :
    (Fstk k).ray (.inr (.inr (j, v))) u =
      (if u = none then 1 else 0) +
      (if u = some (j.castSucc, v) then 1 else 0) +
      (if u = some (j.succ, v) then 1 else 0) := by
  change (simpFan.spread (Fin (k + 1))).enlarged (Fan.left id k) (Fan.right id k) (.inr (.inr (j, v))) u = _
  rw [Fan.enlarged_right]
  cases u with
  | none =>
    rw [(attach_at _ _).1]; simp
  | some w =>
    rcases w with ⟨j', v'⟩
    rw [(attach_at _ _).2]
    change send (Fin 5) ℤ j.castSucc (simpFan.ray v) (j', v') +
      send (Fin 5) ℤ j.succ (simpFan.ray v) (j', v') = _
    rw [send_at, send_at]
    simp only [simpFan, Pi.single_apply, reduceCtorEq, ite_false, zero_add, Option.some.injEq,
      Prod.mk.injEq]
    congr 1
    · by_cases hj : j.castSucc = j'
      · subst hj
        by_cases hv : v' = v
        · subst hv; simp
        · simp [hv]
      · simp [hj, Ne.symm hj]
    · by_cases hj : j.succ = j'
      · subst hj
        by_cases hv : v' = v
        · subst hv; simp
        · simp [hv]
      · simp [hj, Ne.symm hj]

lemma Fstk_ray_nonneg (k : ℕ) (e : Fan.Pieces (Fin 5) (Fin 5) k)
    (u : Option (Fin (k + 1) × Fin 5)) :
    0 ≤ (Fstk k).ray e u := by
  rcases e with ⟨j, v⟩ | (⟨j, v⟩ | ⟨j, v⟩)
  · rw [Fstk_ray_inl]; split_ifs <;> omega
  · rw [Fstk_ray_sq]; split_ifs <;> omega
  · rw [Fstk_ray_cross]; split_ifs <;> omega

lemma Fstk_ray_none_le_one (k : ℕ) (e : Fan.Pieces (Fin 5) (Fin 5) k) :
    (Fstk k).ray e none = 0 ∨ (Fstk k).ray e none = 1 := by
  rcases e with ⟨j, v⟩ | (⟨j, v⟩ | ⟨j, v⟩)
  · left; rw [Fstk_ray_inl]; simp
  · right; rw [Fstk_ray_sq]; simp
  · right; rw [Fstk_ray_cross]; simp

lemma Fstk_ray_sum_some (k : ℕ) (e : Fan.Pieces (Fin 5) (Fin 5) k) :
    (∑ w : Fin (k + 1) × Fin 5, (Fstk k).ray e (some w)) = 1 + (Fstk k).ray e none := by
  have hu := (Fstk k).unit e
  rw [Fintype.sum_option] at hu
  have hlin_none : (Fstk k).linear none = -1 := rfl
  have hlin_some : ∀ w : Fin (k + 1) × Fin 5, (Fstk k).linear (some w) = 1 := fun _ => rfl
  simp_rw [hlin_none, hlin_some, one_mul] at hu
  omega

end FstkRays

section StackedCoords

abbrev Istk (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4)) :=
  { u : Option (Fin (k + 1) × Fin 5) // ∀ p ∈ Z, u ≠ some (p.1, p.2.succ) }

def hIdx (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4)) : Istk k Z :=
  ⟨none, fun _ _ h => by cases h⟩

def skIdx (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4)) (j : Fin (k + 1)) : Istk k Z :=
  ⟨some (j, 0), fun p _ h => (Fin.succ_ne_zero p.2).symm (congrArg Prod.snd (Option.some.inj h))⟩

def szIdx (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4))
    (p : Fin (k + 1) × Fin 4) (hp : p ∉ Z) : Istk k Z :=
  ⟨some (p.1, p.2.succ), fun q hq h => hp (by
    have hv := Prod.mk.inj (Option.some.inj h)
    have h3 : p = q := Prod.ext hv.1 (Fin.succ_injective _ hv.2)
    exact h3 ▸ hq)⟩

lemma skIdx_inj {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} {j₁ j₂ : Fin (k + 1)}
    (h : skIdx k Z j₁ = skIdx k Z j₂) : j₁ = j₂ :=
  congrArg Prod.fst (Option.some.inj (congrArg Subtype.val h))

lemma szIdx_inj {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    {p q : Fin (k + 1) × Fin 4} {hp : p ∉ Z} {hq : q ∉ Z}
    (h : szIdx k Z p hp = szIdx k Z q hq) : p = q := by
  have hv := Prod.mk.inj (Option.some.inj (congrArg Subtype.val h))
  exact Prod.ext hv.1 (Fin.succ_injective _ hv.2)

lemma szIdx_eq_of_eq {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    {p q : Fin (k + 1) × Fin 4} {hp : p ∉ Z} {hq : q ∉ Z} (h : p = q) :
    szIdx k Z p hp = szIdx k Z q hq := by
  subst h; rfl

lemma szIdx_ne_skIdx {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (p : Fin (k + 1) × Fin 4) (hp : p ∉ Z) (j : Fin (k + 1)) :
    szIdx k Z p hp ≠ skIdx k Z j := fun h =>
  Fin.succ_ne_zero p.2 (congrArg Prod.snd (Option.some.inj (congrArg Subtype.val h)))

lemma hIdx_ne_skIdx {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (j : Fin (k + 1)) :
    hIdx k Z ≠ skIdx k Z j := fun h => by
  have := congrArg Subtype.val h; cases this

lemma hIdx_ne_szIdx {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (p : Fin (k + 1) × Fin 4) (hp : p ∉ Z) :
    hIdx k Z ≠ szIdx k Z p hp := fun h => by
  have := congrArg Subtype.val h; cases this

def svalAtZ {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (m : Istk k Z → ℤ) (j : Fin (k + 1)) (i : Fin 4) : ℤ :=
  if h : (j, i) ∈ Z then 0 else m (szIdx k Z (j, i) h)

lemma svalAtZ_of_mem {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (m : Istk k Z → ℤ) {j : Fin (k + 1)} {i : Fin 4} (h : (j, i) ∈ Z) :
    svalAtZ m j i = 0 := by
  simp [svalAtZ, h]

lemma svalAtZ_of_not_mem {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (m : Istk k Z → ℤ) {j : Fin (k + 1)} {i : Fin 4} (h : (j, i) ∉ Z) :
    svalAtZ m j i = m (szIdx k Z (j, i) h) := by
  simp [svalAtZ, h]

lemma svalAtZ_zero {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (j : Fin (k + 1)) (i : Fin 4) : svalAtZ (Z := Z) 0 j i = 0 := by
  simp [svalAtZ]

lemma svalAtZ_add {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (a b : Istk k Z → ℤ) (j : Fin (k + 1)) (i : Fin 4) :
    svalAtZ (a + b) j i = svalAtZ a j i + svalAtZ b j i := by
  unfold svalAtZ; split_ifs <;> simp

lemma svalAtZ_nsmul {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)}
    (n : ℕ) (a : Istk k Z → ℤ) (j : Fin (k + 1)) (i : Fin 4) :
    svalAtZ (n • a) j i = (n : ℤ) * svalAtZ a j i := by
  unfold svalAtZ; split_ifs <;> simp

def stkPosSum {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (m : Istk k Z → ℤ) : ℤ :=
  ∑ j : Fin (k + 1), (m (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ m j i) 0)

def stkLinSum {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (m : Istk k Z → ℤ) : ℤ :=
  ∑ j : Fin (k + 1), (m (skIdx k Z j) + ∑ i : Fin 4, svalAtZ m j i)

def stkWeightInt {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (m : Istk k Z → ℤ) : ℤ :=
  stkPosSum m - m (hIdx k Z)

lemma stkLinSum_eq_sum_nonh {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (m : Istk k Z → ℤ) :
    stkLinSum m = ∑ u : Istk k Z, if u = hIdx k Z then 0 else m u := by
  let f_full : Option (Fin (k + 1) × Fin 5) → ℤ := fun u =>
    match u with
    | none => 0
    | some w => if h : ∀ p ∈ Z, some w ≠ some (p.1, p.2.succ) then m ⟨some w, h⟩ else 0
  have h1 : stkLinSum m = ∑ u : Option (Fin (k + 1) × Fin 5), f_full u := by
    rw [Fintype.sum_option]
    change stkLinSum m = 0 + ∑ w : Fin (k + 1) × Fin 5, f_full (some w)
    rw [zero_add, Fintype.sum_prod_type]
    unfold stkLinSum
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ (n := 4)]
    congr 1
    · simp only [f_full]
      split_ifs with h
      · rfl
      · exact absurd (skIdx k Z j).property h
    · refine sum_congr rfl fun i _ => ?_
      simp only [f_full]
      by_cases hZ : (j, i) ∈ Z
      · rw [svalAtZ_of_mem _ hZ]
        split_ifs with h
        · exact absurd rfl (h (j, i) hZ)
        · rfl
      · rw [svalAtZ_of_not_mem _ hZ]
        split_ifs with h
        · rfl
        · exact absurd (szIdx k Z (j, i) hZ).property h
  rw [h1]
  symm
  have hrhs : (∑ u : Istk k Z, if u = hIdx k Z then 0 else m u) =
      ∑ u : Option (Fin (k + 1) × Fin 5),
        if h : ∀ p ∈ Z, u ≠ some (p.1, p.2.succ) then
          (if (⟨u, h⟩ : Istk k Z) = hIdx k Z then 0 else m ⟨u, h⟩)
        else 0 :=
    sum_subtype_eq_sum_dite (fun u : Option (Fin (k + 1) × Fin 5) => ∀ p ∈ Z, u ≠ some (p.1, p.2.succ))
      (fun u => if u = hIdx k Z then 0 else m u)
  rw [hrhs]
  refine sum_congr rfl fun u _ => ?_
  cases u with
  | none =>
    simp only [f_full]
    split_ifs with h1 h2
    · rfl
    · exfalso; exact h2 (Subtype.ext rfl)
    · rfl
  | some w =>
    simp only [f_full]
    split_ifs with h1 h2
    · exfalso; have := congrArg Subtype.val h2; cases this
    · rfl
    · rfl

lemma stkLinSum_add {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (a b : Istk k Z → ℤ) :
    stkLinSum (a + b) = stkLinSum a + stkLinSum b := by
  simp_rw [stkLinSum_eq_sum_nonh, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

lemma stkLinSum_nsmul {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (n : ℕ) (a : Istk k Z → ℤ) :
    stkLinSum (n • a) = (n : ℤ) * stkLinSum a := by
  simp_rw [stkLinSum_eq_sum_nonh, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

end StackedCoords

section StkFaceFan

abbrev SstkPos (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4)) :=
  { e : Fan.Pieces (Fin 5) (Fin 5) k // ∀ p ∈ Z, (Fstk k).ray e (some (p.1, p.2.succ)) = 0 }

def stkFaceFan (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4)) : Fan (Istk k Z) (SstkPos k Z) where
  ray e u := (Fstk k).ray e.val u.val
  linear u := (Fstk k).linear u.val
  unit e := by
    have hu := (Fstk k).unit e.val
    rw [← hu]
    have hrew : (∑ u : Istk k Z, (Fstk k).linear u.val * (Fstk k).ray e.val u.val) =
        ∑ u : Option (Fin (k + 1) × Fin 5),
          if _ : ∀ p ∈ Z, u ≠ some (p.1, p.2.succ) then
            (Fstk k).linear u * (Fstk k).ray e.val u
          else 0 :=
      sum_subtype_eq_sum_dite (fun u : Option (Fin (k + 1) × Fin 5) => ∀ p ∈ Z, u ≠ some (p.1, p.2.succ))
        (fun u => (Fstk k).linear u.val * (Fstk k).ray e.val u.val)
    rw [hrew]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      obtain ⟨p, hpZ, rfl⟩ := h
      rw [e.property p hpZ, mul_zero]
  full := by
    let W := Submodule.span ℚ (Set.range (castQ (Istk k Z) ∘ fun (e : SstkPos k Z) u => (Fstk k).ray e.val u.val))
    have hbasis : ∀ u : Istk k Z, castQ (Istk k Z) (Pi.single u 1) ∈ W := by
      intro u
      rcases u with ⟨u_val, hu⟩
      cases u_val with
      | none =>
        let e_old : SstkPos k Z := ⟨.inl (0, 0), fun p _ => by
          rw [Fstk_ray_inl, ite_eq_right]
          intro h; exact Fin.succ_ne_zero p.2 (Prod.mk.inj (Option.some.inj h)).2⟩
        let e_sq : SstkPos k Z := ⟨.inr (.inl (0, 0)), fun p _ => by
          rw [Fstk_ray_sq, ite_eq_right (by simp), zero_add, ite_eq_right]
          intro h; exact Fin.succ_ne_zero p.2 (Prod.mk.inj (Option.some.inj h)).2⟩
        have hmem_old : castQ (Istk k Z) (fun v => (Fstk k).ray e_old.val v.val) ∈ W :=
          Submodule.subset_span ⟨e_old, rfl⟩
        have hmem_sq : castQ (Istk k Z) (fun v => (Fstk k).ray e_sq.val v.val) ∈ W :=
          Submodule.subset_span ⟨e_sq, rfl⟩
        have heq : castQ (Istk k Z) (Pi.single ⟨none, hu⟩ 1) =
            castQ (Istk k Z) (fun v => (Fstk k).ray e_sq.val v.val) -
              (2 : ℚ) • castQ (Istk k Z) (fun v => (Fstk k).ray e_old.val v.val) := by
          ext v
          simp only [castQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, Pi.single_apply, e_sq, e_old, Fstk_ray_sq, Fstk_ray_inl]
          cases hv : v.val with
          | none =>
            have hve : v = ⟨none, hu⟩ := Subtype.ext hv
            simp [hve]
          | some w =>
            have hve : v ≠ ⟨none, hu⟩ := fun h => by have := congrArg Subtype.val h; rw [hv] at this; cases this
            simp only [hve, ite_false, reduceCtorEq, zero_add]
            split_ifs <;> norm_num
        rw [heq]
        exact W.sub_mem hmem_sq (W.smul_mem 2 hmem_old)
      | some w =>
        rcases w with ⟨j, v⟩
        let e_old : SstkPos k Z := ⟨.inl (j, v), fun p hpZ => by
          rw [Fstk_ray_inl, ite_eq_right (hu p hpZ).symm]⟩
        have hmem : castQ (Istk k Z) (fun x => (Fstk k).ray e_old.val x.val) ∈ W :=
          Submodule.subset_span ⟨e_old, rfl⟩
        have heq : castQ (Istk k Z) (Pi.single ⟨some (j, v), hu⟩ 1) =
            castQ (Istk k Z) (fun x => (Fstk k).ray e_old.val x.val) := by
          ext x
          simp only [castQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply, e_old, Fstk_ray_inl]
          by_cases h : x = ⟨some (j, v), hu⟩
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (fun he => h (Subtype.ext he))]
        rw [heq]
        exact hmem
    refine top_unique fun x _ => ?_
    have hx : x = ∑ u : Istk k Z, x u • castQ (Istk k Z) (Pi.single u 1) := by
      ext v
      simp [castQ, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (hbasis u)

lemma stkFaceFan_cone_iff (k : ℕ) (Z : Finset (Fin (k + 1) × Fin 4)) (m : Istk k Z → ℤ) :
    m ∈ (stkFaceFan k Z).cone ↔
      (∀ u : Istk k Z, 0 ≤ m u) ∧ 2 * m (hIdx k Z) ≤ stkLinSum m := by
  constructor
  · intro hm
    constructor
    · intro u
      have h1 := hm (LinearMap.proj u) fun e => by
        change (0 : ℚ) ≤ ((Fstk k).ray e.val u.val : ℚ)
        exact_mod_cast Fstk_ray_nonneg k e.val u.val
      change (0 : ℚ) ≤ (m u : ℚ) at h1
      exact_mod_cast h1
    · let f : (Istk k Z → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun x => (∑ u : Istk k Z, if u = hIdx k Z then 0 else x u) - 2 * x (hIdx k Z)
          map_add' := fun a b => by
            simp only [Pi.add_apply]
            have hsum : (∑ u : Istk k Z, if u = hIdx k Z then (0 : ℚ) else a u + b u) =
                (∑ u : Istk k Z, if u = hIdx k Z then (0 : ℚ) else a u) +
                (∑ u : Istk k Z, if u = hIdx k Z then (0 : ℚ) else b u) := by
              rw [← sum_add_distrib]
              exact sum_congr rfl fun u _ => by split_ifs <;> ring
            rw [hsum]; ring
          map_smul' := fun r a => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum]
            congr 1
            · refine sum_congr rfl fun u _ => by split_ifs <;> ring
            · ring }
      have hf : ∀ e : SstkPos k Z, 0 ≤ f ((stkFaceFan k Z).vectors e) := fun e => by
        have hsum_full := Fstk_ray_sum_some k e.val
        have hsum_sub : (∑ u : Istk k Z, if u = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val u.val) =
            ∑ w : Fin (k + 1) × Fin 5, (Fstk k).ray e.val (some w) := by
          have hrew : (∑ u : Istk k Z, if u = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val u.val) =
              ∑ u : Option (Fin (k + 1) × Fin 5),
                if h : ∀ p ∈ Z, u ≠ some (p.1, p.2.succ) then
                  (if (⟨u, h⟩ : Istk k Z) = hIdx k Z then 0 else (Fstk k).ray e.val u)
                else 0 :=
            sum_subtype_eq_sum_dite
              (fun u : Option (Fin (k + 1) × Fin 5) => ∀ p ∈ Z, u ≠ some (p.1, p.2.succ))
              (fun u => if u = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val u.val)
          rw [hrew, Fintype.sum_option]
          have hnone : (if h : ∀ p ∈ Z, (none : Option _) ≠ some (p.1, p.2.succ) then
              (if (⟨none, h⟩ : Istk k Z) = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val none)
              else 0) = 0 := by
            split_ifs with h1 h2
            · rfl
            · exfalso; exact h2 (Subtype.ext rfl)
            · rfl
          rw [hnone, zero_add]
          refine sum_congr rfl fun w _ => ?_
          split_ifs with h1 h2
          · exfalso; have := congrArg Subtype.val h2; cases this
          · rfl
          · push Not at h1
            obtain ⟨p, hpZ, hw⟩ := h1
            rw [hw, e.property p hpZ]
        have hle1 := Fstk_ray_none_le_one k e.val
        have hint : 0 ≤ (∑ u : Istk k Z, if u = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val u.val) -
            2 * (Fstk k).ray e.val none := by
          rw [hsum_sub, hsum_full]; omega
        have hcast : f ((stkFaceFan k Z).vectors e) =
            (((∑ u : Istk k Z, if u = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val u.val) -
              2 * (Fstk k).ray e.val none : ℤ) : ℚ) := by
          simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Fan.vectors, Function.comp_apply,
            stkFaceFan, castQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_sub, Int.cast_sum,
            Int.cast_mul, Int.cast_ofNat]
          congr 1
          refine sum_congr rfl fun u _ => by split_ifs <;> simp
        rw [hcast]
        exact_mod_cast hint
      have hm_f := hm f hf
      have hcast : f (castQ (Istk k Z) m) = ((stkLinSum m - 2 * m (hIdx k Z) : ℤ) : ℚ) := by
        rw [stkLinSum_eq_sum_nonh]
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, castQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_ofNat]
        congr 1
        refine sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [hcast] at hm_f
      have hint : (0 : ℤ) ≤ stkLinSum m - 2 * m (hIdx k Z) := by exact_mod_cast hm_f
      omega
  · rintro ⟨hnn, h2h⟩ f hf
    let S : ℤ := stkLinSum m
    have hS_nn : 0 ≤ S := by
      have hh := hnn (hIdx k Z); omega
    by_cases hS0 : S = 0
    · have hm0 : m = 0 := by
        ext u
        by_cases hu : u = hIdx k Z
        · subst hu; have := hnn (hIdx k Z); change m (hIdx k Z) = 0; omega
        · have hsum0 : ∑ v : Istk k Z, (if v = hIdx k Z then (0 : ℤ) else m v) = 0 := by
            rw [← stkLinSum_eq_sum_nonh]; exact hS0
          have hv := (sum_eq_zero_iff_of_nonneg fun v _ => by
            by_cases hv : v = hIdx k Z <;> simp [hv, hnn]).mp hsum0 u (mem_univ u)
          rwa [ite_eq_right hu] at hv
      rw [hm0, map_zero, map_zero]
    · have hSpos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast (lt_of_le_of_ne hS_nn (Ne.symm hS0))
      have h2hQ : (2 : ℚ) * (m (hIdx k Z) : ℚ) ≤ (S : ℚ) := by exact_mod_cast h2h
      have hhQ : (0 : ℚ) ≤ (m (hIdx k Z) : ℚ) := by exact_mod_cast hnn (hIdx k Z)
      let term : Istk k Z → (Istk k Z → ℚ) := fun u =>
        match h : u.val with
        | none => 0
        | some w =>
          let e_old : SstkPos k Z := ⟨.inl w, fun p hpZ => by
            rw [Fstk_ray_inl, ite_eq_right]
            intro heq; exact u.property p hpZ (h.trans heq.symm)⟩
          let e_sq : SstkPos k Z := ⟨.inr (.inl w), fun p hpZ => by
            rw [Fstk_ray_sq, ite_eq_right (by simp), zero_add, ite_eq_right]
            intro heq; exact u.property p hpZ (h.trans heq.symm)⟩
          ((m u : ℚ) * (m (hIdx k Z) : ℚ)) • (stkFaceFan k Z).vectors e_sq +
            ((m u : ℚ) * ((S : ℚ) - 2 * (m (hIdx k Z) : ℚ))) • (stkFaceFan k Z).vectors e_old
      have hterm_nn : ∀ u : Istk k Z, 0 ≤ f (term u) := fun ⟨u_val, hu⟩ => by
        cases u_val with
        | none => change 0 ≤ f 0; rw [map_zero]
        | some w =>
          dsimp only [term]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          have hmu : (0 : ℚ) ≤ (m ⟨some w, hu⟩ : ℚ) := by exact_mod_cast hnn ⟨some w, hu⟩
          refine add_nonneg (mul_nonneg (mul_nonneg hmu hhQ) (hf _))
            (mul_nonneg (mul_nonneg hmu (by linarith)) (hf _))
      have hdecomp : (S : ℚ) • castQ (Istk k Z) m = ∑ u : Istk k Z, term u := by
        ext v
        rw [Pi.smul_apply, smul_eq_mul, coord_cast, Finset.sum_apply]
        by_cases hv : v = hIdx k Z
        · subst hv
          have htv : ∀ u : Istk k Z, term u (hIdx k Z) =
              (if u = hIdx k Z then (0 : ℚ) else (m u : ℚ)) * (m (hIdx k Z) : ℚ) := fun ⟨u_val, hu⟩ => by
            cases u_val with
            | none =>
              have h1 : (⟨none, hu⟩ : Istk k Z) = hIdx k Z := rfl
              rw [ite_eq_left h1, zero_mul]; rfl
            | some w =>
              rcases w with ⟨j, v'⟩
              have h1 : (⟨some (j, v'), hu⟩ : Istk k Z) ≠ hIdx k Z := fun h => by
                have := congrArg Subtype.val h; cases this
              rw [ite_eq_right h1]
              dsimp only [term]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fan.vectors,
                Function.comp_apply, stkFaceFan, castQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
                hIdx, Fstk_ray_sq, Fstk_ray_inl, ite_true, reduceCtorEq, ite_false]
              norm_num
          simp_rw [htv, ← sum_mul]
          congr 1
          have hS_eq : (S : ℚ) = ∑ u : Istk k Z, if u = hIdx k Z then (0 : ℚ) else (m u : ℚ) := by
            change ((stkLinSum m : ℤ) : ℚ) = _
            rw [stkLinSum_eq_sum_nonh, Int.cast_sum]
            refine sum_congr rfl fun u _ => by split_ifs <;> simp
          exact hS_eq
        · have htv : ∀ u : Istk k Z, term u v =
              if u = v then (S : ℚ) * (m v : ℚ) else 0 := fun ⟨u_val, hu⟩ => by
            cases u_val with
            | none =>
              have h1 : (⟨none, hu⟩ : Istk k Z) ≠ v := fun h => hv h.symm
              rw [ite_eq_right h1]; rfl
            | some w =>
              rcases w with ⟨j, v'⟩
              have hv_ne_none : v.val ≠ none := fun h => hv (Subtype.ext h)
              dsimp only [term]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fan.vectors,
                Function.comp_apply, stkFaceFan, castQ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
                Fstk_ray_sq, Fstk_ray_inl, ite_eq_right hv_ne_none, zero_add]
              by_cases huv : (⟨some (j, v'), hu⟩ : Istk k Z) = v
              · subst huv
                simp only [ite_true]
                norm_num; ring
              · have hvne : v.val ≠ some (j, v') := fun h => huv (Subtype.ext h.symm)
                simp only [huv, hvne, ite_false]
                norm_num
          simp_rw [htv, sum_ite_eq', mem_univ, ite_true]
      have hsf : (S : ℚ) * f (castQ (Istk k Z) m) = ∑ u : Istk k Z, f (term u) := by
        rw [← smul_eq_mul, ← map_smul, hdecomp, map_sum]
      have hsum_nn : 0 ≤ ∑ u : Istk k Z, f (term u) := sum_nonneg fun u _ => hterm_nn u
      nlinarith

theorem stkFaceFan_ND {k_f : Type} [Field k_f] (k : ℕ)
    (Z : Finset (Fin (k + 1) × Fin 4))
    {c_all : Fan.Pieces (Fin 5) (Fin 5) k → k_f}
    (hnd : (Fstk k).ND c_all) :
    (stkFaceFan k Z).ND (fun e => c_all e.val) := by
  intro χ hχ0 hχmul hgrad s
  have hmem_Fstk : ∀ m : (Fstk k).cone,
      (∀ u : Option (Fin (k + 1) × Fin 5), 0 ≤ m.val u) ∧
        (∀ p ∈ Z, m.val (some (p.1, p.2.succ)) = 0) →
      (fun u : Istk k Z => m.val u.val) ∈ (stkFaceFan k Z).cone := by
    intro m ⟨hnn, hzero⟩
    rw [stkFaceFan_cone_iff]
    refine ⟨fun u => hnn u.val, ?_⟩
    have h1 : (fun u : Istk k ∅ => m.val u.val) ∈ (stkFaceFan k ∅).cone := by
      intro f hf
      have hf' : ∀ e : Fan.Pieces (Fin 5) (Fin 5) k,
          0 ≤ f (castQ (Istk k ∅) (fun u => (Fstk k).ray e u.val)) := fun e =>
        hf ⟨e, fun _ h => absurd h (notMem_empty _)⟩
      let resMap : (Option (Fin (k + 1) × Fin 5) → ℚ) →ₗ[ℚ] (Istk k ∅ → ℚ) :=
        { toFun := fun x u => x u.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let g : (Option (Fin (k + 1) × Fin 5) → ℚ) →ₗ[ℚ] ℚ := f.comp resMap
      exact m.property g hf'
    have h2 := (stkFaceFan_cone_iff k ∅ (fun u : Istk k ∅ => m.val u.val)).mp h1
    have hsum_eq : stkLinSum (Z := Z) (fun u : Istk k Z => m.val u.val) =
        stkLinSum (Z := ∅) (fun u : Istk k ∅ => m.val u.val) := by
      unfold stkLinSum
      refine sum_congr rfl fun j _ => ?_
      congr 1
      refine sum_congr rfl fun i _ => ?_
      by_cases hZ : (j, i) ∈ Z
      · rw [svalAtZ_of_mem _ hZ, svalAtZ_of_not_mem _ (notMem_empty _)]
        exact (hzero (j, i) hZ).symm
      · rw [svalAtZ_of_not_mem _ hZ, svalAtZ_of_not_mem _ (notMem_empty _)]; rfl
    rw [hsum_eq]
    exact h2.2
  have hnn_Fstk : ∀ m : (Fstk k).cone, ∀ u : Option (Fin (k + 1) × Fin 5), 0 ≤ m.val u := by
    intro m u
    have h1 := m.property (LinearMap.proj u) fun e => by
      change (0 : ℚ) ≤ ((Fstk k).ray e u : ℚ)
      exact_mod_cast Fstk_ray_nonneg k e u
    change (0 : ℚ) ≤ (m.val u : ℚ) at h1
    exact_mod_cast h1
  let χ_ext : (Fstk k).cone → k_f := fun m =>
    if h : ∀ p ∈ Z, m.val (some (p.1, p.2.succ)) = 0 then
      χ ⟨fun u => m.val u.val, hmem_Fstk m ⟨hnn_Fstk m, h⟩⟩
    else 0
  have hχ_ext0 : χ_ext 0 = 1 := by
    dsimp only [χ_ext]
    split_ifs with h1
    · exact hχ0
    · exact absurd (fun _ _ => rfl) h1
  have hχ_ext_mul : ∀ x y : (Fstk k).cone, χ_ext (x + y) = χ_ext x * χ_ext y := by
    intro x y
    have hiff : (∀ p ∈ Z, (x + y).val (some (p.1, p.2.succ)) = 0) ↔
        (∀ p ∈ Z, x.val (some (p.1, p.2.succ)) = 0) ∧
        (∀ p ∈ Z, y.val (some (p.1, p.2.succ)) = 0) := by
      constructor
      · intro h
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · have hx := hnn_Fstk x (some (p.1, p.2.succ))
          have hy := hnn_Fstk y (some (p.1, p.2.succ))
          have hxy := h p hp
          change x.val (some (p.1, p.2.succ)) + y.val (some (p.1, p.2.succ)) = 0 at hxy
          omega
        · have hx := hnn_Fstk x (some (p.1, p.2.succ))
          have hy := hnn_Fstk y (some (p.1, p.2.succ))
          have hxy := h p hp
          change x.val (some (p.1, p.2.succ)) + y.val (some (p.1, p.2.succ)) = 0 at hxy
          omega
      · rintro ⟨hx, hy⟩ p hp
        change x.val (some (p.1, p.2.succ)) + y.val (some (p.1, p.2.succ)) = 0
        rw [hx p hp, hy p hp, add_zero]
    dsimp only [χ_ext]
    by_cases hx : ∀ p ∈ Z, x.val (some (p.1, p.2.succ)) = 0
    · by_cases hy : ∀ p ∈ Z, y.val (some (p.1, p.2.succ)) = 0
      · have hxy : ∀ p ∈ Z, (x + y).val (some (p.1, p.2.succ)) = 0 := hiff.mpr ⟨hx, hy⟩
        rw [dite_eq_left hxy, dite_eq_left hx, dite_eq_left hy]
        have hadd : (⟨fun u => (x + y).val u.val, hmem_Fstk (x + y) ⟨hnn_Fstk (x + y), hxy⟩⟩ :
            (stkFaceFan k Z).cone) =
            ⟨fun u => x.val u.val, hmem_Fstk x ⟨hnn_Fstk x, hx⟩⟩ +
            ⟨fun u => y.val u.val, hmem_Fstk y ⟨hnn_Fstk y, hy⟩⟩ := Subtype.ext rfl
        rw [hadd]
        exact hχmul _ _
      · have hnxy : ¬ ∀ p ∈ Z, (x + y).val (some (p.1, p.2.succ)) = 0 := fun h => hy (hiff.mp h).2
        rw [dite_eq_right hnxy, dite_eq_left hx, dite_eq_right hy, mul_zero]
    · have hnxy : ¬ ∀ p ∈ Z, (x + y).val (some (p.1, p.2.succ)) = 0 := fun h => hx (hiff.mp h).1
      rw [dite_eq_right hnxy, dite_eq_right hx, zero_mul]
  have hgrad_ext : ∀ u : Option (Fin (k + 1) × Fin 5),
      ∑ e : Fan.Pieces (Fin 5) (Fin 5) k,
        (((Fstk k).ray e u : k_f) * c_all e) * χ_ext ((Fstk k).point e) = 0 := by
    intro u
    by_cases hu : ∀ p ∈ Z, u ≠ some (p.1, p.2.succ)
    · have hsum : (∑ e : Fan.Pieces (Fin 5) (Fin 5) k,
            (((Fstk k).ray e u : k_f) * c_all e) * χ_ext ((Fstk k).point e)) =
          ∑ e : SstkPos k Z,
            (((stkFaceFan k Z).ray e ⟨u, hu⟩ : k_f) * c_all e.val) * χ ((stkFaceFan k Z).point e) := by
        have hrew : (∑ e : SstkPos k Z,
            (((stkFaceFan k Z).ray e ⟨u, hu⟩ : k_f) * c_all e.val) * χ ((stkFaceFan k Z).point e)) =
            ∑ e : Fan.Pieces (Fin 5) (Fin 5) k,
              if h : ∀ p ∈ Z, (Fstk k).ray e (some (p.1, p.2.succ)) = 0 then
                (((Fstk k).ray e u : k_f) * c_all e) * χ ((stkFaceFan k Z).point ⟨e, h⟩)
              else 0 :=
          sum_subtype_eq_sum_dite
            (fun e : Fan.Pieces (Fin 5) (Fin 5) k => ∀ p ∈ Z, (Fstk k).ray e (some (p.1, p.2.succ)) = 0)
            (fun e => (((stkFaceFan k Z).ray e ⟨u, hu⟩ : k_f) * c_all e.val) * χ ((stkFaceFan k Z).point e))
        rw [hrew]
        refine sum_congr rfl fun e _ => ?_
        dsimp only [χ_ext]
        by_cases he : ∀ p ∈ Z, (Fstk k).ray e (some (p.1, p.2.succ)) = 0
        · have he' : ∀ p ∈ Z, ((Fstk k).point e).val (some (p.1, p.2.succ)) = 0 := he
          rw [dite_eq_left he', dite_eq_left he]; rfl
        · have he' : ¬ ∀ p ∈ Z, ((Fstk k).point e).val (some (p.1, p.2.succ)) = 0 := he
          rw [dite_eq_right he', dite_eq_right he, mul_zero]
      rw [hsum]
      exact hgrad ⟨u, hu⟩
    · push Not at hu
      obtain ⟨p, hpZ, rfl⟩ := hu
      refine sum_eq_zero fun e _ => ?_
      by_cases he : (Fstk k).ray e (some (p.1, p.2.succ)) = 0
      · rw [he, Int.cast_zero, zero_mul, zero_mul]
      · have hnot : ¬ ∀ q ∈ Z, ((Fstk k).point e).val (some (q.1, q.2.succ)) = 0 :=
          fun h => he (h p hpZ)
        dsimp only [χ_ext]
        rw [dite_eq_right hnot, mul_zero]
  have hall := hnd χ_ext hχ_ext0 hχ_ext_mul hgrad_ext s.val
  dsimp only [χ_ext] at hall
  have hs_prop : ∀ p ∈ Z, ((Fstk k).point s.val).val (some (p.1, p.2.succ)) = 0 := s.property
  rw [dite_eq_left hs_prop] at hall
  exact hall

end StkFaceFan

section StackedSubCones

abbrev Sstk (k : ℕ) (E Z : Finset (Fin (k + 1) × Fin 4)) :=
  SstkPos k Z ⊕ { p : Fin (k + 1) × Fin 4 // p ∈ E }

def stkRay (k : ℕ) (E Z : Finset (Fin (k + 1) × Fin 4)) (hEZ : Disjoint E Z) :
    Sstk k E Z → Istk k Z → ℤ :=
  Sum.elim (fun e u => (Fstk k).ray e.val u.val)
    (fun p => Pi.single (skIdx k Z p.val.1) 1 -
      Pi.single (szIdx k Z p.val (Finset.disjoint_left.mp hEZ p.property)) 1)

lemma stkLinSum_le_stkPosSum {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (m : Istk k Z → ℤ) :
    stkLinSum m ≤ stkPosSum m :=
  sum_le_sum fun _ _ => add_le_add (le_refl _) (sum_le_sum fun _ _ => le_max_left _ _)

lemma stkWeightInt_nonneg {k : ℕ} {Z : Finset (Fin (k + 1) × Fin 4)} (m : Istk k Z → ℤ)
    (hh : 0 ≤ m (hIdx k Z)) (h2h : 2 * m (hIdx k Z) ≤ stkLinSum m) :
    0 ≤ stkWeightInt m := by
  have hle := stkLinSum_le_stkPosSum m
  unfold stkWeightInt
  omega

def stkCone (k : ℕ) (E Z : Finset (Fin (k + 1) × Fin 4)) : AddSubmonoid (Istk k Z → ℤ) :=
  ⟨⟨{ m : Istk k Z → ℤ |
      0 ≤ m (hIdx k Z) ∧
      2 * m (hIdx k Z) ≤ stkLinSum m ∧
      (∀ p : Fin (k + 1) × Fin 4, p ∉ E → 0 ≤ svalAtZ m p.1 p.2) ∧
      (∀ j : Fin (k + 1), 0 ≤ m (skIdx k Z j) + ∑ i : Fin 4, min (svalAtZ m j i) 0) },
    fun {a b} ha hb => by
      refine ⟨add_nonneg ha.1 hb.1, ?_, fun p hp => ?_, fun j => ?_⟩
      · have ha2 := ha.2.1; have hb2 := hb.2.1
        rw [stkLinSum_add]; change 2 * (a (hIdx k Z) + b (hIdx k Z)) ≤ _; omega
      · rw [svalAtZ_add]; exact add_nonneg (ha.2.2.1 p hp) (hb.2.2.1 p hp)
      · have hmin : ∑ i : Fin 4, (min (svalAtZ a j i) 0 + min (svalAtZ b j i) 0) ≤
            ∑ i : Fin 4, min (svalAtZ (a + b) j i) 0 :=
          sum_le_sum fun i _ => by rw [svalAtZ_add]; exact min_zero_add_le _ _
        rw [sum_add_distrib] at hmin
        have ha2 := ha.2.2.2 j
        have hb2 := hb.2.2.2 j
        change 0 ≤ a (skIdx k Z j) + b (skIdx k Z j) + _
        omega⟩,
   by
     refine ⟨le_refl 0, ?_, fun _ _ => by simp [svalAtZ], fun _ => by simp [svalAtZ]⟩
     have h0 : stkLinSum (Z := Z) 0 = 0 := by simp [stkLinSum, svalAtZ]
     rw [h0]; simp⟩

def SCstkPartial (k : ℕ) (E Z : Finset (Fin (k + 1) × Fin 4)) (hEZ : Disjoint E Z) :
    SubCone (Istk k Z) (Sstk k E Z) where
  cone := stkCone k E Z
  w m := (stkWeightInt m.val).toNat
  w_zero := by
    have h0 : stkWeightInt (Z := Z) 0 = 0 := by simp [stkWeightInt, stkPosSum, svalAtZ]
    change (stkWeightInt (Z := Z) 0).toNat = 0
    rw [h0]; rfl
  w_add a b := by
    have ha_nn : 0 ≤ stkWeightInt a.val := stkWeightInt_nonneg a.val a.property.1 a.property.2.1
    have hb_nn : 0 ≤ stkWeightInt b.val := stkWeightInt_nonneg b.val b.property.1 b.property.2.1
    have hle : stkWeightInt (a.val + b.val) ≤ stkWeightInt a.val + stkWeightInt b.val := by
      unfold stkWeightInt stkPosSum
      have hpos : (∑ j : Fin (k + 1),
            ((a.val + b.val) (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ (a.val + b.val) j i) 0)) ≤
          (∑ j : Fin (k + 1), (a.val (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ a.val j i) 0)) +
          (∑ j : Fin (k + 1), (b.val (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ b.val j i) 0)) := by
        rw [← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        have hmax : ∑ i : Fin 4, max (svalAtZ (a.val + b.val) j i) 0 ≤
            ∑ i : Fin 4, (max (svalAtZ a.val j i) 0 + max (svalAtZ b.val j i) 0) :=
          sum_le_sum fun i _ => by rw [svalAtZ_add]; exact max_zero_add_le _ _
        rw [sum_add_distrib] at hmax
        change a.val (skIdx k Z j) + b.val (skIdx k Z j) + _ ≤ _
        omega
      change _ - (a.val (hIdx k Z) + b.val (hIdx k Z)) ≤ _
      omega
    change (stkWeightInt (a.val + b.val)).toNat ≤ (stkWeightInt a.val).toNat + (stkWeightInt b.val).toNat
    omega
  w_nsmul n a := by
    have ha_nn : 0 ≤ stkWeightInt a.val := stkWeightInt_nonneg a.val a.property.1 a.property.2.1
    have hrew : stkWeightInt (n • a.val) = (n : ℤ) * stkWeightInt a.val := by
      unfold stkWeightInt stkPosSum
      rw [mul_sub, mul_sum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      have h1 : (n • a.val) (skIdx k Z j) = (n : ℤ) * a.val (skIdx k Z j) := by simp
      rw [h1, mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [svalAtZ_nsmul, max_zero_nsmul]
    change (stkWeightInt (n • a.val)).toNat = n * (stkWeightInt a.val).toNat
    rw [hrew]
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul, Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg n) ha_nn),
      Int.toNat_of_nonneg ha_nn]
  w_eq_zero m hm := by
    have hm_nn : 0 ≤ stkWeightInt m.val := stkWeightInt_nonneg m.val m.property.1 m.property.2.1
    have hw0 : stkWeightInt m.val = 0 := by
      have := Int.toNat_of_nonneg hm_nn; omega
    have hle := stkLinSum_le_stkPosSum m.val
    have hh0 : m.val (hIdx k Z) = 0 := by
      have h1 := m.property.1; have h2 := m.property.2.1
      unfold stkWeightInt at hw0; omega
    have hpos0 : stkPosSum m.val = 0 := by
      unfold stkWeightInt at hw0; omega
    have hj_nn : ∀ j : Fin (k + 1), 0 ≤ m.val (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ m.val j i) 0 :=
      fun j => by
        have h1 := m.property.2.2.2 j
        have h2 : ∑ i : Fin 4, min (svalAtZ m.val j i) 0 ≤ ∑ i : Fin 4, max (svalAtZ m.val j i) 0 :=
          sum_le_sum fun i _ => le_trans (min_le_right _ _) (le_max_right _ _)
        omega
    have hj0 : ∀ j : Fin (k + 1), m.val (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ m.val j i) 0 = 0 :=
      fun j => (sum_eq_zero_iff_of_nonneg fun r _ => hj_nn r).mp hpos0 j (mem_univ j)
    have hk0 : ∀ j : Fin (k + 1), m.val (skIdx k Z j) = 0 := fun j => by
      have h1 := m.property.2.2.2 j
      have h2 : ∑ i : Fin 4, min (svalAtZ m.val j i) 0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
      have h3 : 0 ≤ ∑ i : Fin 4, max (svalAtZ m.val j i) 0 := sum_nonneg fun i _ => le_max_right _ _
      have h4 := hj0 j
      omega
    have hv0 : ∀ j i, svalAtZ m.val j i = 0 := fun j i => by
      have h1 := m.property.2.2.2 j
      have h2 := hj0 j
      rw [hk0 j, zero_add] at h1 h2
      have hmax0 : max (svalAtZ m.val j i) 0 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun l _ => le_max_right _ _).mp h2 i (mem_univ i)
      have hmin0 : min (svalAtZ m.val j i) 0 = 0 := by
        have hle' := sum_le_single_of_nonpos univ (fun l => min (svalAtZ m.val j l) 0)
          (fun l _ => min_le_right _ _) (mem_univ i)
        have := min_le_right (svalAtZ m.val j i) 0
        omega
      omega
    apply Subtype.ext; ext ⟨u_val, hu⟩
    cases u_val with
    | none => exact hh0
    | some w =>
      rcases w with ⟨j, v⟩
      cases v using Fin.cases with
      | zero => exact hk0 j
      | succ i =>
        have hni : (j, i) ∉ Z := fun h => hu (j, i) h rfl
        have h := hv0 j i
        rw [svalAtZ_of_not_mem m.val hni] at h
        exact h
  ray := stkRay k E Z hEZ
  ray_mem e := by
    cases e with
    | inl e =>
      have hcone : (fun u : Istk k Z => (Fstk k).ray e.val u.val) ∈ (stkFaceFan k Z).cone :=
        ((stkFaceFan k Z).point e).property
      have hiff := (stkFaceFan_cone_iff k Z _).mp hcone
      refine ⟨hiff.1 (hIdx k Z), hiff.2, fun p _ => ?_, fun j => ?_⟩
      · unfold svalAtZ; split_ifs
        · exact le_refl 0
        · exact hiff.1 _
      · change 0 ≤ (Fstk k).ray e.val (skIdx k Z j).val +
            ∑ i : Fin 4, min (svalAtZ (fun u : Istk k Z => (Fstk k).ray e.val u.val) j i) 0
        have hmin0 : ∀ i : Fin 4, min (svalAtZ (fun u : Istk k Z => (Fstk k).ray e.val u.val) j i) 0 = 0 :=
          fun i => by
            unfold svalAtZ; split_ifs
            · simp
            · exact min_eq_right (hiff.1 _)
        simp_rw [hmin0, sum_const_zero, add_zero]
        exact hiff.1 (skIdx k Z j)
    | inr p =>
      rcases p with ⟨⟨j₀, i₀⟩, hp⟩
      have hpZ : (j₀, i₀) ∉ Z := Finset.disjoint_left.mp hEZ hp
      have hh0 : stkRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩) (hIdx k Z) = 0 := by
        simp only [stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
          ite_eq_right (hIdx_ne_skIdx j₀), ite_eq_right (hIdx_ne_szIdx (j₀, i₀) hpZ), sub_self]
      have hkval : ∀ j, stkRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩) (skIdx k Z j) =
          if j = j₀ then 1 else 0 := fun j => by
        simp only [stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
          ite_eq_right (szIdx_ne_skIdx (j₀, i₀) hpZ j).symm, sub_zero]
        by_cases he : j = j₀
        · subst he; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (fun h => he (skIdx_inj h)), ite_eq_right he]
      have hzval : ∀ j i, svalAtZ (stkRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩)) j i =
          if (j, i) = (j₀, i₀) then -1 else 0 := fun j i => by
        by_cases hjiZ : (j, i) ∈ Z
        · rw [svalAtZ_of_mem _ hjiZ, ite_eq_right (fun h : (j, i) = (j₀, i₀) => hpZ (h ▸ hjiZ))]
        · rw [svalAtZ_of_not_mem _ hjiZ]
          simp only [stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
            ite_eq_right (szIdx_ne_skIdx (j, i) hjiZ j₀), zero_sub]
          by_cases he : (j, i) = (j₀, i₀)
          · rw [ite_eq_left (szIdx_eq_of_eq he), ite_eq_left he]
          · rw [ite_eq_right (fun h => he (szIdx_inj h)), ite_eq_right he, neg_zero]
      have hlin0 : stkLinSum (stkRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩)) = 0 := by
        unfold stkLinSum
        simp_rw [hkval, hzval]
        have hterm : ∀ j : Fin (k + 1),
            ((if j = j₀ then (1 : ℤ) else 0) +
              ∑ i : Fin 4, if (j, i) = (j₀, i₀) then (-1 : ℤ) else 0) = 0 := fun j => by
          by_cases hj : j = j₀
          · subst hj
            have hi : (∑ i : Fin 4, if (j, i) = (j, i₀) then (-1 : ℤ) else 0) = -1 := by
              have h1 : ∀ i : Fin 4, (if (j, i) = (j, i₀) then (-1 : ℤ) else 0) =
                  if i = i₀ then -1 else 0 := fun i => by by_cases h : i = i₀ <;> simp [h]
              simp_rw [h1, sum_ite_eq']; simp
            rw [ite_eq_left rfl, hi]; norm_num
          · rw [ite_eq_right hj, zero_add]
            exact sum_eq_zero fun i _ => by simp [hj]
        exact sum_eq_zero fun j _ => hterm j
      refine ⟨by rw [hh0], by rw [hh0, hlin0]; omega, fun q hq => ?_, fun j => ?_⟩
      · have hne : q ≠ (j₀, i₀) := fun h => hq (h ▸ hp)
        rw [hzval, ite_eq_right hne]
      · rw [hkval]; simp_rw [hzval]
        by_cases hj : j = j₀
        · subst hj
          have hsum : (∑ i : Fin 4, min (if (j, i) = (j, i₀) then (-1 : ℤ) else 0) 0) = -1 := by
            have h1 : ∀ i : Fin 4, min (if (j, i) = (j, i₀) then (-1 : ℤ) else 0) 0 =
                if i = i₀ then -1 else 0 := fun i => by by_cases h : i = i₀ <;> simp [h]
            simp_rw [h1, sum_ite_eq']; simp
          rw [ite_eq_left rfl, hsum]; norm_num
        · rw [ite_eq_right hj, zero_add]
          rw [sum_eq_zero fun i _ => by simp [hj]]
  w_ray e := by
    cases e with
    | inl e =>
      have hnn : ∀ u : Istk k Z, 0 ≤ (Fstk k).ray e.val u.val := fun u => Fstk_ray_nonneg k e.val u.val
      have hpos_eq : stkPosSum (fun u : Istk k Z => (Fstk k).ray e.val u.val) =
          stkLinSum (fun u : Istk k Z => (Fstk k).ray e.val u.val) := by
        unfold stkPosSum stkLinSum
        refine sum_congr rfl fun j _ => ?_
        congr 1
        refine sum_congr rfl fun i _ => ?_
        unfold svalAtZ; split_ifs
        · simp
        · exact max_eq_left (hnn _)
      have hlin_eq : stkLinSum (fun u : Istk k Z => (Fstk k).ray e.val u.val) =
          1 + (Fstk k).ray e.val none := by
        rw [stkLinSum_eq_sum_nonh]
        have hrew : (∑ u : Istk k Z, if u = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val u.val) =
            ∑ u : Option (Fin (k + 1) × Fin 5),
              if h : ∀ p ∈ Z, u ≠ some (p.1, p.2.succ) then
                (if (⟨u, h⟩ : Istk k Z) = hIdx k Z then 0 else (Fstk k).ray e.val u)
              else 0 :=
          sum_subtype_eq_sum_dite
            (fun u : Option (Fin (k + 1) × Fin 5) => ∀ p ∈ Z, u ≠ some (p.1, p.2.succ))
            (fun u => if u = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val u.val)
        rw [hrew, Fintype.sum_option]
        have hnone : (if h : ∀ p ∈ Z, (none : Option _) ≠ some (p.1, p.2.succ) then
            (if (⟨none, h⟩ : Istk k Z) = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val none)
            else 0) = 0 := by
          split_ifs with h1 h2
          · rfl
          · exfalso; exact h2 (Subtype.ext rfl)
          · rfl
        rw [hnone, zero_add]
        have hsome : (∑ w : Fin (k + 1) × Fin 5,
            if h : ∀ p ∈ Z, some w ≠ some (p.1, p.2.succ) then
              (if (⟨some w, h⟩ : Istk k Z) = hIdx k Z then (0 : ℤ) else (Fstk k).ray e.val (some w))
            else 0) = ∑ w : Fin (k + 1) × Fin 5, (Fstk k).ray e.val (some w) := by
          refine sum_congr rfl fun w _ => ?_
          split_ifs with h1 h2
          · exfalso; have := congrArg Subtype.val h2; cases this
          · rfl
          · push Not at h1
            obtain ⟨p, hpZ, hw⟩ := h1
            rw [hw, e.property p hpZ]
        rw [hsome, Fstk_ray_sum_some]
      change (stkWeightInt (fun u : Istk k Z => (Fstk k).ray e.val u.val)).toNat = 1
      unfold stkWeightInt
      rw [hpos_eq, hlin_eq]
      change (1 + (Fstk k).ray e.val none - (Fstk k).ray e.val none).toNat = 1
      simp
    | inr p =>
      rcases p with ⟨⟨j₀, i₀⟩, hp⟩
      have hpZ : (j₀, i₀) ∉ Z := Finset.disjoint_left.mp hEZ hp
      have hh0 : stkRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩) (hIdx k Z) = 0 := by
        simp only [stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
          ite_eq_right (hIdx_ne_skIdx j₀), ite_eq_right (hIdx_ne_szIdx (j₀, i₀) hpZ), sub_self]
      have hmax0 : ∀ j i, max (svalAtZ (stkRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩)) j i) 0 = 0 :=
        fun j i => by
          by_cases hZ : (j, i) ∈ Z
          · rw [svalAtZ_of_mem _ hZ]; simp
          · rw [svalAtZ_of_not_mem _ hZ]
            simp only [stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
              ite_eq_right (szIdx_ne_skIdx (j, i) hZ j₀), zero_sub]
            split_ifs <;> norm_num
      have hkval : ∀ j, stkRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩) (skIdx k Z j) =
          if j = j₀ then 1 else 0 := fun j => by
        simp only [stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
          ite_eq_right (szIdx_ne_skIdx (j₀, i₀) hpZ j).symm, sub_zero]
        by_cases hj : j = j₀
        · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
        · rw [ite_eq_right (fun h => hj (skIdx_inj h)), ite_eq_right hj]
      have hw1 : stkWeightInt (stkRay k E Z hEZ (.inr ⟨(j₀, i₀), hp⟩)) = 1 := by
        unfold stkWeightInt stkPosSum
        rw [hh0, sub_zero]
        simp_rw [hmax0, sum_const_zero, add_zero, hkval, sum_ite_eq']
        simp
      change (stkWeightInt _).toNat = 1
      rw [hw1]; rfl
  sublevel n := by
    let box := (u : Istk k Z) → Set.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))
    let f : { m : { m : Istk k Z → ℤ //
          0 ≤ m (hIdx k Z) ∧
          2 * m (hIdx k Z) ≤ stkLinSum m ∧
          (∀ p : Fin (k + 1) × Fin 4, p ∉ E → 0 ≤ svalAtZ m p.1 p.2) ∧
          (∀ j : Fin (k + 1), 0 ≤ m (skIdx k Z j) + ∑ i : Fin 4, min (svalAtZ m j i) 0) } //
        (stkWeightInt m.val).toNat ≤ n } → box := fun ⟨⟨m, hm⟩, hwn⟩ u => ⟨m u, by
      have hw_nn : 0 ≤ stkWeightInt m := stkWeightInt_nonneg m hm.1 hm.2.1
      have hw_le : stkWeightInt m ≤ (n : ℤ) := by
        have htn := Int.toNat_of_nonneg hw_nn
        have hwn' : ((stkWeightInt m).toNat : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hwn
        omega
      have hle_pos := stkLinSum_le_stkPosSum m
      have hh_le : m (hIdx k Z) ≤ (n : ℤ) := by
        have h1 := hm.1; have h2 := hm.2.1; unfold stkWeightInt at hw_le; omega
      have hpos_le : stkPosSum m ≤ 2 * (n : ℤ) := by
        unfold stkWeightInt at hw_le; omega
      have hj_nn : ∀ j : Fin (k + 1), 0 ≤ m (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ m j i) 0 :=
        fun j => by
          have h1 := hm.2.2.2 j
          have h2 : ∑ i : Fin 4, min (svalAtZ m j i) 0 ≤ ∑ i : Fin 4, max (svalAtZ m j i) 0 :=
            sum_le_sum fun i _ => le_trans (min_le_right _ _) (le_max_right _ _)
          omega
      rw [Set.mem_Icc]
      rcases u with ⟨u_val, hu⟩
      cases u_val with
      | none =>
        have h1 := hm.1
        change -(2 * (n : ℤ)) ≤ m (hIdx k Z) ∧ m (hIdx k Z) ≤ 2 * (n : ℤ)
        omega
      | some w =>
        rcases w with ⟨j, v⟩
        have hterm_le : m (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ m j i) 0 ≤ 2 * (n : ℤ) :=
          (single_le_sum (fun r _ => hj_nn r) (mem_univ j)).trans hpos_le
        have hk_nn : 0 ≤ m (skIdx k Z j) := by
          have h1 := hm.2.2.2 j
          have h2 : ∑ i : Fin 4, min (svalAtZ m j i) 0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
          omega
        have hmax_nn : 0 ≤ ∑ i : Fin 4, max (svalAtZ m j i) 0 := sum_nonneg fun i _ => le_max_right _ _
        cases v using Fin.cases with
        | zero =>
          change -(2 * (n : ℤ)) ≤ m (skIdx k Z j) ∧ m (skIdx k Z j) ≤ 2 * (n : ℤ)
          omega
        | succ i =>
          have hni : (j, i) ∉ Z := fun h => hu (j, i) h rfl
          have heq : m ⟨some (j, i.succ), hu⟩ = svalAtZ m j i := (svalAtZ_of_not_mem m hni).symm
          rw [heq]
          have hle_max : svalAtZ m j i ≤ ∑ l : Fin 4, max (svalAtZ m j l) 0 :=
            (le_max_left _ _).trans (single_le_sum (fun l _ => le_max_right _ _) (mem_univ i))
          have hge_min : ∑ l : Fin 4, min (svalAtZ m j l) 0 ≤ svalAtZ m j i :=
            (sum_le_single_of_nonpos univ (fun l => min (svalAtZ m j l) 0)
              (fun l _ => min_le_right _ _) (mem_univ i)).trans (min_le_left _ _)
          have h2 := hm.2.2.2 j
          omega⟩
    refine Finite.of_injective f fun a b h => Subtype.ext (Subtype.ext (funext fun u => ?_))
    exact congrArg Subtype.val (congrFun h u)
  sat := fun {x n} hn hx => by
    have hnp : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
    refine ⟨?_, ?_, fun p hp => ?_, fun j => ?_⟩
    · have h1 := hx.1; rw [Pi.smul_apply, nsmul_eq_mul] at h1; nlinarith
    · have h1 := hx.2.1; rw [Pi.smul_apply, nsmul_eq_mul, stkLinSum_nsmul] at h1; nlinarith
    · have h1 := hx.2.2.1 p hp; rw [svalAtZ_nsmul] at h1; nlinarith
    · have h1 := hx.2.2.2 j
      have h2 : (n • x) (skIdx k Z j) + ∑ i : Fin 4, min (svalAtZ (n • x) j i) 0 =
          (n : ℤ) * (x (skIdx k Z j) + ∑ i : Fin 4, min (svalAtZ x j i) 0) := by
        rw [Pi.smul_apply, nsmul_eq_mul, mul_add, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [svalAtZ_nsmul, min_zero_nsmul]
      rw [h2] at h1
      nlinarith

private lemma stkPartial_empty_free {k_f : Type} [Field k_f] [IsAlgClosed k_f] [Infinite k_f] (k : ℕ)
    (Z : Finset (Fin (k + 1) × Fin 4))
    (c_pos : Fan.Pieces (Fin 5) (Fin 5) k → k_f) (c_neg : Fin (k + 1) × Fin 4 → k_f)
    (hnd : (Fstk k).ND c_pos) :
    let C := SCstkPartial k ∅ Z (Finset.disjoint_empty_left Z)
    let c : Sstk k ∅ Z → k_f := Sum.elim (fun e => c_pos e.val) (fun p => c_neg p.val)
    ∃ (B : Type) (_ : Fintype B) (r : B → C.cone),
      Free (C.w ∘ r) (C.deriv c) (grBasis k_f C ∘ r) (grGrading k_f C) := by
  intro C c
  let F := stkFaceFan k Z
  have hmem_iff : ∀ m : Istk k Z → ℤ, m ∈ C.cone ↔ m ∈ (SubCone.ofFan F).cone := by
    intro m
    change m ∈ C.cone ↔ m ∈ F.cone
    rw [stkFaceFan_cone_iff]
    constructor
    · intro hm
      refine ⟨fun u => ?_, hm.2.1⟩
      rcases u with ⟨u_val, hu⟩
      cases u_val with
      | none => exact hm.1
      | some w =>
        rcases w with ⟨j, v⟩
        cases v using Fin.cases with
        | zero =>
          have h1 := hm.2.2.2 j
          have h2 : ∑ i : Fin 4, min (svalAtZ m j i) 0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
          change 0 ≤ m (skIdx k Z j)
          omega
        | succ i =>
          have hni : (j, i) ∉ Z := fun h => hu (j, i) h rfl
          have h1 := hm.2.2.1 (j, i) (notMem_empty _)
          rw [svalAtZ_of_not_mem m hni] at h1
          exact h1
    · rintro ⟨hnn, h2h⟩
      refine ⟨hnn (hIdx k Z), h2h, fun p _ => ?_, fun j => ?_⟩
      · unfold svalAtZ; split_ifs
        · exact le_refl 0
        · exact hnn _
      · have hmin0 : ∀ i : Fin 4, min (svalAtZ m j i) 0 = 0 := fun i => by
          unfold svalAtZ; split_ifs
          · simp
          · exact min_eq_right (hnn _)
        simp_rw [hmin0, sum_const_zero, add_zero]
        exact hnn (skIdx k Z j)
  let eC : (SubCone.ofFan F).cone ≃+ C.cone :=
    { toFun := fun m => ⟨m.val, (hmem_iff m.val).mpr m.property⟩
      invFun := fun m => ⟨m.val, (hmem_iff m.val).mp m.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hw : ∀ m : (SubCone.ofFan F).cone, C.w (eC m) = (SubCone.ofFan F).w m := by
    intro m
    have hnn : ∀ u : Istk k Z, 0 ≤ m.val u := ((stkFaceFan_cone_iff k Z m.val).mp m.property).1
    have hpos_eq : stkPosSum m.val = stkLinSum m.val := by
      unfold stkPosSum stkLinSum
      refine sum_congr rfl fun j _ => ?_
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold svalAtZ; split_ifs
      · simp
      · exact max_eq_left (hnn _)
    have hsum : stkWeightInt m.val = F.height m.val := by
      unfold stkWeightInt
      rw [hpos_eq, stkLinSum_eq_sum_nonh]
      change (∑ u : Istk k Z, if u = hIdx k Z then 0 else m.val u) - m.val (hIdx k Z) =
        ∑ u : Istk k Z, F.linear u * m.val u
      have hterm : ∀ u : Istk k Z, F.linear u * m.val u =
          (if u = hIdx k Z then 0 else m.val u) - (if u = hIdx k Z then m.val u else 0) := fun u => by
        rcases u with ⟨u_val, hu⟩
        cases u_val with
        | none =>
          have h1 : (⟨none, hu⟩ : Istk k Z) = hIdx k Z := Subtype.ext rfl
          have hlin : F.linear ⟨none, hu⟩ = -1 := rfl
          rw [hlin, ite_eq_left h1, ite_eq_left h1]; ring
        | some w =>
          have h1 : (⟨some w, hu⟩ : Istk k Z) ≠ hIdx k Z := fun h => by
            have := congrArg Subtype.val h; cases this
          have hlin : F.linear ⟨some w, hu⟩ = 1 := rfl
          rw [hlin, ite_eq_right h1, ite_eq_right h1]; ring
      simp_rw [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
    change (stkWeightInt m.val).toNat = (F.height m.val).toNat
    rw [hsum]
  let c0 : SstkPos k Z → k_f := fun e => c_pos e.val
  have hderiv : ∀ i : Istk k Z,
      grMap eC.toAddMonoidHom hw ((SubCone.ofFan F).deriv c0 i) = C.deriv c i := by
    intro i
    simp only [SubCone.deriv, map_sum, map_smul]
    rw [Fintype.sum_sum_type]
    have hempty : (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ (∅ : Finset _) },
        ((C.ray (.inr p) i : k_f) * c (.inr p)) • grBasis k_f C (C.point (.inr p))) = 0 :=
      sum_eq_zero fun p _ => absurd p.property (notMem_empty _)
    rw [hempty, add_zero]
    refine sum_congr rfl fun e _ => ?_
    rw [grMap_basis (k := k_f) eC.toAddMonoidHom hw ((SubCone.ofFan F).point e)]
    have hpt : eC.toAddMonoidHom ((SubCone.ofFan F).point e) = C.point (.inl e) := by
      apply Subtype.ext; ext v; rfl
    rw [hpt]; rfl
  obtain ⟨B, hB, r, _, hfree0⟩ := ofFan_free (k := k_f) F (stkFaceFan_ND k Z hnd)
  exact ⟨B, hB, eC ∘ r, free_of_subcone_iso (Equiv.refl _) eC hw hderiv hfree0⟩

theorem stkPartial_free {k_f : Type} [Field k_f] [IsAlgClosed k_f] [Infinite k_f] (k : ℕ)
    (c_pos : Fan.Pieces (Fin 5) (Fin 5) k → k_f) (c_neg : Fin (k + 1) × Fin 4 → k_f)
    (hnd : (Fstk k).ND c_pos) (hcn : ∀ p, c_neg p ≠ 0)
    (E Z : Finset (Fin (k + 1) × Fin 4)) (hEZ : Disjoint E Z) :
    let C := SCstkPartial k E Z hEZ
    let c : Sstk k E Z → k_f := Sum.elim (fun e => c_pos e.val) (fun p => c_neg p.val)
    ∃ (B : Type) (_ : Fintype B) (r : B → C.cone),
      Free (C.w ∘ r) (C.deriv c) (grBasis k_f C ∘ r) (grGrading k_f C) := by
  induction hcard : E.card generalizing E Z with
  | zero =>
    have hE : E = ∅ := card_eq_zero.mp hcard
    subst hE
    exact stkPartial_empty_free k Z c_pos c_neg hnd
  | succ m ih =>
    intro C c
    have hne : E.Nonempty := card_pos.mp (by omega)
    obtain ⟨⟨j₀, i₀⟩, hp₀⟩ := hne
    let E' := E.erase (j₀, i₀)
    let Z' := insert (j₀, i₀) Z
    have hp₀Z : (j₀, i₀) ∉ Z := Finset.disjoint_left.mp hEZ hp₀
    have hE'Z : Disjoint E' Z := Finset.disjoint_of_subset_left (erase_subset _ E) hEZ
    have hE'Z' : Disjoint E' Z' := by
      rw [disjoint_insert_right]
      exact ⟨notMem_erase _ E, hE'Z⟩
    have hm_card : E'.card = m := by
      have h1 : E'.card = E.card - 1 := card_erase_of_mem hp₀
      omega
    obtain ⟨B₁, hB₁, r₁, hf₁⟩ := ih E' Z hE'Z hm_card
    obtain ⟨B₂, hB₂, r₂, hf₂⟩ := ih E' Z' hE'Z' hm_card
    let C_pos := SCstkPartial k E' Z hE'Z
    let C_face := SCstkPartial k E' Z' hE'Z'
    let c_pos' : Sstk k E' Z → k_f := Sum.elim (fun e => c_pos e.val) (fun p => c_neg p.val)
    let c_face' : Sstk k E' Z' → k_f := Sum.elim (fun e => c_pos e.val) (fun p => c_neg p.val)
    let t : Istk k Z := szIdx k Z (j₀, i₀) hp₀Z
    let eI : Option (Istk k Z') ≃ Istk k Z :=
      { toFun := fun o => match o with
          | none => t
          | some ⟨u, hu⟩ => ⟨u, fun q hq => hu q (mem_insert_of_mem hq)⟩
        invFun := fun u => if hu : u = t then none else some ⟨u.val, fun q hq => by
          rcases mem_insert.mp hq with rfl | hqZ
          · intro heq; exact hu (Subtype.ext heq)
          · exact u.property q hqZ⟩
        left_inv := fun o => by
          cases o with
          | none => simp
          | some u =>
            have hne' : (⟨u.val, fun q hq => u.property q (mem_insert_of_mem hq)⟩ : Istk k Z) ≠ t :=
              fun h => u.property (j₀, i₀) (mem_insert_self _ Z) (congrArg Subtype.val h)
            simp [hne']
        right_inv := fun u => by
          dsimp
          split_ifs with hu
          · exact hu.symm
          · rfl }
    let ins_pos : C_pos.cone →+ C.cone :=
      { toFun := fun m => ⟨m.val,
          ⟨m.property.1, m.property.2.1,
           fun q hq => m.property.2.2.1 q (fun h => hq (mem_of_mem_erase h)),
           m.property.2.2.2⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hpos_inj : Function.Injective ins_pos := fun a b h =>
      Subtype.ext (congrArg (fun x : C.cone => x.val) h)
    have hpos_w : ∀ m, C.w (ins_pos m) = C_pos.w m := fun _ => rfl
    have hpos_mem : ∀ m : C.cone, 0 ≤ m.val t ↔ m ∈ Set.range ins_pos := fun m => by
      constructor
      · intro ht
        refine ⟨⟨m.val, ⟨m.property.1, m.property.2.1, fun q hq => ?_, m.property.2.2.2⟩⟩, rfl⟩
        by_cases hqp : q = (j₀, i₀)
        · subst hqp; rw [svalAtZ_of_not_mem m.val hp₀Z]; exact ht
        · exact m.property.2.2.1 q (fun h => hq (mem_erase.mpr ⟨hqp, h⟩))
      · rintro ⟨m₁, rfl⟩
        have h1 := m₁.property.2.2.1 (j₀, i₀) (notMem_erase _ E)
        rw [svalAtZ_of_not_mem m₁.val hp₀Z] at h1
        exact h1
    let extF : (Istk k Z' → ℤ) → (Istk k Z → ℤ) := fun m u =>
      if h : u = t then 0 else m ⟨u.val, fun q hq => by
        rcases mem_insert.mp hq with rfl | hqZ
        · intro heq; exact h (Subtype.ext heq)
        · exact u.property q hqZ⟩
    have hext_h : ∀ m : Istk k Z' → ℤ, extF m (hIdx k Z) = m (hIdx k Z') := fun m => by
      unfold extF
      have hne_t : hIdx k Z ≠ t := hIdx_ne_szIdx (j₀, i₀) hp₀Z
      simp only [hne_t, dite_false]
      exact congrArg m (Subtype.ext rfl)
    have hext_k : ∀ (m : Istk k Z' → ℤ) (j : Fin (k + 1)),
        extF m (skIdx k Z j) = m (skIdx k Z' j) := fun m j => by
      unfold extF
      have hne_t : skIdx k Z j ≠ t := (szIdx_ne_skIdx (j₀, i₀) hp₀Z j).symm
      simp only [hne_t, dite_false]
      exact congrArg m (Subtype.ext rfl)
    have hext_val : ∀ (m : Istk k Z' → ℤ) (j : Fin (k + 1)) (i : Fin 4),
        svalAtZ (Z := Z) (extF m) j i = svalAtZ (Z := Z') m j i := fun m j i => by
      by_cases hji : (j, i) = (j₀, i₀)
      · have h1 : (j, i) ∈ Z' := hji ▸ mem_insert_self _ Z
        have h2 : (j, i) ∉ Z := hji ▸ hp₀Z
        rw [svalAtZ_of_not_mem _ h2, svalAtZ_of_mem _ h1]
        have ht_eq : szIdx k Z (j, i) h2 = t := szIdx_eq_of_eq hji
        unfold extF; simp [ht_eq]
      · by_cases hZ : (j, i) ∈ Z
        · rw [svalAtZ_of_mem _ hZ, svalAtZ_of_mem _ (mem_insert_of_mem hZ)]
        · have hZ' : (j, i) ∉ Z' := fun h => by
            rcases mem_insert.mp h with h1 | h2
            · exact hji h1
            · exact hZ h2
          rw [svalAtZ_of_not_mem _ hZ, svalAtZ_of_not_mem _ hZ']
          have hne_t : szIdx k Z (j, i) hZ ≠ t := fun h => hji (szIdx_inj h)
          unfold extF; simp only [hne_t, dite_false]
          exact congrArg m (Subtype.ext rfl)
    have hext_lin : ∀ m : Istk k Z' → ℤ, stkLinSum (extF m) = stkLinSum m := fun m => by
      unfold stkLinSum; simp_rw [hext_k, hext_val]
    have hext_wt : ∀ m : Istk k Z' → ℤ, stkWeightInt (extF m) = stkWeightInt m := fun m => by
      unfold stkWeightInt stkPosSum; simp_rw [hext_h, hext_k, hext_val]
    let ins_face : C_face.cone →+ C.cone :=
      { toFun := fun m => ⟨extF m.val,
          ⟨by rw [hext_h]; exact m.property.1,
           by rw [hext_h, hext_lin]; exact m.property.2.1,
           fun q hq => by rw [hext_val]; exact m.property.2.2.1 q (fun h => hq (mem_of_mem_erase h)),
           fun j => by rw [hext_k]; simp_rw [hext_val]; exact m.property.2.2.2 j⟩⟩
        map_zero' := by
          apply Subtype.ext; ext u
          change extF 0 u = 0
          unfold extF; split_ifs <;> rfl
        map_add' := fun a b => by
          apply Subtype.ext; ext u
          change extF (a.val + b.val) u = extF a.val u + extF b.val u
          unfold extF; split_ifs <;> simp }
    have hface_inj : Function.Injective ins_face := fun a b h => by
      apply Subtype.ext; ext u
      have hu := congrFun (congrArg (fun x : C.cone => x.val) h) (eI (some u))
      have hne_t : eI (some u) ≠ t := fun he =>
        u.property (j₀, i₀) (mem_insert_self _ Z) (congrArg Subtype.val he)
      change extF a.val (eI (some u)) = extF b.val (eI (some u)) at hu
      unfold extF at hu
      simp only [hne_t, dite_false] at hu
      exact hu
    have hface_w : ∀ m, C.w (ins_face m) = C_face.w m := fun m => by
      change (stkWeightInt (extF m.val)).toNat = (stkWeightInt m.val).toNat
      rw [hext_wt]
    have hface_mem : ∀ m : C.cone, m.val t = 0 ↔ m ∈ Set.range ins_face := fun m => by
      constructor
      · intro ht0
        let m₀ : Istk k Z' → ℤ := fun u => m.val (eI (some u))
        have hm₀_eq : extF m₀ = m.val := by
          ext u
          unfold extF
          split_ifs with hu
          · subst hu; exact ht0.symm
          · rfl
        have hm₀_mem : m₀ ∈ C_face.cone := by
          refine ⟨?_, ?_, fun q hq => ?_, fun j => ?_⟩
          · rw [← hext_h m₀, hm₀_eq]; exact m.property.1
          · rw [← hext_h m₀, ← hext_lin m₀, hm₀_eq]; exact m.property.2.1
          · rw [← hext_val, hm₀_eq]
            by_cases hqp : q = (j₀, i₀)
            · subst hqp; rw [svalAtZ_of_not_mem m.val hp₀Z]; exact ht0.ge
            · exact m.property.2.2.1 q (fun h => hq (mem_erase.mpr ⟨hqp, h⟩))
          · rw [← hext_k m₀ j]
            simp_rw [← hext_val m₀]
            rw [hm₀_eq]
            exact m.property.2.2.2 j
        exact ⟨⟨m₀, hm₀_mem⟩, Subtype.ext hm₀_eq⟩
      · rintro ⟨m₀, rfl⟩
        change extF m₀.val t = 0
        unfold extF; simp
    let yIdx : Sstk k E Z := .inr ⟨(j₀, i₀), hp₀⟩
    have hy_t : C.ray yIdx t = -1 := by
      simp only [C, SCstkPartial, yIdx, stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply, t,
        ite_eq_right (szIdx_ne_skIdx (j₀, i₀) hp₀Z j₀), ite_true]
      norm_num
    have hy_h : C.ray yIdx (hIdx k Z) = 0 := by
      simp only [C, SCstkPartial, yIdx, stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
        ite_eq_right (hIdx_ne_skIdx j₀), ite_eq_right (hIdx_ne_szIdx (j₀, i₀) hp₀Z), sub_self]
    have hy_k : ∀ j, C.ray yIdx (skIdx k Z j) = if j = j₀ then 1 else 0 := fun j => by
      simp only [C, SCstkPartial, yIdx, stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
        ite_eq_right (szIdx_ne_skIdx (j₀, i₀) hp₀Z j).symm, sub_zero]
      by_cases hj : j = j₀
      · subst hj; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right (fun h => hj (skIdx_inj h)), ite_eq_right hj]
    have hy_z : ∀ j i, svalAtZ (C.ray yIdx) j i = if (j, i) = (j₀, i₀) then -1 else 0 := fun j i => by
      by_cases hZ : (j, i) ∈ Z
      · rw [svalAtZ_of_mem _ hZ, ite_eq_right (fun h : (j, i) = (j₀, i₀) => hp₀Z (h ▸ hZ))]
      · rw [svalAtZ_of_not_mem _ hZ]
        simp only [C, SCstkPartial, yIdx, stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply,
          ite_eq_right (szIdx_ne_skIdx (j, i) hZ j₀), zero_sub]
        by_cases hji : (j, i) = (j₀, i₀)
        · rw [ite_eq_left (szIdx_eq_of_eq hji), ite_eq_left hji]
        · rw [ite_eq_right (fun h => hji (szIdx_inj h)), ite_eq_right hji, neg_zero]
    have hy_w_calc : ∀ m : C.cone,
        stkWeightInt (C.point yIdx + m).val =
          stkWeightInt m.val + (1 + max (m.val t - 1) 0 - max (m.val t) 0) := by
      intro m
      unfold stkWeightInt
      have hh_add : (C.point yIdx + m).val (hIdx k Z) = m.val (hIdx k Z) := by
        change C.ray yIdx (hIdx k Z) + m.val (hIdx k Z) = _
        rw [hy_h, zero_add]
      rw [hh_add]
      have hpos_add : stkPosSum (C.point yIdx + m).val =
          stkPosSum m.val + (1 + max (m.val t - 1) 0 - max (m.val t) 0) := by
        unfold stkPosSum
        have hkv : ∀ j, (C.point yIdx + m).val (skIdx k Z j) =
            m.val (skIdx k Z j) + if j = j₀ then 1 else 0 := fun j => by
          change C.ray yIdx (skIdx k Z j) + m.val (skIdx k Z j) = _
          rw [hy_k]; ring
        have hzv : ∀ j i, svalAtZ (C.point yIdx + m).val j i =
            svalAtZ m.val j i - if (j, i) = (j₀, i₀) then 1 else 0 := fun j i => by
          rw [show (C.point yIdx + m).val = C.ray yIdx + m.val from rfl, svalAtZ_add, hy_z]
          split_ifs <;> ring
        have hterm : ∀ j : Fin (k + 1),
            ((C.point yIdx + m).val (skIdx k Z j) +
              ∑ i : Fin 4, max (svalAtZ (C.point yIdx + m).val j i) 0) =
            (m.val (skIdx k Z j) + ∑ i : Fin 4, max (svalAtZ m.val j i) 0) +
              if j = j₀ then (1 + max (m.val t - 1) 0 - max (m.val t) 0) else 0 := by
          intro j
          rw [hkv j]
          simp_rw [hzv]
          by_cases hj : j = j₀
          · subst hj
            rw [ite_eq_left rfl, ite_eq_left rfl]
            have hdiff : (∑ i : Fin 4, max (svalAtZ m.val j i - if (j, i) = (j, i₀) then 1 else 0) 0) -
                (∑ i : Fin 4, max (svalAtZ m.val j i) 0) =
                max (m.val t - 1) 0 - max (m.val t) 0 := by
              rw [← sum_sub_distrib]
              have h1 : ∀ i : Fin 4,
                  max (svalAtZ m.val j i - if (j, i) = (j, i₀) then 1 else 0) 0 - max (svalAtZ m.val j i) 0 =
                    if i = i₀ then max (m.val t - 1) 0 - max (m.val t) 0 else 0 := by
                intro i
                by_cases hi : i = i₀
                · subst hi
                  rw [ite_eq_left rfl, ite_eq_left rfl, svalAtZ_of_not_mem m.val hp₀Z]
                · have hp : (j, i) ≠ (j, i₀) := fun h => hi (Prod.mk.inj h).2
                  rw [ite_eq_right hp, sub_zero, sub_self, ite_eq_right hi]
              simp_rw [h1, sum_ite_eq']; simp
            omega
          · rw [ite_eq_right hj, ite_eq_right hj, add_zero, add_zero]
            congr 1
            refine sum_congr rfl fun i _ => ?_
            have hp : (j, i) ≠ (j₀, i₀) := fun h => hj (Prod.mk.inj h).1
            rw [ite_eq_right hp, sub_zero]
        simp_rw [hterm, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      rw [hpos_add]; ring
    have hm_nn : ∀ m : C.cone, 0 ≤ stkWeightInt m.val := fun m =>
      stkWeightInt_nonneg m.val m.property.1 m.property.2.1
    have hy_mul_pos : ∀ m : C.cone, 0 < m.val t →
        C.w (C.point yIdx + m) ≠ C.w (C.point yIdx) + C.w m := by
      intro m hmt
      have h1 := hy_w_calc m
      have h2 : 1 + max (m.val t - 1) 0 - max (m.val t) 0 = 0 := by omega
      rw [h2, add_zero] at h1
      change (stkWeightInt (C.point yIdx + m).val).toNat ≠ C.w (C.point yIdx) + C.w m
      rw [h1, C.w_point]
      change C.w m ≠ 1 + C.w m
      omega
    have hy_mul_nonpos : ∀ m : C.cone, m.val t ≤ 0 →
        C.w (C.point yIdx + m) = C.w (C.point yIdx) + C.w m := by
      intro m hmt
      have h1 := hy_w_calc m
      have h2 : 1 + max (m.val t - 1) 0 - max (m.val t) 0 = 1 := by omega
      rw [h2] at h1
      change (stkWeightInt (C.point yIdx + m).val).toNat = C.w (C.point yIdx) + C.w m
      rw [h1, Int.toNat_add (hm_nn m) (by norm_num), C.w_point]
      change C.w m + 1 = 1 + C.w m
      omega
    have hneg_split : ∀ m : C.cone, m.val t < 0 →
        ∃ (m₀ : C_face.cone) (b : ℕ), 1 ≤ b ∧ m = ins_face m₀ + b • C.point yIdx := by
      intro m hlt
      let b : ℕ := (-m.val t).toNat
      have hb_eq : (b : ℤ) = -m.val t := Int.toNat_of_nonneg (by omega)
      have hb1 : 1 ≤ b := by omega
      let m_sub : Istk k Z → ℤ := fun u => m.val u - (b : ℤ) * C.ray yIdx u
      have hmt0 : m_sub t = 0 := by dsimp [m_sub]; rw [hy_t]; omega
      have hmh : m_sub (hIdx k Z) = m.val (hIdx k Z) := by dsimp [m_sub]; rw [hy_h]; ring
      have hkv : ∀ j, m_sub (skIdx k Z j) = m.val (skIdx k Z j) - if j = j₀ then (b : ℤ) else 0 :=
        fun j => by dsimp only [m_sub]; rw [hy_k]; split_ifs <;> ring
      have hzv : ∀ j i, svalAtZ m_sub j i =
          if (j, i) = (j₀, i₀) then 0 else svalAtZ m.val j i := fun j i => by
        by_cases hji : (j, i) = (j₀, i₀)
        · rw [ite_eq_left hji]
          have hni : (j, i) ∉ Z := hji.symm ▸ hp₀Z
          rw [svalAtZ_of_not_mem _ hni, szIdx_eq_of_eq hji]
          exact hmt0
        · rw [ite_eq_right hji]
          by_cases hZ : (j, i) ∈ Z
          · rw [svalAtZ_of_mem _ hZ, svalAtZ_of_mem _ hZ]
          · rw [svalAtZ_of_not_mem _ hZ, svalAtZ_of_not_mem _ hZ]
            dsimp only [m_sub]
            have hray0 : C.ray yIdx (szIdx k Z (j, i) hZ) = 0 := by
              have h1 := hy_z j i
              rw [svalAtZ_of_not_mem _ hZ, ite_eq_right hji] at h1
              exact h1
            rw [hray0, mul_zero, sub_zero]
      have hlin_eq : stkLinSum m_sub = stkLinSum m.val := by
        unfold stkLinSum
        refine sum_congr rfl fun j _ => ?_
        rw [hkv j]; simp_rw [hzv]
        by_cases hj : j = j₀
        · subst hj
          rw [ite_eq_left rfl]
          have hsum_diff : (∑ i : Fin 4, if (j, i) = (j, i₀) then 0 else svalAtZ m.val j i) -
              (∑ i : Fin 4, svalAtZ m.val j i) = (b : ℤ) := by
            rw [← sum_sub_distrib]
            have hterm : ∀ i : Fin 4,
                (if (j, i) = (j, i₀) then 0 else svalAtZ m.val j i) - svalAtZ m.val j i =
                  if i = i₀ then (b : ℤ) else 0 := fun i => by
              by_cases hi : i = i₀
              · subst hi
                rw [ite_eq_left rfl, ite_eq_left rfl, zero_sub, svalAtZ_of_not_mem m.val hp₀Z]
                dsimp only [t] at hb_eq
                omega
              · have hp : (j, i) ≠ (j, i₀) := fun h => hi (Prod.mk.inj h).2
                rw [ite_eq_right hp, sub_self, ite_eq_right hi]
            simp_rw [hterm, sum_ite_eq']; simp
          omega
        · rw [ite_eq_right hj, sub_zero]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [ite_eq_right (fun h => hj (Prod.mk.inj h).1)]
      have hm_sub_mem : m_sub ∈ C.cone := by
        refine ⟨by rw [hmh]; exact m.property.1,
          by rw [hmh, hlin_eq]; exact m.property.2.1, fun q hq => ?_, fun j => ?_⟩
        · rw [hzv q.1 q.2]
          by_cases hqp : q = (j₀, i₀)
          · rw [ite_eq_left hqp]
          · rw [ite_eq_right hqp]; exact m.property.2.2.1 q hq
        · rw [hkv j]; simp_rw [hzv]
          have h2 := m.property.2.2.2 j
          by_cases hj : j = j₀
          · subst hj
            rw [ite_eq_left rfl]
            have hsum_diff : (∑ i : Fin 4, min (if (j, i) = (j, i₀) then 0 else svalAtZ m.val j i) 0) -
                (∑ i : Fin 4, min (svalAtZ m.val j i) 0) = (b : ℤ) := by
              rw [← sum_sub_distrib]
              have hterm : ∀ i : Fin 4,
                  min (if (j, i) = (j, i₀) then 0 else svalAtZ m.val j i) 0 - min (svalAtZ m.val j i) 0 =
                    if i = i₀ then (b : ℤ) else 0 := fun i => by
                by_cases hi : i = i₀
                · subst hi
                  rw [ite_eq_left rfl, ite_eq_left rfl, min_self, zero_sub,
                    svalAtZ_of_not_mem m.val hp₀Z]
                  dsimp only [t] at hlt hb_eq
                  omega
                · have hp : (j, i) ≠ (j, i₀) := fun h => hi (Prod.mk.inj h).2
                  rw [ite_eq_right hp, sub_self, ite_eq_right hi]
              simp_rw [hterm, sum_ite_eq']; simp
            omega
          · rw [ite_eq_right hj, sub_zero]
            have hsum_eq : (∑ i : Fin 4, min (if (j, i) = (j₀, i₀) then 0 else svalAtZ m.val j i) 0) =
                ∑ i : Fin 4, min (svalAtZ m.val j i) 0 :=
              sum_congr rfl fun i _ => by rw [ite_eq_right (fun h => hj (Prod.mk.inj h).1)]
            rw [hsum_eq]; exact h2
      obtain ⟨m₀, hm₀⟩ := (hface_mem ⟨m_sub, hm_sub_mem⟩).mp hmt0
      refine ⟨m₀, b, hb1, ?_⟩
      apply Subtype.ext; ext u
      change m.val u = (ins_face m₀).val u + (b : ℤ) * C.ray yIdx u
      rw [hm₀]
      change m.val u = (m.val u - (b : ℤ) * C.ray yIdx u) + (b : ℤ) * C.ray yIdx u
      ring
    have hderiv_pos : ∀ i : Istk k Z,
        C.deriv c i = grMap ins_pos hpos_w (C_pos.deriv c_pos' i) +
          ((C.ray yIdx i : k_f) * c yIdx) • grBasis k_f C (C.point yIdx) := by
      intro i
      simp only [SubCone.deriv, Fintype.sum_sum_type, map_add, map_sum, map_smul]
      have hrew1 : (∑ e : SstkPos k Z, ((C_pos.ray (.inl e) i : k_f) * c_pos' (.inl e)) •
            grMap ins_pos hpos_w (grBasis k_f C_pos (C_pos.point (.inl e)))) =
          ∑ e : SstkPos k Z, ((C.ray (.inl e) i : k_f) * c (.inl e)) •
            grBasis k_f C (C.point (.inl e)) :=
        sum_congr rfl fun e _ => by rw [grMap_basis]; rfl
      rw [hrew1, add_assoc]
      congr 1
      rw [← Equiv.sum_comp (eraseOptionEquiv hp₀).symm, Fintype.sum_option]
      have hswap : ∀ (a b : GrAlg k_f C), a + b = b + a := add_comm
      rw [hswap]
      refine congrArg₂ (· + ·) ?_ rfl
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [grMap_basis]; rfl
    have hY_pos_zero : ∀ m : C.cone, 0 < m.val t →
        grBasis k_f C (C.point yIdx) * grBasis k_f C m = 0 := fun m hm => by
      rw [grBasis_mul, ite_eq_right (hy_mul_pos m hm)]
    have hderiv_face : ∀ i : Istk k Z',
        grBasis k_f C (C.point yIdx) * C.deriv c (eI (some i)) =
          grBasis k_f C (C.point yIdx) * grMap ins_face hface_w (C_face.deriv c_face' i) +
          ((C.ray yIdx (eI (some i)) : k_f) * c yIdx) •
            (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx)) := by
      intro i
      simp only [SubCone.deriv, Fintype.sum_sum_type, map_add, map_sum, map_smul,
        mul_add, Finset.mul_sum, mul_smul_comm]
      have hleft : (∑ e : SstkPos k Z, ((C.ray (.inl e) (eI (some i)) : k_f) * c (.inl e)) •
            (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inl e)))) =
          ∑ e : SstkPos k Z', ((C_face.ray (.inl e) i : k_f) * c_face' (.inl e)) •
            (grBasis k_f C (C.point yIdx) * grMap ins_face hface_w (grBasis k_f C_face (C_face.point (.inl e)))) := by
        have hl := sum_subtype_eq_sum_dite
          (fun e : Fan.Pieces (Fin 5) (Fin 5) k => ∀ p ∈ Z, (Fstk k).ray e (some (p.1, p.2.succ)) = 0)
          (fun e : SstkPos k Z => ((C.ray (.inl e) (eI (some i)) : k_f) * c (.inl e)) •
            (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inl e))))
        have hr := sum_subtype_eq_sum_dite
          (fun e : Fan.Pieces (Fin 5) (Fin 5) k => ∀ p ∈ Z', (Fstk k).ray e (some (p.1, p.2.succ)) = 0)
          (fun e : SstkPos k Z' => ((C_face.ray (.inl e) i : k_f) * c_face' (.inl e)) •
            (grBasis k_f C (C.point yIdx) * grMap ins_face hface_w (grBasis k_f C_face (C_face.point (.inl e)))))
        rw [hl, hr]
        refine sum_congr rfl fun e _ => ?_
        by_cases heZ : ∀ p ∈ Z, (Fstk k).ray e (some (p.1, p.2.succ)) = 0
        · by_cases heZ' : ∀ p ∈ Z', (Fstk k).ray e (some (p.1, p.2.succ)) = 0
          · rw [dite_eq_left heZ, dite_eq_left heZ', grMap_basis]
            have hpt : C.point (.inl ⟨e, heZ⟩) = ins_face (C_face.point (.inl ⟨e, heZ'⟩)) := by
              apply Subtype.ext; ext v
              change (Fstk k).ray e v.val = extF (fun u : Istk k Z' => (Fstk k).ray e u.val) v
              unfold extF
              split_ifs with hv
              · subst hv; exact heZ' (j₀, i₀) (mem_insert_self _ Z)
              · rfl
            rw [hpt]; rfl
          · rw [dite_eq_left heZ, dite_eq_right heZ']
            have he0 : (Fstk k).ray e (some (j₀, i₀.succ)) ≠ 0 := fun h0 =>
              heZ' fun p hp => by
                rcases mem_insert.mp hp with rfl | hpZ
                · exact h0
                · exact heZ p hpZ
            have hnn := Fstk_ray_nonneg k e (some (j₀, i₀.succ))
            have hgt : 0 < (C.point (.inl ⟨e, heZ⟩)).val t := by
              change 0 < (Fstk k).ray e (some (j₀, i₀.succ))
              omega
            rw [hY_pos_zero _ hgt, smul_zero]
        · have hnotZ' : ¬ ∀ p ∈ Z', (Fstk k).ray e (some (p.1, p.2.succ)) = 0 :=
            fun h => heZ fun p hp => h p (mem_insert_of_mem hp)
          rw [dite_eq_right heZ, dite_eq_right hnotZ']
      have hright : (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ E },
            ((C.ray (.inr p) (eI (some i)) : k_f) * c (.inr p)) •
              (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inr p)))) =
          (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ E' },
            ((C_face.ray (.inr p) i : k_f) * c_face' (.inr p)) •
              (grBasis k_f C (C.point yIdx) * grMap ins_face hface_w (grBasis k_f C_face (C_face.point (.inr p))))) +
          ((C.ray yIdx (eI (some i)) : k_f) * c yIdx) •
            (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx)) := by
        rw [← Equiv.sum_comp (eraseOptionEquiv hp₀).symm, Fintype.sum_option]
        have hswap : ∀ (a b : GrAlg k_f C), a + b = b + a := add_comm
        rw [hswap]
        refine congrArg₂ (· + ·) ?_ rfl
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [grMap_basis]
        have hpt : C.point (.inr ((eraseOptionEquiv hp₀).symm (some p))) =
            ins_face (C_face.point (.inr p)) := by
          apply Subtype.ext; ext v
          have hne_p : p.val ≠ (j₀, i₀) := (mem_erase.mp p.property).1
          change stkRay k E Z hEZ (.inr ⟨p.val, mem_of_mem_erase p.property⟩) v =
            extF (stkRay k E' Z' hE'Z' (.inr p)) v
          unfold extF
          split_ifs with hv
          · subst hv
            simp only [stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply, t,
              ite_eq_right (szIdx_ne_skIdx (j₀, i₀) hp₀Z p.val.1),
              ite_eq_right (fun h => hne_p (szIdx_inj h).symm), sub_self]
          · simp only [stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply]
            congr 1
            · by_cases h : v.val = some (p.val.1, 0)
              · rw [ite_eq_left (Subtype.ext h), ite_eq_left (Subtype.ext h)]
              · rw [ite_eq_right (fun he => h (congrArg Subtype.val he)),
                  ite_eq_right (fun he => h (congrArg Subtype.val he))]
            · by_cases h : v.val = some (p.val.1, p.val.2.succ)
              · rw [ite_eq_left (Subtype.ext h), ite_eq_left (Subtype.ext h)]
              · rw [ite_eq_right (fun he => h (congrArg Subtype.val he)),
                  ite_eq_right (fun he => h (congrArg Subtype.val he))]
        have hray : C.ray (.inr ((eraseOptionEquiv hp₀).symm (some p))) (eI (some i)) =
            C_face.ray (.inr p) i := by
          have h1 := congrFun (congrArg Subtype.val hpt) (eI (some i))
          have hne_t : eI (some i) ≠ t := fun h =>
            i.property (j₀, i₀) (mem_insert_self _ Z) (congrArg Subtype.val h)
          change _ = extF (C_face.ray (.inr p)) (eI (some i)) at h1
          unfold extF at h1
          simp only [hne_t, dite_false] at h1
          exact h1
        rw [hray, hpt]; rfl
      rw [hleft, hright, add_assoc]
    have hderiv_t :
        grBasis k_f C (C.point yIdx) * C.deriv c t =
          (-c yIdx) • (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx)) := by
      simp only [SubCone.deriv, Fintype.sum_sum_type, mul_add, Finset.mul_sum, mul_smul_comm]
      have hleft0 : (∑ e : SstkPos k Z, ((C.ray (.inl e) t : k_f) * c (.inl e)) •
          (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inl e)))) = 0 := by
        refine sum_eq_zero fun e _ => ?_
        by_cases he0 : (Fstk k).ray e.val (some (j₀, i₀.succ)) = 0
        · have h0 : C.ray (.inl e) t = 0 := he0
          rw [h0, Int.cast_zero, zero_mul, zero_smul]
        · have hnn := Fstk_ray_nonneg k e.val (some (j₀, i₀.succ))
          have hgt : 0 < (C.point (.inl e)).val t := by
            change 0 < (Fstk k).ray e.val (some (j₀, i₀.succ)); omega
          rw [hY_pos_zero _ hgt, smul_zero]
      have hright0 : (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ E },
            ((C.ray (.inr p) t : k_f) * c (.inr p)) •
              (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inr p)))) =
          (-c yIdx) • (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx)) := by
        have hterm : ∀ p : { p : Fin (k + 1) × Fin 4 // p ∈ E },
            ((C.ray (.inr p) t : k_f) * c (.inr p)) •
              (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point (.inr p))) =
            if p = ⟨(j₀, i₀), hp₀⟩ then
              (-c yIdx) • (grBasis k_f C (C.point yIdx) * grBasis k_f C (C.point yIdx))
            else 0 := by
          intro p
          by_cases hp : p = ⟨(j₀, i₀), hp₀⟩
          · subst hp
            rw [ite_eq_left rfl]
            change ((C.ray yIdx t : k_f) * c yIdx) • _ = _
            rw [hy_t]; simp; rfl
          · rw [ite_eq_right hp]
            have hne : p.val ≠ (j₀, i₀) := fun h => hp (Subtype.ext h)
            have h0 : C.ray (.inr p) t = 0 := by
              simp only [C, SCstkPartial, stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply, t,
                ite_eq_right (szIdx_ne_skIdx (j₀, i₀) hp₀Z p.val.1),
                ite_eq_right (fun h => hne (szIdx_inj h).symm), sub_self]
            rw [h0, Int.cast_zero, zero_mul, zero_smul]
        simp_rw [hterm, sum_ite_eq', mem_univ, ite_true]
      rw [hleft0, zero_add, hright0]
    have hfree_new := free_adjoin_Y C C_pos C_face t eI rfl yIdx c c_pos' c_face'
      (hcn (j₀, i₀)) ins_pos hpos_inj hpos_w hpos_mem ins_face hface_inj hface_w hface_mem
      hy_t hy_mul_pos hy_mul_nonpos hneg_split hderiv_pos hderiv_face hderiv_t r₁ r₂ hf₁ hf₂
    exact ⟨B₁ ⊕ B₂, inferInstance, _, hfree_new⟩

end StackedSubCones

end F3bgcFourCorner
