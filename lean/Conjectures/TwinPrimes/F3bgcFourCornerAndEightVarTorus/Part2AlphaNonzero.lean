import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.SubConeOps
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.GradedAdjoin
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.SimplexCones
import Conjectures.TwinPrimes.F3bgcFourCornerAndEightVarTorus.StackedCones

/-
Part 2 (nonzero alpha case) of F3bgcFourCornerAndEightVarTorus:
Constructs the single-copy cone SC1 (basis size 16), the k+1 copy spread cone
SCsprFull k, the stacked coupled cone SCstkFull k, and the face projection
stkSubFace k, then applies PhasePath.linked_bound to prove the square-root
bound <= 16 * (3^d)^(5/2) for every nonzero alpha and nonzero c_0..c_3.
-/

noncomputable section

namespace F3bgcFourCorner

open Finset Module
open scoped Classical BigOperators
open Dwork TgfqtShortProof TgfqtShortProof.HilbertStep TgfqtShortProof.Toric

section NonzeroCones

abbrev SCsprFull (k : ℕ) : SubCone (Ispr k ∅) (Sspr k univ ∅) :=
  SCsprPartial k univ ∅ (Finset.disjoint_empty_right univ)

def eRay (k : ℕ) : Sspr k univ ∅ ⊕ Fan.Links (Fin 5) (Fin 5) k ≃ Sstk k univ ∅ where
  toFun e := match e with
    | .inl (.inl u) => .inl ⟨.inl u.val, fun _ h => absurd h (notMem_empty _)⟩
    | .inl (.inr p) => .inr p
    | .inr l => .inl ⟨.inr l, fun _ h => absurd h (notMem_empty _)⟩
  invFun e := match e with
    | .inl ⟨.inl w, _⟩ => .inl (.inl ⟨w, fun _ h => absurd h (notMem_empty _)⟩)
    | .inl ⟨.inr l, _⟩ => .inr l
    | .inr p => .inl (.inr p)
  left_inv e := by
    rcases e with (⟨w, hw⟩ | p) | l <;> rfl
  right_inv e := by
    rcases e with ⟨w | l, hw⟩ | p <;> rfl

def SCstkFull (k : ℕ) :
    SubCone (Istk k ∅) (Sspr k univ ∅ ⊕ Fan.Links (Fin 5) (Fin 5) k) where
  cone := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).cone
  w := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).w
  w_zero := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).w_zero
  w_add := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).w_add
  w_nsmul := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).w_nsmul
  w_eq_zero := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).w_eq_zero
  ray e := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).ray (eRay k e)
  ray_mem e := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).ray_mem (eRay k e)
  w_ray e := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).w_ray (eRay k e)
  sublevel := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).sublevel
  sat := (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).sat

def padSpr (k : ℕ) (m : Ispr k ∅ → ℤ) (u : Istk k ∅) : ℤ :=
  match u.val with
  | none => 0
  | some w => m ⟨w, fun _ h => absurd h (notMem_empty _)⟩

lemma padSpr_h (k : ℕ) (m : Ispr k ∅ → ℤ) : padSpr k m (hIdx k ∅) = 0 := rfl

lemma padSpr_k (k : ℕ) (m : Ispr k ∅ → ℤ) (j : Fin (k + 1)) :
    padSpr k m (skIdx k ∅ j) = m (kIdx k ∅ j) := rfl

lemma padSpr_val (k : ℕ) (m : Ispr k ∅ → ℤ) (j : Fin (k + 1)) (i : Fin 4) :
    svalAtZ (Z := ∅) (padSpr k m) j i = valAtZ (Z := ∅) m j i := by
  rw [svalAtZ_of_not_mem _ (notMem_empty _), valAtZ_of_not_mem _ (notMem_empty _)]
  rfl

def stkSubFace (k : ℕ) : SubFace (SCsprFull k) (SCstkFull k) where
  ins :=
    { toFun := fun m => ⟨padSpr k m.val, by
        refine ⟨le_refl 0, ?_, fun p hp => absurd (mem_univ p) hp, fun j => ?_⟩
        · rw [padSpr_h, mul_zero]
          unfold stkLinSum
          refine sum_nonneg fun j _ => ?_
          rw [padSpr_k]
          simp_rw [padSpr_val]
          have h1 := m.property.2 j
          have h2 : ∑ i : Fin 4, min (valAtZ (Z := ∅) m.val j i) 0 ≤
              ∑ i : Fin 4, valAtZ (Z := ∅) m.val j i :=
            sum_le_sum fun i _ => min_le_left _ _
          omega
        · rw [padSpr_k]
          simp_rw [padSpr_val]
          exact m.property.2 j⟩
      map_zero' := by
        apply Subtype.ext; ext ⟨u, hu⟩
        cases u <;> rfl
      map_add' := fun a b => by
        apply Subtype.ext; ext ⟨u, hu⟩
        cases u <;> simp [padSpr] }
  inj := fun a b h => by
    apply Subtype.ext; ext u
    have hu := congrFun (congrArg Subtype.val h) ⟨some u.val, fun _ hm => absurd hm (notMem_empty _)⟩
    exact hu
  level := fun m => by
    change (stkWeightInt (padSpr k m.val)).toNat = (sprWeightInt m.val).toNat
    have hsum : stkWeightInt (padSpr k m.val) = sprWeightInt m.val := by
      unfold stkWeightInt stkPosSum sprWeightInt
      rw [padSpr_h, sub_zero]
      refine sum_congr rfl fun j _ => ?_
      rw [padSpr_k]
      simp_rw [padSpr_val]
    rw [hsum]
  enter := fun e => by
    apply Subtype.ext; ext ⟨u, hu⟩
    cases e with
    | inl v =>
      change (Fstk k).ray (.inl v.val) u = padSpr k (Pi.single v 1) ⟨u, hu⟩
      rw [Fstk_ray_inl]
      cases u with
      | none => simp [padSpr]
      | some w =>
        simp only [padSpr, Pi.single_apply, Option.some.injEq]
        by_cases h : w = v.val
        · subst h
          have he : (⟨v.val, fun _ hm => absurd hm (notMem_empty _)⟩ : Ispr k ∅) = v := Subtype.ext rfl
          simp [he]
        · have hne : (⟨w, fun _ hm => absurd hm (notMem_empty _)⟩ : Ispr k ∅) ≠ v :=
            fun he => h (congrArg Subtype.val he)
          simp [h, hne]
    | inr p =>
      change stkRay k univ ∅ (Finset.disjoint_empty_right univ) (.inr p) ⟨u, hu⟩ =
        padSpr k (sprRay k univ ∅ (Finset.disjoint_empty_right univ) (.inr p)) ⟨u, hu⟩
      cases u with
      | none =>
        simp only [padSpr, stkRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply]
        have h1 : (⟨none, hu⟩ : Istk k ∅) ≠ skIdx k ∅ p.val.1 := hIdx_ne_skIdx p.val.1
        have h2 : (⟨none, hu⟩ : Istk k ∅) ≠ szIdx k ∅ p.val (notMem_empty _) :=
          hIdx_ne_szIdx p.val (notMem_empty _)
        rw [ite_eq_right h1, ite_eq_right h2, sub_self]
      | some w =>
        simp only [padSpr, stkRay, sprRay, Sum.elim_inr, Pi.sub_apply, Pi.single_apply]
        congr 1
        · by_cases h : w = (p.val.1, 0)
          · have h1 : (⟨some w, hu⟩ : Istk k ∅) = skIdx k ∅ p.val.1 := Subtype.ext (congrArg some h)
            have h2 : (⟨w, fun _ hm => absurd hm (notMem_empty _)⟩ : Ispr k ∅) = kIdx k ∅ p.val.1 :=
              Subtype.ext h
            rw [ite_eq_left h1, ite_eq_left h2]
          · have h1 : (⟨some w, hu⟩ : Istk k ∅) ≠ skIdx k ∅ p.val.1 :=
              fun he => h (Option.some.inj (congrArg Subtype.val he))
            have h2 : (⟨w, fun _ hm => absurd hm (notMem_empty _)⟩ : Ispr k ∅) ≠ kIdx k ∅ p.val.1 :=
              fun he => h (congrArg Subtype.val he)
            rw [ite_eq_right h1, ite_eq_right h2]
        · by_cases h : w = (p.val.1, p.val.2.succ)
          · have h1 : (⟨some w, hu⟩ : Istk k ∅) = szIdx k ∅ p.val (notMem_empty _) :=
              Subtype.ext (congrArg some h)
            have h2 : (⟨w, fun _ hm => absurd hm (notMem_empty _)⟩ : Ispr k ∅) =
                zIdx k ∅ p.val (notMem_empty _) := Subtype.ext h
            rw [ite_eq_left h1, ite_eq_left h2]
          · have h1 : (⟨some w, hu⟩ : Istk k ∅) ≠ szIdx k ∅ p.val (notMem_empty _) :=
              fun he => h (Option.some.inj (congrArg Subtype.val he))
            have h2 : (⟨w, fun _ hm => absurd hm (notMem_empty _)⟩ : Ispr k ∅) ≠
                zIdx k ∅ p.val (notMem_empty _) := fun he => h (congrArg Subtype.val he)
            rw [ite_eq_right h1, ite_eq_right h2]
  edge :=
    { toFun := fun m => (m.val (hIdx k ∅)).toNat
      map_zero' := rfl
      map_add' := fun a b => Int.toNat_add a.property.1 b.property.1 }
  low := fun x => by
    constructor
    · intro h0
      have hh0 : x.val (hIdx k ∅) = 0 := by
        have h1 := x.property.1
        have h2 := Int.toNat_of_nonneg h1
        change (x.val (hIdx k ∅)).toNat = 0 at h0
        omega
      let m : Ispr k ∅ → ℤ := fun u => x.val ⟨some u.val, fun _ hm => absurd hm (notMem_empty _)⟩
      have hm_eq : padSpr k m = x.val := by
        ext ⟨u, hu⟩
        cases u with
        | none => exact hh0.symm
        | some w => rfl
      have hm_mem : m ∈ (SCsprFull k).cone := by
        refine ⟨fun p hp => absurd (mem_univ p) hp, fun j => ?_⟩
        have h1 := x.property.2.2.2 j
        rw [← hm_eq, padSpr_k] at h1
        simp_rw [padSpr_val] at h1
        exact h1
      exact ⟨⟨m, hm_mem⟩, Subtype.ext hm_eq⟩
    · rintro ⟨m, rfl⟩
      rfl
  high := fun l => by
    change 0 < ((Fstk k).ray (.inr l) none).toNat
    cases l with
    | inl p =>
      rcases p with ⟨j, v⟩
      rw [Fstk_ray_sq]; simp
    | inr p =>
      rcases p with ⟨j, v⟩
      rw [Fstk_ray_cross]; simp
  axis := fun ⟨u, hu⟩ => by
    cases u with
    | none => exact Or.inl fun _ => rfl
    | some w => exact Or.inr ⟨⟨w, fun _ hm => absurd hm (notMem_empty _)⟩, fun _ => rfl⟩

end NonzeroCones

section TorusEvaluations

lemma torChar_pi_single {I : Type} [Fintype I] [DecidableEq I] {p d s : ℕ} [Fact p.Prime]
    (x : Tor I p d s) (u : I) :
    torChar x (Pi.single u (1 : ℤ)) = (x u : Ext p d s).val := by
  have heq : (Pi.single u (1 : ℤ) : I → ℤ) = singleZ u := by
    ext v
    simp only [Pi.single_apply, singleZ]
    split_ifs <;> rfl
  rw [heq]
  exact torChar_single x u

lemma torChar_pi_sub {I : Type} [Fintype I] [DecidableEq I] {p d s : ℕ} [Fact p.Prime]
    (x : Tor I p d s) (u v : I) :
    torChar x (Pi.single u (1 : ℤ) - Pi.single v (1 : ℤ)) =
      (x u : Ext p d s).val * ((x v : Ext p d s).val)⁻¹ := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
    torChar_pi_single, torChar_pi_single]

def eval1 {d s : ℕ} (α : Ext 3 d s) (c : Fin 4 → Ext 3 d s)
    (t : Tor (Fin 5) 3 d s) : Ext 3 d s :=
  α * (t 0 : Ext 3 d s) +
    ∑ i : Fin 4, ((t i.succ : Ext 3 d s) + c i * (t 0 : Ext 3 d s) * (t i.succ : Ext 3 d s)⁻¹)

def torSprEquiv (k d s : ℕ) :
    (Fin (k + 1) → Tor (Fin 5) 3 d s) ≃ Tor (Ispr k ∅) 3 d s where
  toFun z u := z u.val.1 u.val.2
  invFun x j v := x ⟨(j, v), fun _ h => absurd h (notMem_empty _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def torStkEquiv (k d s : ℕ) :
    ((Ext 3 d s)ˣ × (Fin (k + 1) → Tor (Fin 5) 3 d s)) ≃ Tor (Istk k ∅) 3 d s where
  toFun p u := match u.val with
    | none => p.1
    | some w => p.2 w.1 w.2
  invFun x := (x (hIdx k ∅), fun j v => x ⟨some (j, v), fun _ h => absurd h (notMem_empty _)⟩)
  left_inv _ := rfl
  right_inv x := by
    funext ⟨u, hu⟩
    cases u <;> rfl

lemma eval_spr_sum {k d s : ℕ} (α : Ext 3 d s) (c : Fin 4 → Ext 3 d s)
    (z : Fin (k + 1) → Tor (Fin 5) 3 d s) :
    let b_simp : Fin 5 → Bar 3 := Fin.cases α.val (fun _ => 1)
    let b_spr : Sspr k univ ∅ → Bar 3 := Sum.elim (fun u => b_simp u.val.2) (fun p => (c p.val.2).val)
    (∑ e : Sspr k univ ∅, b_spr e * torChar (torSprEquiv k d s z) ((SCsprFull k).ray e)) =
      (∑ j : Fin (k + 1), eval1 α c (z j)).val := by
  intro b_simp b_spr
  rw [Fintype.sum_sum_type]
  let eU : Fin (k + 1) × Fin 5 ≃ Ispr k ∅ :=
    { toFun := fun w => ⟨w, fun _ h => absurd h (notMem_empty _)⟩
      invFun := fun u => u.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eP : Fin (k + 1) × Fin 4 ≃ { p : Fin (k + 1) × Fin 4 // p ∈ (univ : Finset _) } :=
    { toFun := fun p => ⟨p, mem_univ p⟩
      invFun := fun p => p.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : (∑ u : Ispr k ∅, b_spr (.inl u) * torChar (torSprEquiv k d s z) ((SCsprFull k).ray (.inl u))) =
      ∑ j : Fin (k + 1), (α.val * (z j 0 : Ext 3 d s).val +
        ∑ i : Fin 4, (z j i.succ : Ext 3 d s).val) := by
    rw [← Equiv.sum_comp eU, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_succ (n := 4)]
    congr 1
    · change b_simp 0 * torChar (torSprEquiv k d s z) (Pi.single (eU (j, 0)) 1) = _
      rw [torChar_pi_single]
      rfl
    · refine sum_congr rfl fun i _ => ?_
      change b_simp i.succ * torChar (torSprEquiv k d s z) (Pi.single (eU (j, i.succ)) 1) = _
      rw [torChar_pi_single]
      simp [b_simp, torSprEquiv, eU]
  have h2 : (∑ p : { p : Fin (k + 1) × Fin 4 // p ∈ (univ : Finset _) },
        b_spr (.inr p) * torChar (torSprEquiv k d s z) ((SCsprFull k).ray (.inr p))) =
      ∑ j : Fin (k + 1), ∑ i : Fin 4,
        (c i).val * (z j 0 : Ext 3 d s).val * ((z j i.succ : Ext 3 d s).val)⁻¹ := by
    rw [← Equiv.sum_comp eP, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    change (c i).val * torChar (torSprEquiv k d s z)
      (Pi.single (kIdx k ∅ j) 1 - Pi.single (zIdx k ∅ (j, i) (notMem_empty _)) 1) = _
    rw [torChar_pi_sub]
    change (c i).val * ((z j 0 : Ext 3 d s).val * ((z j i.succ : Ext 3 d s).val)⁻¹) = _
    ring
  rw [h1, h2, ← sum_add_distrib]
  change _ = (FqSubfield 3 d s).subtype (∑ j : Fin (k + 1), eval1 α c (z j))
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  unfold eval1
  rw [map_add, map_mul, map_sum, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_add, map_mul, map_mul, map_inv₀]; rfl

lemma eval_stk_sum {k d s : ℕ} (α : Ext 3 d s) (c : Fin 4 → Ext 3 d s)
    (c_sq : Fan.Copies (Fin 5) k → Ext 3 d s)
    (h : (Ext 3 d s)ˣ) (z : Fin (k + 1) → Tor (Fin 5) 3 d s) :
    let b_simp : Fin 5 → Bar 3 := Fin.cases α.val (fun _ => 1)
    let b_stk : Sspr k univ ∅ ⊕ Fan.Links (Fin 5) (Fin 5) k → Bar 3 :=
      Sum.elim (Sum.elim (fun u => b_simp u.val.2) (fun p => (c p.val.2).val))
        (fun l => Fan.paint k (Fin 5) b_simp (fun q => (c_sq q).val) (.inr l))
    let D : Fin (k + 1) → Tor (Fin 5) 3 d s → Ext 3 d s :=
      fun j t => ∑ v : Fin 5, c_sq (j, v) * (t v : Ext 3 d s) ^ 2
    (∑ e, b_stk e * torChar (torStkEquiv k d s (h, z)) ((SCstkFull k).ray e)) =
      (PhasePath.combined (fun _ => eval1 α c) D
        (fun t v => (t v : Ext 3 d s)) z (h : Ext 3 d s)).val := by
  intro b_simp b_stk D
  rw [Fintype.sum_sum_type]
  have hleft : (∑ e : Sspr k univ ∅,
        b_stk (.inl e) * torChar (torStkEquiv k d s (h, z)) ((SCstkFull k).ray (.inl e))) =
      (∑ j : Fin (k + 1), eval1 α c (z j)).val := by
    rw [← eval_spr_sum α c z]
    refine sum_congr rfl fun e _ => ?_
    congr 1
    have hpt := (stkSubFace k).enter e
    have hray : (SCstkFull k).ray (.inl e) = padSpr k ((SCsprFull k).ray e) :=
      congrArg Subtype.val hpt
    rw [hray]
    change (FqSubfield 3 d s).subtype (∏ u : Istk k ∅, (torStkEquiv k d s (h, z) u : Ext 3 d s) ^
        padSpr k ((SCsprFull k).ray e) u) =
      (FqSubfield 3 d s).subtype (∏ u : Ispr k ∅, (torSprEquiv k d s z u : Ext 3 d s) ^
        (SCsprFull k).ray e u)
    congr 1
    let eOpt : Option (Ispr k ∅) ≃ Istk k ∅ :=
      { toFun := fun o => match o with
          | none => hIdx k ∅
          | some u => ⟨some u.val, fun _ hm => absurd hm (notMem_empty _)⟩
        invFun := fun u => match u.val with
          | none => none
          | some w => some ⟨w, fun _ hm => absurd hm (notMem_empty _)⟩
        left_inv := fun o => by cases o <;> rfl
        right_inv := fun ⟨u, hu⟩ => by cases u <;> rfl }
    rw [← Equiv.prod_comp eOpt, Fintype.prod_option]
    have h0 : (torStkEquiv k d s (h, z) (eOpt none) : Ext 3 d s) ^
        padSpr k ((SCsprFull k).ray e) (eOpt none) = 1 := by
      change (h : Ext 3 d s) ^ (0 : ℤ) = 1
      exact zpow_zero _
    rw [h0, one_mul]
    rfl
  have hright : (∑ l : Fan.Links (Fin 5) (Fin 5) k,
        b_stk (.inr l) * torChar (torStkEquiv k d s (h, z)) ((SCstkFull k).ray (.inr l))) =
      (h : Ext 3 d s).val * ((∑ j : Fin (k + 1), D j (z j)).val +
        (PhasePath.chain (fun t v => (t v : Ext 3 d s)) z).val) := by
    rw [Fintype.sum_sum_type]
    have hsq : (∑ q : Fin (k + 1) × Fin 5,
          b_stk (.inr (.inl q)) * torChar (torStkEquiv k d s (h, z)) ((SCstkFull k).ray (.inr (.inl q)))) =
        (h : Ext 3 d s).val * (∑ j : Fin (k + 1), D j (z j)).val := by
      rw [Fintype.sum_prod_type]
      change _ = (h : Ext 3 d s).val * (FqSubfield 3 d s).subtype (∑ j : Fin (k + 1), D j (z j))
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      change _ = (h : Ext 3 d s).val * (FqSubfield 3 d s).subtype (∑ v : Fin 5, c_sq (j, v) * (z j v : Ext 3 d s) ^ 2)
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have hray : (SCstkFull k).ray (.inr (.inl (j, v))) =
          Pi.single (hIdx k ∅) (1 : ℤ) +
          Pi.single (⟨some (j, v), fun _ hm => absurd hm (notMem_empty _)⟩ : Istk k ∅) 1 +
          Pi.single (⟨some (j, v), fun _ hm => absurd hm (notMem_empty _)⟩ : Istk k ∅) 1 := by
        ext ⟨u, hu⟩
        change (Fstk k).ray (.inr (.inl (j, v))) u = _
        rw [Fstk_ray_sq]
        simp only [Pi.add_apply, Pi.single_apply]
        cases u with
        | none =>
          have h1 : (⟨none, hu⟩ : Istk k ∅) = hIdx k ∅ := rfl
          have h2 : hIdx k ∅ ≠ ⟨some (j, v), fun _ hm => absurd hm (notMem_empty _)⟩ :=
            fun he => by have := congrArg Subtype.val he; cases this
          simp [h1, h2]
        | some w =>
          have h1 : (⟨some w, hu⟩ : Istk k ∅) ≠ hIdx k ∅ :=
            fun he => by have := congrArg Subtype.val he; cases this
          by_cases hw : w = (j, v)
          · subst hw
            simp [h1]
          · have h2 : (⟨some w, hu⟩ : Istk k ∅) ≠ ⟨some (j, v), fun _ hm => absurd hm (notMem_empty _)⟩ :=
              fun he => hw (Option.some.inj (congrArg Subtype.val he))
            simp [h1, h2, hw]
      rw [hray, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        torChar_pi_single, torChar_pi_single]
      rw [map_mul, map_pow]
      change (c_sq (j, v)).val * ((h : Ext 3 d s).val * (z j v : Ext 3 d s).val * (z j v : Ext 3 d s).val) =
        (h : Ext 3 d s).val * ((c_sq (j, v)).val * (z j v : Ext 3 d s).val ^ 2)
      ring
    have hcross : (∑ q : Fin k × Fin 5,
          b_stk (.inr (.inr q)) * torChar (torStkEquiv k d s (h, z)) ((SCstkFull k).ray (.inr (.inr q)))) =
        (h : Ext 3 d s).val * (PhasePath.chain (fun t v => (t v : Ext 3 d s)) z).val := by
      rw [Fintype.sum_prod_type]
      change _ = (h : Ext 3 d s).val * (FqSubfield 3 d s).subtype
        (∑ j : Fin k, ∑ v : Fin 5, (z j.castSucc v : Ext 3 d s) * (z j.succ v : Ext 3 d s))
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      have hray : (SCstkFull k).ray (.inr (.inr (j, v))) =
          Pi.single (hIdx k ∅) (1 : ℤ) +
          Pi.single (⟨some (j.castSucc, v), fun _ hm => absurd hm (notMem_empty _)⟩ : Istk k ∅) 1 +
          Pi.single (⟨some (j.succ, v), fun _ hm => absurd hm (notMem_empty _)⟩ : Istk k ∅) 1 := by
        ext ⟨u, hu⟩
        change (Fstk k).ray (.inr (.inr (j, v))) u = _
        rw [Fstk_ray_cross]
        simp only [Pi.add_apply, Pi.single_apply]
        cases u with
        | none =>
          have h1 : (⟨none, hu⟩ : Istk k ∅) = hIdx k ∅ := rfl
          have h2 : hIdx k ∅ ≠ ⟨some (j.castSucc, v), fun _ hm => absurd hm (notMem_empty _)⟩ :=
            fun he => by have := congrArg Subtype.val he; cases this
          have h3 : hIdx k ∅ ≠ ⟨some (j.succ, v), fun _ hm => absurd hm (notMem_empty _)⟩ :=
            fun he => by have := congrArg Subtype.val he; cases this
          simp [h1, h2, h3]
        | some w =>
          have h1 : (⟨some w, hu⟩ : Istk k ∅) ≠ hIdx k ∅ :=
            fun he => by have := congrArg Subtype.val he; cases this
          simp only [h1, ite_false, reduceCtorEq, zero_add]
          congr 1
          · by_cases hw : w = (j.castSucc, v)
            · subst hw
              simp
            · have h2 : (⟨some w, hu⟩ : Istk k ∅) ≠ ⟨some (j.castSucc, v), fun _ hm => absurd hm (notMem_empty _)⟩ :=
                fun he => hw (Option.some.inj (congrArg Subtype.val he))
              simp [hw, h2]
          · by_cases hw : w = (j.succ, v)
            · subst hw
              simp
            · have h2 : (⟨some w, hu⟩ : Istk k ∅) ≠ ⟨some (j.succ, v), fun _ hm => absurd hm (notMem_empty _)⟩ :=
                fun he => hw (Option.some.inj (congrArg Subtype.val he))
              simp [hw, h2]
      rw [hray, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        torChar_pi_single, torChar_pi_single, torChar_pi_single]
      have hb1 : b_stk (.inr (.inr (j, v))) = 1 := rfl
      rw [hb1, one_mul, map_mul]
      change (h : Ext 3 d s).val * (z j.castSucc v : Ext 3 d s).val * (z j.succ v : Ext 3 d s).val =
        (h : Ext 3 d s).val * ((z j.castSucc v : Ext 3 d s).val * (z j.succ v : Ext 3 d s).val)
      ring
    rw [hsq, hcross, mul_add]
  rw [hleft, hright]
  rfl

end TorusEvaluations

section AlphaNonzeroBound

lemma card_ispr_empty (k : ℕ) : Fintype.card (Ispr k ∅) = (k + 1) * 5 := by
  let e : Fin (k + 1) × Fin 5 ≃ Ispr k ∅ :=
    { toFun := fun w => ⟨w, fun _ h => absurd h (notMem_empty _)⟩
      invFun := fun u => u.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

lemma lift_ext {d m s : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hs : 1 ≤ s) (x : Ext 3 d 1) :
    x.val ∈ FqSubfield 3 (d * m) s := by
  rw [mem_fqSubfield_of_pos (Nat.mul_pos hd hm) hs]
  have hx := (mem_fqSubfield_of_pos hd (le_refl 1)).mp x.property
  rw [Nat.mul_one] at hx
  have hpow : ∀ n : ℕ, x.val ^ (3 ^ (d * n)) = x.val := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  rw [mul_assoc]
  exact hpow (m * s)

private lemma sum_equiv_any {α β M : Type*} [AddCommMonoid M]
    {hα : Fintype α} {hβ : Fintype β} (e : α ≃ β) (f : α → M) (g : β → M)
    (h : ∀ x, f x = g (e x)) :
    @Finset.sum α M _ (@Finset.univ α hα) f = @Finset.sum β M _ (@Finset.univ β hβ) g :=
  @Fintype.sum_equiv α β M hα hβ _ e f g h

theorem alpha_nonzero_torus_bound {d : ℕ} (hd : 1 ≤ d) (ι : ℂ_[3] ≃+* ℂ)
    (α : Ext 3 d 1) (hα : α ≠ 0)
    (c : Fin 4 → Ext 3 d 1) (hcnz : ∀ i, c i ≠ 0) :
    ‖∑ x : Tor (Fin 5) 3 d 1,
      ι (phaseChar 3 d 1 (eval1 α c x))‖ ≤
      16 * Real.sqrt ((3 ^ d : ℕ) : ℝ) ^ 5 := by
  let b_simp : Fin 5 → Bar 3 := Fin.cases α.val (fun _ => 1)
  have hb_simp_nz : ∀ v : Fin 5, b_simp v ≠ 0 := by
    intro v
    cases v using Fin.cases with
    | zero => exact fun h => hα (Subtype.ext h)
    | succ i => exact one_ne_zero
  have hc_nz : ∀ i : Fin 4, (c i).val ≠ 0 := fun i h => hcnz i (Subtype.ext h)
  have hsimp_nd : simpFan.ND (Fan.residue (ink b_simp)) := by
    rw [Fan.res_map]
    exact simpFan_ND fun v => (map_ne_zero (padicResidueLift 3)).mpr (hb_simp_nz v)
  have hpath : simpFan.goodPath id b_simp :=
    simpFan.unimod_path b_simp id (by decide : Odd 3) simpFan_unimod simpFan_ray_inj
      hb_simp_nz hsimp_nd
  let b1 : Sspr 0 univ ∅ → Bar 3 :=
    Sum.elim (fun u => b_simp u.val.2) (fun p => (c p.val.2).val)
  have hb1_fix : ∀ e : Sspr 0 univ ∅, b1 e ^ (3 ^ d) = b1 e := by
    intro e
    cases e with
    | inl u =>
      change b_simp u.val.2 ^ (3 ^ d) = b_simp u.val.2
      cases hv : u.val.2 using Fin.cases with
      | zero =>
        change α.val ^ (3 ^ d) = α.val
        have h := (mem_fqSubfield_of_pos (p := 3) hd (le_refl 1)).mp α.property
        rwa [Nat.mul_one] at h
      | succ i => simp [b_simp]
    | inr p =>
      change (c p.val.2).val ^ (3 ^ d) = (c p.val.2).val
      have h := (mem_fqSubfield_of_pos (p := 3) hd (le_refl 1)).mp (c p.val.2).property
      rwa [Nat.mul_one] at h
  have hcb1 : (ink b1) ^ (3 ^ d) = ink b1 := Spin.ink_period b1 hb1_fix
  obtain ⟨B₁, hB₁, r₁, hcard₁, hfree₁⟩ :=
    sprPartial_free (k_f := PadicResidueField 3) 0
      (fun u => padicResidueLift 3 (b_simp u.2))
      (fun p => padicResidueLift 3 (c p.2).val)
      (fun u => (map_ne_zero (padicResidueLift 3)).mpr (hb_simp_nz u.2))
      (fun p => (map_ne_zero (padicResidueLift 3)).mpr (hc_nz p.2))
      univ ∅ (Finset.disjoint_empty_right univ)
  have hres_b1 : Fan.residue (ink b1) =
      Sum.elim (fun u : Ispr 0 ∅ => padicResidueLift 3 (b_simp u.val.2))
        (fun p : { p : Fin 1 × Fin 4 // p ∈ (univ : Finset _) } => padicResidueLift 3 (c p.val.2).val) := by
    rw [Fan.res_map]
    funext e; cases e <;> rfl
  rw [← hres_b1] at hfree₁
  obtain ⟨N₁⟩ := (SCsprFull 0).model_of_free (ink b1) r₁ hfree₁
  have hcard16 : Fintype.card B₁ = 16 := by
    rw [hcard₁]
    have hcu : (univ : Finset (Fin 1 × Fin 4)).card = 4 := by
      rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcu]; norm_num
  let T : Module.End ℂ_[3] (B₁ → ℂ_[3]) := N₁.induced ((SCsprFull 0).iterate (ink b1) d)
  have hlink : ∀ k : ℕ, PhasePath.link ι.toRingHom (3 ^ d) 5 k T := by
    intro k
    obtain ⟨c_sq, hnd_stk⟩ := hpath k
    let b_spr : Sspr k univ ∅ → Bar 3 :=
      Sum.elim (fun u => b_simp u.val.2) (fun p => (c p.val.2).val)
    let b_stk : Sspr k univ ∅ ⊕ Fan.Links (Fin 5) (Fin 5) k → Bar 3 :=
      Sum.elim b_spr (fun l => Fan.paint k (Fin 5) b_simp c_sq (.inr l))
    obtain ⟨m, hm, hfix_stk⟩ := Spin.exists_fixed b_stk d
    have hfix_spr : ∀ e : Sspr k univ ∅, b_spr e ^ (3 ^ (d * m)) = b_spr e :=
      fun e => hfix_stk (.inl e)
    have hfix_b1_dm : ∀ e : Sspr 0 univ ∅, b1 e ^ (3 ^ (d * m)) = b1 e := by
      intro e
      clear hm hfix_stk hfix_spr
      induction m with
      | zero => simp
      | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hb1_fix e]
    obtain ⟨B_spr, hB_spr, r_spr, _, hfree_spr⟩ :=
      sprPartial_free (k_f := PadicResidueField 3) k
        (fun u => padicResidueLift 3 (b_simp u.2))
        (fun p => padicResidueLift 3 (c p.2).val)
        (fun u => (map_ne_zero (padicResidueLift 3)).mpr (hb_simp_nz u.2))
        (fun p => (map_ne_zero (padicResidueLift 3)).mpr (hc_nz p.2))
        univ ∅ (Finset.disjoint_empty_right univ)
    have hres_spr : Fan.residue (ink b_spr) =
        Sum.elim (fun u : Ispr k ∅ => padicResidueLift 3 (b_simp u.val.2))
          (fun p : { p : Fin (k + 1) × Fin 4 // p ∈ (univ : Finset _) } => padicResidueLift 3 (c p.val.2).val) := by
      rw [Fan.res_map]; funext e; cases e <;> rfl
    rw [← hres_spr] at hfree_spr
    obtain ⟨Q_spr⟩ := (SCsprFull k).model_of_free (ink b_spr) r_spr hfree_spr
    obtain ⟨B_stk, hB_stk, r_stk, hfree_stk0⟩ :=
      stkPartial_free (k_f := PadicResidueField 3) k
        (Fan.residue (ink (Fan.paint k (Fin 5) b_simp c_sq)))
        (fun p => padicResidueLift 3 (c p.2).val)
        hnd_stk
        (fun p => (map_ne_zero (padicResidueLift 3)).mpr (hc_nz p.2))
        univ ∅ (Finset.disjoint_empty_right univ)
    let eC : (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).cone ≃+ (SCstkFull k).cone :=
      AddEquiv.refl _
    have hw_stk : ∀ m : (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).cone,
        (SCstkFull k).w (eC m) = (SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).w m :=
      fun _ => rfl
    have hderiv_stk : ∀ i : Istk k ∅,
        grMap eC.toAddMonoidHom hw_stk
          ((SCstkPartial k univ ∅ (Finset.disjoint_empty_right univ)).deriv
            (Sum.elim (fun e => Fan.residue (ink (Fan.paint k (Fin 5) b_simp c_sq)) e.val)
              (fun p => padicResidueLift 3 (c p.val.2).val)) i) =
        (SCstkFull k).deriv (Fan.residue (ink b_stk)) i := by
      intro i
      simp only [SubCone.deriv, map_sum, map_smul]
      rw [← Equiv.sum_comp (eRay k)]
      refine sum_congr rfl fun e _ => ?_
      rw [grMap_basis (k := PadicResidueField 3) eC.toAddMonoidHom hw_stk]
      have hsc : Sum.elim (fun e' : SstkPos k ∅ => Fan.residue (ink (Fan.paint k (Fin 5) b_simp c_sq)) e'.val)
            (fun p : { p : Fin (k + 1) × Fin 4 // p ∈ (univ : Finset _) } =>
              padicResidueLift 3 (c p.val.2).val) (eRay k e) =
          Fan.residue (ink b_stk) e := by
        rw [Fan.res_map, Fan.res_map]
        rcases e with (u | p) | l <;> rfl
      rw [hsc]; rfl
    have hfree_stk := free_of_subcone_iso (Equiv.refl _) eC
      hw_stk hderiv_stk hfree_stk0
    obtain ⟨N_stk⟩ := (SCstkFull k).model_of_free (ink b_stk) r_stk hfree_stk
    have hcb_stk : (ink b_stk) ^ (3 ^ (d * m)) = ink b_stk := Spin.ink_period b_stk hfix_stk
    have hbstk_inl : ink b_stk ∘ Sum.inl = ink b_spr := by funext e; rfl
    have hcb_spr : (ink b_spr) ^ (3 ^ (d * m)) = ink b_spr := Spin.ink_period b_spr hfix_spr
    obtain ⟨π, hπ_surj, hπ_comm⟩ :=
      (stkSubFace k).trace_projection (ink b_stk) hcb_stk N_stk (hbstk_inl ▸ Q_spr)
    let R_op : Module.End ℂ_[3] (B_stk → ℂ_[3]) :=
      N_stk.induced ((SCstkFull k).iterate (ink b_stk) (d * m))
    let S_op : Module.End ℂ_[3] (B_spr → ℂ_[3]) :=
      Q_spr.induced ((SCsprFull k).iterate (ink b_spr) (d * m))
    refine ⟨m, hm, (B_stk → ℂ_[3]), (B_spr → ℂ_[3]), inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, R_op, S_op, π,
      hπ_surj, hπ_comm, ?_, ?_⟩
    · intro s hs
      have hdm : 1 ≤ d * m := Nat.mul_pos hd hm
      have hTpow : T ^ (m * s) = N₁.induced ((SCsprFull 0).iterate (ink b1) (d * m)) ^ s := by
        rw [pow_mul]
        congr 1
        dsimp only [T]
        rw [← N₁.power ((SCsprFull 0).iter_transports (ink b1) hcb1),
          (SCsprFull 0).iter_pow (ink b1) hcb1 m]
      rw [hTpow]
      let α' : Ext 3 (d * m) s := ⟨α.val, lift_ext hd hm hs α⟩
      let c' : Fin 4 → Ext 3 (d * m) s := fun i => ⟨(c i).val, lift_ext hd hm hs (c i)⟩
      let f_spr : Tor (Ispr k ∅) 3 (d * m) s → Ext 3 (d * m) s :=
        fun x => ∑ j : Fin (k + 1), eval1 α' c' ((torSprEquiv k (d * m) s).symm x j)
      let f_1 : Tor (Ispr 0 ∅) 3 (d * m) s → Ext 3 (d * m) s :=
        fun x => eval1 α' c' ((torSprEquiv 0 (d * m) s).symm x 0)
      have hf_spr : ∀ x : Tor (Ispr k ∅) 3 (d * m) s,
          (f_spr x).val = ∑ e : Sspr k univ ∅, b_spr e * torChar x ((SCsprFull k).ray e) := by
        intro x
        have h := eval_spr_sum α' c' ((torSprEquiv k (d * m) s).symm x)
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      have hf_1 : ∀ x : Tor (Ispr 0 ∅) 3 (d * m) s,
          (f_1 x).val = ∑ e : Sspr 0 univ ∅, b1 e * torChar x ((SCsprFull 0).ray e) := by
        intro x
        have h := eval_spr_sum α' c' ((torSprEquiv 0 (d * m) s).symm x)
        rw [Equiv.apply_symm_apply] at h
        have hsum1 : (∑ j : Fin 1, eval1 α' c' ((torSprEquiv 0 (d * m) s).symm x j)) = f_1 x := by
          simp [f_1]
        rw [hsum1] at h
        exact h.symm
      rw [(SCsprFull k).neutral_trace hdm hs b_spr hfix_spr Q_spr f_spr hf_spr,
        (SCsprFull 0).neutral_trace hdm hs b1 hfix_b1_dm N₁ f_1 hf_1]
      have hc0 : Fintype.card (Ispr 0 ∅) = 5 := card_ispr_empty 0
      rw [card_ispr_empty k, hc0, mul_pow, ← pow_mul, mul_comm 5 (k + 1)]
      congr 1
      trans (∑ z : Fin (k + 1) → Tor (Fin 5) 3 (d * m) s,
          ∏ j : Fin (k + 1), phaseChar 3 (d * m) s (eval1 α' c' (z j)))
      · refine sum_equiv_any (torSprEquiv k (d * m) s).symm _ _ fun x => ?_
        simp only [f_spr]
        have hms : ∀ (t : Finset (Fin (k + 1))) (g : Fin (k + 1) → Ext 3 (d * m) s),
            phaseChar 3 (d * m) s (∑ j ∈ t, g j) = ∏ j ∈ t, phaseChar 3 (d * m) s (g j) := by
          intro t g
          induction t using Finset.cons_induction with
          | empty => simp [AddChar.map_zero_eq_one]
          | cons a t ha ih => rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, ih]
        exact hms univ (fun j => eval1 α' c' ((torSprEquiv k (d * m) s).symm x j))
      · trans (∏ _j : Fin (k + 1), ∑ t : Tor (Fin 5) 3 (d * m) s,
            phaseChar 3 (d * m) s (eval1 α' c' t))
        · exact (Fintype.prod_sum
            (fun (_ : Fin (k + 1)) (t : Tor (Fin 5) 3 (d * m) s) =>
              phaseChar 3 (d * m) s (eval1 α' c' t))).symm
        · rw [prod_const, card_univ, Fintype.card_fin]
          congr 1
          symm
          refine sum_equiv_any
            ((torSprEquiv 0 (d * m) s).symm.trans (Equiv.funUnique (Fin 1) _)) _ _ fun x => ?_
          simp [f_1]
    · intro s hs
      have hdm : 1 ≤ d * m := Nat.mul_pos hd hm
      let α' : Ext 3 (d * m) s := ⟨α.val, lift_ext hd hm hs α⟩
      let c' : Fin 4 → Ext 3 (d * m) s := fun i => ⟨(c i).val, lift_ext hd hm hs (c i)⟩
      have hcsq_mem : ∀ q : Fan.Copies (Fin 5) k, c_sq q ∈ FqSubfield 3 (d * m) s := by
        intro q
        rw [mem_fqSubfield_of_pos hdm hs]
        have h1 : c_sq q ^ (3 ^ (d * m)) = c_sq q := hfix_stk (.inr (.inl q))
        have hpow : ∀ n : ℕ, c_sq q ^ (3 ^ ((d * m) * n)) = c_sq q := fun n => by
          induction n with
          | zero => simp
          | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h1]
        exact hpow s
      let c_sq' : Fan.Copies (Fin 5) k → Ext 3 (d * m) s := fun q => ⟨c_sq q, hcsq_mem q⟩
      let D : Fin (k + 1) → Tor (Fin 5) 3 (d * m) s → Ext 3 (d * m) s :=
        fun j t => ∑ v : Fin 5, c_sq' (j, v) * (t v : Ext 3 (d * m) s) ^ 2
      let xMap : Tor (Fin 5) 3 (d * m) s → Fin 5 → Ext 3 (d * m) s := fun t v => (t v : Ext 3 (d * m) s)
      have hx_inj : Function.Injective xMap := fun t₁ t₂ h =>
        funext fun v => Units.ext (congrFun h v)
      let f_stk : Tor (Istk k ∅) 3 (d * m) s → Ext 3 (d * m) s := fun u =>
        let p := (torStkEquiv k (d * m) s).symm u
        PhasePath.combined (fun _ => eval1 α' c') D xMap p.2 (p.1 : Ext 3 (d * m) s)
      have hf_stk : ∀ u : Tor (Istk k ∅) 3 (d * m) s,
          (f_stk u).val = ∑ e, b_stk e * torChar u ((SCstkFull k).ray e) := by
        intro u
        let p := (torStkEquiv k (d * m) s).symm u
        have h := eval_stk_sum α' c' c_sq' p.1 p.2
        have hp : torStkEquiv k (d * m) s (p.1, p.2) = u := Equiv.apply_symm_apply _ u
        rw [hp] at h
        exact h.symm
      refine ⟨Ext 3 (d * m) s, Tor (Fin 5) 3 (d * m) s, Fin 5,
        inferInstance, inferInstance, inferInstance, inferInstance,
        Spin.castPhase ι (d * m) s, xMap, (fun _ => eval1 α' c'), D,
        ?_, Fintype.card_fin 5, Spin.nontriv ι (d * m) s, hx_inj, ?_⟩
      · rw [card_fqSubfield 3 (d * m) s hdm hs, ← pow_mul, mul_assoc]
      · change ‖ι (LinearMap.trace ℂ_[3] _ (R_op ^ s))‖ = _
        rw [(SCstkFull k).neutral_trace hdm hs b_stk hfix_stk N_stk f_stk hf_stk]
        rw [map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow, norm_neg, norm_one,
          one_pow, one_mul, map_sum]
        congr 1
        trans (∑ p : (Ext 3 (d * m) s)ˣ × (Fin (k + 1) → Tor (Fin 5) 3 (d * m) s),
          Spin.castPhase ι (d * m) s
            (PhasePath.combined (fun _ => eval1 α' c') D xMap p.2 (p.1 : Ext 3 (d * m) s)))
        · refine sum_equiv_any (torStkEquiv k (d * m) s).symm _ _ fun u => ?_
          simp [f_stk, Spin.castPhase]
        · exact (Fintype.sum_prod_type
            (fun p : (Ext 3 (d * m) s)ˣ × (Fin (k + 1) → Tor (Fin 5) 3 (d * m) s) =>
              Spin.castPhase ι (d * m) s
                (PhasePath.combined (fun _ => eval1 α' c') D xMap p.2 (p.1 : Ext 3 (d * m) s)))).trans
            (sum_equiv_any (Equiv.refl _) _ _ fun _ => rfl)
  have hbd := PhasePath.linked_bound ι.toRingHom (pow_pos (by decide : 0 < 3) d) hlink
  rw [Module.finrank_pi, hcard16] at hbd
  refine le_trans (le_of_eq ?_) hbd
  let f1 : Tor (Ispr 0 ∅) 3 d 1 → Ext 3 d 1 :=
    fun x => eval1 α c ((torSprEquiv 0 d 1).symm x 0)
  have hf1 : ∀ x : Tor (Ispr 0 ∅) 3 d 1,
      (f1 x).val = ∑ e : Sspr 0 univ ∅, b1 e * torChar x ((SCsprFull 0).ray e) := by
    intro x
    have h := eval_spr_sum α c ((torSprEquiv 0 d 1).symm x)
    rw [Equiv.apply_symm_apply] at h
    have hsum1 : (∑ j : Fin 1, eval1 α c ((torSprEquiv 0 d 1).symm x j)) = f1 x := by
      simp [f1]
    rw [hsum1] at h
    exact h.symm
  have htr1 := (SCsprFull 0).neutral_trace hd (le_refl 1) b1 hb1_fix N₁ f1 hf1
  rw [pow_one] at htr1
  change ‖∑ x : Tor (Fin 5) 3 d 1, ι (phaseChar 3 d 1 (eval1 α c x))‖ =
    ‖ι (LinearMap.trace ℂ_[3] _ T)‖
  rw [htr1, map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, map_sum]
  congr 1
  symm
  refine sum_equiv_any
    ((torSprEquiv 0 d 1).symm.trans (Equiv.funUnique (Fin 1) _)) _ _ fun x => ?_
  simp [f1]

end AlphaNonzeroBound

end F3bgcFourCorner
