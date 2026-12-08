import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.InjSurj
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.RepresentationTheory.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M39
open Equiv Filter

namespace Erdos1162

private theorem card_orbitQuotientMap_le_one {J L : Type*} [Group J] [Group L] [Subsingleton L] :
    Nat.card (OrbitQuotientMap J L) ≤ 1 := by
  have : Subsingleton (OrbitQuotientMap J L) := by
    constructor
    rintro ⟨⟨N, hN⟩, ⟨f, hf⟩⟩ ⟨⟨N', hN'⟩, ⟨f', hf'⟩⟩
    obtain rfl : N = N' := N.eq_bot_of_subsingleton.trans N'.eq_bot_of_subsingleton.symm
    obtain rfl : f = f' := by
      ext j
      obtain ⟨l, hl⟩ := QuotientGroup.mk_surjective (f j)
      obtain ⟨l', hl'⟩ := QuotientGroup.mk_surjective (f' j)
      rw [← hl, ← hl', Subsingleton.elim l l']
    rfl
  exact Finite.card_le_one_iff_subsingleton.mpr this

private theorem moment_exponent_le {D e σ δ B x Q : ℝ} (hD : 0 < D) (he : 0 < e)
    (hσ : σ = D / 8 + e) (hδ : δ * (D + 8 * e) ^ 2 = 2 * e ^ 2) (hδ0 : 0 < δ) (hB : 1 ≤ B)
    (hx : x = 8 * e * B / D ^ 2) (hQl : x ≤ Q + 1) (hQu : Q + 1 < x + 1)
    (hlarge : (σ + 2 * δ * (D + 8 * e) + D ^ 2 / 16 + δ * D ^ 2) * D ^ 2 / e ^ 2 ≤ B) :
    (1 / 16 + δ) * (B + (Q + 1) * D) ^ 2 - σ * B * Q ≤ (1 / 16 - e ^ 2 / D ^ 2) * B ^ 2 := by
  have hD2 : 0 < D ^ 2 := by positivity
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hx0 : 0 ≤ x := by rw [hx]; positivity

  have hsquare : (B + (Q + 1) * D) ^ 2 / 16 - σ * B * Q =
      (1 / 16 - 4 * (e ^ 2 / D ^ 2)) * B ^ 2 + D ^ 2 / 16 * (Q + 1 - x) ^ 2 + σ * B := by
    rw [hσ, hx]
    field_simp
    ring
  have hgap : D ^ 2 / 16 * (Q + 1 - x) ^ 2 ≤ D ^ 2 / 16 :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))

  have hsum0 : 0 ≤ B + (Q + 1) * D := by
    have := mul_nonneg (hx0.trans hQl) hD.le
    linarith
  have hsum : B + (Q + 1) * D ≤ B + (x + 1) * D := by
    have := mul_le_mul_of_nonneg_right hQu.le hD.le
    linarith
  have hδsq : δ * (B + (Q + 1) * D) ^ 2 ≤ δ * (B + (x + 1) * D) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hsum 2) hδ0.le
  have hδexp : δ * (B + (x + 1) * D) ^ 2 =
      2 * (e ^ 2 / D ^ 2) * B ^ 2 + 2 * δ * (D + 8 * e) * B + δ * D ^ 2 := by
    have hshift : B + (x + 1) * D = B * (D + 8 * e) / D + D := by
      rw [hx]
      field_simp
      ring
    have hδ' : δ * (D + 8 * e) ^ 2 / D ^ 2 = 2 * (e ^ 2 / D ^ 2) := by rw [hδ, mul_div_assoc]
    rw [hshift, ← hδ']
    field_simp
    ring

  have hCB : (σ + 2 * δ * (D + 8 * e) + D ^ 2 / 16 + δ * D ^ 2) * D ^ 2 ≤ B * e ^ 2 :=
    (div_le_iff₀ (by positivity)).mp hlarge
  have hCB' : σ + 2 * δ * (D + 8 * e) + D ^ 2 / 16 + δ * D ^ 2 ≤ e ^ 2 / D ^ 2 * B := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hD2]
    linarith
  have hCBB := mul_le_mul_of_nonneg_right hCB' (by linarith : (0 : ℝ) ≤ B)
  have hconst : D ^ 2 / 16 + δ * D ^ 2 ≤ (D ^ 2 / 16 + δ * D ^ 2) * B :=
    le_mul_of_one_le_right (by positivity) hB
  linarith

theorem exists_eventually_sum_card_orbitQuotientMap_le
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      (Nat.card (Subgroup (Perm (Fin n))) : ℝ) ≤ (2 : ℝ) ^ ((1 / 16 + δ) * (n : ℝ) ^ 2))
    (d : ℕ) (K : Subgroup (Perm (Fin d))) {σ : ℝ} (hσ : (d : ℝ) / 8 < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ b : ℕ in atTop,
      ((∑ J ∈ Finset.univ.filter fun J : Subgroup (Perm (Fin b)) =>
          (2 : ℝ) ^ (σ * b) ≤ Nat.card (OrbitQuotientMap J K),
        Nat.card (OrbitQuotientMap J K) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 / 16 - ε) * (b : ℝ) ^ 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · 
    have hσ0 : 0 < σ := by simpa using hσ
    refine ⟨1, one_pos, eventually_atTop.mpr ⟨1, fun b hb => ?_⟩⟩
    have hlt : (1 : ℝ) < (2 : ℝ) ^ (σ * b) :=
      Real.one_lt_rpow one_lt_two (mul_pos hσ0 (by exact_mod_cast hb))
    have hempty (J : Subgroup (Perm (Fin b))) :
        ¬(2 : ℝ) ^ (σ * b) ≤ Nat.card (OrbitQuotientMap J K) := fun hle => by
      have hone : (Nat.card (OrbitQuotientMap J K) : ℝ) ≤ 1 := by
        exact_mod_cast card_orbitQuotientMap_le_one (J := J) (L := K)
      linarith
    rw [Finset.filter_false_of_mem fun J _ => hempty J, Finset.sum_empty, Nat.cast_zero]
    positivity
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = σ - d / 8 := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; linarith
  have hσe : σ = d / 8 + e := by rw [he]; ring
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 2 * e ^ 2 / ((d : ℝ) + 8 * e) ^ 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδ : δ * ((d : ℝ) + 8 * e) ^ 2 = 2 * e ^ 2 := by
    rw [hδdef]
    field_simp
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hs δ hδ0)
  refine ⟨e ^ 2 / (d : ℝ) ^ 2, by positivity, eventually_atTop.mpr ⟨max (max M 1)
    ⌈(σ + 2 * δ * (d + 8 * e) + (d : ℝ) ^ 2 / 16 + δ * (d : ℝ) ^ 2) * (d : ℝ) ^ 2 / e ^ 2⌉₊,
    fun b hb => ?_⟩⟩
  have hbM : M ≤ b := le_of_max_le_left (le_of_max_le_left hb)
  have hb1 : 1 ≤ b := le_of_max_le_right (le_of_max_le_left hb)
  have hbC := Nat.ceil_le.mp (le_of_max_le_right hb)
  have hB1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1

  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 8 * e * b / (d : ℝ) ^ 2 := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q + 1 = ⌈x⌉₊ :=
    ⟨⌈x⌉₊ - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx0).ne')⟩
  have hqR : (q : ℝ) + 1 = ⌈x⌉₊ := by exact_mod_cast hq
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = ∑ J ∈ Finset.univ.filter fun J : Subgroup (Perm (Fin b)) =>
      (2 : ℝ) ^ (σ * b) ≤ Nat.card (OrbitQuotientMap J K), Nat.card (OrbitQuotientMap J K) :=
    ⟨_, rfl⟩
  rw [← hX]
  have hmoment := orbitQuotientMap_tail_le b d q ⌈(2 : ℝ) ^ (σ * b)⌉₊ K
  have hsum : (∑ J : Subgroup (Perm (Fin b)), if ⌈(2 : ℝ) ^ (σ * b)⌉₊ ≤
      Nat.card (OrbitQuotientMap J K) then Nat.card (OrbitQuotientMap J K) else 0) = X := by
    rw [hX, Finset.sum_filter]
    exact Finset.sum_congr rfl fun J _ => if_congr Nat.ceil_le rfl rfl
  rw [hsum] at hmoment

  have hn := hM (b + (q + 1) * d) (hbM.trans (Nat.le_add_right _ _))
  have hcast : ((b + (q + 1) * d : ℕ) : ℝ) = b + ((q : ℝ) + 1) * d := by push_cast; ring
  rw [hcast] at hn
  have hmomentR : (⌈(2 : ℝ) ^ (σ * b)⌉₊ : ℝ) ^ q * X ≤
      (2 : ℝ) ^ ((1 / 16 + δ) * (b + ((q : ℝ) + 1) * d) ^ 2) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hmoment
    rw [Nat.cast_mul, Nat.cast_pow] at h
    exact h.trans hn
  have hthreshold : (2 : ℝ) ^ (σ * b * q) ≤ (⌈(2 : ℝ) ^ (σ * b)⌉₊ : ℝ) ^ q := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    gcongr
    exact Nat.le_ceil _
  have hpow : 0 < (2 : ℝ) ^ (σ * b * q) := by positivity
  have hXbound : (X : ℝ) ≤ (2 : ℝ) ^ ((1 / 16 + δ) * (b + ((q : ℝ) + 1) * d) ^ 2 - σ * b * q) := by
    rw [Real.rpow_sub two_pos, le_div_iff₀ hpow]
    calc
      (X : ℝ) * (2 : ℝ) ^ (σ * b * q) ≤ (⌈(2 : ℝ) ^ (σ * b)⌉₊ : ℝ) ^ q * X := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg _)
      _ ≤ _ := hmomentR
  have hexp := moment_exponent_le hD he0 hσe hδ hδ0 hB1 hx (hqR ▸ Nat.le_ceil x)
    (hqR ▸ Nat.ceil_lt_add_one hx0.le) hbC
  exact hXbound.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hexp)

end Erdos1162
end M39

section M44
namespace Erdos1162

def canonicalBlockProjection {ι Ω : Type*} {τ : ι → Type*} (label : Sigma τ ≃ Ω)
    (K : Subgroup (Equiv.Perm Ω)) (i : ι) : Subgroup (Equiv.Perm (τ i)) :=
  (K.comap (labelledPermHom label)).map (Pi.evalMonoidHom (fun j => Equiv.Perm (τ j)) i)

theorem blockProjection_realizeBlockLift {ι Ω : Type*} {τ B : ι → Type*} [∀ i, Group (B i)]
    (P : ∀ i, Subgroup (Equiv.Perm (τ i))) (label : Sigma τ ≃ Ω) (q : ∀ i, P i →* B i)
    (hq : ∀ i, Function.Surjective (q i)) (U : Subgroup (∀ i, B i)) (i : ι)
    (hfull : Function.Surjective (fun u : U => u.1 i)) :
    canonicalBlockProjection label (realizeBlockLift P label q U) i = P i := by
  rw [canonicalBlockProjection, realizeBlockLift, ← Subgroup.map_map,
    Subgroup.comap_map_eq_self_of_injective (labelledPermHom_injective label)]
  ext g
  constructor
  · rintro ⟨_, ⟨f, _, rfl⟩, rfl⟩
    exact (f i).2
  · intro hg
    obtain ⟨f, hf⟩ := full_projection_comap_piMap q hq U i hfull ⟨g, hg⟩
    refine ⟨_, ⟨f.1, f.2, rfl⟩, ?_⟩
    exact congrArg Subtype.val hf

abbrev OrbitBlock {α : Type*} (π : Setoid α) (i : Quotient π) :=
  {x : α // Quotient.mk π x = i}

def orbitBlockLabel {α : Type*} (π : Setoid α) : (Σ i, OrbitBlock π i) ≃ α :=
  Equiv.sigmaFiberEquiv (Quotient.mk π)

structure OrbitPresentation (α : Type*) where
  partition : Setoid α
  action : Subgroup ((i : Quotient partition) → Equiv.Perm (OrbitBlock partition i))
  transitive : ∀ i (x y : OrbitBlock partition i), ∃ g : action, (g.1 i) x = y

namespace OrbitPresentation

variable {α : Type*}

def realize (p : OrbitPresentation α) : Subgroup (Equiv.Perm α) :=
  p.action.map (labelledPermHom (orbitBlockLabel p.partition))

theorem orbitRel_realize (p : OrbitPresentation α) :
    MulAction.orbitRel p.realize α = p.partition := by
  ext x y
  rw [MulAction.orbitRel_apply, realize, mem_orbit_labelledBlock_iff _ _ p.transitive]
  change Quotient.mk p.partition y = Quotient.mk p.partition x ↔ p.partition.r x y
  rw [eq_comm, Quotient.eq]

theorem realize_injective : Function.Injective (realize : OrbitPresentation α → _) := by
  rintro ⟨π, H, ht⟩ ⟨π', H', ht'⟩ he
  have hπ : π = π' := (orbitRel_realize ⟨π, H, ht⟩).symm.trans
    ((congrArg (fun K : Subgroup (Equiv.Perm α) => MulAction.orbitRel K α) he).trans
      (orbitRel_realize ⟨π', H', ht'⟩))
  subst π'
  obtain rfl : H = H' := Subgroup.map_injective (labelledPermHom_injective (orbitBlockLabel π)) he
  rfl

private def restrictToBlocks (π : Setoid α) (g : Equiv.Perm α)
    (h : ∀ x, Quotient.mk π (g x) = Quotient.mk π x) (i : Quotient π) :
    Equiv.Perm (OrbitBlock π i) :=
  g.subtypePerm fun x => by rw [h x]

private theorem labelledPermHom_restrictToBlocks (π : Setoid α) (g : Equiv.Perm α)
    (h : ∀ x, Quotient.mk π (g x) = Quotient.mk π x) :
    labelledPermHom (orbitBlockLabel π) (restrictToBlocks π g h) = g := by
  ext x
  rfl

private theorem orbit_class_fixed (K : Subgroup (Equiv.Perm α)) (g : K) (x : α) :
    Quotient.mk (MulAction.orbitRel K α) (g.1 x) = Quotient.mk (MulAction.orbitRel K α) x := by
  apply Quotient.sound
  exact ⟨g, rfl⟩

def ofSubgroup (K : Subgroup (Equiv.Perm α)) : OrbitPresentation α where
  partition := MulAction.orbitRel K α
  action := K.comap (labelledPermHom (orbitBlockLabel (MulAction.orbitRel K α)))
  transitive := by
    intro i x y
    have hxy : MulAction.orbitRel K α y.1 x.1 :=
      Quotient.exact (y.2.trans x.2.symm)
    obtain ⟨g, hg⟩ := hxy
    let f := restrictToBlocks (MulAction.orbitRel K α) g.1 (orbit_class_fixed K g)
    have hf : labelledPermHom (orbitBlockLabel (MulAction.orbitRel K α)) f = g.1 :=
      labelledPermHom_restrictToBlocks _ _ _
    refine ⟨⟨f, ?_⟩, Subtype.ext hg⟩
    change labelledPermHom _ f ∈ K
    rw [hf]
    exact g.2

@[simp] theorem realize_ofSubgroup (K : Subgroup (Equiv.Perm α)) :
    (ofSubgroup K).realize = K := by
  ext g
  refine ⟨fun ⟨f, hf, hfg⟩ => hfg ▸ hf, fun hg => ?_⟩
  let h := orbit_class_fixed K ⟨g, hg⟩
  let f := restrictToBlocks (MulAction.orbitRel K α) g h
  have hf : labelledPermHom (orbitBlockLabel (MulAction.orbitRel K α)) f = g :=
    labelledPermHom_restrictToBlocks _ _ _
  refine ⟨f, ?_, hf⟩
  change labelledPermHom _ f ∈ K
  rwa [hf]

def equivSubgroup : OrbitPresentation α ≃ Subgroup (Equiv.Perm α) where
  toFun := realize
  invFun := ofSubgroup
  left_inv _ := realize_injective (realize_ofSubgroup _)
  right_inv := realize_ofSubgroup

end OrbitPresentation

abbrev OrbitGroups {α : Type*} (π : Setoid α) :=
  (i : Quotient π) → Subgroup (Equiv.Perm (OrbitBlock π i))

structure FullBlockLift (α : Type*) (B : (π : Setoid α) → OrbitGroups π → Quotient π → Type*)
    [∀ π P i, Group (B π P i)] where
  partition : Setoid α
  groups : OrbitGroups partition
  transitive : ∀ i (a b : OrbitBlock partition i), ∃ g : groups i, g.1 a = b
  subspace : Subgroup ((i : Quotient partition) → B partition groups i)
  full : ∀ i, Function.Surjective (fun u : subspace => u.1 i)

namespace FullBlockLift

variable {α : Type*} {B : (π : Setoid α) → OrbitGroups π → Quotient π → Type*}
    [∀ π P i, Group (B π P i)]
    (q : ∀ π (P : OrbitGroups π) i, P i →* B π P i)
    (hq : ∀ π P i, Function.Surjective (q π P i))

def realize (c : FullBlockLift α B) : Subgroup (Equiv.Perm α) :=
  realizeBlockLift c.groups (orbitBlockLabel c.partition) (q c.partition c.groups) c.subspace

include hq

theorem orbitRel_realize (c : FullBlockLift α B) :
    MulAction.orbitRel (c.realize q) α = c.partition := by
  ext x y
  rw [MulAction.orbitRel_apply, realize, mem_orbit_realizeBlockLift_iff _ _ _ (hq _ _) _ c.full
    c.transitive]
  change Quotient.mk c.partition y = Quotient.mk c.partition x ↔ c.partition.r x y
  rw [eq_comm, Quotient.eq]

theorem realize_injective : Function.Injective (realize (B := B) q) := by
  rintro ⟨π, P, ht, U, hf⟩ ⟨π', P', ht', U', hf'⟩ he
  have hπ : π = π' := (orbitRel_realize q hq ⟨π, P, ht, U, hf⟩).symm.trans
    ((congrArg (fun K : Subgroup (Equiv.Perm α) => MulAction.orbitRel K α) he).trans
      (orbitRel_realize q hq ⟨π', P', ht', U', hf'⟩))
  subst π'
  have hP : P = P' := by
    funext i
    have h := congrArg (fun K => canonicalBlockProjection (orbitBlockLabel π) K i) he
    change canonicalBlockProjection _ (realizeBlockLift _ _ _ _) _ =
      canonicalBlockProjection _ (realizeBlockLift _ _ _ _) _ at h
    simpa only [blockProjection_realizeBlockLift _ _ _ (hq π P) _ i (hf i),
      blockProjection_realizeBlockLift _ _ _ (hq π P') _ i (hf' i)] using h
  subst P'
  obtain rfl : U = U' := realizeBlockLift_injective P (orbitBlockLabel π) (q π P) (hq π P) he
  rfl

end FullBlockLift

end Erdos1162
end M44

section M49
namespace Erdos1162

private def copiesEquivFiber {ι : Type*} (m : ι → ℕ) (i : ι) :
    Fin (m i) ≃ {b : (j : ι) × Fin (m j) // b.1 = i} where
  toFun k := ⟨⟨i, k⟩, rfl⟩
  invFun k := k.2 ▸ k.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨j,k⟩, rfl⟩; rfl

theorem multiplicities_eq_of_matching {ι : Type*} {m m' : ι → ℕ}
    (σ : ((i : ι) × Fin (m i)) ≃ ((i : ι) × Fin (m' i)))
    (hσ : ∀ b, (σ b).1 = b.1) : m = m' := by
  funext i
  let e := (copiesEquivFiber m i).trans ((σ.subtypeEquiv
    (p := fun b => b.1 = i) (q := fun b => b.1 = i) (fun b => by change b.1 = i ↔ (σ b).1 = i; rw [hσ])).trans
    (copiesEquivFiber m' i).symm)
  simpa using Nat.card_congr e

variable {ι : Type*} (m d : ι → ℕ) (N : ∀ i, Subgroup (Equiv.Perm (Fin (d i))))

theorem pointCharts_subset_of_copy_match {p q : Equiv.Perm (OrbitPositions m d)}
    (hmatch : ∀ i (j : Fin (m i)), ∃ k : Fin (m i), ∃ c : N i,
      ∀ x, p ⟨i,j,x⟩ = q ⟨i,k,(c : Equiv.Perm _) x⟩) (i : ι) :
    pointCharts m d N p i ⊆ pointCharts m d N q i := by
  rintro _ ⟨⟨j, a⟩, rfl⟩
  obtain ⟨k, c, hc⟩ := hmatch i j
  exact ⟨⟨k, c * a⟩, funext (fun x => (hc (a.val x)).symm)⟩

theorem chart_mem_normalizer {α : Type*} (P : Subgroup (Equiv.Perm α))
    (c : Equiv.Perm α) (hc : P.map c.permCongrHom.toMonoidHom = P) :
    c ∈ Subgroup.normalizer (P : Set _) := by
  exact (mem_normalizer_iff_map_conj _ _).mpr hc

end Erdos1162
end M49

section M50
namespace Erdos1162

structure IsOrbitChart {Ω X : Type*} (H : Subgroup (Equiv.Perm Ω))
    (P : Subgroup (Equiv.Perm X)) (f : X → Ω) : Prop where
  injective : Function.Injective f
  restrict : ∀ g : H, ∃ h : P, ∀ x, g.1 (f x) = f (h.1 x)
  lift : ∀ h : P, ∃ g : H, ∀ x, g.1 (f x) = f (h.1 x)

namespace IsOrbitChart

variable {Ω X Y : Type*} {H : Subgroup (Equiv.Perm Ω)}
  {P : Subgroup (Equiv.Perm X)} {Q : Subgroup (Equiv.Perm Y)} {f : X → Ω} {k : Y → Ω}

private theorem exists_point (hf : IsOrbitChart H P f) (hk : IsOrbitChart H Q k)
    (hp : ∀ x y, ∃ p : P, p.1 x = y) (hmeet : ∃ x y, f x = k y) (x : X) :
    ∃ y, f x = k y := by
  obtain ⟨x₀, y₀, he⟩ := hmeet
  obtain ⟨p, hp₀⟩ := hp x₀ x
  obtain ⟨g, hg⟩ := hf.lift p
  obtain ⟨q, hq⟩ := hk.restrict g
  exact ⟨q.1 y₀, by rw [← hp₀, ← hg, he, hq]⟩

theorem exists_equiv (hf : IsOrbitChart H P f) (hk : IsOrbitChart H Q k)
    (hp : ∀ x y, ∃ p : P, p.1 x = y) (hq : ∀ x y, ∃ q : Q, q.1 x = y)
    (hmeet : ∃ x y, f x = k y) :
    ∃ e : X ≃ Y, (∀ x, f x = k (e x)) ∧ P.map e.permCongrHom.toMonoidHom = Q := by
  choose F hF using hf.exists_point hk hp hmeet
  have hreverse : ∃ y x, k y = f x := by
    obtain ⟨x, y, h⟩ := hmeet
    exact ⟨y, x, h.symm⟩
  have hbij : Function.Bijective F := by
    constructor
    · intro x y h
      exact hf.injective ((hF x).trans ((congrArg k h).trans (hF y).symm))
    · intro y
      obtain ⟨x, hx⟩ := hk.exists_point hf hq hreverse y
      exact ⟨x, hk.injective ((hF x).symm.trans hx.symm)⟩
  let e := Equiv.ofBijective F hbij
  have he (x : X) : f x = k (e x) := hF x
  refine ⟨e, he, ?_⟩
  have hconj (g : H) (p : P) (q : Q)
      (h₁ : ∀ x, g.1 (f x) = f (p.1 x)) (h₂ : ∀ y, g.1 (k y) = k (q.1 y)) :
      e.permCongrHom p.1 = q.1 := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e (p.1 (e.symm (e x))) = q.1 (e x)
    rw [e.symm_apply_apply]
    apply hk.injective
    rw [← he, ← h₁, he x, h₂]
  ext σ
  constructor
  · rintro ⟨p, hp', rfl⟩
    obtain ⟨g, hg⟩ := hf.lift ⟨p, hp'⟩
    obtain ⟨q, hq'⟩ := hk.restrict g
    change e.permCongrHom p ∈ Q
    rw [hconj g ⟨p, hp'⟩ q hg hq']
    exact q.2
  · intro hσ
    obtain ⟨g, hg⟩ := hk.lift ⟨σ, hσ⟩
    obtain ⟨p, hp'⟩ := hf.restrict g
    exact ⟨p.1, p.2, hconj g p ⟨σ, hσ⟩ hp' hg⟩

theorem exists_normalizer {k : X → Ω} (hf : IsOrbitChart H P f) (hk : IsOrbitChart H P k)
    (hp : ∀ x y, ∃ p : P, p.1 x = y) (hmeet : ∃ x y, f x = k y) :
    ∃ e : Subgroup.normalizer (P : Set (Equiv.Perm X)), ∀ x, f x = k (e.1 x) := by
  obtain ⟨e, he, hP⟩ := hf.exists_equiv hk hp hp hmeet
  refine ⟨⟨e, (mem_normalizer_iff_map_conj _ _).mpr ?_⟩, he⟩
  have hhom : (MulAut.conj e).toMonoidHom = e.permCongrHom.toMonoidHom := by
    ext p x
    rfl
  change P.map (MulAut.conj e).toMonoidHom = P
  rwa [hhom]

end IsOrbitChart

end Erdos1162
end M50

section M53
namespace Erdos1162

theorem rankCount_in_subspace (R k : ℕ) (T : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) //
      Module.finrank (ZMod 2) S = k ∧ S ≤ T} =
      binaryRankCount (Module.finrank (ZMod 2) T) k := by
  let d := Module.finrank (ZMod 2) T
  let e : T ≃ₗ[ZMod 2] (Fin d → ZMod 2) := LinearEquiv.ofFinrankEq _ _ (by simp [d])
  let a := Submodule.MapSubtype.orderIso T
  let b := Submodule.orderIsoMapComap e
  let q := a.symm.trans b
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight (fun _ => and_comm)).trans ?_
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun S => S ≤ T)
    (fun S => Module.finrank (ZMod 2) S = k)).symm.trans ?_
  apply Equiv.subtypeEquiv q.toEquiv
  intro S
  have hk : Module.finrank (ZMod 2) (q S) = Module.finrank (ZMod 2) S.1 := by
    change Module.finrank (ZMod 2) ((S.1.comap T.subtype).map e.toLinearMap) = _
    rw [e.finrank_map_eq]
    exact (Submodule.comapSubtypeEquivOfLe S.2).finrank_eq
  rw [show Module.finrank (ZMod 2) (q.toEquiv S) = _ from hk]

theorem binaryRankCount_succ_ambient (d k : ℕ) (hk : k ≤ d) :
    binaryRankCount d k * 2 ^ k ≤ binaryRankCount (d + 1) k := by
  have hp : 0 < ∏ i : Fin k, (2 ^ k - 2 ^ i.val : ℕ) := by
    apply Finset.prod_pos
    intro i _
    exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_right_comm, binaryRankCount_frames d k hk,
    binaryRankCount_frames (d + 1) k (hk.trans d.le_succ)]
  calc
    (∏ i : Fin k, (2 ^ d - 2 ^ i.val : ℕ)) * 2 ^ k =
        ∏ i : Fin k, ((2 ^ d - 2 ^ i.val) * 2 : ℕ) := by
      simp [Finset.prod_mul_distrib]
    _ ≤ _ := by
      apply Finset.prod_le_prod'
      intro i _
      rw [pow_succ, Nat.sub_mul]
      exact Nat.sub_le_sub_left (by omega) _

theorem rankCount_in_ker_le (R k : ℕ) (g : (Fin R → ZMod 2) →ₗ[ZMod 2] ZMod 2) (hg : g ≠ 0) :
    Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) //
      Module.finrank (ZMod 2) S = k ∧ S ≤ LinearMap.ker g} * 2 ^ k ≤ binaryRankCount R k := by
  let d := Module.finrank (ZMod 2) (LinearMap.ker g)
  have hd : d + 1 = R := by simpa [d] using Module.Dual.finrank_ker_add_one_of_ne_zero hg
  rw [rankCount_in_subspace]
  change binaryRankCount d k * 2 ^ k ≤ binaryRankCount R k
  by_cases hk : k ≤ d
  · simpa only [hd] using binaryRankCount_succ_ambient d k hk
  · have : IsEmpty {S : Submodule (ZMod 2) (Fin d → ZMod 2) // Module.finrank (ZMod 2) S = k} :=
      ⟨fun S => hk (by simpa [← S.2] using S.1.finrank_le)⟩
    simp [binaryRankCount, Nat.card_of_isEmpty]

end Erdos1162
end M53

section M55
namespace Erdos1162

private theorem twice_rankCount_le_right (R k : ℕ) (hk : k < R / 2) :
    2 * binaryRankCount R k ≤ binaryRankCount R (k + 1) := by
  have h := binaryRankCount_succ R k (by omega)
  have hn := Nat.pow_le_pow_right (n := 2) (by decide) (show k + 1 + 1 ≤ R - k by omega)
  have ha : 2 ≤ 2 ^ (k + 1) := Nat.le_of_dvd (by positivity) (dvd_pow_self 2 (by omega))
  rw [pow_succ] at hn
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (k + 1) - 1 by omega)
  rw [h]
  calc
    2 * binaryRankCount R k * (2 ^ (k + 1) - 1) =
        binaryRankCount R k * (2 * (2 ^ (k + 1) - 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem twice_rankCount_le_left (R k : ℕ) (hmid : R - R / 2 ≤ k) (hk : k < R) :
    2 * binaryRankCount R (k + 1) ≤ binaryRankCount R k := by
  have h := binaryRankCount_succ R k hk
  have hn := Nat.pow_le_pow_right (n := 2) (by decide) (show R - k + 1 ≤ k + 1 by omega)
  have ha : 2 ≤ 2 ^ (R - k) := Nat.le_of_dvd (by positivity) (dvd_pow_self 2 (by omega))
  rw [pow_succ] at hn
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ (R - k) - 1 by omega)
  rw [← h]
  calc
    2 * binaryRankCount R (k + 1) * (2 ^ (R - k) - 1) =
        binaryRankCount R (k + 1) * (2 * (2 ^ (R - k) - 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private theorem sum_lower_rank_tail_le (f : ℕ → ℕ) (R l m : ℕ) (hl : l ≤ R)
    (hg : ∀ k < l, 2 * f k ≤ f (k + 1)) :
    2 ^ m * (∑ k ∈ Finset.range (R + 1), if k + m ≤ l then f k else 0) ≤
      2 * f l := by
  by_cases hm : m ≤ l
  · have hfil : (Finset.range (R + 1)).filter (fun k => k + m ≤ l) =
        Finset.range (l - m + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hsum (j : ℕ) (hj : j ≤ l) : ∑ k ∈ Finset.range (j + 1), f k ≤ 2 * f j := by
      induction j with
      | zero => simp; omega
      | succ j ih =>
        rw [Finset.sum_range_succ]
        have := ih (by omega)
        have := hg j (by omega)
        omega
    have hpow (j d : ℕ) (hd : j + d ≤ l) : 2 ^ d * f j ≤ f (j + d) := by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [pow_succ, mul_right_comm, ← Nat.add_assoc]
        have := ih (by omega)
        have := hg (j + d) (by omega)
        omega
    rw [← Finset.sum_filter, hfil]
    calc
      _ ≤ 2 ^ m * (2 * f (l - m)) := Nat.mul_le_mul_left _ (hsum _ (by omega))
      _ = 2 * (2 ^ m * f (l - m)) := by ac_rfl
      _ ≤ 2 * f l := by
        apply Nat.mul_le_mul_left
        simpa [Nat.sub_add_cancel hm] using hpow (l - m) m (by omega)
  · have he (k : ℕ) : ¬ k + m ≤ l := by omega
    simp [he]

private theorem sum_rank_tails_le (f : ℕ → ℕ) (R m : ℕ)
    (hlo : ∀ k < R / 2, 2 * f k ≤ f (k + 1))
    (hhi : ∀ k, R - R / 2 ≤ k → k < R → 2 * f (k + 1) ≤ f k) :
    2 ^ m * (∑ k ∈ (Finset.range (R + 1)).filter
        (fun k => k + m ≤ R / 2 ∨ R - R / 2 + m ≤ k), f k) ≤
      2 * (f (R / 2) + f (R - R / 2)) := by
  have hloSum := sum_lower_rank_tail_le f R (R / 2) m (by omega) hlo
  have hrev (k : ℕ) (hk : k < R / 2) : 2 * f (R - k) ≤ f (R - (k + 1)) := by
    have := hhi (R - (k + 1)) (by omega) (by omega)
    rwa [show R - (k + 1) + 1 = R - k by omega] at this
  have hhiSum := sum_lower_rank_tail_le (fun k => f (R - k)) R (R / 2) m (by omega) hrev
  have hreflect : (∑ k ∈ Finset.range (R + 1),
        if R - R / 2 + m ≤ k then f k else 0) =
      ∑ k ∈ Finset.range (R + 1), if k + m ≤ R / 2 then f (R - k) else 0 := by
    rw [← Finset.sum_range_reflect (fun k => if R - R / 2 + m ≤ k then f k else 0)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    simp only [Nat.add_one_sub_one]
    by_cases h : k + m ≤ R / 2
    · simp [h, show R - R / 2 + m ≤ R - k by omega]
    · simp [h, show ¬ R - R / 2 + m ≤ R - k by omega]
  rw [← hreflect] at hhiSum
  rw [Finset.sum_filter]
  calc
    _ ≤ 2 ^ m * (∑ k ∈ Finset.range (R + 1),
          ((if k + m ≤ R / 2 then f k else 0) +
          (if R - R / 2 + m ≤ k then f k else 0))) := by
      apply Nat.mul_le_mul_left
      apply Finset.sum_le_sum
      intro k _
      split_ifs <;> omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add hloSum hhiSum

noncomputable def subspaceDimensionTail (R : ℕ) (w : ℝ) : ℝ :=
  (Nat.card {S : Submodule (ZMod 2) (Fin R → ZMod 2) //
    w ≤ |(Module.finrank (ZMod 2) S : ℝ) - (R : ℝ) / 2|} : ℝ) /
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2))

theorem subspaceDimension_tail_le (R m : ℕ) :
    subspaceDimensionTail R m ≤ 4 * (1 / 2 : ℝ) ^ m := by
  classical
  let V := Submodule (ZMod 2) (Fin R → ZMod 2)
  let tail (k : ℕ) := k + m ≤ R / 2 ∨ R - R / 2 + m ≤ k
  have htail (k : ℕ) (h : (m : ℝ) ≤ |(k : ℝ) - R / 2|) : tail k := by
    rcases le_abs.mp h with hu | hl
    · right
      have hu' : (R : ℝ) + 2 * m ≤ 2 * k := by linarith
      have : R + 2 * m ≤ 2 * k := by exact_mod_cast hu'
      omega
    · left
      have hl' : 2 * (k : ℝ) + 2 * m ≤ R := by linarith
      have : 2 * k + 2 * m ≤ R := by exact_mod_cast hl'
      omega
  have ha := Nat.card_le_card_of_injective
    (fun S : {S : V // (m : ℝ) ≤ |(Module.finrank (ZMod 2) S : ℝ) - R / 2|} =>
      (⟨S.1, htail _ S.2⟩ : {S : V // tail (Module.finrank (ZMod 2) S)}))
    (by intro a b h; exact Subtype.ext (Subtype.mk.inj h))
  have hc (k) : binaryRankCount R k ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hb := sum_rank_tails_le (binaryRankCount R) R m (twice_rankCount_le_right R)
    (twice_rankCount_le_left R)
  rw [← card_binarySubspace_rank_event R tail] at hb
  have hf := (Nat.mul_le_mul_left (2 ^ m) ha).trans hb
  have hg : 2 ^ m * Nat.card {S : V //
      (m : ℝ) ≤ |(Module.finrank (ZMod 2) S : ℝ) - R / 2|} ≤ 4 * Nat.card V := by
    linarith [hc (R / 2), hc (R - R / 2)]
  have hpos : 0 < (Nat.card V : ℝ) := by exact_mod_cast (Nat.card_pos (α := V))
  unfold subspaceDimensionTail
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ hpos (by positivity)]
  have := Nat.cast_le (α := ℝ).mpr hg
  push_cast at this
  simpa only [mul_comm] using this

open Filter Topology

theorem subspaceDimensionTail_tendsto (rank : ℕ → ℕ) (scale : ℕ → ℝ)
    (hs : Tendsto scale atTop atTop) :
    Tendsto (fun n => subspaceDimensionTail (rank n) (scale n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    apply Filter.Eventually.of_forall
    intro n
    exact ha.trans_le (by unfold subspaceDimensionTail; positivity)
  · intro b hb
    have hz : Tendsto (fun m : ℕ => (4 : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 4
    obtain ⟨m, hm⟩ := (hz.eventually_lt_const hb).exists
    filter_upwards [hs.eventually_ge_atTop (m : ℝ)] with n hn
    apply lt_of_le_of_lt _ ((subspaceDimension_tail_le (rank n) m).trans_lt hm)
    unfold subspaceDimensionTail
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact Nat.card_le_card_of_injective
      (fun S => ⟨S.1, hn.trans S.2⟩) (by intro x y h; exact Subtype.ext (Subtype.mk.inj h))

end Erdos1162
end M55

section M68
open Equiv MulAction
open scoped Pointwise

namespace Erdos1162

theorem exists_setwise_match_of_pGroup_quotient {w p k : ℕ} (hp : p.Prime)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hQ : IsPGroup p (U ⧸ M)) (hk : ¬ p ∣ w.choose k) :
    ∃ s : Set (Fin w), s.ncard = k ∧
      ∀ g : U, ∃ m : M, (m.val : U) • s = g • s := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p U := Sylow.nonempty.some
  let q := QuotientGroup.mk' M
  let S := P.mapSurjective (QuotientGroup.mk'_surjective M)
  have htop : (S : Subgroup (U ⧸ M)) = ⊤ :=
    S.maximal_isPGroup.eq_of_le (hQ.of_injective (⊤ : Subgroup (U ⧸ M)).subtype
      (Subgroup.subtype_injective _)) le_top
  have hmap : (P : Subgroup U).map q = ⊤ := htop
  have hc : ¬ p ∣ Nat.card (Set.powersetCard (Fin w) k) := by
    simpa only [Set.powersetCard.card, Nat.card_fin] using hk
  obtain ⟨s, hs⟩ := P.isPGroup'.nonempty_fixed_point_of_prime_not_dvd_card _ hc
  refine ⟨s, Set.powersetCard.ncard_eq s, ?_⟩
  intro g
  have hqg : q g ∈ (P : Subgroup U).map q := hmap.symm ▸ Subgroup.mem_top _
  obtain ⟨z, hz, he⟩ := hqg
  let a : (P : Subgroup U) := ⟨z, hz⟩
  have ha : (a.val : U) • (s : Set (Fin w)) = s := by
    change a ∈ stabilizer (P : Subgroup U) (s : Set (Fin w))
    rw [← Set.powersetCard.stabilizer_coe]
    exact (mem_fixedPoints.1 hs) a
  have hmem : g * z⁻¹ ∈ M := by
    apply (QuotientGroup.eq_one_iff _).1
    change q (g * z⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  refine ⟨⟨g * z⁻¹, hmem⟩, ?_⟩
  change (g * z⁻¹) • (s : Set (Fin w)) = g • (s : Set (Fin w))
  rw [mul_smul]
  congr 1
  calc
    z⁻¹ • (s : Set (Fin w)) = z⁻¹ • (z • (s : Set (Fin w))) :=
      congrArg (z⁻¹ • ·) ha.symm
    _ = s := inv_smul_smul z _

theorem quotient_has_sylow_pair_comparator {w p : ℕ} (hp : p.Prime)
    (U : Subgroup (Perm (Fin w))) (M : Subgroup U) [M.Normal]
    (hP : IsPreprimitive U (Fin w)) (hU : U ≠ ⊤)
    (hQ : IsPGroup p (U ⧸ M)) (hk : ¬ p ∣ w.choose 2) :
    ∃ (C : Subgroup (Perm (Fin (w - 2)))) (f : C →* U ⧸ M),
      Function.Surjective f := by
  obtain ⟨s, hs, hm⟩ := exists_setwise_match_of_pGroup_quotient hp U M hQ hk
  obtain ⟨x, y, hxy, rfl⟩ := Set.ncard_eq_two.1 hs
  exact quotient_has_unordered_pair_comparator U M hP hU hxy hm

end Erdos1162
end M68

section M74
open MulAction
open scoped Pointwise

namespace Erdos1162

structure LabelledBlockSystem (A Ω X : Type*) [Group A] [MulAction A Ω] [MulAction A X] where

  blockMap : Ω →[A] X

  baseLabel : X

  baseBlock : Set Ω

  baseBlock_eq_preimage : baseBlock = blockMap ⁻¹' {baseLabel}

namespace LabelledBlockSystem

variable {A Ω X : Type*} [Group A] [MulAction A Ω] [MulAction A X]

def ofBlockMap (b : Ω →[A] X) (x₀ : X) : LabelledBlockSystem A Ω X :=
  ⟨b, x₀, b ⁻¹' {x₀}, rfl⟩

variable (S : LabelledBlockSystem A Ω X)

theorem mem_baseBlock_iff {ω : Ω} : ω ∈ S.baseBlock ↔ S.blockMap ω = S.baseLabel := by
  rw [S.baseBlock_eq_preimage]
  rfl

theorem smul_preimage_blockMap (a : A) (x : X) :
    a • (S.blockMap ⁻¹' {x}) = S.blockMap ⁻¹' {a • x} := by
  ext ω
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, map_smul, inv_smul_eq_iff]

theorem isBlock_preimage_blockMap (x : X) : IsBlock A (S.blockMap ⁻¹' {x}) :=
  IsBlock.singleton.preimage S.blockMap

theorem isBlock_baseBlock : IsBlock A S.baseBlock :=
  S.baseBlock_eq_preimage ▸ S.isBlock_preimage_blockMap S.baseLabel

theorem blockMap_surjective [Nonempty Ω] [IsPretransitive A X] :
    Function.Surjective S.blockMap := by
  intro x
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  obtain ⟨a, ha⟩ := exists_smul_eq A (S.blockMap ω) x
  exact ⟨a • ω, by rw [map_smul, ha]⟩

theorem preimage_blockMap_nonempty [Nonempty Ω] [IsPretransitive A X] (x : X) :
    (S.blockMap ⁻¹' {x}).Nonempty :=
  S.blockMap_surjective x

theorem baseBlock_nonempty [Nonempty Ω] [IsPretransitive A X] : S.baseBlock.Nonempty :=
  S.baseBlock_eq_preimage ▸ S.preimage_blockMap_nonempty S.baseLabel

include S in

theorem finite_of_finite_points [Finite Ω] [Nonempty Ω] [IsPretransitive A X] : Finite X :=
  Finite.of_surjective _ S.blockMap_surjective

include S in

theorem finite_of_finite_group [Finite A] [IsPretransitive A X] : Finite X :=
  Finite.of_surjective (· • S.baseLabel) (exists_smul_eq A S.baseLabel)

theorem smul_baseBlock (a : A) : a • S.baseBlock = S.blockMap ⁻¹' {a • S.baseLabel} := by
  rw [S.baseBlock_eq_preimage, smul_preimage_blockMap]

theorem range_preimage_blockMap [IsPretransitive A X] :
    Set.range (fun x => S.blockMap ⁻¹' {x}) = blockSystem A S.baseBlock := by
  ext Δ
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := exists_smul_eq A S.baseLabel x
    exact ⟨a, S.smul_baseBlock a⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a • S.baseLabel, (S.smul_baseBlock a).symm⟩

theorem mem_stabilizer_baseBlock_of_smul_eq {a : A} (ha : a • S.baseLabel = S.baseLabel) :
    a ∈ stabilizer A S.baseBlock := by
  rw [mem_stabilizer_iff, S.smul_baseBlock, ha, ← S.baseBlock_eq_preimage]

theorem stabilizer_baseBlock [Nonempty Ω] [IsPretransitive A X] :
    stabilizer A S.baseBlock = stabilizer A S.baseLabel := by
  ext a
  refine ⟨fun ha => ?_, S.mem_stabilizer_baseBlock_of_smul_eq⟩
  obtain ⟨ω, hω⟩ := S.baseBlock_nonempty
  have haω : a • ω ∈ S.baseBlock := (mem_stabilizer_iff.mp ha) ▸ Set.smul_mem_smul_set hω
  rw [S.mem_baseBlock_iff] at hω haω
  rw [mem_stabilizer_iff, ← hω, ← map_smul, haω, hω]

instance isPretransitive_stabilizer_baseBlock [IsPretransitive A Ω] :
    IsPretransitive (stabilizer A S.baseBlock) S.baseBlock :=
  isPretransitive_stabilizer_of_isBlock S.isBlock_baseBlock

theorem preimage_blockMap_mem_blockSystem [IsPretransitive A X] (x : X) :
    S.blockMap ⁻¹' {x} ∈ blockSystem A S.baseBlock :=
  S.range_preimage_blockMap ▸ ⟨x, rfl⟩

theorem bijective_preimage_blockMap [Nonempty Ω] [IsPretransitive A X] :
    Function.Bijective fun x : X => (⟨S.blockMap ⁻¹' {x},
      S.preimage_blockMap_mem_blockSystem x⟩ : blockSystem A S.baseBlock) := by
  refine ⟨fun x y h => ?_, fun Δ => ?_⟩
  · obtain ⟨ω, hω⟩ := S.preimage_blockMap_nonempty x
    have hxy : S.blockMap ⁻¹' {x} = S.blockMap ⁻¹' {y} := congrArg Subtype.val h
    have hω' : ω ∈ S.blockMap ⁻¹' {y} := hxy ▸ hω
    exact (hω : S.blockMap ω = x).symm.trans hω'
  · have hΔ : (Δ : Set Ω) ∈ Set.range fun x => S.blockMap ⁻¹' {x} := by
      rw [S.range_preimage_blockMap]
      exact Δ.2
    obtain ⟨x, hx⟩ := hΔ
    exact ⟨x, Subtype.ext hx⟩

noncomputable def blockSystemEquiv [Nonempty Ω] [IsPretransitive A X] :
    blockSystem A S.baseBlock ≃ X :=
  (Equiv.ofBijective _ S.bijective_preimage_blockMap).symm

@[simp]
theorem coe_blockSystemEquiv_symm_apply [Nonempty Ω] [IsPretransitive A X] (x : X) :
    (S.blockSystemEquiv.symm x : Set Ω) = S.blockMap ⁻¹' {x} :=
  rfl

theorem blockSystemEquiv_apply_of_mem [Nonempty Ω] [IsPretransitive A X]
    {Δ : blockSystem A S.baseBlock} {ω : Ω} (hω : ω ∈ (Δ : Set Ω)) :
    S.blockSystemEquiv Δ = S.blockMap ω := by
  rw [← Equiv.eq_symm_apply]
  refine (blockContaining_eq_of_mem S.isBlock_baseBlock hω).symm.trans
    (blockContaining_eq_of_mem S.isBlock_baseBlock ?_)
  rw [coe_blockSystemEquiv_symm_apply]
  rfl

theorem blockSystemEquiv_blockContaining [Nonempty Ω] [IsPretransitive A X] (ω : Ω) :
    S.blockSystemEquiv (blockContaining A S.baseBlock ω) = S.blockMap ω := by
  have hω : ω ∈ (S.blockSystemEquiv.symm (S.blockMap ω) : Set Ω) := by
    rw [coe_blockSystemEquiv_symm_apply]
    rfl
  rw [blockContaining_eq_of_mem S.isBlock_baseBlock hω, Equiv.apply_symm_apply]

theorem blockSystemEquiv_smul [Nonempty Ω] [IsPretransitive A X] (a : A)
    (Δ : blockSystem A S.baseBlock) :
    S.blockSystemEquiv (a • Δ) = a • S.blockSystemEquiv Δ := by
  rw [← Equiv.eq_symm_apply]
  apply Subtype.ext
  rw [coe_blockSystemEquiv_symm_apply, ← smul_preimage_blockMap, orbit.coe_smul,
    ← coe_blockSystemEquiv_symm_apply, Equiv.symm_apply_apply]

end LabelledBlockSystem

variable {A Ω : Type*} [Group A] [MulAction A Ω] [IsPretransitive A Ω] {B : Set Ω}

noncomputable def canonicalLabelling (hB : IsBlock A B) (hne : B.Nonempty) :
    LabelledBlockSystem A Ω (blockSystem A B) where
  blockMap := ⟨blockContaining A B, blockContaining_smul hB hne⟩
  baseLabel := blockSystem.baseBlock A B
  baseBlock := B
  baseBlock_eq_preimage := (preimage_blockContaining_baseBlock hB hne).symm

variable (hB : IsBlock A B) (hne : B.Nonempty)

@[simp]
theorem canonicalLabelling_blockMap_apply (ω : Ω) :
    (canonicalLabelling hB hne).blockMap ω = blockContaining A B ω :=
  rfl

@[simp]
theorem canonicalLabelling_baseLabel :
    (canonicalLabelling hB hne).baseLabel = blockSystem.baseBlock A B :=
  rfl

@[simp]
theorem canonicalLabelling_baseBlock : (canonicalLabelling hB hne).baseBlock = B :=
  rfl

theorem stabilizer_canonicalLabelling_baseLabel :
    stabilizer A (canonicalLabelling hB hne).baseLabel = stabilizer A B :=
  blockSystem.stabilizer_baseBlock B

theorem inducedGroup_canonicalLabelling :
    inducedGroup (stabilizer A (canonicalLabelling hB hne).baseBlock)
      (canonicalLabelling hB hne).baseBlock = inducedGroup (stabilizer A B) B :=
  rfl

end Erdos1162
end M74

section M76
namespace Erdos1162

namespace WreathProduct

variable {B Q I Y : Type*} [Group B] [Group Q] [MulAction Q I] [MulAction B Y]

instance imprimitiveSMul : SMul (WreathProduct B Q I) (Y × I) where
  smul w x := (w.left (w.right • x.2) • x.1, w.right • x.2)

theorem smul_def (w : WreathProduct B Q I) (x : Y × I) :
    w • x = (w.left (w.right • x.2) • x.1, w.right • x.2) :=
  rfl

@[simp]
theorem smul_fst (w : WreathProduct B Q I) (x : Y × I) :
    (w • x).1 = w.left (w.right • x.2) • x.1 :=
  rfl

@[simp]
theorem smul_snd (w : WreathProduct B Q I) (x : Y × I) : (w • x).2 = w.right • x.2 :=
  rfl

@[simp]
theorem smul_mk (w : WreathProduct B Q I) (y : Y) (i : I) :
    w • (y, i) = (w.left (w.right • i) • y, w.right • i) :=
  rfl

instance imprimitiveAction : MulAction (WreathProduct B Q I) (Y × I) where
  one_smul x := by simp [smul_def]
  mul_smul w v x := by simp [smul_def, smul_smul]

instance faithfulSMul [Nonempty Y] [FaithfulSMul B Y] [FaithfulSMul Q I] :
    FaithfulSMul (WreathProduct B Q I) (Y × I) where
  eq_of_smul_eq_smul := by
    intro w v h
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hright : w.right = v.right :=
      FaithfulSMul.eq_of_smul_eq_smul fun i => by simpa using congrArg Prod.snd (h (y, i))
    refine ext (fun j => FaithfulSMul.eq_of_smul_eq_smul fun z : Y => ?_) hright
    simpa [hright] using congrArg Prod.fst (h (z, w.right⁻¹ • j))

variable (B Q I Y) in

def toPerm : WreathProduct B Q I →* Equiv.Perm (Y × I) :=
  MulAction.toPermHom (WreathProduct B Q I) (Y × I)

@[simp]
theorem toPerm_apply (w : WreathProduct B Q I) (x : Y × I) : toPerm B Q I Y w x = w • x :=
  rfl

theorem toPerm_injective [Nonempty Y] [FaithfulSMul B Y] [FaithfulSMul Q I] :
    Function.Injective (toPerm B Q I Y) :=
  MulAction.toPerm_injective

variable (B Q) in

def toPermOfNumbering (u : ℕ) [MulAction B (Fin u)] {s : ℕ} (e : I ≃ Fin s) :
    WreathProduct B Q I →* Equiv.Perm (Fin (u * s)) :=
  ((Equiv.prodCongr (Equiv.refl (Fin u)) e).trans finProdFinEquiv).permCongrHom.toMonoidHom.comp
    (toPerm B Q I (Fin u))

theorem toPermOfNumbering_apply (u : ℕ) [MulAction B (Fin u)] {s : ℕ} (e : I ≃ Fin s)
    (w : WreathProduct B Q I) (y : Fin u) (i : I) :
    toPermOfNumbering B Q u e w (finProdFinEquiv (y, e i)) =
      finProdFinEquiv (w.left (w.right • i) • y, e (w.right • i)) := by
  have h : ((Equiv.prodCongr (Equiv.refl (Fin u)) e).trans finProdFinEquiv).symm
      (finProdFinEquiv (y, e i)) = (y, i) := by
    rw [Equiv.symm_apply_eq]
    rfl
  show ((Equiv.prodCongr (Equiv.refl (Fin u)) e).trans finProdFinEquiv)
      (w • ((Equiv.prodCongr (Equiv.refl (Fin u)) e).trans finProdFinEquiv).symm
        (finProdFinEquiv (y, e i))) = _
  rw [h]
  rfl

theorem toPermOfNumbering_injective {u : ℕ} [MulAction B (Fin u)] [FaithfulSMul B (Fin u)]
    [FaithfulSMul Q I] (hu : 0 < u) {s : ℕ} (e : I ≃ Fin s) :
    Function.Injective (toPermOfNumbering B Q u e) := by
  have : Nonempty (Fin u) := ⟨⟨0, hu⟩⟩
  rw [toPermOfNumbering, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact (Equiv.permCongrHom _).injective.comp toPerm_injective

end WreathProduct

end Erdos1162
end M76

section M77
namespace Erdos1162

namespace WreathProduct

variable {A B C Q I : Type*} [Group A] [Group B] [Group C] [Group Q] [MulAction Q I]

def blockStabilizer (ρ : A →* WreathProduct B Q I) (i : I) : Subgroup A :=
  (MulAction.stabilizer Q i).comap (blockProjection.comp ρ)

@[simp]
theorem mem_blockStabilizer {ρ : A →* WreathProduct B Q I} {i : I} {a : A} :
    a ∈ blockStabilizer ρ i ↔ (ρ a).right • i = i :=
  Iff.rfl

def blockCoordinate (ρ : A →* WreathProduct B Q I) (i : I) : blockStabilizer ρ i →* B where
  toFun a := (ρ a).left i
  map_one' := by
    show (ρ 1).left i = 1
    simp
  map_mul' a b := by
    have ha : (ρ a).right⁻¹ • i = i := inv_smul_eq_iff.mpr (mem_blockStabilizer.mp a.2).symm
    show (ρ ((a : A) * (b : A))).left i = (ρ a).left i * (ρ b).left i
    rw [map_mul, mul_left_apply, ha]

@[simp]
theorem blockCoordinate_apply (ρ : A →* WreathProduct B Q I) (i : I) (a : blockStabilizer ρ i) :
    blockCoordinate ρ i a = (ρ a).left i :=
  rfl

def SurjectiveOnBlockStabilizers (ρ : A →* WreathProduct B Q I) : Prop :=
  ∀ i, Function.Surjective (blockCoordinate ρ i)

def map (f : B →* C) : WreathProduct B Q I →* WreathProduct C Q I :=
  SemidirectProduct.map (f.compLeft I) (MonoidHom.id Q) fun _ => MonoidHom.ext fun _ => rfl

@[simp]
theorem map_left_apply (f : B →* C) (w : WreathProduct B Q I) (j : I) :
    (map f w).left j = f (w.left j) :=
  rfl

@[simp]
theorem map_right (f : B →* C) (w : WreathProduct B Q I) : (map f w).right = w.right :=
  rfl

theorem map_injective {f : B →* C} (hf : Function.Injective f) :
    Function.Injective (map f : WreathProduct B Q I →* WreathProduct C Q I) := by
  intro w v h
  have hleft := congrArg SemidirectProduct.left h
  have hright := congrArg SemidirectProduct.right h
  exact ext (fun j => hf (congrFun hleft j)) hright

theorem blockStabilizer_map_comp (f : B →* C) (ρ : A →* WreathProduct B Q I) (i : I) :
    blockStabilizer ((map f).comp ρ) i = blockStabilizer ρ i :=
  Subgroup.ext fun _ => by simp only [mem_blockStabilizer, MonoidHom.comp_apply, map_right]

theorem range_blockCoordinate_map_comp (f : B →* C) (ρ : A →* WreathProduct B Q I) (i : I) :
    (blockCoordinate ((map f).comp ρ) i).range = (blockCoordinate ρ i).range.map f := by
  ext c
  rw [MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨a, rfl⟩
    have ha : (a : A) ∈ blockStabilizer ρ i := by simpa using mem_blockStabilizer.mp a.2
    exact ⟨blockCoordinate ρ i ⟨a, ha⟩, MonoidHom.mem_range.mpr ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hb
    have ha : (a : A) ∈ blockStabilizer ((map f).comp ρ) i := by
      simpa using mem_blockStabilizer.mp a.2
    exact ⟨⟨a, ha⟩, rfl⟩

theorem mem_ker_map {f : B →* C} {w : WreathProduct B Q I} :
    w ∈ (map f).ker ↔ w.right = 1 ∧ ∀ i, w.left i ∈ f.ker := by
  rw [MonoidHom.mem_ker, SemidirectProduct.ext_iff, funext_iff, and_comm]
  exact Iff.rfl

theorem ker_map (f : B →* C) :
    (map f : WreathProduct B Q I →* WreathProduct C Q I).ker =
      (Subgroup.pi Set.univ fun _ : I => f.ker).map SemidirectProduct.inl := by
  ext w
  rw [mem_ker_map, Subgroup.mem_map]
  constructor
  · rintro ⟨hright, hleft⟩
    exact ⟨w.left, (Subgroup.mem_pi _).mpr fun i _ => hleft i, ext (fun _ => rfl) hright.symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨rfl, fun i => (Subgroup.mem_pi _).mp hb i (Set.mem_univ i)⟩

theorem mem_ker_map_comp {f : B →* C} {ρ : A →* WreathProduct B Q I} {k : A} :
    k ∈ ((map f).comp ρ).ker ↔ (ρ k).right = 1 ∧ ∀ i, (ρ k).left i ∈ f.ker := by
  rw [← MonoidHom.comap_ker, Subgroup.mem_comap, mem_ker_map]

theorem ker_map_mk'_comp_subtype (G : Subgroup (WreathProduct B Q I)) (N : Subgroup B)
    [N.Normal] :
    ((map (QuotientGroup.mk' N)).comp G.subtype).ker =
      ((Subgroup.pi Set.univ fun _ : I => N).map SemidirectProduct.inl).subgroupOf G := by
  rw [← MonoidHom.comap_ker, ker_map, QuotientGroup.ker_mk', Subgroup.subgroupOf]

def kernelCoordinate (ρ : A →* WreathProduct B Q I) (f : B →* C) (i : I) :
    ((map f).comp ρ).ker →* f.ker :=
  MonoidHom.codRestrict
    ((blockCoordinate ρ i).comp (Subgroup.inclusion fun _ hk =>
      mem_blockStabilizer.mpr (by rw [(mem_ker_map_comp.mp hk).1, one_smul])))
    f.ker fun k => (mem_ker_map_comp.mp k.2).2 i

@[simp]
theorem coe_kernelCoordinate_apply (ρ : A →* WreathProduct B Q I) (f : B →* C) (i : I)
    (k : ((map f).comp ρ).ker) : (kernelCoordinate ρ f i k : B) = (ρ k).left i :=
  rfl

theorem pi_kernelCoordinate_injective {ρ : A →* WreathProduct B Q I} (hρ : Function.Injective ρ)
    (f : B →* C) : Function.Injective (MonoidHom.pi (kernelCoordinate ρ f)) := by
  intro k l h
  apply Subtype.ext
  apply hρ
  refine ext (fun i => congrArg Subtype.val (congrFun h i)) ?_
  rw [(mem_ker_map_comp.mp k.2).1, (mem_ker_map_comp.mp l.2).1]

theorem conj_eq_inl_of_mem_ker {f : B →* C} {ρ : A →* WreathProduct B Q I} {k : A}
    (hk : k ∈ ((map f).comp ρ).ker) (a : A) :
    ρ (a * k * a⁻¹) = SemidirectProduct.inl fun j =>
      (ρ a).left j * (ρ k).left ((ρ a).right⁻¹ • j) * ((ρ a).left j)⁻¹ := by
  rw [map_mul, map_mul, map_inv]
  exact conj_eq_inl (ρ a) (mem_ker_map_comp.mp hk).1

namespace SurjectiveOnBlockStabilizers

theorem map_comp {ρ : A →* WreathProduct B Q I} (hρ : SurjectiveOnBlockStabilizers ρ)
    {f : B →* C} (hf : Function.Surjective f) : SurjectiveOnBlockStabilizers ((map f).comp ρ) := by
  intro i c
  obtain ⟨b, rfl⟩ := hf c
  obtain ⟨a, rfl⟩ := hρ i b
  have ha : (a : A) ∈ blockStabilizer ((map f).comp ρ) i := by
    simpa using mem_blockStabilizer.mp a.2
  exact ⟨⟨a, ha⟩, rfl⟩

theorem range_subtype {ρ : A →* WreathProduct B Q I} (hρ : SurjectiveOnBlockStabilizers ρ) :
    SurjectiveOnBlockStabilizers ρ.range.subtype := by
  intro i b
  obtain ⟨a, rfl⟩ := hρ i b
  exact ⟨⟨⟨ρ a, MonoidHom.mem_range.mpr ⟨a, rfl⟩⟩,
    mem_blockStabilizer.mpr (mem_blockStabilizer.mp a.2)⟩, rfl⟩

theorem normal_map_range_kernelCoordinate {ρ : A →* WreathProduct B Q I}
    (hρ : SurjectiveOnBlockStabilizers ρ) (f : B →* C) (i : I) :
    ((kernelCoordinate ρ f i).range.map f.ker.subtype).Normal := by
  refine ⟨fun h hh g => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hh
  obtain ⟨k, rfl⟩ := MonoidHom.mem_range.mp hx
  obtain ⟨a, rfl⟩ := hρ i g
  have hka : (a : A) * (k : A) * (a : A)⁻¹ ∈ ((map f).comp ρ).ker :=
    ((map f).comp ρ).normal_ker.conj_mem _ k.2 _
  refine Subgroup.mem_map.mpr
    ⟨kernelCoordinate ρ f i ⟨_, hka⟩, MonoidHom.mem_range.mpr ⟨⟨_, hka⟩, rfl⟩, ?_⟩
  show (ρ ((a : A) * (k : A) * (a : A)⁻¹)).left i =
    (ρ a).left i * (ρ k).left i * ((ρ a).left i)⁻¹
  rw [map_mul, map_mul, map_inv]
  exact conj_left_of_smul_eq (ρ a) (mem_ker_map_comp.mp k.2).1 (mem_blockStabilizer.mp a.2)

theorem normal_range_kernelCoordinate {ρ : A →* WreathProduct B Q I}
    (hρ : SurjectiveOnBlockStabilizers ρ) (f : B →* C) (i : I) :
    (kernelCoordinate ρ f i).range.Normal := by
  have h := (hρ.normal_map_range_kernelCoordinate f i).comap f.ker.subtype
  rwa [Subgroup.comap_map_eq_self_of_injective f.ker.subtype_injective] at h

end SurjectiveOnBlockStabilizers

theorem range_kerLift_map_comp (f : B →* C) (ρ : A →* WreathProduct B Q I) :
    (QuotientGroup.kerLift ((map f).comp ρ)).range = ((map f).comp ρ).range := by
  ext x
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨QuotientGroup.mk a, rfl⟩

@[simp]
theorem right_kerLift_mk (f : B →* C) (ρ : A →* WreathProduct B Q I) (a : A) :
    (QuotientGroup.kerLift ((map f).comp ρ) (QuotientGroup.mk a)).right = (ρ a).right :=
  rfl

end WreathProduct

end Erdos1162
end M77

section M82
namespace Erdos1162

noncomputable def affinePrimeFactorWeight (p : ℕ) : ℝ :=
  if p = 2 then 1/2 else 5/9

theorem affinePrimeFactorWeight_nonneg (p : ℕ) : 0 ≤ affinePrimeFactorWeight p := by
  unfold affinePrimeFactorWeight
  split_ifs <;> norm_num

theorem affinePrimeFactorWeight_le (p : ℕ) : affinePrimeFactorWeight p ≤ 5/9 := by
  unfold affinePrimeFactorWeight
  split_ifs <;> norm_num

theorem prime_character_slope_le_affine_weight {p : ℕ} (hp : p.Prime) :
    Real.logb 2 p/p ≤ affinePrimeFactorWeight p := by
  by_cases h : p = 2
  · subst p
    norm_num [affinePrimeFactorWeight,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  · simpa only [affinePrimeFactorWeight,ite_eq_right h] using prime_character_logb_slope_le hp.two_le

noncomputable def affineWreathOrderBudget (n : ℕ) : ℝ :=
  (n.primeFactorsList.map affinePrimeFactorWeight).sum

theorem affineWreathOrderBudget_nonneg (n : ℕ) : 0 ≤ affineWreathOrderBudget n := by
  unfold affineWreathOrderBudget
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    exact affinePrimeFactorWeight_nonneg p)

@[simp] theorem affineWreathOrderBudget_one : affineWreathOrderBudget 1 = 0 := by
  simp [affineWreathOrderBudget]

theorem affineWreathOrderBudget_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    affineWreathOrderBudget (m*n) = affineWreathOrderBudget m+affineWreathOrderBudget n := by
  unfold affineWreathOrderBudget
  rw [((Nat.perm_primeFactorsList_mul hm hn).map affinePrimeFactorWeight).sum_eq,
    List.map_append,List.sum_append]

theorem affineWreathOrderBudget_prime_pow {p : ℕ} (hp : p.Prime) (d : ℕ) :
    affineWreathOrderBudget (p^d) = affinePrimeFactorWeight p*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,affineWreathOrderBudget_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero,ih,Nat.cast_succ]
    have h : affineWreathOrderBudget p = affinePrimeFactorWeight p := by
      simp [affineWreathOrderBudget,Nat.primeFactorsList_prime hp]
    rw [h]
    ring

theorem affineWreathOrderBudget_mono_of_dvd {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    affineWreathOrderBudget m ≤ affineWreathOrderBudget n := by
  obtain ⟨a,rfl⟩ := h
  rw [affineWreathOrderBudget_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  linarith only [affineWreathOrderBudget_nonneg a]

theorem affineWreathOrderBudget_le_of_le_two_pow {n m : ℕ} (hn : n ≠ 0) (h : n ≤ 2^m) :
    affineWreathOrderBudget n ≤ (5/9:ℝ)*m := by
  have hlen (l : List ℕ) (hl : ∀ p ∈ l, 2 ≤ p) : 2^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hl p (by simp)) (ih fun q hq => hl q (List.mem_cons_of_mem p hq))
  have hprod := hlen n.primeFactorsList (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList hn] at hprod
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hprod.trans h)
  have hsum (l : List ℕ) : (l.map affinePrimeFactorWeight).sum ≤ (5/9:ℝ)*l.length := by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith only [ih,affinePrimeFactorWeight_le p]
  exact (hsum _).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by norm_num))

end Erdos1162
end M82

section M85
open Equiv MulAction

namespace Erdos1162

namespace CyclicBlockCoordinates

variable {X : Type*} {U : Subgroup (Perm X)} {p : ℕ} {I J : Type*}
  (C : CyclicBlockCoordinates U p I)

def reindex (e : I ≃ J) : CyclicBlockCoordinates U p J where
  coordinateEquiv := (e.symm.prodCongr (Equiv.refl _)).trans C.coordinateEquiv
  exists_apply_coordinateEquiv u hu :=
    ⟨fun j => e (C.blockPerm ⟨u, hu⟩ (e.symm j)), fun j => C.displacement ⟨u, hu⟩ (e.symm j),
      fun j a => by simpa using C.apply_coordinateEquiv ⟨u, hu⟩ (e.symm j) a⟩

theorem reindex_coordinateEquiv (e : I ≃ J) (j : J) (a : ZMod p) :
    (C.reindex e).coordinateEquiv (j, a) = C.coordinateEquiv (e.symm j, a) :=
  rfl

theorem reindex_basePoint (e : I ≃ J) (j : J) :
    (C.reindex e).basePoint j = C.basePoint (e.symm j) :=
  rfl

theorem reindex_cyclicSymmetry (e : I ≃ J) :
    (C.reindex e).cyclicSymmetry = C.cyclicSymmetry := by
  ext x
  obtain ⟨⟨j, a⟩, rfl⟩ := (C.reindex e).coordinateEquiv.surjective x
  rw [cyclicSymmetry_coordinateEquiv, reindex_coordinateEquiv, reindex_coordinateEquiv,
    cyclicSymmetry_coordinateEquiv]

private theorem reindex_apply_coordinateEquiv (e : I ≃ J) (u : U) (j : J) (a : ZMod p) :
    (u : Perm X) ((C.reindex e).coordinateEquiv (j, a)) =
      (C.reindex e).coordinateEquiv
        (e (C.blockPerm u (e.symm j)), a + C.displacement u (e.symm j)) := by
  rw [reindex_coordinateEquiv, reindex_coordinateEquiv, Equiv.symm_apply_apply,
    apply_coordinateEquiv]

theorem reindex_blockPerm (e : I ≃ J) (u : U) :
    (C.reindex e).blockPerm u = e.permCongr (C.blockPerm u) := by
  ext j
  rw [((C.reindex e).apply_coordinateEquiv_eq_iff.mp (C.reindex_apply_coordinateEquiv e u j 0)).1,
    permCongr_apply]

theorem reindex_displacement (e : I ≃ J) (u : U) :
    (C.reindex e).displacement u = C.displacement u ∘ e.symm := by
  funext j
  have h :=
    ((C.reindex e).apply_coordinateEquiv_eq_iff.mp (C.reindex_apply_coordinateEquiv e u j 0)).2
  rwa [zero_add, zero_add] at h

theorem reindex_displacement_apply (e : I ≃ J) (u : U) (i : I) :
    (C.reindex e).displacement u (e i) = C.displacement u i := by
  rw [reindex_displacement, Function.comp_apply, Equiv.symm_apply_apply]

theorem reindex_blockKernel (e : I ≃ J) : (C.reindex e).blockKernel = C.blockKernel := by
  ext u
  simp only [mem_blockKernel, reindex_blockPerm, permCongr_apply]
  constructor
  · intro h i
    simpa using h (e i)
  · intro h j
    rw [h, Equiv.apply_symm_apply]

theorem reindex_range_blockPerm (e : I ≃ J) :
    (C.reindex e).blockPerm.range = C.blockPerm.range.map e.permCongrHom.toMonoidHom := by
  rw [← MonoidHom.range_comp]
  congr 1

theorem isPretransitive_reindex_iff (e : I ≃ J) :
    IsPretransitive (C.reindex e).blockPerm.range J ↔ IsPretransitive C.blockPerm.range I := by
  simp only [isPretransitive_range_blockPerm_iff, reindex_blockPerm, permCongr_apply]
  constructor
  · intro h i i'
    obtain ⟨u, hu⟩ := h (e i) (e i')
    exact ⟨u, by simpa using hu⟩
  · intro h j j'
    obtain ⟨u, hu⟩ := h (e.symm j) (e.symm j')
    exact ⟨u, by rw [hu, Equiv.apply_symm_apply]⟩

def moveBasePoints (s : I → ZMod p) : CyclicBlockCoordinates U p I where
  coordinateEquiv :=
    (Equiv.prodShear (Equiv.refl I) fun i => Equiv.addRight (s i)).trans C.coordinateEquiv
  exists_apply_coordinateEquiv u hu :=
    ⟨C.blockPerm ⟨u, hu⟩, fun i => C.displacement ⟨u, hu⟩ i + s i - s (C.blockPerm ⟨u, hu⟩ i),
      fun i a => by
        show u (C.coordinateEquiv (i, a + s i)) =
          C.coordinateEquiv (C.blockPerm ⟨u, hu⟩ i,
            a + (C.displacement ⟨u, hu⟩ i + s i - s (C.blockPerm ⟨u, hu⟩ i)) +
              s (C.blockPerm ⟨u, hu⟩ i))
        rw [C.apply_coordinateEquiv ⟨u, hu⟩]
        congr 2
        abel⟩

theorem moveBasePoints_coordinateEquiv (s : I → ZMod p) (i : I) (a : ZMod p) :
    (C.moveBasePoints s).coordinateEquiv (i, a) = C.coordinateEquiv (i, a + s i) :=
  rfl

theorem moveBasePoints_cyclicSymmetry (s : I → ZMod p) :
    (C.moveBasePoints s).cyclicSymmetry = C.cyclicSymmetry := by
  ext x
  obtain ⟨⟨i, a⟩, rfl⟩ := (C.moveBasePoints s).coordinateEquiv.surjective x
  rw [cyclicSymmetry_coordinateEquiv, moveBasePoints_coordinateEquiv,
    moveBasePoints_coordinateEquiv, cyclicSymmetry_coordinateEquiv, add_right_comm]

theorem moveBasePoints_basePoint (s : I → ZMod p) (i : I) :
    (C.moveBasePoints s).basePoint i = (C.cyclicSymmetry ^ ((s i).cast : ℤ)) (C.basePoint i) := by
  rw [← coordinateEquiv_intCast, ZMod.intCast_zmod_cast]
  show C.coordinateEquiv (i, 0 + s i) = C.coordinateEquiv (i, s i)
  rw [zero_add]

private theorem moveBasePoints_apply_coordinateEquiv (s : I → ZMod p) (u : U) (i : I)
    (a : ZMod p) :
    (u : Perm X) ((C.moveBasePoints s).coordinateEquiv (i, a)) =
      (C.moveBasePoints s).coordinateEquiv
        (C.blockPerm u i, a + (C.displacement u i + s i - s (C.blockPerm u i))) := by
  rw [moveBasePoints_coordinateEquiv, moveBasePoints_coordinateEquiv, apply_coordinateEquiv]
  congr 2
  abel

theorem moveBasePoints_blockPerm (s : I → ZMod p) :
    (C.moveBasePoints s).blockPerm = C.blockPerm := by
  ext u i
  exact ((C.moveBasePoints s).apply_coordinateEquiv_eq_iff.mp
    (C.moveBasePoints_apply_coordinateEquiv s u i 0)).1

theorem moveBasePoints_displacement (s : I → ZMod p) (u : U) (i : I) :
    (C.moveBasePoints s).displacement u i = C.displacement u i + s i - s (C.blockPerm u i) := by
  have h := ((C.moveBasePoints s).apply_coordinateEquiv_eq_iff.mp
    (C.moveBasePoints_apply_coordinateEquiv s u i 0)).2
  rwa [zero_add, zero_add] at h

theorem moveBasePoints_blockKernel (s : I → ZMod p) :
    (C.moveBasePoints s).blockKernel = C.blockKernel := by
  rw [blockKernel, blockKernel, moveBasePoints_blockPerm]

theorem moveBasePoints_displacement_of_mem_blockKernel (s : I → ZMod p) {k : U}
    (hk : k ∈ C.blockKernel) : (C.moveBasePoints s).displacement k = C.displacement k := by
  funext i
  rw [moveBasePoints_displacement, C.mem_blockKernel.mp hk, add_sub_cancel_right]

end CyclicBlockCoordinates

end Erdos1162
end M85

section M88
open MulAction

namespace Erdos1162

section Kernel

variable (G Y : Type*) [Group G] [MulAction G Y]

instance finite_inducedGroup [Finite G] : Finite (inducedGroup G Y) :=
  Finite.of_surjective _ toInducedGroup_surjective

def restrictionKernel : Subgroup G :=
  (toInducedGroup G Y).ker

instance normal_restrictionKernel : (restrictionKernel G Y).Normal :=
  MonoidHom.normal_ker _

variable {G Y}

theorem mem_restrictionKernel {g : G} : g ∈ restrictionKernel G Y ↔ ∀ y : Y, g • y = y := by
  rw [restrictionKernel, MonoidHom.mem_ker, Subtype.ext_iff, Equiv.Perm.ext_iff]
  rfl

theorem smul_eq_of_mem_restrictionKernel {g : G} (hg : g ∈ restrictionKernel G Y) (y : Y) :
    g • y = y :=
  mem_restrictionKernel.mp hg y

variable (G Y)

noncomputable def quotientRestrictionKernelEquiv : G ⧸ restrictionKernel G Y ≃* inducedGroup G Y :=
  QuotientGroup.quotientKerEquivOfSurjective (toInducedGroup G Y) toInducedGroup_surjective

variable {G Y}

@[simp]
theorem quotientRestrictionKernelEquiv_mk (g : G) :
    quotientRestrictionKernelEquiv G Y (g : G ⧸ restrictionKernel G Y) = toInducedGroup G Y g :=
  rfl

end Kernel

variable {G X : Type*} [Group G] [MulAction G X]

@[simp]
theorem val_toInducedGroup_apply (Y : SubMulAction G X) (g : G) (y : Y) :
    (((toInducedGroup G Y g : Equiv.Perm Y) y : Y) : X) = g • (y : X) :=
  rfl

theorem smul_val_eq_of_mem_restrictionKernel {Y : SubMulAction G X} {g : G}
    (hg : g ∈ restrictionKernel G Y) (y : Y) : g • (y : X) = y :=
  congrArg Subtype.val (smul_eq_of_mem_restrictionKernel hg y)

@[simp]
theorem val_restrictionKernel_smul (Y : SubMulAction G X) (k : restrictionKernel G Y)
    (x : ↥Yᶜ) : ((k • x : ↥Yᶜ) : X) = (k : G) • (x : X) :=
  rfl

instance faithfulSMul_restrictionKernel [FaithfulSMul G X] (Y : SubMulAction G X) :
    FaithfulSMul (restrictionKernel G Y) ↥Yᶜ where
  eq_of_smul_eq_smul {k₁ k₂} h := by
    refine Subtype.ext (FaithfulSMul.eq_of_smul_eq_smul fun x : X => ?_)
    by_cases hx : x ∈ Y
    · rw [smul_val_eq_of_mem_restrictionKernel k₁.2 ⟨x, hx⟩,
        smul_val_eq_of_mem_restrictionKernel k₂.2 ⟨x, hx⟩]
    · exact congrArg Subtype.val (h ⟨x, hx⟩)

theorem exists_subMulAction_of_not_isPretransitive (h : ¬IsPretransitive G X) :
    ∃ Y : SubMulAction G X, Nonempty Y ∧ Nonempty ↥Yᶜ := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : X, ∀ g : G, g • x ≠ y := by
    by_contra! h'
    exact h ⟨fun x y => h' x y⟩
  let Y : SubMulAction G X := ⟨orbit G x, fun g z hz => by
    obtain ⟨g', rfl⟩ := hz
    exact ⟨g * g', mul_smul g g' x⟩⟩
  refine ⟨Y, ⟨⟨x, mem_orbit_self x⟩⟩, ⟨⟨y, ?_⟩⟩⟩
  rintro ⟨g, hg⟩
  exact hxy g hg

variable [Finite X]

theorem card_add_card_compl (Y : SubMulAction G X) : Nat.card Y + Nat.card ↥Yᶜ = Nat.card X :=
  Set.ncard_add_ncard_compl (Y : Set X)

theorem card_lt_card_of_nonempty_compl (Y : SubMulAction G X) [Nonempty ↥Yᶜ] :
    Nat.card Y < Nat.card X := by
  rw [← card_add_card_compl Y]
  have := Nat.card_pos (α := ↥Yᶜ)
  omega

theorem card_compl_lt_card_of_nonempty (Y : SubMulAction G X) [Nonempty Y] :
    Nat.card ↥Yᶜ < Nat.card X := by
  rw [← card_add_card_compl Y]
  have := Nat.card_pos (α := Y)
  omega

end Erdos1162
end M88

section M92
namespace Erdos1162

open Subgroup

variable {A B : Type*} [Group A] [Group B]

private lemma map_fst_le_map_fst_inf_ker_snd [Finite A] [Finite B]
    (h : (Nat.card A).Coprime (Nat.card B)) (L : Subgroup (A × B)) :
    L.map (MonoidHom.fst A B) ≤ ((MonoidHom.snd A B).ker ⊓ L).map (MonoidHom.fst A B) := by
  set fA := MonoidHom.fst A B
  set fB := MonoidHom.snd A B

  have hA : Nat.card (L.map fA) * Nat.card (fA.ker ⊓ L : Subgroup (A × B)) = Nat.card L := by
    rw [← relIndex_ker, relIndex_mul_card]
  have hB : Nat.card (L.map fB) * Nat.card (fB.ker ⊓ L : Subgroup (A × B)) = Nat.card L := by
    rw [← relIndex_ker, relIndex_mul_card]

  have hker : fA.ker ⊓ fB.ker = ⊥ := eq_bot_iff.mpr fun x hx =>
    (mem_bot).mpr (Prod.ext (mem_inf.mp hx).1 (mem_inf.mp hx).2)
  have hA₀ : Nat.card ((fB.ker ⊓ L).map fA) = Nat.card (fB.ker ⊓ L : Subgroup (A × B)) := by
    rw [← relIndex_ker, ← relIndex_mul_card (H := fA.ker) (K := fB.ker ⊓ L), ← inf_assoc, hker,
      bot_inf_eq, card_bot, mul_one]
  have hB₀ : Nat.card ((fA.ker ⊓ L).map fB) = Nat.card (fA.ker ⊓ L : Subgroup (A × B)) := by
    rw [← relIndex_ker, ← relIndex_mul_card (H := fB.ker) (K := fA.ker ⊓ L), ← inf_assoc,
      inf_comm fB.ker, hker, bot_inf_eq, card_bot, mul_one]

  obtain ⟨i, hi⟩ : Nat.card (fB.ker ⊓ L : Subgroup (A × B)) ∣ Nat.card (L.map fA) :=
    hA₀ ▸ card_dvd_of_le (map_mono inf_le_right)
  obtain ⟨j, hj⟩ : Nat.card (fA.ker ⊓ L : Subgroup (A × B)) ∣ Nat.card (L.map fB) :=
    hB₀ ▸ card_dvd_of_le (map_mono inf_le_right)

  have hij : i = j := by
    have hpos : 0 < Nat.card (fA.ker ⊓ L : Subgroup (A × B)) *
        Nat.card (fB.ker ⊓ L : Subgroup (A × B)) := Nat.mul_pos Nat.card_pos Nat.card_pos
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    have hL := hA.trans hB.symm
    rw [hi, hj] at hL
    calc i * (Nat.card (fA.ker ⊓ L : Subgroup (A × B)) * Nat.card (fB.ker ⊓ L : Subgroup (A × B)))
        = Nat.card (fB.ker ⊓ L : Subgroup (A × B)) * i *
            Nat.card (fA.ker ⊓ L : Subgroup (A × B)) := by ring
      _ = Nat.card (fA.ker ⊓ L : Subgroup (A × B)) * j *
            Nat.card (fB.ker ⊓ L : Subgroup (A × B)) := hL
      _ = j * (Nat.card (fA.ker ⊓ L : Subgroup (A × B)) *
            Nat.card (fB.ker ⊓ L : Subgroup (A × B))) := by ring
  have hiA : i ∣ Nat.card A := (Dvd.intro_left _ hi.symm).trans (card_subgroup_dvd_card _)
  have hjB : j ∣ Nat.card B := (Dvd.intro_left _ hj.symm).trans (card_subgroup_dvd_card _)
  have hi₁ : i = 1 := Nat.eq_one_of_dvd_coprimes h hiA (hij ▸ hjB)
  refine (eq_of_le_of_card_ge (map_mono inf_le_right) ?_).ge
  rw [hA₀, hi, hi₁, mul_one]

theorem left_factor_mem_of_coprime (h : (Nat.card A).Coprime (Nat.card B)) {L : Subgroup (A × B)}
    {a : A} {b : B} (hab : (a, b) ∈ L) : (a, 1) ∈ L := by
  rcases Nat.eq_zero_or_pos (Nat.card A) with hA | hA
  · 
    rw [hA, Nat.coprime_zero_left] at h
    have : Subsingleton B := (Nat.card_eq_one_iff_unique.mp h).1
    rwa [Subsingleton.elim (1 : B) b]
  rcases Nat.eq_zero_or_pos (Nat.card B) with hB | hB
  · 
    rw [hB, Nat.coprime_zero_right] at h
    have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp h).1
    rw [Subsingleton.elim a 1]
    exact L.one_mem
  have : Finite A := Nat.finite_of_card_ne_zero hA.ne'
  have : Finite B := Nat.finite_of_card_ne_zero hB.ne'
  obtain ⟨x, hx, hxa⟩ := map_fst_le_map_fst_inf_ker_snd h L ⟨(a, b), hab, rfl⟩
  have hx' : x = (a, 1) := Prod.ext hxa (mem_inf.mp hx).1
  exact hx' ▸ (mem_inf.mp hx).2

theorem right_factor_mem_of_coprime (h : (Nat.card A).Coprime (Nat.card B))
    {L : Subgroup (A × B)} {a : A} {b : B} (hab : (a, b) ∈ L) : (1, b) ∈ L := by
  simpa using L.mul_mem (L.inv_mem (left_factor_mem_of_coprime h hab)) hab

theorem prod_map_fst_map_snd_eq_of_coprime (h : (Nat.card A).Coprime (Nat.card B))
    (L : Subgroup (A × B)) :
    (L.map (MonoidHom.fst A B)).prod (L.map (MonoidHom.snd A B)) = L := by

  refine le_antisymm (prod_le_iff.mpr ⟨?_, ?_⟩) (le_prod_iff.mpr ⟨le_rfl, le_rfl⟩)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact left_factor_mem_of_coprime h hx
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact right_factor_mem_of_coprime h hx

instance map_fst_normal (L : Subgroup (A × B)) [L.Normal] :
    (L.map (MonoidHom.fst A B)).Normal :=
  Normal.map inferInstance _ fun a => ⟨(a, 1), rfl⟩

instance map_snd_normal (L : Subgroup (A × B)) [L.Normal] :
    (L.map (MonoidHom.snd A B)).Normal :=
  Normal.map inferInstance _ fun b => ⟨(1, b), rfl⟩

theorem normalGenerationNumber_le_max_of_coprime [Finite A] [Finite B]
    (h : (Nat.card A).Coprime (Nat.card B)) (L : Subgroup (A × B)) [L.Normal] :
    normalGenerationNumber L ≤
      max (normalGenerationNumber (L.map (MonoidHom.fst A B)))
        (normalGenerationNumber (L.map (MonoidHom.snd A B))) := by

  obtain ⟨f, hf⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le
    (N := L.map (MonoidHom.fst A B)) (le_max_left _ _)
  obtain ⟨g, hg⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le
    (N := L.map (MonoidHom.snd A B)) (le_max_right _ _)
  refine normalGenerationNumber_le (f := fun i => (f i, g i)) ?_

  have hfg : ∀ i, (f i, g i) ∈ L := fun i =>
    (prod_map_fst_map_snd_eq_of_coprime h L).le
      (mem_prod.mpr ⟨hf.le (subset_normalClosure (Set.mem_range_self i)),
        hg.le (subset_normalClosure (Set.mem_range_self i))⟩)
  set M := normalClosure (Set.range fun i => (f i, g i))
  refine le_antisymm (normalClosure_le_normal (Set.range_subset_iff.mpr hfg)) ?_

  refine (prod_map_fst_map_snd_eq_of_coprime h L).symm.trans_le
    ((prod_mono ?_ ?_).trans (prod_map_fst_map_snd_eq_of_coprime h M).le)
  · rw [← hf]
    exact normalClosure_le_normal (Set.range_subset_iff.mpr fun i =>
      ⟨(f i, g i), subset_normalClosure (Set.mem_range_self i), rfl⟩)
  · rw [← hg]
    exact normalClosure_le_normal (Set.range_subset_iff.mpr fun i =>
      ⟨(f i, g i), subset_normalClosure (Set.mem_range_self i), rfl⟩)

end Erdos1162
end M92

section M108
namespace Erdos1162

open Subgroup
open scoped IsMulCommutative

section Module

variable {A : Type*} [CommGroup A] {p : ℕ}

def zmodModule (h : ∀ a : A, a ^ p = 1) : Module (ZMod p) (Additive A) :=
  AddCommGroup.zmodModule fun x => by
    rw [← ofMul_toMul x, ← ofMul_pow, h, ofMul_one]

def subgroupZModModule {G : Type*} [Group G] (N : Subgroup G) [IsMulCommutative N]
    (h : ∀ a ∈ N, a ^ p = 1) : Module (ZMod p) (Additive N) :=
  zmodModule fun a => Subtype.ext (by simpa using h a a.2)

end Module

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N] (p : ℕ)
  [Module (ZMod p) (Additive N)]

def conjRepresentation : Representation (ZMod p) G (Additive N) where
  toFun g := (MulEquiv.toAdditive (MulAut.conjNormal g)).toAddMonoidHom.toZModLinearMap p
  map_one' := LinearMap.ext fun v => by
    change Additive.ofMul (MulAut.conjNormal 1 v.toMul) = v
    rw [map_one]
    rfl
  map_mul' g h := LinearMap.ext fun v => by
    change Additive.ofMul (MulAut.conjNormal (g * h) v.toMul) =
      Additive.ofMul (MulAut.conjNormal g (MulAut.conjNormal h v.toMul))
    rw [map_mul]
    rfl

@[simp]
theorem conjRepresentation_apply_eq_ofMul (g : G) (v : Additive N) :
    conjRepresentation N p g v = Additive.ofMul (MulAut.conjNormal g v.toMul) :=
  rfl

theorem coe_toMul_conjRepresentation_apply (g : G) (v : Additive N) :
    ((conjRepresentation N p g v).toMul : G) = g * (v.toMul : G) * g⁻¹ :=
  rfl

theorem conjRepresentation_eq_one_of_mem {g : G} (hg : g ∈ N) : conjRepresentation N p g = 1 := by
  refine LinearMap.ext fun v => Additive.toMul.injective (Subtype.ext ?_)
  change g * (v.toMul : G) * g⁻¹ = v.toMul
  have hc : g * (v.toMul : G) = v.toMul * g :=
    congrArg Subtype.val (mul_comm (⟨g, hg⟩ : N) v.toMul)
  rw [hc, mul_inv_cancel_right]

theorem normalGenerationNumber_le_of_span_eq_top {t : ℕ} (v : Fin t → Additive N)
    (hv : Submodule.span (ZMod p)
      (Set.range fun x : G × Fin t => conjRepresentation N p x.1 (v x.2)) = ⊤) :
    normalGenerationNumber N ≤ t := by
  let f : Fin t → G := fun i => ((v i).toMul : G)
  apply normalGenerationNumber_le (f := f)
  refine le_antisymm (normalClosure_le_normal (Set.range_subset_iff.mpr fun i => (v i).toMul.2))
    fun a ha => ?_

  let W : Submodule (ZMod p) (Additive N) := AddSubgroup.toZModSubmodule p
    { carrier := {w | (w.toMul : G) ∈ normalClosure (Set.range f)}
      toAddSubmonoid.add_mem' := fun {x y} hx hy =>
        show (x.toMul : G) * y.toMul ∈ normalClosure (Set.range f) from mul_mem hx hy
      zero_mem' := show (1 : G) ∈ normalClosure (Set.range f) from one_mem _
      neg_mem' := fun {x} hx =>
        show (x.toMul : G)⁻¹ ∈ normalClosure (Set.range f) from inv_mem hx }
  have hW : Submodule.span (ZMod p)
      (Set.range fun x : G × Fin t => conjRepresentation N p x.1 (v x.2)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨g, i⟩, rfl⟩
    change (((conjRepresentation N p g (v i)).toMul : N) : G) ∈ normalClosure (Set.range f)
    rw [coe_toMul_conjRepresentation_apply]
    exact normalClosure_normal.conj_mem _ (subset_normalClosure (Set.mem_range_self (f := f) i)) g
  have hmem : Additive.ofMul (⟨a, ha⟩ : N) ∈ W := hW (by rw [hv]; exact Submodule.mem_top)
  exact hmem

end Erdos1162
end M108

noncomputable section M122
namespace Erdos1162

open Polynomial

theorem exists_span_range_eq_of_span_range_eq_top {R M : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup M] [Module R M] {r : ℕ} {s : Fin r → M}
    (hs : Submodule.span R (Set.range s) = ⊤) (N : Submodule R M) :
    ∃ t : Fin r → M, Submodule.span R (Set.range t) = N := by
  classical

  let π : (Fin r → R) →ₗ[R] M := Fintype.linearCombination R s
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hs]

  obtain ⟨n, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun R (Fin r)) (N.comap π)
  have hn : n ≤ r := by
    have h := (b.linearIndependent.map' (N.comap π).subtype
      (Submodule.ker_subtype _)).fintype_card_le_finrank
    simpa using h

  let f : (N.comap π) →ₗ[R] M := π ∘ₗ (N.comap π).subtype
  have hspan : Submodule.span R (Set.range (f ∘ b)) = N := by
    rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, LinearMap.range_comp,
      Submodule.range_subtype, Submodule.map_comap_eq_of_surjective hπ]
  refine ⟨Function.extend (Fin.castLE hn) (f ∘ b) 0, le_antisymm ?_ ?_⟩
  · refine (Submodule.span_le.mpr ?_).trans hspan.le
    rintro _ ⟨i, rfl⟩
    by_cases h : ∃ a, Fin.castLE hn a = i
    · obtain ⟨a, rfl⟩ := h
      rw [(Fin.castLE_injective hn).extend_apply]
      exact Submodule.subset_span ⟨a, rfl⟩
    · rw [Function.extend_apply' _ _ _ h]
      exact Submodule.zero_mem _
  · refine hspan.ge.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨Fin.castLE hn a, ?_⟩
    exact (Fin.castLE_injective hn).extend_apply _ _ a

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

theorem SubrepresentationsGeneratedByAtMost.of_aeval_span_eq_top (ρ : Representation k G V)
    (g : G) {r : ℕ} {s : Fin r → Module.AEval' (ρ g)}
    (hs : Submodule.span k[X] (Set.range s) = ⊤) :
    SubrepresentationsGeneratedByAtMost ρ r := by
  intro W

  have hW : W.toSubmodule ∈ (Algebra.lsmul k k V (ρ g)).invtSubmodule :=
    (Module.End.mem_invtSubmodule _).mpr fun v hv => W.apply_mem_toSubmodule g hv
  obtain ⟨t, ht⟩ := exists_span_range_eq_of_span_range_eq_top hs
    (Module.AEval.mapSubmodule k V (ρ g) ⟨W.toSubmodule, hW⟩)
  have htW (i : Fin r) : (Module.AEval'.of (ρ g)).symm (t i) ∈ W.toSubmodule := by
    have hi : t i ∈ Module.AEval.mapSubmodule k V (ρ g) ⟨W.toSubmodule, hW⟩ :=
      ht ▸ Submodule.subset_span ⟨i, rfl⟩
    exact (Module.AEval.mem_mapSubmodule_apply k V (ρ g)).mp hi
  refine GeneratedByAtMost.iff_forall_subrepresentation.mpr
    ⟨fun i => ⟨_, htW i⟩, fun U hU x => ?_⟩

  let S : Submodule k V := U.toSubmodule.map W.toSubmodule.subtype
  have hS : S ∈ (Algebra.lsmul k k V (ρ g)).invtSubmodule := by
    refine (Module.End.mem_invtSubmodule _).mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨W.toRepresentation g u, U.apply_mem_toSubmodule g hu, rfl⟩
  have hle : Module.AEval.mapSubmodule k V (ρ g) ⟨W.toSubmodule, hW⟩ ≤
      Module.AEval.mapSubmodule k V (ρ g) ⟨S, hS⟩ := by
    rw [← ht, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Module.AEval.mem_mapSubmodule_apply]
    exact ⟨_, hU i, rfl⟩
  have hx : Module.AEval'.of (ρ g) x.1 ∈ Module.AEval.mapSubmodule k V (ρ g) ⟨S, hS⟩ :=
    hle ((Module.AEval.mem_mapSubmodule_apply k V (ρ g)).mpr x.2)
  rw [Module.AEval.mem_mapSubmodule_apply] at hx
  obtain ⟨u, hu, hux⟩ := hx
  rwa [show u = x from Subtype.ext hux] at hu

end Erdos1162
end M122

section M142
open Equiv

namespace Erdos1162.TreeSylowEight

def productFastNat (u v : ℕ) : ℕ :=
  let v0 := v &&& 1
  let u1 := (u >>> 1) &&& 3
  let u1' := if v0 == 1 then ((u1 &&& 1) <<< 1) ||| (u1 >>> 1) else u1
  let u2 := (u >>> 3) &&& 15
  let u2a := if v0 == 1 then ((u2 &&& 3) <<< 2) ||| (u2 >>> 2) else u2
  let u2b := if ((v >>> 1) &&& 1) == 1 then (u2a &&& 12) ||| ((u2a &&& 1) <<< 1) ||| ((u2a >>> 1) &&& 1) else u2a
  let u2c := if ((v >>> 2) &&& 1) == 1 then (u2b &&& 3) ||| ((u2b &&& 4) <<< 1) ||| ((u2b >>> 1) &&& 4) else u2b
  (v ^^^ ((u &&& 1) ||| (u1' <<< 1) ||| (u2c <<< 3))) &&& 127

private theorem productFastNat_lt (u v : ℕ) : productFastNat u v < 128 := by
  unfold productFastNat
  exact Nat.and_lt_two_pow _ (n := 7) (by decide)

def product (u v : Fin 128) : Fin 128 :=
  ⟨productFastNat u.val v.val, productFastNat_lt u.val v.val⟩

private theorem productFast_testBit (u v : ℕ) :
    (productFastNat u v).testBit 0 = (v.testBit 0 != u.testBit 0) ∧
    (productFastNat u v).testBit 1 = (v.testBit 1 != u.testBit (1 + (v.testBit 0).toNat)) ∧
    (productFastNat u v).testBit 2 = (v.testBit 2 != u.testBit (1 + (!v.testBit 0).toNat)) ∧
    (productFastNat u v).testBit 3 = (v.testBit 3 != u.testBit (3 + 2 * (v.testBit 0).toNat + (v.testBit 1).toNat)) ∧
    (productFastNat u v).testBit 4 = (v.testBit 4 != u.testBit (3 + 2 * (v.testBit 0).toNat + (!v.testBit 1).toNat)) ∧
    (productFastNat u v).testBit 5 = (v.testBit 5 != u.testBit (3 + 2 * (!v.testBit 0).toNat + (v.testBit 2).toNat)) ∧
    (productFastNat u v).testBit 6 = (v.testBit 6 != u.testBit (3 + 2 * (!v.testBit 0).toNat + (!v.testBit 2).toNat)) := by
  have hv0 : ((v &&& 1) == 1) = v.testBit 0 := by
    cases h : v.testBit 0 <;> simp [Nat.and_one_is_mod, Nat.testBit_zero] at h ⊢ <;> omega
  have hv1 : (((v >>> 1) &&& 1) == 1) = v.testBit 1 := by
    cases h : v.testBit 1 <;> simp [Nat.and_one_is_mod, Nat.testBit_succ, Nat.shiftRight_eq_div_pow, Nat.testBit_zero] at h ⊢ <;> omega
  have hv2 : (((v >>> 2) &&& 1) == 1) = v.testBit 2 := by
    cases h : v.testBit 2 <;> simp [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit] at h ⊢ <;> omega
  unfold productFastNat
  dsimp only
  rw [hv0, hv1, hv2]
  cases h0 : v.testBit 0 <;> cases h1 : v.testBit 1 <;> cases h2 : v.testBit 2 <;>
    simp only [h0, h1, h2, Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true,
      Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Bool.false_eq_true, ↓reduceIte, ge_iff_le] <;>
    simp only [show (1 : ℕ).testBit 0 = true by decide, show (1 : ℕ).testBit 1 = false by decide,
      show (1 : ℕ).testBit 2 = false by decide, show (1 : ℕ).testBit 3 = false by decide,
      show (1 : ℕ).testBit 4 = false by decide, show (1 : ℕ).testBit 5 = false by decide,
      show (1 : ℕ).testBit 6 = false by decide,
      show (3 : ℕ).testBit 0 = true by decide, show (3 : ℕ).testBit 1 = true by decide,
      show (3 : ℕ).testBit 2 = false by decide, show (3 : ℕ).testBit 3 = false by decide,
      show (3 : ℕ).testBit 4 = false by decide, show (3 : ℕ).testBit 5 = false by decide,
      show (3 : ℕ).testBit 6 = false by decide,
      show (4 : ℕ).testBit 0 = false by decide, show (4 : ℕ).testBit 1 = false by decide,
      show (4 : ℕ).testBit 2 = true by decide, show (4 : ℕ).testBit 3 = false by decide,
      show (12 : ℕ).testBit 0 = false by decide, show (12 : ℕ).testBit 1 = false by decide,
      show (12 : ℕ).testBit 2 = true by decide, show (12 : ℕ).testBit 3 = true by decide,
      show (15 : ℕ).testBit 0 = true by decide, show (15 : ℕ).testBit 1 = true by decide,
      show (15 : ℕ).testBit 2 = true by decide, show (15 : ℕ).testBit 3 = true by decide,
      show (15 : ℕ).testBit 4 = false by decide, show (15 : ℕ).testBit 5 = false by decide,
      show (127 : ℕ).testBit 0 = true by decide, show (127 : ℕ).testBit 1 = true by decide,
      show (127 : ℕ).testBit 2 = true by decide, show (127 : ℕ).testBit 3 = true by decide,
      show (127 : ℕ).testBit 4 = true by decide, show (127 : ℕ).testBit 5 = true by decide,
      show (127 : ℕ).testBit 6 = true by decide,
      Nat.reduceLeDiff, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, decide_true, decide_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Bool.false_bne, Bool.true_bne,
      Bool.true_xor, Bool.xor_false, Bool.xor_true, Bool.bne_false, Bool.bne_true,
      and_self, true_and, and_true, show ∀ a b : Bool, (a ^^ b) = (a != b) from fun a b => by cases a <;> cases b <;> rfl]

private theorem bitAction_testBit (w : Fin 128) (x : Fin 8) :
    (bitAction w x).val.testBit 2 = (x.val.testBit 2 != w.val.testBit 0) ∧
    (bitAction w x).val.testBit 1 = (x.val.testBit 1 != w.val.testBit (1 + (x.val.testBit 2).toNat)) ∧
    (bitAction w x).val.testBit 0 = (x.val.testBit 0 != w.val.testBit (3 + x.val / 2)) := by
  unfold bitAction readBit
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    cases (x.val.testBit 2 != w.val.testBit 0) <;>
    cases (x.val.testBit 1 != w.val.testBit (1 + (x.val.testBit 2).toNat)) <;>
    cases (x.val.testBit 0 != w.val.testBit (3 + x.val / 2)) <;> rfl

private theorem bitAction_div_two (w : Fin 128) (x : Fin 8) :
    (bitAction w x).val / 2 =
      2 * (x.val.testBit 2 != w.val.testBit 0).toNat +
      (x.val.testBit 1 != w.val.testBit (1 + (x.val.testBit 2).toNat)).toNat := by
  unfold bitAction readBit
  dsimp only
  cases (x.val.testBit 2 != w.val.testBit 0) <;>
  cases (x.val.testBit 1 != w.val.testBit (1 + (x.val.testBit 2).toNat)) <;>
  cases (x.val.testBit 0 != w.val.testBit (3 + x.val / 2)) <;> rfl

private theorem decode_testBit (f : Fin 8 → Fin 8) :
    (decode f).val.testBit 0 = (f 0).val.testBit 2 ∧
    (decode f).val.testBit 1 = (f 0).val.testBit 1 ∧
    (decode f).val.testBit 2 = (f 4).val.testBit 1 ∧
    (decode f).val.testBit 3 = (f 0).val.testBit 0 ∧
    (decode f).val.testBit 4 = (f 2).val.testBit 0 ∧
    (decode f).val.testBit 5 = (f 4).val.testBit 0 ∧
    (decode f).val.testBit 6 = (f 6).val.testBit 0 := by
  unfold decode readBit
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    cases (f 0).val.testBit 2 <;> cases (f 0).val.testBit 1 <;> cases (f 4).val.testBit 1 <;>
    cases (f 0).val.testBit 0 <;> cases (f 2).val.testBit 0 <;> cases (f 4).val.testBit 0 <;>
    cases (f 6).val.testBit 0 <;> rfl

private theorem product_eq_decode (u v : Fin 128) :
    product u v = decode (fun x => bitAction u (bitAction v x)) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 7
  · have hb := productFast_testBit u.val v.val
    have hd := decode_testBit (fun x => bitAction u (bitAction v x))
    have h0 := bitAction_testBit u (bitAction v 0)
    have h2 := bitAction_testBit u (bitAction v 2)
    have h4 := bitAction_testBit u (bitAction v 4)
    have h6 := bitAction_testBit u (bitAction v 6)
    have hv0 := bitAction_testBit v 0
    have hv2 := bitAction_testBit v 2
    have hv4 := bitAction_testBit v 4
    have hv6 := bitAction_testBit v 6
    have hd0 := bitAction_div_two v 0
    have hd2 := bitAction_div_two v 2
    have hd4 := bitAction_div_two v 4
    have hd6 := bitAction_div_two v 6
    have hf0 : (0 : Fin 8).val = 0 := rfl
    have hf2 : (2 : Fin 8).val = 2 := rfl
    have hf4 : (4 : Fin 8).val = 4 := rfl
    have hf6 : (6 : Fin 8).val = 6 := rfl
    have hbits : (2 : ℕ).testBit 2 = false ∧ (2 : ℕ).testBit 1 = true ∧ (2 : ℕ).testBit 0 = false ∧
      (4 : ℕ).testBit 2 = true ∧ (4 : ℕ).testBit 1 = false ∧ (4 : ℕ).testBit 0 = false ∧
      (6 : ℕ).testBit 2 = true ∧ (6 : ℕ).testBit 1 = true ∧ (6 : ℕ).testBit 0 = false := by decide
    interval_cases k
    · simp [product, hb.1, hd.1, h0.1, hv0.1, hf0]
    · simp only [product, hb.2.1, hd.2.1, h0.2.1, hv0.1, hv0.2.1, hf0]; cases h' : v.val.testBit 0 <;> simp [h']
    · simp only [product, hb.2.2.1, hd.2.2.1, h4.2.1, hv4.1, hv4.2.1, hf4, hbits]; cases h' : v.val.testBit 0 <;> simp [h']
    · simp only [product, hb.2.2.2.1, hd.2.2.2.1, h0.2.2, hv0.2.2, hd0, hf0, hbits]; cases h' : v.val.testBit 0 <;> cases h'' : v.val.testBit 1 <;> simp [h', h'']
    · simp only [product, hb.2.2.2.2.1, hd.2.2.2.2.1, h2.2.2, hv2.2.2, hd2, hf2, hbits]; cases h' : v.val.testBit 0 <;> cases h'' : v.val.testBit 1 <;> simp [h', h'']
    · simp only [product, hb.2.2.2.2.2.1, hd.2.2.2.2.2.1, h4.2.2, hv4.2.2, hd4, hf4, hbits]; cases h' : v.val.testBit 0 <;> cases h'' : v.val.testBit 2 <;> simp [h', h'']
    · simp only [product, hb.2.2.2.2.2.2, hd.2.2.2.2.2.2, h6.2.2, hv6.2.2, hd6, hf6, hbits]; cases h' : v.val.testBit 0 <;> cases h'' : v.val.testBit 2 <;> simp [h', h'']
  · have hpow : 128 ≤ 2 ^ k := (show 128 = 2 ^ 7 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    have hlt1 : (product u v).val < 2 ^ k := (product u v).isLt.trans_le hpow
    have hlt2 : (decode (fun x => bitAction u (bitAction v x))).val < 2 ^ k := (decode _).isLt.trans_le hpow
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem word_product (u v : Fin 128) : word (product u v) = word u * word v := by
  change wordEquiv (product u v) = word u * word v
  apply wordEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  change product u v = decode (action (word u * word v))
  rw [product_eq_decode]
  rw [map_mul]
  congr 1
  funext x
  change bitAction u (bitAction v x) = action (word u) (action (word v) x)
  rw [action_word_eq_bitAction,action_word_eq_bitAction]

theorem bitAction_zero : ∀ x : Fin 8, bitAction 0 x = x := by decide +kernel

theorem word_zero : word 0 = 1 := by
  apply action_injective
  rw [map_one]
  ext x
  rw [action_word_eq_bitAction,bitAction_zero]
  rfl

def inverseFastNat (u : ℕ) : ℕ :=
  let u0 := u &&& 1
  let l1 := (u >>> 1) &&& 3
  let il1 := if u0 == 1 then ((l1 &&& 1) <<< 1) ||| (l1 >>> 1) else l1
  let l2 := (u >>> 3) &&& 15
  let l2a := if u0 == 1 then ((l2 &&& 3) <<< 2) ||| (l2 >>> 2) else l2
  let l2b := if (il1 &&& 1) == 1 then (l2a &&& 12) ||| ((l2a &&& 1) <<< 1) ||| ((l2a >>> 1) &&& 1) else l2a
  let l2c := if ((il1 >>> 1) &&& 1) == 1 then (l2b &&& 3) ||| ((l2b &&& 4) <<< 1) ||| ((l2b >>> 1) &&& 4) else l2b
  (u0 ||| (il1 <<< 1) ||| (l2c <<< 3)) &&& 127

def inverse (u : Fin 128) : Fin 128 :=
  ⟨inverseFastNat u.val, by unfold inverseFastNat; exact Nat.and_lt_two_pow _ (n := 7) (by decide)⟩

set_option maxHeartbeats 1000000 in
theorem product_inverse : ∀ u : Fin 128, product u (inverse u) = 0 := by decide +kernel

theorem word_inverse (u : Fin 128) : word (inverse u) = (word u)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right (a := word u)
  rw [← word_product,product_inverse,word_zero]

theorem conjugate_into (K : Subgroup (Perm (Fin 8))) (hK : IsPGroup 2 K) :
    ∃ p : Perm (Fin 8), K.map ((MulAut.conj p).toMonoidHom) ≤ action.range := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P,hP⟩ := hK.exists_le_sylow
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq (Perm (Fin 8)) P sylow
  use g
  have hs : (sylow : Subgroup (Perm (Fin 8))) = action.range := rfl
  rw [← hs,← hg,Sylow.coe_subgroup_smul,Subgroup.pointwise_smul_def]
  exact Subgroup.map_mono hP

structure Element where
  val : Fin 128
  deriving DecidableEq

def elementLabel : Element ≃ Fin 128 where
  toFun := Element.val
  invFun := Element.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype Element := Fintype.ofEquiv (Fin 128) elementLabel.symm

instance : Group Element where
  one := ⟨0⟩
  mul u v := ⟨product u.val v.val⟩
  inv u := ⟨inverse u.val⟩
  mul_assoc u v w := by
    apply elementLabel.injective
    apply wordEquiv.injective
    change word (product (product u.val v.val) w.val) =
      word (product u.val (product v.val w.val))
    simp only [word_product,mul_assoc]
  one_mul u := by
    apply elementLabel.injective
    apply wordEquiv.injective
    change word (product 0 u.val) = word u.val
    rw [word_product,word_zero,one_mul]
  mul_one u := by
    apply elementLabel.injective
    apply wordEquiv.injective
    change word (product u.val 0) = word u.val
    rw [word_product,word_zero,mul_one]
  inv_mul_cancel u := by
    apply elementLabel.injective
    apply wordEquiv.injective
    change word (product (inverse u.val) u.val) = word 0
    rw [word_product,word_inverse,word_zero,inv_mul_cancel]

def elementEquiv : Element ≃* W where
  toEquiv := elementLabel.trans wordEquiv
  map_mul' u v := word_product u.val v.val

theorem element_isPGroup : IsPGroup 2 Element := by
  apply IsPGroup.of_card (n := 7)
  rw [Nat.card_congr elementLabel,Nat.card_fin]
  decide +kernel

end Erdos1162.TreeSylowEight
end M142

section M149
namespace Erdos1162.BinaryPermutationGeneration

def shift {G I : Type*} [Group G] [MulAction G I] (g : G) :
    Module.End (ZMod 2) (I → ZMod 2) where
  toFun v i := v (g⁻¹ • i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem shift_apply {G I : Type*} [Group G] [MulAction G I]
    (g : G) (v : I → ZMod 2) (i : I) : shift g v i = v (g⁻¹ • i) := rfl

def Stable (G : Type*) {I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) : Prop :=
  ∀ (g : G) (v) (_ : v ∈ M), shift g v ∈ M

def Generated (G : Type*) {I : Type*} [Group G] [MulAction G I]
    (M : Submodule (ZMod 2) (I → ZMod 2)) (n : ℕ) : Prop :=
  ∃ a : Fin n → M,
    Submodule.span (ZMod 2) (Set.range fun gi : G × Fin n => shift gi.1 (a gi.2).val) = M

theorem Generated.mono {G I : Type*} [Group G] [MulAction G I]
    {M : Submodule (ZMod 2) (I → ZMod 2)} (hM : Stable G M)
    {n m : ℕ} (hnm : n ≤ m) (h : Generated G M n) : Generated G M m := by
  obtain ⟨a,ha⟩ := h
  let b (i : Fin m) : M := if hi : i.val < n then a ⟨i.val,hi⟩ else 0
  refine ⟨b, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨⟨g,i⟩,rfl⟩
    exact hM g _ (b i).property
  · apply ha.ge.trans
    apply Submodule.span_mono
    rintro _ ⟨⟨g,i⟩,rfl⟩
    refine ⟨(g,i.castLE hnm),?_⟩
    simp [b,i.isLt]

theorem Generated.of_subgroup {G I : Type*} [Group G] [MulAction G I]
    (K : Subgroup G) {M : Submodule (ZMod 2) (I → ZMod 2)} {n : ℕ}
    (hM : Stable G M) (h : Generated K M n) : Generated G M n := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨⟨g,i⟩,rfl⟩
    exact hM g _ (a i).property
  · apply ha.ge.trans
    apply Submodule.span_mono
    rintro _ ⟨⟨g,i⟩,rfl⟩
    exact ⟨(g.val,i),rfl⟩

end Erdos1162.BinaryPermutationGeneration
end M149

section M162
open scoped commutatorElement

namespace Erdos1162

variable {G : Type*} [Group G]

def relativeBurnsideDefects (N : Subgroup G) : Set G :=
  Set.range (fun x : G × N => ⁅x.1, (x.2 : G)⁆) ∪ Set.range (fun x : N => (x : G) ^ 2)

theorem relativeBurnsideDefects_subset (N : Subgroup G) [N.Normal] :
    relativeBurnsideDefects N ⊆ N := by
  rintro _ (⟨⟨g, n⟩, rfl⟩ | ⟨n, rfl⟩)
  · exact Subgroup.commutator_le_right ⊤ N
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) n.property)
  · exact N.pow_mem n.property 2

private theorem minimal_normal_le_center_and_card_eq [Finite G] {p : ℕ} [Fact p.Prime]
    (hG : IsPGroup p G) (H : Subgroup G) [H.Normal] (hne : H ≠ ⊥)
    (hmin : ∀ (A : Subgroup G) [A.Normal], A ≤ H → A ≠ ⊥ → A = H) :
    H ≤ Subgroup.center G ∧ Nat.card H = p := by
  let : Group.IsNilpotent G := hG.isNilpotent
  let K := H ⊓ Subgroup.center G
  have hK : K ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hne
  have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp
    (K.one_lt_card_iff_ne_bot.mpr hK)
  have hdvd : p ∣ Nat.card K :=
    (hG.to_subgroup K).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have horder : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans hx
  have hpowH : Subgroup.zpowers (x : G) ≤ H := Subgroup.zpowers_le.mpr x.property.1
  have hpowC : Subgroup.zpowers (x : G) ≤ Subgroup.center G :=
    Subgroup.zpowers_le.mpr x.property.2
  have : (Subgroup.zpowers (x : G)).Normal := Subgroup.normal_of_le_center hpowC
  have hpow : Subgroup.zpowers (x : G) = H := hmin _ hpowH
    (Subgroup.zpowers_ne_bot.mpr fun h => (Fact.out (p := p.Prime)).ne_one
      (horder.symm.trans (orderOf_eq_one_iff.mpr h)))
  rw [← hpow, Nat.card_zpowers, horder]
  exact ⟨hpowC, rfl⟩

theorem maximal_normal_quotient_central_card_two [Finite G] (hG : IsPGroup 2 G)
    (M N : Subgroup G) [M.Normal] [N.Normal] (hMN : M < N)
    (hmax : ∀ (A : Subgroup G) [A.Normal], M ≤ A → A < N → A ≤ M) :
    N.map (QuotientGroup.mk' M) ≤ Subgroup.center (G ⧸ M) ∧
      Nat.card (N.map (QuotientGroup.mk' M)) = 2 := by
  let f := QuotientGroup.mk' M
  let H := N.map f
  have hsur : Function.Surjective f := QuotientGroup.mk'_surjective M
  have hker : f.ker = M := QuotientGroup.ker_mk' M
  have : H.Normal := (inferInstance : N.Normal).map f hsur
  have hpre : H.comap f = N := Subgroup.comap_map_eq_self (hker.symm ▸ hMN.le)
  have hH : H ≠ ⊥ := by
    intro he
    apply hMN.ne
    rw [← hpre, he, MonoidHom.comap_bot, hker]
  have hmin (A : Subgroup (G ⧸ M)) [A.Normal] (hA : A ≤ H) (hne : A ≠ ⊥) :
      A = H := by
    have hmap : (A.comap f).map f = A := Subgroup.map_comap_eq_self_of_surjective hsur A
    have hMA : M ≤ A.comap f := hker.ge.trans (f.ker_le_comap A)
    have hAN : A.comap f ≤ N := hpre ▸ Subgroup.comap_mono hA
    by_contra hneH
    have hlt : A.comap f < N := lt_of_le_of_ne hAN fun heq =>
      hneH (hmap.symm.trans (congrArg (Subgroup.map f) heq))
    have hle : A.comap f ≤ M := hmax _ hMA hlt
    have hbot : M.map f = ⊥ := (Subgroup.map_eq_bot_iff M).mpr hker.ge
    apply hne
    rw [← hmap, ← hbot]
    exact le_antisymm (Subgroup.map_mono hle) (Subgroup.map_mono hMA)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact minimal_normal_le_center_and_card_eq (hG.to_quotient M) H hH hmin

theorem normalClosure_eq_iff_union_relativeBurnsideDefects [Finite G] (hG : IsPGroup 2 G)
    {N : Subgroup G} [N.Normal] {s : Set G} (hs : s ⊆ N) :
    Subgroup.normalClosure s = N ↔
      Subgroup.normalClosure (s ∪ relativeBurnsideDefects N) = N := by
  constructor
  · intro h
    rw [Subgroup.normalClosure_union, h, sup_eq_left]
    exact Subgroup.normalClosure_le_normal (relativeBurnsideDefects_subset N)
  · intro h
    have hle : Subgroup.normalClosure s ≤ N := Subgroup.normalClosure_le_normal hs
    by_contra hne
    obtain ⟨M, hCM, hM⟩ := Finite.exists_le_maximal
      (p := fun A : Subgroup G => A.Normal ∧ A < N)
      ⟨inferInstance, lt_of_le_of_ne hle hne⟩
    let : M.Normal := hM.1.1
    obtain ⟨hcenter, hcard⟩ := maximal_normal_quotient_central_card_two hG M N hM.1.2
      (fun _ hA hMA hAN => hM.2 ⟨hA, hAN⟩ hMA)
    let f := QuotientGroup.mk' M
    have hdef : relativeBurnsideDefects N ⊆ M := by
      rintro _ (⟨⟨g, n⟩, rfl⟩ | ⟨n, rfl⟩)
      · refine (QuotientGroup.eq_one_iff _).mp ?_
        change f ⁅g, (n : G)⁆ = 1
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact Subgroup.mem_center_iff.mp (hcenter (Subgroup.mem_map_of_mem f n.property)) (f g)
      · refine (QuotientGroup.eq_one_iff _).mp ?_
        change f ((n : G) ^ 2) = 1
        let x : N.map f := ⟨f n, Subgroup.mem_map_of_mem f n.property⟩
        have hx : x ^ 2 = 1 := hcard ▸ pow_card_eq_one' (x := x)
        rw [map_pow]
        exact congrArg Subtype.val hx
    have hNM : N ≤ M := h ▸ Subgroup.normalClosure_le_normal
      (Set.union_subset (Subgroup.subset_normalClosure.trans hCM) hdef)
    exact hM.1.2.not_ge hNM

theorem normalGen_le_of_relativeBurnside_tuple {G : Type} [Group G] [Finite G]
    (hG : IsPGroup 2 G)
    {N : Subgroup G} [N.Normal] {t : ℕ} (x : Fin t → N)
    (hx : Subgroup.normalClosure (Set.range (fun i => (x i : G)) ∪
      relativeBurnsideDefects N) = N) : normalGenerationNumber N ≤ t := by
  apply normalGenerationNumber_le (f := fun i => (x i : G))
  exact (normalClosure_eq_iff_union_relativeBurnsideDefects hG
    (Set.range_subset_iff.mpr fun i => (x i).property)).mpr hx

end Erdos1162
end M162

section M187
namespace Erdos1162

open Subgroup

variable {t : ℕ} {A : Fin t → Type*} [∀ k, Group (A k)]

def supportFiltration (S : Subgroup (∀ k, A k)) (m : ℕ) : Subgroup S :=
  supportedSubgroup S {k | (k : ℕ) < m}

instance supportFiltration_normal (S : Subgroup (∀ k, A k)) (m : ℕ) :
    (supportFiltration S m).Normal :=
  supportedSubgroup_normal S _

theorem mem_supportFiltration {S : Subgroup (∀ k, A k)} {m : ℕ} {s : S} :
    s ∈ supportFiltration S m ↔ ∀ k : Fin t, m ≤ k → (s : ∀ k, A k) k = 1 := by
  simp [supportFiltration, mem_supportedSubgroup]

@[simp]
theorem supportFiltration_zero (S : Subgroup (∀ k, A k)) : supportFiltration S 0 = ⊥ := by
  ext s
  rw [mem_supportFiltration, mem_bot]
  constructor
  · intro h
    exact Subtype.ext (funext fun k => h k (Nat.zero_le _))
  · rintro rfl k -
    rfl

theorem supportFiltration_eq_top_of_le (S : Subgroup (∀ k, A k)) {m : ℕ} (hm : t ≤ m) :
    supportFiltration S m = ⊤ := by
  ext s
  simp only [mem_supportFiltration, mem_top, iff_true]
  intro k hk
  exact absurd k.2 (by omega)

theorem supportFiltration_mono (S : Subgroup (∀ k, A k)) : Monotone (supportFiltration S) :=
  fun _ _ hm => supportedSubgroup_mono S fun _ hk => lt_of_lt_of_le hk hm

theorem supportFiltration_le_succ (S : Subgroup (∀ k, A k)) (m : ℕ) :
    supportFiltration S m ≤ supportFiltration S (m + 1) :=
  supportFiltration_mono S m.le_succ

theorem supportFiltration_succ_inf_ker (S : Subgroup (∀ k, A k)) (k : Fin t) :
    supportFiltration S (k + 1) ⊓ (coordinateProjection S k).ker = supportFiltration S k := by
  ext s
  simp only [mem_inf, mem_supportFiltration, MonoidHom.mem_ker, coordinateProjection_apply]
  constructor
  · rintro ⟨h, hk⟩ j hj
    rcases hj.eq_or_lt with hj | hj
    · rwa [← Fin.ext hj]
    · exact h j hj
  · intro h
    exact ⟨fun j hj => h j (by omega), h k le_rfl⟩

def tableauEntry (S : Subgroup (∀ k, A k)) (k j : Fin t) : Subgroup (A j) :=
  (supportFiltration S (k + 1)).map (coordinateProjection S j)

theorem tableauEntry_eq_imageOver (S : Subgroup (∀ k, A k)) (k j : Fin t) :
    tableauEntry S k j = imageOver S j {i | (i : ℕ) < k + 1} :=
  rfl

theorem card_tableauEntry_eq_one_of_lt (S : Subgroup (∀ k, A k)) {k j : Fin t} (hkj : k < j) :
    Nat.card (tableauEntry S k j) = 1 := by
  have : tableauEntry S k j = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨s, hs, rfl⟩
    exact mem_supportFiltration.mp hs j (by rw [Fin.lt_def] at hkj; omega)
  rw [this, card_bot]

def leadingImage (S : Subgroup (∀ k, A k)) (k : Fin t) : Subgroup (A k) :=
  tableauEntry S k k

theorem leadingImage_eq_map (S : Subgroup (∀ k, A k)) (k : Fin t) :
    leadingImage S k = (supportFiltration S (k + 1)).map (coordinateProjection S k) :=
  rfl

theorem IsSubdirect.normal_leadingImage {S : Subgroup (∀ k, A k)} (hS : IsSubdirect S)
    (k : Fin t) :
    (leadingImage S k).Normal :=
  imageOver_normal (hS k) _

theorem card_supportFiltration_succ (S : Subgroup (∀ k, A k)) (k : Fin t) :
    Nat.card (supportFiltration S (k + 1)) =
      Nat.card (supportFiltration S k) * Nat.card (leadingImage S k) := by
  let f := (coordinateProjection S k).domRestrict (supportFiltration S (k + 1))
  have hker : Nat.card f.ker = Nat.card (supportFiltration S k) := by
    rw [MonoidHom.ker_domRestrict, ← inf_subgroupOf_right, inf_comm,
      supportFiltration_succ_inf_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (supportFiltration_le_succ S k)).toEquiv
  rw [← hker, leadingImage_eq_map, ← MonoidHom.domRestrict_range, card_ker_mul_card_range]

theorem card_supportFiltration (S : Subgroup (∀ k, A k)) (m : ℕ) :
    Nat.card (supportFiltration S m) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin t => (j : ℕ) < m), Nat.card (leadingImage S j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < t
    · have hs : Finset.univ.filter (fun j : Fin t => (j : ℕ) < m + 1) =
          Finset.cons ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin t => (j : ℕ) < m)) (by simp) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_cons, Fin.ext_iff]
        omega
      rw [hs, Finset.prod_cons, mul_comm, ← ih]
      exact card_supportFiltration_succ S ⟨m, hm⟩
    · have hs : Finset.univ.filter (fun j : Fin t => (j : ℕ) < m + 1) =
          Finset.univ.filter (fun j : Fin t => (j : ℕ) < m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hs, ← ih, supportFiltration_eq_top_of_le S (by omega),
        supportFiltration_eq_top_of_le S (by omega)]

theorem normalClosure_eq_top_of_leadingImage_le {S : Subgroup (∀ k, A k)} (hS : IsSubdirect S)
    {X : Set S}
    (hX : ∀ k : Fin t, leadingImage S k ≤
      normalClosure (coordinateProjection S k '' (X ∩ supportFiltration S (k + 1)))) :
    normalClosure X = ⊤ := by
  suffices h : ∀ m, supportFiltration S m ≤ normalClosure X by
    rw [eq_top_iff, ← supportFiltration_eq_top_of_le S le_rfl]
    exact h t
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < t
    · let k : Fin t := ⟨m, hm⟩
      have hM : (normalClosure X ⊓ supportFiltration S (k + 1)).Normal := inferInstance
      have := hM.map _ (hS k)

      have hLk : leadingImage S k ≤
          (normalClosure X ⊓ supportFiltration S (k + 1)).map (coordinateProjection S k) := by
        refine (hX k).trans (normalClosure_le_normal ?_)
        rintro _ ⟨x, ⟨hxX, hxk⟩, rfl⟩
        exact mem_map_of_mem _ ⟨subset_normalClosure hxX, hxk⟩
      intro s hs
      obtain ⟨y, hy, hys⟩ := hLk (mem_map_of_mem _ hs)
      obtain ⟨hyX, hyk⟩ := mem_inf.mp hy

      have hys' : y⁻¹ * s ∈ supportFiltration S k := by
        rw [← supportFiltration_succ_inf_ker]
        exact mem_inf.mpr ⟨mul_mem (inv_mem hyk) hs, by rw [MonoidHom.mem_ker, map_mul, map_inv,
          hys, inv_mul_cancel]⟩
      simpa using mul_mem hyX (ih hys')
    · rw [supportFiltration_eq_top_of_le S (not_lt.mp hm)] at ih
      exact le_top.trans ih

end Erdos1162
end M187

section M193
open MulAction

namespace Erdos1162

def elementaryEightWord (v : Fin 3 → ZMod 2) : BitVec 3 :=
  BitVec.ofNat 3 ((v 0).val + 2 * (v 1).val + 4 * (v 2).val)

def elementaryEightVector (b : BitVec 3) : Fin 3 → ZMod 2 :=
  fun i => (b.getLsbD i.val).toNat

theorem elementaryEightVector_word : ∀ v, elementaryEightVector (elementaryEightWord v) = v := by
  decide +kernel

theorem elementaryEightWord_vector : ∀ b, elementaryEightWord (elementaryEightVector b) = b := by
  decide +kernel

theorem elementaryEightWord_add : ∀ v w : Fin 3 → ZMod 2,
    elementaryEightWord (v+w) = elementaryEightWord v ^^^ elementaryEightWord w := by
  decide +kernel

def elementaryEightWordEquiv : (Fin 3 → ZMod 2) ≃ BitVec 3 :=
  ⟨elementaryEightWord,elementaryEightVector,elementaryEightVector_word,elementaryEightWord_vector⟩

theorem elementaryEight_xor_chart
    {G X : Type} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] (x₀ : X) (hcard : Nat.card X = 8) (hsq : ∀ g : G, g^2 = 1) :
    ∃ (e : X ≃ BitVec 3) (c : G → BitVec 3), Function.Surjective c ∧
      ∀ g x, e (g • x) = c g ^^^ e x := by
  obtain ⟨e,c,h⟩ := elementaryBinary_action_chart x₀ 3 hcard hsq
  refine ⟨e.trans elementaryEightWordEquiv,fun g => elementaryEightWord (c g).toAdd,?_,?_⟩
  · intro b
    obtain ⟨g,hg⟩ := c.surjective (Multiplicative.ofAdd (elementaryEightVector b))
    refine ⟨g,?_⟩
    change elementaryEightWord (c g).toAdd = b
    rw [hg]
    exact elementaryEightWord_vector b
  · intro g x
    change elementaryEightWord (e (g • x)) = elementaryEightWord (c g).toAdd ^^^ elementaryEightWord (e x)
    rw [h,elementaryEightWord_add]

end Erdos1162
end M193

section M216
namespace Erdos1162.ElementaryEightModule

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow0 : SeedRow := ⟨1, ![0, 0, 0], []⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow1 : SeedRow := ⟨57896044618658097711785492504343953926634992332820282019728792003956564819969, ![255, 0, 0], [(255, 1)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow2 : SeedRow := ⟨57896044618658097711785492504345381174327698333266159513001582346987450138625, ![105, 0, 0], [(105, 1), (150, 8)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow3 : SeedRow := ⟨57896044618658097711785492504355371908176640016939350708397305571034439614465, ![102, 0, 0], [(102, 1), (153, 8)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow4 : SeedRow := ⟨57896044618658097711785492551112006321223885715339434606689134013221305319425, ![90, 0, 0], [(90, 1), (165, 8)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow5 : SeedRow := ⟨57896044618658097711785494000921630553479580573393589406828831799765079425025, ![85, 0, 0], [(85, 1), (170, 8)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow6 : SeedRow := ⟨57896044618658097762002306387437400037321307718481613348548788481173447770113, ![60, 0, 0], [(60, 1), (195, 64)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow7 : SeedRow := ⟨57896044618658123422794200648188362598028469791421922374976694780441743327233, ![51, 0, 0], [(51, 1), (204, 64)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b216_0 :
    (regularRow0.check = true) ∧
    (regularRow1.check = true) ∧
    (regularRow2.check = true) ∧
    (regularRow3.check = true) ∧
    (regularRow4.check = true) ∧
    (regularRow5.check = true) ∧
    (regularRow6.check = true) ∧
    (regularRow7.check = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularRow0_checked : regularRow0.check = true := dk_b216_0.1
abbrev regularRow1_checked : regularRow1.check = true := dk_b216_0.2.1
abbrev regularRow2_checked : regularRow2.check = true := dk_b216_0.2.2.1
abbrev regularRow3_checked : regularRow3.check = true := dk_b216_0.2.2.2.1
abbrev regularRow4_checked : regularRow4.check = true := dk_b216_0.2.2.2.2.1
abbrev regularRow5_checked : regularRow5.check = true := dk_b216_0.2.2.2.2.2.1
abbrev regularRow6_checked : regularRow6.check = true := dk_b216_0.2.2.2.2.2.2.1
abbrev regularRow7_checked : regularRow7.check = true := dk_b216_0.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow8 : SeedRow := ⟨57897811465722876096115075801844696845150819816717157638686913610157857472513, ![15, 0, 0], [(15, 1), (240, 4096)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow9 : SeedRow := ⟨57896044618658097762002306434216870413451848785119834624177644057516063064065, ![60, 90, 0], [(60, 1), (90, 2), (165, 16)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow10 : SeedRow := ⟨57896044618658097762002307884016503911858601959500798228921618620012847693825, ![60, 85, 0], [(60, 1), (85, 2), (170, 16)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow11 : SeedRow := ⟨57896044618658123422794200694957842240310069174386952455209827132737369145345, ![51, 90, 0], [(51, 1), (90, 2), (165, 16)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow12 : SeedRow := ⟨57896044618658123422794202144777457206414705716114298450745248143328132726785, ![51, 85, 0], [(51, 1), (85, 2), (170, 16)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow13 : SeedRow := ⟨57897811465722876096115075801857542074385173501282103820628217520266617585665, ![15, 102, 0], [(15, 1), (102, 2), (153, 16)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow14 : SeedRow := ⟨57897811465722876096115077345190425866584301439809617612747295415231112577025, ![15, 85, 0], [(15, 1), (85, 2), (170, 16)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow15 : SeedRow := ⟨57897811465722901857340597828782551627230612660980129322754812863859918929921, ![15, 51, 0], [(15, 1), (51, 2), (204, 128)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b216_1 :
    (regularRow8.check = true) ∧
    (regularRow9.check = true) ∧
    (regularRow10.check = true) ∧
    (regularRow11.check = true) ∧
    (regularRow12.check = true) ∧
    (regularRow13.check = true) ∧
    (regularRow14.check = true) ∧
    (regularRow15.check = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularRow8_checked : regularRow8.check = true := dk_b216_1.1
abbrev regularRow9_checked : regularRow9.check = true := dk_b216_1.2.1
abbrev regularRow10_checked : regularRow10.check = true := dk_b216_1.2.2.1
abbrev regularRow11_checked : regularRow11.check = true := dk_b216_1.2.2.2.1
abbrev regularRow12_checked : regularRow12.check = true := dk_b216_1.2.2.2.2.1
abbrev regularRow13_checked : regularRow13.check = true := dk_b216_1.2.2.2.2.2.1
abbrev regularRow14_checked : regularRow14.check = true := dk_b216_1.2.2.2.2.2.2.1
abbrev regularRow15_checked : regularRow15.check = true := dk_b216_1.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow16 : SeedRow := ⟨57896044672579662261654335435694508282052354954796628617839430880990104387585, ![30, 0, 0], [(30, 1), (45, 8), (75, 64), (135, 512)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow17 : SeedRow := ⟨57896044726498732843699940405300834991611974627454136192837269493045090320385, ![29, 0, 0], [(29, 1), (46, 8), (71, 64), (139, 512)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow18 : SeedRow := ⟨57896045050122556728081293347329274355556828548907725007126032878552884445185, ![27, 0, 0], [(27, 1), (39, 8), (78, 64), (141, 512)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow19 : SeedRow := ⟨57896048070373769491417295362101480869679047472698551317454488802455720034305, ![24, 0, 0], [(24, 1), (36, 8), (66, 64), (129, 512)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow20 : SeedRow := ⟨57896051520411026570795761817026574614608430242255027920023190907982010384385, ![23, 0, 0], [(23, 1), (43, 8), (77, 64), (142, 512)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow21 : SeedRow := ⟨57896099832681528233916161389259031334266668903882810905563237081852777857025, ![20, 0, 0], [(20, 1), (40, 8), (65, 64), (130, 512)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow22 : SeedRow := ⟨57896265481281207387635318520139115993201473749201845233803276025034671652865, ![18, 0, 0], [(18, 1), (33, 8), (72, 64), (132, 512)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow23 : SeedRow := ⟨57896486333794311352466587372716853682903935386526539088661048023915243372545, ![17, 0, 0], [(17, 1), (34, 8), (68, 64), (136, 512)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b216_2 :
    (regularRow16.check = true) ∧
    (regularRow17.check = true) ∧
    (regularRow18.check = true) ∧
    (regularRow19.check = true) ∧
    (regularRow20.check = true) ∧
    (regularRow21.check = true) ∧
    (regularRow22.check = true) ∧
    (regularRow23.check = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularRow16_checked : regularRow16.check = true := dk_b216_2.1
abbrev regularRow17_checked : regularRow17.check = true := dk_b216_2.2.1
abbrev regularRow18_checked : regularRow18.check = true := dk_b216_2.2.2.1
abbrev regularRow19_checked : regularRow19.check = true := dk_b216_2.2.2.2.1
abbrev regularRow20_checked : regularRow20.check = true := dk_b216_2.2.2.2.2.1
abbrev regularRow21_checked : regularRow21.check = true := dk_b216_2.2.2.2.2.2.1
abbrev regularRow22_checked : regularRow22.check = true := dk_b216_2.2.2.2.2.2.2.1
abbrev regularRow23_checked : regularRow23.check = true := dk_b216_2.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow24 : SeedRow := ⟨57897811465722879711725676928010068094293779209950714834035983915626493149185, ![54, 0, 0], [(54, 1), (57, 8), (201, 64), (99, 4096)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow25 : SeedRow := ⟨57897811465722882724734514368195148291004380716505354123905075217942620176385, ![53, 0, 0], [(53, 1), (58, 8), (197, 64), (83, 4096)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow26 : SeedRow := ⟨57897811465722901857340598670631044316760341968005690642164987380614421315585, ![86, 0, 0], [(86, 1), (169, 8), (89, 64), (101, 4096)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow27 : SeedRow := ⟨57897811465722901857340599372141125877898447968637535478756498579041934147585, ![15, 51, 85], [(15, 1), (51, 2), (85, 4), (170, 32)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow28 : SeedRow := ⟨58915515375035225469955055163016236258912456811835101722510755453242347389505, ![6, 0, 0], [(6, 1), (9, 8), (96, 4096), (144, 32768)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow29 : SeedRow := ⟨59763601966128849948155087397922101515655851051498169802584934452475566523425, ![5, 0, 0], [(5, 1), (10, 8), (80, 4096), (160, 32768)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow30 : SeedRow := ⟨65148951819573596840297217657973439351170215665778458784980668009423615070217, ![3, 0, 0], [(3, 1), (12, 64), (48, 4096), (192, 262144)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow31 : SeedRow := ⟨57897821819191502395549043682835440535282228113351445467878890174447538438145, ![15, 23, 0], [(15, 1), (23, 2), (43, 16), (77, 128), (142, 1024)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b216_3 :
    (regularRow24.check = true) ∧
    (regularRow25.check = true) ∧
    (regularRow26.check = true) ∧
    (regularRow27.check = true) ∧
    (regularRow28.check = true) ∧
    (regularRow29.check = true) ∧
    (regularRow30.check = true) ∧
    (regularRow31.check = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularRow24_checked : regularRow24.check = true := dk_b216_3.1
abbrev regularRow25_checked : regularRow25.check = true := dk_b216_3.2.1
abbrev regularRow26_checked : regularRow26.check = true := dk_b216_3.2.2.1
abbrev regularRow27_checked : regularRow27.check = true := dk_b216_3.2.2.2.1
abbrev regularRow28_checked : regularRow28.check = true := dk_b216_3.2.2.2.2.1
abbrev regularRow29_checked : regularRow29.check = true := dk_b216_3.2.2.2.2.2.1
abbrev regularRow30_checked : regularRow30.check = true := dk_b216_3.2.2.2.2.2.2.1
abbrev regularRow31_checked : regularRow31.check = true := dk_b216_3.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow32 : SeedRow := ⟨57897867111210791295333438340696423744004741502426474933602531299421901062145, ![15, 20, 0], [(15, 1), (20, 2), (40, 16), (65, 128), (130, 1024)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow33 : SeedRow := ⟨57898032436186595243087456907665392382091757996519611994977389831646957830145, ![15, 18, 0], [(15, 1), (18, 2), (33, 16), (72, 128), (132, 1024)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow34 : SeedRow := ⟨57898253234780628625873117890997573430025326877732106283766481197291016454145, ![15, 17, 0], [(15, 1), (17, 2), (34, 16), (68, 128), (136, 1024)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow35 : SeedRow := ⟨58915515375035257859800017299637426279044938494413783683915894209693666542145, ![6, 51, 0], [(6, 1), (51, 2), (9, 8), (204, 128), (96, 4096)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow36 : SeedRow := ⟨59763601966128879324991209007692443754679475350467184889882826116681768666145, ![5, 51, 0], [(5, 1), (51, 2), (10, 8), (204, 128), (80, 4096)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow37 : SeedRow := ⟨65148951819573596840297220043180506291367780280461426260392528241360132673545, ![3, 85, 0], [(3, 1), (85, 2), (170, 16), (12, 64), (48, 4096)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow38 : SeedRow := ⟨58915791990986840683539713803716990649344542056084799654982818182678657139265, ![6, 18, 0], [(6, 1), (18, 2), (9, 8), (33, 16), (72, 128), (132, 1024)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow39 : SeedRow := ⟨58915967497561585166540980129188188488555597548222264478048268423348353139265, ![6, 17, 0], [(6, 1), (17, 2), (9, 8), (34, 16), (68, 128), (136, 1024)]⟩

set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b216_4 :
    (regularRow32.check = true) ∧
    (regularRow33.check = true) ∧
    (regularRow34.check = true) ∧
    (regularRow35.check = true) ∧
    (regularRow36.check = true) ∧
    (regularRow37.check = true) ∧
    (regularRow38.check = true) ∧
    (regularRow39.check = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularRow32_checked : regularRow32.check = true := dk_b216_4.1
abbrev regularRow33_checked : regularRow33.check = true := dk_b216_4.2.1
abbrev regularRow34_checked : regularRow34.check = true := dk_b216_4.2.2.1
abbrev regularRow35_checked : regularRow35.check = true := dk_b216_4.2.2.2.1
abbrev regularRow36_checked : regularRow36.check = true := dk_b216_4.2.2.2.2.1
abbrev regularRow37_checked : regularRow37.check = true := dk_b216_4.2.2.2.2.2.1
abbrev regularRow38_checked : regularRow38.check = true := dk_b216_4.2.2.2.2.2.2.1
abbrev regularRow39_checked : regularRow39.check = true := dk_b216_4.2.2.2.2.2.2.2


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow40 : SeedRow := ⟨59763833290061173248946510853911024916256565523063171395226108964692396639265, ![5, 18, 0], [(5, 1), (18, 2), (10, 8), (33, 16), (72, 128), (132, 1024)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow41 : SeedRow := ⟨59764099380674495531516566495104189172912647793350695149738841455310817887265, ![5, 17, 0], [(5, 1), (17, 2), (10, 8), (34, 16), (68, 128), (136, 1024)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow42 : SeedRow := ⟨65149017818530086816498503322430118814857853958964275704360952557145703878665, ![3, 20, 0], [(3, 1), (20, 2), (40, 16), (12, 64), (65, 128), (130, 1024)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow43 : SeedRow := ⟨65149614559095016994576596097561220347687969217438073581623402112214238662665, ![3, 17, 0], [(3, 1), (17, 2), (34, 16), (12, 64), (68, 128), (136, 1024)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow44 : SeedRow := ⟨68032446229291930310407247606228124569295298188067323876678251409651699586665, ![3, 5, 0], [(3, 1), (5, 2), (10, 16), (48, 4096), (80, 8192), (160, 65536)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow45 : SeedRow := ⟨68033174967769840440887906939858451149105560803546820641877549596291376780905, ![3, 5, 17], [(3, 1), (5, 2), (17, 4), (10, 16), (34, 32), (68, 256), (136, 2048)]⟩


set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRow46 : SeedRow := ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, ![1, 0, 0], [(1, 1), (2, 8), (4, 64), (8, 512), (16, 4096), (32, 32768), (64, 262144), (128, 2097152)]⟩


set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
private theorem dk_b216_5 :
    (regularRow40.check = true) ∧
    (regularRow41.check = true) ∧
    (regularRow42.check = true) ∧
    (regularRow43.check = true) ∧
    (regularRow44.check = true) ∧
    (regularRow45.check = true) ∧
    (regularRow46.check = true) :=
  ⟨(by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel),
  (by
    decide +kernel)⟩
abbrev regularRow40_checked : regularRow40.check = true := dk_b216_5.1
abbrev regularRow41_checked : regularRow41.check = true := dk_b216_5.2.1
abbrev regularRow42_checked : regularRow42.check = true := dk_b216_5.2.2.1
abbrev regularRow43_checked : regularRow43.check = true := dk_b216_5.2.2.2.1
abbrev regularRow44_checked : regularRow44.check = true := dk_b216_5.2.2.2.2.1
abbrev regularRow45_checked : regularRow45.check = true := dk_b216_5.2.2.2.2.2.1
abbrev regularRow46_checked : regularRow46.check = true := dk_b216_5.2.2.2.2.2.2

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularCertifiedRows : Fin 47 → CertifiedRow := ![
  ⟨regularRow0,regularRow0_checked⟩,
  ⟨regularRow1,regularRow1_checked⟩,
  ⟨regularRow2,regularRow2_checked⟩,
  ⟨regularRow3,regularRow3_checked⟩,
  ⟨regularRow4,regularRow4_checked⟩,
  ⟨regularRow5,regularRow5_checked⟩,
  ⟨regularRow6,regularRow6_checked⟩,
  ⟨regularRow7,regularRow7_checked⟩,
  ⟨regularRow8,regularRow8_checked⟩,
  ⟨regularRow9,regularRow9_checked⟩,
  ⟨regularRow10,regularRow10_checked⟩,
  ⟨regularRow11,regularRow11_checked⟩,
  ⟨regularRow12,regularRow12_checked⟩,
  ⟨regularRow13,regularRow13_checked⟩,
  ⟨regularRow14,regularRow14_checked⟩,
  ⟨regularRow15,regularRow15_checked⟩,
  ⟨regularRow16,regularRow16_checked⟩,
  ⟨regularRow17,regularRow17_checked⟩,
  ⟨regularRow18,regularRow18_checked⟩,
  ⟨regularRow19,regularRow19_checked⟩,
  ⟨regularRow20,regularRow20_checked⟩,
  ⟨regularRow21,regularRow21_checked⟩,
  ⟨regularRow22,regularRow22_checked⟩,
  ⟨regularRow23,regularRow23_checked⟩,
  ⟨regularRow24,regularRow24_checked⟩,
  ⟨regularRow25,regularRow25_checked⟩,
  ⟨regularRow26,regularRow26_checked⟩,
  ⟨regularRow27,regularRow27_checked⟩,
  ⟨regularRow28,regularRow28_checked⟩,
  ⟨regularRow29,regularRow29_checked⟩,
  ⟨regularRow30,regularRow30_checked⟩,
  ⟨regularRow31,regularRow31_checked⟩,
  ⟨regularRow32,regularRow32_checked⟩,
  ⟨regularRow33,regularRow33_checked⟩,
  ⟨regularRow34,regularRow34_checked⟩,
  ⟨regularRow35,regularRow35_checked⟩,
  ⟨regularRow36,regularRow36_checked⟩,
  ⟨regularRow37,regularRow37_checked⟩,
  ⟨regularRow38,regularRow38_checked⟩,
  ⟨regularRow39,regularRow39_checked⟩,
  ⟨regularRow40,regularRow40_checked⟩,
  ⟨regularRow41,regularRow41_checked⟩,
  ⟨regularRow42,regularRow42_checked⟩,
  ⟨regularRow43,regularRow43_checked⟩,
  ⟨regularRow44,regularRow44_checked⟩,
  ⟨regularRow45,regularRow45_checked⟩,
  ⟨regularRow46,regularRow46_checked⟩]

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000 in
def regularRows : Fin 47 → SeedRow := fun i => (regularCertifiedRows i).val

end Erdos1162.ElementaryEightModule
end M216

section M226
namespace Erdos1162.ElementaryEightModule

private theorem coverage_cases {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) (moves : List (Move n))
    (v : Word) (h : maskHas (moveCoverage rows i moves) v) :
    maskHas (rows i).mask v ∨ ∃ m ∈ moves, maskHas (translatedMask (rows i) m.representative) v := by
  induction moves with
  | nil => exact Or.inl h
  | cons m ms ih =>
    change maskHas (translatedMask (rows i) m.representative ||| moveCoverage rows i ms) v at h
    rcases (maskHas_or _ _ _).mp h with h | h
    · exact Or.inr ⟨m,List.mem_cons_self ..,h⟩
    · rcases ih h with h | ⟨a,ha,hv⟩
      · exact Or.inl h
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,hv⟩

private theorem advance {n : ℕ} (rows : Fin n → CertifiedRow) (i : Fin n) (moves : List (Move n))
    (hc : checkMoves (fun j => (rows j).val) i moves = true)
    {M : Submodule K V} (hM : Stable M) (hseeds : ∀ k, decode ((rows i).val.seeds k) ∈ M)
    (v : Word) (hv : decode v ∈ M) :
    ∃ j, (∀ k, decode ((rows j).val.seeds k) ∈ M) ∧
      (∀ w, maskHas (rows i).val.mask w → maskHas (rows j).val.mask w) ∧ maskHas (rows j).val.mask v := by
  have hOld (w : Word) (hw : maskHas (rows i).val.mask w) : decode w ∈ M :=
    (seedSpan_le hM _ hseeds) ((rows i).val.check_sound (rows i).property hw)
  simp only [checkMoves,Bool.and_eq_true,beq_iff_eq] at hc
  have covered : maskHas (moveCoverage (fun j => (rows j).val) i moves) v := by
    rw [hc.2]
    change (BitVec.allOnes 256).getLsbD v.toNat = true
    rw [BitVec.getLsbD_allOnes]
    exact decide_eq_true v.isLt
  rcases coverage_cases _ i moves v covered with hOldv | ⟨m,hm,hAffine⟩
  · exact ⟨i,hseeds,fun _ hw => hw,hOldv⟩
  · have hcheck := List.all_eq_true.mp hc.1 m hm
    simp only [Move.check,Bool.and_eq_true,and_assoc] at hcheck
    refine ⟨m.target,?_,fun _ hw => maskLe_sound hcheck.1 hw, maskLe_sound hcheck.2.1 hAffine⟩
    rw [translatedMask,maskHas_pack] at hAffine
    obtain ⟨x,hx,hvx⟩ := List.mem_map.mp hAffine
    have hxOld : maskHas (rows i).val.mask x := by
      rw [← (rows i).val.check_words (rows i).property,maskHas_pack]
      exact hx
    have hRep : decode m.representative ∈ M := by
      have h : m.representative = v ^^^ x := by
        rw [← hvx,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
      rw [h,decode_xor]
      exact M.add_mem hv (hOld x hxOld)
    intro k
    have hm' := List.all_eq_true.mp hcheck.2.2 k (List.mem_finRange _)
    simp only [Bool.and_eq_true,beq_iff_eq] at hm'
    rw [← hm'.2,decode_xor]
    apply M.add_mem (hOld _ hm'.1)
    apply xorCombination_sound
    intro w hw
    obtain ⟨g,rfl⟩ := mem_orbit hw
    rw [decode_shift]
    exact hM g _ hRep

theorem row_of_closed_menu {n : ℕ} (rows : Fin n → CertifiedRow)
    (base : Fin n) (hbase : ∀ k, (rows base).val.seeds k = 0)
    (moves : Fin n → List (Move n))
    (hclosed : ∀ i, checkMoves (fun j => (rows j).val) i (moves i) = true)
    (M : Submodule K V) (hM : Stable M) :
    ∃ i, (∀ k, decode ((rows i).val.seeds k) ∈ M) ∧
      ∀ v : Word, maskHas (rows i).val.mask v ↔ decode v ∈ M := by
  classical
  have cover (vs : List Word) : ∃ i, (∀ k, decode ((rows i).val.seeds k) ∈ M) ∧
      ∀ v ∈ vs, decode v ∈ M → maskHas (rows i).val.mask v := by
    induction vs with
    | nil =>
      refine ⟨base,fun i => ?_,by simp⟩
      rw [hbase,decode_zero]
      exact M.zero_mem
    | cons v vs ih =>
      obtain ⟨i,hseeds,hi⟩ := ih
      by_cases hv : decode v ∈ M
      · obtain ⟨j,hj,hinc,hvj⟩ := advance rows i (moves i) (hclosed i) hM hseeds v hv
        refine ⟨j,hj,?_⟩
        intro x hx hxm
        rcases List.mem_cons.mp hx with rfl | hTail
        · exact hvj
        · exact hinc _ (hi x hTail hxm)
      · refine ⟨i,hseeds,?_⟩
        intro x hx hxm
        rcases List.mem_cons.mp hx with rfl | hTail
        · exact (hv hxm).elim
        · exact hi x hTail hxm
  let allWords : List Word := (List.finRange 256).map fun i => BitVec.ofNat 8 i.val
  obtain ⟨i,hseed,hi⟩ := cover allWords
  refine ⟨i,hseed,fun v => ?_⟩
  constructor
  · intro hv
    exact (seedSpan_le hM _ hseed) ((rows i).val.check_sound (rows i).property hv)
  · intro hv
    have hw : v ∈ allWords :=
      List.mem_map.mpr ⟨⟨v.toNat,v.isLt⟩,List.mem_finRange _,by simp⟩
    exact hi v hw hv

theorem seed_bound_of_closed_menu {n : ℕ} (rows : Fin n → CertifiedRow)
    (base : Fin n) (hbase : ∀ k, (rows base).val.seeds k = 0)
    (moves : Fin n → List (Move n))
    (hclosed : ∀ i, checkMoves (fun j => (rows j).val) i (moves i) = true)
    (M : Submodule K V) (hM : Stable M) :
    ∃ a : Fin 3 → M, Submodule.span K
      (Set.range fun gi : BitVec 3 × Fin 3 => fun i => (a gi.2).val (gi.1 ^^^ i)) = M := by
  obtain ⟨i,hseed,hi⟩ := row_of_closed_menu rows base hbase moves hclosed M hM
  let a : Fin 3 → M := fun j => ⟨decode ((rows i).val.seeds j),hseed j⟩
  refine ⟨a,?_⟩
  change seedSpan (rows i).val.seeds = M
  apply le_antisymm (seedSpan_le hM _ hseed)
  intro v hv
  have hm := (hi (encode v)).mpr (by rwa [decode_encode])
  simpa only [decode_encode] using (rows i).val.check_sound (rows i).property hm

end Erdos1162.ElementaryEightModule
end M226
