import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.BitVec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Goursat
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Fin.Tuple
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M250
namespace Erdos1162

private theorem card_le_pow_normalGen_of_central_binary {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hc : K ≤ Subgroup.center G) (hexp : ∀ k : K, k^2 = 1) :
    Nat.card K ≤ 2^normalGenerationNumber K := by
  classical
  obtain ⟨s,hs,hgen,hcard⟩ := exists_finset_card_eq_normalGenerationNumber K
  let t : Finset K := s.attach.image (fun x => ⟨x.val,hs x.property⟩)
  have htcard : t.card ≤ s.card := Finset.card_image_le.trans_eq Finset.card_attach
  have himage : K.subtype '' (t : Set K) = (s : Set G) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hy
      change y.val ∈ s
      exact (congrArg Subtype.val hz) ▸ z.property
    · intro hx
      refine ⟨⟨x,hs hx⟩,?_,rfl⟩
      exact Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩
  have hcl : Subgroup.closure (s : Set G) = K := by
    let : (Subgroup.closure (s : Set G)).Normal :=
      Subgroup.normal_of_le_center ((Subgroup.closure_le _).mpr (hs.trans hc))
    calc
      _ = Subgroup.normalClosure (Subgroup.closure (s : Set G) : Set G) :=
        (Subgroup.normalClosure_eq_self _).symm
      _ = _ := Subgroup.normalClosure_closure_eq_normalClosure.trans hgen
  have ht : Subgroup.closure (t : Set K) = ⊤ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [MonoidHom.map_closure,himage,hcl,← MonoidHom.range_eq_map,K.range_subtype]
  let gK : Group K := inferInstance
  let : CommGroup K :=
    { gK with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hc y.property) x.val) }
  have hr : Group.rank K ≤ normalGenerationNumber K := (Group.rank_le ht).trans (htcard.trans_eq hcard)
  exact (Nat.le_of_dvd (by positivity) (card_dvd_exponent_pow_rank' K hexp)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hr)

theorem ker_abelianization_map_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    (Group.Abelianization.map f).ker = f.ker.map (Group.Abelianization.of : G →* Group.Abelianization G) := by
  let qG : G →* Group.Abelianization G := Group.Abelianization.of
  let qH : H →* Group.Abelianization H := Group.Abelianization.of
  have hqG : Function.Surjective qG := QuotientGroup.mk'_surjective (commutator G)
  apply le_antisymm
  · intro x hx
    obtain ⟨a,rfl⟩ := hqG x
    have ha := MonoidHom.mem_ker.mp hx
    change qH (f a) = 1 at ha
    have ha' : f a ∈ commutator H := by
      rw [← Group.Abelianization.ker_of H]
      exact MonoidHom.mem_ker.mpr ha
    rw [← map_commutator_of_surjective hf] at ha'
    obtain ⟨b,hb,he⟩ := ha'
    have hker : a / b ∈ f.ker := by
      rw [MonoidHom.mem_ker,map_div,he,div_self']
    have hb' : qG b = 1 := MonoidHom.mem_ker.mp ((Group.Abelianization.ker_of G).symm ▸ hb)
    refine ⟨a / b,hker,?_⟩
    change qG (a / b) = qG a
    rw [map_div,hb',div_one]
  · rintro _ ⟨a,ha,rfl⟩
    apply MonoidHom.mem_ker.mpr
    change qH (f a) = 1
    rw [MonoidHom.mem_ker.mp ha,map_one]

theorem card_abelianization_le_of_binary_elementary_kernel {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f)
    (hexp : ∀ k : f.ker, k^2 = 1) :
    Nat.card (Group.Abelianization G) ≤ 2^normalGenerationNumber f.ker * Nat.card (Group.Abelianization H) := by
  let : Finite (Group.Abelianization G) := inferInstanceAs (Finite (G ⧸ commutator G))
  let : Finite (Group.Abelianization H) := inferInstanceAs (Finite (H ⧸ commutator H))
  let q : G →* Group.Abelianization G := Group.Abelianization.of
  let L := f.ker.map q
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective (commutator G)
  have hLcentral : L ≤ Subgroup.center (Group.Abelianization G) := by
    rw [Subgroup.center_eq_top]
    exact le_top
  let : L.Normal := Subgroup.normal_of_le_center hLcentral
  have hLsq : ∀ x : L, x^2 = 1 := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,rfl⟩ := hx
    have h := congrArg Subtype.val (hexp ⟨y,hy⟩)
    change y^2 = 1 at h
    apply Subtype.ext
    change (q y)^2 = 1
    rw [← map_pow,h,map_one]
  have hLcard : Nat.card L ≤ 2^normalGenerationNumber f.ker :=
    (card_le_pow_normalGen_of_central_binary L hLcentral hLsq).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (normalGenerationNumber_map_le q hq f.ker))
  have hfs : Function.Surjective (Group.Abelianization.map f) := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (commutator H) x
    obtain ⟨z,rfl⟩ := hf y
    exact ⟨q z,rfl⟩
  have htotal := Subgroup.card_ker_mul_card_of_surjective hfs
  rw [ker_abelianization_map_of_surjective f hf] at htotal
  rw [← htotal]
  exact Nat.mul_le_mul_right _ hLcard

end Erdos1162
end M250

section M267
namespace Erdos1162

open Finset

variable {P Q ι κ : Type*}

theorem isSymmetricChainDecomposition_fin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsSymmetricChainDecomposition (fun i : Fin ℓ => (i : ℕ)) (ℓ - 1) (fun _ => (0 : Fin 1))
      fun _ => 0 where
  two_mul_start_le _ := by omega
  start_le_rank _ := Nat.zero_le _
  rank_le_sub_start i := by
    have := i.isLt
    omega
  exists_rank _ t _ ht := ⟨⟨t, by omega⟩, Subsingleton.elim _ _, rfl⟩
  le_of_rank_le _ hr := Fin.le_iff_val_le_val.mpr hr

theorem hasSymmetricChainDecomposition_fin {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    HasSymmetricChainDecomposition (fun i : Fin ℓ => (i : ℕ)) (ℓ - 1) :=
  ⟨1, _, _, isSymmetricChainDecomposition_fin hℓ⟩

section Prod

variable [PartialOrder P] [PartialOrder Q] {rkP : P → ℕ} {rkQ : Q → ℕ} {N M : ℕ}
  {chainP : P → ι} {startP : ι → ℕ} {chainQ : Q → κ} {startQ : κ → ℕ}

private def prodHook (hP : IsSymmetricChainDecomposition rkP N chainP startP)
    (hQ : IsSymmetricChainDecomposition rkQ M chainQ startQ) (z : P × Q) :
    {c : ι × κ × Fin (N + 1) //
      (c.2.2 : ℕ) + 2 * startP c.1 ≤ N ∧ (c.2.2 : ℕ) + 2 * startQ c.2.1 ≤ M} :=
  ⟨(chainP z.1, chainQ z.2,
      ⟨min (rkP z.1 - startP (chainP z.1)) (M - startQ (chainQ z.2) - rkQ z.2), by
        have := hP.start_le_rank z.1
        have := hP.rank_le_sub_start z.1
        omega⟩), by
    have := hP.start_le_rank z.1
    have := hP.rank_le_sub_start z.1
    have := hQ.start_le_rank z.2
    have := hQ.two_mul_start_le (chainQ z.2)
    dsimp only
    omega⟩

private theorem isSymmetricChainDecomposition_prod
    (hP : IsSymmetricChainDecomposition rkP N chainP startP)
    (hQ : IsSymmetricChainDecomposition rkQ M chainQ startQ) :
    IsSymmetricChainDecomposition (fun z : P × Q => rkP z.1 + rkQ z.2) (N + M) (prodHook hP hQ)
      fun c => startP c.1.1 + startQ c.1.2.1 + c.1.2.2 := by
  refine ⟨fun c => ?_, fun z => ?_, fun z => ?_, fun c t h₁ h₂ => ?_, fun {z z'} hc hr => ?_⟩
  · obtain ⟨⟨c, d, h⟩, hb⟩ := c
    dsimp only at hb ⊢
    omega
  · have := hP.start_le_rank z.1
    have := hQ.start_le_rank z.2
    dsimp only [prodHook]
    omega
  · have := hP.start_le_rank z.1
    have := hP.rank_le_sub_start z.1
    have := hQ.start_le_rank z.2
    have := hQ.rank_le_sub_start z.2
    dsimp only [prodHook]
    omega
  · obtain ⟨⟨c, d, h⟩, hb⟩ := c
    dsimp only at hb h₁ h₂
    have := hP.two_mul_start_le c
    have := hQ.two_mul_start_le d

    obtain ⟨x, hx, hxt⟩ := hP.exists_rank c (startP c + h + (t + startQ d - (startP c + M)))
      (by omega) (by omega)
    obtain ⟨y, hy, hyt⟩ := hQ.exists_rank d (t - (startP c + h + (t + startQ d - (startP c + M))))
      (by omega) (by omega)
    refine ⟨(x, y), ?_, ?_⟩
    · simp only [prodHook, hx, hy, hxt, hyt, Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff,
        true_and]
      omega
    · change rkP x + rkQ y = t
      omega
  · simp only [prodHook, Subtype.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at hc
    obtain ⟨hc₁, hc₂, hh⟩ := hc
    have h₁ := hP.start_le_rank z.1
    have h₂ := hP.rank_le_sub_start z.1
    have := hP.start_le_rank z'.1
    have := hP.rank_le_sub_start z'.1
    have h₃ := hQ.start_le_rank z.2
    have h₄ := hQ.rank_le_sub_start z.2
    have := hQ.start_le_rank z'.2
    have := hQ.rank_le_sub_start z'.2
    rw [hc₁, hc₂] at hh
    rw [hc₁] at h₁ h₂
    rw [hc₂] at h₃ h₄
    exact Prod.le_def.mpr ⟨hP.le_of_rank_le hc₁ (by omega), hQ.le_of_rank_le hc₂ (by omega)⟩

theorem HasSymmetricChainDecomposition.prod (hP : HasSymmetricChainDecomposition rkP N)
    (hQ : HasSymmetricChainDecomposition rkQ M) :
    HasSymmetricChainDecomposition (fun z : P × Q => rkP z.1 + rkQ z.2) (N + M) := by
  obtain ⟨k, chainP, startP, hP⟩ := hP
  obtain ⟨l, chainQ, startQ, hQ⟩ := hQ
  exact (isSymmetricChainDecomposition_prod hP hQ).hasSymmetricChainDecomposition

end Prod

theorem hasSymmetricChainDecomposition_pi_fin {r : ℕ} (ℓ : Fin r → ℕ) (hℓ : ∀ i, 1 ≤ ℓ i) :
    HasSymmetricChainDecomposition (fun x : (i : Fin r) → Fin (ℓ i) => ∑ i, (x i : ℕ))
      (∑ i, (ℓ i - 1)) := by
  induction r with
  | zero =>
    refine ⟨1, fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => Nat.zero_le _,
      fun _ => by simp, fun _ t _ ht => ⟨fun i => i.elim0, Subsingleton.elim _ _, ?_⟩,
      fun _ _ => (Subsingleton.elim _ _).le⟩
    simp only [univ_eq_empty, sum_empty, Nat.sub_zero] at ht ⊢
    omega
  | succ r ih =>
    have h := (hasSymmetricChainDecomposition_fin (hℓ 0)).prod
      (ih (fun i => ℓ i.succ) fun i => hℓ i.succ)
    rw [Fin.sum_univ_succ]
    refine h.of_orderIso (Fin.consOrderIso fun i => Fin (ℓ i)) fun z => ?_
    simp [Fin.sum_univ_succ]

end Erdos1162
end M267

section M271
namespace Erdos1162

variable {ι k V W : Type*} [LinearOrder ι] [Fintype ι] [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

private theorem exists_basis_pairwise_not_rel [FiniteDimensional k W]
    {C : V →ₗ[k] ι → k} (hC : Function.Injective C) {q : V →ₗ[k] W}
    (hq : Function.Surjective q) {R : ι → ι → Prop}
    (hR : ∀ (x : V) (a c : ι), IsLeadingCoordinate C x a → R a c →
      ∃ y, q y = q x ∧ IsLeadingCoordinate C y c) :
    ∃ (b : Module.Basis (Fin (Module.finrank k W)) k W) (w : Fin (Module.finrank k W) → V)
      (a : Fin (Module.finrank k W) → ι),
      (∀ i, b i = q (w i)) ∧ (∀ i, IsLeadingCoordinate C (w i) (a i)) ∧
        Pairwise fun i j => ¬ R (a i) (a j) := by
  classical

  let r : ι → ℕ := fun a => (Finset.univ.filter (· < a)).card
  have hr {a c : ι} (h : c < a) : r c < r a := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨c, by simpa using h, by simp⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans h

  let P : ℕ → Prop := fun N => ∃ (w : Fin (Module.finrank k W) → V)
    (a : Fin (Module.finrank k W) → ι), ⊤ ≤ Submodule.span k (Set.range (q ∘ w)) ∧
      (∀ i, IsLeadingCoordinate C (w i) (a i)) ∧ ∑ i, r (a i) = N
  have hP : ∃ N, P N := by
    let b₀ := Module.finBasis k W
    choose w hw using fun i => hq (b₀ i)
    have hCw (i : Fin (Module.finrank k W)) : C (w i) ≠ 0 := by
      intro h
      apply b₀.ne_zero i
      rw [← hw i, hC (h.trans (map_zero C).symm), map_zero]
    choose a ha using fun i => exists_isLeadingPosition (hCw i)
    refine ⟨_, w, a, ?_, ha, rfl⟩
    have hrange : Set.range (q ∘ w) = Set.range b₀ := congrArg Set.range (funext hw)
    rw [hrange, b₀.span_eq]
  obtain ⟨w, a, hspan, hlead, hsum⟩ := Nat.find_spec hP
  refine ⟨basisOfTopLeSpanOfCardEqFinrank (q ∘ w) hspan (Fintype.card_fin _), w, a,
    fun i => by simp, hlead, ?_⟩
  intro i j hij hrel

  obtain ⟨y, hyq, hy⟩ := hR (w i) (a i) (a j) (hlead i) hrel
  obtain ⟨z, hz⟩ : ∃ z, z = w j - (C (w j) (a j) / C y (a j)) • y := ⟨_, rfl⟩
  obtain ⟨w', hw'j, hw'l⟩ : ∃ w' : Fin (Module.finrank k W) → V,
      w' j = z ∧ ∀ l, l ≠ j → w' l = w l :=
    ⟨Function.update w j z, Function.update_self _ _ _,
      fun l hl => Function.update_of_ne hl _ _⟩
  have hspan' : ⊤ ≤ Submodule.span k (Set.range (q ∘ w')) := by
    refine hspan.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = j
    · rw [hl]
      have hqj : (q ∘ w) j = (q ∘ w') j + (C (w j) (a j) / C y (a j)) • (q ∘ w') i := by
        simp only [Function.comp_apply, hw'j, hw'l i hij, hz, map_sub, map_smul, hyq,
          sub_add_cancel]
      rw [hqj]
      exact add_mem (Submodule.subset_span ⟨j, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    · rw [Function.comp_apply, ← hw'l l hl]
      exact Submodule.subset_span ⟨l, rfl⟩

  have hz0 : z ≠ 0 := by
    have h := (linearIndependent_of_top_le_span_of_card_eq_finrank hspan'
      (Fintype.card_fin _)).ne_zero j
    rw [Function.comp_apply, hw'j] at h
    exact fun hz0 => h (by rw [hz0, map_zero])
  obtain ⟨c, hca, hc⟩ :=
    hy.exists_lt_isLeadingCoordinate_sub_smul hC (hlead j) (hz ▸ hz0)
  obtain ⟨a', ha'j, ha'l⟩ : ∃ a' : Fin (Module.finrank k W) → ι,
      a' j = c ∧ ∀ l, l ≠ j → a' l = a l :=
    ⟨Function.update a j c, Function.update_self _ _ _,
      fun l hl => Function.update_of_ne hl _ _⟩
  have hlead' (l : Fin (Module.finrank k W)) : IsLeadingCoordinate C (w' l) (a' l) := by
    by_cases hl : l = j
    · rw [hl, hw'j, ha'j, hz]
      exact hc
    · rw [hw'l l hl, ha'l l hl]
      exact hlead l
  have hlt : ∑ l, r (a' l) < ∑ l, r (a l) := by
    apply Finset.sum_lt_sum
    · intro l _
      by_cases hl : l = j
      · rw [hl, ha'j]
        exact (hr hca).le
      · rw [ha'l l hl]
    · exact ⟨j, Finset.mem_univ j, by rw [ha'j]; exact hr hca⟩
  rw [hsum] at hlt
  exact Nat.find_min hP hlt ⟨w', a', hspan', hlead', rfl⟩

variable {G : Type*} [Monoid G]

theorem exists_coinvariants_basis_isLeadingCoordinate (ρ : Representation k G V)
    {C : V →ₗ[k] ι → k} (hC : Function.Injective C) {R : ι → ι → Prop}
    (hR : ∀ (x : V) (a c : ι), IsLeadingCoordinate C x a → R a c →
      ∃ g : G, IsLeadingCoordinate C (ρ g x) c) :
    ∃ (b : Module.Basis (Fin (Module.finrank k ρ.Coinvariants)) k ρ.Coinvariants)
      (w : Fin (Module.finrank k ρ.Coinvariants) → V)
      (a : Fin (Module.finrank k ρ.Coinvariants) → ι),
      (∀ i, b i = Representation.Coinvariants.mk ρ (w i)) ∧
        (∀ i, IsLeadingCoordinate C (w i) (a i)) ∧ Pairwise fun i j => ¬ R (a i) (a j) := by
  have : FiniteDimensional k V := FiniteDimensional.of_injective C hC
  refine exists_basis_pairwise_not_rel hC (Representation.Coinvariants.mk_surjective ρ) ?_
  intro x a c hx hac
  obtain ⟨g, hg⟩ := hR x a c hx hac
  exact ⟨ρ g x, Representation.Coinvariants.mk_self_apply ρ g x, hg⟩

theorem exists_coinvariants_basis_isLeadingCoordinate_of_refl (ρ : Representation k G V)
    {C : V →ₗ[k] ι → k} (hC : Function.Injective C) {R : ι → ι → Prop}
    (hRefl : ∀ a, R a a)
    (hR : ∀ (x : V) (a c : ι), IsLeadingCoordinate C x a → R a c →
      ∃ g : G, IsLeadingCoordinate C (ρ g x) c) :
    ∃ (b : Module.Basis (Fin (Module.finrank k ρ.Coinvariants)) k ρ.Coinvariants)
      (w : Fin (Module.finrank k ρ.Coinvariants) → V)
      (a : Fin (Module.finrank k ρ.Coinvariants) → ι),
      (∀ i, b i = Representation.Coinvariants.mk ρ (w i)) ∧
        (∀ i, IsLeadingCoordinate C (w i) (a i)) ∧ Function.Injective a ∧
          IsAntichain R (Set.range a) := by
  obtain ⟨b, w, a, hb, hlead, hpair⟩ := exists_coinvariants_basis_isLeadingCoordinate ρ hC hR
  refine ⟨b, w, a, hb, hlead, fun i j h => Classical.byContradiction fun hij => ?_, ?_⟩
  · exact @hpair i j hij (by rw [← h]; exact hRefl (a i))
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact @hpair i j fun hij => hne (congrArg a hij)

end Erdos1162
end M271

noncomputable section M275
open scoped MonoidAlgebra

namespace Erdos1162

variable {k : Type*} {G : Type*} {V : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V]

theorem span_asModule_eq_top_of_forall_subrepresentation {ρ : Representation k G V}
    {ι : Type*} (gens : ι → V)
    (h : ∀ W : Subrepresentation ρ, (∀ i, gens i ∈ W) → ∀ x, x ∈ W) :
    Submodule.span k[G] (Set.range (ρ.asModuleEquiv.symm ∘ gens)) = ⊤ := by
  let N := Submodule.span k[G] (Set.range (ρ.asModuleEquiv.symm ∘ gens))
  exact top_unique fun x _ => h (Subrepresentation.ofSubmodule' N)
    (fun i => (Submodule.subset_span ⟨i, rfl⟩ : (ρ.asModuleEquiv.symm ∘ gens) i ∈ N)) x

namespace GeneratedByAtMost

theorem mono {ρ : Representation k G V} {m n : ℕ} (h : GeneratedByAtMost ρ m) (hmn : m ≤ n) :
    GeneratedByAtMost ρ n := by
  obtain ⟨gens, hspan⟩ := h
  exact of_card_le gens (by simpa using hmn) hspan

end GeneratedByAtMost

namespace SubrepresentationsGeneratedByAtMost

theorem mono {ρ : Representation k G V} {m n : ℕ} (h : SubrepresentationsGeneratedByAtMost ρ m)
    (hmn : m ≤ n) : SubrepresentationsGeneratedByAtMost ρ n :=
  fun W => (h W).mono hmn

end SubrepresentationsGeneratedByAtMost
end Erdos1162
end M275

section M280
open MulAction

namespace Erdos1162

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] {n : ℕ} (e : X ≃ Fin n)

def numberedPermHom : G →* Equiv.Perm (Fin n) :=
  e.permCongrHom.toMonoidHom.comp (toPermHom G X)

def numberedGroup : Subgroup (Equiv.Perm (Fin n)) :=
  (numberedPermHom G e).range

def toNumberedGroup : G →* numberedGroup G e :=
  (numberedPermHom G e).rangeRestrict

variable {G e}

@[simp]
theorem numberedPermHom_apply (g : G) (x : X) : numberedPermHom G e g (e x) = e (g • x) := by
  simp [numberedPermHom, Equiv.permCongr_apply]

@[simp]
theorem coe_toNumberedGroup (g : G) :
    (toNumberedGroup G e g : Equiv.Perm (Fin n)) = numberedPermHom G e g :=
  rfl

theorem coe_toNumberedGroup_apply (g : G) (x : X) :
    (toNumberedGroup G e g : Equiv.Perm (Fin n)) (e x) = e (g • x) :=
  numberedPermHom_apply g x

@[simp]
theorem toNumberedGroup_smul (g : G) (x : X) : toNumberedGroup G e g • e x = e (g • x) :=
  numberedPermHom_apply g x

theorem toNumberedGroup_surjective : Function.Surjective (toNumberedGroup G e) :=
  (numberedPermHom G e).rangeRestrict_surjective

theorem map_numberedGroup :
    (numberedGroup G e).map e.symm.permCongrHom.toMonoidHom = inducedGroup G X := by
  ext p
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, by ext x; simp [numberedPermHom, Equiv.permCongr_apply]⟩
  · rintro ⟨g, rfl⟩
    exact ⟨numberedPermHom G e g, ⟨g, rfl⟩, by ext x; simp [numberedPermHom, Equiv.permCongr_apply]⟩

variable (G e) in

def numberingMap : X →ₑ[toNumberedGroup G e] Fin n where
  toFun := e
  map_smul' g x := (toNumberedGroup_smul g x).symm

@[simp]
theorem numberingMap_apply (x : X) : numberingMap G e x = e x :=
  rfl

theorem isPretransitive_numberedGroup_iff :
    IsPretransitive (numberedGroup G e) (Fin n) ↔ IsPretransitive G X :=
  (isPretransitive_congr (f := numberingMap G e) toNumberedGroup_surjective e.bijective).symm

theorem isPreprimitive_numberedGroup_iff :
    IsPreprimitive (numberedGroup G e) (Fin n) ↔ IsPreprimitive G X :=
  (isPreprimitive_congr (f := numberingMap G e) toNumberedGroup_surjective e.bijective).symm

instance isPretransitive_numberedGroup [IsPretransitive G X] :
    IsPretransitive (numberedGroup G e) (Fin n) :=
  isPretransitive_numberedGroup_iff.mpr inferInstance

section Faithful

variable [FaithfulSMul G X]

theorem numberedPermHom_injective : Function.Injective (numberedPermHom G e) :=
  e.permCongrHom.injective.comp MulAction.toPerm_injective

theorem toNumberedGroup_injective : Function.Injective (toNumberedGroup G e) :=
  (numberedPermHom G e).rangeRestrict_injective_iff.mpr numberedPermHom_injective

variable (G e) in

noncomputable def numberedGroupEquiv : G ≃* numberedGroup G e :=
  MulEquiv.ofBijective (toNumberedGroup G e) ⟨toNumberedGroup_injective, toNumberedGroup_surjective⟩

@[simp]
theorem numberedGroupEquiv_apply (g : G) : numberedGroupEquiv G e g = toNumberedGroup G e g :=
  rfl

theorem coe_numberedGroupEquiv_apply (g : G) :
    (numberedGroupEquiv G e g : Equiv.Perm (Fin n)) = numberedPermHom G e g :=
  rfl

variable (G e) in
include e in

theorem finite_of_numbering : Finite G :=
  Finite.of_injective _ (numberedPermHom_injective (e := e))

theorem card_numberedGroup : Nat.card (numberedGroup G e) = Nat.card G :=
  (Nat.card_congr (numberedGroupEquiv G e).toEquiv).symm

end Faithful

end Erdos1162
end M280

section M349
namespace Erdos1162.ExtraspecialOuterCarry

abbrev Vector := Fin 16 → ZMod 2
abbrev Offsets := Fin 6 → Vector

def scalar (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem scalar_xor : ∀ b c : Bool, scalar (b ^^ c) = scalar b + scalar c := by
  decide +kernel

def stateRows : Fin 6 → BitVec 16 := ![255,771,42662,43690,12336,49344]

def radicalRows : Fin 10 → BitVec 16 := ![195,204,240,771,1542,2570,4626,8738,16962,33410]

def rowValue (mask : BitVec 16) (v : Vector) : ZMod 2 :=
  ∑ q, scalar (mask.getLsbD q.val) * v q

def pointState (v : Vector) : Prop := ∀ i, rowValue (stateRows i) v = 0

def pointRadical (v : Vector) : Prop := ∀ i, rowValue (radicalRows i) v = 0

private def coordinate (i : Fin 6) (q : Fin 16) : ℕ := 16 * i.val + q.val

private theorem coordinate_lt (i : Fin 6) (q : Fin 16) : coordinate i q < 96 := by
  unfold coordinate
  omega

private theorem coordinate_eq (u i : Fin 6) (v q : Fin 16) :
    coordinate u v = coordinate i q ↔ u = i ∧ v = q := by
  constructor
  · intro h
    unfold coordinate at h
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private def evaluate (mask : BitVec 96) (x : Offsets) : ZMod 2 :=
  ∑ i, ∑ q, scalar (mask.getLsbD (coordinate i q)) * x i q

private theorem evaluate_zero (x : Offsets) : evaluate 0 x = 0 := by
  simp [evaluate,scalar]

private theorem evaluate_xor (a b : BitVec 96) (x : Offsets) :
    evaluate (a ^^^ b) x = evaluate a x + evaluate b x := by
  simp [evaluate,BitVec.getLsbD_xor,scalar_xor,add_mul,Finset.sum_add_distrib]

private def singleton (i : Fin 6) (q : Fin 16) : BitVec 96 :=
  (1 : BitVec 96) <<< coordinate i q

private theorem singleton_bit (i u : Fin 6) (q v : Fin 16) :
    (singleton i q).getLsbD (coordinate u v) = decide (u = i ∧ v = q) := by
  have hb : decide (u = i ∧ v = q) = decide (coordinate u v = coordinate i q) := by
    simp [coordinate_eq]
  rw [singleton,BitVec.getLsbD_shiftLeft,hb]
  change (decide (coordinate u v < 96) && !decide (coordinate u v < coordinate i q) &&
    (1#96).getLsbD (coordinate u v - coordinate i q)) = decide (coordinate u v = coordinate i q)
  rw [BitVec.getLsbD_one]
  by_cases h : coordinate u v < coordinate i q
  · simp [h,ne_of_lt h]
  · have hz : coordinate u v - coordinate i q = 0 ↔ coordinate u v = coordinate i q := by
      omega
    simp [h,hz,coordinate_lt]

private theorem evaluate_singleton (i : Fin 6) (q : Fin 16) (x : Offsets) :
    evaluate (singleton i q) x = x i q := by
  unfold evaluate
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single q]
    · simp [singleton_bit,scalar]
    · intro v _ hv
      simp [singleton_bit,scalar,hv]
    · simp
  · intro u _ hu
    simp [singleton_bit,scalar,hu]
  · simp

private def wordMask : List (Fin 6 × Bool) → Fin 16 → BitVec 96
  | [], _ => 0
  | a :: t, q => wordMask t q ^^^ singleton a.1 (letterPoint a (wordPoint t q))

private theorem evaluate_wordMask (w : List (Fin 6 × Bool)) (x : Offsets) (q : Fin 16) :
    evaluate (wordMask w q) x = signedOffset w x q := by
  induction w with
  | nil => simpa [wordMask,signedOffset] using evaluate_zero x
  | cons a t ih =>
    simp only [wordMask,evaluate_xor,ih,evaluate_singleton,signedOffset]

private def xorSum (masks : List (BitVec 96)) : BitVec 96 :=
  masks.foldr (· ^^^ ·) 0

private theorem evaluate_xorSum (masks : List (BitVec 96)) (x : Offsets) :
    evaluate (xorSum masks) x = (masks.map fun mask => evaluate mask x).sum := by
  induction masks with
  | nil => exact evaluate_zero x
  | cons m ms ih =>
    change evaluate (m ^^^ xorSum ms) x = evaluate m x + (ms.map fun mask => evaluate mask x).sum
    rw [evaluate_xor,ih]

private def coefficient (w : List (Fin 6 × Bool)) (row : BitVec 16) : BitVec 96 :=
  xorSum ((List.finRange 16).map fun q => if row.getLsbD q.val then wordMask w q else 0)

private theorem evaluate_coefficient (w : List (Fin 6 × Bool)) (row : BitVec 16) (x : Offsets) :
    evaluate (coefficient w row) x = rowValue row (signedOffset w x) := by
  have h (q : Fin 16) :
      evaluate (if row.getLsbD q.val then wordMask w q else 0) x =
        scalar (row.getLsbD q.val) * signedOffset w x q := by
    cases row.getLsbD q.val
    · simp only [scalar,Bool.false_eq_true,ite_false,evaluate_zero,zero_mul]
    · simp only [scalar,ite_true,one_mul,evaluate_wordMask]
  calc
    _ = ((List.finRange 16).map (fun q => scalar (row.getLsbD q.val) * signedOffset w x q)).sum := by
      rw [coefficient,evaluate_xorSum,List.map_map]
      exact congrArg List.sum (List.map_congr_left (fun q _ => h q))
    _ = _ := (Fin.sum_univ_def _).symm

private abbrev Input := (Fin 6 × Fin 6) ⊕ (Fin 55 × Fin 10)

private def inputMask : Input → BitVec 96
  | .inl (j,k) => coefficient (squareWord j) (stateRows k)
  | .inr (r,k) => coefficient (relatorLetters r) (radicalRows k)

private def support : Fin 6 → Fin 10 → List Input :=
  ![
    ![[.inr (14,2), .inr (37,9)], [.inr (14,2), .inr (37,5), .inr (37,9)], [], [], [], [], [],
      [], [], []],
    ![[.inr (14,1), .inr (33,9), .inr (36,1)],
      [.inr (33,9), .inr (36,1), .inr (37,5), .inr (37,9)],
      [.inr (14,1), .inr (33,9), .inr (36,1)], [], [], [], [], [], [], []],
    ![[.inr (5,2)], [.inr (5,2)], [], [.inr (29,5), .inr (49,9)], [],
      [.inr (29,5), .inr (49,9)],
      [.inr (5,7), .inr (5,9), .inr (29,5), .inr (29,7), .inr (29,9), .inr (49,9)],
      [.inr (5,7), .inr (5,9), .inr (29,5), .inr (49,9)],
      [.inr (5,7), .inr (5,9), .inr (29,5), .inr (29,7), .inr (29,9), .inr (49,9)],
      [.inr (5,7), .inr (5,9), .inr (29,5), .inr (49,9)]],
    ![[.inr (5,1)], [], [.inr (5,1)], [.inr (25,7)], [.inr (5,7), .inr (25,7), .inr (29,7)],
      [.inr (5,7), .inr (25,5), .inr (25,7), .inr (29,7), .inr (49,9)], [], [.inr (25,7)],
      [.inr (5,7), .inr (25,7), .inr (29,7)],
      [.inr (5,7), .inr (25,5), .inr (25,7), .inr (29,7), .inr (49,9)]],
    ![[], [], [], [], [.inr (11,1)], [.inr (11,1)], [.inr (11,1), .inr (21,9), .inr (49,9)],
      [.inr (11,1), .inr (21,9), .inr (49,9)], [], []],
    ![[], [], [], [], [.inr (10,1)], [.inr (10,1)], [], [],
      [.inr (10,1), .inr (17,5), .inr (17,9)], [.inr (10,1), .inr (17,5), .inr (17,9)]]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem p349_certificate_checked : ∀ (i : Fin 6) (j : Fin 10),
    coefficient (squareWord i) (radicalRows j) = xorSum ((support i j).map inputMask) := by
  decide +kernel

private theorem sum_inputMask_zero (indices : List Input) (x : Offsets)
    (hx : ∀ i, evaluate (inputMask i) x = 0) :
    evaluate (xorSum (indices.map inputMask)) x = 0 := by
  induction indices with
  | nil => exact evaluate_zero x
  | cons i indices ih =>
    change evaluate (inputMask i ^^^ xorSum (indices.map inputMask)) x = 0
    rw [evaluate_xor,hx,ih,zero_add]

theorem square_carry_mem_pointRadical (x : Offsets)
    (hsquare : ∀ i, pointState (signedOffset (squareWord i) x))
    (hrelator : ∀ r, pointRadical (signedOffset (relatorLetters r) x)) :
    ∀ i, pointRadical (signedOffset (squareWord i) x) := by
  have hin (i : Input) : evaluate (inputMask i) x = 0 := by
    rcases i with ⟨j,k⟩ | ⟨r,k⟩
    · simpa only [inputMask,evaluate_coefficient] using hsquare j k
    · simpa only [inputMask,evaluate_coefficient] using hrelator r k
  intro i j
  rw [← evaluate_coefficient,p349_certificate_checked]
  exact sum_inputMask_zero _ x hin

end Erdos1162.ExtraspecialOuterCarry
end M349

section M358
namespace Erdos1162.RegularOuterCarry

def affineFlipGenerator : Fin 6 → Fin 16 → Fin 16 := ![
  ![0,9,2,11,4,13,6,15,8,1,10,3,12,5,14,7],
  ![0,1,10,11,4,5,14,15,8,9,2,3,12,13,6,7],
  ![0,1,2,3,12,13,14,15,8,9,10,11,4,5,6,7],
  ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14],
  ![2,3,0,1,6,7,4,5,10,11,8,9,14,15,12,13],
  ![4,5,6,7,0,1,2,3,12,13,14,15,8,9,10,11]]

theorem generator_involution : ∀ i j, affineFlipGenerator i (affineFlipGenerator i j) = j := by
  decide +kernel

abbrev Letter := Fin 6 × Bool
abbrev Word := List Letter
abbrev Vector := Fin 16 → ZMod 2
abbrev Offsets := Fin 96 → ZMod 2

def commLetters (i j : Fin 6) : Word := [(i,true),(j,true),(i,false),(j,false)]

def squareLetters (i : Fin 6) : Word := [(i,true),(i,true)]

def wordPoint : Word → Fin 16 → Fin 16
  | [], j => j
  | a :: t, j => affineFlipGenerator a.1 (wordPoint t j)

def relator : Fin 22 → ExtraspecialOuterCarry.DerivedWord := ![
  .mul (.comm 0 3) (.comm 0 3),
  .mul (.comm 0 3) (.conj 0 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 1 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 2 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 3 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 4 (.inv (.comm 0 3))),
  .mul (.comm 0 3) (.conj 5 (.inv (.comm 0 3))),
  .comm 0 1,
  .comm 0 2,
  .mul (.comm 0 3) (.inv (.comm 0 3)),
  .comm 0 4,
  .comm 0 5,
  .comm 1 2,
  .comm 1 3,
  .mul (.comm 1 4) (.inv (.comm 0 3)),
  .comm 1 5,
  .comm 2 3,
  .comm 2 4,
  .mul (.comm 2 5) (.inv (.comm 0 3)),
  .comm 3 4,
  .comm 3 5,
  .comm 4 5]

theorem wordPoint_relator_letters : ∀ (r : Fin 22) (j : Fin 16),
    wordPoint (relator r).letters j = j := by
  decide +kernel

def packSourceOffsets (x : Fin 6 → Vector) : Offsets := fun k =>
  let p := (finProdFinEquiv (m := 6) (n := 16)).symm k
  x p.1 (affineFlipGenerator p.1 p.2)

@[simp] theorem packSourceOffsets_apply (x : Fin 6 → Vector) (i : Fin 6) (j : Fin 16) :
    packSourceOffsets x (finProdFinEquiv (i,j)) = x i (affineFlipGenerator i j) := by
  simp [packSourceOffsets]

def letterCoordinate (a : Letter) (j : Fin 16) : Fin 96 :=
  finProdFinEquiv (a.1, if a.2 then affineFlipGenerator a.1 j else j)

@[simp] theorem packSourceOffsets_letterCoordinate (x : Fin 6 → Vector) (a : Letter) (j : Fin 16) :
    packSourceOffsets x (letterCoordinate a j) = x a.1 (if a.2 then j else affineFlipGenerator a.1 j) := by
  rw [letterCoordinate, packSourceOffsets_apply]
  cases a.2
  · rfl
  · simp [generator_involution]

def wordOffset : Word → Offsets → Vector
  | [], _, _ => 0
  | a :: t, x, j => wordOffset t x j + x (letterCoordinate a (wordPoint t j))

def lowLabel (j : Fin 16) : Fin 16 := ⟨j.val - 8, by omega⟩

def layerCoordinates (v : Vector) (j : Fin 16) : ZMod 2 :=
  if j.val < 8 then v j else v j + v (lowLabel j)

def squareOffset (i : Fin 6) (x : Offsets) : Vector :=
  layerCoordinates (wordOffset (squareLetters i) x)

def layerCoordinateMap : Vector →ₗ[ZMod 2] Vector where
  toFun := layerCoordinates
  map_add' x y := by
    funext j
    by_cases h : j.val < 8
    · simp [layerCoordinates, h]
    · simp only [layerCoordinates, h, ite_false, Pi.add_apply]
      ac_rfl
  map_smul' c x := by
    funext j
    by_cases h : j.val < 8
    · simp [layerCoordinates, h]
    · simp [layerCoordinates, h, mul_add]

@[simp] theorem layerCoordinateMap_apply (v : Vector) (j : Fin 16) :
    layerCoordinateMap v j = layerCoordinates v j := rfl

private def p358_coord {n : ℕ} (a : BitVec n) (i : Fin n) : ZMod 2 :=
  if a.getLsbD i.val then 1 else 0

private def p358_dot {n : ℕ} (a : BitVec n) (x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i, p358_coord a i * x i

def rowFunctional (a : BitVec 16) : Vector →ₗ[ZMod 2] ZMod 2 where
  toFun := p358_dot a
  map_add' x y := by simp [p358_dot, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [p358_dot, smul_eq_mul, Finset.mul_sum, mul_left_comm]

def annihilatorSpace {n : ℕ} (rows : Fin n → BitVec 16) : Submodule (ZMod 2) Vector :=
  ⨅ i, (rowFunctional (rows i)).ker

theorem mem_annihilatorSpace {n : ℕ} (rows : Fin n → BitVec 16) (v : Vector) :
    v ∈ annihilatorSpace rows ↔ ∀ i, p358_dot (rows i) v = 0 := by
  simp only [annihilatorSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

def affinePairSumRows : Fin 4 → BitVec 16 := ![65280,43520,52224,61440]

abbrev affinePairSumSpace := annihilatorSpace affinePairSumRows

abbrev affinePairSumPointSpace := affinePairSumSpace.comap layerCoordinateMap

def constantPairSumRows : Fin 8 → BitVec 16 :=
  ![255,768,1280,2304,4352,8448,16640,33024]

abbrev constantPairSumSpace := annihilatorSpace constantPairSumRows

abbrev constantPairSumPointSpace := constantPairSumSpace.comap layerCoordinateMap

def parityZeroRadicalRows : Fin 12 → BitVec 16 := ![255,170,204,240,256,512,1024,2048,4096,8192,16384,32768]

abbrev parityZeroRadical := annihilatorSpace parityZeroRadicalRows

abbrev parityZeroPointRadical := parityZeroRadical.comap layerCoordinateMap

private theorem p358_coord_xor {n : ℕ} (a b : BitVec n) (i : Fin n) :
    p358_coord (a ^^^ b) i = p358_coord a i + p358_coord b i := by
  cases ha : a.getLsbD i.val <;> cases hb : b.getLsbD i.val <;>
    simp only [p358_coord, BitVec.getLsbD_xor, ha, hb] <;> decide

private theorem dot_xor (a b : BitVec 96) (x : Offsets) :
    p358_dot (a ^^^ b) x = p358_dot a x + p358_dot b x := by
  simp only [p358_dot, p358_coord_xor, add_mul, Finset.sum_add_distrib]

private theorem dot_zero (x : Offsets) : p358_dot (0 : BitVec 96) x = 0 := by
  simp [p358_dot, p358_coord]

private theorem dot_twoPow (i : Fin 96) (x : Offsets) : p358_dot (BitVec.twoPow 96 i.val) x = x i := by
  rw [p358_dot, Finset.sum_eq_single i]
  · simp [p358_coord, i.isLt]
  · intro j _ hj
    have hji : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp [p358_coord, hji]
  · simp

private def packedSum : List (BitVec 96) → BitVec 96
  | [] => 0
  | row :: rest => row ^^^ packedSum rest

private theorem dot_packedSum (rows : List (BitVec 96)) (x : Offsets) :
    p358_dot (packedSum rows) x = (rows.map fun r => p358_dot r x).sum := by
  induction rows with
  | nil => exact dot_zero x
  | cons r l ih => simp [packedSum, dot_xor, ih]

private def wordRow : Word → Fin 16 → BitVec 96
  | [], _ => 0
  | a :: t, j => wordRow t j ^^^ BitVec.twoPow 96 (letterCoordinate a (wordPoint t j)).val

private theorem dot_wordRow (w : Word) (x : Offsets) (j : Fin 16) :
    p358_dot (wordRow w j) x = wordOffset w x j := by
  induction w with
  | nil => exact dot_zero x
  | cons a t ih => simp [wordRow, wordOffset, dot_xor, dot_twoPow, ih]

private def p358_layerRow (w : Word) (j : Fin 16) : BitVec 96 :=
  if j.val < 8 then wordRow w j else wordRow w j ^^^ wordRow w (lowLabel j)

private theorem dot_layerRow (w : Word) (x : Offsets) (j : Fin 16) :
    p358_dot (p358_layerRow w j) x = layerCoordinates (wordOffset w x) j := by
  by_cases h : j.val < 8 <;> simp [p358_layerRow, layerCoordinates, h, dot_xor, dot_wordRow]

private def constraintRow (w : Word) (mask : BitVec 16) : BitVec 96 :=
  packedSum (List.ofFn fun j : Fin 16 => if mask.getLsbD j.val then p358_layerRow w j else 0)

private theorem dot_constraintRow (w : Word) (mask : BitVec 16) (x : Offsets) :
    p358_dot (constraintRow w mask) x = p358_dot mask (layerCoordinates (wordOffset w x)) := by
  rw [constraintRow, dot_packedSum, List.map_ofFn, List.sum_ofFn, p358_dot]
  apply Finset.sum_congr rfl
  intro j _
  cases h : mask.getLsbD j.val
  · simpa only [Function.comp_apply, p358_coord, h, Bool.false_eq_true, ite_false, zero_mul]
      using dot_zero x
  · simp [p358_coord, h, dot_layerRow]

private def fullConstantWitness : Fin 6 → Fin 8 → List (Fin 200) :=
  ![
    ![[68, 108], [], [], [], [], [], [], []],
    ![[40, 132], [], [], [], [], [], [], []],
    ![[48, 154], [], [], [], [], [], [], []],
    ![[], [], [13, 152], [13, 152], [13, 128], [13, 128], [13, 128, 152], [13, 128, 152]],
    ![[], [18, 160], [], [18, 160], [18, 104], [18, 104, 160], [18, 104], [18, 104, 160]],
    ![[], [23, 144], [23, 112], [23, 112, 144], [], [23, 144], [23, 112], [23, 112, 144]]]

private def parityZeroWitness : Fin 6 → Fin 12 → List (Fin 312) :=
  ![
    ![[0], [0], [49, 73, 124, 133], [49, 85, 112, 145], [], [], [], [], [], [], [], []],
    ![[8], [49, 124, 134], [8], [86, 194], [], [], [], [], [], [], [], []],
    ![[16], [49, 112, 147], [75, 195], [16], [], [], [], [], [], [], [], []],
    ![[], [278], [], [], [30, 207], [30, 207], [26, 30, 207], [26, 30, 207], [28, 30, 207],
      [28, 30, 207], [207], [207]],
    ![[], [], [277], [], [37, 171], [33, 37, 171], [37, 171], [33, 37, 171], [36, 37, 171],
      [171], [36, 37, 171], [171]],
    ![[], [], [], [289], [43, 182], [41, 43, 182], [42, 43, 182], [182], [43, 182],
      [41, 43, 182], [42, 43, 182], [182]]]

private theorem square_carry_of_certificate {n q : ℕ} (x : Offsets) (rows : Fin q → BitVec 16)
    (input : Fin n → BitVec 96) (witness : Fin 6 → Fin q → List (Fin n))
    (hchecked : ∀ i j, packedSum ((witness i j).map input) = constraintRow (squareLetters i) (rows j))
    (hinput : ∀ k, p358_dot (input k) x = 0) : ∀ i, squareOffset i x ∈ annihilatorSpace rows := by
  intro i
  apply (mem_annihilatorSpace rows _).mpr
  intro j
  change p358_dot (rows j) (layerCoordinates (wordOffset (squareLetters i) x)) = 0
  rw [← dot_constraintRow, ← hchecked, dot_packedSum, List.map_map]
  simp [Function.comp_def, hinput]

private def fullConstantInput (k : Fin 200) : BitVec 96 :=
  if h : k.val < 24 then
    constraintRow (squareLetters ⟨k.val / 4, by omega⟩) (affinePairSumRows ⟨k.val % 4, by omega⟩)
  else
    constraintRow (relator ⟨(k.val - 24) / 8, by have := k.isLt; omega⟩).letters
      (constantPairSumRows ⟨(k.val - 24) % 8, by omega⟩)

private def parityZeroInput (k : Fin 312) : BitVec 96 :=
  if h : k.val < 48 then
    constraintRow (squareLetters ⟨k.val / 8, by omega⟩) (constantPairSumRows ⟨k.val % 8, by omega⟩)
  else
    constraintRow (relator ⟨(k.val - 48) / 12, by have := k.isLt; omega⟩).letters
      (parityZeroRadicalRows ⟨(k.val - 48) % 12, by omega⟩)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem fullConstantWitness_checked : ∀ i j,
    packedSum ((fullConstantWitness i j).map fullConstantInput) =
      constraintRow (squareLetters i) (constantPairSumRows j) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem parityZeroWitness_checked : ∀ i j,
    packedSum ((parityZeroWitness i j).map parityZeroInput) =
      constraintRow (squareLetters i) (parityZeroRadicalRows j) := by
  decide +kernel

theorem square_mem_constantPairSumPointSpace (x : Fin 6 → Vector)
    (hsquare : ∀ i, wordOffset (squareLetters i) (packSourceOffsets x) ∈ affinePairSumPointSpace)
    (hrelator : ∀ r, wordOffset (relator r).letters (packSourceOffsets x) ∈
      constantPairSumPointSpace) :
    ∀ i, wordOffset (squareLetters i) (packSourceOffsets x) ∈ constantPairSumPointSpace := by
  have hinput (k : Fin 200) : p358_dot (fullConstantInput k) (packSourceOffsets x) = 0 := by
    unfold fullConstantInput
    split_ifs
    · rw [dot_constraintRow]
      exact (mem_annihilatorSpace _ _).mp (Submodule.mem_comap.mp (hsquare _)) _
    · rw [dot_constraintRow]
      exact (mem_annihilatorSpace _ _).mp (Submodule.mem_comap.mp (hrelator _)) _
  intro i
  exact Submodule.mem_comap.mpr (square_carry_of_certificate (packSourceOffsets x)
    constantPairSumRows fullConstantInput fullConstantWitness fullConstantWitness_checked
    hinput i)

theorem square_mem_parityZeroPointRadical (x : Fin 6 → Vector)
    (hsquare : ∀ i, wordOffset (squareLetters i) (packSourceOffsets x) ∈
      constantPairSumPointSpace)
    (hrelator : ∀ r, wordOffset (relator r).letters (packSourceOffsets x) ∈
      parityZeroPointRadical) :
    ∀ i, wordOffset (squareLetters i) (packSourceOffsets x) ∈ parityZeroPointRadical := by
  have hinput (k : Fin 312) : p358_dot (parityZeroInput k) (packSourceOffsets x) = 0 := by
    unfold parityZeroInput
    split_ifs
    · rw [dot_constraintRow]
      exact (mem_annihilatorSpace _ _).mp (Submodule.mem_comap.mp (hsquare _)) _
    · rw [dot_constraintRow]
      exact (mem_annihilatorSpace _ _).mp (Submodule.mem_comap.mp (hrelator _)) _
  intro i
  exact Submodule.mem_comap.mpr (square_carry_of_certificate (packSourceOffsets x)
    parityZeroRadicalRows parityZeroInput parityZeroWitness parityZeroWitness_checked
    hinput i)

end Erdos1162.RegularOuterCarry
end M358

section M369
namespace Erdos1162.AlgebraicNormalForm

section Monomials

def coordinateFunction (j : Fin 4) : Fin 16 → ZMod 2 :=
  fun y => if j ∈ digitSet y then 1 else 0

def monomialFunction (T : Finset (Fin 4)) : Fin 16 → ZMod 2 :=
  fun y => if T ⊆ digitSet y then 1 else 0

theorem coordinateFunction_apply (j : Fin 4) (y : Fin 16) :
    coordinateFunction j y = if j ∈ digitSet y then 1 else 0 :=
  rfl

theorem monomialFunction_apply (T : Finset (Fin 4)) (y : Fin 16) :
    monomialFunction T y = if T ⊆ digitSet y then 1 else 0 :=
  rfl

theorem monomialFunction_mul_monomialFunction (T U : Finset (Fin 4)) :
    monomialFunction T * monomialFunction U = monomialFunction (T ∪ U) := by
  funext y
  by_cases hT : T ⊆ digitSet y <;> by_cases hU : U ⊆ digitSet y <;>
    simp [monomialFunction_apply, Finset.union_subset_iff, hT, hU]

theorem monomialFunction_singleton (j : Fin 4) : monomialFunction {j} = coordinateFunction j := by
  funext y
  simp [monomialFunction_apply, coordinateFunction_apply]

theorem monomialFunction_empty : monomialFunction ∅ = 1 := by
  funext y
  simp [monomialFunction_apply]

theorem monomialFunction_eq_prod (T : Finset (Fin 4)) :
    monomialFunction T = ∏ j ∈ T, coordinateFunction j := by
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, monomialFunction_empty]
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, ← ih, ← monomialFunction_singleton,
      monomialFunction_mul_monomialFunction, Finset.insert_eq]

end Monomials

section Moebius

def moebiusTransform : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 where
  toFun c y := ∑ b, c b * monomialFunction (digitSet b) y
  map_add' c d := by
    funext y
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    funext y
    simp [Finset.mul_sum, mul_assoc]

theorem moebiusTransform_apply (c : Fin 16 → ZMod 2) (y : Fin 16) :
    moebiusTransform c y = ∑ b, c b * monomialFunction (digitSet b) y :=
  rfl

theorem moebiusTransform_apply_eq_sum_filter (c : Fin 16 → ZMod 2) (y : Fin 16) :
    moebiusTransform c y = ∑ b with digitSet b ⊆ digitSet y, c b := by
  simp [moebiusTransform_apply, monomialFunction_apply, Finset.sum_filter]

theorem moebiusTransform_eq_sum (c : Fin 16 → ZMod 2) :
    moebiusTransform c = ∑ b, c b • monomialFunction (digitSet b) := by
  funext y
  simp [moebiusTransform_apply, Finset.sum_apply]

theorem moebiusTransform_single (a : Fin 16) :
    moebiusTransform (Pi.single a 1) = monomialFunction (digitSet a) := by
  funext y
  simp [moebiusTransform_apply, Pi.single_apply]

private theorem sum_monomialFunction_mul_monomialFunction :
    ∀ a y : Fin 16, ∑ b, monomialFunction (digitSet a) b * monomialFunction (digitSet b) y =
      if y = a then 1 else 0 := by
  decide +kernel

theorem moebiusTransform_monomialFunction (a : Fin 16) :
    moebiusTransform (monomialFunction (digitSet a)) = Pi.single a 1 := by
  funext y
  rw [moebiusTransform_apply, sum_monomialFunction_mul_monomialFunction, Pi.single_apply]

theorem moebiusTransform_comp_moebiusTransform :
    moebiusTransform ∘ₗ moebiusTransform = LinearMap.id := by
  ext a y
  simp [moebiusTransform_single, moebiusTransform_monomialFunction]

@[simp]
theorem moebiusTransform_moebiusTransform (f : Fin 16 → ZMod 2) :
    moebiusTransform (moebiusTransform f) = f :=
  LinearMap.congr_fun moebiusTransform_comp_moebiusTransform f

theorem moebiusTransform_involutive : Function.Involutive moebiusTransform :=
  moebiusTransform_moebiusTransform

def moebiusEquiv : (Fin 16 → ZMod 2) ≃ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  LinearEquiv.ofInvolutive moebiusTransform moebiusTransform_involutive

@[simp]
theorem coe_moebiusEquiv : ⇑moebiusEquiv = moebiusTransform :=
  rfl

@[simp]
theorem moebiusEquiv_toLinearMap : moebiusEquiv.toLinearMap = moebiusTransform :=
  rfl

@[simp]
theorem moebiusEquiv_symm : moebiusEquiv.symm = moebiusEquiv :=
  LinearEquiv.ext fun f =>
    (LinearEquiv.symm_apply_eq moebiusEquiv).mpr (moebiusTransform_moebiusTransform f).symm

theorem sum_smul_monomialFunction_eq_iff {f c : Fin 16 → ZMod 2} :
    ∑ b, c b • monomialFunction (digitSet b) = f ↔ c = moebiusTransform f := by
  rw [← moebiusTransform_eq_sum]
  constructor
  · rintro rfl
    rw [moebiusTransform_moebiusTransform]
  · rintro rfl
    rw [moebiusTransform_moebiusTransform]

theorem existsUnique_sum_smul_monomialFunction_eq (f : Fin 16 → ZMod 2) :
    ∃! c : Fin 16 → ZMod 2, ∑ b, c b • monomialFunction (digitSet b) = f :=
  ⟨moebiusTransform f, sum_smul_monomialFunction_eq_iff.mpr rfl,
    fun _ hc => sum_smul_monomialFunction_eq_iff.mp hc⟩

end Moebius

section Derivative

def translation (i : Fin 4) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) fun y => translate y i

@[simp]
theorem translation_apply (i : Fin 4) (f : Fin 16 → ZMod 2) (y : Fin 16) :
    translation i f y = f (translate y i) :=
  rfl

def derivative (i : Fin 4) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  moebiusTransform ∘ₗ (translation i - LinearMap.id) ∘ₗ moebiusTransform

private theorem monomialFunction_translate_sub :
    ∀ (T : Finset (Fin 4)) (i : Fin 4) (y : Fin 16),
      monomialFunction T (translate y i) - monomialFunction T y =
        if i ∈ T then monomialFunction (T.erase i) y else 0 := by
  decide +kernel

theorem translation_monomialFunction_sub (i : Fin 4) (T : Finset (Fin 4)) :
    translation i (monomialFunction T) - monomialFunction T =
      if i ∈ T then monomialFunction (T.erase i) else 0 := by
  funext y
  rw [Pi.sub_apply, translation_apply, monomialFunction_translate_sub]
  split_ifs <;> rfl

theorem derivative_single (i : Fin 4) (a : Fin 16) :
    derivative i (Pi.single a 1) = if i ∈ digitSet a then Pi.single (digitErase a i) 1 else 0 := by
  rw [derivative, LinearMap.comp_apply, LinearMap.comp_apply, moebiusTransform_single,
    LinearMap.sub_apply, LinearMap.id_apply, translation_monomialFunction_sub]
  split_ifs
  · rw [← digitSet_digitErase, moebiusTransform_monomialFunction]
  · exact map_zero _

private theorem derivative_single_apply :
    ∀ (i : Fin 4) (a b : Fin 16),
      (if i ∈ digitSet a then (if b = digitErase a i then (1 : ZMod 2) else 0) else 0) =
        if i ∈ digitSet b then 0 else if translate b i = a then 1 else 0 := by
  decide +kernel

theorem derivative_apply (i : Fin 4) (v : Fin 16 → ZMod 2) (b : Fin 16) :
    derivative i v b = if i ∈ digitSet b then 0 else v (translate b i) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, derivative_single,
    ite_apply, Pi.single_apply, Pi.zero_apply, derivative_single_apply]
  by_cases h : i ∈ digitSet b <;> simp [h]

theorem derivative_apply_digitErase {i : Fin 4} {a : Fin 16} (h : i ∈ digitSet a)
    (v : Fin 16 → ZMod 2) : derivative i v (digitErase a i) = v a := by
  rw [derivative_apply, ite_eq_right (notMem_digitSet_digitErase a i), translate_digitErase h]

theorem derivative_eq (i : Fin 4) :
    derivative i = moebiusTransform ∘ₗ (translation i - LinearMap.id) ∘ₗ moebiusTransform :=
  rfl

theorem moebiusTransform_comp_derivative (i : Fin 4) :
    moebiusTransform ∘ₗ derivative i = (translation i - LinearMap.id) ∘ₗ moebiusTransform := by
  rw [derivative, ← LinearMap.comp_assoc, moebiusTransform_comp_moebiusTransform,
    LinearMap.id_comp]

theorem moebiusTransform_derivative (i : Fin 4) (v : Fin 16 → ZMod 2) :
    moebiusTransform (derivative i v) = translation i (moebiusTransform v) - moebiusTransform v :=
  LinearMap.congr_fun (moebiusTransform_comp_derivative i) v

end Derivative

section Product

def monomialMul (b : Fin 16) : (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  moebiusTransform ∘ₗ LinearMap.mulLeft (ZMod 2) (monomialFunction (digitSet b)) ∘ₗ moebiusTransform

def coeffMul : (Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) →ₗ[ZMod 2] Fin 16 → ZMod 2 :=
  ((LinearMap.mul (ZMod 2) (Fin 16 → ZMod 2)).compl₁₂ moebiusTransform moebiusTransform).compr₂
    moebiusTransform

theorem monomialMul_apply (b : Fin 16) (v : Fin 16 → ZMod 2) :
    monomialMul b v = moebiusTransform (monomialFunction (digitSet b) * moebiusTransform v) :=
  rfl

theorem coeffMul_apply (u v : Fin 16 → ZMod 2) :
    coeffMul u v = moebiusTransform (moebiusTransform u * moebiusTransform v) :=
  rfl

theorem monomialMul_single (a b : Fin 16) :
    monomialMul b (Pi.single a 1) = Pi.single (digitUnion a b) 1 := by
  rw [monomialMul_apply, moebiusTransform_single, monomialFunction_mul_monomialFunction,
    Finset.union_comm, ← digitSet_digitUnion, moebiusTransform_monomialFunction]

theorem coeffMul_single_single (a b : Fin 16) :
    coeffMul (Pi.single a 1) (Pi.single b 1) = Pi.single (digitUnion a b) 1 := by
  rw [coeffMul_apply, moebiusTransform_single, moebiusTransform_single,
    monomialFunction_mul_monomialFunction, ← digitSet_digitUnion, moebiusTransform_monomialFunction]

theorem coeffMul_comm (u v : Fin 16 → ZMod 2) : coeffMul u v = coeffMul v u := by
  rw [coeffMul_apply, coeffMul_apply, mul_comm]

theorem monomialMul_eq_coeffMul (b : Fin 16) (v : Fin 16 → ZMod 2) :
    monomialMul b v = coeffMul (Pi.single b 1) v := by
  rw [monomialMul_apply, coeffMul_apply, moebiusTransform_single]

theorem moebiusTransform_coeffMul (u v : Fin 16 → ZMod 2) :
    moebiusTransform (coeffMul u v) = moebiusTransform u * moebiusTransform v := by
  rw [coeffMul_apply, moebiusTransform_moebiusTransform]

theorem moebiusTransform_monomialMul (b : Fin 16) (v : Fin 16 → ZMod 2) :
    moebiusTransform (monomialMul b v) = monomialFunction (digitSet b) * moebiusTransform v := by
  rw [monomialMul_apply, moebiusTransform_moebiusTransform]

theorem coeffMul_apply_eq_sum (u v : Fin 16 → ZMod 2) (c : Fin 16) :
    coeffMul u v c = ∑ i, ∑ j, if digitUnion i j = c then u i * v j else 0 := by
  conv_lhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, coeffMul_single_single, Pi.single_apply, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : digitUnion i j = c
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

end Product

section Dependence

def DependsOnFirstVariables (r : ℕ) (f : Fin 16 → ZMod 2) : Prop :=
  ∀ y y' : Fin 16,
    (∀ j : Fin 4, j.val < r → coordinateFunction j y = coordinateFunction j y') → f y = f y'

private theorem coordinateFunction_eq_coordinateFunction_iff {j : Fin 4} {y y' : Fin 16} :
    coordinateFunction j y = coordinateFunction j y' ↔ (j ∈ digitSet y ↔ j ∈ digitSet y') := by
  by_cases h : j ∈ digitSet y <;> by_cases h' : j ∈ digitSet y' <;>
    simp [coordinateFunction_apply, h, h']

theorem dependsOnFirstVariables_iff {r : ℕ} {f : Fin 16 → ZMod 2} :
    DependsOnFirstVariables r f ↔ ∀ a : Fin 16, 2 ^ r ≤ a.val → moebiusTransform f a = 0 := by
  constructor
  · intro h a ha
    obtain ⟨i, hi, hir⟩ : ∃ i ∈ digitSet a, r ≤ i.val := by
      by_contra hcon
      push Not at hcon
      exact absurd ((val_lt_two_pow_iff a r).mpr hcon) (not_lt.mpr ha)
    have htr : translation i f = f := by
      funext y
      refine h _ _ fun j hj => coordinateFunction_eq_coordinateFunction_iff.mpr ?_
      exact mem_digitSet_translate_of_ne fun hji => by subst hji; omega
    have hd : derivative i (moebiusTransform f) = 0 := by
      rw [derivative, LinearMap.comp_apply, LinearMap.comp_apply, moebiusTransform_moebiusTransform,
        LinearMap.sub_apply, htr, LinearMap.id_apply, sub_self, map_zero]
    rw [← derivative_apply_digitErase hi (moebiusTransform f), hd, Pi.zero_apply]
  · intro h y y' hyy'
    rw [← moebiusTransform_moebiusTransform f, moebiusTransform_apply, moebiusTransform_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases lt_or_ge b.val (2 ^ r) with hb | hb
    · have hmem (j : Fin 4) (hj : j ∈ digitSet b) : j ∈ digitSet y ↔ j ∈ digitSet y' :=
        coordinateFunction_eq_coordinateFunction_iff.mp
          (hyy' j ((val_lt_two_pow_iff b r).mp hb j hj))
      have hsub : digitSet b ⊆ digitSet y ↔ digitSet b ⊆ digitSet y' :=
        ⟨fun hs _ hj => (hmem _ hj).mp (hs hj), fun hs _ hj => (hmem _ hj).mpr (hs hj)⟩
      rw [monomialFunction_apply, monomialFunction_apply, if_congr hsub rfl rfl]
    · rw [h b hb, zero_mul, zero_mul]

theorem dependsOnFirstVariables_monomialFunction {r : ℕ} {a : Fin 16} (h : a.val < 2 ^ r) :
    DependsOnFirstVariables r (monomialFunction (digitSet a)) := by
  rw [dependsOnFirstVariables_iff, moebiusTransform_monomialFunction]
  intro b hb
  rw [Pi.single_apply, ite_eq_right]
  rintro rfl
  omega

theorem DependsOnFirstVariables.mul {r : ℕ} {f g : Fin 16 → ZMod 2}
    (hf : DependsOnFirstVariables r f) (hg : DependsOnFirstVariables r g) :
    DependsOnFirstVariables r (f * g) :=
  fun y y' h => by rw [Pi.mul_apply, Pi.mul_apply, hf y y' h, hg y y' h]

theorem DependsOnFirstVariables.add {r : ℕ} {f g : Fin 16 → ZMod 2}
    (hf : DependsOnFirstVariables r f) (hg : DependsOnFirstVariables r g) :
    DependsOnFirstVariables r (f + g) :=
  fun y y' h => by rw [Pi.add_apply, Pi.add_apply, hf y y' h, hg y y' h]

theorem DependsOnFirstVariables.sub {r : ℕ} {f g : Fin 16 → ZMod 2}
    (hf : DependsOnFirstVariables r f) (hg : DependsOnFirstVariables r g) :
    DependsOnFirstVariables r (f - g) :=
  fun y y' h => by rw [Pi.sub_apply, Pi.sub_apply, hf y y' h, hg y y' h]

end Dependence

end Erdos1162.AlgebraicNormalForm
end M369

section M370
namespace Erdos1162

variable {ι κ k : Type*}

section Column

variable [Fintype ι] [DecidableEq ι] [Field k]

private theorem linearMap_apply_eq_sum (A : (ι → k) →ₗ[k] κ → k) (v : ι → k) (c : κ) :
    A v c = ∑ j, v j * A (Pi.single j 1) c := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [Finset.sum_apply]

variable [LinearOrder ι] [LinearOrder κ]

theorem IsLeadingPosition.map_of_column {A : (ι → k) →ₗ[k] κ → k} {v : ι → k} {a : ι} {b : κ}
    (hv : IsLeadingPosition v a) (hab : A (Pi.single a 1) b ≠ 0)
    (hlt : ∀ j < a, A (Pi.single j 1) b = 0)
    (hle : ∀ j ≤ a, ∀ c, b < c → A (Pi.single j 1) c = 0) :
    IsLeadingPosition (A v) b := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [linearMap_apply_eq_sum, Fintype.sum_eq_single a]
    · exact mul_ne_zero hv.apply_ne_zero hab
    · intro j hja
      rcases lt_or_gt_of_ne hja with h | h
      · rw [hlt j h, mul_zero]
      · rw [hv.apply_eq_zero_of_lt h, zero_mul]
  · rw [linearMap_apply_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases le_or_gt j a with h | h
    · rw [hle j h c hc, mul_zero]
    · rw [hv.apply_eq_zero_of_lt h, zero_mul]

end Column

section Stacked

variable [Zero k] {m n : ℕ} {z : Fin m → k} {s : Fin n → k}

private theorem castAdd_lt_natAdd (x : Fin m) (y : Fin n) : Fin.castAdd n x < Fin.natAdd m y := by
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

private theorem isLeadingPosition_comp_iff [LinearOrder ι] [LinearOrder κ] {v : κ → k}
    {e : ι → κ} (he : StrictMono e) {a : ι} (hup : ∀ p, e a < p → ∃ c, e c = p) :
    IsLeadingPosition (v ∘ e) a ↔ IsLeadingPosition v (e a) := by
  constructor
  · intro h
    refine ⟨h.apply_ne_zero, fun p hp => ?_⟩
    obtain ⟨c, rfl⟩ := hup p hp
    exact h.apply_eq_zero_of_lt (he.lt_iff_lt.mp hp)
  · intro h
    exact ⟨h.apply_ne_zero, fun c hc => h.apply_eq_zero_of_lt (he hc)⟩

theorem isLeadingPosition_append_natAdd_iff {a : Fin n} :
    IsLeadingPosition (Fin.append z s) (Fin.natAdd m a) ↔ IsLeadingPosition s a := by
  have hup (p : Fin (m + n)) (hp : Fin.natAdd m a < p) : ∃ c, Fin.natAdd m c = p := by
    rw [Fin.lt_def, Fin.val_natAdd] at hp
    have hpm := p.isLt
    exact ⟨⟨p.val - m, by omega⟩, Fin.ext (by rw [Fin.val_natAdd, Fin.val_mk]; omega)⟩
  rw [← isLeadingPosition_comp_iff (Fin.strictMono_natAdd m) hup,
    show Fin.append z s ∘ Fin.natAdd m = s from funext (Fin.append_right z s)]

theorem isLeadingPosition_append_castAdd_iff {a : Fin m} :
    IsLeadingPosition (Fin.append z s) (Fin.castAdd n a) ↔ IsLeadingPosition z a ∧ s = 0 := by
  rw [isLeadingPosition_iff, isLeadingPosition_iff, Fin.append_left]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨⟨ha, fun c hc => ?_⟩, funext fun c => ?_⟩
    · rw [← Fin.append_left z s c]
      exact h _ ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hc)
    · rw [Pi.zero_apply, ← Fin.append_right z s c]
      exact h _ (castAdd_lt_natAdd a c)
  · rintro ⟨⟨ha, h⟩, rfl⟩
    refine ⟨ha, fun c hc => ?_⟩
    induction c using Fin.addCases with
    | left x =>
      rw [Fin.append_left]
      exact h x ((Fin.strictMono_castAdd n).lt_iff_lt.mp hc)
    | right y => rw [Fin.append_right, Pi.zero_apply]

end Stacked

end Erdos1162
end M370

section M378
open Equiv

namespace Erdos1162

def pairLabel (j : Fin 8) : Fin 3 → ZMod 2 :=
  ![digitVector 3 j 0, digitVector 3 j 0 + digitVector 3 j 1,
    digitVector 3 j 2 + digitVector 3 j 0 * digitVector 3 j 1]

def pairLabelEquiv : Fin 8 ≃ (Fin 3 → ZMod 2) where
  toFun := pairLabel
  invFun y := ⟨((y 0).val + 2 * (y 0 + y 1).val + 4 * (y 2 + y 0 * (y 0 + y 1)).val) % 8,
    Nat.mod_lt _ (by norm_num)⟩
  left_inv := by decide +kernel
  right_inv y := by
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ZMod 2, ![a, b, c] = y :=
      ⟨y 0, y 1, y 2, by ext i; fin_cases i <;> rfl⟩
    revert a b c
    decide +kernel

@[simp] theorem coe_pairLabelEquiv : ⇑pairLabelEquiv = pairLabel :=
  rfl

def labelCoordinate (i : Fin 3) : Fin 8 → ZMod 2 :=
  fun j => pairLabel j i

def pairPerm : Perm (Fin 3 → ZMod 2) ≃* Perm (Fin 8) :=
  pairLabelEquiv.symm.permCongrHom

theorem pairPerm_apply (α : Perm (Fin 3 → ZMod 2)) (j : Fin 8) :
    pairPerm α j = pairLabelEquiv.symm (α (pairLabel j)) :=
  rfl

theorem pairLabel_pairPerm (α : Perm (Fin 3 → ZMod 2)) (j : Fin 8) :
    pairLabel (pairPerm α j) = α (pairLabel j) :=
  pairLabelEquiv.apply_symm_apply _

def pairTranslation (w : Fin 3 → ZMod 2) : Perm (Fin 8) :=
  pairPerm (Equiv.addRight w)

theorem pairLabel_pairTranslation (w : Fin 3 → ZMod 2) (j : Fin 8) :
    pairLabel (pairTranslation w j) = pairLabel j + w :=
  pairLabel_pairPerm _ j

theorem pairTranslation_zero : pairTranslation 0 = 1 := by
  rw [pairTranslation, ← map_one pairPerm]
  congr 1
  ext y : 1
  simp

theorem pairTranslation_add (w w' : Fin 3 → ZMod 2) :
    pairTranslation (w + w') = pairTranslation w * pairTranslation w' := by
  rw [pairTranslation, pairTranslation, pairTranslation, ← map_mul]
  congr 1
  ext y : 1
  simp [add_comm w w', add_assoc]

theorem pairTranslation_neg (w : Fin 3 → ZMod 2) :
    pairTranslation (-w) = (pairTranslation w)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pairTranslation_add, neg_add_cancel, pairTranslation_zero]

theorem pairTranslation_single_two_apply :
    ∀ j : Fin 8, pairTranslation (Pi.single 2 1) j = j + 4 := by
  decide +kernel

end Erdos1162
end M378

section M413
open scoped BigOperators

namespace Erdos1162.ElementaryEightCarry

private theorem direction_pivot : ∀ s : BitVec 3, s ≠ 0 → ∃ i, coord s i = 1 := by
  decide +kernel

private theorem direction_pair_pivot : ∀ s t : BitVec 3,
    s ≠ 0 → t ≠ 0 → s ≠ t → ∃ i j, coord s i * coord t j + coord s j * coord t i = 1 := by
  decide +kernel

private theorem eq_of_add_eq_zero_binary : ∀ x y : ZMod 2, x+y = 0 → x = y := by
  decide +kernel

private theorem add_self_eq_zero_binary : ∀ x : ZMod 2, x+x = 0 := by
  decide +kernel

private theorem parity_add (v w : Vector) : parity (v+w) = parity v + parity w := by
  simp [parity, Finset.sum_add_distrib]

private theorem parity_supported_at_zero (k : ZMod 2) :
    parity (fun x => if x = 0 then k else 0) = k := by
  simp [parity]

private theorem offset_scalar_of_square (s : BitVec 3) (hs : s ≠ 0) (v : Vector)
    (h : inJ3 (delta s v)) : parity v = 0 ∧ ∃ k : ZMod 2, ∀ i, first v i = k * coord s i := by
  obtain ⟨b,hb⟩ := direction_pivot s hs
  have hp : parity v = 0 := by
    simpa only [first_delta,hb,one_mul] using h.1.2 b
  refine ⟨hp,first v b,fun i => ?_⟩
  have he : first v i + coord s i * first v b = 0 := by
    simpa only [second_delta,hb,hp,one_mul,mul_zero,add_zero] using h.2 b i
  exact (eq_of_add_eq_zero_binary _ _ he).trans (mul_comm _ _)

theorem exists_offset_orientation (s : Fin 3 → BitVec 3) (v : Fin 3 → Vector)
    (hs : ∀ i, s i ≠ 0) (hinj : Function.Injective s)
    (hsquare : ∀ i, inJ3 (delta (s i) (v i)))
    (hmixed : ∀ i j, i ≠ j → inJ3 (delta (s j) (v i) + delta (s i) (v j))) :
    ∃ a : Vector, ∀ i, inJ2 (v i + delta (s i) a) := by
  have hpar (i : Fin 3) : parity (v i) = 0 :=
    (offset_scalar_of_square (s i) (hs i) (v i) (hsquare i)).1
  choose k hk using fun i => (offset_scalar_of_square (s i) (hs i) (v i) (hsquare i)).2
  have hcommon (i : Fin 3) : k i = k 0 := by
    by_cases hi : i = 0
    · rw [hi]
    obtain ⟨p,q,hpq⟩ := direction_pair_pivot (s i) (s 0) (hs i) (hs 0) (fun h => hi (hinj h))
    have hm :
        (coord (s 0) p * (k i * coord (s i) q) + coord (s 0) q * (k i * coord (s i) p)) +
        (coord (s i) p * (k 0 * coord (s 0) q) + coord (s i) q * (k 0 * coord (s 0) p)) = 0 := by
      simpa only [second_add,second_delta,hpar,hk,mul_zero,add_zero] using (hmixed i 0 hi).2 p q
    apply eq_of_add_eq_zero_binary
    calc
      k i + k 0 = (k i + k 0) * (coord (s i) p * coord (s 0) q + coord (s i) q * coord (s 0) p) := by
        rw [hpq,mul_one]
      _ = _ := by
        convert hm using 1
        ring
  let a : Vector := fun x => if x = 0 then k 0 else 0
  have hpa : parity a = k 0 := parity_supported_at_zero (k 0)
  refine ⟨a,fun i => ⟨?_,fun j => ?_⟩⟩
  · change parity (v i + delta (s i) a) = 0
    rw [parity_add,hpar,parity_delta,add_zero]
  · rw [first_add,first_delta,hpa,hk,hcommon,mul_comm (k 0)]
    exact add_self_eq_zero_binary _

end Erdos1162.ElementaryEightCarry
end M413

section M431
namespace Erdos1162.AlgebraicNormalForm

variable {k V : Type*}

section Layer

variable [Semiring k] [AddCommMonoid V] [Module k V]

def degreeLayer (C : V →ₗ[k] Fin 16 → k) (φ : Fin 16 → Finset (Fin 4)) (d : ℕ) :
    Submodule k V :=
  LinearMap.ker
    (LinearMap.funLeft k k (Subtype.val : {b : Fin 16 // (φ b).card < d} → Fin 16) ∘ₗ C)

variable {C : V →ₗ[k] Fin 16 → k} {φ : Fin 16 → Finset (Fin 4)} {d : ℕ}

@[simp]
theorem mem_degreeLayer {x : V} :
    x ∈ degreeLayer C φ d ↔ ∀ b, (φ b).card < d → C x b = 0 := by
  rw [degreeLayer, LinearMap.mem_ker, LinearMap.comp_apply, funext_iff, Subtype.forall]
  rfl

theorem le_card_of_mem_degreeLayer {x : V} {a : Fin 16} (hx : x ∈ degreeLayer C φ d)
    (ha : IsLeadingCoordinate C x a) : d ≤ (φ a).card :=
  not_lt.mp fun h => ha.apply_ne_zero (mem_degreeLayer.mp hx a h)

theorem mem_degreeLayer_of_isLeadingCoordinate (hφ : Antitone fun a => (φ a).card) {x : V}
    {a : Fin 16} (hx : IsLeadingCoordinate C x a) (ha : d ≤ (φ a).card) :
    x ∈ degreeLayer C φ d := by
  rw [mem_degreeLayer]
  intro b hb
  by_contra hne
  have hba : (φ a).card ≤ (φ b).card :=
    hφ ((isLeadingCoordinate_iff_isLeadingPosition.mp hx).le_of_apply_ne_zero hne)
  omega

theorem le_degreeLayer_of_forall_le_card (hφ : Antitone fun a => (φ a).card)
    {S : Submodule k V} (hS : ∀ a ∈ leadingSet C S, d ≤ (φ a).card) :
    S ≤ degreeLayer C φ d := by
  intro x hx
  by_cases hCx : C x = 0
  · rw [mem_degreeLayer]
    intro b _
    rw [hCx, Pi.zero_apply]
  · obtain ⟨a, ha⟩ := exists_isLeadingPosition hCx
    exact mem_degreeLayer_of_isLeadingCoordinate hφ ha (hS a (mem_leadingSet.mpr ⟨x, hx, ha⟩))

end Layer

section Antichain

private theorem card_le_three_of_isAntichain {𝒜 : Finset (Finset (Fin 4))} {i : Fin 4}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 4)))) (hi : ∀ T ∈ 𝒜, i ∉ T) :
    𝒜.card ≤ 3 := by
  have hmap (T : Finset (Fin 4)) (hT : T ∈ 𝒜) :
      (T.subtype (· ≠ i)).map (Function.Embedding.subtype (· ≠ i)) = T :=
    Finset.subtype_map_of_mem fun j hj hji => hi T hT (hji ▸ hj)
  have hinj : Set.InjOn (Finset.subtype (· ≠ i)) (𝒜 : Set (Finset (Fin 4))) := by
    intro T hT U hU h
    rw [← hmap T hT, ← hmap U hU, h]
  have hanti : IsAntichain (· ⊆ ·)
      ((𝒜.image (Finset.subtype (· ≠ i)) : Finset _) : Set (Finset {j : Fin 4 // j ≠ i})) := by
    intro X hX Y hY hXY hsub
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hY
    have hTU : T ⊆ U := by
      rw [← hmap T hT, ← hmap U hU]
      exact Finset.map_subset_map.mpr hsub
    exact h𝒜 hT hU (fun h => hXY (h ▸ rfl)) hTU
  have hcard := hanti.sperner
  rw [Finset.card_image_of_injOn hinj, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_subtype_eq] at hcard
  exact hcard

private theorem card_le_four_of_isAntichain {𝒜 : Finset (Finset (Fin 4))} {T : Finset (Fin 4)}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 4)))) (hT : T.card ≤ 1)
    (hT𝒜 : ∀ U ∈ 𝒜, ¬T ⊂ U) : 𝒜.card ≤ 4 := by
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hT

  have hsub : 𝒜 ⊆ insert {i} (𝒜.filter fun U => i ∉ U) := by
    intro U hU
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hiU : i ∈ U
    · refine Or.inl (by_contra fun hne => hT𝒜 U hU (hi.trans_ssubset ?_))
      exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hiU, Ne.symm hne⟩
    · exact Or.inr ⟨hU, hiU⟩
  have hthree : (𝒜.filter fun U => i ∉ U).card ≤ 3 :=
    card_le_three_of_isAntichain (h𝒜.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
      fun U hU => (Finset.mem_filter.mp hU).2
  calc 𝒜.card ≤ (insert {i} (𝒜.filter fun U => i ∉ U)).card := Finset.card_le_card hsub
    _ ≤ (𝒜.filter fun U => i ∉ U).card + 1 := Finset.card_insert_le _ _
    _ ≤ 4 := by omega

private theorem eq_powersetCard_two_of_isAntichain {𝒜 : Finset (Finset (Fin 4))}
    (h𝒜 : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin 4)))) (hcard : 6 ≤ 𝒜.card) :
    𝒜 = Finset.powersetCard 2 Finset.univ := by
  have hchoose : ∀ T : Finset (Fin 4), 0 < (4 : ℕ).choose T.card ∧
      (4 : ℕ).choose T.card ≤ 6 ∧ (T.card ≠ 2 → (4 : ℕ).choose T.card < 6) := by
    decide +kernel
  have hlym := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) h𝒜
  rw [Fintype.card_fin] at hlym
  have hsize : ∀ T ∈ 𝒜, T.card = 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT, hT2⟩ := hcon
    have hlt : ∑ _U ∈ 𝒜, (6 : ℚ)⁻¹ < ∑ U ∈ 𝒜, ((4 : ℕ).choose U.card : ℚ)⁻¹ := by
      refine Finset.sum_lt_sum (fun U _ => ?_) ⟨T, hT, ?_⟩
      · obtain ⟨h₀, h₆, -⟩ := hchoose U
        exact (inv_le_inv₀ (by norm_num) (by exact_mod_cast h₀)).mpr (by exact_mod_cast h₆)
      · obtain ⟨h₀, -, h₆⟩ := hchoose T
        exact (inv_lt_inv₀ (by norm_num) (by exact_mod_cast h₀)).mpr (by exact_mod_cast h₆ hT2)
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have h₆ : (6 : ℚ) ≤ 𝒜.card := by exact_mod_cast hcard
    nlinarith
  refine Finset.eq_of_subset_of_card_le
    (fun T hT => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hsize T hT⟩) ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact hcard

end Antichain

section Rigidity

variable [Field k] [AddCommGroup V] [Module k V] {C : V →ₗ[k] Fin 16 → k}
  {φ : Fin 16 → Finset (Fin 4)} {d : ℕ}

theorem degreeLayer_le_of_forall_mem_leadingSet (hC : Function.Injective C)
    (hφ : Antitone fun a => (φ a).card) {S : Submodule k V}
    (hS : ∀ a, d ≤ (φ a).card → a ∈ leadingSet C S) : degreeLayer C φ d ≤ S := by
  have : FiniteDimensional k V := FiniteDimensional.of_injective C hC

  have hsub : leadingSet C (degreeLayer C φ d) ⊆ leadingSet C (S ⊓ degreeLayer C φ d) := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := mem_leadingSet.mp ha
    have hda := le_card_of_mem_degreeLayer hx hxa
    obtain ⟨y, hy, hya⟩ := mem_leadingSet.mp (hS a hda)
    exact mem_leadingSet.mpr
      ⟨y, Submodule.mem_inf.mpr ⟨hy, mem_degreeLayer_of_isLeadingCoordinate hφ hya hda⟩, hya⟩
  have hle : Module.finrank k (degreeLayer C φ d) ≤
      Module.finrank k ↥(S ⊓ degreeLayer C φ d) := by
    rw [← card_leadingSet hC, ← card_leadingSet hC]
    exact Finset.card_le_card hsub
  rw [← Submodule.eq_of_le_of_finrank_le inf_le_right hle]
  exact inf_le_left

variable {K B : Submodule k V}

private theorem card_sdiff_leadingSet_add_finrank (hC : Function.Injective C) (hKB : K ≤ B) :
    (leadingSet C B \ leadingSet C K).card + Module.finrank k K = Module.finrank k B := by
  have hle := Finset.card_le_card (leadingSet_mono (C := C) hKB)
  rw [Finset.card_sdiff_of_subset (leadingSet_mono hKB)]
  rw [card_leadingSet hC, card_leadingSet hC] at hle ⊢
  omega

private theorem not_ssubset_of_mem_sdiff
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K) {a c : Fin 16}
    (ha : a ∈ leadingSet C B) (hc : c ∈ leadingSet C B \ leadingSet C K) : ¬φ a ⊂ φ c :=
  fun h => (Finset.mem_sdiff.mp hc).2 (hraise a c h ha)

private theorem isAntichain_image_sdiff_leadingSet
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K) :
    IsAntichain (· ⊆ ·)
      (((leadingSet C B \ leadingSet C K).image φ : Finset _) : Set (Finset (Fin 4))) := by
  intro X hX Y hY hXY hsub
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hY
  exact not_ssubset_of_mem_sdiff hraise (Finset.mem_sdiff.mp ha).1 hc
    (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hXY⟩)

theorem le_degreeLayer_two_of_finrank_add_five_le (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hφ : Antitone fun a => (φ a).card) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k K + 5 ≤ Module.finrank k B) : B ≤ degreeLayer C φ 2 := by
  refine le_degreeLayer_of_forall_le_card hφ fun a ha => ?_
  by_contra hlt
  have hfour := card_le_four_of_isAntichain (isAntichain_image_sdiff_leadingSet hraise)
    (T := φ a) (by omega) fun U hU => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hU
      exact not_ssubset_of_mem_sdiff hraise ha hc
  rw [Finset.card_image_of_injective _ hφinj] at hfour
  have := card_sdiff_leadingSet_add_finrank hC hKB
  omega

private theorem image_sdiff_leadingSet_eq_powersetCard (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k B = Module.finrank k K + 6) :
    (leadingSet C B \ leadingSet C K).image φ = Finset.powersetCard 2 Finset.univ := by
  refine eq_powersetCard_two_of_isAntichain (isAntichain_image_sdiff_leadingSet hraise) ?_
  rw [Finset.card_image_of_injective _ hφinj]
  have := card_sdiff_leadingSet_add_finrank hC hKB
  omega

private theorem mem_leadingSet_of_three_le_card (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k B = Module.finrank k K + 6) {b : Fin 16} (hb : 3 ≤ (φ b).card) :
    b ∈ leadingSet C K := by
  obtain ⟨T, hT, hT2⟩ := Finset.exists_subset_card_eq (show 2 ≤ (φ b).card by omega)
  have hmem : T ∈ (leadingSet C B \ leadingSet C K).image φ := by
    rw [image_sdiff_leadingSet_eq_powersetCard hC hφinj hKB hraise hdim]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT2⟩
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hmem
  refine hraise c b (Finset.ssubset_iff_subset_ne.mpr ⟨hT, fun h => ?_⟩) (Finset.mem_sdiff.mp hc).1
  rw [h] at hT2
  omega

private theorem mem_leadingSet_of_two_le_card (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k B = Module.finrank k K + 6) {b : Fin 16} (hb : 2 ≤ (φ b).card) :
    b ∈ leadingSet C B := by
  rcases hb.eq_or_lt with hb | hb
  · have hmem : φ b ∈ (leadingSet C B \ leadingSet C K).image φ := by
      rw [image_sdiff_leadingSet_eq_powersetCard hC hφinj hKB hraise hdim]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hb.symm⟩
    obtain ⟨c, hc, hcb⟩ := Finset.mem_image.mp hmem
    rw [← hφinj hcb]
    exact (Finset.mem_sdiff.mp hc).1
  · exact leadingSet_mono hKB (mem_leadingSet_of_three_le_card hC hφinj hKB hraise hdim hb)

theorem eq_degreeLayer_two_and_degreeLayer_three_le_of_finrank_eq_add_six
    (hC : Function.Injective C) (hφinj : Function.Injective φ) (hφ : Antitone fun a => (φ a).card)
    (hKB : K ≤ B) (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hdim : Module.finrank k B = Module.finrank k K + 6) :
    B = degreeLayer C φ 2 ∧ degreeLayer C φ 3 ≤ K :=
  ⟨le_antisymm (le_degreeLayer_two_of_finrank_add_five_le hC hφinj hφ hKB hraise (by omega))
      (degreeLayer_le_of_forall_mem_leadingSet hC hφ fun _ hb =>
        mem_leadingSet_of_two_le_card hC hφinj hKB hraise hdim hb),
    degreeLayer_le_of_forall_mem_leadingSet hC hφ fun _ hb =>
      mem_leadingSet_of_three_le_card hC hφinj hKB hraise hdim hb⟩

end Rigidity

section Card

variable [AddCommGroup V] [Module (ZMod 2) V] {C : V →ₗ[ZMod 2] Fin 16 → ZMod 2}
  {φ : Fin 16 → Finset (Fin 4)} {K B : Submodule (ZMod 2) V}

private theorem natCard_eq_two_pow_finrank (hC : Function.Injective C) (S : Submodule (ZMod 2) V) :
    Nat.card S = 2 ^ Module.finrank (ZMod 2) S := by
  have : FiniteDimensional (ZMod 2) V := FiniteDimensional.of_injective C hC
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

theorem le_degreeLayer_two_of_mul_card_le (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hφ : Antitone fun a => (φ a).card) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hcard : 32 * Nat.card K ≤ Nat.card B) : B ≤ degreeLayer C φ 2 := by
  refine le_degreeLayer_two_of_finrank_add_five_le hC hφinj hφ hKB hraise ?_
  rw [natCard_eq_two_pow_finrank hC, natCard_eq_two_pow_finrank hC] at hcard
  have hpow : 2 ^ (Module.finrank (ZMod 2) K + 5) ≤ 2 ^ Module.finrank (ZMod 2) B := by
    rw [pow_add]
    linarith
  exact (Nat.pow_le_pow_iff_right (by decide)).mp hpow

theorem eq_degreeLayer_two_and_degreeLayer_three_le_of_card_eq_mul (hC : Function.Injective C)
    (hφinj : Function.Injective φ) (hφ : Antitone fun a => (φ a).card) (hKB : K ≤ B)
    (hraise : ∀ a b, φ a ⊂ φ b → a ∈ leadingSet C B → b ∈ leadingSet C K)
    (hcard : Nat.card B = 64 * Nat.card K) :
    B = degreeLayer C φ 2 ∧ degreeLayer C φ 3 ≤ K := by
  refine eq_degreeLayer_two_and_degreeLayer_three_le_of_finrank_eq_add_six hC hφinj hφ hKB
    hraise ?_
  rw [natCard_eq_two_pow_finrank hC, natCard_eq_two_pow_finrank hC] at hcard
  have hpow : 2 ^ Module.finrank (ZMod 2) B = 2 ^ (Module.finrank (ZMod 2) K + 6) := by
    rw [pow_add, hcard]
    ring
  exact Nat.pow_right_injective le_rfl hpow

end Card

end Erdos1162.AlgebraicNormalForm
end M431

section M448
open scoped commutatorElement

namespace Erdos1162.BinaryNormalF

theorem regular45_tiny_packet_of_normal_lift {U : Type*} [Group U] [Finite U]
    (N B C : Subgroup U) [N.Normal] [B.Normal] [C.Normal] (z : U)
    (hNC : N ≤ C) (hCB : C ≤ B) (hBcomm : ⁅B, (⊤ : Subgroup U)⁆ ≤ C)
    (hzcomm : ∀ u : U, ⁅z, u⁆ ∈ C) (hCcard : Nat.card C ≤ Nat.card N * 256)
    (hcenter : (B ⊔ Subgroup.zpowers z).Normal → Nat.card (Subgroup.centralizer
      (((B ⊔ Subgroup.zpowers z).map (QuotientGroup.mk' N) : Subgroup (U ⧸ N)) :
        Set (U ⧸ N))) ≤ 256) :
    ∃ F : Subgroup (U ⧸ N), F.Normal ∧
      commutatorLog F + centralizerLog F ≤ 16 ∧ centralizerLog F ≤ 8 := by
  let p := QuotientGroup.mk' C
  have hzCenter : p z ∈ Subgroup.center (U ⧸ C) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective C y
    have h : p ⁅z,u⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr (hzcomm u)
    rw [map_commutatorElement] at h
    exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  have hzPow : ⁅Subgroup.zpowers z, (⊤ : Subgroup U)⁆ ≤ C := by
    rw [← QuotientGroup.ker_mk' C, ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective C),
      Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.coe_top, Subgroup.centralizer_univ,
      MonoidHom.map_zpowers, Subgroup.zpowers_le]
    exact hzCenter
  let D := B ⊔ Subgroup.zpowers z
  have hDcomm : ⁅D, (⊤ : Subgroup U)⁆ ≤ C := by
    rw [show D = B ⊔ Subgroup.zpowers z from rfl, Subgroup.commutator_sup_right]
    exact sup_le hBcomm hzPow
  have hCD : C ≤ D := hCB.trans le_sup_left
  let : D.Normal := Subgroup.commutator_top_right_le_iff.mp (hDcomm.trans hCD)
  let q := QuotientGroup.mk' N
  let F := D.map q
  have hFnormal : F.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective N)
  have hFcomm : ⁅F, (⊤ : Subgroup (U ⧸ N))⁆ ≤ C.map q := by
    rw [show F = D.map q from rfl, ← Subgroup.map_top_of_surjective q
      (QuotientGroup.mk'_surjective N), ← Subgroup.map_commutator]
    exact Subgroup.map_mono hDcomm
  have hmul := N.relIndex_mul_card (K := C)
  have hidx : N.relIndex C = Nat.card (C.map q) := by
    rw [← Subgroup.relIndex_ker, show q.ker = N from QuotientGroup.ker_mk' N]
  rw [hidx, inf_eq_left.mpr hNC] at hmul
  have hCmap : Nat.card (C.map q) ≤ 256 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := N))
    rw [hmul, Nat.mul_comm]
    exact hCcard
  have hd : commutatorLog F ≤ (8 : ℕ) :=
    (commutatorLog_le_iff F 8).mpr ((Subgroup.card_le_of_le hFcomm).trans hCmap)
  have hc : centralizerLog F ≤ (8 : ℕ) :=
    (centralizerLog_le_iff F 8).mpr (hcenter (inferInstanceAs D.Normal))
  rw [Nat.cast_ofNat] at hd hc
  exact ⟨F,hFnormal,(add_le_add hd hc).trans (by norm_num),hc⟩

end Erdos1162.BinaryNormalF
end M448

section M472
namespace Erdos1162

variable {G : Type*} [Group G] [Finite G] {p b : ℕ}

omit [Finite G] in
private lemma subgroup_card_power (hp : p.Prime) (hG : Nat.card G = p ^ b) (A : Subgroup G) :
    ∃ c ≤ b, Nat.card A = p ^ c := by
  apply (Nat.dvd_prime_pow hp).1
  rw [← hG]
  exact A.card_subgroup_dvd_card

theorem subgroupGrowth_of_prime_power (hp : p.Prime) (hG : Nat.card G = p ^ b) :
    SubgroupGrowth G p := by
  intro A B h
  obtain ⟨a, _, ha⟩ := subgroup_card_power hp hG A
  obtain ⟨b', _, hb⟩ := subgroup_card_power hp hG B
  have hh : Nat.card A < Nat.card B := lt_of_not_ge fun hba =>
    h.ne (Subgroup.eq_of_le_of_card_ge h.le hba)
  have hab : a < b' := by
    by_contra! hba
    exact (not_le_of_gt hh) (by rw [ha, hb]; exact Nat.pow_le_pow_right hp.pos hba)
  rw [ha, hb, mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right hp.pos hab

theorem generatingTuples_card_lower (hp : p.Prime) (hG : Nat.card G = p ^ b) :
    p ^ (b * (b - 1)) ≤ Nat.card {f : Fin b → G // Subgroup.closure (Set.range f) = ⊤} := by
  apply generatingTuples_card_lower_of_growth hp.two_le hG.ge
  · rw [hG]
    exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self b)
  · exact subgroupGrowth_of_prime_power hp hG

end Erdos1162
end M472

section M475
namespace Erdos1162

open Subgroup

variable {G : Type*} [Group G]

theorem ncard_le_ncard_mul_of_mapsTo {α β : Type*} {s : Set α} {t : Set β} (φ : α → β)
    (hs : s.Finite) (ht : t.Finite) (hst : Set.MapsTo φ s t) {n : ℕ}
    (hn : ∀ b ∈ t, (s ∩ φ ⁻¹' {b}).ncard ≤ n) : s.ncard ≤ t.ncard * n := by
  classical
  obtain ⟨s, rfl⟩ := hs.exists_finset_coe
  obtain ⟨t, rfl⟩ := ht.exists_finset_coe
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset, mul_comm]
  refine Finset.card_le_mul_card_image_of_maps_to (fun a ha => hst ha) n fun b hb => ?_
  have hfib : (↑s ∩ φ ⁻¹' {b} : Set α) = ↑{a ∈ s | φ a = b} := by
    ext a
    simp
  have hb' := hn b hb
  rw [hfib, Set.ncard_coe_finset] at hb'
  exact hb'

theorem exists_normal_relIndex_eq_of_lt {p : ℕ} [Fact p.Prime] [Finite G]
    (hG : IsPGroup p G) {K E : Subgroup G} [K.Normal] [E.Normal] (hKE : K < E) :
    ∃ L : Subgroup G, L.Normal ∧ K ≤ L ∧ L ≤ E ∧ K.relIndex L = p := by
  have hQ : IsPGroup p (G ⧸ K) := hG.to_quotient K
  have : Group.IsNilpotent (G ⧸ K) := hQ.isNilpotent
  have hE : (E.map (QuotientGroup.mk' K)).Normal :=
    Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective K)
  have hEbot : E.map (QuotientGroup.mk' K) ≠ ⊥ := by
    rw [ne_eq, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact hKE.not_ge

  have hZ := Group.IsNilpotent.inf_center_ne_bot_of_normal hEbot
  have hpZ : p ∣ Nat.card ↥(E.map (QuotientGroup.mk' K) ⊓ center (G ⧸ K)) :=
    (hQ.to_subgroup _).card_eq_or_dvd.resolve_left (by rw [Subgroup.card_eq_one]; exact hZ)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hpZ
  have hyp : orderOf (y : G ⧸ K) = p := by rw [Subgroup.orderOf_coe, hy]
  have hyZ : zpowers (y : G ⧸ K) ≤ E.map (QuotientGroup.mk' K) ⊓ center (G ⧸ K) :=
    zpowers_le.mpr y.2

  have hyn : (zpowers (y : G ⧸ K)).Normal := normal_of_le_center (hyZ.trans inf_le_right)
  refine ⟨(zpowers (y : G ⧸ K)).comap (QuotientGroup.mk' K), hyn.comap _, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (QuotientGroup.mk' K).ker := by rwa [QuotientGroup.ker_mk']
    rw [mem_comap, MonoidHom.mem_ker.mp hx']
    exact one_mem _
  · calc (zpowers (y : G ⧸ K)).comap (QuotientGroup.mk' K)
        ≤ (E.map (QuotientGroup.mk' K)).comap (QuotientGroup.mk' K) :=
          comap_mono (hyZ.trans inf_le_left)
      _ = E := by rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hKE.le]
  · have h := relIndex_ker (f := QuotientGroup.mk' K)
      (K := (zpowers (y : G ⧸ K)).comap (QuotientGroup.mk' K))
    rw [QuotientGroup.ker_mk', map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K),
      Nat.card_zpowers, hyp] at h
    exact h

theorem exists_normal_le_relIndex_eq_of_lt {p : ℕ} [Fact p.Prime] [Finite G]
    (hG : IsPGroup p G) {H E : Subgroup G} [H.Normal] [E.Normal] (hHE : H < E) :
    ∃ K : Subgroup G, K.Normal ∧ H ≤ K ∧ K ≤ E ∧ K.relIndex E = p := by

  obtain ⟨K, hK⟩ := (Set.toFinite {K : Subgroup G | K.Normal ∧ H ≤ K ∧ K < E}).exists_maximal
    ⟨H, inferInstance, le_rfl, hHE⟩
  obtain ⟨hKn, hHK, hKE⟩ := hK.1
  obtain ⟨L, hLn, hKL, hLE, hp⟩ := exists_normal_relIndex_eq_of_lt hG hKE
  obtain rfl : L = E := by
    by_contra hne
    have hLK : L ≤ K := hK.2 ⟨hLn, hHK.trans hKL, lt_of_le_of_ne hLE hne⟩ hKL
    rw [relIndex_eq_one.mpr hLK] at hp
    exact (Fact.out : p.Prime).one_lt.ne hp
  exact ⟨K, hKn, hHK, hKE.le, hp⟩

theorem mul_mem_iff_of_relIndex_le_two [Finite G] {K E : Subgroup G} (hK : K.relIndex E ≤ 2)
    {x y : G} (hx : x ∈ E) (hy : y ∈ E) :
    x * y ∈ K ↔ (x ∈ K ↔ y ∈ K) := by
  have h0 : K.relIndex E ≠ 0 := (K.subgroupOf E).index_ne_zero_of_finite
  obtain h | h : K.relIndex E = 1 ∨ K.relIndex E = 2 := by omega
  · have hEK := relIndex_eq_one.mp h
    simp [hEK hx, hEK hy, hEK (mul_mem hx hy)]
  · simpa [mem_subgroupOf] using
      mul_mem_iff_of_index_two (H := K.subgroupOf E) h (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)

theorem eq_of_relIndex_le_two_of_mem_iff [Finite G] {E K K' : Subgroup G} [E.Normal] [K.Normal]
    [K'.Normal] (hK : K ≤ E) (hK' : K' ≤ E) (h2 : K.relIndex E ≤ 2) (h2' : K'.relIndex E ≤ 2)
    {ι : Type*} {t : ι → G} (ht : normalClosure (Set.range t) = E)
    (h : ∀ i, t i ∈ K ↔ t i ∈ K') : K = K' := by

  let W : Subgroup G :=
    { carrier := {x | x ∈ E ∧ (x ∈ K ↔ x ∈ K')}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [mul_mem_iff_of_relIndex_le_two h2 hx.1 hy.1,
          mul_mem_iff_of_relIndex_le_two h2' hx.1 hy.1, hx.2, hy.2]⟩
      one_mem' := ⟨one_mem E, iff_of_true (one_mem K) (one_mem K')⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [inv_mem_iff, inv_mem_iff]; exact hx.2⟩ }
  have hW : W.Normal := by
    refine ⟨fun x hx g => ⟨Normal.conj_mem x hx.1 g, ?_⟩⟩
    have hconj : ∀ L : Subgroup G, L.Normal → (g * x * g⁻¹ ∈ L ↔ x ∈ L) := fun L hL => by
      rw [hL.mem_comm_iff, inv_mul_cancel_left]
    rw [hconj K inferInstance, hconj K' inferInstance]
    exact hx.2
  have hEW : E ≤ W := by
    rw [← ht]
    refine normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨ht ▸ subset_normalClosure (Set.mem_range_self i), h i⟩
  exact le_antisymm (fun x hx => ((hEW (hK hx)).2).mp hx) fun x hx => ((hEW (hK' hx)).2).mpr hx

theorem ncard_normal_relIndex_le_two_le [Finite G] {E : Subgroup G} [E.Normal] {d : ℕ}
    (hd : normalGenerationNumber E ≤ d) :
    {K : Subgroup G | K.Normal ∧ K ≤ E ∧ K.relIndex E ≤ 2}.ncard ≤ 2 ^ d := by
  classical
  obtain ⟨t, ht⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le hd

  calc _ ≤ (Set.univ : Set (Fin d → Bool)).ncard := by
        refine Set.ncard_le_ncard_of_injOn (fun K i => decide (t i ∈ K))
          (fun _ _ => Set.mem_univ _) ?_ (Set.toFinite _)
        rintro K ⟨hKn, hKE, hK2⟩ K' ⟨hK'n, hK'E, hK'2⟩ hKK'
        exact eq_of_relIndex_le_two_of_mem_iff hKE hK'E hK2 hK'2 ht fun i => by
          simpa using congrFun hKK' i
    _ = 2 ^ d := by simp

theorem ncard_normal_relIndex_le_two_pow_le [Finite G] (hG : IsPGroup 2 G) (E : Subgroup G)
    [E.Normal] {d : ℕ} (hd : ∀ L : Subgroup G, L.Normal → L ≤ E → normalGenerationNumber L ≤ d)
    (a : ℕ) : {H : Subgroup G | H.Normal ∧ H ≤ E ∧ H.relIndex E ≤ 2 ^ a}.ncard ≤ 2 ^ (a * d) := by
  induction a generalizing E with
  | zero =>
    calc _ ≤ ({E} : Set (Subgroup G)).ncard := by
          refine Set.ncard_le_ncard ?_ (Set.toFinite _)
          rintro H ⟨-, hHE, hH⟩
          have h0 : H.relIndex E ≠ 0 := (H.subgroupOf E).index_ne_zero_of_finite
          exact le_antisymm hHE (relIndex_eq_one.mp (by simp at hH; omega))
      _ = 2 ^ (0 * d) := by simp
  | succ a ih =>

    have hex : ∀ H ∈ {H : Subgroup G | H.Normal ∧ H ≤ E ∧ H.relIndex E ≤ 2 ^ (a + 1)},
        ∃ K : Subgroup G, (K.Normal ∧ K ≤ E ∧ K.relIndex E ≤ 2) ∧
          (H.Normal ∧ H ≤ K ∧ H.relIndex K ≤ 2 ^ a) := by
      rintro H ⟨hHn, hHE, hH⟩
      rcases hHE.lt_or_eq with hlt | rfl
      · obtain ⟨K, hKn, hHK, hKE, hK2⟩ := exists_normal_le_relIndex_eq_of_lt hG hlt
        refine ⟨K, ⟨hKn, hKE, hK2.le⟩, hHn, hHK, ?_⟩
        rw [← relIndex_mul_relIndex H K E hHK hKE, hK2, pow_succ] at hH
        exact Nat.le_of_mul_le_mul_right hH two_pos
      · exact ⟨H, ⟨hHn, le_rfl, by simp⟩, hHn, le_rfl, by simp [Nat.one_le_two_pow]⟩
    choose! φ hφ using hex
    calc _ ≤ {K : Subgroup G | K.Normal ∧ K ≤ E ∧ K.relIndex E ≤ 2}.ncard * 2 ^ (a * d) := by
          refine ncard_le_ncard_mul_of_mapsTo φ (Set.toFinite _) (Set.toFinite _)
            (fun H hH => (hφ H hH).1) ?_
          rintro K ⟨hKn, hKE, -⟩
          calc _ ≤ {H : Subgroup G | H.Normal ∧ H ≤ K ∧ H.relIndex K ≤ 2 ^ a}.ncard := by
                refine Set.ncard_le_ncard ?_ (Set.toFinite _)
                rintro H ⟨hH, hφH⟩
                rw [Set.mem_preimage, Set.mem_singleton_iff] at hφH
                rw [← hφH]
                exact (hφ H hH).2
            _ ≤ 2 ^ (a * d) := ih K fun L hL hLK => hd L hL (hLK.trans hKE)
      _ ≤ 2 ^ d * 2 ^ (a * d) :=
          Nat.mul_le_mul_right _ (ncard_normal_relIndex_le_two_le (hd E inferInstance le_rfl))
      _ = 2 ^ ((a + 1) * d) := by rw [← pow_add, add_mul, one_mul, add_comm]

end Erdos1162
end M475

section M482
namespace Erdos1162

open Subgroup

section Density

variable {ι : Type*} {F : ι → Type*} [∀ i, Group (F i)]

noncomputable def density (H : Subgroup (∀ i, F i)) (w : ι → ℕ) (i : ι) (U : Set ι) : ℝ :=
  Real.logb 2 (Nat.card (imageOver H i U)) / w i

theorem density_nonneg (H : Subgroup (∀ i, F i)) (w : ι → ℕ) (i : ι) (U : Set ι) :
    0 ≤ density H w i U := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos (Nat.card (imageOver H i U)) with h | h
  · rw [h, Nat.cast_zero, Real.logb_zero]
  · exact Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr h)

theorem density_mono [∀ i, Finite (F i)] (H : Subgroup (∀ i, F i)) (w : ι → ℕ) {i : ι}
    (hw : 0 < w i) : Monotone (density H w i) := by
  intro U U' hU
  rw [density, density, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hw)]
  exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (card_le_of_le (imageOver_mono H i hU)))

theorem logb_card_imageOver_eq_density_mul (H : Subgroup (∀ i, F i)) (w : ι → ℕ) {i : ι}
    (hw : 0 < w i) (U : Set ι) :
    Real.logb 2 (Nat.card (imageOver H i U)) = density H w i U * w i := by
  rw [density, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hw.ne')]

theorem density_le [∀ i, Finite (F i)] (H : Subgroup (∀ i, F i)) (w : ι → ℕ) {i : ι}
    (hw : 0 < w i) {κ : ℝ} (hκ : Real.logb 2 (Nat.card (F i)) ≤ κ * w i) (U : Set ι) :
    density H w i U ≤ κ := by
  rw [density, div_le_iff₀ (Nat.cast_pos.mpr hw)]
  exact (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (card_le_card_group _))).trans hκ

end Density

variable {t : ℕ} {F : Fin t → Type*} [∀ i, Group (F i)]

def IsDensityOrder (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) (σ : Equiv.Perm (Fin t)) : Prop :=
  ∀ k : Fin t, ∀ j ∈ σ '' {i | (i : ℕ) < k + 1},
    density H w j (σ '' {i | (i : ℕ) < k + 1}) ≤ density H w (σ k) (σ '' {i | (i : ℕ) < k + 1})

noncomputable def densitySequence (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ)
    (σ : Equiv.Perm (Fin t)) (k : Fin t) : ℝ :=
  density H w (σ k) (σ '' {i | (i : ℕ) < k + 1})

private theorem coe_toFinset_drop_reverse_ofFn (σ : Equiv.Perm (Fin t)) (k : Fin t) :
    ((((List.ofFn σ).reverse.drop (t - 1 - k)).toFinset : Finset (Fin t)) : Set (Fin t)) =
      σ '' {i | (i : ℕ) < k + 1} := by
  ext x
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_drop_iff_getElem, List.getElem_reverse,
    List.getElem_ofFn, List.length_reverse, List.length_ofFn, Set.mem_image, Set.mem_ofPred_eq]
  have hk := k.2
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, by simp only; omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have := i.2
    refine ⟨k - i, by omega, congrArg σ (Fin.ext ?_)⟩
    simp only
    omega

private theorem getElem_reverse_ofFn (σ : Equiv.Perm (Fin t)) (k : Fin t)
    (h : t - 1 - (k : ℕ) < (List.ofFn σ).reverse.length) :
    (List.ofFn σ).reverse[t - 1 - (k : ℕ)] = σ k := by
  have hk := k.2
  rw [List.getElem_reverse, List.getElem_ofFn]
  exact congrArg σ (Fin.ext (by simp only [List.length_ofFn]; omega))

theorem isDensityOrder_of_isGreedyPeeling {H : Subgroup (∀ i, F i)} {w : Fin t → ℕ}
    {l : List (Fin t)}
    (hl : IsGreedyPeeling (fun i (T : Finset (Fin t)) => density H w i T) Finset.univ l)
    {σ : Equiv.Perm (Fin t)} (hσ : List.ofFn σ = l.reverse) : IsDensityOrder H w σ := by
  have hl' : IsGreedyPeeling (fun i (T : Finset (Fin t)) => density H w i T) Finset.univ
      (List.ofFn σ).reverse := by
    rw [hσ, List.reverse_reverse]
    exact hl
  intro k j hj
  have hk : t - 1 - (k : ℕ) < (List.ofFn σ).reverse.length := by
    have := k.2
    rw [List.length_reverse, List.length_ofFn]
    omega
  have hset := coe_toFinset_drop_reverse_ofFn σ k
  have h := hl'.score_le hk (b := j) (by rw [← Finset.mem_coe, hset]; exact hj)
  rwa [hset, getElem_reverse_ofFn σ k hk] at h

theorem exists_isDensityOrder (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ) :
    ∃ σ, IsDensityOrder H w σ := by
  obtain ⟨l, hl⟩ :=
    exists_isGreedyPeeling (fun i (T : Finset (Fin t)) => density H w i T) Finset.univ
  obtain ⟨σ, hσ⟩ := hl.exists_perm_ofFn_eq_reverse
  exact ⟨σ, isDensityOrder_of_isGreedyPeeling hl hσ⟩

theorem IsDensityOrder.monotone_densitySequence [∀ i, Finite (F i)]
    {H : Subgroup (∀ i, F i)} {w : Fin t → ℕ} {σ : Equiv.Perm (Fin t)}
    (hσ : IsDensityOrder H w σ) (hw : ∀ i, 0 < w i) : Monotone (densitySequence H w σ) := by
  intro k k' hkk'
  have hsub : σ '' {i | (i : ℕ) < k + 1} ⊆ σ '' {i | (i : ℕ) < k' + 1} :=
    Set.image_mono fun i (hi : (i : ℕ) < k + 1) =>
      show (i : ℕ) < k' + 1 from lt_of_lt_of_le hi (Nat.succ_le_succ (Fin.le_def.mp hkk'))
  calc densitySequence H w σ k ≤ density H w (σ k) (σ '' {i | (i : ℕ) < k' + 1}) :=
        density_mono H w (hw (σ k)) hsub
    _ ≤ densitySequence H w σ k' := hσ k' (σ k) (hsub ⟨k, Nat.lt_succ_self _, rfl⟩)

theorem densitySequence_nonneg (H : Subgroup (∀ i, F i)) (w : Fin t → ℕ)
    (σ : Equiv.Perm (Fin t)) (k : Fin t) : 0 ≤ densitySequence H w σ k :=
  density_nonneg H w _ _

theorem IsDensityOrder.logb_card_imageOver_le_densitySequence_mul {H : Subgroup (∀ i, F i)}
    {w : Fin t → ℕ} {σ : Equiv.Perm (Fin t)} (hσ : IsDensityOrder H w σ) (hw : ∀ i, 0 < w i)
    {j k : Fin t} (hjk : j ≤ k) :
    Real.logb 2 (Nat.card (imageOver H (σ j) (σ '' {i | (i : ℕ) < k + 1}))) ≤
      densitySequence H w σ k * w (σ j) := by
  rw [logb_card_imageOver_eq_density_mul H w (hw (σ j))]
  exact mul_le_mul_of_nonneg_right
    (hσ k (σ j) ⟨j, Nat.lt_succ_of_le (Fin.le_def.mp hjk), rfl⟩) (Nat.cast_nonneg _)

theorem logb_card_imageOver_eq_densitySequence_mul (H : Subgroup (∀ i, F i)) {w : Fin t → ℕ}
    (hw : ∀ i, 0 < w i) (σ : Equiv.Perm (Fin t)) (k : Fin t) :
    Real.logb 2 (Nat.card (imageOver H (σ k) (σ '' {i | (i : ℕ) < k + 1}))) =
      densitySequence H w σ k * w (σ k) :=
  logb_card_imageOver_eq_density_mul H w (hw (σ k)) _

theorem densitySequence_le [∀ i, Finite (F i)] (H : Subgroup (∀ i, F i)) {w : Fin t → ℕ}
    (hw : ∀ i, 0 < w i) {κ : ℝ} (hκ : ∀ i, Real.logb 2 (Nat.card (F i)) ≤ κ * w i)
    (σ : Equiv.Perm (Fin t)) (k : Fin t) : densitySequence H w σ k ≤ κ :=
  density_le H w (hw (σ k)) (hκ (σ k)) _

end Erdos1162
end M482

section M512
open scoped BigOperators

namespace Erdos1162

variable {G L : Type*} [Group G] [Group L]

noncomputable def fixedNormalOrbitFibreEquiv (J : Subgroup G) (N : Subgroup L) [N.Normal] :
    {S : OrbitFibre J L // S.val.goursatSnd = N} ≃
      {f : J →* L ⧸ N // Function.Surjective f} := by
  let e := orbitQuotientMapEquivFibre J (L := L)
  let f (q : {f : J →* L ⧸ N // Function.Surjective f}) :
      {S : OrbitFibre J L // S.val.goursatSnd = N} :=
    ⟨e ⟨⟨N,inferInstance⟩,q⟩,orbitQuotientMapEquivFibre_goursatSnd ⟨⟨N,inferInstance⟩,q⟩⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro q q' h
    have he := e.injective (congrArg Subtype.val h)
    exact eq_of_heq (Sigma.mk.inj he).2
  · intro S
    rcases hq : e.symm S.val with ⟨⟨M,hM⟩,q⟩
    have he : e ⟨⟨M,hM⟩,q⟩ = S.val := by
      rw [← hq]
      exact e.apply_symm_apply _
    have hS := S.property
    rw [← he,orbitQuotientMapEquivFibre_goursatSnd] at hS
    change M = N at hS
    subst M
    exact ⟨q,Subtype.ext he⟩

abbrev FixedNormalWordStep (suffixes : Set (Subgroup G)) (N : Subgroup L) :=
  {S : Subgroup (G × L) // S.map (MonoidHom.fst G L) ∈ suffixes ∧
    S.map (MonoidHom.snd G L) = ⊤ ∧ S.goursatSnd = N}

noncomputable def fixedNormalWordStepEquiv (suffixes : Set (Subgroup G)) (N : Subgroup L) [N.Normal] :
    FixedNormalWordStep suffixes N ≃
      Σ J : suffixes, {f : J.val →* L ⧸ N // Function.Surjective f} := by
  let exterior (S : FixedNormalWordStep suffixes N) : Subgroup G := S.val.map (MonoidHom.fst G L)
  let localEquiv (J : suffixes) : {S : FixedNormalWordStep suffixes N // exterior S = J.val} ≃
      {S : OrbitFibre J.val L // S.val.goursatSnd = N} :=
    { toFun := fun S => ⟨⟨S.val.val,S.property,S.val.property.2.1⟩,S.val.property.2.2⟩
      invFun := fun S => ⟨⟨S.val.val,S.val.property.1.symm ▸ J.property,S.val.property.2,S.property⟩,
        S.val.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sigmaSubtypeFiberEquiv exterior (· ∈ suffixes) (fun S => S.property.1)).symm.trans
    (Equiv.sigmaCongrRight (fun J => (localEquiv J).trans (fixedNormalOrbitFibreEquiv J.val N)))

theorem fixedNormalWordStepEquiv_symm_val (suffixes : Set (Subgroup G))
    (N : Subgroup L) [N.Normal]
    (q : Σ J : suffixes, {f : J.val →* L ⧸ N // Function.Surjective f}) :
    ((fixedNormalWordStepEquiv suffixes N).symm q).val =
      (quotientFibre N q.2.val q.2.property).val := rfl

theorem card_fixedNormalWordStep [Finite G] [Finite L]
    (suffixes : Set (Subgroup G)) [Fintype suffixes] (N : Subgroup L) [N.Normal] :
    Nat.card (FixedNormalWordStep suffixes N) =
      ∑ J : suffixes, Nat.card {f : J.val →* L ⧸ N // Function.Surjective f} := by
  let : ∀ J : suffixes, Finite (J.val →* L ⧸ N) := fun J =>
    Finite.of_injective (fun f : J.val →* L ⧸ N => (f : J.val → L ⧸ N)) DFunLike.coe_injective
  let : ∀ J : suffixes, Finite {f : J.val →* L ⧸ N // Function.Surjective f} := fun _ =>
    Finite.of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_congr (fixedNormalWordStepEquiv suffixes N),Nat.card_sigma]

end Erdos1162
end M512

noncomputable section M517
open scoped Classical BigOperators

namespace Erdos1162

abbrev AbelianHallFibre {G : Type*} [Group G] (P : Subgroup G) (A : Type*) [Group A] :=
  {H : Subgroup (G × A) // H.map (MonoidHom.fst G A) = P}

namespace AbelianHallFibre

variable {G A : Type} [Group G] [CommGroup A] {P : Subgroup G}

private def p517_project (H : AbelianHallFibre P A) : H.val →* P where
  toFun x := ⟨x.val.1, H.property.le (Subgroup.mem_map_of_mem (MonoidHom.fst G A) x.property)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem project_surjective (H : AbelianHallFibre P A) :
    Function.Surjective (p517_project H) := by
  intro p
  have hp : p.val ∈ H.val.map (MonoidHom.fst G A) := H.property.symm ▸ p.property
  obtain ⟨x, hx, he⟩ := hp
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

private def projectQuotient (H : AbelianHallFibre P A) : H.val →* A ⧸ H.val.goursatSnd :=
  (QuotientGroup.mk' H.val.goursatSnd).comp ((MonoidHom.snd G A).comp H.val.subtype)

private theorem project_ker_le (H : AbelianHallFibre P A) :
    (p517_project H).ker ≤ (projectQuotient H).ker := by
  rintro ⟨⟨g, a⟩, ha⟩ h
  have hg : g = 1 := congrArg Subtype.val h
  apply (QuotientGroup.eq_one_iff a).mpr
  exact Subgroup.mem_goursatSnd.mpr (hg ▸ ha)

private def quotientHom (H : AbelianHallFibre P A) : P →* A ⧸ H.val.goursatSnd :=
  (p517_project H).liftOfSurjective (project_surjective H) ⟨projectQuotient H, project_ker_le H⟩

private theorem quotientHom_apply (H : AbelianHallFibre P A) (x : H.val) :
    quotientHom H (p517_project H x) = QuotientGroup.mk' H.val.goursatSnd x.val.2 :=
  (p517_project H).liftOfRightInverse_comp_apply (Function.surjInv (project_surjective H))
    (Function.rightInverse_surjInv (project_surjective H))
    ⟨projectQuotient H, project_ker_le H⟩ x

def code (H : AbelianHallFibre P A) : Σ N : Subgroup A, P →* A ⧸ N :=
  ⟨H.val.goursatSnd, quotientHom H⟩

private theorem mem_iff_code (H : AbelianHallFibre P A) (g : G) (a : A) :
    (g, a) ∈ H.val ↔ ∃ hg : g ∈ P, (code H).2 ⟨g, hg⟩ = QuotientGroup.mk' (code H).1 a := by
  constructor
  · intro h
    exact ⟨(p517_project H ⟨(g, a), h⟩).property, quotientHom_apply H ⟨(g, a), h⟩⟩
  · rintro ⟨hg, he⟩
    obtain ⟨⟨⟨g', a'⟩, h'⟩, hproj⟩ := project_surjective H ⟨g, hg⟩
    have hg' : g' = g := congrArg Subtype.val hproj
    have hq : quotientHom H ⟨g, hg⟩ = QuotientGroup.mk' H.val.goursatSnd a' :=
      hproj ▸ quotientHom_apply H ⟨(g', a'), h'⟩
    have hdiv : a / a' ∈ H.val.goursatSnd :=
      (QuotientGroup.eq_iff_div_mem).mp (he.symm.trans hq)
    have hm := H.val.mul_mem (Subgroup.mem_goursatSnd.mp hdiv) h'
    simpa only [Prod.mk_mul_mk, one_mul, div_mul_cancel, hg'] using hm

theorem code_injective : Function.Injective (code (P := P) (A := A)) := by
  intro H K he
  apply Subtype.ext
  ext ⟨g, a⟩
  rw [mem_iff_code H, mem_iff_code K, he]

end AbelianHallFibre

theorem card_monoidHom_le_pow_normalGen {G A : Type} [Group G] [Finite G]
    [CommGroup A] [Finite A] {d : ℕ} (hd : normalGenerationNumber (⊤ : Subgroup G) ≤ d) :
    Nat.card (G →* A) ≤ (Nat.card A) ^ d := by
  obtain ⟨x, hx⟩ :=
    exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := (⊤ : Subgroup G)) hd
  let code (f : G →* A) : Fin d → A := fun i => f (x i)
  have hinj : Function.Injective code := by
    intro f g hfg
    have hker : Subgroup.normalClosure (Set.range x) ≤ (f / g).ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i, rfl⟩
      exact MonoidHom.mem_ker.mpr (div_eq_one.mpr (congrFun hfg i))
    rw [hx] at hker
    ext y
    exact div_eq_one.mp (hker (Subgroup.mem_top y))
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective code hinj

theorem card_abelianHallFibre_le {G A : Type} [Group G] [Finite G] [CommGroup A] [Finite A]
    (P : Subgroup G) {d : ℕ} (hd : normalGenerationNumber (⊤ : Subgroup P) ≤ d) :
    Nat.card (AbelianHallFibre P A) ≤ Nat.card (Subgroup A) * (Nat.card A) ^ d := by
  classical
  let : Fintype (Subgroup A) := Fintype.ofFinite _
  let (N : Subgroup A) : Fintype (P →* A ⧸ N) := by
    let : Fintype P := Fintype.ofFinite _
    let : Fintype (A ⧸ N) := Fintype.ofFinite _
    exact Fintype.ofInjective (fun f : P →* A ⧸ N => (f : P → A ⧸ N)) DFunLike.coe_injective
  have hc := Nat.card_le_card_of_injective (AbelianHallFibre.code (P := P) (A := A))
    AbelianHallFibre.code_injective
  apply hc.trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Subgroup A, (Nat.card A) ^ d := by
      apply Finset.sum_le_sum
      intro N _
      exact (card_monoidHom_le_pow_normalGen (A := A ⧸ N) hd).trans
        (Nat.pow_le_pow_left (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)) _)
    _ = _ := by simp [Nat.card_eq_fintype_card]

end Erdos1162
end M517

noncomputable section M567
open Equiv

namespace Erdos1162

namespace ActiveOrbitCoordinates

variable {I : Type} (F : I → Type) [Finite I] [∀ i, Finite (F i)]

def fiberPermutation {G : Type} [Group G] [∀ i, MulAction G (F i)] (g : G) :
    Perm (ActiveOrbitCoordinates F) where
  toFun q := ⟨q.1,g • q.2⟩
  invFun q := ⟨q.1,g⁻¹ • q.2⟩
  left_inv := by
    rintro ⟨i,x⟩
    change (⟨i,g⁻¹ • g • x⟩ : ActiveOrbitCoordinates F) = ⟨i,x⟩
    rw [inv_smul_smul]
  right_inv := by
    rintro ⟨i,x⟩
    change (⟨i,g • g⁻¹ • x⟩ : ActiveOrbitCoordinates F) = ⟨i,x⟩
    rw [smul_inv_smul]

def permHom (G : Type) [Group G] [∀ i, MulAction G (F i)] :
    G →* Perm (Fin (Nat.card (ActiveOrbitCoordinates F))) :=
  let f : G →* Perm (ActiveOrbitCoordinates F) :=
    { toFun := fiberPermutation F
      map_one' := by
        apply Equiv.ext
        rintro ⟨i,x⟩
        change (⟨i,(1:G) • x⟩ : ActiveOrbitCoordinates F) = ⟨i,x⟩
        rw [one_smul]
      map_mul' := by
        intro g h
        apply Equiv.ext
        rintro ⟨i,x⟩
        change (⟨i,(g*h) • x⟩ : ActiveOrbitCoordinates F) = ⟨i,g • h • x⟩
        rw [mul_smul] }
  (Finite.equivFin _).permCongrHom.toMonoidHom.comp f

def label {b : ℕ} (h : Nat.card (ActiveOrbitCoordinates F) ≤ b) (i : I) (x : F i) : Fin (b+1) :=
  if hi : 1 < Nat.card (F i) then factorLabelEmbedding h
    (Finite.equivFin (ActiveOrbitCoordinates F) ⟨⟨i,hi⟩,x⟩)
  else 0

theorem label_injective {b : ℕ} (h : Nat.card (ActiveOrbitCoordinates F) ≤ b) (i : I) :
    Function.Injective (label F h i) := by
  intro x y hxy
  by_cases hi : 1 < Nat.card (F i)
  · have hσ : (⟨⟨i,hi⟩,x⟩ : ActiveOrbitCoordinates F) = ⟨⟨i,hi⟩,y⟩ :=
      (Finite.equivFin (ActiveOrbitCoordinates F)).injective ((factorLabelEmbedding h).injective
        (by simpa only [label,dite_eq_left hi] using hxy))
    exact eq_of_heq (Sigma.mk.inj_iff.mp hσ).2
  · let : Subsingleton (F i) := Finite.card_le_one_iff_subsingleton.mp (Nat.not_lt.mp hi)
    exact Subsingleton.elim x y

theorem label_smul {G : Type} [Group G] [∀ i, MulAction G (F i)] {b : ℕ}
    (h : Nat.card (ActiveOrbitCoordinates F) ≤ b) (g : G) (i : I) (x : F i) :
    label F h i (g • x) =
      (permHom F G g).viaEmbedding (factorLabelEmbedding h) (label F h i x) := by
  by_cases hi : 1 < Nat.card (F i)
  · simp only [label,dite_eq_left hi,Perm.viaEmbedding_apply]
    congr 1
    change _ = (Finite.equivFin (ActiveOrbitCoordinates F))
      (fiberPermutation F g ((Finite.equivFin (ActiveOrbitCoordinates F)).symm
        (Finite.equivFin (ActiveOrbitCoordinates F) ⟨⟨i,hi⟩,x⟩)))
    rw [Equiv.symm_apply_apply]
    rfl
  · simp only [label,dite_eq_right hi,factorLabel_zero_fixed]

theorem label_covers {b : ℕ} (h : Nat.card (ActiveOrbitCoordinates F) ≤ b)
    (k : Fin (Nat.card (ActiveOrbitCoordinates F))) :
    ∃ (i : I) (x : F i), label F h i x = factorLabelEmbedding h k := by
  let q := (Finite.equivFin (ActiveOrbitCoordinates F)).symm k
  refine ⟨q.1.val,q.2,?_⟩
  rw [label,dite_eq_left q.1.property]
  change factorLabelEmbedding h (Finite.equivFin (ActiveOrbitCoordinates F) q) =
    factorLabelEmbedding h k
  simp only [q,Equiv.apply_symm_apply]

end ActiveOrbitCoordinates

section Chart

open ActiveOrbitCoordinates

variable {b : ℕ} {K : Subgroup (Perm (Fin b))} {P O I : Type}
    [Group P] [Group O] [Finite I] (L R : I → Type)
    [∀ i, Finite (L i)] [∀ i, Finite (R i)]
    [∀ i, MulAction P (L i)] [∀ i, MulAction O (R i)]

def factorLabelChartOfOrbitGrid (split : K ≃* P × O) (grid : Fin b ≃ Σ i, L i × R i)
    (hI : Nat.card I ≤ b)
    (h : Nat.card (ActiveOrbitCoordinates L)+Nat.card (ActiveOrbitCoordinates R) ≤ b)
    (hgrid : ∀ g : K, ∀ x : Fin b,
      grid (g.val x) =
        ⟨(grid x).1,((split g).1 • (grid x).2.1,(split g).2 • (grid x).2.2)⟩) :
    FactorLabelChart K (permHom L P).range (permHom R O).range h := by
  let hL : Nat.card (ActiveOrbitCoordinates L) ≤ b := by omega
  let hR : Nat.card (ActiveOrbitCoordinates R) ≤ b := by omega
  let encodeGrid (q : Σ i, L i × R i) : Fin (b+1) × Fin (b+1) × Fin (b+1) :=
    (factorLabelEmbedding hI (Finite.equivFin I q.1),
      label L hL q.1 q.2.1,label R hR q.1 q.2.2)
  let enc (x : Fin b) := encodeGrid (grid x)
  refine FactorLabelChart.ofSplit split (permHom L P).rangeRestrict (permHom R O).rangeRestrict
    (permHom L P).rangeRestrict_surjective (permHom R O).rangeRestrict_surjective enc ?_ ?_
  · intro x y he
    apply grid.injective
    change encodeGrid (grid x) = encodeGrid (grid y) at he
    generalize grid x = q at he ⊢
    generalize grid y = q' at he ⊢
    rcases q with ⟨i,l,r⟩
    rcases q' with ⟨j,l',r'⟩
    change (factorLabelEmbedding hI (Finite.equivFin I i),label L hL i l,label R hR i r) =
      (factorLabelEmbedding hI (Finite.equivFin I j),label L hL j l',label R hR j r') at he
    have hi := (Finite.equivFin I).injective ((factorLabelEmbedding hI).injective (congrArg Prod.fst he))
    subst j
    have hl := label_injective L hL i (congrArg (fun z => z.2.1) he)
    have hr := label_injective R hR i (congrArg (fun z => z.2.2) he)
    subst l'
    subst r'
    rfl
  · intro g x
    dsimp only [enc,encodeGrid,moveFactorLabel]
    rw [hgrid g x]
    exact Prod.ext rfl (Prod.ext
      (label_smul L hL (split g).1 (grid x).1 (grid x).2.1)
      (label_smul R hR (split g).2 (grid x).1 (grid x).2.2))

end Chart

end Erdos1162
end M567

section M583
universe u v

namespace Erdos1162

def HasSocleLengthAtMost : (G : Type u) → [Group G] → ℕ → Prop
  | G, _, 0 => Subsingleton G
  | G, _, n + 1 => HasSocleLengthAtMost (G ⧸ socle G) n

variable {G : Type u} {H : Type v} [Group G] [Group H] {n m : ℕ}

theorem hasSocleLengthAtMost_zero_iff : HasSocleLengthAtMost G 0 ↔ Subsingleton G :=
  Iff.rfl

theorem hasSocleLengthAtMost_succ_iff :
    HasSocleLengthAtMost G (n + 1) ↔ HasSocleLengthAtMost (G ⧸ socle G) n :=
  Iff.rfl

variable (G n) in

theorem HasSocleLengthAtMost.of_subsingleton [Subsingleton G] : HasSocleLengthAtMost G n := by
  induction n generalizing G with
  | zero => exact ‹Subsingleton G›
  | succ n ih =>
    have := (QuotientGroup.mk'_surjective (socle G)).subsingleton
    exact ih (G ⧸ socle G)

theorem HasSocleLengthAtMost.mono (h : HasSocleLengthAtMost G n) (hnm : n ≤ m) :
    HasSocleLengthAtMost G m := by
  induction n generalizing G m with
  | zero =>
    have : Subsingleton G := h
    exact of_subsingleton G m
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact ih (G := G ⧸ socle G) h (by omega)

theorem HasSocleLengthAtMost.of_mulEquiv (e : G ≃* H) (h : HasSocleLengthAtMost G n) :
    HasSocleLengthAtMost H n := by
  induction n generalizing G H with
  | zero =>
    have : Subsingleton G := h
    exact (hasSocleLengthAtMost_zero_iff (G := H)).mpr e.symm.injective.subsingleton
  | succ n ih =>
    exact hasSocleLengthAtMost_succ_iff.mpr
      (ih (QuotientGroup.congr (socle G) (socle H) e (map_socle_mulEquiv e))
        (hasSocleLengthAtMost_succ_iff.mp h))

theorem hasSocleLengthAtMost_congr (e : G ≃* H) :
    HasSocleLengthAtMost G n ↔ HasSocleLengthAtMost H n :=
  ⟨fun h => h.of_mulEquiv e, fun h => h.of_mulEquiv e.symm⟩

theorem HasSocleLengthAtMost.quotient (X : Subgroup G) [X.Normal] (h : HasSocleLengthAtMost G n) :
    HasSocleLengthAtMost (G ⧸ X) n := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := h
    exact (hasSocleLengthAtMost_zero_iff (G := G ⧸ X)).mpr
      (QuotientGroup.mk'_surjective X).subsingleton
  | succ n ih =>

    let Y : Subgroup G := (socle (G ⧸ X)).comap (QuotientGroup.mk' X)
    have : Y.Normal := Subgroup.Normal.comap inferInstance _
    have hXY : X ≤ Y := fun x hx => by
      change QuotientGroup.mk' X x ∈ socle (G ⧸ X)
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    have hsY : socle G ≤ Y :=
      Subgroup.map_le_iff_le_comap.mp (map_socle_le_socle (QuotientGroup.mk'_surjective X))
    have hG : HasSocleLengthAtMost (G ⧸ Y) n :=
      (ih (Y.map (QuotientGroup.mk' (socle G))) (hasSocleLengthAtMost_succ_iff.mp h)).of_mulEquiv
        (QuotientGroup.quotientQuotientEquivQuotient (socle G) Y hsY)
    exact hasSocleLengthAtMost_succ_iff.mpr (hG.of_mulEquiv
      ((QuotientGroup.quotientQuotientEquivQuotient X Y hXY).symm.trans
        (QuotientGroup.quotientMulEquivOfEq (Subgroup.map_comap_eq_self_of_surjective
          (QuotientGroup.mk'_surjective X) (socle (G ⧸ X))))))

theorem HasSocleLengthAtMost.of_surjective (f : G →* H) (hf : Function.Surjective f)
    (h : HasSocleLengthAtMost G n) : HasSocleLengthAtMost H n :=
  (h.quotient f.ker).of_mulEquiv (QuotientGroup.quotientKerEquivOfSurjective f hf)

theorem HasSocleLengthAtMost.succ_of_quotient (X : Subgroup G) [X.Normal] (hX : X ≤ socle G)
    (h : HasSocleLengthAtMost (G ⧸ X) n) : HasSocleLengthAtMost G (n + 1) :=
  hasSocleLengthAtMost_succ_iff.mpr
    (h.of_surjective (QuotientGroup.map X (socle G) (MonoidHom.id G) hX)
      (QuotientGroup.map_surjective_of_surjective X (socle G) (MonoidHom.id G)
        (QuotientGroup.mk'_surjective (socle G)) hX))

theorem HasSocleLengthAtMost.succ_of_surjective (f : G →* H) (hf : Function.Surjective f)
    (hker : f.ker ≤ socle G) (h : HasSocleLengthAtMost H n) : HasSocleLengthAtMost G (n + 1) :=
  succ_of_quotient f.ker hker
    ((hasSocleLengthAtMost_congr (QuotientGroup.quotientKerEquivOfSurjective f hf)).mpr h)

theorem HasSocleLengthAtMost.of_finite [Finite G] : HasSocleLengthAtMost G (Nat.card G) := by
  suffices ∀ (k : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G ≤ k →
      HasSocleLengthAtMost G k from this _ G le_rfl
  intro k
  induction k with
  | zero =>
    intro G _ _ hG
    have := Nat.card_pos (α := G)
    omega
  | succ k ih =>
    intro G _ _ hG
    rcases subsingleton_or_nontrivial G with hG₁ | hG₁
    · exact of_subsingleton G _
    · refine ih (G ⧸ socle G) (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hG))
      have h₁ := (Subgroup.one_lt_card_iff_ne_bot (socle G)).mpr bot_lt_socle.ne'
      have h₂ := Subgroup.index_mul_card (socle G)
      rw [Subgroup.index] at h₂
      rw [← h₂]
      exact lt_mul_of_one_lt_right Nat.card_pos h₁

end Erdos1162
end M583

section M584
open scoped IsMulCommutative

namespace Erdos1162

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [IsMulCommutative N]

def conjugationRepresentation : Representation ℤ G (Additive N) :=
  (Representation.ofMulDistribMulAction (MulAut N) N).comp MulAut.conjNormal

@[simp]
theorem coe_toMul_conjugationRepresentation_apply (g : G) (x : Additive N) :
    (((conjugationRepresentation N g x).toMul : N) : G) = g * (x.toMul : G) * g⁻¹ :=
  MulAut.conjNormal_apply g x.toMul

def ConjugationModule : Type _ :=
  (conjugationRepresentation N).asModule

namespace ConjugationModule

instance addCommGroup : AddCommGroup (ConjugationModule N) :=
  inferInstanceAs (AddCommGroup (conjugationRepresentation N).asModule)

noncomputable instance module : Module (MonoidAlgebra ℤ G) (ConjugationModule N) :=
  inferInstanceAs (Module (MonoidAlgebra ℤ G) (conjugationRepresentation N).asModule)

variable {N}

def of : N ≃ ConjugationModule N :=
  Additive.ofMul

@[simp]
theorem of_mul (n m : N) : of (n * m) = of n + of m :=
  rfl

@[simp]
theorem of_one : of (1 : N) = 0 :=
  rfl

@[simp]
theorem of_inv (n : N) : of n⁻¹ = -of n :=
  rfl

@[simp]
theorem of_symm_add (x y : ConjugationModule N) : of.symm (x + y) = of.symm x * of.symm y :=
  rfl

@[simp]
theorem of_symm_zero : of.symm (0 : ConjugationModule N) = 1 :=
  rfl

@[simp]
theorem of_symm_neg (x : ConjugationModule N) : of.symm (-x) = (of.symm x)⁻¹ :=
  rfl

variable (N) in

def addEquiv : Additive N ≃+ ConjugationModule N where
  toEquiv := Additive.toMul.trans of
  map_add' _ _ := rfl

@[simp]
theorem addEquiv_apply (x : Additive N) : addEquiv N x = of x.toMul :=
  rfl

@[simp]
theorem addEquiv_symm_apply (x : ConjugationModule N) :
    (addEquiv N).symm x = Additive.ofMul (of.symm x) :=
  rfl

@[simp]
theorem single_smul_of (g : G) (n : N) :
    MonoidAlgebra.single g (1 : ℤ) • of n = of (MulAut.conjNormal g n) := by
  have h := Representation.single_smul (conjugationRepresentation N) (1 : ℤ) g
    (of n : (conjugationRepresentation N).asModule)
  rw [one_smul] at h
  exact h

theorem smul_of (g : G) (n : N) :
    MonoidAlgebra.of ℤ G g • of n = of (MulAut.conjNormal g n) :=
  single_smul_of g n

theorem coe_of_symm_smul (g : G) (x : ConjugationModule N) :
    ((of.symm (MonoidAlgebra.of ℤ G g • x) : N) : G) = g * (of.symm x : G) * g⁻¹ := by
  obtain ⟨n, rfl⟩ := of.surjective x
  rw [smul_of, Equiv.symm_apply_apply, Equiv.symm_apply_apply, MulAut.conjNormal_apply]

instance finite [Finite N] : Finite (ConjugationModule N) :=
  Finite.of_equiv N of

variable (N) in

theorem card : Nat.card (ConjugationModule N) = Nat.card N :=
  (Nat.card_congr of).symm

section Correspondence

variable (S T : Submodule (MonoidAlgebra ℤ G) (ConjugationModule N))

def toSubgroup : Subgroup G where
  carrier := {g | ∃ h : g ∈ N, of ⟨g, h⟩ ∈ S}
  mul_mem' := by
    rintro a b ⟨ha, has⟩ ⟨hb, hbs⟩
    refine ⟨N.mul_mem ha hb, ?_⟩
    have h : of (⟨a, ha⟩ * ⟨b, hb⟩ : N) ∈ S := by
      rw [of_mul]
      exact S.add_mem has hbs
    exact h
  one_mem' := ⟨N.one_mem, S.zero_mem⟩
  inv_mem' := by
    rintro a ⟨ha, has⟩
    refine ⟨N.inv_mem ha, ?_⟩
    have h : of (⟨a, ha⟩⁻¹ : N) ∈ S := by
      rw [of_inv]
      exact S.neg_mem has
    exact h

theorem mem_toSubgroup {g : G} : g ∈ toSubgroup S ↔ ∃ h : g ∈ N, of ⟨g, h⟩ ∈ S :=
  Iff.rfl

@[simp]
theorem coe_mem_toSubgroup {n : N} : (n : G) ∈ toSubgroup S ↔ of n ∈ S :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨n.2, h⟩⟩

theorem toSubgroup_le : toSubgroup S ≤ N :=
  fun _ ⟨h, _⟩ => h

instance normal_toSubgroup : (toSubgroup S).Normal where
  conj_mem g hg x := by
    obtain ⟨hgN, hgS⟩ := hg
    have h := S.smul_mem (MonoidAlgebra.of ℤ G x) hgS
    rw [smul_of] at h
    have h' := (coe_mem_toSubgroup S).mpr h
    rwa [MulAut.conjNormal_apply] at h'

variable (N) in

noncomputable def toSubmodule (H : Subgroup G) [H.Normal] :
    Submodule (MonoidAlgebra ℤ G) (ConjugationModule N) :=
  Subrepresentation.asSubmodule (ρ := conjugationRepresentation N)
    { toSubmodule := AddSubgroup.toIntSubmodule (Subgroup.toAddSubgroup (H.subgroupOf N))
      apply_mem_toSubmodule := fun g x hx => by
        change ((MulAut.conjNormal g x.toMul : N) : G) ∈ H
        rw [MulAut.conjNormal_apply]
        exact (inferInstance : H.Normal).conj_mem _ hx g }

variable {S T}

variable {H K : Subgroup G} [H.Normal] [K.Normal]

theorem mem_toSubmodule {x : ConjugationModule N} :
    x ∈ toSubmodule N H ↔ ((of.symm x : N) : G) ∈ H :=
  Iff.rfl

@[simp]
theorem of_mem_toSubmodule {n : N} : of n ∈ toSubmodule N H ↔ (n : G) ∈ H :=
  Iff.rfl

theorem toSubgroup_le_iff : toSubgroup S ≤ H ↔ S ≤ toSubmodule N H := by
  constructor
  · intro h x hx
    refine mem_toSubmodule.mpr (h ((coe_mem_toSubgroup S).mpr ?_))
    rwa [Equiv.apply_symm_apply]
  · rintro h g ⟨hg, hgS⟩
    exact h hgS

variable (S) in

@[simp]
theorem toSubmodule_toSubgroup : toSubmodule N (toSubgroup S) = S := by
  ext x
  rw [mem_toSubmodule, coe_mem_toSubgroup, Equiv.apply_symm_apply]

variable (N H) in

@[simp]
theorem toSubgroup_toSubmodule : toSubgroup (toSubmodule N H) = N ⊓ H := by
  ext g
  exact ⟨fun ⟨hN, hH⟩ => ⟨hN, hH⟩, fun ⟨hN, hH⟩ => ⟨hN, hH⟩⟩

theorem toSubgroup_toSubmodule_of_le (hH : H ≤ N) : toSubgroup (toSubmodule N H) = H := by
  rw [toSubgroup_toSubmodule, inf_eq_right.mpr hH]

@[simp]
theorem toSubgroup_le_toSubgroup_iff : toSubgroup S ≤ toSubgroup T ↔ S ≤ T := by
  rw [toSubgroup_le_iff, toSubmodule_toSubgroup]

theorem toSubgroup_mono : Monotone (toSubgroup (N := N)) :=
  fun _ _ h => toSubgroup_le_toSubgroup_iff.mpr h

theorem toSubgroup_injective : Function.Injective (toSubgroup (N := N)) :=
  fun _ _ h => le_antisymm (toSubgroup_le_toSubgroup_iff.mp h.le)
    (toSubgroup_le_toSubgroup_iff.mp h.ge)

theorem toSubmodule_mono (h : H ≤ K) : toSubmodule N H ≤ toSubmodule N K :=
  fun _ hx => h hx

@[simp]
theorem toSubgroup_bot : toSubgroup (⊥ : Submodule (MonoidAlgebra ℤ G) (ConjugationModule N)) = ⊥ :=
  le_bot_iff.mp (toSubgroup_le_iff.mpr bot_le)

@[simp]
theorem toSubgroup_top : toSubgroup (⊤ : Submodule (MonoidAlgebra ℤ G) (ConjugationModule N)) = N :=
  le_antisymm (toSubgroup_le _) fun g hg =>
    (coe_mem_toSubgroup (n := ⟨g, hg⟩) ⊤).mpr Submodule.mem_top

@[simp]
theorem toSubgroup_eq_bot_iff : toSubgroup S = ⊥ ↔ S = ⊥ := by
  rw [← toSubgroup_bot (N := N), toSubgroup_injective.eq_iff]

@[simp]
theorem toSubmodule_self : toSubmodule N N = ⊤ :=
  toSubgroup_injective (by rw [toSubgroup_toSubmodule_of_le le_rfl, toSubgroup_top])

variable (S T) in

theorem toSubgroup_sup : toSubgroup (S ⊔ T) = toSubgroup S ⊔ toSubgroup T := by
  refine le_antisymm ?_ (sup_le (toSubgroup_mono le_sup_left) (toSubgroup_mono le_sup_right))
  rw [toSubgroup_le_iff]
  exact sup_le (toSubgroup_le_iff.mp le_sup_left) (toSubgroup_le_iff.mp le_sup_right)

theorem toSubgroup_sSup (s : Set (Submodule (MonoidAlgebra ℤ G) (ConjugationModule N))) :
    toSubgroup (sSup s) = sSup (toSubgroup '' s) := by
  have : (sSup (toSubgroup '' s)).Normal :=
    Subgroup.sSup_normal _ (by rintro _ ⟨S, -, rfl⟩; infer_instance)
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [toSubgroup_le_iff]
    exact sSup_le fun S hS => toSubgroup_le_iff.mp (le_sSup ⟨S, hS, rfl⟩)
  · rintro _ ⟨S, hS, rfl⟩
    exact toSubgroup_mono (le_sSup hS)

variable (S) in

def toSubgroupEquiv : toSubgroup S ≃ S where
  toFun g := ⟨of ⟨g, toSubgroup_le S g.2⟩,
    (coe_mem_toSubgroup (n := ⟨g, toSubgroup_le S g.2⟩) S).mp g.2⟩
  invFun x := ⟨((of.symm (x : ConjugationModule N) : N) : G),
    (coe_mem_toSubgroup S).mpr (by rw [Equiv.apply_symm_apply]; exact x.2)⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (of.apply_symm_apply (x : ConjugationModule N))

@[simp]
theorem coe_toSubgroupEquiv_apply (g : toSubgroup S) :
    (toSubgroupEquiv S g : ConjugationModule N) = of (⟨g, toSubgroup_le S g.2⟩ : N) :=
  rfl

variable (S) in

theorem card_toSubgroup : Nat.card (toSubgroup S) = Nat.card S :=
  Nat.card_congr (toSubgroupEquiv S)

variable (N) in

noncomputable def submoduleOrderIso :
    Submodule (MonoidAlgebra ℤ G) (ConjugationModule N) ≃o
      {L : Subgroup G // L.Normal ∧ L ≤ N} where
  toFun S := ⟨toSubgroup S, inferInstance, toSubgroup_le S⟩
  invFun L := @toSubmodule _ _ N _ _ L.1 L.2.1
  left_inv S := toSubmodule_toSubgroup S
  right_inv L := Subtype.ext (@toSubgroup_toSubmodule_of_le _ _ N _ _ L.1 L.2.1 L.2.2)
  map_rel_iff' := toSubgroup_le_toSubgroup_iff

@[simp]
theorem coe_submoduleOrderIso_apply : (submoduleOrderIso N S : Subgroup G) = toSubgroup S :=
  rfl

variable (S) in

theorem isSimpleModule_iff_isMinimalNormal :
    IsSimpleModule (MonoidAlgebra ℤ G) S ↔ IsMinimalNormal (toSubgroup S) := by
  rw [isSimpleModule_iff_isAtom]
  constructor
  · intro hS
    refine ⟨inferInstance, fun h => hS.1 (toSubgroup_eq_bot_iff.mp h), fun L hL hL₀ hLS => ?_⟩
    have hLN : L ≤ N := hLS.trans (toSubgroup_le S)
    have hT : toSubmodule N L ≤ S := by
      rw [← toSubgroup_le_toSubgroup_iff, toSubgroup_toSubmodule_of_le hLN]
      exact hLS
    rcases hS.le_iff.mp hT with h | h
    · exact absurd (by rw [← toSubgroup_toSubmodule_of_le hLN, h, toSubgroup_bot]) hL₀
    · rw [← h, toSubgroup_toSubmodule_of_le hLN]
  · intro hM
    refine ⟨fun h => hM.ne_bot (toSubgroup_eq_bot_iff.mpr h), fun T hT => ?_⟩
    by_contra hT₀
    exact hT.ne (toSubgroup_injective (hM.eq_of_le inferInstance
      (fun h => hT₀ (toSubgroup_eq_bot_iff.mp h)) (toSubgroup_mono hT.le)))

theorem isMinimalNormal_iff_isSimpleModule (hH : H ≤ N) :
    IsMinimalNormal H ↔ IsSimpleModule (MonoidAlgebra ℤ G) (toSubmodule N H) := by
  rw [isSimpleModule_iff_isMinimalNormal, toSubgroup_toSubmodule_of_le hH]

theorem image_toSubgroup_setOf_isSimpleModule (hH : H ≤ N) :
    toSubgroup '' {S : Submodule (MonoidAlgebra ℤ G) (ConjugationModule N) |
      IsSimpleModule (MonoidAlgebra ℤ G) S ∧ S ≤ toSubmodule N H} =
      {E : Subgroup G | IsMinimalNormal E ∧ E ≤ H} := by
  ext E
  constructor
  · rintro ⟨S, ⟨hS, hSH⟩, rfl⟩
    refine ⟨(isSimpleModule_iff_isMinimalNormal S).mp hS, ?_⟩
    rw [← toSubgroup_toSubmodule_of_le hH]
    exact toSubgroup_mono hSH
  · rintro ⟨hE, hEH⟩
    have := hE.normal
    have hEN := hEH.trans hH
    exact ⟨toSubmodule N E, ⟨(isMinimalNormal_iff_isSimpleModule hEN).mp hE,
      toSubmodule_mono hEH⟩, toSubgroup_toSubmodule_of_le hEN⟩

end Correspondence

section Semisimple

theorem sSup_isMinimalNormal_le [IsSemisimpleModule (MonoidAlgebra ℤ G) (ConjugationModule N)]
    (H : Subgroup G) [H.Normal] (hH : H ≤ N) :
    sSup {E : Subgroup G | IsMinimalNormal E ∧ E ≤ H} = H := by
  rw [← image_toSubgroup_setOf_isSimpleModule hH, ← toSubgroup_sSup,
    IsSemisimpleModule.sSup_simples_le, toSubgroup_toSubmodule_of_le hH]

variable (N) in

theorem isSemisimpleModule_iff :
    IsSemisimpleModule (MonoidAlgebra ℤ G) (ConjugationModule N) ↔
      sSup {E : Subgroup G | IsMinimalNormal E ∧ E ≤ N} = N := by
  refine ⟨fun _ => sSup_isMinimalNormal_le N le_rfl, fun h =>
    IsSemisimpleModule.of_sSup_simples_eq_top (toSubgroup_injective ?_)⟩
  have himage := image_toSubgroup_setOf_isSimpleModule (N := N) (H := N) le_rfl
  rw [toSubmodule_self] at himage
  simp only [le_top, and_true] at himage
  rw [toSubgroup_sSup, himage, h, toSubgroup_top]

variable (N) in

theorem le_socle [IsSemisimpleModule (MonoidAlgebra ℤ G) (ConjugationModule N)] :
    N ≤ socle G :=
  calc N = sSup {E : Subgroup G | IsMinimalNormal E ∧ E ≤ N} :=
        (sSup_isMinimalNormal_le N le_rfl).symm
    _ ≤ socle G := sSup_le fun _ hE => hE.1.le_socle

end Semisimple

end ConjugationModule

end Erdos1162
end M584

section M590
namespace Erdos1162

variable {k G M : Type*} [Ring k] [Group G] [AddCommGroup M] [Module (MonoidAlgebra k G) M]

namespace IsotypicConstituents

noncomputable def largeMultiplicityAction (κ : IsotypicConstituents (MonoidAlgebra k G) M)
    (t : ℕ) :
    G →* ∀ c : largeMultiplicityComponents (MonoidAlgebra k G) M t, Equiv.Perm (κ.constituent c) :=
  MonoidHom.pi fun c =>
    (MulAction.toPermHom (MonoidAlgebra k G)ˣ (κ.constituent c)).comp
      (MonoidAlgebra.of k G).toHomUnits

variable (κ : IsotypicConstituents (MonoidAlgebra k G) M) (t : ℕ)

@[simp]
theorem coe_largeMultiplicityAction_apply (g : G)
    (c : largeMultiplicityComponents (MonoidAlgebra k G) M t) (s : κ.constituent c) :
    ((κ.largeMultiplicityAction t g c s : κ.constituent c) : M) =
      MonoidAlgebra.of k G g • (s : M) :=
  rfl

theorem mem_ker_largeMultiplicityAction_iff (g : G) :
    g ∈ (κ.largeMultiplicityAction t).ker ↔
      ∀ x ∈ largeMultiplicityPart (MonoidAlgebra k G) M t, MonoidAlgebra.of k G g • x = x := by
  rw [κ.smul_eq_self_on_largeMultiplicityPart_iff, MonoidHom.mem_ker]
  constructor
  · intro h c hc s hs
    exact congrArg (fun σ => ((σ ⟨c, hc⟩ ⟨s, hs⟩ : κ.constituent c) : M)) h
  · intro h
    funext c
    exact Equiv.ext fun s => Subtype.ext (h c c.2 s s.2)

theorem index_ker_largeMultiplicityAction_le [Finite M] {b : ℕ}
    (hb : ∀ c ∈ largeMultiplicityComponents (MonoidAlgebra k G) M t,
      Nat.card (κ.constituent c) ≤ b) :
    (κ.largeMultiplicityAction t).ker.index ≤
      b.factorial ^ (largeMultiplicityComponents (MonoidAlgebra k G) M t).ncard := by
  set C := largeMultiplicityComponents (MonoidAlgebra k G) M t

  let ι (c : C) : κ.constituent c ↪ Fin b :=
    (Finite.equivFin (κ.constituent c)).toEmbedding.trans (Fin.castLEEmb (hb c c.2))
  let F : (∀ c : C, Equiv.Perm (κ.constituent c)) → C → Equiv.Perm (Fin b) :=
    fun σ c => Equiv.Perm.viaEmbeddingHom (ι c) (σ c)
  have hF : Function.Injective F := fun σ τ h =>
    funext fun c => Equiv.Perm.viaEmbeddingHom_injective (ι c) (congrFun h c)
  rw [Subgroup.index_ker]
  calc Nat.card (κ.largeMultiplicityAction t).range
      ≤ Nat.card (∀ c : C, Equiv.Perm (κ.constituent c)) := Subgroup.card_le_card_group _
    _ ≤ Nat.card (C → Equiv.Perm (Fin b)) := Nat.card_le_card_of_injective F hF
    _ = b.factorial ^ C.ncard := by
        rw [Nat.card_fun, Nat.card_perm, Nat.card_fin, Nat.card_coe_set_eq]

end IsotypicConstituents

end Erdos1162
end M590

section M591
open scoped ArithmeticFunction.Omega

namespace Erdos1162

theorem cardFactors_prod_eq_sum {ι : Type*} (s : Finset ι) {f : ι → ℕ}
    (hf : ∀ i ∈ s, f i ≠ 0) : Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  have h0 : (s.val.map f).prod ≠ 0 := by
    rw [← Finset.prod_eq_multiset_prod]
    exact Finset.prod_ne_zero_iff.mpr hf
  rw [Finset.prod_eq_multiset_prod, ArithmeticFunction.cardFactors_multiset_prod h0,
    Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

namespace IsotypicConstituents

noncomputable def linearEquivPi [Finite M] [IsSemisimpleModule R M]
    (κ : IsotypicConstituents R M) :
    M ≃ₗ[R] ∀ c : isotypicComponents R M, Fin (isotypicMultiplicity c) → κ.constituent c :=
  haveI := Classical.decEq (isotypicComponents R M)
  haveI := Fintype.ofFinite (isotypicComponents R M)
  (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun c : isotypicComponents R M => (c : Submodule R M))
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents R M))
        (by rw [← sSup_eq_iSup', sSup_isotypicComponents]))).symm.trans
    ((DirectSum.linearEquivFunOnFintype R _ _).trans (LinearEquiv.piCongrRight κ.linearEquiv))

variable [Finite M] [IsSemisimpleModule R M] [Fintype (isotypicComponents R M)]

theorem card_eq_prod_card_constituent_pow (κ : IsotypicConstituents R M) :
    Nat.card M = ∏ c, Nat.card (κ.constituent c) ^ isotypicMultiplicity c := by
  rw [Nat.card_congr κ.linearEquivPi.toEquiv, Nat.card_pi]
  simp [Nat.card_fun]

theorem cardFactors_card_eq_sum (κ : IsotypicConstituents R M) :
    Ω (Nat.card M) = ∑ c, isotypicMultiplicity c * Ω (Nat.card (κ.constituent c)) := by
  rw [κ.card_eq_prod_card_constituent_pow,
    cardFactors_prod_eq_sum _ fun c _ => pow_ne_zero _ Nat.card_pos.ne']
  simp [ArithmeticFunction.cardFactors_pow]

end IsotypicConstituents

variable (R M) in

theorem ncard_largeMultiplicityComponents_le_sqrt [Finite M] [IsSemisimpleModule R M] {a : ℕ}
    (ha : Ω (Nat.card M) ≤ a) :
    (largeMultiplicityComponents R M (Nat.sqrt a)).ncard ≤ Nat.sqrt a := by
  classical
  obtain ⟨κ⟩ := nonempty_isotypicConstituents R M
  have := Fintype.ofFinite (isotypicComponents R M)
  set t := Nat.sqrt a
  set s := Finset.univ.filter fun c : isotypicComponents R M => t < isotypicMultiplicity c
  have hs : largeMultiplicityComponents R M t = s := by
    ext c
    simp [s, largeMultiplicityComponents]
  have hsum : s.card * (t + 1) ≤ a := by
    refine le_trans ?_ ha
    rw [κ.cardFactors_card_eq_sum]
    calc s.card * (t + 1) = ∑ c ∈ s, (t + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ c ∈ s, isotypicMultiplicity c * Ω (Nat.card (κ.constituent c)) := by
          refine Finset.sum_le_sum fun c hc => ?_
          have h₁ : t + 1 ≤ isotypicMultiplicity c := (Finset.mem_filter.mp hc).2
          have := IsSimpleModule.nontrivial R (κ.constituent c)
          have h₂ : 1 ≤ Ω (Nat.card (κ.constituent c)) :=
            ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr Finite.one_lt_card
          simpa using Nat.mul_le_mul h₁ h₂
      _ ≤ ∑ c, isotypicMultiplicity c * Ω (Nat.card (κ.constituent c)) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hlt : s.card * (t + 1) < (t + 1) * (t + 1) :=
    hsum.trans_lt (by simpa [sq] using Nat.lt_succ_sqrt' a)
  rw [hs, Set.ncard_coe_finset]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hlt)

end Erdos1162
end M591
