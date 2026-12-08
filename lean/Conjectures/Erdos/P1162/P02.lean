import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Group.Commutator
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.Colex
import Mathlib.Data.BitVec
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Atoms
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.SymmDiff
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Maschke
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M87
namespace Erdos1162

variable {G H A : Type*} [Group G] [Group H] [Group A] [IsMulCommutative A]

instance isMulCommutative_quotient (D : Subgroup A) : IsMulCommutative (A ⧸ D) :=
  IsMulCommutative.of_comm fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm' a b]

theorem exists_surjective_comp_eq_mk'_comp (ψ : G →* H) (hψ : Function.Surjective ψ)
    (φ : G →* A) (hφ : Function.Surjective φ) :
    ∃ χ : H →* A ⧸ ψ.ker.map φ, Function.Surjective χ ∧
      χ.comp ψ = (QuotientGroup.mk' (ψ.ker.map φ)).comp φ := by

  have hle : ψ.ker ≤ ((QuotientGroup.mk' (ψ.ker.map φ)).comp φ).ker := fun g hg => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact Subgroup.mem_map_of_mem φ hg
  have hχ := ψ.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hψ) ⟨_, hle⟩
  refine ⟨ψ.liftOfSurjective hψ ⟨_, hle⟩, fun x => ?_, hχ⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (ψ.ker.map φ) x
  obtain ⟨g, rfl⟩ := hφ a
  exact ⟨ψ g, DFunLike.congr_fun hχ g⟩

end Erdos1162
end M87

section M89
namespace Erdos1162

open Subgroup

variable {J Q : Type*} [Group J] [Group Q] {p : ℕ} [hp : Fact p.Prime]

private lemma exists_coprime_orderOf_pow_prime_pow [Finite J] (x : J) :
    ∃ b, (orderOf (x ^ p ^ b)).Coprime p := by
  refine ⟨(orderOf x).factorization p, ?_⟩
  rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) (Nat.ordProj_dvd _ _)]
  exact (Nat.coprime_ordCompl hp.out (orderOf_pos x).ne').symm

private lemma sylow_sup_normalClosure_eq_top [Finite J] (P : Sylow p J) :
    (P : Subgroup J) ⊔ normalClosure {x : J | (orderOf x).Coprime p} = ⊤ := by
  set N := normalClosure {x : J | (orderOf x).Coprime p}

  have hquot : IsPGroup p (J ⧸ N) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨b, hb⟩ := exists_coprime_orderOf_pow_prime_pow (p := p) x
    refine ⟨b, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact subset_normalClosure hb
  obtain ⟨c, hc⟩ := IsPGroup.iff_card.mp hquot

  have hdvd : ((P : Subgroup J) ⊔ N).index ∣ p ^ c := by
    rw [← index_map_eq _ (QuotientGroup.mk'_surjective N)
      (by rw [QuotientGroup.ker_mk']; exact le_sup_right), ← hc]
    exact index_dvd_card _
  obtain ⟨d, -, hd⟩ := (Nat.dvd_prime_pow hp.out).mp hdvd
  rw [← index_eq_one, hd]
  rcases d with _ | d
  · rfl
  · 
    have hP : ((P : Subgroup J) ⊔ N).index ∣ (P : Subgroup J).index := index_dvd_of_le le_sup_left
    rw [hd] at hP
    exact absurd ((dvd_pow_self p d.succ_ne_zero).trans hP) P.not_dvd_index

private lemma normalClosure_le_ker (hQ : IsPGroup p Q) (f : J →* Q) :
    normalClosure {x : J | (orderOf x).Coprime p} ≤ f.ker := by
  refine normalClosure_le_normal fun x (hx : (orderOf x).Coprime p) => ?_
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hQ (f x)
  have hdvd : p ^ k ∣ orderOf x := hk ▸ orderOf_map_dvd f x
  have hone : p ^ k = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left k hx.symm) hdvd
  rw [SetLike.mem_coe, MonoidHom.mem_ker, ← orderOf_eq_one_iff, hk, hone]

theorem eq_of_eqOn_sylow [Finite J] (hQ : IsPGroup p Q) (P : Sylow p J) {f g : J →* Q}
    (h : ∀ x ∈ P, f x = g x) : f = g := by
  have hle : (P : Subgroup J) ⊔ normalClosure {x : J | (orderOf x).Coprime p} ≤ f.eqLocus g :=
    sup_le h fun x hx => by
      change f x = g x
      rw [MonoidHom.mem_ker.mp (normalClosure_le_ker hQ f hx),
        MonoidHom.mem_ker.mp (normalClosure_le_ker hQ g hx)]
  rw [sylow_sup_normalClosure_eq_top P] at hle
  exact MonoidHom.ext fun x => hle (mem_top x)

theorem surjective_comp_subtype_sylow [Finite J] (hQ : IsPGroup p Q) (P : Sylow p J)
    {f : J →* Q} (hf : Function.Surjective f) :
    Function.Surjective (f.comp (P : Subgroup J).subtype) := by
  rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype]
  have hsup := congrArg (map f) (sylow_sup_normalClosure_eq_top P)
  rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr (normalClosure_le_ker hQ f), sup_bot_eq,
    ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hf] at hsup
  exact hsup

theorem card_surjective_hom_le_card_surjective_hom_sylow [Finite J] [Finite Q]
    (hQ : IsPGroup p Q) (P : Sylow p J) :
    Nat.card {f : J →* Q // Function.Surjective f} ≤
      Nat.card {f : P →* Q // Function.Surjective f} := by
  have : Finite (P →* Q) := Finite.of_injective _ DFunLike.coe_injective

  let restrict : (J →* Q) → (P →* Q) := fun f => f.comp (P : Subgroup J).subtype
  have hinj : Function.Injective restrict := fun f g hfg =>
    eq_of_eqOn_sylow hQ P fun x hx => DFunLike.congr_fun hfg ⟨x, hx⟩

  have hmaps : restrict '' {f | Function.Surjective f} ⊆ {g | Function.Surjective g} := by
    rintro _ ⟨f, hf, rfl⟩
    exact surjective_comp_subtype_sylow hQ P hf
  change Nat.card ({f : J →* Q | Function.Surjective f} : Set (J →* Q)) ≤
    Nat.card ({g : P →* Q | Function.Surjective g} : Set (P →* Q))
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hinj]
  exact Set.ncard_le_ncard hmaps

end Erdos1162
end M89

section M91
namespace Erdos1162

open Subgroup

variable {G Q : Type*} [Group G] [Group Q]

noncomputable def normalGenerationNumber (N : Subgroup G) : ℕ :=
  sInf {n | ∃ f : Fin n → G, normalClosure (Set.range f) = N}

theorem normalGenerationNumber_le {N : Subgroup G} {n : ℕ} {f : Fin n → G}
    (hf : normalClosure (Set.range f) = N) : normalGenerationNumber N ≤ n :=
  Nat.sInf_le ⟨f, hf⟩

theorem normalGenerationNumber_le_card {N : Subgroup G} {S : Finset G}
    (hS : normalClosure (S : Set G) = N) : normalGenerationNumber N ≤ S.card := by
  apply normalGenerationNumber_le (f := Subtype.val ∘ S.equivFin.symm)
  rw [S.equivFin.symm.surjective.range_comp, Subtype.range_val_subtype]
  exact hS

@[simp]
theorem normalGenerationNumber_bot : normalGenerationNumber (⊥ : Subgroup G) = 0 :=
  Nat.le_zero.mp (normalGenerationNumber_le (f := Fin.elim0) (by
    rw [Set.range_eq_empty, normalClosure_empty]))

theorem exists_normalClosure_range_eq (N : Subgroup G) [N.Normal] [Finite N] :
    ∃ n, ∃ f : Fin n → G, normalClosure (Set.range f) = N := by
  refine ⟨Nat.card N, Subtype.val ∘ (Finite.equivFin N).symm, ?_⟩
  rw [(Finite.equivFin N).symm.surjective.range_comp, Subtype.range_val_subtype]
  exact normalClosure_eq_self N

theorem exists_normalClosure_range_eq_of_normalGenerationNumber_le [Finite G]
    {N : Subgroup G} [N.Normal] {t : ℕ} (ht : normalGenerationNumber N ≤ t) :
    ∃ f : Fin t → G, normalClosure (Set.range f) = N := by
  obtain ⟨g, hg⟩ : ∃ g : Fin (normalGenerationNumber N) → G,
      normalClosure (Set.range g) = N :=
    Nat.sInf_mem (s := {n | ∃ f : Fin n → G, normalClosure (Set.range f) = N})
      (exists_normalClosure_range_eq N)

  refine ⟨fun i => if h : (i : ℕ) < normalGenerationNumber N then g ⟨i, h⟩ else 1, ?_⟩
  apply le_antisymm
  · apply normalClosure_le_normal
    rw [Set.range_subset_iff]
    intro i
    split_ifs
    · exact hg.le (subset_normalClosure (Set.mem_range_self _))
    · exact one_mem N
  · refine hg.symm.trans_le (normalClosure_mono ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le ht⟩, dite_eq_left i.2⟩

theorem normalGenerationNumber_le_iff [Finite G] {N : Subgroup G} [N.Normal] {t : ℕ} :
    normalGenerationNumber N ≤ t ↔ ∃ f : Fin t → G, normalClosure (Set.range f) = N :=
  ⟨exists_normalClosure_range_eq_of_normalGenerationNumber_le,
    fun ⟨_, hf⟩ => normalGenerationNumber_le hf⟩

theorem exists_finset_card_eq_normalGenerationNumber [Finite G] (N : Subgroup G) [N.Normal] :
    ∃ S : Finset G, (S : Set G) ⊆ N ∧ normalClosure (S : Set G) = N ∧
      S.card = normalGenerationNumber N := by
  classical
  obtain ⟨f, hf⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N) le_rfl
  have hS : normalClosure ((Finset.univ.image f : Finset G) : Set G) = N := by
    rwa [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine ⟨Finset.univ.image f, fun _ hx => hS.le (subset_normalClosure hx), hS,
    le_antisymm ?_ (normalGenerationNumber_le_card hS)⟩
  exact Finset.card_image_le.trans (Finset.card_fin _).le

private lemma normalClosure_range_comp {n : ℕ} {π : G →* Q} (hπ : Function.Surjective π)
    (f : Fin n → G) :
    normalClosure (Set.range (π ∘ f)) = (normalClosure (Set.range f)).map π := by
  rw [Set.range_comp, Subgroup.map_normalClosure _ _ hπ]

theorem normalGenerationNumber_map_le [Finite G] (π : G →* Q) (hπ : Function.Surjective π)
    (N : Subgroup G) [N.Normal] :
    normalGenerationNumber (N.map π) ≤ normalGenerationNumber N := by
  obtain ⟨f, hf⟩ := exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N) le_rfl
  exact normalGenerationNumber_le (f := π ∘ f) (by rw [normalClosure_range_comp hπ, hf])

@[simp]
theorem normalGenerationNumber_map_equiv (e : G ≃* Q) (N : Subgroup G) :
    normalGenerationNumber (N.map (e : G →* Q)) = normalGenerationNumber N := by
  have he : Function.Surjective (e : G →* Q) := e.surjective
  unfold normalGenerationNumber
  congr 1
  ext n
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.symm ∘ f, Subgroup.map_injective (f := (e : G →* Q)) e.injective ?_⟩
    have hef : (e : G →* Q) ∘ (e.symm ∘ f) = f := funext fun i => by simp
    rw [← normalClosure_range_comp he, hef, hf]
  · rintro ⟨f, hf⟩
    exact ⟨(e : G →* Q) ∘ f, by rw [normalClosure_range_comp he, hf]⟩

theorem normalGenerationNumber_le_inf_ker_add_map [Finite G] (π : G →* Q)
    (hπ : Function.Surjective π) (N : Subgroup G) [N.Normal] :
    normalGenerationNumber N ≤
      normalGenerationNumber (N ⊓ π.ker) + normalGenerationNumber (N.map π) := by
  have : Finite Q := Finite.of_surjective π hπ
  have : (N.map π).Normal := Subgroup.Normal.map inferInstance π hπ
  obtain ⟨a, ha⟩ :=
    exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N ⊓ π.ker) le_rfl
  obtain ⟨b, hb⟩ :=
    exists_normalClosure_range_eq_of_normalGenerationNumber_le (N := N.map π) le_rfl

  choose c hcN hcb using fun i =>
    Subgroup.mem_map.mp (hb.le (subset_normalClosure (Set.mem_range_self (f := b) i)))
  have hac : Set.range a ⊆ Set.range (Fin.append a c) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castAdd _ i, Fin.append_left a c i⟩
  have hcc : Set.range c ⊆ Set.range (Fin.append a c) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.natAdd _ i, Fin.append_right a c i⟩
  have hcN' : normalClosure (Set.range c) ≤ N := by
    apply normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact hcN i
  apply normalGenerationNumber_le (f := Fin.append a c)
  apply le_antisymm
  · apply normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (Subgroup.mem_inf.mp (ha.le (subset_normalClosure (Set.mem_range_self j)))).1
    · rw [Fin.append_right]
      exact hcN j
  · intro x hx

    obtain ⟨y, hy, hyx⟩ : π x ∈ (normalClosure (Set.range c)).map π := by
      rw [← normalClosure_range_comp hπ, show π ∘ c = b from funext hcb, hb]
      exact Subgroup.mem_map_of_mem π hx
    have hk : y⁻¹ * x ∈ normalClosure (Set.range a) := by
      rw [ha]
      exact Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem (hcN' hy)) hx, by simp [hyx]⟩
    simpa using mul_mem (normalClosure_mono hcc hy) (normalClosure_mono hac hk)

theorem normalGenerationNumber_le_add_of_le [Finite G] (π : G →* Q)
    (hπ : Function.Surjective π) (N : Subgroup G) [N.Normal] {a b : ℕ}
    (ha : normalGenerationNumber (N ⊓ π.ker) ≤ a) (hb : normalGenerationNumber (N.map π) ≤ b) :
    normalGenerationNumber N ≤ a + b :=
  (normalGenerationNumber_le_inf_ker_add_map π hπ N).trans (Nat.add_le_add ha hb)

end Erdos1162
end M91

section M94
namespace Erdos1162

open Subgroup

variable (N : Type*) [Group N]

def primePart (ℓ : ℕ) : Subgroup N :=
  ⨆ P : Sylow ℓ N, (P : Subgroup N)

def primeComplPart (ℓ : ℕ) : Subgroup N :=
  ⨆ (r : ℕ) (_ : r.Prime) (_ : r ≠ ℓ), primePart N r

section Nilpotent

variable [Finite N] [Group.IsNilpotent N]

theorem primePart_eq_sylow {r : ℕ} [Fact r.Prime] (P : Sylow r N) :
    primePart N r = P := by
  have : Unique (Sylow r N) := Sylow.unique_of_normal P inferInstance
  exact le_antisymm (iSup_le fun Q => by rw [Subsingleton.elim Q P])
    (le_iSup (fun Q : Sylow r N => (Q : Subgroup N)) P)

theorem isPGroup_primePart (r : ℕ) [Fact r.Prime] : IsPGroup r (primePart N r) := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow r N))
  rw [primePart_eq_sylow N P]
  exact P.isPGroup'

instance primePart_normal (r : ℕ) [Fact r.Prime] : (primePart N r).Normal := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow r N))
  rw [primePart_eq_sylow N P]
  infer_instance

private lemma commute_of_mem_primePart {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    {x y : N} (hx : x ∈ primePart N r) (hy : y ∈ primePart N s) : Commute x y := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact s.Prime := ⟨hs⟩
  exact commute_of_normal_of_disjoint _ _ (primePart_normal N r) (primePart_normal N s)
    (IsPGroup.disjoint_of_ne r s hrs _ _ (isPGroup_primePart N r) (isPGroup_primePart N s))
    x y hx hy

private lemma primePart_eq_bot {r : ℕ} (hr : r.Prime) (hrN : ¬r ∣ Nat.card N) :
    primePart N r = ⊥ := by
  have : Fact r.Prime := ⟨hr⟩
  rw [← card_eq_one]
  exact (isPGroup_primePart N r).card_eq_or_dvd.resolve_right fun h =>
    hrN (h.trans (card_subgroup_dvd_card _))

theorem coprime_card_primeComplPart (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (Nat.card (primeComplPart N ℓ)).Coprime ℓ := by

  let ι := {r : (Nat.card N).primeFactors // (r : ℕ) ≠ ℓ}
  have hprime (r : ι) : (r : ℕ).Prime := Nat.prime_of_mem_primeFactors r.1.2
  let H : ι → Subgroup N := fun r => primePart N r
  have hcomm : Pairwise fun i j : ι => ∀ x y : N, x ∈ H i → y ∈ H j → Commute x y :=
    fun i j hij x y hx hy => commute_of_mem_primePart N (hprime i) (hprime j)
      (fun h => hij (Subtype.ext (Subtype.ext h))) hx hy

  have hrange : (noncommPiCoprod hcomm).range = primeComplPart N ℓ := by
    rw [noncommPiCoprod_range]
    refine le_antisymm (iSup_le fun i => ?_)
      (iSup_le fun r => iSup_le fun hr => iSup_le fun hrℓ => ?_)
    · exact le_iSup_of_le (i : ℕ) (le_iSup_of_le (hprime i) (le_iSup_of_le i.2 le_rfl))
    · by_cases hrN : r ∣ Nat.card N
      · exact le_iSup_of_le
          (⟨⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrN, Nat.card_pos.ne'⟩⟩, hrℓ⟩ : ι) le_rfl
      · rw [primePart_eq_bot N hr hrN]
        exact bot_le

  rw [← hrange]
  refine Nat.Coprime.coprime_dvd_left (card_range_dvd _) ?_
  rw [Nat.card_pi]
  refine Nat.Coprime.prod_left fun i _ => ?_
  have : Fact (i : ℕ).Prime := ⟨hprime i⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isPGroup_primePart N (i : ℕ))
  rw [hk]
  exact Nat.Coprime.pow_left _ ((Nat.coprime_primes (hprime i) hℓ.out).mpr i.2)

theorem coprime_card_primePart_card_primeComplPart (ℓ : ℕ) [Fact ℓ.Prime] :
    (Nat.card (primePart N ℓ)).Coprime (Nat.card (primeComplPart N ℓ)) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isPGroup_primePart N ℓ)
  rw [hk]
  exact Nat.Coprime.pow_left _ (coprime_card_primeComplPart N ℓ).symm

variable {N} in

theorem commute_of_mem_primePart_of_mem_primeComplPart {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {x y : N}
    (hx : x ∈ primePart N ℓ) (hy : y ∈ primeComplPart N ℓ) : Commute x y := by
  have hle : primeComplPart N ℓ ≤ centralizer (primePart N ℓ : Set N) :=
    iSup_le fun r => iSup_le fun hr => iSup_le fun hrℓ => fun z hz =>
      mem_centralizer_iff.mpr fun w hw =>
        (commute_of_mem_primePart N hℓ.out hr (Ne.symm hrℓ) hw hz).eq
  exact mem_centralizer_iff.mp (hle hy) x hx

private lemma primePart_sup_primeComplPart (ℓ : ℕ) [Fact ℓ.Prime] :
    primePart N ℓ ⊔ primeComplPart N ℓ = ⊤ := by
  rw [← index_eq_one, Nat.eq_one_iff_not_exists_prime_dvd]
  intro r hr hdvd
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow r N))

  have hle : (P : Subgroup N) ≤ primePart N ℓ ⊔ primeComplPart N ℓ := by
    rw [← primePart_eq_sylow N P]
    by_cases hrℓ : r = ℓ
    · subst hrℓ
      exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hrℓ le_rfl)))
  exact P.not_dvd_index (hdvd.trans (index_dvd_of_le hle))

noncomputable def primePartProdEquiv (ℓ : ℕ) [Fact ℓ.Prime] :
    primePart N ℓ × primeComplPart N ℓ ≃* N :=
  MulEquiv.ofBijective
    ((primePart N ℓ).subtype.noncommCoprod (primeComplPart N ℓ).subtype fun a b =>
      commute_of_mem_primePart_of_mem_primeComplPart a.2 b.2)
    ⟨(injective_iff_map_eq_one _).mpr fun x hx => by
      rw [MonoidHom.noncommCoprod_apply] at hx

      have h₁ : (x.1 : N) = (x.2 : N)⁻¹ := eq_inv_of_mul_eq_one_left hx
      have hmem : (x.1 : N) ∈ primePart N ℓ ⊓ primeComplPart N ℓ :=
        mem_inf.mpr ⟨x.1.2, by rw [h₁]; exact inv_mem x.2.2⟩
      rw [(disjoint_of_coprime_natCard
        (coprime_card_primePart_card_primeComplPart N ℓ)).eq_bot, mem_bot] at hmem
      have hx₂ : (x.2 : N) = 1 := by simpa [hmem] using hx
      exact Prod.ext (Subtype.ext hmem) (Subtype.ext hx₂),
    by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← primePart_sup_primeComplPart N ℓ]
      exact sup_le (fun a ha => ⟨(⟨a, ha⟩, 1), by simp⟩)
        (fun b hb => ⟨(1, ⟨b, hb⟩), by simp⟩)⟩

variable {N} in

@[simp]
theorem primePartProdEquiv_apply {ℓ : ℕ} [Fact ℓ.Prime]
    (x : primePart N ℓ × primeComplPart N ℓ) :
    primePartProdEquiv N ℓ x = x.1 * x.2 :=
  rfl

variable {N} in

theorem mem_primePart_iff {ℓ : ℕ} [Fact ℓ.Prime] {x : N} :
    x ∈ primePart N ℓ ↔ ∃ k, orderOf x = ℓ ^ k := by
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp (isPGroup_primePart N ℓ) ⟨x, hx⟩
    exact ⟨k, (orderOf_mk x hx).symm.trans hk⟩
  · rintro ⟨k, hk⟩

    obtain ⟨P, hP⟩ := (IsPGroup.of_card (p := ℓ) (n := k)
      ((Nat.card_zpowers x).trans hk)).exists_le_sylow
    rw [primePart_eq_sylow N P]
    exact hP (mem_zpowers x)

variable {N} in

theorem mem_primeComplPart_iff {ℓ : ℕ} [Fact ℓ.Prime] {x : N} :
    x ∈ primeComplPart N ℓ ↔ (orderOf x).Coprime ℓ := by
  constructor
  · intro hx
    have hdvd := orderOf_dvd_natCard (⟨x, hx⟩ : primeComplPart N ℓ)
    rw [orderOf_mk] at hdvd
    exact Nat.Coprime.coprime_dvd_left hdvd (coprime_card_primeComplPart N ℓ)
  · intro hx

    obtain ⟨⟨a, b⟩, rfl⟩ := (primePartProdEquiv N ℓ).surjective x
    simp only [primePartProdEquiv_apply] at hx ⊢
    have hab := commute_of_mem_primePart_of_mem_primeComplPart a.2 b.2

    have hpow : (a : N) ^ orderOf ((a : N) * b) = ((b : N) ^ orderOf ((a : N) * b))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← hab.mul_pow, pow_orderOf_eq_one])
    have hmem : (a : N) ^ orderOf ((a : N) * b) ∈ primePart N ℓ ⊓ primeComplPart N ℓ :=
      mem_inf.mpr ⟨pow_mem a.2 _, by rw [hpow]; exact inv_mem (pow_mem b.2 _)⟩
    rw [(disjoint_of_coprime_natCard
      (coprime_card_primePart_card_primeComplPart N ℓ)).eq_bot, mem_bot] at hmem

    obtain ⟨k, hk⟩ := mem_primePart_iff.mp a.2
    have hdvd : ℓ ^ k ∣ orderOf ((a : N) * b) := hk ▸ orderOf_dvd_of_pow_eq_one hmem
    have ha : (a : N) = 1 := by
      rw [← orderOf_eq_one_iff, hk, Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_left k hx.symm)
        hdvd]
    rw [ha, one_mul]
    exact b.2

instance primeComplPart_normal (ℓ : ℕ) [Fact ℓ.Prime] : (primeComplPart N ℓ).Normal :=
  ⟨fun x hx g => by
    rw [mem_primeComplPart_iff] at hx ⊢
    rwa [← MulAut.conj_apply, MulEquiv.orderOf_eq]⟩

end Nilpotent

end Erdos1162
end M94

noncomputable section M110
open scoped MonoidAlgebra

namespace Erdos1162

variable {k : Type*} {G : Type*} {V : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V]

def GeneratedByAtMost (ρ : Representation k G V) (n : ℕ) : Prop :=
  ∃ gens : Fin n → ρ.asModule, Submodule.span k[G] (Set.range gens) = ⊤

def SubrepresentationsGeneratedByAtMost (ρ : Representation k G V) (n : ℕ) : Prop :=
  ∀ W : Subrepresentation ρ, GeneratedByAtMost W.toRepresentation n

namespace GeneratedByAtMost

theorem iff_forall_subrepresentation {ρ : Representation k G V} {n : ℕ} :
    GeneratedByAtMost ρ n ↔
      ∃ gens : Fin n → V, ∀ W : Subrepresentation ρ, (∀ i, gens i ∈ W) → ∀ x, x ∈ W := by
  constructor
  · rintro ⟨gens, hspan⟩
    refine ⟨gens, fun W hW x => ?_⟩
    have hle : Submodule.span k[G] (Set.range gens) ≤ Subrepresentation.asSubmodule W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hW i
    rw [hspan] at hle
    exact Subrepresentation.mem_asSubmodule_iff.mp (hle Submodule.mem_top)
  · rintro ⟨gens, hgens⟩
    refine ⟨gens, top_unique fun x _ => ?_⟩
    let W : Subrepresentation ρ := Subrepresentation.ofSubmodule'
      (Submodule.span k[G] (Set.range (gens : Fin n → ρ.asModule)))
    exact hgens W (fun i => Subrepresentation.mem_ofSubmodule'_iff.mpr
      (Submodule.subset_span ⟨i, rfl⟩)) x

theorem of_card_le {ρ : Representation k G V} {n : ℕ}
    {ι : Type*} [Fintype ι] (gens : ι → ρ.asModule) (hcard : Fintype.card ι ≤ n)
    (hspan : Submodule.span k[G] (Set.range gens) = ⊤) : GeneratedByAtMost ρ n := by
  let slot : ι ↪ Fin n := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend slot gens 0, top_unique ?_⟩
  rw [← hspan]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨slot i, slot.injective.extend_apply gens 0 i⟩

theorem of_precomp {L : Type*} [Group L] {ρ : Representation k G V} {n : ℕ} (f : L →* G)
    (h : GeneratedByAtMost (ρ.comp f) n) : GeneratedByAtMost ρ n := by
  obtain ⟨gens, hspan⟩ := h
  let restrictedOrbit : Set V := Set.range fun p : L × Fin n => (ρ.comp f) p.1 (gens p.2)
  let orbit : Set V := Set.range fun p : G × Fin n => ρ p.1 (gens p.2)
  have hrestricted : Submodule.span k restrictedOrbit = ⊤ := by
    let W : Subrepresentation (ρ.comp f) :=
      { toSubmodule := Submodule.span k restrictedOrbit
        apply_mem_toSubmodule := fun l _ hx => by
          apply (Submodule.mapsTo_span (f := (ρ.comp f) l) (s := restrictedOrbit)
            (t := restrictedOrbit) ?_) hx
          rintro _ ⟨⟨l', i⟩, rfl⟩
          exact ⟨(l * l', i), congrArg (fun T : Module.End k V => T (gens i))
            (map_mul (ρ.comp f) l l')⟩ }
    have hle : Submodule.span k[L] (Set.range gens) ≤ W.asSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change gens i ∈ Submodule.span k restrictedOrbit
      exact Submodule.subset_span ⟨(1, i),
        congrArg (fun T : Module.End k V => T (gens i)) (map_one (ρ.comp f))⟩
    rw [hspan] at hle
    refine top_unique fun x _ => hle ?_
    exact Submodule.mem_top (R := k[L]) (M := Representation.asModule (ρ.comp f))
  have horbit : (⊤ : Submodule k V) ≤ Submodule.span k orbit := by
    rw [← hrestricted]
    apply Submodule.span_mono
    rintro _ ⟨⟨l, i⟩, rfl⟩
    exact ⟨(f l, i), rfl⟩
  let gensG : Fin n → ρ.asModule := fun i => gens i
  let generated := Submodule.span k[G] (Set.range gensG)
  let W : Subrepresentation ρ := Subrepresentation.ofSubmodule' generated
  have hW : Submodule.span k orbit ≤ W.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, i⟩, rfl⟩
    apply W.apply_mem_toSubmodule
    change gensG i ∈ generated
    exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨gensG, top_unique ?_⟩
  intro x _
  exact hW (horbit (Submodule.mem_top (R := k) (x := (x : V))))

theorem of_surjective_intertwining {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} {n : ℕ}
    (hρ : GeneratedByAtMost ρ n) (f : ρ.IntertwiningMap σ)
    (hsurj : Function.Surjective f) : GeneratedByAtMost σ n := by
  obtain ⟨gens, hgens⟩ := iff_forall_subrepresentation.mp hρ
  refine iff_forall_subrepresentation.mpr ⟨fun i => f (gens i), fun T hT y => ?_⟩
  let pullback : Subrepresentation ρ :=
    { toSubmodule := T.toSubmodule.comap f.toLinearMap
      apply_mem_toSubmodule := fun g x hx => by
        change f (ρ g x) ∈ T
        rw [f.isIntertwining]
        exact T.apply_mem_toSubmodule g hx }
  obtain ⟨x, rfl⟩ := hsurj y
  exact hgens pullback hT x

theorem subrepresentations_of_natCard_ne_zero [Finite G] [NeZero (Nat.card G : k)]
    (ρ : Representation k G V) {n : ℕ} (hρ : GeneratedByAtMost ρ n) :
    SubrepresentationsGeneratedByAtMost ρ n := by
  intro W
  obtain ⟨W', hcompl⟩ := exists_isCompl W
  have hsub : IsCompl W.toSubmodule W'.toSubmodule := by
    refine isCompl_iff.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · exact congrArg Subrepresentation.toSubmodule hcompl.inf_eq_bot
    · exact congrArg Subrepresentation.toSubmodule hcompl.sup_eq_top
  let proj := W.toSubmodule.projectionOnto W'.toSubmodule hsub
  have hequiv (g : G) (v : V) : proj (ρ g v) = W.toRepresentation g (proj v) := by
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.mp (hsub.sup_eq_top ▸ Submodule.mem_top (x := v))
    have hga : ρ g a ∈ W.toSubmodule := W.apply_mem_toSubmodule g ha
    have hgb : ρ g b ∈ W'.toSubmodule := W'.apply_mem_toSubmodule g hb
    rw [map_add, map_add, map_add, Submodule.projectionOnto_apply_of_mem_left hsub hga,
      Submodule.projectionOnto_apply_of_mem_right hsub hgb,
      Submodule.projectionOnto_apply_of_mem_left hsub ha,
      Submodule.projectionOnto_apply_of_mem_right hsub hb, add_zero, add_zero]
    rfl
  let f : ρ.IntertwiningMap W.toRepresentation :=
    { toLinearMap := proj
      isIntertwining' := fun g => LinearMap.ext (hequiv g) }
  exact of_surjective_intertwining hρ f (Submodule.projectionOnto_surjective hsub)

end GeneratedByAtMost

namespace SubrepresentationsGeneratedByAtMost

theorem of_precomp {L : Type*} [Group L] {ρ : Representation k G V} {n : ℕ} (f : L →* G)
    (h : SubrepresentationsGeneratedByAtMost (ρ.comp f) n) :
    SubrepresentationsGeneratedByAtMost ρ n := fun W => by
  obtain ⟨gens, hgens⟩ := GeneratedByAtMost.iff_forall_subrepresentation.mp
    (h ⟨W.toSubmodule, fun l _ hx => W.apply_mem_toSubmodule (f l) hx⟩)
  exact GeneratedByAtMost.iff_forall_subrepresentation.mpr ⟨gens, fun U hU =>
    hgens ⟨U.toSubmodule, fun l _ hx => U.apply_mem_toSubmodule (f l) hx⟩ hU⟩

theorem of_surjective_intertwining {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} {n : ℕ}
    (hρ : SubrepresentationsGeneratedByAtMost ρ n)
    (f : ρ.IntertwiningMap σ) (hsurj : Function.Surjective f) :
    SubrepresentationsGeneratedByAtMost σ n := by
  intro T
  let F := Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f
  let U := Subrepresentation.ofSubmodule' (T.asSubmodule.comap F)
  obtain ⟨gens, hgens⟩ := GeneratedByAtMost.iff_forall_subrepresentation.mp (hρ U)
  let q : U.toSubmodule →ₗ[k] T.toSubmodule := f.toLinearMap.restrict fun _ hx => hx
  refine GeneratedByAtMost.iff_forall_subrepresentation.mpr ⟨q ∘ gens, ?_⟩
  intro S hS y
  let preimage : Subrepresentation U.toRepresentation :=
    { toSubmodule := S.toSubmodule.comap q
      apply_mem_toSubmodule := fun g x hx => by
        change q (U.toRepresentation g x) ∈ S
        have hq : q (U.toRepresentation g x) = T.toRepresentation g (q x) :=
          Subtype.ext (Representation.IntertwiningMap.isIntertwining ρ σ f g x)
        rw [hq]
        exact S.apply_mem_toSubmodule g hx }
  obtain ⟨x, hx⟩ := hsurj y.1
  let lift : U.toSubmodule := ⟨x, show f x ∈ T from hx.symm ▸ y.property⟩
  have hy : q lift = y := Subtype.ext hx
  rw [← hy]
  exact hgens preimage hS lift

end SubrepresentationsGeneratedByAtMost
end Erdos1162
end M110

section M120
open scoped BigOperators

namespace Erdos1162

universe u

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (H : Subgroup G) (ρ : Representation k H V)

def coinducedLocalDualEvaluation :
    ρ.dual.IntertwiningMap ((Representation.coind H.subtype ρ).dual.comp H.subtype) where
  toFun l := l.comp ((LinearMap.proj (1 : G)).comp (Representation.coindV H.subtype ρ).subtype)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  isIntertwining' h := by
    apply LinearMap.ext
    intro l
    apply LinearMap.ext
    intro f
    change l (ρ h⁻¹ (f.val 1)) = l (f.val (1 * (h : G)⁻¹))
    rw [one_mul]
    have hf := f.property h⁻¹ 1
    change f.val ((h : G)⁻¹ * 1) = ρ h⁻¹ (f.val 1) at hf
    rw [mul_one] at hf
    rw [hf]

noncomputable def inducedDualToCoinducedDual :
    (Representation.ind H.subtype ρ.dual).IntertwiningMap (Representation.coind H.subtype ρ).dual :=
  ((Rep.indResHomEquiv H.subtype (Rep.of ρ.dual)
    (Rep.of (Representation.coind H.subtype ρ).dual)).symm (Rep.ofHom (coinducedLocalDualEvaluation H ρ))).hom

@[simp]
theorem inducedDualToCoinducedDual_mk (g : G) (l : Module.Dual k V)
    (f : Representation.coindV H.subtype ρ) :
    inducedDualToCoinducedDual H ρ (Representation.IndV.mk H.subtype ρ.dual g l) f = l (f.val g) := by
  let e := Rep.indResHomEquiv H.subtype (Rep.of ρ.dual)
    (Rep.of (Representation.coind H.subtype ρ).dual)
  have he := e.apply_symm_apply (Rep.ofHom (coinducedLocalDualEvaluation H ρ))
  have h₁ := congrArg (fun z => z.hom l) he
  change inducedDualToCoinducedDual H ρ (Representation.IndV.mk H.subtype ρ.dual 1 l) =
    coinducedLocalDualEvaluation H ρ l at h₁
  have hg : Representation.ind H.subtype ρ.dual g⁻¹
      (Representation.IndV.mk H.subtype ρ.dual 1 l) =
      Representation.IndV.mk H.subtype ρ.dual g l := by
    rw [Representation.ind_mk, inv_inv, one_mul]
  rw [← hg, Representation.IntertwiningMap.isIntertwining, h₁]
  change l (f.val (1 * (g⁻¹)⁻¹)) = l (f.val g)
  rw [inv_inv, one_mul]

theorem inducedDualToCoinducedDual_surjective [Finite G] :
    Function.Surjective (inducedDualToCoinducedDual H ρ) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  intro l
  obtain ⟨L,hL⟩ := LinearMap.exists_extend l
  refine ⟨∑ g : G, Representation.IndV.mk H.subtype ρ.dual g
    (L.comp (LinearMap.single k (fun _ : G => V) g)), ?_⟩
  apply LinearMap.ext
  intro f
  rw [map_sum, LinearMap.sum_apply]
  calc
    _ = ∑ g : G, L (Pi.single g (f.val g)) := by
      apply Finset.sum_congr rfl
      intro g _
      exact inducedDualToCoinducedDual_mk H ρ g (L.comp (LinearMap.single k (fun _ : G => V) g)) f
    _ = L f.val := by rw [← map_sum, LinearMap.sum_single_apply]
    _ = l f := LinearMap.congr_fun hL f

end Erdos1162
end M120

section M140
open Equiv

namespace Erdos1162.TreeSylowEight

abbrev Bit := Multiplicative (ZMod 2)
abbrev W := IteratedWreathProduct Bit 3

def readBit (x i : ℕ) : ℕ := (x.testBit i).toNat

theorem readBit_le_one (x i : ℕ) : readBit x i ≤ 1 := by
  unfold readBit
  cases x.testBit i <;> decide

def bit (x i : ℕ) : Bit := Multiplicative.ofAdd (readBit x i : ZMod 2)

def unsigned (x : Bit) : ℕ := x.toAdd.val

theorem unsigned_le_one (x : Bit) : unsigned x ≤ 1 := by
  have h := ZMod.val_lt x.toAdd
  unfold unsigned
  omega

def number (x : Fin 3 → Bit) : Fin 8 :=
  ⟨unsigned (x 0)+2*unsigned (x 1)+4*unsigned (x 2),by
    have h₀ := unsigned_le_one (x 0)
    have h₁ := unsigned_le_one (x 1)
    have h₂ := unsigned_le_one (x 2)
    omega⟩

def digits (x : Fin 8) : Fin 3 → Bit := ![bit x.val 0,bit x.val 1,bit x.val 2]

theorem digits_number : ∀ x, digits (number x) = x := by decide +kernel
theorem number_digits : ∀ x, number (digits x) = x := by decide +kernel

def labels : (Fin 3 → Bit) ≃ Fin 8 := ⟨number,digits,digits_number,number_digits⟩

def word (x : Fin 128) : W :=
  let root := bit x.val 0
  ⟨fun a =>
    let p := a*root⁻¹
    let top := bit x.val (1+unsigned p)
    ⟨fun b =>
      let q := b*top⁻¹
      ⟨fun _ => PUnit.unit,bit x.val (3+2*unsigned p+unsigned q)⟩,top⟩,root⟩

def action : W →* Perm (Fin 8) :=
  labels.permCongrHom.toMonoidHom.comp (iteratedWreathToPermHom Bit 3)

theorem action_injective : Function.Injective action :=
  labels.permCongrHom.injective.comp (iteratedWreathToPermHomInj Bit 3)

def bitAction (w : Fin 128) (x : Fin 8) : Fin 8 :=
  let a := (x.val.testBit 2 != w.val.testBit 0).toNat
  let b := (x.val.testBit 1 != w.val.testBit (1+readBit x.val 2)).toNat
  let c := (x.val.testBit 0 != w.val.testBit (3+x.val/2)).toNat
  ⟨4*a+2*b+c,by
    have h (t : Bool) : t.toNat ≤ 1 := by cases t <;> decide
    have ha := h (x.val.testBit 2 != w.val.testBit 0)
    have hb := h (x.val.testBit 1 != w.val.testBit (1+readBit x.val 2))
    have hc := h (x.val.testBit 0 != w.val.testBit (3+x.val/2))
    omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem action_word_eq_bitAction : ∀ (w : Fin 128) (x : Fin 8), action (word w) x = bitAction w x := by
  decide +kernel

def decode (f : Fin 8 → Fin 8) : Fin 128 :=
  ⟨readBit (f 0).val 2 + 2*readBit (f 0).val 1 + 4*readBit (f 4).val 1 +
      8*readBit (f 0).val 0 + 16*readBit (f 2).val 0 +
      32*readBit (f 4).val 0 + 64*readBit (f 6).val 0,by
    have h₀ := readBit_le_one (f 0).val 2
    have h₁ := readBit_le_one (f 0).val 1
    have h₂ := readBit_le_one (f 4).val 1
    have h₃ := readBit_le_one (f 0).val 0
    have h₄ := readBit_le_one (f 2).val 0
    have h₅ := readBit_le_one (f 4).val 0
    have h₆ := readBit_le_one (f 6).val 0
    omega⟩

theorem decode_bits : ∀ w : Fin 128, decode (bitAction w) = w := by
  decide +kernel

theorem decode_word (w : Fin 128) : decode (action (word w)) = w := by
  change decode (fun x => action (word w) x) = w
  rw [show (fun x => action (word w) x) = bitAction w from funext (action_word_eq_bitAction w)]
  exact decode_bits w

theorem card_wreath : Nat.card W = 128 := by
  have h : Nat.card Bit = 2 := by
    change Nat.card (ZMod 2) = 2
    simp
  rw [IteratedWreathProduct.card,h]
  decide +kernel

def wordEquiv : Fin 128 ≃ W where
  toFun := word
  invFun g := decode (action g)
  left_inv := decode_word
  right_inv g := by
    have hi : Function.Injective word :=
      (show Function.LeftInverse (fun g => decode (action g)) word from decode_word).injective
    have hs : Function.Surjective word := ((Nat.bijective_iff_injective_and_card word).2
      ⟨hi,by rw [Nat.card_fin,card_wreath]⟩).2
    obtain ⟨w,rfl⟩ := hs g
    change word (decode (action (word w))) = word w
    rw [decode_word]

def sylow : letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; Sylow 2 (Perm (Fin 8)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Sylow.ofCard action.range
  rw [← Nat.card_congr (MonoidHom.ofInjective action_injective).toEquiv,card_wreath,
    Nat.card_perm,Nat.card_fin]
  decide +kernel

end Erdos1162.TreeSylowEight
end M140

section M148
namespace Erdos1162

theorem exists_span_nilpotent_iterates {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (f : Module.End K V) (hf : IsNilpotent f) :
    ∃ a : Fin (Module.finrank K f.ker) → V,
      Submodule.span K (Set.range fun j : ℕ × Fin (Module.finrank K f.ker) =>
        (f ^ j.1) (a j.2)) = ⊤ := by
  classical
  have hdim : Module.finrank K (V ⧸ f.range) = Module.finrank K f.ker := by
    have h₁ := f.range.finrank_quotient_add_finrank
    have h₂ := f.ker.finrank_quotient_add_finrank
    rw [f.quotKerEquivRange.finrank_eq] at h₂
    omega
  let e := finCongr hdim
  let b := Module.finBasis K (V ⧸ f.range)
  choose a ha using fun i : Fin (Module.finrank K f.ker) =>
    f.range.mkQ_surjective (b (e.symm i))
  let W := Submodule.span K (Set.range fun j : ℕ × Fin (Module.finrank K f.ker) =>
    (f ^ j.1) (a j.2))
  have hstable : W ≤ W.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨n,i⟩,rfl⟩
    change f ((f^n) (a i)) ∈ W
    rw [← Module.End.mul_apply, ← pow_succ']
    exact Submodule.subset_span ⟨(n+1,i),rfl⟩
  have hW (i : Fin (Module.finrank K f.ker)) : a i ∈ W := by
    apply Submodule.subset_span
    refine ⟨(0,i),?_⟩
    simp only [pow_zero, Module.End.one_apply]
  have hmap : W.map f.range.mkQ = ⊤ := by
    apply top_unique
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨a (e i),hW (e i),?_⟩
    simpa only [e.symm_apply_apply] using ha (e i)
  have hsup : W ⊔ f.range = ⊤ := by
    rw [sup_comm]
    exact (Submodule.map_mkQ_eq_top f.range W).mp hmap
  have hpow (n : ℕ) {v : V} (hv : v ∈ W) : (f^n) v ∈ W := by
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hv
    | succ n ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hstable ih
  have descend (n : ℕ) (hn : ∀ v : V, (f^n) v ∈ W) : ∀ v : V, v ∈ W := by
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hn
    | succ n ih =>
        apply ih
        intro v
        obtain ⟨w,hw,z,hz,hv⟩ := Submodule.mem_sup.mp
          (show v ∈ W ⊔ f.range by rw [hsup]; trivial)
        obtain ⟨u,rfl⟩ := hz
        rw [← hv, map_add]
        apply W.add_mem (hpow n hw)
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hn u
  obtain ⟨n,hn⟩ := hf
  refine ⟨a,?_⟩
  change W = ⊤
  apply top_unique
  intro v _
  exact descend n (fun u => by rw [hn, LinearMap.zero_apply]; exact W.zero_mem) v

end Erdos1162
end M148

section M151
namespace Erdos1162

theorem finrank_le_div_of_prime_cycle_fixed {K I : Type*} [Field K] [Finite I]
    {p : ℕ} (hp : p.Prime) (g : Equiv.Perm I) (hg : orderOf g = p)
    (hfree : ∀ i, g i ≠ i) (L : Submodule K (I → K))
    (hL : ∀ f ∈ L, ∀ i, f (g i) = f i) :
    Module.finrank K L ≤ Nat.card I / p := by
  classical
  let C := Subgroup.zpowers g
  let Ω := MulAction.orbitRel.Quotient C I
  let : Fintype I := Fintype.ofFinite I
  let : Fintype Ω := Fintype.ofFinite Ω
  have hfixed (f : L) (a : C) (i : I) : f.val (a.val i) = f.val i := by
    let S : Subgroup (Equiv.Perm I) := {
      carrier := {a | ∀ j, f.val (a j) = f.val j}
      one_mem' := fun _ => rfl
      mul_mem' := by
        intro a b ha hb j
        exact (ha (b j)).trans (hb j)
      inv_mem' := by
        intro a ha j
        calc
          f.val (a⁻¹ j) = f.val (a (a⁻¹ j)) := (ha (a⁻¹ j)).symm
          _ = f.val j := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
    have hS : C ≤ S := Subgroup.zpowers_le.mpr (hL f.val f.property)
    exact hS a.property i
  let ev : L →ₗ[K] (Ω → K) := {
    toFun f ω := f.val ω.out
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hval (f : L) (i : I) : ev f (Quotient.mk'' i) = f.val i := by
    let ω : Ω := Quotient.mk'' i
    have hrel : MulAction.orbitRel C I ω.out i := Quotient.exact (Quotient.out_eq ω)
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp hrel
    change a.val i = ω.out at ha
    change f.val ω.out = f.val i
    rw [← ha]
    exact hfixed f a i
  have hinj : Function.Injective ev := by
    intro f h he
    apply Subtype.ext
    funext i
    rw [← hval f i, ← hval h i, he]
  have hC : Nat.card C = p := (Nat.card_zpowers g).trans hg
  have hstab (i : I) : Nat.card (MulAction.stabilizer C i) = 1 := by
    let S := MulAction.stabilizer C i
    have hdiv : Nat.card S ∣ p := hC ▸ S.card_subgroup_dvd_card
    rcases (Nat.dvd_prime hp).mp hdiv with h | h
    · exact h
    · have htop : S = ⊤ := (Subgroup.card_eq_iff_eq_top S).mp (h.trans hC.symm)
      let a : C := ⟨g,Subgroup.mem_zpowers g⟩
      have ha : a ∈ S := htop ▸ Subgroup.mem_top a
      exact (hfree i ha).elim
  have hcoset (ω : Ω) : Nat.card (C ⧸ MulAction.stabilizer C ω.out) = p := by
    have h := (MulAction.stabilizer C ω.out).index_mul_card
    rw [hstab ω.out, mul_one, hC, Subgroup.index_eq_card] at h
    exact h
  have hcard : Nat.card I = Nat.card Ω * p := by
    calc
      Nat.card I = Nat.card (Σ ω : Ω, C ⧸ MulAction.stabilizer C ω.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer C I)
      _ = ∑ ω : Ω, Nat.card (C ⧸ MulAction.stabilizer C ω.out) := Nat.card_sigma
      _ = _ := by
        simp only [hcoset,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
  calc
    _ ≤ Module.finrank K (Ω → K) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Nat.card Ω := by simp only [Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
    _ = Nat.card I / p := by rw [hcard,Nat.mul_div_cancel _ hp.pos]

end Erdos1162
end M151

section M154
namespace Erdos1162

theorem finrank_le_div_of_cyclic_fixed {K I : Type*} [Field K] [Finite I]
    (g : Equiv.Perm I)
    (hfree : ∀ i : I, MulAction.stabilizer (Subgroup.zpowers g) i = ⊥)
    (L : Submodule K (I → K)) (hL : ∀ f ∈ L, ∀ i, f (g i) = f i) :
    Module.finrank K L ≤ Nat.card I / orderOf g := by
  classical
  let C := Subgroup.zpowers g
  let Ω := MulAction.orbitRel.Quotient C I
  let : Fintype I := Fintype.ofFinite I
  let : Fintype Ω := Fintype.ofFinite Ω
  have hfixed (f : L) (a : C) (i : I) : f.val (a.val i) = f.val i := by
    let S : Subgroup (Equiv.Perm I) := {
      carrier := {a | ∀ j, f.val (a j) = f.val j}
      one_mem' := fun _ => rfl
      mul_mem' := by
        intro a b ha hb j
        exact (ha (b j)).trans (hb j)
      inv_mem' := by
        intro a ha j
        calc
          f.val (a⁻¹ j) = f.val (a (a⁻¹ j)) := (ha (a⁻¹ j)).symm
          _ = f.val j := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
    have hS : C ≤ S := Subgroup.zpowers_le.mpr (hL f.val f.property)
    exact hS a.property i
  let ev : L →ₗ[K] (Ω → K) := {
    toFun f ω := f.val ω.out
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hval (f : L) (i : I) : ev f (Quotient.mk'' i) = f.val i := by
    let ω : Ω := Quotient.mk'' i
    have hrel : MulAction.orbitRel C I ω.out i := Quotient.exact (Quotient.out_eq ω)
    obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp hrel
    change a.val i = ω.out at ha
    change f.val ω.out = f.val i
    rw [← ha]
    exact hfixed f a i
  have hinj : Function.Injective ev := by
    intro f h he
    apply Subtype.ext
    funext i
    rw [← hval f i, ← hval h i, he]
  have hC : Nat.card C = orderOf g := Nat.card_zpowers g
  have hstab (i : I) : Nat.card (MulAction.stabilizer C i) = 1 := by
    change Nat.card (MulAction.stabilizer (Subgroup.zpowers g) i) = 1
    rw [hfree i, Subgroup.card_bot]
  have hcoset (ω : Ω) : Nat.card (C ⧸ MulAction.stabilizer C ω.out) = orderOf g := by
    have h := (MulAction.stabilizer C ω.out).index_mul_card
    rw [hstab ω.out, mul_one, hC, Subgroup.index_eq_card] at h
    exact h
  have hcard : Nat.card I = Nat.card Ω * orderOf g := by
    calc
      Nat.card I = Nat.card (Σ ω : Ω, C ⧸ MulAction.stabilizer C ω.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbitsQuotientStabilizer C I)
      _ = ∑ ω : Ω, Nat.card (C ⧸ MulAction.stabilizer C ω.out) := Nat.card_sigma
      _ = _ := by
        simp only [hcoset,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.card_eq_fintype_card]
  calc
    _ ≤ Module.finrank K (Ω → K) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Nat.card Ω := by simp only [Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
    _ = Nat.card I / orderOf g := by rw [hcard,Nat.mul_div_cancel _ (orderOf_pos g)]

theorem finrank_le_div_four_of_semiregular_fixed {K I : Type*} [Field K] [Finite I]
    (g : Equiv.Perm I) (h4 : g ^ 4 = 1) (hfree : ∀ i : I, (g ^ 2) i ≠ i)
    (L : Submodule K (I → K)) (hL : ∀ f ∈ L, ∀ i, f (g i) = f i) :
    Module.finrank K L ≤ Nat.card I / 4 := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · let : IsEmpty I := hI
    let : Fintype I := Fintype.ofFinite I
    simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_of_isEmpty,
      Fintype.card_eq_zero, Nat.zero_div] using (Submodule.finrank_le L)
  · let x : I := Classical.choice hI
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : g ^ 2 ≠ 1 := fun he => hfree x (by simp [he])
    have hg : orderOf g = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
    rw [← hg]
    refine finrank_le_div_of_cyclic_fixed g ?_ L hL
    intro i
    rw [Subgroup.eq_bot_iff_forall]
    intro a ha
    obtain ⟨k,hk,hka⟩ := Finset.mem_image.mp
      (mem_zpowers_iff_mem_range_orderOf.mp a.property)
    rw [Finset.mem_range,hg] at hk
    have hkfix : (g ^ k) i = i := by
      rw [hka]
      exact ha
    have hdouble (m : ℕ) (hm : (g ^ m) i = i) : (g ^ (m * 2)) i = i := by
      simp only [pow_mul, pow_two, Equiv.Perm.mul_apply, hm]
    have hkCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hkCases with rfl | rfl | rfl | rfl
    · apply Subtype.ext
      change a.val = (1 : Equiv.Perm I)
      simpa only [pow_zero] using hka.symm
    · exact (hfree i (hdouble 1 hkfix)).elim
    · exact (hfree i hkfix).elim
    · have h6 : g ^ 6 = g ^ 2 := by
        calc
          g ^ 6 = g ^ 4 * g ^ 2 := pow_add g 4 2
          _ = g ^ 2 := by rw [h4, one_mul]
      have hfix6 : (g ^ 6) i = i := hdouble 3 hkfix
      rw [h6] at hfix6
      exact (hfree i hfix6).elim

end Erdos1162
end M154

section M160
namespace Erdos1162.IndexTwoCensus

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

def valid (rows : Finset (Finset G)) : Prop :=
  {1} ∈ rows ∧
    ∀ N ∈ rows, ∀ g : G, g ∉ N → g*g ∈ N →
      (∀ n ∈ N, g*n*g⁻¹ ∈ N) →
      N ∪ N.image (fun n => g*n) ∈ rows

instance (rows : Finset (Finset G)) : Decidable (valid rows) := by
  unfold valid
  infer_instance

noncomputable def members (H : Subgroup G) : Finset G := by
  classical
  exact Finset.univ.filter (· ∈ H)

omit [DecidableEq G] in
@[simp] theorem mem_members {H : Subgroup G} {x : G} : x ∈ members H ↔ x ∈ H := by
  classical
  simp [members]

theorem complete_of_local (hG : IsPGroup 2 G) (rows : Finset (Finset G))
    (base : {1} ∈ rows)
    (checked : ∀ N : Subgroup G, members N ∈ rows → ∀ g : G,
      g ∉ members N → g*g ∈ members N → (∀ n ∈ members N, g*n*g⁻¹ ∈ members N) →
      members N ∪ (members N).image (fun n => g*n) ∈ rows)
    (H : Subgroup G) : members H ∈ rows := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have all (n : ℕ) : ∀ H : Subgroup G, Nat.card H = n → members H ∈ rows := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hcard
      by_cases hb : H = ⊥
      · subst H
        have he : members (⊥ : Subgroup G) = {1} := by ext x; simp
        exact he ▸ base
      have hH := hG.to_subgroup H
      have : Group.IsNilpotent H := hH.isNilpotent
      have : Nontrivial H := H.nontrivial_iff_ne_bot.mpr hb
      obtain ⟨L,hcoat,_⟩ := (eq_top_or_exists_le_coatom (⊥ : Subgroup H)).resolve_left bot_ne_top
      have hidx : L.index = 2 := hH.isCoatom_iff_index_eq_prime.1 hcoat
      have hnormal : L.Normal := L.normal_of_index_eq_two hidx
      obtain ⟨t,ht,hcoset⟩ := (L.index_eq_two_iff_exists_notMem_and').1 hidx
      let g : G := (t⁻¹ : H).val
      let N := L.map H.subtype
      have hm (x : H) : x.val ∈ N ↔ x ∈ L := by
        constructor
        · rintro ⟨y,hy,he⟩
          exact (Subtype.ext he : y = x) ▸ hy
        · intro hx
          exact ⟨x,hx,rfl⟩
      have hNcard : Nat.card N = Nat.card L :=
        (Nat.card_congr (L.equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm
      have hlt : Nat.card N < n := by
        have hc := L.index_mul_card
        rw [hidx,hcard] at hc
        have hp : 0 < Nat.card L := Nat.card_pos
        omega
      have houtside : g ∉ members N := by
        intro hg
        apply ht
        simpa only [inv_inv] using L.inv_mem ((hm t⁻¹).mp (mem_members.mp hg))
      have hsquare : g*g ∈ members N := by
        have ht2 := (hcoset t).resolve_right ht
        exact mem_members.mpr ((hm (t⁻¹*t⁻¹)).mpr (by simpa only [mul_inv_rev] using L.inv_mem ht2))
      have hconj : ∀ x ∈ members N, g*x*g⁻¹ ∈ members N := by
        intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_members.mp hx
        exact mem_members.mpr ((hm (t⁻¹*y*(t⁻¹)⁻¹)).mpr (hnormal.conj_mem y hy t⁻¹))
      have hunion : members H = members N ∪ (members N).image (fun x => g*x) := by
        ext x
        simp only [mem_members,Finset.mem_union,Finset.mem_image]
        constructor
        · intro hx
          let y : H := ⟨x,hx⟩
          rcases hcoset y with hy | hy
          · refine Or.inr ⟨(t*y).val,(hm _).mpr hy,?_⟩
            change (t⁻¹*(t*y) : H).val = x
            simp [y]
          · exact Or.inl ((hm _).mpr hy)
        · rintro (hx | ⟨z,hz,rfl⟩)
          · exact Subgroup.map_subtype_le L hx
          · exact H.mul_mem (t⁻¹ : H).property (Subgroup.map_subtype_le L hz)
      rw [hunion]
      exact checked N (ih (Nat.card N) hlt N rfl) g houtside hsquare hconj
  exact all _ H rfl

theorem complete (hG : IsPGroup 2 G) (rows : Finset (Finset G)) (checked : valid rows)
    (H : Subgroup G) : members H ∈ rows :=
  complete_of_local hG rows checked.1 (fun N hN => checked.2 (members N) hN) H

omit [DecidableEq G] in

theorem relIndex_le_of_distinct_words {k : ℕ} (D N : Subgroup G) (hDN : D ≤ N)
    (words : Fin k → List G) (hmem : ∀ i, ∀ g ∈ words i, g ∈ D)
    (hwords : Function.Injective (fun i => (words i).prod))
    (hsize : Nat.card N ≤ 8*k) : D.relIndex N ≤ 8 := by
  have hc : k ≤ Nat.card D := by
    let f (i : Fin k) : D := ⟨(words i).prod,D.list_prod_mem (hmem i)⟩
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective f
      (fun _ _ eq => hwords (congrArg Subtype.val eq))
  have hi := D.relIndex_mul_card (K := N)
  rw [inf_eq_left.mpr hDN] at hi
  have hb : D.relIndex N * Nat.card D ≤ 8 * Nat.card D := by
    rw [hi]
    exact hsize.trans (Nat.mul_le_mul_left _ hc)
  exact Nat.le_of_mul_le_mul_right hb Nat.card_pos

end Erdos1162.IndexTwoCensus
end M160

section M186
namespace Erdos1162

open Subgroup

variable {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]

def coordinateProjection (S : Subgroup (∀ i, A i)) (i : ι) : S →* A i :=
  (Pi.evalMonoidHom A i).comp S.subtype

@[simp]
theorem coordinateProjection_apply (S : Subgroup (∀ i, A i)) (i : ι) (s : S) :
    coordinateProjection S i s = (s : ∀ i, A i) i :=
  rfl

def IsSubdirect (S : Subgroup (∀ i, A i)) : Prop :=
  ∀ i, Function.Surjective (coordinateProjection S i)

def supportedSubgroup (S : Subgroup (∀ i, A i)) (U : Set ι) : Subgroup S :=
  ⨅ (j) (_ : j ∉ U), (coordinateProjection S j).ker

theorem mem_supportedSubgroup {S : Subgroup (∀ i, A i)} {U : Set ι} {s : S} :
    s ∈ supportedSubgroup S U ↔ ∀ j ∉ U, (s : ∀ i, A i) j = 1 := by
  simp [supportedSubgroup]

instance supportedSubgroup_normal (S : Subgroup (∀ i, A i)) (U : Set ι) :
    (supportedSubgroup S U).Normal :=
  normal_iInf_normal fun _ => normal_iInf_normal fun _ => inferInstance

theorem supportedSubgroup_mono (S : Subgroup (∀ i, A i)) : Monotone (supportedSubgroup S) :=
  fun _ _ hU _ hs => mem_supportedSubgroup.mpr fun j hj =>
    mem_supportedSubgroup.mp hs j fun hjU => hj (hU hjU)

def imageOver (S : Subgroup (∀ i, A i)) (i : ι) (U : Set ι) : Subgroup (A i) :=
  (supportedSubgroup S U).map (coordinateProjection S i)

theorem mem_imageOver {S : Subgroup (∀ i, A i)} {i : ι} {U : Set ι} {x : A i} :
    x ∈ imageOver S i U ↔ ∃ s ∈ S, s i = x ∧ ∀ j ∉ U, s j = 1 := by
  simp only [imageOver, mem_map, mem_supportedSubgroup, coordinateProjection_apply]
  constructor
  · rintro ⟨⟨s, hs⟩, hU, rfl⟩
    exact ⟨s, hs, rfl, hU⟩
  · rintro ⟨s, hs, rfl, hU⟩
    exact ⟨⟨s, hs⟩, hU, rfl⟩

theorem imageOver_mono (S : Subgroup (∀ i, A i)) (i : ι) : Monotone (imageOver S i) :=
  fun _ _ hU => map_mono (supportedSubgroup_mono S hU)

theorem imageOver_normal {S : Subgroup (∀ i, A i)} {i : ι}
    (hS : Function.Surjective (coordinateProjection S i)) (U : Set ι) :
    (imageOver S i U).Normal :=
  (supportedSubgroup_normal S U).map _ hS

end Erdos1162
end M186

section M192
open MulAction

namespace Erdos1162

set_option maxHeartbeats 1000000 in

theorem elementaryBinary_action_chart
    {G X : Type} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPretransitive G X] (x₀ : X) (k : ℕ) (hcard : Nat.card X = 2^k)
    (hsq : ∀ g : G, g^2 = 1) :
    ∃ (e : X ≃ (Fin k → ZMod 2)) (c : G ≃* Multiplicative (Fin k → ZMod 2)),
      ∀ g x, e (g • x) = (c g).toAdd + e x := by
  let gGroup : Group G := inferInstance
  let : CommGroup G := { gGroup with
    mul_comm a b := (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_iff_pow_eq_one.mpr (hsq g)) a b).eq }
  let point (g : G) := g • x₀
  have hs : Function.Surjective point := fun y => MulAction.exists_smul_eq G x₀ y
  have hi : Function.Injective point := by
    intro a b h
    apply eq_of_smul_eq_smul (α := X)
    intro y
    obtain ⟨g,rfl⟩ := hs y
    change a • (g • x₀) = b • (g • x₀)
    rw [← mul_smul, mul_comm a g, mul_smul, ← mul_smul b g, mul_comm b g, mul_smul]
    exact congrArg (fun x : X => g • x) h
  let orbit := Equiv.ofBijective point ⟨hi,hs⟩
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun g =>
    show g.toMul^2 = 1 from hsq g.toMul
  let : Fintype (Additive G) := Fintype.ofFinite _
  have hA : Fintype.card (Additive G) = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr orbit).trans hcard
  have hDim := Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive G)
  rw [hA,ZMod.card] at hDim
  have hDim' : Module.finrank (ZMod 2) (Additive G) = k := le_antisymm
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hDim.ge)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hDim.le)
  let b := (Module.finBasisOfFinrankEq (ZMod 2) (Additive G) hDim').equivFun
  let c : G ≃* Multiplicative (Fin k → ZMod 2) := b.toAddEquiv.toMultiplicative
  let e₀ : G ≃ (Fin k → ZMod 2) := b.toEquiv
  refine ⟨orbit.symm.trans e₀,c,?_⟩
  intro g y
  have h : orbit.symm (g • y) = g * orbit.symm y := by
    apply orbit.injective
    rw [Equiv.apply_symm_apply]
    change g • y = (g * orbit.symm y) • x₀
    rw [mul_smul]
    exact congrArg (fun y : X => g • y) (orbit.apply_symm_apply y).symm
  change (c (orbit.symm (g • y))).toAdd = (c g).toAdd + (c (orbit.symm y)).toAdd
  rw [h,map_mul]
  rfl

end Erdos1162
end M192

section M204
namespace Erdos1162

variable {Q : Type*} [Group Q]

noncomputable def centralizerLog (F : Subgroup Q) : ℝ :=
  Real.logb 2 (Nat.card (Subgroup.centralizer (F : Set Q)))

noncomputable def commutatorLog (F : Subgroup Q) : ℝ :=
  Real.logb 2 (Nat.card (⁅F, ⊤⁆ : Subgroup Q))

theorem centralizerLog_top :
    centralizerLog (⊤ : Subgroup Q) = Real.logb 2 (Nat.card (Subgroup.center Q)) := by
  rw [centralizerLog, Subgroup.coe_top, Subgroup.centralizer_univ]

theorem commutatorLog_top :
    commutatorLog (⊤ : Subgroup Q) = Real.logb 2 (Nat.card (commutator Q)) := by
  rw [commutatorLog, commutator_def]

theorem centralizerLog_nonneg [Finite Q] (F : Subgroup Q) : 0 ≤ centralizerLog F :=
  Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Nat.card_pos)

theorem commutatorLog_nonneg [Finite Q] (F : Subgroup Q) : 0 ≤ commutatorLog F :=
  Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Nat.card_pos)

theorem centralizerLog_le_iff [Finite Q] (F : Subgroup Q) (k : ℕ) :
    centralizerLog F ≤ k ↔ Nat.card (Subgroup.centralizer (F : Set Q)) ≤ 2 ^ k := by
  rw [centralizerLog, Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr Nat.card_pos),
    Real.rpow_natCast]
  norm_cast

theorem commutatorLog_le_iff [Finite Q] (F : Subgroup Q) (k : ℕ) :
    commutatorLog F ≤ k ↔ Nat.card (⁅F, ⊤⁆ : Subgroup Q) ≤ 2 ^ k := by
  rw [commutatorLog, Real.logb_le_iff_le_rpow one_lt_two (Nat.cast_pos.mpr Nat.card_pos),
    Real.rpow_natCast]
  norm_cast

end Erdos1162
end M204

section M208
namespace Erdos1162

private theorem eq_bot_or_eq_of_le_of_prime_card {G : Type*} [Group G] {P K : Subgroup G}
    (hP : (Nat.card P).Prime) (hKP : K ≤ P) : K = ⊥ ∨ K = P := by
  have : Finite P := Nat.finite_of_card_ne_zero hP.ne_zero
  rcases (Nat.dvd_prime hP).mp (Subgroup.card_dvd_of_le hKP) with h | h
  · exact Or.inl (Subgroup.card_eq_one.mp h)
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge hKP h.ge)

theorem normal_eq_bot_of_commutator_eq_center {G : Type*} [Group G]
    (hZ : commutator G = Subgroup.center G) (hp : (Nat.card (commutator G)).Prime)
    (K : Subgroup G) [K.Normal] (hK : ¬ IsMulCommutative (G ⧸ K)) : K = ⊥ := by
  have hmeet : K ⊓ commutator G = ⊥ := by
    rcases eq_bot_or_eq_of_le_of_prime_card hp (inf_le_right : K ⊓ commutator G ≤ _) with h | h
    · exact h
    · exact absurd (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
        (h ▸ inf_le_left)) hK
  have hcomm : ⁅K, (⊤ : Subgroup G)⁆ ≤ K ⊓ commutator G :=
    le_inf (Subgroup.commutator_le_left K ⊤) (Subgroup.commutator_mono le_top le_rfl)
  rw [hmeet, le_bot_iff, Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.coe_top,
    Subgroup.centralizer_univ, ← hZ] at hcomm
  rwa [inf_eq_left.mpr hcomm] at hmeet

theorem quotient_eq_bot_and_card_center_eq_two {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hZ : commutator H = Subgroup.center H)
    (h2 : Nat.card (commutator H) = 2) (K : Subgroup G) [K.Normal]
    (hK : ¬ IsMulCommutative (G ⧸ K)) :
    K = ⊥ ∧ Nat.card (Subgroup.center (G ⧸ K)) = 2 ∧
      Nat.card (commutator (G ⧸ K)) = 2 := by
  have hcommG : (commutator G).map (e : G →* H) = commutator H :=
    map_commutator_of_surjective e.surjective
  have hZG : commutator G = Subgroup.center G :=
    Subgroup.map_injective e.injective (hcommG.trans (hZ.trans (Subgroup.map_center_eq e).symm))
  have hcardG : Nat.card (commutator G) = 2 := by
    rw [← h2, ← hcommG, Subgroup.card_map_of_injective e.injective]
  have hbot := normal_eq_bot_of_commutator_eq_center hZG (hcardG ▸ Nat.prime_two) K hK
  subst hbot
  let q : G ⧸ (⊥ : Subgroup G) ≃* G := QuotientGroup.quotientBot
  refine ⟨rfl, ?_, ?_⟩
  · rw [Nat.card_congr (Subgroup.centerCongr q).toEquiv, ← hZG, hcardG]
  · have hmap : (commutator (G ⧸ (⊥ : Subgroup G))).map (q : G ⧸ (⊥ : Subgroup G) →* G) =
        commutator G := map_commutator_of_surjective q.surjective
    rw [← Subgroup.card_map_of_injective (f := (q : G ⧸ (⊥ : Subgroup G) →* G)) q.injective,
      hmap, hcardG]

end Erdos1162
end M208

section M215
namespace Erdos1162.ElementaryEightModule

abbrev K := ZMod 2
abbrev V := BitVec 3 → K
abbrev Word := BitVec 8
abbrev Mask := BitVec 256

def bitScalar (b : Bool) : K := if b then 1 else 0

def mkWord (f : Fin 8 → Bool) : Word :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)

theorem mkWord_bit (f : Fin 8 → Bool) (i : ℕ) (hi : i < 8) :
    (mkWord f).getLsbD i = f ⟨i,hi⟩ := by
  have hh : i < (List.ofFn f).length := by simpa using hi
  simp only [mkWord,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hh,Option.getD_some,List.getElem_ofFn]

def decode (w : Word) : V := fun i => bitScalar (w.getLsbD i.toNat)

def encode (f : V) : Word := mkWord (fun i => decide (f (BitVec.ofNat 3 i.val) = 1))

theorem decode_encode (f : V) : decode (encode f) = f := by
  funext i
  have hscalar : ∀ x : K, bitScalar (decide (x = 1)) = x := by decide +kernel
  change bitScalar ((mkWord _).getLsbD i.toNat) = f i
  rw [mkWord_bit _ i.toNat i.isLt]
  simpa using hscalar (f i)

@[simp] theorem decode_zero : decode 0 = 0 := by
  funext i
  simp [decode,bitScalar]

theorem decode_xor (u v : Word) : decode (u ^^^ v) = decode u + decode v := by
  have hscalar : ∀ a b : Bool, bitScalar (Bool.xor a b) = bitScalar a + bitScalar b := by decide +kernel
  funext i
  simp only [decode,BitVec.getLsbD_xor,Pi.add_apply]
  exact hscalar _ _

def shift (g : BitVec 3) (w : Word) : Word :=
  mkWord (fun i => w.getLsbD ((g ^^^ BitVec.ofNat 3 i.val).toNat))

theorem decode_shift (g : BitVec 3) (w : Word) : decode (shift g w) = fun i => decode w (g ^^^ i) := by
  funext i
  unfold decode shift
  rw [mkWord_bit _ i.toNat i.isLt]
  simp

def maskHas (m : Mask) (v : Word) : Bool := m.getLsbD v.toNat

def singletonMask (v : Word) : Mask := BitVec.twoPow 256 v.toNat

theorem maskHas_singleton (v w : Word) : maskHas (singletonMask v) w ↔ v = w := by
  have h := v.isLt
  simp only [maskHas,singletonMask,BitVec.getLsbD_twoPow,Bool.and_eq_true,decide_eq_true_eq,h,true_and]
  exact ⟨BitVec.eq_of_toNat_eq,congrArg BitVec.toNat⟩

theorem maskHas_or (m n : Mask) (v : Word) : maskHas (m ||| n) v ↔ maskHas m v ∨ maskHas n v := by
  simp [maskHas,Bool.or_eq_true]

def maskLe (m n : Mask) : Bool := (m &&& n) == m

theorem maskLe_sound {m n : Mask} {v : Word} (h : maskLe m n = true) (hm : maskHas m v) : maskHas n v := by
  have hx := congrArg (fun t : Mask => t.getLsbD v.toNat) (beq_iff_eq.mp h : m &&& n = m)
  have hm' : m.getLsbD v.toNat = true := hm
  change n.getLsbD v.toNat = true
  simpa [hm',BitVec.getLsbD_and] using hx

def pack : List Word → Mask :=
  List.foldr (fun v m => singletonMask v ||| m) 0

theorem maskHas_pack (vs : List Word) (v : Word) : maskHas (pack vs) v ↔ v ∈ vs := by
  induction vs with
  | nil => simp [pack,maskHas]
  | cons w ws ih =>
    change maskHas (singletonMask w ||| pack ws) v ↔ _
    rw [maskHas_or,maskHas_singleton,ih,List.mem_cons,eq_comm (a := w)]

def xorSums : List Word → List Word
  | [] => [0]
  | v :: rest => xorSums rest ++ (xorSums rest).map (v ^^^ ·)

theorem xorSums_sound (M : Submodule K V) {vs : List Word}
    (h : ∀ w ∈ vs, decode w ∈ M) : ∀ w ∈ xorSums vs, decode w ∈ M := by
  induction vs with
  | nil =>
    intro w hw
    have h0 : w = 0 := by simpa [xorSums] using hw
    rw [h0,decode_zero]
    exact M.zero_mem
  | cons v rest ih =>
    have hr := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    intro w hw
    simp only [xorSums,List.mem_append,List.mem_map] at hw
    rcases hw with hw | ⟨a,ha,rfl⟩
    · exact hr w hw
    · rw [decode_xor]
      exact M.add_mem (h v (List.mem_cons_self ..)) (hr a ha)

def xorCombination : List Word → ℕ → Word
  | [], _ => 0
  | w :: ws, c => (if c.testBit 0 then w else 0) ^^^ xorCombination ws (c / 2)

theorem xorCombination_sound (M : Submodule K V) {ws : List Word}
    (h : ∀ w ∈ ws, decode w ∈ M) (c : ℕ) : decode (xorCombination ws c) ∈ M := by
  induction ws generalizing c with
  | nil =>
    change decode (0 : Word) ∈ M
    rw [decode_zero]
    exact M.zero_mem
  | cons v rest ih =>
    rw [xorCombination,decode_xor]
    apply M.add_mem
    · split
      · exact h _ (List.mem_cons_self ..)
      · rw [decode_zero]
        exact M.zero_mem
    · exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) _

def translates (seeds : Fin 3 → Word) : List Word :=
  (List.finRange 8).flatMap fun g => (List.finRange 3).map fun i => shift (BitVec.ofNat 3 g.val) (seeds i)

theorem mem_translates {seeds : Fin 3 → Word} {w : Word} (h : w ∈ translates seeds) :
    ∃ g : BitVec 3, ∃ i : Fin 3, w = shift g (seeds i) := by
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,i,rfl⟩

def orbit (w : Word) : List Word :=
  (List.finRange 8).map fun g => shift (BitVec.ofNat 3 g.val) w

theorem mem_orbit {w v : Word} (h : v ∈ orbit w) : ∃ g : BitVec 3, v = shift g w := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

def Stable (M : Submodule K V) : Prop := ∀ (g : BitVec 3) (v : V), v ∈ M → (fun i => v (g ^^^ i)) ∈ M

def seedSpan (seeds : Fin 3 → Word) : Submodule K V :=
  Submodule.span K (Set.range fun gi : BitVec 3 × Fin 3 => fun i => (decode (seeds gi.2)) (gi.1 ^^^ i))

theorem seedSpan_le {M : Submodule K V} (hM : Stable M) (seeds : Fin 3 → Word)
    (h : ∀ i, decode (seeds i) ∈ M) : seedSpan seeds ≤ M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,i⟩,rfl⟩
  exact hM g _ (h i)

structure SeedRow where
  mask : Mask
  seeds : Fin 3 → Word
  basis : List (Word × ℕ)

def SeedRow.words (r : SeedRow) : List Word := xorSums (r.basis.map Prod.fst)

def SeedRow.check (r : SeedRow) : Bool :=
  r.basis.all (fun p => xorCombination (translates r.seeds) p.2 == p.1) && (pack r.words == r.mask)

theorem SeedRow.check_words (r : SeedRow) (h : r.check = true) : pack r.words = r.mask := by
  simp only [SeedRow.check,Bool.and_eq_true,beq_iff_eq] at h
  exact h.2

theorem SeedRow.check_sound (r : SeedRow) (hr : r.check = true) {w : Word}
    (hw : maskHas r.mask w) : decode w ∈ seedSpan r.seeds := by
  rw [← r.check_words hr,maskHas_pack] at hw
  apply xorSums_sound _ _ w hw
  intro v hv
  obtain ⟨⟨a,c⟩,hdata,rfl⟩ := List.mem_map.mp hv
  simp only [SeedRow.check,Bool.and_eq_true] at hr
  have he : xorCombination (translates r.seeds) c = a := beq_iff_eq.mp (List.all_eq_true.mp hr.1 _ hdata)
  rw [← he]
  apply xorCombination_sound
  intro u hu
  obtain ⟨g,i,rfl⟩ := mem_translates hu
  rw [decode_shift]
  exact Submodule.subset_span (Set.mem_range_self (g,i))

abbrev CertifiedRow := {r : SeedRow // r.check = true}

structure Move (n : ℕ) where
  representative : Word
  target : Fin n
  supports : Fin 3 → (Word × ℕ)

def translatedMask (r : SeedRow) (v : Word) : Mask := pack (r.words.map (v ^^^ ·))

def Move.check {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) (m : Move n) : Bool :=
  let src := rows i
  let tgt := rows m.target
  maskLe src.mask tgt.mask && maskLe (translatedMask src m.representative) tgt.mask &&
  (List.finRange 3).all (fun j =>
    maskHas src.mask (m.supports j).1 &&
    (((m.supports j).1 ^^^ xorCombination (orbit m.representative) (m.supports j).2) == tgt.seeds j))

def moveCoverage {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) (moves : List (Move n)) : Mask :=
  moves.foldr (fun m s => translatedMask (rows i) m.representative ||| s) (rows i).mask

def checkMoves {n : ℕ} (rows : Fin n → SeedRow) (i : Fin n) (moves : List (Move n)) : Bool :=
  moves.all (fun m => m.check rows i) && (moveCoverage rows i moves == BitVec.allOnes 256)

end Erdos1162.ElementaryEightModule
end M215

section M240
namespace Erdos1162.ElementaryEightCarry

open scoped BigOperators

local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2 ^ n)) BitVec.equivFin.toEquiv.symm

abbrev Vector := BitVec 3 → ZMod 2

def coord (a : BitVec 3) (i : Fin 3) : ZMod 2 :=
  if a.getLsbD i.val then 1 else 0

def delta (a : BitVec 3) (v : Vector) : Vector :=
  fun x => v (a ^^^ x) + v x

def parity (v : Vector) : ZMod 2 :=
  ∑ x : BitVec 3, v x

def first (v : Vector) (i : Fin 3) : ZMod 2 :=
  ∑ x : BitVec 3, coord x i * v x

def second (v : Vector) (i j : Fin 3) : ZMod 2 :=
  ∑ x : BitVec 3, coord x i * coord x j * v x

def inJ (v : Vector) : Prop :=
  parity v = 0

def inJ2 (v : Vector) : Prop :=
  inJ v ∧ ∀ i, first v i = 0

def inJ3 (v : Vector) : Prop :=
  inJ2 v ∧ ∀ i j, second v i j = 0

private theorem p240_add_self_eq_zero (x : ZMod 2) : x + x = 0 := by
  calc
    x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 by decide, zero_mul]

private theorem p240_coord_xor (a x : BitVec 3) (i : Fin 3) :
    coord (a ^^^ x) i = coord a i + coord x i := by
  cases ha : a.getLsbD i.val <;> cases hx : x.getLsbD i.val <;>
    simp only [coord, BitVec.getLsbD_xor, ha, hx] <;> decide

private def p240_xorEquiv (a : BitVec 3) : BitVec 3 ≃ BitVec 3 where
  toFun x := a ^^^ x
  invFun x := a ^^^ x
  left_inv x := by simp [← BitVec.xor_assoc]
  right_inv x := by simp [← BitVec.xor_assoc]

private theorem p240_weighted_delta (a : BitVec 3) (v w : Vector) :
    (∑ x : BitVec 3, w x * delta a v x) =
      ∑ x : BitVec 3, (w (a ^^^ x) + w x) * v x := by
  simp only [delta, mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  simpa [p240_xorEquiv, ← BitVec.xor_assoc] using
    (Equiv.sum_comp (p240_xorEquiv a) (fun x : BitVec 3 => w x * v (a ^^^ x))).symm

@[simp]
theorem parity_delta (a : BitVec 3) (v : Vector) :
    parity (delta a v) = 0 := by
  rw [parity]
  simp only [delta, Finset.sum_add_distrib]
  rw [show (∑ x : BitVec 3, v (a ^^^ x)) = ∑ x : BitVec 3, v x from
    Equiv.sum_comp (p240_xorEquiv a) v]
  exact p240_add_self_eq_zero _

theorem first_delta (a : BitVec 3) (v : Vector) (i : Fin 3) :
    first (delta a v) i = coord a i * parity v := by
  rw [first, p240_weighted_delta, parity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [p240_coord_xor, add_assoc, p240_add_self_eq_zero, add_zero]

theorem second_delta (a : BitVec 3) (v : Vector) (i j : Fin 3) :
    second (delta a v) i j =
      coord a i * first v j + coord a j * first v i +
        coord a i * coord a j * parity v := by
  rw [second, p240_weighted_delta]
  simp only [first, parity, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [p240_coord_xor]
  have h := p240_add_self_eq_zero (coord x i * coord x j)
  calc
    _ = (coord a i * (coord x j * v x) + coord a j * (coord x i * v x) +
      coord a i * coord a j * v x) + (coord x i * coord x j + coord x i * coord x j) * v x := by
        ring
    _ = _ := by rw [h, zero_mul, add_zero]

theorem first_add (v w : Vector) (i : Fin 3) :
    first (v + w) i = first v i + first w i := by
  simp [first, mul_add, Finset.sum_add_distrib]

theorem second_add (v w : Vector) (i j : Fin 3) :
    second (v + w) i j = second v i j + second w i j := by
  simp [second, mul_add, Finset.sum_add_distrib]

private def p240_coordCode (m : Fin 3 → ZMod 2) : BitVec 3 :=
  BitVec.ofBoolListLE [decide (m 0 = 1), decide (m 1 = 1), decide (m 2 = 1)]

private theorem p240_coord_coordCode : ∀ (m : Fin 3 → ZMod 2) (i : Fin 3),
    coord (p240_coordCode m) i = m i := by decide +kernel

private theorem p240_exists_nonzero_coord : ∀ a : BitVec 3,
    a ≠ 0 → ∃ i : Fin 3, coord a i ≠ 0 := by decide +kernel

private theorem scalar_of_pair_zero : ∀ (a b : BitVec 3) (p q : ZMod 2),
    a ≠ 0 → b ≠ 0 → a ≠ b →
    (∀ i, coord b i * p + coord a i * q = 0) → p = 0 := by decide +kernel

theorem square_inJ2_of_mixed_inJ2 (a b : BitVec 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (v w : Vector)
    (hmix : inJ2 (delta b v + delta a w)) :
    inJ2 (delta a v) := by
  have hp : parity v = 0 := by
    apply scalar_of_pair_zero a b (parity v) (parity w) ha hb hab
    intro i
    simpa only [first_add, first_delta] using hmix.2 i
  exact ⟨parity_delta a v, fun i => by rw [first_delta, hp, mul_zero]⟩

private def p240_wedge (a b : BitVec 3) (i j : Fin 3) : ZMod 2 :=
  coord a i * coord b j + coord a j * coord b i

private def p240_det (a b c : BitVec 3) : ZMod 2 :=
  coord a 0 * p240_wedge b c 1 2 + coord a 1 * p240_wedge b c 0 2 + coord a 2 * p240_wedge b c 0 1

set_option maxRecDepth 10000 in
private theorem p240_mem_plane_of_det_zero : ∀ a b m : BitVec 3,
    a ≠ 0 → b ≠ 0 → a ≠ b → p240_det a b m = 0 →
    m = 0 ∨ m = a ∨ m = b ∨ m = a ^^^ b := by decide +kernel

private theorem p240_det_repeated : ∀ a m : BitVec 3, p240_det a a m = 0 := by decide +kernel

private theorem p240_wedge_zero : ∀ (a : BitVec 3) (i j : Fin 3), p240_wedge a 0 i j = 0 := by
  decide +kernel

private theorem p240_wedge_self : ∀ (a : BitVec 3) (i j : Fin 3), p240_wedge a a i j = 0 := by
  decide +kernel

private theorem p240_det_of_wedge_pair (a b m n : BitVec 3)
    (h : ∀ i j, p240_wedge b m i j + p240_wedge a n i j = 0) : p240_det a b m = 0 := by
  have hm (i j : Fin 3) : p240_wedge b m i j = p240_wedge a n i j := by
    rw [← add_zero (p240_wedge b m i j), ← p240_add_self_eq_zero (p240_wedge a n i j), ← add_assoc, h, zero_add]
  simpa only [p240_det, hm] using p240_det_repeated a n

private theorem xor_left_cancel {a b c : BitVec 3} (h : a ^^^ b = a ^^^ c) :
    b = c := by
  simpa [← BitVec.xor_assoc] using congrArg (fun x => a ^^^ x) h

private theorem p240_wedge_of_pair_relations (a b c m n p : BitVec 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (h₁ : ∀ i j, p240_wedge b m i j + p240_wedge a n i j = 0)
    (h₂ : ∀ i j, p240_wedge c m i j + p240_wedge a p i j = 0) :
    ∀ i j, p240_wedge a m i j = 0 := by
  have hba : b ≠ a ^^^ c := fun h => habc (by
    simpa [← BitVec.xor_assoc] using congrArg (fun x => a ^^^ x) h)
  have hxor : a ^^^ b ≠ a ^^^ c := fun h => hbc (xor_left_cancel h)
  have hm : m = 0 ∨ m = a := by
    have hmb := p240_mem_plane_of_det_zero a b m ha hb hab (p240_det_of_wedge_pair a b m n h₁)
    have hmc := p240_mem_plane_of_det_zero a c m ha hc hac (p240_det_of_wedge_pair a c m p h₂)
    rcases hmb with h | h | rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
    · rcases hmc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (hbc h)
      · exact False.elim (hba h)
    · rcases hmc with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim (habc h)
      · exact False.elim (hxor h)
  rcases hm with hm | hm
  · rw [hm]
    exact p240_wedge_zero a
  · rw [hm]
    exact p240_wedge_self a

private theorem parity_eq_zero_of_delta_inJ2 {a : BitVec 3} (ha : a ≠ 0) {v : Vector}
    (hv : inJ2 (delta a v)) : parity v = 0 := by
  obtain ⟨i, hi⟩ := p240_exists_nonzero_coord a ha
  have h := hv.2 i
  rw [first_delta] at h
  have he : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide +kernel
  simpa only [he _ hi, one_mul] using h

theorem square_inJ3_of_mixed_inJ3 (a b c : BitVec 3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (habc : a ^^^ b ≠ c)
    (u v w : Vector) (hu : inJ2 (delta a u)) (hv : inJ2 (delta b v)) (hw : inJ2 (delta c w))
    (h₁ : inJ3 (delta b u + delta a v)) (h₂ : inJ3 (delta c u + delta a w)) :
    inJ3 (delta a u) := by
  have hpu := parity_eq_zero_of_delta_inJ2 ha hu
  have hpv := parity_eq_zero_of_delta_inJ2 hb hv
  have hpw := parity_eq_zero_of_delta_inJ2 hc hw
  refine ⟨hu, ?_⟩
  have h := p240_wedge_of_pair_relations a b c (p240_coordCode (first u)) (p240_coordCode (first v))
    (p240_coordCode (first w)) ha hb hc hab hac hbc habc
  have h₁' : ∀ i j,
      p240_wedge b (p240_coordCode (first u)) i j + p240_wedge a (p240_coordCode (first v)) i j = 0 := by
    intro i j
    simpa only [p240_wedge, p240_coord_coordCode, second_add, second_delta, hpu, hpv, mul_zero, add_zero]
      using h₁.2 i j
  have h₂' : ∀ i j,
      p240_wedge c (p240_coordCode (first u)) i j + p240_wedge a (p240_coordCode (first w)) i j = 0 := by
    intro i j
    simpa only [p240_wedge, p240_coord_coordCode, second_add, second_delta, hpu, hpw, mul_zero, add_zero]
      using h₂.2 i j
  intro i j
  simpa only [p240_wedge, p240_coord_coordCode, second_delta, hpu, mul_zero, add_zero] using h h₁' h₂' i j

end Erdos1162.ElementaryEightCarry
end M240

section M264
namespace Erdos1162

theorem xor_actor_mul {K X : Type*} [Group K] [MulAction K X] [Nonempty X] {w : ℕ}
    {e : X → BitVec w} {c : K → BitVec w}
    (he : ∀ t x, e (t • x) = c t ^^^ e x) (t s : K) :
    c (t * s) = c t ^^^ c s := by
  obtain ⟨x⟩ := ‹Nonempty X›
  apply (BitVec.xor_left_inj (e x)).mp
  rw [← he (t * s) x, mul_smul, he t, he s, BitVec.xor_assoc]

theorem injective_xor_actor {K X : Type*} [Group K] [MulAction K X] [FaithfulSMul K X] {w : ℕ}
    {e : X → BitVec w} {c : K → BitVec w}
    (hei : Function.Injective e) (he : ∀ t x, e (t • x) = c t ^^^ e x) :
    Function.Injective c := by
  intro t s h
  exact eq_of_smul_eq_smul fun x => hei (by rw [he t, he s, h])

theorem exists_three_xor_directions {K : Type*} [Group K] (P : Subgroup K)
    (hP : Nat.card P = 4) (c : K → BitVec 3)
    (hci : Function.Injective c) (hcs : Function.Surjective c)
    (hcmul : ∀ t s, c (t * s) = c t ^^^ c s) :
    ∃ t p q : K, t ∉ P ∧ p ∈ P ∧ q ∈ P ∧
      c t ≠ 0 ∧ c p ≠ 0 ∧ c q ≠ 0 ∧
      c t ≠ c p ∧ c t ≠ c q ∧ c p ≠ c q ∧ c t ^^^ c p ≠ c q := by
  classical
  let d : K ≃ Fin 8 := (Equiv.ofBijective c ⟨hci, hcs⟩).trans BitVec.equivFin.toEquiv
  let _ : Finite K := Finite.of_injective d d.injective
  have hK : Nat.card K = 8 := (Nat.card_congr d).trans (Nat.card_fin 8)
  obtain ⟨t, ht⟩ : ∃ t : K, t ∉ P := by
    by_contra! hall
    let f : K → P := fun u => ⟨u, hall u⟩
    have hle := Nat.card_le_card_of_injective f (fun _ _ h => congrArg Subtype.val h)
    rw [hK, hP] at hle
    omega
  have hP₃ : 3 ≤ ENat.card P := by
    rw [ENat.card_eq_coe_natCard, hP]
    decide
  obtain ⟨p, hp, _⟩ := ENat.exists_ne_ne_of_three_le hP₃ (1 : P) (1 : P)
  obtain ⟨q, hq, hqp⟩ := ENat.exists_ne_ne_of_three_le hP₃ (1 : P) p
  have h1 : c 1 = 0 := by simpa only [one_mul, BitVec.xor_self, BitVec.ofNat_eq_ofNat] using hcmul 1 1
  have hzero {u : K} (hu : u ≠ 1) : c u ≠ 0 := fun h => hu (hci (h.trans h1.symm))
  refine ⟨t, p, q, ht, p.property, q.property, hzero ?_, hzero ?_, hzero ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => ht (h.symm ▸ P.one_mem)
  · exact fun h => hp (Subtype.ext h)
  · exact fun h => hq (Subtype.ext h)
  · exact fun h => ht (hci h ▸ p.property)
  · exact fun h => ht (hci h ▸ q.property)
  · exact fun h => hqp (Subtype.ext (hci h).symm)
  · intro h
    have he : t * (p : K) = q := hci ((hcmul t p).trans h)
    have hpq : t * (p : K) ∈ P := he.symm ▸ q.property
    exact ht (by simpa only [mul_inv_cancel_right] using P.mul_mem hpq (P.inv_mem p.property))

end Erdos1162
end M264

section M266
namespace Erdos1162

open Finset

variable {P Q ι κ : Type*}

structure IsSymmetricChainDecomposition [PartialOrder P] (rk : P → ℕ) (N : ℕ) (chain : P → ι)
    (start : ι → ℕ) : Prop where

  two_mul_start_le (c : ι) : 2 * start c ≤ N

  start_le_rank (x : P) : start (chain x) ≤ rk x

  rank_le_sub_start (x : P) : rk x ≤ N - start (chain x)

  exists_rank (c : ι) (t : ℕ) : start c ≤ t → t ≤ N - start c → ∃ x, chain x = c ∧ rk x = t

  le_of_rank_le {x y : P} : chain x = chain y → rk x ≤ rk y → x ≤ y

def HasSymmetricChainDecomposition [PartialOrder P] (rk : P → ℕ) (N : ℕ) : Prop :=
  ∃ (k : ℕ) (chain : P → Fin k) (start : Fin k → ℕ),
    IsSymmetricChainDecomposition rk N chain start

namespace IsSymmetricChainDecomposition

variable [PartialOrder P] {rk : P → ℕ} {N : ℕ} {chain : P → ι} {start : ι → ℕ}

theorem rank_le (h : IsSymmetricChainDecomposition rk N chain start) (x : P) : rk x ≤ N :=
  (h.rank_le_sub_start x).trans (Nat.sub_le N _)

theorem eq_of_rank_eq (h : IsSymmetricChainDecomposition rk N chain start) {x y : P}
    (hc : chain x = chain y) (hr : rk x = rk y) : x = y :=
  le_antisymm (h.le_of_rank_le hc hr.le) (h.le_of_rank_le hc.symm hr.ge)

theorem existsUnique_rank (h : IsSymmetricChainDecomposition rk N chain start) (c : ι) {t : ℕ}
    (h₁ : start c ≤ t) (h₂ : t ≤ N - start c) : ∃! x, chain x = c ∧ rk x = t := by
  obtain ⟨x, hx⟩ := h.exists_rank c t h₁ h₂
  exact ⟨x, hx, fun y hy => h.eq_of_rank_eq (hy.1.trans hx.1.symm) (hy.2.trans hx.2.symm)⟩

theorem existsUnique_rank_half (h : IsSymmetricChainDecomposition rk N chain start) (c : ι) :
    ∃! x, chain x = c ∧ rk x = N / 2 := by
  have := h.two_mul_start_le c
  exact h.existsUnique_rank c (by omega) (by omega)

theorem isChain_preimage (h : IsSymmetricChainDecomposition rk N chain start) (c : ι) :
    IsChain (· ≤ ·) (chain ⁻¹' {c}) := by
  intro x hx y hy _
  have hxy : chain x = chain y := hx.trans hy.symm
  rcases le_total (rk x) (rk y) with hr | hr
  · exact Or.inl (h.le_of_rank_le hxy hr)
  · exact Or.inr (h.le_of_rank_le hxy.symm hr)

theorem of_orderIso [PartialOrder Q] {rkQ : Q → ℕ}
    (h : IsSymmetricChainDecomposition rk N chain start) (e : P ≃o Q)
    (he : ∀ x, rkQ (e x) = rk x) :
    IsSymmetricChainDecomposition rkQ N (chain ∘ e.symm) start := by
  have hrk (y : Q) : rkQ y = rk (e.symm y) := by rw [← he, e.apply_symm_apply]
  refine ⟨h.two_mul_start_le, fun y => ?_, fun y => ?_, fun c t h₁ h₂ => ?_, fun hc hr => ?_⟩
  · rw [hrk]
    exact h.start_le_rank _
  · rw [hrk]
    exact h.rank_le_sub_start _
  · obtain ⟨x, hx, hxt⟩ := h.exists_rank c t h₁ h₂
    exact ⟨e x, by simpa using hx, by rw [he, hxt]⟩
  · rw [hrk, hrk] at hr
    exact e.symm.le_iff_le.mp (h.le_of_rank_le hc hr)

theorem comp_equiv (h : IsSymmetricChainDecomposition rk N chain start) (e : ι ≃ κ) :
    IsSymmetricChainDecomposition rk N (e ∘ chain) (start ∘ e.symm) := by
  refine ⟨fun c => h.two_mul_start_le _, fun x => ?_, fun x => ?_, fun c t h₁ h₂ => ?_,
    fun hc hr => h.le_of_rank_le (e.injective hc) hr⟩
  · simpa using h.start_le_rank x
  · simpa using h.rank_le_sub_start x
  · obtain ⟨x, hx, hxt⟩ := h.exists_rank (e.symm c) t h₁ h₂
    exact ⟨x, by simp [hx], hxt⟩

theorem hasSymmetricChainDecomposition [Finite ι]
    (h : IsSymmetricChainDecomposition rk N chain start) : HasSymmetricChainDecomposition rk N := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨k, e ∘ chain, start ∘ e.symm, h.comp_equiv e⟩

variable [Fintype P]

theorem card_filter_rank_eq [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start)
    (t : ℕ) : #{x | rk x = t} = #{c | start c ≤ t ∧ t ≤ N - start c} := by
  refine card_bij (fun x _ => chain x) (fun x hx => ?_) (fun x hx y hy hxy => ?_) fun c hc => ?_
  · rw [mem_filter_univ] at hx ⊢
    exact ⟨hx ▸ h.start_le_rank x, hx ▸ h.rank_le_sub_start x⟩
  · rw [mem_filter_univ] at hx hy
    exact h.eq_of_rank_eq hxy (hx.trans hy.symm)
  · rw [mem_filter_univ] at hc
    obtain ⟨x, hx, hxt⟩ := h.exists_rank c t hc.1 hc.2
    exact ⟨x, (mem_filter_univ x).mpr hxt, hx⟩

theorem card_filter_rank_eq_zero (h : IsSymmetricChainDecomposition rk N chain start) {t : ℕ}
    (ht : N < t) : #{x | rk x = t} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x _ hx
  have := h.rank_le x
  omega

theorem card_filter_rank_sub [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start)
    {t : ℕ} (ht : t ≤ N) : #{x | rk x = N - t} = #{x | rk x = t} := by
  rw [h.card_filter_rank_eq, h.card_filter_rank_eq]
  congr 1
  refine filter_congr fun c _ => ?_
  have := h.two_mul_start_le c
  omega

theorem card_filter_rank_mono [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N / 2) : #{x | rk x = s} ≤ #{x | rk x = t} := by
  rw [h.card_filter_rank_eq, h.card_filter_rank_eq]
  refine card_le_card fun c hc => ?_
  rw [mem_filter_univ] at hc ⊢
  have := h.two_mul_start_le c
  omega

theorem card_filter_rank_half [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start) :
    #{x | rk x = N / 2} = Fintype.card ι := by
  rw [h.card_filter_rank_eq, filter_true_of_mem, card_univ]
  intro c _
  have := h.two_mul_start_le c
  omega

theorem card_filter_rank_le_half [Fintype ι] (h : IsSymmetricChainDecomposition rk N chain start)
    (t : ℕ) : #{x | rk x = t} ≤ #{x | rk x = N / 2} := by
  rw [h.card_filter_rank_half, h.card_filter_rank_eq, ← card_univ]
  exact card_filter_le _ _

end IsSymmetricChainDecomposition

namespace HasSymmetricChainDecomposition

variable [PartialOrder P] {rk : P → ℕ} {N : ℕ}

theorem of_orderIso [PartialOrder Q] {rkQ : Q → ℕ} (h : HasSymmetricChainDecomposition rk N)
    (e : P ≃o Q) (he : ∀ x, rkQ (e x) = rk x) : HasSymmetricChainDecomposition rkQ N := by
  obtain ⟨k, chain, start, h⟩ := h
  exact ⟨k, _, _, h.of_orderIso e he⟩

variable [Fintype P]

theorem card_filter_rank_eq_zero (h : HasSymmetricChainDecomposition rk N) {t : ℕ}
    (ht : N < t) : #{x | rk x = t} = 0 := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_filter_rank_eq_zero ht

theorem card_filter_rank_sub (h : HasSymmetricChainDecomposition rk N) {t : ℕ} (ht : t ≤ N) :
    #{x | rk x = N - t} = #{x | rk x = t} := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_filter_rank_sub ht

theorem card_filter_rank_mono (h : HasSymmetricChainDecomposition rk N) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ N / 2) : #{x | rk x = s} ≤ #{x | rk x = t} := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_filter_rank_mono hst ht

theorem card_filter_rank_le_half (h : HasSymmetricChainDecomposition rk N) (t : ℕ) :
    #{x | rk x = t} ≤ #{x | rk x = N / 2} := by
  obtain ⟨k, chain, start, h⟩ := h
  exact h.card_filter_rank_le_half t

end HasSymmetricChainDecomposition

end Erdos1162
end M266

section M270
namespace Erdos1162

variable {ι k V : Type*}

section Position

variable [LT ι] [Zero k]

structure IsLeadingPosition (v : ι → k) (a : ι) : Prop where

  apply_ne_zero : v a ≠ 0

  apply_eq_zero_of_lt : ∀ ⦃c : ι⦄, a < c → v c = 0

theorem isLeadingPosition_iff {v : ι → k} {a : ι} :
    IsLeadingPosition v a ↔ v a ≠ 0 ∧ ∀ c, a < c → v c = 0 :=
  ⟨fun h => ⟨h.apply_ne_zero, fun _ hc => h.apply_eq_zero_of_lt hc⟩,
    fun h => ⟨h.1, h.2⟩⟩

theorem IsLeadingPosition.ne_zero {v : ι → k} {a : ι} (h : IsLeadingPosition v a) : v ≠ 0 :=
  fun hv => h.apply_ne_zero (congrFun hv a)

end Position

section LinearOrder

variable [LinearOrder ι] [Zero k] {v : ι → k} {a b : ι}

theorem IsLeadingPosition.unique (ha : IsLeadingPosition v a) (hb : IsLeadingPosition v b) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact absurd (ha.apply_eq_zero_of_lt h) hb.apply_ne_zero
  · exact h
  · exact absurd (hb.apply_eq_zero_of_lt h) ha.apply_ne_zero

theorem IsLeadingPosition.le_of_apply_ne_zero (h : IsLeadingPosition v a) {c : ι}
    (hc : v c ≠ 0) : c ≤ a :=
  not_lt.mp fun hac => hc (h.apply_eq_zero_of_lt hac)

theorem isLeadingPosition_iff_isGreatest :
    IsLeadingPosition v a ↔ IsGreatest {c | v c ≠ 0} a :=
  ⟨fun h => ⟨h.apply_ne_zero, fun _ hc => h.le_of_apply_ne_zero hc⟩,
    fun h => ⟨h.1, fun _ hac =>
      Classical.byContradiction fun hc => absurd hac (not_lt.mpr (h.2 hc))⟩⟩

variable [Finite ι]

theorem exists_isLeadingPosition (hv : v ≠ 0) : ∃ a, IsLeadingPosition v a := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hv
  obtain ⟨a, ha, hmax⟩ := (Finset.univ.filter fun c => v c ≠ 0).exists_max_image id
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  refine ⟨a, (Finset.mem_filter.mp ha).2, fun c hac => Classical.byContradiction fun hc => ?_⟩
  exact absurd (hmax c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩)) (not_le.mpr hac)

theorem exists_isLeadingPosition_iff : (∃ a, IsLeadingPosition v a) ↔ v ≠ 0 :=
  ⟨fun ⟨_, h⟩ => h.ne_zero, exists_isLeadingPosition⟩

theorem existsUnique_isLeadingPosition (hv : v ≠ 0) : ∃! a, IsLeadingPosition v a :=
  let ⟨a, ha⟩ := exists_isLeadingPosition hv
  ⟨a, ha, fun _ hb => hb.unique ha⟩

theorem exists_lt_isLeadingPosition (hv : v ≠ 0) (h : ∀ c, a ≤ c → v c = 0) :
    ∃ c < a, IsLeadingPosition v c := by
  obtain ⟨c, hc⟩ := exists_isLeadingPosition hv
  exact ⟨c, not_le.mp fun hac => hc.apply_ne_zero (h c hac), hc⟩

end LinearOrder

section Elimination

variable [LinearOrder ι] [Finite ι] [Field k] {v w : ι → k} {a : ι}

theorem IsLeadingPosition.exists_lt_isLeadingPosition_sub_smul (hv : IsLeadingPosition v a)
    (hw : IsLeadingPosition w a) (h : w - (w a / v a) • v ≠ 0) :
    ∃ c < a, IsLeadingPosition (w - (w a / v a) • v) c := by
  refine exists_lt_isLeadingPosition h fun c hac => ?_
  rcases hac.eq_or_lt with rfl | hac
  · simp [div_mul_cancel₀ _ hv.apply_ne_zero]
  · simp [hv.apply_eq_zero_of_lt hac, hw.apply_eq_zero_of_lt hac]

end Elimination

section Coordinate

variable [Semiring k] [AddCommMonoid V] [Module k V]

def IsLeadingCoordinate [LT ι] (C : V →ₗ[k] ι → k) (x : V) (a : ι) : Prop :=
  IsLeadingPosition (C x) a

variable {C : V →ₗ[k] ι → k} {x y : V} {a b : ι}

section LT

variable [LT ι]

theorem isLeadingCoordinate_iff_isLeadingPosition :
    IsLeadingCoordinate C x a ↔ IsLeadingPosition (C x) a :=
  Iff.rfl

theorem isLeadingCoordinate_iff :
    IsLeadingCoordinate C x a ↔ C x a ≠ 0 ∧ ∀ c, a < c → C x c = 0 :=
  isLeadingPosition_iff

theorem isLeadingCoordinate_congr (h : C x = C y) :
    IsLeadingCoordinate C x a ↔ IsLeadingCoordinate C y a := by
  rw [isLeadingCoordinate_iff_isLeadingPosition, isLeadingCoordinate_iff_isLeadingPosition, h]

namespace IsLeadingCoordinate

theorem apply_ne_zero (h : IsLeadingCoordinate C x a) : C x a ≠ 0 :=
  IsLeadingPosition.apply_ne_zero h

theorem apply_eq_zero_of_lt (h : IsLeadingCoordinate C x a) {c : ι} (hc : a < c) :
    C x c = 0 :=
  IsLeadingPosition.apply_eq_zero_of_lt h hc

theorem ne_zero (h : IsLeadingCoordinate C x a) : x ≠ 0 := by
  rintro rfl
  exact IsLeadingPosition.ne_zero h (map_zero C)

end IsLeadingCoordinate

end LT

section LinearOrder

variable [LinearOrder ι]

theorem IsLeadingCoordinate.unique (ha : IsLeadingCoordinate C x a)
    (hb : IsLeadingCoordinate C x b) : a = b :=
  IsLeadingPosition.unique ha hb

variable [Finite ι]

theorem existsUnique_isLeadingCoordinate (h : C x ≠ 0) : ∃! a, IsLeadingCoordinate C x a :=
  existsUnique_isLeadingPosition h

end LinearOrder

end Coordinate

section InjectiveCoordinate

variable [LinearOrder ι] [Finite ι] [Field k] [AddCommGroup V] [Module k V]
  {C : V →ₗ[k] ι → k} {x y : V} {a : ι}

theorem existsUnique_isLeadingCoordinate_of_injective (hC : Function.Injective C) (hx : x ≠ 0) :
    ∃! a, IsLeadingCoordinate C x a :=
  existsUnique_isLeadingCoordinate fun h => hx (hC (h.trans (map_zero C).symm))

theorem IsLeadingCoordinate.exists_lt_isLeadingCoordinate_sub_smul (hC : Function.Injective C)
    (hx : IsLeadingCoordinate C x a) (hy : IsLeadingCoordinate C y a)
    (hz : y - (C y a / C x a) • x ≠ 0) :
    ∃ c < a, IsLeadingCoordinate C (y - (C y a / C x a) • x) c := by
  have hCz : C y - (C y a / C x a) • C x ≠ 0 := by
    rw [← map_smul, ← map_sub]
    exact fun h => hz (hC (h.trans (map_zero C).symm))
  obtain ⟨c, hc, h⟩ := IsLeadingPosition.exists_lt_isLeadingPosition_sub_smul hx hy hCz
  refine ⟨c, hc, ?_⟩
  rwa [isLeadingCoordinate_iff_isLeadingPosition, map_sub, map_smul]

end InjectiveCoordinate

section LeadingSet

variable [Semiring k] [AddCommMonoid V] [Module k V] [LT ι] [Fintype ι] (C : V →ₗ[k] ι → k)

open scoped Classical in

noncomputable def leadingSet (S : Submodule k V) : Finset ι :=
  Finset.univ.filter fun a => ∃ x ∈ S, IsLeadingCoordinate C x a

variable {C}

@[simp]
theorem mem_leadingSet {S : Submodule k V} {a : ι} :
    a ∈ leadingSet C S ↔ ∃ x ∈ S, IsLeadingCoordinate C x a := by
  simp [leadingSet]

theorem leadingSet_mono {S T : Submodule k V} (h : S ≤ T) :
    leadingSet C S ⊆ leadingSet C T := by
  intro a ha
  obtain ⟨x, hx, hxa⟩ := mem_leadingSet.mp ha
  exact mem_leadingSet.mpr ⟨x, h hx, hxa⟩

end LeadingSet

section Dimension

variable [LinearOrder ι] [Field k] [AddCommGroup V] [Module k V] {C : V →ₗ[k] ι → k}

theorem linearIndependent_of_isLeadingCoordinate {β : Type*} {f : β → V} {p : β → ι}
    (hp : Function.Injective p) (hf : ∀ i, IsLeadingCoordinate C (f i) (p i)) :
    LinearIndependent k f := by
  classical
  rw [linearIndependent_iff']
  intro s g hs i hi
  by_contra hgi
  obtain ⟨j, hj, hmax⟩ := (s.filter fun i => g i ≠ 0).exists_max_image p
    ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  rw [Finset.mem_filter] at hj
  have h : C (∑ i ∈ s, g i • f i) (p j) = 0 := by rw [hs, map_zero, Pi.zero_apply]
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j hj.1] at h
  · rw [map_smul, Pi.smul_apply, smul_eq_mul] at h
    exact mul_ne_zero hj.2 (hf j).apply_ne_zero h
  · intro l hl hlj
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hg : g l = 0
    · rw [hg, zero_mul]
    · have hlt := lt_of_le_of_ne (hmax l (Finset.mem_filter.mpr ⟨hl, hg⟩)) (hp.ne hlj)
      rw [(hf l).apply_eq_zero_of_lt hlt, mul_zero]

variable [Fintype ι]

theorem card_leadingSet (hC : Function.Injective C) (S : Submodule k V) :
    (leadingSet C S).card = Module.finrank k S := by
  have : FiniteDimensional k V := FiniteDimensional.of_injective C hC
  apply le_antisymm
  · have hx (a : leadingSet C S) : ∃ x : S, IsLeadingCoordinate C x a := by
      obtain ⟨x, hx, hxa⟩ := mem_leadingSet.mp a.2
      exact ⟨⟨x, hx⟩, hxa⟩
    choose f hf using hx
    have hli : LinearIndependent k (S.subtype ∘ f) :=
      linearIndependent_of_isLeadingCoordinate Subtype.val_injective hf
    rw [← Fintype.card_coe]
    exact (LinearIndependent.of_comp S.subtype hli).fintype_card_le_finrank
  · let φ : S →ₗ[k] leadingSet C S → k :=
      LinearMap.funLeft k k Subtype.val ∘ₗ C ∘ₗ S.subtype
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      by_contra hne
      have hCx : C x ≠ 0 := fun h => hne (Subtype.ext (hC (h.trans (map_zero C).symm)))
      obtain ⟨a, ha⟩ := exists_isLeadingPosition hCx
      have hmem : a ∈ leadingSet C S := mem_leadingSet.mpr ⟨x, x.2, ha⟩
      exact ha.apply_ne_zero (congrFun hx ⟨a, hmem⟩)
    have h := LinearMap.finrank_le_finrank_of_injective hφ
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

end Dimension

end Erdos1162
end M270

section M272
namespace Erdos1162

variable {G : Type*} [Group G] {p : ℕ}

structure IsIndexStep (p : ℕ) (N M : Subgroup G) : Prop where

  le : N ≤ M

  normal : (N.subgroupOf M).Normal

  relIndex_eq : N.relIndex M = p

structure IsIndexChain (p : ℕ) (H L : Subgroup G) {t : ℕ} (K : Fin (t + 1) → Subgroup G) :
    Prop where

  apply_zero : K 0 = H

  apply_last : K (Fin.last t) = L

  isIndexStep : ∀ i : Fin t, IsIndexStep p (K i.castSucc) (K i.succ)

namespace IsIndexChain

variable {H L M : Subgroup G} {t : ℕ}

theorem monotone {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) : Monotone K :=
  Fin.monotone_iff_le_succ.mpr fun i => (hK.isIndexStep i).le

theorem le_apply {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) (i : Fin (t + 1)) :
    H ≤ K i :=
  hK.apply_zero ▸ hK.monotone (Fin.zero_le i)

theorem apply_le {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) (i : Fin (t + 1)) :
    K i ≤ L :=
  hK.apply_last ▸ hK.monotone (Fin.le_last i)

theorem le {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) : H ≤ L :=
  hK.le_apply (Fin.last t) |>.trans_eq hK.apply_last

theorem init {K : Fin (t + 2) → Subgroup G} (hK : IsIndexChain p H L K) :
    IsIndexChain p H (K (Fin.last t).castSucc) (Fin.init K) where
  apply_zero := hK.apply_zero
  apply_last := rfl
  isIndexStep i := by
    simpa only [Fin.init, Fin.succ_castSucc] using hK.isIndexStep i.castSucc

theorem isIndexStep_last {K : Fin (t + 2) → Subgroup G} (hK : IsIndexChain p H L K) :
    IsIndexStep p (K (Fin.last t).castSucc) L := by
  simpa only [Fin.succ_last, hK.apply_last] using hK.isIndexStep (Fin.last t)

theorem snoc {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H M K) (hML : IsIndexStep p M L) :
    IsIndexChain p H L (Fin.snoc (α := fun _ => Subgroup G) K L) where
  apply_zero := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    exact hK.apply_zero
  apply_last := Fin.snoc_last _ _
  isIndexStep i := by
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hK.apply_last]
      exact hML
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hK.isIndexStep i

theorem relIndex_eq_pow_length {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) :
    H.relIndex L = p ^ t := by
  induction t generalizing L with
  | zero =>
    have hHL : H = L := hK.apply_zero.symm.trans hK.apply_last
    rw [hHL, Subgroup.relIndex_self, pow_zero]
  | succ t ih =>
    rw [← Subgroup.relIndex_mul_relIndex H _ L (hK.init.le) hK.isIndexStep_last.le,
      ih hK.init, hK.isIndexStep_last.relIndex_eq, pow_succ]

theorem length_eq {K : Fin (t + 1) → Subgroup G} (hK : IsIndexChain p H L K) (hp : 2 ≤ p)
    {s : ℕ} (hs : H.relIndex L = p ^ s) : t = s :=
  Nat.pow_right_injective hp (hK.relIndex_eq_pow_length.symm.trans hs)

end IsIndexChain

namespace IsPGroup

variable [Fact p.Prime] [Finite G] {H K L : Subgroup G}

theorem isIndexStep_of_covBy (hG : IsPGroup p G) (h : H ⋖ K) : IsIndexStep p H K := by

  have hmax : IsCoatom (H.subgroupOf K) := by
    refine ⟨fun htop => h.lt.not_ge (Subgroup.subgroupOf_eq_top.mp htop), fun M hM => ?_⟩

    have hle : M.map K.subtype ≤ K := Subgroup.map_subtype_le M
    have hHM : H < M.map K.subtype := by
      obtain ⟨z, hzM, hzH⟩ := IsConcreteLE.exists_of_lt hM
      refine lt_of_le_of_ne (fun y hy => ⟨⟨y, h.le hy⟩, hM.le ?_, rfl⟩) fun hHM => ?_
      · exact Subgroup.mem_subgroupOf.mpr hy
      · exact hzH (Subgroup.mem_subgroupOf.mpr (hHM ▸ ⟨z, hzM, rfl⟩))
    have hMK : M.map K.subtype = K := by
      by_contra hne
      exact h.2 hHM (lt_of_le_of_ne hle hne)
    refine eq_top_iff.mpr fun z _ => ?_
    have hz : (z : G) ∈ M.map K.subtype := by
      rw [hMK]
      exact z.2
    obtain ⟨w, hw, hwz⟩ := hz
    rwa [show w = z from Subtype.ext hwz] at hw
  have := (hG.to_subgroup K).isNilpotent
  exact ⟨h.le,
    Subgroup.NormalizerCondition.normal_of_coatom _ Group.normalizerCondition_of_isNilpotent hmax,
    (hG.to_subgroup K).isCoatom_iff_index_eq_prime.mp hmax⟩

theorem normal_subgroupOf_of_covBy (hG : IsPGroup p G) (h : H ⋖ K) : (H.subgroupOf K).Normal :=
  (isIndexStep_of_covBy hG h).normal

theorem relIndex_eq_of_covBy (hG : IsPGroup p G) (h : H ⋖ K) : H.relIndex K = p :=
  (isIndexStep_of_covBy hG h).relIndex_eq

theorem exists_isIndexChain (hG : IsPGroup p G) (hHL : H ≤ L) :
    ∃ (t : ℕ) (K : Fin (t + 1) → Subgroup G), IsIndexChain p H L K := by
  induction L using WellFoundedLT.induction with
  | ind L ih =>
    rcases hHL.eq_or_lt with rfl | hlt
    · exact ⟨0, fun _ => H, rfl, rfl, fun i => i.elim0⟩
    · obtain ⟨M, hHM, hML⟩ := exists_le_covBy_of_lt hlt
      obtain ⟨t, K, hK⟩ := ih M hML.lt hHM
      exact ⟨t + 1, _, hK.snoc (isIndexStep_of_covBy hG hML)⟩

end IsPGroup

end Erdos1162
end M272

section M305
namespace Erdos1162

open scoped commutatorElement

variable {G : Type*} [Group G]

private lemma mk_mem_center_quotient_inf_commutator (K : Subgroup G) [K.Normal] {g : G}
    (hg : (g : G ⧸ K) ∈ Subgroup.center (G ⧸ K)) :
    (g : G ⧸ (K ⊓ commutator G)) ∈ Subgroup.center (G ⧸ (K ⊓ commutator G)) := by
  rw [Subgroup.mem_center_iff] at hg ⊢
  intro w
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective w
  have hK := hg (h : G ⧸ K)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hK ⊢
  have hcomm : (h * g)⁻¹ * (g * h) = ⁅g⁻¹, h⁻¹⁆ := by
    rw [commutatorElement_def]
    group
  refine Subgroup.mem_inf.mpr ⟨hK, ?_⟩
  rw [hcomm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem card_center_quotient_le_card_center_quotient_inf_commutator [Finite G] (K : Subgroup G)
    [K.Normal] :
    Nat.card (Subgroup.center (G ⧸ K)) ≤
      Nat.card (Subgroup.center (G ⧸ (K ⊓ commutator G))) := by

  refine Nat.card_le_card_of_injective
    (fun c => ⟨((c : G ⧸ K).out : G ⧸ (K ⊓ commutator G)),
      mk_mem_center_quotient_inf_commutator K (by rw [QuotientGroup.out_eq']; exact c.2)⟩) ?_
  intro c c' h
  have h' := QuotientGroup.eq.mp (congrArg Subtype.val h)
  apply Subtype.ext
  rw [← QuotientGroup.out_eq' (c : G ⧸ K), ← QuotientGroup.out_eq' (c' : G ⧸ K)]
  exact QuotientGroup.eq.mpr (Subgroup.mem_inf.mp h').1

end Erdos1162
end M305

section M346
open scoped commutatorElement

namespace Erdos1162.ExtraspecialOuterCarry

def generatorImages : Fin 6 → Fin 16 → Fin 16 := ![
  ![8,9,10,11,4,5,6,7,0,1,2,3,12,13,14,15],
  ![0,1,10,11,4,5,14,15,8,9,2,3,12,13,6,7],
  ![3,2,1,0,6,7,4,5,11,10,9,8,14,15,12,13],
  ![5,4,6,7,1,0,2,3,13,12,14,15,9,8,10,11],
  ![0,1,3,2,5,4,6,7,8,9,11,10,13,12,14,15],
  ![0,1,3,2,4,5,7,6,8,9,11,10,12,13,15,14]]

theorem generator_involution : ∀ i q, generatorImages i (generatorImages i q) = q := by
  decide +kernel

def generators (i : Fin 6) : Equiv.Perm (Fin 16) where
  toFun := generatorImages i
  invFun := generatorImages i
  left_inv := generator_involution i
  right_inv := generator_involution i

theorem generators_square (i : Fin 6) : generators i ^ 2 = 1 := by
  apply Equiv.ext
  intro q
  rw [pow_two,Equiv.Perm.mul_apply]
  exact generator_involution i q

abbrev Letter := Fin 6 × Bool

inductive DerivedWord where
  | one
  | comm (i j : Fin 6)
  | inv (u : DerivedWord)
  | mul (u v : DerivedWord)
  | conj (i : Fin 6) (u : DerivedWord)

def inverseLetters (l : List Letter) : List Letter := l.reverse.map fun (i,s) => (i,!s)

def DerivedWord.letters : DerivedWord → List Letter
  | .one => []
  | .comm i j => [(i,true),(j,true),(i,false),(j,false)]
  | .inv u => inverseLetters u.letters
  | .mul u v => u.letters ++ v.letters
  | .conj i u => (i,true) :: u.letters ++ [(i,false)]

def squareWord (i : Fin 6) : List Letter := [(i,true),(i,true)]

def kleinCenterWord : Fin 4 → DerivedWord :=
  ![.one, .comm 4 3, .comm 2 1, .mul (.comm 4 3) (.comm 2 1)]

def relator : Fin 55 → DerivedWord := ![
  .mul (.inv (kleinCenterWord 0)) (.comm 4 5),
  .mul (.inv (kleinCenterWord 0)) (.comm 3 5),
  .mul (.inv (kleinCenterWord 1)) (.comm 3 4),
  .mul (.inv (kleinCenterWord 1)) (.comm 2 5),
  .mul (.inv (kleinCenterWord 1)) (.comm 2 4),
  .mul (.inv (kleinCenterWord 0)) (.comm 2 3),
  .mul (.inv (kleinCenterWord 0)) (.comm 1 5),
  .mul (.inv (kleinCenterWord 0)) (.comm 1 4),
  .mul (.inv (kleinCenterWord 0)) (.comm 1 3),
  .mul (.inv (kleinCenterWord 2)) (.comm 1 2),
  .mul (.inv (kleinCenterWord 0)) (.comm 0 5),
  .mul (.inv (kleinCenterWord 0)) (.comm 0 4),
  .mul (.inv (kleinCenterWord 2)) (.comm 0 3),
  .mul (.inv (kleinCenterWord 0)) (.comm 0 2),
  .mul (.inv (kleinCenterWord 0)) (.comm 0 1),
  .mul (.inv (kleinCenterWord 3)) (.conj 5 (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 2)) (.conj 5 (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 1)) (.conj 5 (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 0)) (.conj 5 (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 3)) (.conj 4 (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 2)) (.conj 4 (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 1)) (.conj 4 (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 0)) (.conj 4 (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 3)) (.conj 3 (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 2)) (.conj 3 (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 1)) (.conj 3 (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 0)) (.conj 3 (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 3)) (.conj 2 (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 2)) (.conj 2 (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 1)) (.conj 2 (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 0)) (.conj 2 (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 3)) (.conj 1 (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 2)) (.conj 1 (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 1)) (.conj 1 (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 0)) (.conj 1 (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 3)) (.conj 0 (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 2)) (.conj 0 (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 1)) (.conj 0 (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 0)) (.conj 0 (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 0)) (.mul (kleinCenterWord 3) (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 1)) (.mul (kleinCenterWord 3) (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 2)) (.mul (kleinCenterWord 3) (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 3)) (.mul (kleinCenterWord 3) (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 1)) (.mul (kleinCenterWord 2) (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 0)) (.mul (kleinCenterWord 2) (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 3)) (.mul (kleinCenterWord 2) (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 2)) (.mul (kleinCenterWord 2) (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 2)) (.mul (kleinCenterWord 1) (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 3)) (.mul (kleinCenterWord 1) (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 0)) (.mul (kleinCenterWord 1) (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 1)) (.mul (kleinCenterWord 1) (kleinCenterWord 0)),
  .mul (.inv (kleinCenterWord 3)) (.mul (kleinCenterWord 0) (kleinCenterWord 3)),
  .mul (.inv (kleinCenterWord 2)) (.mul (kleinCenterWord 0) (kleinCenterWord 2)),
  .mul (.inv (kleinCenterWord 1)) (.mul (kleinCenterWord 0) (kleinCenterWord 1)),
  .mul (.inv (kleinCenterWord 0)) (.mul (kleinCenterWord 0) (kleinCenterWord 0))]

def relatorLetters (r : Fin 55) : List Letter := (relator r).letters

def wordPoint : List Letter → Fin 16 → Fin 16
  | [], q => q
  | (i,_) :: t, q => generatorImages i (wordPoint t q)

theorem wordPoint_relatorLetters : ∀ (r : Fin 55) (q : Fin 16),
    wordPoint (relatorLetters r) q = q := by
  decide +kernel

def letterPoint (a : Letter) (q : Fin 16) : Fin 16 :=
  if a.2 then q else generatorImages a.1 q

def signedOffset : List Letter → (Fin 6 → Fin 16 → ZMod 2) → Fin 16 → ZMod 2
  | [], _, _ => 0
  | a :: t, x, q => signedOffset t x q + x a.1 (letterPoint a (wordPoint t q))

def signedOffsetMap (l : List Letter) :
    (Fin 6 → Fin 16 → ZMod 2) →ₗ[ZMod 2] (Fin 16 → ZMod 2) where
  toFun x q := signedOffset l x q
  map_add' x y := by
    funext q
    induction l with
    | nil => simp [signedOffset]
    | cons a t ih =>
      change signedOffset t (x + y) q + (x a.1 (letterPoint a (wordPoint t q)) +
        y a.1 (letterPoint a (wordPoint t q))) =
        (signedOffset t x q + x a.1 (letterPoint a (wordPoint t q))) +
        (signedOffset t y q + y a.1 (letterPoint a (wordPoint t q)))
      rw [ih]
      simp only [Pi.add_apply]
      ac_rfl
  map_smul' c x := by
    funext q
    induction l with
    | nil => change 0 = c * 0; simp
    | cons a t ih =>
      change signedOffset t (c • x) q + c * x a.1 (letterPoint a (wordPoint t q)) =
        c * (signedOffset t x q + x a.1 (letterPoint a (wordPoint t q)))
      rw [ih,mul_add]
      rfl

@[simp] theorem signedOffsetMap_apply (l : List Letter)
    (x : Fin 6 → Fin 16 → ZMod 2) (q : Fin 16) :
    signedOffsetMap l x q = signedOffset l x q := rfl

def evalSignedWord {G : Type*} [Group G] (u : Fin 6 → G) : List Letter → G
  | [] => 1
  | a :: t => (if a.2 then u a.1 else (u a.1)⁻¹) * evalSignedWord u t

private theorem evalSignedWord_append {G : Type*} [Group G] (u : Fin 6 → G)
    (s t : List Letter) : evalSignedWord u (s ++ t) = evalSignedWord u s * evalSignedWord u t := by
  induction s with
  | nil => simp [evalSignedWord]
  | cons a s ih => simp [evalSignedWord,ih,mul_assoc]

private theorem evalSignedWord_inverse {G : Type*} [Group G] (u : Fin 6 → G)
    (l : List Letter) : evalSignedWord u (inverseLetters l) = (evalSignedWord u l)⁻¹ := by
  induction l with
  | nil => simp [inverseLetters,evalSignedWord]
  | cons a t ih =>
    obtain ⟨i,s⟩ := a
    have he : inverseLetters ((i,s) :: t) = inverseLetters t ++ [(i,!s)] := by
      simp [inverseLetters]
    rw [he,evalSignedWord_append,ih]
    cases s <;> simp [evalSignedWord,mul_inv_rev]

theorem evalSignedWord_letters_mem_commutator {G : Type*} [Group G] (u : Fin 6 → G)
    (d : DerivedWord) : evalSignedWord u d.letters ∈ commutator G := by
  induction d with
  | one => exact (commutator G).one_mem
  | comm i j =>
    change u i * (u j * ((u i)⁻¹ * ((u j)⁻¹ * 1))) ∈ ⁅(⊤ : Subgroup G),⊤⁆
    simpa only [mul_one,← mul_assoc,← commutatorElement_def] using
      Subgroup.commutator_mem_commutator (Subgroup.mem_top (u i)) (Subgroup.mem_top (u j))
  | inv d ih =>
    rw [DerivedWord.letters,evalSignedWord_inverse]
    exact (commutator G).inv_mem ih
  | mul d e hd he =>
    rw [DerivedWord.letters,evalSignedWord_append]
    exact (commutator G).mul_mem hd he
  | conj i d ih =>
    rw [DerivedWord.letters]
    change u i * evalSignedWord u (d.letters ++ [(i,false)]) ∈ commutator G
    rw [evalSignedWord_append]
    change u i * (evalSignedWord u d.letters * ((u i)⁻¹ * 1)) ∈ commutator G
    rw [mul_one,← mul_assoc]
    exact (inferInstance : (commutator G).Normal).conj_mem _ ih (u i)

theorem evalSignedWord_relatorLetters_mem_commutator {G : Type*} [Group G] (u : Fin 6 → G)
    (r : Fin 55) : evalSignedWord u (relatorLetters r) ∈ commutator G :=
  evalSignedWord_letters_mem_commutator u (relator r)

end Erdos1162.ExtraspecialOuterCarry
end M346

section M368
namespace Erdos1162.AlgebraicNormalForm

def digitSet (a : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter fun j => a.val.testBit j.val

theorem mem_digitSet {a : Fin 16} {j : Fin 4} : j ∈ digitSet a ↔ a.val.testBit j.val = true := by
  simp [digitSet]

def ofDigitSet (T : Finset (Fin 4)) : Fin 16 :=
  ⟨∑ j ∈ T, 2 ^ j.val,
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset T.subset_univ) (by decide)⟩

theorem val_ofDigitSet (T : Finset (Fin 4)) : (ofDigitSet T).val = ∑ j ∈ T, 2 ^ j.val :=
  rfl

@[simp]
theorem ofDigitSet_digitSet (a : Fin 16) : ofDigitSet (digitSet a) = a := by
  revert a
  decide +kernel

@[simp]
theorem digitSet_ofDigitSet (T : Finset (Fin 4)) : digitSet (ofDigitSet T) = T := by
  revert T
  decide +kernel

def digitSetEquiv : Fin 16 ≃ Finset (Fin 4) where
  toFun := digitSet
  invFun := ofDigitSet
  left_inv := ofDigitSet_digitSet
  right_inv := digitSet_ofDigitSet

@[simp]
theorem coe_digitSetEquiv : ⇑digitSetEquiv = digitSet :=
  rfl

@[simp]
theorem digitSetEquiv_symm_apply (T : Finset (Fin 4)) : digitSetEquiv.symm T = ofDigitSet T :=
  rfl

theorem digitSet_bijective : Function.Bijective digitSet :=
  digitSetEquiv.bijective

theorem digitSet_injective : Function.Injective digitSet :=
  digitSet_bijective.injective

@[simp]
theorem digitSet_inj {a b : Fin 16} : digitSet a = digitSet b ↔ a = b :=
  digitSet_injective.eq_iff

theorem val_lt_two_pow_iff (a : Fin 16) (r : ℕ) :
    a.val < 2 ^ r ↔ ∀ j ∈ digitSet a, j.val < r := by
  rcases lt_or_ge r 4 with hr | hr
  · obtain ⟨r, rfl⟩ : ∃ r' : Fin 4, r'.val = r := ⟨⟨r, hr⟩, rfl⟩
    revert a r
    decide +kernel
  · refine ⟨fun _ j _ => lt_of_lt_of_le j.isLt hr, fun _ => ?_⟩
    calc a.val < 2 ^ 4 := a.isLt
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr

section Operations

def digitUnion (a b : Fin 16) : Fin 16 :=
  ⟨a.val ||| b.val, Nat.or_lt_two_pow (n := 4) a.isLt b.isLt⟩

def digitErase (a : Fin 16) (i : Fin 4) : Fin 16 :=
  ⟨a.val &&& (15 ^^^ 2 ^ i.val), lt_of_le_of_lt Nat.and_le_left a.isLt⟩

def translate (a : Fin 16) (i : Fin 4) : Fin 16 :=
  ⟨a.val ^^^ 2 ^ i.val,
    Nat.xor_lt_two_pow (n := 4) a.isLt (Nat.pow_lt_pow_right (by decide) i.isLt)⟩

@[simp]
theorem digitSet_digitUnion (a b : Fin 16) :
    digitSet (digitUnion a b) = digitSet a ∪ digitSet b := by
  revert a b
  decide +kernel

@[simp]
theorem digitSet_digitErase (a : Fin 16) (i : Fin 4) :
    digitSet (digitErase a i) = (digitSet a).erase i := by
  revert a i
  decide +kernel

@[simp]
theorem digitSet_translate (a : Fin 16) (i : Fin 4) :
    digitSet (translate a i) = symmDiff (digitSet a) {i} := by
  revert a i
  decide +kernel

theorem digitUnion_comm (a b : Fin 16) : digitUnion a b = digitUnion b a :=
  digitSet_injective (by rw [digitSet_digitUnion, digitSet_digitUnion, Finset.union_comm])

theorem notMem_digitSet_digitErase (a : Fin 16) (i : Fin 4) : i ∉ digitSet (digitErase a i) := by
  rw [digitSet_digitErase]
  exact Finset.notMem_erase i _

theorem digitErase_of_notMem {a : Fin 16} {i : Fin 4} (h : i ∉ digitSet a) :
    digitErase a i = a :=
  digitSet_injective (by rw [digitSet_digitErase, Finset.erase_eq_of_notMem h])

theorem val_digitErase {a : Fin 16} {i : Fin 4} (h : i ∈ digitSet a) :
    (digitErase a i).val = a.val - 2 ^ i.val := by
  revert h
  revert a i
  decide +kernel

theorem val_translate (a : Fin 16) (i : Fin 4) :
    (translate a i).val = if i ∈ digitSet a then a.val - 2 ^ i.val else a.val + 2 ^ i.val := by
  revert a i
  decide +kernel

@[simp]
theorem translate_translate (a : Fin 16) (i : Fin 4) : translate (translate a i) i = a := by
  revert a i
  decide +kernel

theorem translate_involutive (i : Fin 4) : Function.Involutive fun a => translate a i :=
  fun a => translate_translate a i

theorem translate_bijective (i : Fin 4) : Function.Bijective fun a => translate a i :=
  (translate_involutive i).bijective

theorem translate_digitErase {a : Fin 16} {i : Fin 4} (h : i ∈ digitSet a) :
    translate (digitErase a i) i = a := by
  revert h
  revert a i
  decide +kernel

theorem digitErase_translate {a : Fin 16} {i : Fin 4} (h : i ∉ digitSet a) :
    digitErase (translate a i) i = a := by
  revert h
  revert a i
  decide +kernel

theorem mem_digitSet_translate {a : Fin 16} {i : Fin 4} :
    i ∈ digitSet (translate a i) ↔ i ∉ digitSet a := by
  rw [digitSet_translate, Finset.mem_symmDiff]
  simp

theorem mem_digitSet_translate_of_ne {a : Fin 16} {i j : Fin 4} (h : j ≠ i) :
    j ∈ digitSet (translate a i) ↔ j ∈ digitSet a := by
  rw [digitSet_translate, Finset.mem_symmDiff]
  simp [h]

end Operations

section Order

theorem lt_iff_toColex_lt {a b : Fin 16} :
    a < b ↔ toColex (digitSet a) < toColex (digitSet b) := by
  revert a b
  decide +kernel

theorem lt_of_digitSet_ssubset {a b : Fin 16} (h : digitSet a ⊂ digitSet b) : a < b := by
  revert h
  revert a b
  decide +kernel

theorem digitErase_lt_digitErase_iff {a b : Fin 16} {i : Fin 4} (ha : i ∈ digitSet a)
    (hb : i ∈ digitSet b) : digitErase a i < digitErase b i ↔ a < b := by
  revert ha hb
  revert a b i
  decide +kernel

theorem val_digitUnion_le (a b : Fin 16) : (digitUnion a b).val ≤ a.val + b.val := by
  revert a b
  decide +kernel

theorem val_digitUnion_eq_add_iff {a b : Fin 16} :
    (digitUnion a b).val = a.val + b.val ↔ Disjoint (digitSet a) (digitSet b) := by
  revert a b
  decide +kernel

theorem val_digitUnion_of_disjoint {a b : Fin 16} (h : Disjoint (digitSet a) (digitSet b)) :
    (digitUnion a b).val = a.val + b.val :=
  val_digitUnion_eq_add_iff.mpr h

theorem lt_translate_of_digitErase_lt {a c : Fin 16} {i : Fin 4} (ha : i ∈ digitSet a)
    (hc : i ∉ digitSet c) (h : digitErase a i < c) : a < translate c i := by
  rw [← digitErase_lt_digitErase_iff ha (mem_digitSet_translate.mpr hc),
    digitErase_translate hc]
  exact h

end Order

end Erdos1162.AlgebraicNormalForm
end M368
