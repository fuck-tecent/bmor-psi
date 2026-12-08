import Conjectures.Erdos.P1162.P01
import Conjectures.Erdos.P1162.P02
import Conjectures.Erdos.P1162.P03
import Conjectures.Erdos.P1162.P04
import Conjectures.Erdos.P1162.P05
import Conjectures.Erdos.P1162.P06
import Conjectures.Erdos.P1162.P07
import Conjectures.Erdos.P1162.P08
import Conjectures.Erdos.P1162.P09
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Pi
import Mathlib.RepresentationTheory.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from plasma-ai/erdos-1162 (Apache-2.0 License).
-/

section M477
namespace Erdos1162

open Subgroup
open scoped commutatorElement

variable {G Q : Type*} [Group G] [Group Q]

theorem ncard_le_card_centralizer_pow_of_eqOn [Finite Q] {s : Set (G →* Q)} {N : Subgroup G}
    [N.Normal] {F : Subgroup Q} (hF : ∀ f ∈ s, N.map f = F)
    (hN : ∀ f ∈ s, ∀ f' ∈ s, ∀ x ∈ N, f x = f' x) {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    s.ncard ≤ Nat.card (centralizer (F : Set Q)) ^ S.card := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨f₁, hf₁⟩
  · simp

  have hmem : ∀ f ∈ s, ∀ g : G, (f₁ g)⁻¹ * f g ∈ centralizer (F : Set Q) := by
    intro f hf g
    rw [mem_centralizer_iff]
    intro y hy
    rw [SetLike.mem_coe, ← hF f₁ hf₁] at hy
    obtain ⟨n, hn, rfl⟩ := hy
    have hconj := hN f hf f₁ hf₁ _ (Normal.conj_mem n hn g)
    simp only [map_mul, map_inv] at hconj
    rw [hN f hf f₁ hf₁ n hn] at hconj
    calc f₁ n * ((f₁ g)⁻¹ * f g) = (f₁ g)⁻¹ * (f₁ g * f₁ n * (f₁ g)⁻¹) * f g := by group
      _ = (f₁ g)⁻¹ * (f g * f₁ n * (f g)⁻¹) * f g := by rw [hconj]
      _ = (f₁ g)⁻¹ * f g * f₁ n := by group
  calc s.ncard ≤ (Set.univ : Set (S → centralizer (F : Set Q))).ncard := by
        refine Set.ncard_le_ncard_of_injOn
          (fun f x => if hf : f ∈ s then ⟨(f₁ x)⁻¹ * f x, hmem f hf x⟩ else 1)
          (fun _ _ => Set.mem_univ _) ?_ (Set.toFinite _)
        intro f hf f' hf' hff'
        refine MonoidHom.eq_of_eqOn_dense hS fun x hx => ?_
        have hx' := congrArg Subtype.val (congrFun hff' ⟨x, hx⟩)
        simpa [hf, hf'] using hx'
    _ = Nat.card (centralizer (F : Set Q)) ^ S.card := by
        rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_finsetCard]

theorem ncard_le_pow_relIndex_mul_of_le_ker [Finite G] [Finite Q] {s : Set (G →* Q)}
    {H K : Subgroup G} (hH : ∀ f ∈ s, H ≤ f.ker) {n : ℕ}
    (hn : ∀ s' ⊆ s, (∀ f ∈ s', ∀ f' ∈ s', ∀ x ∈ K, f x = f' x) → s'.ncard ≤ n) :
    s.ncard ≤ Nat.card Q ^ H.relIndex K * n := by
  have : Finite (G →* Q) := FunLike.finite (G →* Q)
  calc s.ncard ≤ (Set.univ : Set (K ⧸ H.subgroupOf K → Q)).ncard * n := by
        refine ncard_le_ncard_mul_of_mapsTo (fun f q => f (q.out : K)) (Set.toFinite _)
          (Set.toFinite _) (Set.mapsTo_univ _ _) fun c _ => hn _ Set.inter_subset_left ?_

        rintro f ⟨hf, hfc⟩ f' ⟨hf', hf'c⟩ x hx
        have key : ∀ f'' ∈ s,
            f'' x = f'' ((QuotientGroup.mk ⟨x, hx⟩ : K ⧸ H.subgroupOf K).out : K) := by
          intro f'' hf''
          obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf K) ⟨x, hx⟩
          rw [hh, Subgroup.coe_mul, map_mul,
            MonoidHom.mem_ker.mp (hH f'' hf'' (mem_subgroupOf.mp h.2)), mul_one]
        rw [key f hf, key f' hf']
        exact congrFun ((Set.mem_singleton_iff.mp hfc).trans (Set.mem_singleton_iff.mp hf'c).symm)
          (QuotientGroup.mk ⟨x, hx⟩)
    _ = Nat.card Q ^ H.relIndex K * n := by rw [Set.ncard_univ, Nat.card_fun]; rfl

theorem ncard_surjective_eqOn_le [Finite G] [Finite Q] (hG : IsPGroup 2 G) (hQ : IsPGroup 2 Q)
    {P : Type*} [Group P] [Finite P] (π : G →* P) (F : Subgroup Q) [F.Normal] {d X : ℕ}
    (hd : ∀ U : Subgroup G, U.Normal → U ≤ commutator G ⊓ π.ker → normalGenerationNumber U ≤ d)
    {V : Subgroup G} {f₀ : G →* Q} (hV : V.map f₀ = ⊤)
    (hX : Nat.card ((normalClosure ((V ⊓ F.comap f₀ : Subgroup G) : Set G)).map π) ≤ X)
    {s : Set (G →* Q)} (hs : ∀ f ∈ s, Function.Surjective f ∧ ∀ x ∈ V, f x = f₀ x) :
    s.ncard ≤ Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d *
      Nat.card Q ^ (X * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) *
      Nat.card (centralizer (F : Set Q)) ^ Group.rank G := by
  have : Finite (G →* Q) := FunLike.finite (G →* Q)

  obtain ⟨T, hT⟩ : ∃ T : Subgroup G, T = V ⊓ F.comap f₀ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Subgroup G, N = normalClosure (T : Set G) := ⟨_, rfl⟩
  have hNn : N.Normal := by rw [hN]; infer_instance
  obtain ⟨K, hK⟩ : ∃ K : Subgroup G, K = ⁅N, ⊤⁆ := ⟨_, rfl⟩
  have hKn : K.Normal := by rw [hK]; infer_instance
  obtain ⟨E, hE⟩ : ∃ E : Subgroup G, E = K ⊓ π.ker := ⟨_, rfl⟩
  have hEn : E.Normal := by rw [hE]; infer_instance
  rw [← hT, ← hN] at hX
  have hKN : K ≤ N := hK ▸ commutator_le_left N ⊤
  have hEK : E ≤ K := hE ▸ inf_le_left
  have hEle : E ≤ commutator G ⊓ π.ker := by
    rw [hE, hK, commutator_def]
    exact inf_le_inf_right _ (commutator_mono le_top le_rfl)

  have hNF : ∀ f ∈ s, N.map f = F := by
    intro f hf
    have hTF : f '' (T : Set G) = F := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hT] at hx
        rw [(hs f hf).2 x (mem_inf.mp hx).1]
        exact (mem_inf.mp hx).2
      · intro hy
        obtain ⟨x, hxV, rfl⟩ : y ∈ V.map f₀ := hV ▸ mem_top y
        refine ⟨x, ?_, (hs f hf).2 x hxV⟩
        rw [hT]
        exact mem_inf.mpr ⟨hxV, hy⟩
    rw [hN, map_normalClosure _ _ (hs f hf).1, hTF, normalClosure_eq_self]
  have hKF : ∀ f ∈ s, K.map f = ⁅F, ⊤⁆ := by
    intro f hf
    rw [hK, map_commutator, hNF f hf, map_top_of_surjective _ (hs f hf).1]

  have hNTK : N ≤ T ⊔ K := by
    rw [hN]
    refine (closure_le _).mpr ?_
    intro x hx
    obtain ⟨t, ht, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨c, rfl⟩ := isConj_iff.mp hc
    have hct : c * t * c⁻¹ = ⁅c, t⁆ * t := by rw [commutatorElement_def]; group
    rw [hct]
    refine mul_mem (mem_sup_right ?_) (mem_sup_left ht)
    rw [hK, commutator_comm]
    exact commutator_mem_commutator (mem_top c) (by rw [hN]; exact subset_normalClosure ht)

  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup ⁅F, ⊤⁆)

  have hEγ : ∀ f ∈ s, (E ⊓ f.ker).relIndex E ≤ 2 ^ a := by
    intro f hf
    rw [inf_relIndex_left, relIndex_ker, ← ha, ← hKF f hf]
    exact card_le_of_le (map_mono hEK)

  have hEK' : E.relIndex K ≤ X := by
    rw [hE, inf_relIndex_left, relIndex_ker]
    exact (card_le_of_le (map_mono hKN)).trans hX

  calc s.ncard ≤ {H : Subgroup G | H.Normal ∧ H ≤ E ∧ H.relIndex E ≤ 2 ^ a}.ncard *
        (Nat.card Q ^ (X * 2 ^ a) * Nat.card (centralizer (F : Set Q)) ^ Group.rank G) := by
        refine ncard_le_ncard_mul_of_mapsTo (fun f => E ⊓ f.ker) (Set.toFinite _)
          (Set.toFinite _) (fun f hf => by exact ⟨inferInstance, inf_le_left, hEγ f hf⟩) ?_
        rintro H ⟨-, hHE, hHa⟩

        have hHK : H.relIndex K ≤ X * 2 ^ a := by
          rw [← relIndex_mul_relIndex H E K hHE hEK, mul_comm X]
          exact Nat.mul_le_mul hHa hEK'
        calc _ ≤ Nat.card Q ^ H.relIndex K * Nat.card (centralizer (F : Set Q)) ^ Group.rank G := by
              refine ncard_le_pow_relIndex_mul_of_le_ker ?_ ?_
              · rintro f ⟨-, hfH⟩
                rw [← Set.mem_singleton_iff.mp hfH]
                exact inf_le_right
              · intro s' hs' hs'K
                obtain ⟨S, hScard, hS⟩ := Group.rank_spec G
                rw [← hScard]
                refine ncard_le_card_centralizer_pow_of_eqOn (fun f hf => hNF f (hs' hf).1) ?_ hS
                intro f hf f' hf' x hx

                have hTe : T ≤ f.eqLocus f' := by
                  intro y hy
                  rw [hT] at hy
                  exact ((hs f (hs' hf).1).2 y (mem_inf.mp hy).1).trans
                    ((hs f' (hs' hf').1).2 y (mem_inf.mp hy).1).symm
                exact sup_le hTe (fun y hy => hs'K f hf f' hf' y hy) (hNTK hx)
          _ ≤ Nat.card Q ^ (X * 2 ^ a) * Nat.card (centralizer (F : Set Q)) ^ Group.rank G :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.card_pos hHK)
    _ ≤ 2 ^ (a * d) *
          (Nat.card Q ^ (X * 2 ^ a) * Nat.card (centralizer (F : Set Q)) ^ Group.rank G) :=
        Nat.mul_le_mul_right _ (ncard_normal_relIndex_le_two_pow_le hG E
          (fun L hL hLE => hd L hL (hLE.trans hEle)) a)
    _ = Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d * Nat.card Q ^ (X * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) *
          Nat.card (centralizer (F : Set Q)) ^ Group.rank G := by
        rw [ha, ← pow_mul, mul_assoc]

theorem card_surjective_le_mul_card_centralizer_pow [Finite G] [Finite Q] (hG : IsPGroup 2 G)
    (hQ : IsPGroup 2 Q) {I : Type*} [Finite I] {P : I → Type*} [∀ i, Group (P i)]
    [∀ i, Finite (P i)] (π : G →* ((i : I) → P i)) (hπ : Function.Surjective π)
    (F : Subgroup Q) [F.Normal] {M d : ℕ} (hM : 1 ≤ M) (hPM : ∀ i, Nat.card (P i) ≤ M)
    (hd : ∀ U : Subgroup G, U.Normal → U ≤ commutator G ⊓ π.ker → normalGenerationNumber U ≤ d) :
    Nat.card {f : G →* Q // Function.Surjective f} ≤
      (Nat.log 2 (Nat.card G) + 1) ^ Nat.log 2 (Nat.card Q) *
        Nat.card Q ^ Nat.log 2 (Nat.card Q) * Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d *
        Nat.card Q ^ ((M ^ Nat.log 2 (Nat.card Q) * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) ^
          Nat.card F) *
        Nat.card (centralizer (F : Set Q)) ^ Group.rank G := by
  classical
  have : Finite (G →* Q) := FunLike.finite (G →* Q)
  have := Fintype.ofFinite I
  obtain ⟨S, hScard, hS, hS1⟩ := exists_finset_closure_eq_top_subsingleton_coordinates π hπ

  let g : Option S → G := fun o => o.elim 1 (↑)
  have hg : Subgroup.closure (Set.range g) = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact Subgroup.closure_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩

  let κ : (G →* Q) → (Fin (Nat.log 2 (Nat.card Q)) → Option S) ×
      (Fin (Nat.log 2 (Nat.card Q)) → Q) := fun f =>
    (Classical.epsilon fun u => Subgroup.closure (Set.range (f ∘ g ∘ u)) = ⊤,
      f ∘ g ∘ Classical.epsilon fun u => Subgroup.closure (Set.range (f ∘ g ∘ u)) = ⊤)
  have hκ : ∀ f : G →* Q, Function.Surjective f →
      Subgroup.closure (Set.range (f ∘ g ∘ (κ f).1)) = ⊤ := by
    intro f hf
    refine Classical.epsilon_spec (p := fun u => Subgroup.closure (Set.range (f ∘ g ∘ u)) = ⊤) ?_
    refine exists_fin_log_closure_range_comp_eq_top (f ∘ g) ?_
    rw [Set.range_comp, ← MonoidHom.map_closure, hg, map_top_of_surjective f hf]
  rw [show Nat.card {f : G →* Q // Function.Surjective f} =
    {f : G →* Q | Function.Surjective f}.ncard from Nat.card_coe_set_eq {f : G →* Q | Function.Surjective f}]
  calc {f : G →* Q | Function.Surjective f}.ncard
      ≤ (Set.univ : Set ((Fin (Nat.log 2 (Nat.card Q)) → Option S) ×
          (Fin (Nat.log 2 (Nat.card Q)) → Q))).ncard *
        (Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d *
          Nat.card Q ^ (M ^ Nat.log 2 (Nat.card Q) * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) *
          Nat.card (centralizer (F : Set Q)) ^ Group.rank G) := by
        refine ncard_le_ncard_mul_of_mapsTo κ (Set.toFinite _) (Set.toFinite _)
          (Set.mapsTo_univ _ _) ?_
        rintro ⟨u, w⟩ -
        rcases ({f : G →* Q | Function.Surjective f} ∩ κ ⁻¹' {(u, w)}).eq_empty_or_nonempty with
          h | ⟨f₀, hf₀, hf₀c⟩
        · rw [h, Set.ncard_empty]
          exact Nat.zero_le _
        have hu₀ : (κ f₀).1 = u := congrArg Prod.fst (Set.mem_singleton_iff.mp hf₀c)
        refine ncard_surjective_eqOn_le hG hQ π F hd (V := Subgroup.closure (Set.range (g ∘ u)))
          (f₀ := f₀) ?_ ?_ ?_
        · rw [MonoidHom.map_closure, ← Set.range_comp, ← hu₀]
          exact hκ f₀ hf₀
        · 
          let J : Finset I := Finset.univ.biUnion fun j => {i | π (g (u j)) i ≠ 1}.toFinset
          have hJ : J.card ≤ Nat.log 2 (Nat.card Q) := by
            refine Finset.card_biUnion_le.trans ?_
            calc ∑ j, {i | π (g (u j)) i ≠ 1}.toFinset.card
                ≤ ∑ _j : Fin (Nat.log 2 (Nat.card Q)), 1 := by
                  refine Finset.sum_le_sum fun j _ => Finset.card_le_one.mpr ?_
                  intro i hi i' hi'
                  rw [Set.mem_toFinset] at hi hi'
                  rcases hu : u j with _ | ⟨x, hx⟩
                  · simp [g, hu] at hi
                  · simp only [g, hu, Option.elim_some] at hi hi'
                    exact hS1 x hx hi hi'
              _ = Nat.log 2 (Nat.card Q) := by simp

          let R : ((i : I) → P i) →* ((i : {i // i ∉ J}) → P i) :=
            MonoidHom.pi fun i => Pi.evalMonoidHom P i.1
          have hgen : ∀ j, π (g (u j)) ∈ R.ker := by
            intro j
            rw [MonoidHom.mem_ker]
            funext ⟨i, hi⟩
            by_contra h
            exact hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simpa [R] using h⟩)
          have hVR : Subgroup.closure (Set.range (g ∘ u)) ≤ R.ker.comap π := by
            refine (closure_le _).mpr ?_
            rintro _ ⟨j, rfl⟩
            exact hgen j
          have hNR : (normalClosure ((Subgroup.closure (Set.range (g ∘ u)) ⊓ F.comap f₀ :
              Subgroup G) : Set G)).map π ≤ R.ker := by
            refine (map_normalClosure_le _ _).trans (normalClosure_le_normal ?_)
            rintro _ ⟨x, hx, rfl⟩
            exact hVR (mem_inf.mp hx).1
          calc _ ≤ Nat.card ((i : J) → P i) := by
                refine Nat.card_le_card_of_injective
                  (fun y (i : J) => (y : (i : I) → P i) i) ?_
                intro y y' hyy'
                refine Subtype.ext (funext fun i => ?_)
                by_cases hi : i ∈ J
                · exact congrFun hyy' ⟨i, hi⟩
                · have h1 := congrFun (MonoidHom.mem_ker.mp (hNR y.2)) ⟨i, hi⟩
                  have h2 := congrFun (MonoidHom.mem_ker.mp (hNR y'.2)) ⟨i, hi⟩
                  simp only [R, MonoidHom.pi_apply, Pi.evalMonoidHom_apply, Pi.one_apply] at h1 h2
                  rw [h1, h2]
            _ = ∏ i : J, Nat.card (P i) := Nat.card_pi
            _ ≤ M ^ J.card := by
                simpa using Finset.prod_le_pow_card Finset.univ (fun i : J => Nat.card (P i)) M
                  fun i _ => hPM i
            _ ≤ M ^ Nat.log 2 (Nat.card Q) := Nat.pow_le_pow_right hM hJ
        · rintro f ⟨hf, hfc⟩
          refine ⟨hf, fun x hx => ?_⟩
          have hfc' := Set.mem_singleton_iff.mp hfc
          have hu : (κ f).1 = u := congrArg Prod.fst hfc'
          have hfw : f ∘ g ∘ u = w := by
            rw [← hu]
            exact congrArg Prod.snd hfc'
          have hf₀w : f₀ ∘ g ∘ u = w := by
            rw [← hu₀]
            exact congrArg Prod.snd (Set.mem_singleton_iff.mp hf₀c)
          refine MonoidHom.eqOn_closure (fun y hy => ?_) hx
          obtain ⟨j, rfl⟩ := hy
          exact (congrFun hfw j).trans (congrFun hf₀w j).symm
    _ ≤ (Nat.log 2 (Nat.card G) + 1) ^ Nat.log 2 (Nat.card Q) *
          Nat.card Q ^ Nat.log 2 (Nat.card Q) *
          (Nat.card (⁅F, ⊤⁆ : Subgroup Q) ^ d *
            Nat.card Q ^ ((M ^ Nat.log 2 (Nat.card Q) * Nat.card (⁅F, ⊤⁆ : Subgroup Q)) ^
              Nat.card F) *
            Nat.card (centralizer (F : Set Q)) ^ Group.rank G) := by
        rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_fun, Finite.card_option,
          Nat.card_eq_finsetCard, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
        gcongr
        · exact Nat.card_pos
        · exact Nat.le_self_pow Nat.card_pos.ne' _
    _ = _ := by ring

end Erdos1162
end M477

section M483
namespace Erdos1162

open Subgroup

theorem normalGenerationNumber_le_logb_card {G : Type*} [Group G] [Finite G] (N : Subgroup G) :
    (normalGenerationNumber N : ℝ) ≤ Real.logb 2 (Nat.card N) := by
  have hlog : 0 ≤ Real.logb 2 (Nat.card N) :=
    Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Nat.card_pos)
  by_cases hN : N.Normal
  · classical

    obtain ⟨S, hS, hgen⟩ := Group.rank_spec N
    let T : Finset G := S.map ⟨N.subtype, N.subtype_injective⟩
    have hT : Subgroup.closure (T : Set G) = N := by
      rw [Finset.coe_map]
      change Subgroup.closure (N.subtype '' (S : Set N)) = N
      rw [← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map, N.range_subtype]
    have hTN : normalClosure (T : Set G) = N := by
      apply le_antisymm
      · exact normalClosure_le_normal fun x hx => hT ▸ subset_closure hx
      · exact hT ▸ closure_le_normalClosure
    have hd : normalGenerationNumber N ≤ Group.rank N :=
      (normalGenerationNumber_le_card hTN).trans_eq ((Finset.card_map _).trans hS)
    exact (Nat.cast_le.mpr hd).trans (rank_le_logb_card N)
  · 
    have hd : normalGenerationNumber N = 0 := by
      refine Nat.sInf_eq_zero.mpr (Or.inr (Set.eq_empty_of_forall_notMem ?_))
      rintro n ⟨f, hf⟩
      exact hN (hf ▸ normalClosure_normal)
    rw [hd, Nat.cast_zero]
    exact hlog

theorem sum_logb_card_mul_normalGenerationNumber_le {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Group (V i)] [∀ i, Finite (V i)] (D : ∀ i, Subgroup (V i)) {B : ℝ}
    (hB : ∀ i, Real.logb 2 (Nat.card (V i)) ≤ B) :
    ∑ i, Real.logb 2 (Nat.card (D i)) * normalGenerationNumber (D i) ≤
      Fintype.card ι * B ^ 2 := by

  have hterm : ∀ i ∈ Finset.univ,
      Real.logb 2 (Nat.card (D i)) * normalGenerationNumber (D i) ≤ B ^ 2 := by
    intro i _
    have hDB : Real.logb 2 (Nat.card (D i)) ≤ B :=
      (Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr Nat.card_pos)
        (Nat.cast_le.mpr (card_le_card_group (D i)))).trans (hB i)
    have hB0 : 0 ≤ B :=
      (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr Nat.card_pos)).trans hDB
    rw [sq]
    exact mul_le_mul hDB ((normalGenerationNumber_le_logb_card (D i)).trans hDB)
      (Nat.cast_nonneg _) hB0

  have hsum := Finset.sum_le_card_nsmul Finset.univ _ (B ^ 2) hterm
  rwa [Finset.card_univ, nsmul_eq_mul] at hsum

end Erdos1162
end M483

section M484
namespace Erdos1162

open Subgroup

variable {κ ι : Type*} (V : ι → Type*) [∀ i, Group (V i)]

def reordering (e : κ ≃ ι) : (∀ i, V i) ≃* ∀ k, V (e k) where
  toEquiv := (Equiv.piCongrLeft V e).symm
  map_mul' _ _ := rfl

@[simp]
theorem reordering_apply (e : κ ≃ ι) (x : ∀ i, V i) (k : κ) : reordering V e x k = x (e k) :=
  rfl

variable {V}

def reorderedCopy (e : κ ≃ ι) (K : Subgroup (∀ i, V i)) : Subgroup (∀ k, V (e k)) :=
  K.map (reordering V e : (∀ i, V i) →* ∀ k, V (e k))

theorem mem_reorderedCopy {e : κ ≃ ι} {K : Subgroup (∀ i, V i)} {y : ∀ k, V (e k)} :
    y ∈ reorderedCopy e K ↔ ∃ x ∈ K, ∀ k, x (e k) = y k := by
  simp only [reorderedCopy, mem_map, MonoidHom.coe_ofClass, funext_iff, reordering_apply]

theorem reordering_mem_reorderedCopy {e : κ ≃ ι} {K : Subgroup (∀ i, V i)} {x : ∀ i, V i}
    (hx : x ∈ K) : reordering V e x ∈ reorderedCopy e K :=
  mem_map_of_mem _ hx

def reorderedCopyEquiv (e : κ ≃ ι) (K : Subgroup (∀ i, V i)) : K ≃* reorderedCopy e K :=
  (reordering V e).subgroupMap K

@[simp]
theorem reorderedCopyEquiv_apply (e : κ ≃ ι) (K : Subgroup (∀ i, V i)) (h : K) (k : κ) :
    (reorderedCopyEquiv e K h : ∀ k, V (e k)) k = (h : ∀ i, V i) (e k) :=
  rfl

theorem reorderedCopy_injective (e : κ ≃ ι) :
    Function.Injective (reorderedCopy (V := V) e) :=
  map_injective (reordering V e).injective

theorem isSubdirect_reorderedCopy {K : Subgroup (∀ i, V i)} (hK : IsSubdirect K) (e : κ ≃ ι) :
    IsSubdirect (reorderedCopy e K) := by
  intro k x
  obtain ⟨h, hh⟩ := hK (e k) x
  exact ⟨reorderedCopyEquiv e K h, hh⟩

theorem isNilpotent_reorderedCopy {K : Subgroup (∀ i, V i)} (hK : Group.IsNilpotent K)
    (e : κ ≃ ι) : Group.IsNilpotent (reorderedCopy e K) :=
  Group.nilpotent_of_mulEquiv (reorderedCopyEquiv e K)

theorem imageOver_reorderedCopy (e : κ ≃ ι) (K : Subgroup (∀ i, V i)) (k : κ) (U : Set ι) :
    imageOver (reorderedCopy e K) k (e ⁻¹' U) = imageOver K (e k) U := by
  ext x
  simp only [mem_imageOver]
  constructor
  · rintro ⟨y, hy, rfl, hU⟩
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hy
    refine ⟨z, hz, rfl, fun i hi => ?_⟩
    have h := hU (e.symm i) (by simpa using hi)
    rw [MonoidHom.coe_ofClass, reordering_apply, Equiv.apply_symm_apply] at h
    exact h
  · rintro ⟨z, hz, rfl, hU⟩
    exact ⟨reordering V e z, reordering_mem_reorderedCopy hz, rfl, fun j hj => hU (e j) hj⟩

theorem tableauEntry_reorderedCopy {t : ℕ} {V : Fin t → Type*} [∀ i, Group (V i)]
    (σ : Equiv.Perm (Fin t)) (K : Subgroup (∀ i, V i)) (k j : Fin t) :
    tableauEntry (reorderedCopy σ K) k j = imageOver K (σ j) (σ '' {i | (i : ℕ) < k + 1}) := by
  rw [tableauEntry_eq_imageOver, ← imageOver_reorderedCopy σ K j, Equiv.preimage_image]

end Erdos1162
end M484

section M513
open scoped BigOperators

namespace Erdos1162

variable {G H L : Type*} [Group G] [Group H] [Group L]

noncomputable def epiDescendEquiv (p : G →* H) (hp : Function.Surjective p) :
    {q : G →* L // Function.Surjective q ∧ p.ker ≤ q.ker} ≃
      {q : H →* L // Function.Surjective q} := by
  let precompose (q : {q : H →* L // Function.Surjective q}) :
      {q : G →* L // Function.Surjective q ∧ p.ker ≤ q.ker} :=
    ⟨q.val.comp p,q.property.comp hp,fun g hg => by
      rw [MonoidHom.mem_ker] at hg ⊢
      change q.val (p g) = 1
      simp [hg]⟩
  refine (Equiv.ofBijective precompose ⟨?_,?_⟩).symm
  · intro q q' h
    apply Subtype.ext
    ext y
    obtain ⟨x,rfl⟩ := hp y
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  · intro q
    let e := QuotientGroup.quotientKerEquivOfSurjective p hp
    let f := (QuotientGroup.lift p.ker q.val q.property.2).comp e.symm.toMonoidHom
    have hf (g : G) : f (p g) = q.val g := by
      have h : e (QuotientGroup.mk' p.ker g) = p g := rfl
      change (QuotientGroup.lift p.ker q.val q.property.2) (e.symm (p g)) = q.val g
      rw [← h,MulEquiv.symm_apply_apply]
      rfl
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨g,rfl⟩ := q.property.1 y
      exact ⟨p g,hf g⟩
    exact ⟨⟨f,hs⟩,Subtype.ext (MonoidHom.ext hf)⟩

def suffixImageHom (P : G →* H) (J : Subgroup G) : J →* J.map P :=
  (P.comp J.subtype).codRestrict (J.map P) fun j => ⟨j.val,j.property,rfl⟩

theorem suffixImageHom_surjective (P : G →* H) (J : Subgroup G) :
    Function.Surjective (suffixImageHom P J) := by
  rintro ⟨_,g,hg,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

def containsSuffixKernel (P : G →* H) (S : Subgroup (G × L)) : Prop :=
  ∀ j : S.map (MonoidHom.fst G L), P j.val = 1 → (j.val,1) ∈ S

noncomputable def fixedNormalWordImageEquiv (suffixes : Set (Subgroup G))
    (P : G →* H) (N : Subgroup L) [N.Normal] :
    {S : FixedNormalWordStep suffixes N // containsSuffixKernel P S.val} ≃
      Σ J : suffixes, {f : J.val.map P →* L ⧸ N // Function.Surjective f} := by
  let e := fixedNormalWordStepEquiv suffixes N
  let good (q : Σ J : suffixes, {f : J.val →* L ⧸ N // Function.Surjective f}) : Prop :=
    (suffixImageHom P q.1.val).ker ≤ q.2.val.ker
  have hg (q : Σ J : suffixes, {f : J.val →* L ⧸ N // Function.Surjective f}) :
      good q ↔ containsSuffixKernel P (e.symm q).val := by
    rw [fixedNormalWordStepEquiv_symm_val suffixes N q]
    obtain ⟨J,q⟩ := q
    let S := quotientFibre N q.val q.property
    change (suffixImageHom P J.val).ker ≤ q.val.ker ↔ containsSuffixKernel P S.val
    have hlift (j : J.val) : (j.val,1) ∈ S.val ↔ q.val j = 1 := by
      rw [mem_quotientFibre,map_one]
    have hk (j : J.val) : j ∈ (suffixImageHom P J.val).ker ↔ P j.val = 1 := by
      rw [MonoidHom.mem_ker]
      exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    constructor
    · intro h j hj
      let x : J.val := ⟨j.val,S.property.1.le j.property⟩
      exact (hlift x).mpr (MonoidHom.mem_ker.mp (h ((hk x).mpr hj)))
    · intro h j hj
      let x : S.val.map (MonoidHom.fst G L) := ⟨j.val,S.property.1.ge j.property⟩
      exact MonoidHom.mem_ker.mpr ((hlift j).mp (h x ((hk j).mp hj)))
  refine (e.symm.subtypeEquiv hg).symm.trans ?_
  let split : {q // good q} ≃ Σ J : suffixes,
      {q : {f : J.val →* L ⧸ N // Function.Surjective f} //
        (suffixImageHom P J.val).ker ≤ q.val.ker} :=
    ⟨fun q => ⟨q.val.1,⟨q.val.2,q.property⟩⟩,
      fun q => ⟨⟨q.1,q.2.val⟩,q.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  refine split.trans (Equiv.sigmaCongrRight fun J => ?_)
  let r := suffixImageHom P J.val
  let transport : {f : {f : J.val →* L ⧸ N // Function.Surjective f} // r.ker ≤ f.val.ker} ≃
      {f : J.val →* L ⧸ N // Function.Surjective f ∧ r.ker ≤ f.ker} :=
    ⟨fun f => ⟨f.val.val,f.val.property,f.property⟩,
      fun f => ⟨⟨f.val,f.property.1⟩,f.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact transport.trans (epiDescendEquiv r (suffixImageHom_surjective P J.val))

def coordinateQuotientHom {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (N : ∀ i, {K : Subgroup (A i) // K.Normal}) :
    let : ∀ i, (N i).val.Normal := fun i => (N i).property
    (∀ i, A i) →* (∀ i, A i ⧸ (N i).val) := by
  let : ∀ i, (N i).val.Normal := fun i => (N i).property
  exact
    { toFun := fun x i => QuotientGroup.mk' (N i).val (x i)
      map_one' := funext fun i => map_one (QuotientGroup.mk' (N i).val)
      map_mul' := fun x y => funext fun i => map_mul (QuotientGroup.mk' (N i).val) (x i) (y i) }

@[simp] theorem coordinateQuotientHom_apply {ι : Type*} {A : ι → Type*} [∀ i, Group (A i)]
    (N : ∀ i, {K : Subgroup (A i) // K.Normal}) :
    let : ∀ i, (N i).val.Normal := fun i => (N i).property
    ∀ (x : ∀ i, A i) i, coordinateQuotientHom N x i = QuotientGroup.mk' (N i).val (x i) := by
  let : ∀ i, (N i).val.Normal := fun i => (N i).property
  change ∀ (x : ∀ i, A i) i, coordinateQuotientHom N x i = QuotientGroup.mk' (N i).val (x i)
  intro x i
  unfold coordinateQuotientHom
  rfl

theorem containsSuffixKernel_of_coordinate {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Group (A i)] (N : ∀ i, {K : Subgroup (A i) // K.Normal})
    (S : Subgroup ((∀ i, A i) × L))
    (hN : ∀ i (x : A i), x ∈ (N i).val → (Pi.mulSingle i x,1) ∈ S) :
    let : ∀ i, (N i).val.Normal := fun i => (N i).property
    containsSuffixKernel (coordinateQuotientHom N) S := by
  let : ∀ i, (N i).val.Normal := fun i => (N i).property
  change containsSuffixKernel (coordinateQuotientHom N) S
  intro j hj
  let f : (∀ i, A i) →* ((∀ i, A i) × L) := (MonoidHom.id _).prod 1
  change j.val ∈ S.comap f
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  change (Pi.mulSingle i (j.val i),1) ∈ S
  apply hN
  have h := congrFun hj i
  exact (QuotientGroup.eq_one_iff (j.val i)).mp h

end Erdos1162
end M513

section M585
namespace Erdos1162

variable {G : Type*} [Group G] [Group.IsSolvable G]

theorem IsMinimalNormal.isMulCommutative {M : Subgroup G} (hM : IsMinimalNormal M) :
    IsMulCommutative M := by
  have := hM.normal
  rw [← Subgroup.commutator_self_eq_bot_iff]
  by_contra h
  have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hM.ne_bot
  exact hlt.ne (hM.eq_of_le inferInstance h hlt.le)

theorem IsMinimalNormal.commutator_eq_bot {M K : Subgroup G} (hM : IsMinimalNormal M)
    (hK : IsMinimalNormal K) : ⁅M, K⁆ = ⊥ := by
  by_cases hMK : M = K
  · subst hMK
    have := hM.isMulCommutative
    exact Subgroup.commutator_self_eq_bot_iff.mpr this
  · have := hM.normal
    have := hK.normal
    refine Subgroup.commutator_eq_bot_of_disjoint (disjoint_iff.mpr ?_)
    by_contra h
    exact hMK ((hM.eq_of_le inferInstance h inf_le_left).symm.trans
      (hK.eq_of_le inferInstance h inf_le_right))

variable (G) in

instance isMulCommutative_socle_of_isSolvable : IsMulCommutative (socle G) := by
  rw [← Subgroup.le_centralizer_iff_isMulCommutative]
  refine socle_le fun M hM => Subgroup.le_centralizer_iff.mp (socle_le fun K hK => ?_)
  exact (Subgroup.commutator_eq_bot_iff_le_centralizer).mp (hK.commutator_eq_bot hM)

variable (G) in

instance isSemisimpleModule_conjugationModule_socle :
    IsSemisimpleModule (MonoidAlgebra ℤ G) (ConjugationModule (socle G)) := by
  rw [ConjugationModule.isSemisimpleModule_iff]
  exact le_antisymm (sSup_le fun _ hE => hE.2) (socle_le fun M hM => le_sSup ⟨hM, hM.le_socle⟩)

theorem sSup_isMinimalNormal_le_of_le_socle (H : Subgroup G) [H.Normal] (hH : H ≤ socle G) :
    sSup {E : Subgroup G | IsMinimalNormal E ∧ E ≤ H} = H :=
  ConjugationModule.sSup_isMinimalNormal_le H hH

end Erdos1162
end M585

section M601
namespace Erdos1162.ParallelCoreQuotient

section Image

variable {A I : Type} [Group A] {F : I → Type} [∀ i, Group (F i)]
  (f : ∀ i, A →* F i) (N : ∀ i, Subgroup (F i)) [∀ i, (N i).Normal]

def quotientMap : A →* ((i : I) → F i ⧸ N i) :=
  MonoidHom.pi fun i => (QuotientGroup.mk' (N i)).comp (f i)

abbrev QuotientImage := (quotientMap f N).range

def quotientProjection : A →* QuotientImage f N := (quotientMap f N).rangeRestrict

theorem quotientProjection_surjective : Function.Surjective (quotientProjection f N) :=
  (quotientMap f N).rangeRestrict_surjective

def quotientCoordinate (i : I) : QuotientImage f N →* F i ⧸ N i :=
  (Pi.evalMonoidHom (fun j => F j ⧸ N j) i).comp (QuotientImage f N).subtype

theorem quotientCoordinate_surjective (hs : ∀ i, Function.Surjective (f i)) (i : I) :
    Function.Surjective (quotientCoordinate f N i) := by
  intro y
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (N i) y
  obtain ⟨a,ha⟩ := hs i b
  exact ⟨quotientProjection f N a,congrArg (QuotientGroup.mk' (N i)) ha⟩

theorem quotientCoordinate_joint_injective :
    Function.Injective (fun a i => quotientCoordinate f N i a) := by
  intro a b h
  apply Subtype.ext
  funext i
  exact congrFun h i

theorem mem_quotientProjection_ker (a : A) :
    a ∈ (quotientProjection f N).ker ↔ ∀ i, f i a ∈ N i := by
  constructor
  · intro ha i
    have h := congrFun (congrArg Subtype.val (MonoidHom.mem_ker.mp ha)) i
    exact (QuotientGroup.eq_one_iff (f i a)).mp h
  · intro ha
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    funext i
    exact (QuotientGroup.eq_one_iff (f i a)).mpr (ha i)

def kernelCoordinate (i : I) : (quotientProjection f N).ker →* N i :=
  ((f i).comp (quotientProjection f N).ker.subtype).codRestrict (N i)
    fun x => (mem_quotientProjection_ker f N x.val).mp x.property i

theorem kernelCoordinate_joint_injective (hf : Function.Injective (fun a i => f i a)) :
    Function.Injective (fun a i => kernelCoordinate f N i a) := by
  intro a b h
  apply Subtype.ext
  apply hf
  funext i
  exact congrArg Subtype.val (congrFun h i)

theorem kernelCoordinate_range_normal (hs : ∀ i, Function.Surjective (f i)) (i : I) :
    (kernelCoordinate f N i).range.Normal := by
  constructor
  rintro _ ⟨x,rfl⟩ c
  obtain ⟨a,ha⟩ := hs i c.val
  let z : (quotientProjection f N).ker :=
    ⟨a*x.val*a⁻¹, (inferInstance : (quotientProjection f N).ker.Normal).conj_mem x.val x.property a⟩
  refine ⟨z,?_⟩
  apply Subtype.ext
  change f i (a*x.val*a⁻¹) = c.val*f i x.val*c.val⁻¹
  rw [map_mul,map_mul,map_inv,ha]

theorem kernel_commutative (hf : Function.Injective (fun a i => f i a))
    (hcomm : ∀ i, IsMulCommutative (N i)) : IsMulCommutative (quotientProjection f N).ker := by
  apply IsMulCommutative.of_comm
  intro a b
  apply kernelCoordinate_joint_injective f N hf
  funext i
  let : IsMulCommutative (N i) := hcomm i
  change kernelCoordinate f N i (a*b) = kernelCoordinate f N i (b*a)
  rw [map_mul,map_mul,mul_comm']

theorem kernel_rank_of_simple_coordinates [Finite A] [Fintype I]
    (hs : ∀ i, Function.Surjective (f i)) (hf : Function.Injective (fun a i => f i a))
    (J : I → Type) [∀ i, Fintype (J i)] (S : (i : I) → J i → Type)
    [∀ i j, Group (S i j)] [∀ i j, Finite (S i j)] [∀ i j, IsSimpleGroup (S i j)]
    (hZ : ∀ i j, IsCenterless (S i j))
    (p : ∀ i j, N i →* S i j) (hp : ∀ i j, Function.Surjective (p i j))
    (hi : ∀ i, Function.Injective (fun x j => p i j x))
    (B : ℕ) (hc : ∀ i, Nat.card (J i) ≤ B) (hsize : ∀ i j, Nat.card (S i j) ≤ B) :
    Group.rank (quotientProjection f N).ker ≤
      2*B*(Nat.log 2 (B+1)+2)*(Nat.log 2 (Nat.card I+2)+1) := by
  classical
  let g (j : Σ i, J i) := (p j.1 j.2).comp (kernelCoordinate f N j.1)
  apply subdirect_simple_layer_rank_le (fun j : Σ i, J i => S j.1 j.2)
    (fun j => hZ j.1 j.2) g _ _ B (Nat.card I) _ (fun j => hsize j.1 j.2)
  · intro x y h
    apply kernelCoordinate_joint_injective f N hf
    funext i
    apply hi i
    funext j
    exact congrFun h ⟨i,j⟩
  · intro j
    have hn : (g j).range.Normal := by
      rw [show (g j).range = (kernelCoordinate f N j.1).range.map (p j.1 j.2) from MonoidHom.range_comp _ _]
      exact (kernelCoordinate_range_normal f N hs j.1).map _ (hp j.1 j.2)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (g j).range with h | h
    · exact Or.inr fun x => Subgroup.mem_bot.mp (h ▸ (show g j x ∈ (g j).range from ⟨x,rfl⟩))
    · exact Or.inl (MonoidHom.range_eq_top.mp h)
  · rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by simp [Nat.card_eq_fintype_card,Nat.mul_comm]

end Image
end Erdos1162.ParallelCoreQuotient
end M601

section M620
open MulAction
open Erdos1162.BabaiOrbitals

namespace Erdos1162

variable {G X : Type*} [Group G] [MulAction G X] [IsPreprimitive G X] [Fintype X]

private theorem column_deficit_square (hn : 3 ≤ Fintype.card X)
    (htwo : ¬ IsMultiplyPretransitive G X 2) (z : X) (c : Color G X) :
    Fintype.card X ≤ (Fintype.card X - Nat.card {x : X // color G x z = c})^2 := by
  classical
  refine Quotient.inductionOn c ?_
  rintro ⟨a,b⟩
  change Fintype.card X ≤ (Fintype.card X - Nat.card {x : X // color G x z = color G a b})^2
  by_cases hab : a = b
  · subst b
    have he := Equiv.subtypeEquivRight (fun x : X => color_eq_diag_iff (G := G) a x z)
    rw [Nat.card_congr he,Nat.card_eq_fintype_card,Fintype.card_subtype_eq]
    have h : 2 ≤ Fintype.card X-1 := by omega
    have hh : 2*(Fintype.card X-1) ≤ (Fintype.card X-1)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ h
    exact (by omega : Fintype.card X ≤ 2*(Fintype.card X-1)).trans hh
  let R := orbital G a b
  let ρ := Nat.card {x : X // R x z}
  have hirr (x : X) : ¬ R x x := by
    intro h
    exact hab ((color_eq_diag_iff (G := G) x a b).mp h.symm)
  have hin (x : X) : (Finset.univ.filter fun y => R y x).card = ρ := by
    simpa only [R,ρ,Nat.card_eq_fintype_card,Fintype.card_subtype] using
      indegree_eq (color G a b) x z
  have hout (x : X) : (Finset.univ.filter fun y => R x y).card = ρ := by
    simpa only [R,ρ,Nat.card_eq_fintype_card,Fintype.card_subtype] using
      (indegree_eq_outdegree (color G a b) x).symm.trans (indegree_eq (color G a b) x z)
  have hmiss : ∃ x y, x ≠ y ∧ ¬ R x y := by
    by_contra! h
    apply htwo
    rw [is_two_pretransitive_iff]
    intro x y u v hxy huv
    exact (color_eq_iff (G := G)).mp ((h x y hxy).trans (h u v huv).symm)
  change Fintype.card X ≤ (Fintype.card X-ρ)^2
  refine BabaiSmallDiameter.valency_complement_budget R hirr ρ hin hout
    (orbital_symmetric_or_disjoint a b) hmiss ?_ ?_
  · intro hnotTop
    have hex : ∃ u v, (orbitalGraph G a b hab)ᶜ.Adj u v := by
      by_contra! h
      apply hnotTop
      change orbitalGraph G a b hab = ⊤
      ext u v
      rw [SimpleGraph.top_adj]
      exact ⟨SimpleGraph.Adj.ne, fun hne => by
        by_contra hnadj
        exact h u v ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne,hnadj⟩)⟩
    obtain ⟨u,v,huv⟩ := hex
    exact orbitalGraph_compl_connected hab huv
  · intro u v x y huv hxy
    exact orbitalGraph_move_edges hab huv hxy

private theorem exists_uniform_column_deficit [DecidableEq (Color G X)] (hn : 3 ≤ Fintype.card X)
    (htwo : ¬ IsMultiplyPretransitive G X 2) (a : X) :
    ∃ ρ, (∀ z c, (Finset.univ.filter fun x : X => color G x z = c).card ≤ ρ) ∧
      Fintype.card X ≤ (Fintype.card X-ρ)^2 := by
  classical
  let : Fintype (Color G X) := Fintype.ofFinite _
  let I (c : Color G X) := Nat.card {x : X // color G x a = c}
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ I ⟨color G a a,Finset.mem_univ _⟩
  refine ⟨I c, ?_, column_deficit_square hn htwo a c⟩
  intro z c'
  have hi := (indegree_eq c' z a).le.trans (hc c' (Finset.mem_univ _))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using hi

private theorem orbital_disparity_square [DecidableEq (Color G X)] (hn : 3 ≤ Fintype.card X)
    (htwo : ¬ IsMultiplyPretransitive G X 2) {a b : X} (hab : a ≠ b) :
    Fintype.card X ≤ (4*hammingDist (color G a) (color G b))^2 := by
  classical
  let : Nonempty X := ⟨a⟩
  let R := orbital G a b
  let D := hammingDist (color G a) (color G b)
  let d := Nat.card {y : X // R a y}
  let P := orbitalGraph G a b hab
  let : DecidableRel P.Adj := fun x y => Classical.propDecidable _
  have hP : P.Connected := orbitalGraph_connected hab
  have hEdge ⦃x y : X⦄ (h : P.Adj x y) : hammingDist (color G x) (color G y) = D := by
    rcases h with h | h
    · exact hammingDist_of_color_eq h
    · rw [hammingDist_comm]
      exact hammingDist_of_color_eq h
  have hcross : Fintype.card X-1 ≤ d*D := by
    have hr (g : G) (x y : X) (h : R x y) : R (g • x) (g • y) := by
      simpa only [R,orbital,color_smul] using h
    have hclass (z x y : X) (h : color G x z = color G y z) : ∃ g : G, g • z = z ∧ g • x = y := by
      obtain ⟨g,hx,hz⟩ := (color_eq_iff (G := G)).mp h
      exact ⟨g,hz,hx⟩
    have hconn (x y : X) : Relation.ReflTransGen (fun u v => R u v ∨ R v u) x y :=
      (SimpleGraph.reachable_iff_reflTransGen x y).mp (hP x y)
    have hout (x : X) : Nat.card {y : X // R x y} ≤ d := (outdegree_eq (color G a b) x a).le
    have hdis {x y : X} (h : R x y) : Nat.card {z : X // color G x z ≠ color G y z} ≤ D := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,hammingDist] using (hEdge (Or.inl h)).le
    simpa only [Nat.card_eq_fintype_card] using
      babai_orbital_disagreement_bound R (color G) hr (color_smul (G := G)) hclass hconn d D hout hdis
  have hpos : 0 < D := by
    by_contra! h
    have hD : D = 0 := by omega
    rw [hD,mul_zero] at hcross
    omega
  change Fintype.card X ≤ (4*D)^2
  by_cases hshort : ∀ x y, P.dist x y ≤ 2
  · obtain ⟨ρ,hρ,hsize⟩ := exists_uniform_column_deficit hn htwo a
    have hsmall := BabaiSmallDiameter.card_le_disparity_square_of_small_diameter
      (color G) P hP ρ D hρ hsize (fun _ _ h => (hEdge h).le) hshort
    exact hsmall.trans (Nat.pow_le_pow_left (by omega) 2)
  · push Not at hshort
    obtain ⟨x,y,hfar⟩ := hshort
    have hcol : BabaiRowAdjacency P (color G) :=
      BabaiRowAdjacency.of_two_colours (color G a b) (color G b a)
        (fun u v => or_congr Iff.rfl orbital_reverse_iff)
    have hdegree (u : X) : d ≤ P.degree u := by
      rw [← P.card_neighborFinset_eq_degree]
      apply le_trans _ (Finset.card_le_card (show (Finset.univ.filter (R u)) ⊆ P.neighborFinset u from ?_))
      · simpa only [R,d,Nat.card_eq_fintype_card,Fintype.card_subtype] using
          (outdegree_eq (color G a b) a u).le
      · intro v hv
        exact (P.mem_neighborFinset u v).mpr (Or.inl (Finset.mem_filter.mp hv).2)
    have hh := babai_large_diameter_of_dist P (color G) d D hcol hdegree hEdge
      (hP x y) (by omega : 3 ≤ P.dist x y)
    have h₁ := Nat.mul_le_mul_right D hh
    have h₂ := Nat.mul_le_mul_left 2 hcross
    rw [Nat.mul_sub,mul_one] at h₂
    have hN : 2*Fintype.card X ≤ 3*D*D+2 := by
      rw [Nat.mul_assoc 2 d D] at h₁
      omega
    have hD2 : 1 ≤ D*D := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc
      _ ≤ 2*Fintype.card X := by omega
      _ ≤ 3*D*D+2 := hN
      _ ≤ (4*D)^2 := by nlinarith only [hD2]

theorem babai_card_le_of_uniprimitive [Finite G] [FaithfulSMul G X] (hn : 3 ≤ Fintype.card X)
    (htwo : ¬ IsMultiplyPretransitive G X 2) :
    Nat.card G ≤ (Nat.card X)^(8*(Nat.sqrt (Nat.card X-1)+1)*(Nat.log 2 (Nat.card X)+1)) := by
  classical
  let t := Nat.sqrt (Nat.card X-1)+1
  have ht : Nat.card X ≤ t^2 := by
    have h := Nat.lt_succ_sqrt (Nat.card X-1)
    change Nat.card X-1 < t*t at h
    have hpos : 1 ≤ Nat.card X := by rw [Nat.card_eq_fintype_card]; omega
    rw [pow_two]
    omega
  let d := (t+3)/4
  have hldt : t ≤ 4*d := by dsimp [d]; omega
  apply BabaiHitting.card_group_le_of_sqrt_row_separation (color G) d
    (by simpa only [Nat.card_eq_fintype_card] using (show 1 < Fintype.card X by omega))
    (ht.trans (Nat.pow_le_pow_left hldt 2)) (color_smul (G := G))
  intro a b hab
  have h := orbital_disparity_square (G := G) hn htwo hab
  let D := hammingDist (color G a) (color G b)
  have hD : t ≤ 4*D := by
    by_contra! hlt
    have hs : (Nat.sqrt (Nat.card X-1))^2 ≤ Nat.card X-1 := by
      simpa only [pow_two] using Nat.sqrt_le' (Nat.card X-1)
    have hb : 4*D ≤ Nat.sqrt (Nat.card X-1) := by change 4*D < Nat.sqrt (Nat.card X-1)+1 at hlt; omega
    have ht' := (Nat.pow_le_pow_left hb 2).trans hs
    rw [← Nat.card_eq_fintype_card] at h
    have hh : Nat.card X ≤ Nat.card X-1 := h.trans ht'
    have : 3 ≤ Nat.card X := by simpa only [Nat.card_eq_fintype_card] using hn
    omega
  have hd : d ≤ D := by dsimp [d]; omega
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,D,hammingDist] using hd

end Erdos1162
end M620

noncomputable section M645
open scoped MonoidAlgebra

namespace Erdos1162

variable {k : Type*} {G : Type*} {V : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V]
variable {ι : Type*} [Fintype ι] {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]

namespace GeneratedByAtMost

theorem of_jointEmbedding {ρ : Representation k G V} {σ : ∀ i, Representation k G (N i)}
    (f : ∀ i, ρ.IntertwiningMap (σ i)) {b : ι → ℕ} (hf : ∀ v, (∀ i, f i v = 0) → v = 0)
    (hb : ∀ i, SubrepresentationsGeneratedByAtMost (σ i) (b i)) :
    GeneratedByAtMost ρ (∑ i, b i) := by
  classical

  have key : ∀ s : Finset ι, ∀ W : Subrepresentation ρ,
      (∀ v ∈ W, (∀ i ∈ s, f i v = 0) → v = 0) →
      ∃ S : Finset V, S.card ≤ ∑ i ∈ s, b i ∧ (∀ v ∈ S, v ∈ W) ∧
        ∀ T : Subrepresentation ρ, (∀ v ∈ S, v ∈ T) → ∀ v ∈ W, v ∈ T := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro W hW
      refine ⟨∅, by simp, by simp, fun T _ v hv => ?_⟩
      rw [hW v hv (by simp)]
      exact T.toSubmodule.zero_mem
    | insert j s hj ih =>
      intro W hW

      let W₀ : Subrepresentation ρ := W ⊓ (f j).ker
      have hW₀ : ∀ v, v ∈ W₀ ↔ v ∈ W ∧ f j v = 0 := fun v => Iff.rfl
      obtain ⟨S₀, hS₀card, hS₀W, hS₀⟩ := ih W₀ fun v hv hs => by
        refine hW v ((hW₀ v).mp hv).1 fun i hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ((hW₀ v).mp hv).2
        · exact hs i hi

      let R : Subrepresentation (σ j) :=
        { toSubmodule := W.toSubmodule.map (f j).toLinearMap
          apply_mem_toSubmodule := by
            rintro g _ ⟨v, hv, rfl⟩
            exact ⟨ρ g v, W.apply_mem_toSubmodule g hv, (f j).isIntertwining _ _ g v⟩ }
      obtain ⟨gens, hgens⟩ := iff_forall_subrepresentation.mp (hb j R)
      have hlift : ∀ m, ∃ u, u ∈ W ∧ f j u = gens m := fun m => by
        obtain ⟨u, hu, hfu⟩ := Submodule.mem_map.mp (gens m).2
        exact ⟨u, hu, hfu⟩
      choose u hu hfu using hlift
      refine ⟨S₀ ∪ Finset.univ.image u, ?_, ?_, ?_⟩
      · calc (S₀ ∪ Finset.univ.image u).card ≤ S₀.card + (Finset.univ.image u).card :=
              Finset.card_union_le _ _
          _ ≤ (∑ i ∈ s, b i) + b j := add_le_add hS₀card (Finset.card_image_le.trans (by simp))
          _ = ∑ i ∈ insert j s, b i := by rw [Finset.sum_insert hj, add_comm]
      · intro v hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact ((hW₀ v).mp (hS₀W v hv)).1
        · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hv
          exact hu m
      · intro T hT v hv
        have huT : ∀ m, u m ∈ T := fun m =>
          hT _ (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ m)))

        let R' : Subrepresentation R.toRepresentation :=
          { toSubmodule := ((T.toSubmodule ⊓ W.toSubmodule).map (f j).toLinearMap).comap
              R.toSubmodule.subtype
            apply_mem_toSubmodule := by
              rintro g y ⟨t, ⟨htT, htW⟩, hty⟩
              refine ⟨ρ g t, ⟨T.apply_mem_toSubmodule g htT, W.apply_mem_toSubmodule g htW⟩, ?_⟩
              change f j (ρ g t) = σ j g y
              rw [(f j).isIntertwining]
              exact congrArg (σ j g) hty }
        obtain ⟨t, ⟨htT, htW⟩, hft⟩ := hgens R'
          (fun m => ⟨u m, ⟨huT m, hu m⟩, hfu m⟩) ⟨f j v, v, hv, rfl⟩
        have hft' : f j t = f j v := hft
        have hdiff : v - t ∈ W₀ := (hW₀ _).mpr
          ⟨W.toSubmodule.sub_mem hv htW, by rw [map_sub, hft', sub_self]⟩
        have hdiffT := hS₀ T (fun w hw => hT w (Finset.mem_union_left _ hw)) (v - t) hdiff
        have hsum := T.toSubmodule.add_mem hdiffT htT
        rwa [sub_add_cancel] at hsum
  obtain ⟨S, hcard, -, hS⟩ := key Finset.univ ⊤ fun v _ hv => hf v fun i => hv i (Finset.mem_univ i)
  refine of_card_le (ρ.asModuleEquiv.symm ∘ ((↑) : S → V)) (by simpa using hcard) ?_
  exact span_asModule_eq_top_of_forall_subrepresentation _
    fun T hT x => hS T (fun v hv => hT ⟨v, hv⟩) x trivial

end GeneratedByAtMost

namespace SubrepresentationsGeneratedByAtMost

theorem of_jointEmbedding {ρ : Representation k G V} {σ : ∀ i, Representation k G (N i)}
    (f : ∀ i, ρ.IntertwiningMap (σ i)) {b : ι → ℕ} (hf : ∀ v, (∀ i, f i v = 0) → v = 0)
    (hb : ∀ i, SubrepresentationsGeneratedByAtMost (σ i) (b i)) :
    SubrepresentationsGeneratedByAtMost ρ (∑ i, b i) := by
  intro W
  let incl : W.toRepresentation.IntertwiningMap ρ := ⟨W.toSubmodule.subtype, fun _ => rfl⟩
  exact GeneratedByAtMost.of_jointEmbedding (fun i => (f i).comp incl)
    (fun v hv => Subtype.ext (hf v hv)) hb

end SubrepresentationsGeneratedByAtMost
end Erdos1162
end M645

section M687
namespace Erdos1162

theorem binary_basis_closure {R : ℕ} (U : Submodule (ZMod 2) (Fin R → ZMod 2)) :
    Subgroup.closure (Set.range (fun i : Fin (Module.finrank (ZMod 2) U) =>
      Multiplicative.ofAdd ((Module.finBasis (ZMod 2) U i).val))) =
      U.toAddSubgroup.toSubgroup := by
  let b := Module.finBasis (ZMod 2) U
  let w := U.subtype ∘ b
  have hspan : Submodule.span (ZMod 2) (Set.range w) = U := by
    rw [show w = U.subtype ∘ b from rfl, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hclose : AddSubgroup.closure (Set.range w) = U.toAddSubgroup := by
    apply (AddSubgroup.toZModSubmodule 2).injective
    rw [U.toAddSubgroup_toZModSubmodule]
    apply le_antisymm
    · change AddSubgroup.closure (Set.range w) ≤ U.toAddSubgroup
      exact (AddSubgroup.closure_le _).mpr (fun _ ⟨i, hi⟩ => hi ▸ (b i).property)
    · exact hspan.ge.trans (Submodule.span_le.mpr AddSubgroup.subset_closure)
  rw [← hclose, AddSubgroup.toSubgroup_closure]
  congr 1

theorem binary_submodule_index {t : ℕ} (V : Submodule (ZMod 2) (Fin t → ZMod 2)) :
    V.toAddSubgroup.toSubgroup.index = 2 ^ (t - Module.finrank (ZMod 2) V) := by
  let d := Module.finrank (ZMod 2) V
  have hd : d ≤ t := by simpa [d, Module.finrank_pi] using V.finrank_le
  have hcV : Nat.card V.toAddSubgroup.toSubgroup = 2 ^ d := by
    change Nat.card V = 2 ^ d
    rw [Nat.card_congr (Module.finBasis (ZMod 2) V).equivFun.toEquiv, Nat.card_fun,
      Nat.card_fin, Nat.card_zmod]
  have hc : Nat.card (Multiplicative (Fin t → ZMod 2)) = 2 ^ t := by
    change Nat.card (Fin t → ZMod 2) = 2 ^ t
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have h := V.toAddSubgroup.toSubgroup.card_mul_index
  rw [hcV, hc] at h
  have hpow : (2:ℕ)^t = 2^d * 2^(t-d) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (h.trans hpow)

theorem card_binary_fixed_image_kernel_le {G : Type*} [Group G] [Finite G]
    {R t : ℕ} (f : G →* Multiplicative (Fin R → ZMod 2))
    (κ : Multiplicative (Fin t → ZMod 2) ≃* f.ker)
    (U : Submodule (ZMod 2) (Fin R → ZMod 2)) (V : Submodule (ZMod 2) (Fin t → ZMod 2))
    (N : Subgroup G) (hV : N.comap f.ker.subtype = V.toAddSubgroup.toSubgroup.map κ.toMonoidHom) :
    Nat.card {J : Subgroup G // J.map f = U.toAddSubgroup.toSubgroup ∧ J ⊓ f.ker = N} ≤
      2 ^ ((t - Module.finrank (ZMod 2) V) * Module.finrank (ZMod 2) U) := by
  have hi : (V.toAddSubgroup.toSubgroup.map κ.toMonoidHom).index =
      V.toAddSubgroup.toSubgroup.index :=
    Subgroup.index_map_of_bijective (f := κ.toMonoidHom) κ.bijective _
  let : CommGroup f.ker := κ.symm.toMonoidHom.commGroupOfInjective κ.symm.injective
  have h := card_fixed_image_kernel_le f U.toAddSubgroup.toSubgroup N _ (binary_basis_closure U)
  rw [← Subgroup.index_eq_card, hV, hi, binary_submodule_index,
    Nat.card_fin, ← pow_mul] at h
  exact h

end Erdos1162
end M687

section M689
open scoped BigOperators

namespace Erdos1162

private theorem middle_rank_exponent_le (R : ℕ) :
    (R:ℝ)^2/4 ≤ (((R-R/2)*(R/2):ℕ):ℝ) + 1/4 := by
  have hR : R = 2*(R/2) + R %2 := by omega
  have hParity : R %2 = 0 ∨ R %2 = 1 := by omega
  push_cast [Nat.cast_sub (Nat.div_le_self R 2)]
  rcases hParity with hEven | hOdd
  · have he : (R:ℝ) = 2*((R/2:ℕ):ℝ) := by
      exact_mod_cast (show R = 2*(R/2) by omega)
    rw [he]
    ring_nf
    linarith
  · have ho : (R:ℝ) = 2*((R/2:ℕ):ℝ) + 1 := by
      exact_mod_cast (show R = 2*(R/2)+1 by omega)
    rw [ho]
    ring_nf
    exact le_rfl

private theorem middle_rank_power_le_subspace_count (R : ℕ) :
    (2:ℝ)^(((R-R/2)*(R/2):ℕ):ℝ) ≤
      Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) := by
  rw [Real.rpow_natCast]
  have h := pow_le_binaryRankCount R (R/2) (Nat.div_le_self R 2)
  have hc : binaryRankCount R (R/2) ≤ Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact_mod_cast h.trans hc

private theorem sum_half_powers_le_one (t : ℕ) :
    ∑ l ∈ Finset.Icc 1 t, (1/2:ℝ)^l ≤ 1 := by
  have h (t : ℕ) : ∑ l ∈ Finset.range t, (1/2:ℝ)^(l+1) = 1-(1/2:ℝ)^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have he : ∑ l ∈ Finset.Icc 1 t, (1/2:ℝ)^l =
      ∑ l ∈ Finset.range t, (1/2:ℝ)^(l+1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  rw [he,h]
  exact sub_le_self _ (by positivity)

private theorem binary_rank_real_le (R k : ℕ) (hk : k ≤ R) :
    (binaryRankCount R k:ℝ) ≤ 4*(2:ℝ)^((k:ℝ)*((R:ℝ)-k)) := by
  have h : (binaryRankCount R k:ℝ) ≤ 4*(2:ℝ)^((R-k)*k) :=
    by exact_mod_cast binaryRankCount_le_four_mul_pow R k
  rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hk, mul_comm ((R:ℝ)-k)] at h
  exact h

private theorem critical_exceptional_rank_term_le (R t k l : ℕ)
    (hk : k ≤ R) (hl : l ≤ t) (hl₁ : 1 ≤ l) (hgap : 0 ≤ (R:ℝ)/2-t) :
    (binaryRankCount R k:ℝ) * ((binaryRankCount t l:ℝ) * ((2:ℝ)^16)^l / (2:ℝ)^(k*l)) ≤
      (16:ℝ)*(2:ℝ)^97 * Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) *
        (2:ℝ)^(-((R:ℝ)/2-t)) * (1/2:ℝ)^l := by
  let d : ℝ := (R:ℝ)/2-t
  let z : ℝ := (((R-R/2)*(R/2):ℕ):ℝ)
  let E : ℝ := (k:ℝ)*((R:ℝ)-k)+(l:ℝ)*((t:ℝ)-l)+(16*(l:ℝ)-(k:ℝ)*l)
  have hG : (2:ℝ)^z ≤ Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) :=
    middle_rank_power_le_subspace_count R
  have hcapacity : ((2:ℝ)^16)^l / (2:ℝ)^(k*l) ≤ (2:ℝ)^(16*(l:ℝ)-(k:ℝ)*l) := by
    rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
      ← Nat.cast_mul, Real.rpow_natCast]
    rw [show (2:ℝ)^(16:ℝ) = (2:ℝ)^(16:ℕ) by norm_num]
  have hE : E ≤ z+97-d-l := by
    have h₁ : (1:ℝ) ≤ l := by exact_mod_cast hl₁
    have hmid : (R:ℝ)^2/4 ≤ z+1/4 := middle_rank_exponent_le R
    have hexpand : E = (R:ℝ)^2/4 - d*l +
        (16*(l:ℝ)-3/4*(l:ℝ)^2) - ((k:ℝ)-((R:ℝ)-l)/2)^2 := by
      dsimp only [E,d]
      ring
    have hdl : 0 ≤ d*((l:ℝ)-1) := mul_nonneg hgap (sub_nonneg.mpr h₁)
    rw [hexpand]
    nlinarith only [hmid, hdl,
      sq_nonneg ((l:ℝ)-34/3), sq_nonneg ((k:ℝ)-((R:ℝ)-l)/2)]
  calc
    _ = (binaryRankCount R k:ℝ) * (binaryRankCount t l:ℝ) * (((2:ℝ)^16)^l/(2:ℝ)^(k*l)) := by ring
    _ ≤ (4*(2:ℝ)^((k:ℝ)*((R:ℝ)-k)))*(4*(2:ℝ)^((l:ℝ)*((t:ℝ)-l)))*
        (2:ℝ)^(16*(l:ℝ)-(k:ℝ)*l) := by
      exact mul_le_mul (mul_le_mul (binary_rank_real_le R k hk) (binary_rank_real_le t l hl)
        (by positivity) (by positivity)) hcapacity (by positivity) (by positivity)
    _ = 16*(2:ℝ)^E := by
      dsimp only [E]
      rw [Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring
    _ ≤ 16*(2:ℝ)^(z+97-d-l) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hE) (by norm_num)
    _ = 16*(2:ℝ)^97*(2:ℝ)^z*(2:ℝ)^(-d)*(1/2:ℝ)^l := by
      rw [sub_eq_add_neg,sub_eq_add_neg,
        Real.rpow_add (by norm_num : (0:ℝ)<2), Real.rpow_add (by norm_num : (0:ℝ)<2),
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
      have hhalf : (2:ℝ)^(-(l:ℝ)) = (1/2:ℝ)^l := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,one_div,inv_pow]
      rw [show (2:ℝ)^(97:ℝ) = (2:ℝ)^(97:ℕ) by norm_num,hhalf]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (by positivity))
        (by positivity)

noncomputable def exceptionalIncidenceSum (R t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (R+1), (binaryRankCount R k:ℝ) *
    ∑ l ∈ Finset.Icc 1 t, (binaryRankCount t l:ℝ) * ((2:ℝ)^16)^l / (2:ℝ)^(k*l)

theorem criticalExceptionalRankSum_le (R t : ℕ) (hgap : 0 ≤ (R:ℝ)/2-t) :
    exceptionalIncidenceSum R t ≤
      (16:ℝ)*(2:ℝ)^97*((R:ℝ)+1) *
        Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) * (2:ℝ)^(-((R:ℝ)/2-t)) := by
  let A : ℝ := (16:ℝ)*(2:ℝ)^97 * Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) *
    (2:ℝ)^(-((R:ℝ)/2-t))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  unfold exceptionalIncidenceSum
  simp_rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k ∈ Finset.range (R+1), ∑ l ∈ Finset.Icc 1 t, A*(1/2:ℝ)^l := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Finset.mem_Icc.mp hl
      exact critical_exceptional_rank_term_le R t k l (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hl'.2 hl'.1 hgap
    _ ≤ ∑ _k ∈ Finset.range (R+1), A := by
      apply Finset.sum_le_sum
      intro _ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hA (sum_half_powers_le_one t)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, A]
      ring

end Erdos1162
end M689

section M690
namespace Erdos1162

open Module

theorem natCard_linearMap {A C : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup C] [Module (ZMod 2) C] [FiniteDimensional (ZMod 2) A]
    [FiniteDimensional (ZMod 2) C] :
    Nat.card (A →ₗ[ZMod 2] C) = 2 ^ (finrank (ZMod 2) A * finrank (ZMod 2) C) := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Module.finrank_linearMap, Nat.card_zmod]

private theorem prod_two_pow_sub_two_pow_succ (k : ℕ) :
    ∏ i ∈ Finset.range (k + 1), ((2 : ℝ) ^ (k + 1) - 2 ^ i) =
      2 ^ k * (2 ^ (k + 1) - 1) * ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
  rw [Finset.prod_range_succ', pow_zero]
  have h (i : ℕ) : (2 : ℝ) ^ (k + 1) - 2 ^ (i + 1) = 2 * (2 ^ k - 2 ^ i) := by ring
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  ring

private theorem two_pow_mul_self_mul_le_prod (k : ℕ) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (k * k) * (2 ^ (k + 1) + 4) ≤
      4 * 2 ^ (k + 1) * ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [prod_two_pow_sub_two_pow_succ]
    have hN : (4 : ℝ) ≤ 2 ^ (k + 1) := by
      calc
        (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsq : (2 : ℝ) ^ ((k + 1) * (k + 1)) = 2 ^ (k * k) * 2 ^ k * 2 ^ (k + 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    rw [hsq, pow_succ 2 (k + 1)]
    have ha : (0 : ℝ) ≤ 2 ^ (k * k) := by positivity
    have hc : (0 : ℝ) ≤ 2 ^ k := by positivity
    have h₁ := mul_le_mul_of_nonneg_left ih
      (by nlinarith : (0 : ℝ) ≤ 2 * 2 ^ k * (2 ^ (k + 1) - 1))
    have h₂ := mul_nonneg (mul_nonneg ha hc) (sub_nonneg.mpr hN)
    nlinarith [h₁, h₂]

private theorem two_pow_mul_self_le_four_mul_prod (k : ℕ) :
    2 ^ (k * k) ≤ 4 * ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hcast : ((∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
    rw [Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun i => ((2 ^ k - 2 ^ i : ℕ) : ℝ))]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hi).le)]
    push_cast
    rfl
  have h := two_pow_mul_self_mul_le_prod k hk
  have hN : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have hG : (2 : ℝ) ^ (k * k) ≤ 4 * ∏ i ∈ Finset.range k, ((2 : ℝ) ^ k - 2 ^ i) := by
    apply le_of_mul_le_mul_right _ hN
    nlinarith [h]
  rw [← hcast] at hG
  exact_mod_cast hG

theorem natCard_finrank_le_of_natCard_injective_le {R k : ℕ} (hk : k ≤ R)
    (P : Submodule (ZMod 2) (Fin R → ZMod 2) → Prop) (A : ℝ)
    (hA : (Nat.card {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
      Function.Injective φ ∧ P (LinearMap.range φ)} : ℝ) ≤ A) :
    (Nat.card {U : Submodule (ZMod 2) (Fin R → ZMod 2) //
      finrank (ZMod 2) U = k ∧ P U} : ℝ) ≤ 4 * binaryRankCount R k * A / 2 ^ (R * k) := by
  classical
  let Y := {U : Submodule (ZMod 2) (Fin R → ZMod 2) // finrank (ZMod 2) U = k ∧ P U}
  let X := {φ : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2) //
    Function.Injective φ ∧ P (LinearMap.range φ)}
  let I (U : Y) := {w : Fin k → U.1 // LinearIndependent (ZMod 2) w}
  obtain ⟨G, hG⟩ : ∃ G, G = ∏ i : Fin k, (2 ^ k - 2 ^ (i : ℕ)) := ⟨_, rfl⟩
  have hI (U : Y) : Nat.card (I U) = G := by
    have h := card_linearIndependent (K := ZMod 2) (V := U.1) (k := k) U.2.1.ge
    simpa only [ZMod.card, U.2.1, ← hG] using h
  have hspan (U : Y) (w : I U) :
      Submodule.span (ZMod 2) (Set.range (U.1.subtype ∘ w.1)) = U.1 := by
    have hw := w.2.map' U.1.subtype U.1.ker_subtype
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (w.1 i).2
    · rw [finrank_span_eq_card hw, Fintype.card_fin, U.2.1]
  let toX (p : Σ U : Y, I U) : X :=
    ⟨Fintype.linearCombination (ZMod 2) (p.1.1.subtype ∘ p.2.1),
      (p.2.2.map' _ p.1.1.ker_subtype).fintypeLinearCombination_injective,
      by rw [Fintype.range_linearCombination, hspan]; exact p.1.2.2⟩
  have htoX : Function.Injective toX := by
    rintro ⟨U, w⟩ ⟨U', w'⟩ h
    have hφ : Fintype.linearCombination (ZMod 2) (U.1.subtype ∘ w.1) =
        Fintype.linearCombination (ZMod 2) (U'.1.subtype ∘ w'.1) := congrArg Subtype.val h
    have hUU' : U = U' := by
      apply Subtype.ext
      rw [← hspan U w, ← hspan U' w', ← Fintype.range_linearCombination,
        ← Fintype.range_linearCombination, hφ]
    subst hUU'
    have hww' : w = w' := by
      apply Subtype.ext
      funext i
      apply Subtype.ext
      simpa [Fintype.linearCombination_apply_single] using LinearMap.congr_fun hφ (Pi.single i 1)
    subst hww'
    rfl
  have : Finite ((Fin k → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)) := Module.finite_of_finite (ZMod 2)
  have hcount : Nat.card Y * G ≤ Nat.card X := by
    let : Fintype Y := Fintype.ofFinite Y
    calc
      Nat.card Y * G = ∑ U : Y, Nat.card (I U) := by
        rw [Finset.sum_congr rfl (fun U _ => hI U), Finset.sum_const, Finset.card_univ,
          smul_eq_mul, Nat.card_eq_fintype_card]
      _ = Nat.card (Σ U : Y, I U) := Nat.card_sigma.symm
      _ ≤ Nat.card X := Nat.card_le_card_of_injective toX htoX
  have hpow : 2 ^ (R * k) ≤ binaryRankCount R k * (4 * G) := by
    calc
      2 ^ (R * k) = 2 ^ ((R - k) * k) * 2 ^ (k * k) := by
        rw [← pow_add, ← add_mul, Nat.sub_add_cancel hk]
      _ ≤ binaryRankCount R k * (4 * G) :=
        Nat.mul_le_mul (pow_le_binaryRankCount R k hk) (hG ▸ two_pow_mul_self_le_four_mul_prod k)
  have hY : (Nat.card Y : ℝ) * G ≤ A :=
    le_trans (by exact_mod_cast hcount) hA
  have hpow' : (2 : ℝ) ^ (R * k) ≤ binaryRankCount R k * (4 * G) := by exact_mod_cast hpow
  rw [le_div_iff₀ (by positivity)]
  calc
    (Nat.card Y : ℝ) * 2 ^ (R * k) ≤ Nat.card Y * (binaryRankCount R k * (4 * G)) :=
      mul_le_mul_of_nonneg_left hpow' (by positivity)
    _ = 4 * binaryRankCount R k * (Nat.card Y * G) := by ring
    _ ≤ 4 * binaryRankCount R k * A := mul_le_mul_of_nonneg_left hY (by positivity)

end Erdos1162
end M690

section M694
open scoped BigOperators

namespace Erdos1162

noncomputable def evenCriticalCentralLoss (p : OrbitProfile) : ℝ :=
  (p.1.1.2:ℝ)/2 + p.1.1.1.2 + p.1.2

private def replaceDihedralByOctets (k : ℕ) (p : OrbitProfile) : OrbitProfile :=
  ((((p.1.1.1.1-2*k,p.1.1.1.2),p.1.1.2),p.1.2+k),p.2)

private theorem replaceDihedralByOctets_mem {R k : ℕ} {p : OrbitProfile}
    (hp : p ∈ profileFiber R false) (h : 2*k ≤ p.1.1.1.1) :
    replaceDihedralByOctets k p ∈ profileFiber R false := by
  obtain ⟨hm,hr⟩ := mem_profileFiber.mp hp
  apply mem_profileFiber.mpr
  refine ⟨hm,?_⟩
  simp only [replaceDihedralByOctets,profileRank,lightDegree] at hr ⊢
  omega

private theorem orbitWeight_shift_exact {d : ℕ} (hd : 0 < d) (a k : ℕ) :
    orbitWeight d a = (d:ℝ)^k * ((a+1).ascFactorial k:ℝ) * orbitWeight d (a+k) := by
  have hd' : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  unfold orbitWeight
  simp only [one_div,inv_pow,pow_add]
  rw [← Nat.factorial_mul_ascFactorial a k,Nat.cast_mul]
  field_simp [hd'.ne']

private theorem high_dihedral_weight_le {R : ℕ} (hR : 768 ≤ R) {p : OrbitProfile}
    (hp : p ∈ profileFiber R false) (hh : R ≤ 4*p.1.1.1.1) :
    profileWeight p ≤ (1/2:ℝ)^(R/16) * profileWeight (replaceDihedralByOctets (R/16) p) := by
  let k := R/16
  let z := p.1.1.1.1
  let w := p.1.2
  let u := z-2*k
  let A : ℝ := (w+1).ascFactorial k
  let B : ℝ := (u+1).ascFactorial (2*k)
  let X := orbitWeight 24 p.1.1.1.2 * orbitWeight 2 p.1.1.2 * (1/6:ℝ)^p.2.toNat
  have hX : 0 ≤ X := by dsimp [X,orbitWeight]; positivity
  have hzu : u+2*k = z := by dsimp [u,z,k]; omega
  have hw : w+k ≤ R := by
    have h := (mem_profileFiber.mp hp).2
    simp only [profileRank,lightDegree] at h
    dsimp [w,k]
    omega
  have hA : A ≤ (R:ℝ)^k := by
    dsimp only [A]
    exact_mod_cast (Nat.ascFactorial_le_pow_add w k).trans (Nat.pow_le_pow_left hw k)
  have hB : ((R:ℝ)/8)^(2*k) ≤ B := by
    have hnat : R ≤ 8*(u+1) := by dsimp [u,z,k]; omega
    have hre : (R:ℝ) ≤ 8*((u:ℝ)+1) := by exact_mod_cast hnat
    have hbase : (R:ℝ)/8 ≤ ((u+1:ℕ):ℝ) := by push_cast; linarith
    apply (pow_le_pow_left₀ (by positivity) hbase _).trans
    dsimp only [B]
    exact_mod_cast Nat.pow_succ_le_ascFactorial (u+1) (2*k)
  have hr : (768:ℝ) ≤ R := by exact_mod_cast hR
  have hbase : (384:ℝ)*R ≤ (1/2:ℝ)*8^2*((R:ℝ)/8)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg (α := ℝ) R)]
  have hfac : (384:ℝ)^k*A ≤ (1/2:ℝ)^k*((8:ℝ)^(2*k)*B) := by
    calc
      _ ≤ ((384:ℝ)*R)^k := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hA (by positivity)
      _ ≤ ((1/2:ℝ)*8^2*((R:ℝ)/8)^2)^k := pow_le_pow_left₀ (by positivity) hbase _
      _ = (1/2:ℝ)^k*((8:ℝ)^(2*k)*((R:ℝ)/8)^(2*k)) := by
        simp only [mul_pow,← pow_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity)) (by positivity)
  have hW : orbitWeight 384 w = (384:ℝ)^k*A*orbitWeight 384 (w+k) :=
    orbitWeight_shift_exact (by decide) w k
  have hZ : orbitWeight 8 u = (8:ℝ)^(2*k)*B*orbitWeight 8 z := by
    simpa only [hzu,B,Nat.cast_ofNat] using orbitWeight_shift_exact (d := 8) (by decide) u (2*k)
  let Y := orbitWeight 8 z * X * orbitWeight 384 (w+k)
  have hY : 0 ≤ Y := by dsimp [Y,orbitWeight]; positivity
  calc
    _ = ((384:ℝ)^k*A)*Y := by
      change orbitWeight 8 z * orbitWeight 24 p.1.1.1.2 * orbitWeight 2 p.1.1.2 *
        orbitWeight 384 w * (1/6:ℝ)^p.2.toNat = _
      rw [hW]
      dsimp only [Y,X]
      ring
    _ ≤ ((1/2:ℝ)^k*((8:ℝ)^(2*k)*B))*Y := mul_le_mul_of_nonneg_right hfac hY
    _ = _ := by
      change _ = (1/2:ℝ)^k * (orbitWeight 8 u * orbitWeight 24 p.1.1.1.2 *
        orbitWeight 2 p.1.1.2 * orbitWeight 384 (w+k) * (1/6:ℝ)^p.2.toNat)
      rw [hZ]
      dsimp only [Y,X]
      ring

private theorem low_dihedral_loss {R : ℕ} {p : OrbitProfile} (hp : p ∈ profileFiber R false)
    (h : ¬ R ≤ 4*p.1.1.1.1) : (R:ℝ) ≤ 8*evenCriticalCentralLoss p := by
  obtain ⟨hm,hr⟩ := mem_profileFiber.mp hp
  have hmark : p.2 = false := by
    cases hpar : p.2 with
    | false => rfl
    | true => cases (hm hpar)
  have hn : R ≤ 4*p.1.1.2+8*p.1.1.1.2+8*p.1.2 := by
    simp only [profileRank,lightDegree,hmark,Bool.toNat_false,Nat.add_zero] at hr
    omega
  have hreal : (R:ℝ) ≤ 4*(p.1.1.2:ℝ)+8*(p.1.1.1.2:ℝ)+8*(p.1.2:ℝ) := by exact_mod_cast hn
  unfold evenCriticalCentralLoss
  linarith

theorem evenProfileWeight_loss_sum_le {R : ℕ} (hR : 768 ≤ R) :
    (∑ p ∈ profileFiber R false, profileWeight p * (2:ℝ)^(-evenCriticalCentralLoss p)) ≤
      2*(2:ℝ)^(-(R:ℝ)/32) * ∑ p ∈ profileFiber R false, profileWeight p := by
  classical
  let k := R/16
  let s := profileFiber R false
  let High (p : OrbitProfile) : Prop := R ≤ 4*p.1.1.1.1
  let f := replaceDihedralByOctets k
  let X := (2:ℝ)^(-(R:ℝ)/32)
  let W := ∑ p ∈ s, profileWeight p
  let F (p : OrbitProfile) := profileWeight p * (2:ℝ)^(-evenCriticalCentralLoss p)
  have hW : 0 ≤ W := Finset.sum_nonneg fun p _ => (profileWeight_pos p).le
  have hdec : (1/2:ℝ)^k ≤ X := by
    dsimp only [X]
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hn : R ≤ 32*k := by dsimp [k]; omega
    have hreal : (R:ℝ) ≤ 32*(k:ℝ) := by exact_mod_cast hn
    linarith
  have hi : Set.InjOn f (s.filter High) := by
    intro p hp q hq he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    rcases p with ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩
    rcases q with ⟨⟨⟨⟨a',b'⟩,c'⟩,d'⟩,e'⟩
    simp only [f,replaceDihedralByOctets,Prod.mk.injEq] at he
    rcases he with ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩
    have ha' : a=a' := by dsimp [High,k] at hp' hq' ha; omega
    have hd' : d=d' := Nat.add_right_cancel hd
    simp only [ha',hb,hc,hd',he]
  have hsub : (s.filter High).image f ⊆ s := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hq,hhigh⟩ := Finset.mem_filter.mp hq
    exact replaceDihedralByOctets_mem hq (by dsimp [High,k] at *; omega)
  have hhigh : (∑ p ∈ s.filter High,F p) ≤ X*W := by
    calc
      _ ≤ ∑ p ∈ s.filter High,(1/2:ℝ)^k*profileWeight (f p) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp,hHigh⟩ := Finset.mem_filter.mp hp
        have h₀ : (2:ℝ)^(-evenCriticalCentralLoss p) ≤ 1 := by
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
            (neg_nonpos.mpr (by unfold evenCriticalCentralLoss; positivity))
        exact (mul_le_of_le_one_right (profileWeight_pos p).le h₀).trans (high_dihedral_weight_le hR hp hHigh)
      _ = (1/2:ℝ)^k * ∑ p ∈ (s.filter High).image f,profileWeight p := by
        rw [Finset.mul_sum,Finset.sum_image hi]
      _ ≤ (1/2:ℝ)^k*W := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => (profileWeight_pos p).le)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hdec hW
  have hlow : (∑ p ∈ s.filter (fun p => ¬High p),F p) ≤ X*W := by
    calc
      _ ≤ ∑ p ∈ s.filter (fun p => ¬High p),X*profileWeight p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hp,hLow⟩ := Finset.mem_filter.mp hp
        have hLoss := low_dihedral_loss hp hLow
        have h₀ : (2:ℝ)^(-evenCriticalCentralLoss p) ≤ X := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          linarith [Nat.cast_nonneg (α := ℝ) R]
        dsimp only [F]
        rw [mul_comm X]
        exact mul_le_mul_of_nonneg_left h₀ (profileWeight_pos p).le
      _ = X*∑ p ∈ s.filter (fun p => ¬High p),profileWeight p := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun p _ _ => (profileWeight_pos p).le)) (by dsimp [X]; positivity)
  change (∑ p ∈ s,F p) ≤ 2*X*W
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := High)]
  exact (add_le_add hhigh hlow).trans_eq (by ring)

end Erdos1162
end M694

section M728
open scoped BigOperators

namespace Erdos1162

abbrev CyclicFourPower (a : ℕ) := Multiplicative (Fin a → ZMod 4)

private theorem card_subgroups_of_elementary_binary {G : Type} [CommGroup G] [Finite G]
    (a : ℕ) (hcard : Nat.card G = 2^a) (hpow : ∀ x : G, x^2 = 1) :
    (Nat.card (Subgroup G) : ℝ) ≤ 4*((a:ℝ)+1)*(2:ℝ)^((a:ℝ)^2/4) := by
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun g =>
    show g.toMul^2 = 1 from hpow g.toMul
  have hDim := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive G)
  change Nat.card G = Nat.card (ZMod 2)^Module.finrank (ZMod 2) (Additive G) at hDim
  rw [hcard,Nat.card_zmod] at hDim
  have ha : Module.finrank (ZMod 2) (Additive G) = a := by
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2)) hDim.symm
  let b := (Module.finBasisOfFinrankEq (ZMod 2) (Additive G) ha).equivFun
  let e₁ : Subgroup G ≃o AddSubgroup (Additive G) := Subgroup.toAddSubgroup
  let e₂ : AddSubgroup (Additive G) ≃o Submodule (ZMod 2) (Additive G) := AddSubgroup.toZModSubmodule 2
  let e := e₁.trans (e₂.trans (Submodule.orderIsoMapComap b))
  rw [Nat.card_congr e.toEquiv]
  exact card_binarySubspace_le_quadratic a

private def square (a : ℕ) : CyclicFourPower a →* CyclicFourPower a := powMonoidHom 2

private theorem square_eq_one_iff {a : ℕ} (x : CyclicFourPower a) :
    square a x = 1 ↔ ∀ i, x.toAdd i + x.toAdd i = 0 := by
  change x^2 = 1 ↔ _
  rw [pow_two]
  change x.toAdd + x.toAdd = 0 ↔ _
  simp only [funext_iff,Pi.add_apply,Pi.zero_apply]

private theorem square_ker_card (a : ℕ) : Nat.card (square a).ker = 2^a := by
  let e : (square a).ker ≃ (Fin a → {z : ZMod 4 // z+z=0}) :=
    { toFun := fun x i => ⟨x.val.toAdd i,(square_eq_one_iff x.val).mp x.property i⟩
      invFun := fun f => ⟨Multiplicative.ofAdd (fun i => (f i).val),
        (square_eq_one_iff _).mpr (fun i => (f i).property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_fin]
  have h : Nat.card {z : ZMod 4 // z+z=0} = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [h]

private theorem fourth_pow_eq_one {a : ℕ} (x : CyclicFourPower a) : x^4 = 1 := by
  change 4 • x.toAdd = 0
  rw [← Nat.cast_smul_eq_nsmul (R := ZMod 4), show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_smul]

private theorem square_le_two_image (a : ℕ) : (square a).range ≤ (square a).ker := by
  rintro _ ⟨x,rfl⟩
  change (x^2)^2 = 1
  rw [← pow_mul]
  exact fourth_pow_eq_one x

private theorem square_range_card (a : ℕ) : Nat.card (square a).range = 2^a := by
  have hcard : Nat.card (CyclicFourPower a) = 4^a := by
    rw [Nat.card_congr Multiplicative.toAdd,Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  have h := Subgroup.card_ker_mul_card_range (square a)
  rw [hcard,square_ker_card,show (4:ℕ)^a = 2^a*2^a by rw [← mul_pow]; rfl] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

private theorem quotient_square_ker_card (a : ℕ) (N : Subgroup (CyclicFourPower a))
    (hN : N ≤ (square a).range) :
    Nat.card (powMonoidHom (α := CyclicFourPower a ⧸ N) 2).ker = 2^a := by
  let q := QuotientGroup.mk' N
  let s := powMonoidHom (α := CyclicFourPower a ⧸ N) 2
  have hr : s.range = (square a).range.map q := by
    ext c
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N y
      exact ⟨square a x,⟨x,rfl⟩,by change q (x^2) = (q x)^2; rw [map_pow]⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨q x,by change (q x)^2 = q (x^2); rw [map_pow]⟩
  have hk : q.ker ≤ (square a).range := by rw [QuotientGroup.ker_mk']; exact hN
  change Nat.card s.ker = 2^a
  rw [← Subgroup.index_range,hr,
    ((square a).range.index_map_eq (QuotientGroup.mk'_surjective N) hk),
    Subgroup.index_range,square_ker_card]

theorem card_subgroups_cyclicFourPower_le (a : ℕ) :
    (Nat.card (Subgroup (CyclicFourPower a)) : ℝ) ≤
      16*((a:ℝ)+1)^2*(2:ℝ)^((a:ℝ)^2/2) := by
  classical
  let A := CyclicFourPower a
  let D := (square a).range
  let N (L : Subgroup D) : Subgroup A := L.map D.subtype
  have hND (L : Subgroup D) : N L ≤ D := Subgroup.map_subtype_le L
  let Q (L : Subgroup D) := A ⧸ N L
  let T (L : Subgroup D) : Subgroup (Q L) := (powMonoidHom (α := Q L) 2).ker
  let q (L : Subgroup D) : A →* Q L := QuotientGroup.mk' (N L)
  let L (H : Subgroup A) : Subgroup D := H.comap D.subtype
  have hNH (H : Subgroup A) : N (L H) ≤ H := Subgroup.map_comap_le _ _
  have hT (H : Subgroup A) : H.map (q (L H)) ≤ T (L H) := by
    rintro _ ⟨x,hx,rfl⟩
    change (q (L H) x)^2 = 1
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff (x^2)).mpr
    exact ⟨⟨x^2,x,rfl⟩, (show (⟨x^2,x,rfl⟩ : D) ∈ L H from H.pow_mem hx 2),rfl⟩
  let code (H : Subgroup A) : Σ L : Subgroup D, Subgroup (T L) :=
    ⟨L H,(H.map (q (L H))).comap (T (L H)).subtype⟩
  let decode (z : Σ L : Subgroup D, Subgroup (T L)) : Subgroup A :=
    (z.2.map (T z.1).subtype).comap (q z.1)
  have hRecover (H : Subgroup A) : decode (code H) = H := by
    change (((H.map (q (L H))).comap (T (L H)).subtype).map
      (T (L H)).subtype).comap (q (L H)) = H
    rw [Subgroup.map_comap_eq_self (show H.map (q (L H)) ≤ (T (L H)).subtype.range by
      rw [Subgroup.range_subtype]; exact hT H)]
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (hNH H)]
  have hNat := Nat.card_le_card_of_injective code (Function.LeftInverse.injective hRecover)
  have hCard : (Nat.card (Subgroup A) : ℝ) ≤ Nat.card (Σ S : Subgroup D, Subgroup (T S)) := by
    exact_mod_cast hNat
  let : Fintype (Subgroup D) := Fintype.ofFinite _
  rw [Nat.card_sigma,Nat.cast_sum] at hCard
  let B : ℝ := 4*((a:ℝ)+1)*(2:ℝ)^((a:ℝ)^2/4)
  have hCountT (S : Subgroup D) : (Nat.card (Subgroup (T S)) : ℝ) ≤ B := by
    apply card_subgroups_of_elementary_binary a (quotient_square_ker_card a (N S) (hND S))
    intro x
    apply Subtype.ext
    exact x.property
  have hCountD : (Nat.card (Subgroup D) : ℝ) ≤ B := by
    apply card_subgroups_of_elementary_binary a (square_range_card a)
    intro x
    apply Subtype.ext
    exact square_le_two_image a x.property
  apply hCard.trans
  calc
    _ ≤ ∑ _ : Subgroup D,B := Finset.sum_le_sum fun S _ => hCountT S
    _ = Nat.card (Subgroup D)*B := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
    _ ≤ B*B := mul_le_mul_of_nonneg_right hCountD (by dsimp [B]; positivity)
    _ = _ := by
      dsimp [B]
      rw [show (a:ℝ)^2/2 = (a:ℝ)^2/4+(a:ℝ)^2/4 by ring,Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring

end Erdos1162
end M728

section M820
open Equiv

namespace Erdos1162

abbrev QuartetBinaryPlane := Fin 2 → ZMod 2

instance kleinBlock_normal : kleinBlock.Normal :=
  Subgroup.normalizer_eq_top_iff.mp normalizer_kleinBlock

noncomputable def quartetKleinConjugation :
    Perm (Fin 4) →* (QuartetBinaryPlane ≃ₗ[ZMod 2] QuartetBinaryPlane) where
  toFun g :=
    let e : QuartetBinaryPlane ≃+ QuartetBinaryPlane := AddEquiv.toMultiplicative.symm
      (MulAut.congr kleinBlockBinaryEquiv (MulAut.conjNormal g))
    e.toLinearEquiv (ZMod.map_smul e)
  map_one' := by
    apply LinearEquiv.ext
    intro v
    change (kleinBlockBinaryEquiv (MulAut.conjNormal 1 (kleinBlockBinaryEquiv.symm
      (Multiplicative.ofAdd v)))).toAdd = v
    rw [map_one]
    exact congrArg Multiplicative.toAdd (kleinBlockBinaryEquiv.apply_symm_apply _)
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    change (kleinBlockBinaryEquiv (MulAut.conjNormal (g*h) (kleinBlockBinaryEquiv.symm
      (Multiplicative.ofAdd v)))).toAdd =
        (kleinBlockBinaryEquiv (MulAut.conjNormal g (kleinBlockBinaryEquiv.symm
          (kleinBlockBinaryEquiv (MulAut.conjNormal h (kleinBlockBinaryEquiv.symm
            (Multiplicative.ofAdd v))))))).toAdd
    rw [map_mul, MulEquiv.symm_apply_apply]
    rfl

@[simp] theorem quartetKleinConjugation_apply (g : Perm (Fin 4)) (k : kleinBlock) :
    quartetKleinConjugation g (kleinBlockBinaryEquiv k).toAdd =
      (kleinBlockBinaryEquiv (MulAut.conjNormal g k)).toAdd := by
  change (kleinBlockBinaryEquiv (MulAut.conjNormal g
    (kleinBlockBinaryEquiv.symm (kleinBlockBinaryEquiv k)))).toAdd = _
  rw [MulEquiv.symm_apply_apply]

private theorem quartetKleinBlock_mul_comm (a b : kleinBlock) : a*b=b*a := by
  apply kleinBlockBinaryEquiv.injective
  rw [map_mul, map_mul, mul_comm]

theorem quartetKleinConjugation_ker : quartetKleinConjugation.ker = kleinBlock := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    have hcomm (k : kleinBlock) : g*k.val = k.val*g := by
      have hh : MulAut.conjNormal g k = k := by
        apply kleinBlockBinaryEquiv.injective
        apply Multiplicative.toAdd.injective
        rw [← quartetKleinConjugation_apply, hg]
        rfl
      have hs := congrArg Subtype.val hh
      change g*k.val*g⁻¹ = k.val at hs
      simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg (·*g) hs
    obtain ⟨a,ha⟩ := kleinBlock_transitive 0 (g 0)
    suffices g = a.val by exact this.symm ▸ a.property
    apply Equiv.ext
    intro x
    obtain ⟨k,hk⟩ := kleinBlock_transitive 0 x
    have hab := congrArg Subtype.val (quartetKleinBlock_mul_comm k a)
    calc
      g x = g (k.val 0) := congrArg g hk.symm
      _ = k.val (g 0) := congrArg (fun p : Perm (Fin 4) => p 0) (hcomm k)
      _ = k.val (a.val 0) := congrArg k.val ha.symm
      _ = a.val (k.val 0) := congrArg (fun p : Perm (Fin 4) => p 0) hab
      _ = a.val x := congrArg a.val hk
  · intro hg
    apply LinearEquiv.ext
    intro v
    obtain ⟨k,hk⟩ := kleinBlockBinaryEquiv.surjective (Multiplicative.ofAdd v)
    have hv : (kleinBlockBinaryEquiv k).toAdd = v := congrArg Multiplicative.toAdd hk
    rw [← hv, quartetKleinConjugation_apply]
    have hc : MulAut.conjNormal g k = k := by
      apply Subtype.ext
      change g*k.val*g⁻¹ = k.val
      have hh := congrArg Subtype.val (quartetKleinBlock_mul_comm (⟨g,hg⟩ : kleinBlock) k)
      change g*k.val = k.val*g at hh
      rw [hh, mul_assoc, mul_inv_cancel, mul_one]
    rw [hc]
    rfl

theorem quartetPairingOnFour_ker_conjugation : quartetPairingOnFour.ker = quartetKleinConjugation.ker :=
  quartetPairingOnFour_ker.trans quartetKleinConjugation_ker.symm

noncomputable def quartetPairingLinearAction :
    Perm (Fin 3) →* (QuartetBinaryPlane ≃ₗ[ZMod 2] QuartetBinaryPlane) :=
  (QuotientGroup.lift quartetPairingOnFour.ker quartetKleinConjugation
    (le_of_eq quartetPairingOnFour_ker_conjugation)).comp
      (QuotientGroup.quotientKerEquivOfSurjective quartetPairingOnFour
        quartetPairingOnFour_surjective).symm.toMonoidHom

@[simp] theorem quartetPairingLinearAction_pairing (g : Perm (Fin 4)) :
    quartetPairingLinearAction (quartetPairingOnFour g) = quartetKleinConjugation g := by
  let e := QuotientGroup.quotientKerEquivOfSurjective quartetPairingOnFour
    quartetPairingOnFour_surjective
  have h : e.symm (quartetPairingOnFour g) = (g : (Perm (Fin 4)) ⧸ quartetPairingOnFour.ker) := by
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  change (QuotientGroup.lift _ quartetKleinConjugation (le_of_eq quartetPairingOnFour_ker_conjugation))
      (e.symm (quartetPairingOnFour g)) = _
  rw [h]
  rfl

theorem quartetPairingLinearAction_injective : Function.Injective quartetPairingLinearAction := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨r,rfl⟩ := quartetPairingOnFour_surjective g
  rw [quartetPairingLinearAction_pairing] at hg
  have hr : r ∈ quartetKleinConjugation.ker := MonoidHom.mem_ker.mpr hg
  rwa [quartetKleinConjugation_ker, ← quartetPairingOnFour_ker] at hr

noncomputable def quartetPairingRepresentation :
    Representation (ZMod 2) (Perm (Fin 3)) QuartetBinaryPlane :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp quartetPairingLinearAction

theorem quartetPairingRepresentation_injective : Function.Injective quartetPairingRepresentation :=
  LinearEquiv.toLinearMap_injective.comp quartetPairingLinearAction_injective

@[simp] theorem quartetPairingRepresentation_pairing (g : Perm (Fin 4)) (v : QuartetBinaryPlane) :
    quartetPairingRepresentation (quartetPairingOnFour g) v = quartetKleinConjugation g v :=
  congrArg (fun e : QuartetBinaryPlane ≃ₗ[ZMod 2] QuartetBinaryPlane => e v)
    (quartetPairingLinearAction_pairing g)

theorem quartetPairingKernelBinaryEquiv_conj {X : Type} [Finite X] (D : Subgroup (Perm X))
    [MulAction.IsPreprimitive D X] (hsize : Nat.card X = 4) (g : D)
    (k : (quartetPairing D hsize).rangeRestrict.ker) :
    (quartetPairingKernelBinaryEquiv D hsize (MulAut.conjNormal g k)).toAdd =
      quartetPairingRepresentation (quartetPairing D hsize g)
        (quartetPairingKernelBinaryEquiv D hsize k).toAdd := by
  have hk : quartetKernelToKlein D hsize (MulAut.conjNormal g k) =
      MulAut.conjNormal (quartetRelabel D hsize g) (quartetKernelToKlein D hsize k) := by
    apply Subtype.ext
    change quartetRelabel D hsize (g*k.val*g⁻¹) =
      quartetRelabel D hsize g * quartetRelabel D hsize k.val * (quartetRelabel D hsize g)⁻¹
    rw [map_mul, map_mul, map_inv]
  change (kleinBlockBinaryEquiv (quartetKernelToKlein D hsize (MulAut.conjNormal g k))).toAdd =
    quartetPairingRepresentation (quartetPairingOnFour (quartetRelabel D hsize g))
      (kleinBlockBinaryEquiv (quartetKernelToKlein D hsize k)).toAdd
  rw [quartetPairingRepresentation_pairing, quartetKleinConjugation_apply, hk]

end Erdos1162
end M820

section M839
namespace Erdos1162.AbelianOrbit

variable {n : ℕ}

abbrev Fiber (f : Fin n → Fin n) (i : Fin n) := {x // f x = i}

def combine (f : Fin n → Fin n) :
    (∀ i, Equiv.Perm (Fiber f i)) →* Equiv.Perm (Fin n) :=
  (Equiv.sigmaFiberEquiv f).permCongrHom.toMonoidHom.comp (Equiv.Perm.sigmaCongrRightHom _)

theorem combine_injective (f : Fin n → Fin n) : Function.Injective (combine f) :=
  (Equiv.sigmaFiberEquiv f).permCongrHom.injective.comp Equiv.Perm.sigmaCongrRightHom_injective

abbrev Tuple (f : Fin n → Fin n) := Fin (Nat.log 2 n) → ∀ i, Equiv.Perm (Fiber f i)

abbrev component {f : Fin n → Fin n} (t : Tuple f) (i : Fin n) :=
  Subgroup.closure (Set.range (fun j => t j i))

abbrev Product {f : Fin n → Fin n} (t : Tuple f) := ∀ i, component t i

def realize {f : Fin n → Fin n} (t : Tuple f) : Product t →* Equiv.Perm (Fin n) :=
  (combine f).comp {
    toFun := fun g i => (g i).val
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

noncomputable def label (H : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) : Fin n :=
  (Quotient.mk (MulAction.orbitRel H (Fin n)) x).out

private theorem label_eq {H : Subgroup (Equiv.Perm (Fin n))} {x y : Fin n} :
    label H x = label H y ↔ ∃ h : H, h.val y = x := by
  change (Quotient.mk _ x).out = (Quotient.mk _ y).out ↔ _
  exact Quotient.out_inj.trans Quotient.eq

def restrict (H : Subgroup (Equiv.Perm (Fin n))) (i : Fin n) :
    H →* Equiv.Perm (Fiber (label H) i) where
  toFun h := h.val.subtypePerm (fun x => by
    have hh : label H (h.val x) = label H x := label_eq.mpr ⟨h, rfl⟩
    rw [hh])
  map_one' := rfl
  map_mul' _ _ := rfl

def RegularOrbitImages (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ (x : Fin n) (a b : H), a.val x = b.val x → ∀ g : H, a.val (g.val x) = b.val (g.val x)

theorem regularOrbitImages_of_commutative (H : Subgroup (Equiv.Perm (Fin n)))
    [IsMulCommutative H] : RegularOrbitImages H := by
  intro x a b h g
  have hc (k : H) : k.val (g.val x) = g.val (k.val x) := by
    change (k * g : H).val x = (g * k : H).val x
    rw [mul_comm' k g]
  exact (hc a).trans ((congrArg g.val h).trans (hc b).symm)

theorem card_range_le_fiber (H : Subgroup (Equiv.Perm (Fin n))) (hreg : RegularOrbitImages H)
    (i : Fin n) (x : Fiber (label H) i) :
    Nat.card (restrict H i).range ≤ Nat.card (Fiber (label H) i) := by
  let f (u : (restrict H i).range) := u.val x
  apply Nat.card_le_card_of_injective f
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
  apply Subtype.ext
  apply Equiv.ext
  intro y
  apply Subtype.ext
  change a.val y = b.val y
  obtain ⟨g, hg⟩ := label_eq.mp (y.property.trans x.property.symm)
  have hx : a.val x = b.val x := congrArg Subtype.val h
  exact hg ▸ hreg x a b hx g

private theorem exists_tuple (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    (hreg : RegularOrbitImages H) : ∃ t : Tuple (label H),
      (∀ i, component t i = (restrict H i).range) ∧ H ≤ (realize t).range := by
  have hd (i : Fin n) : Group.rank (restrict H i).range ≤ Nat.log 2 n := by
    apply (rank_le_natLog_card _).trans (Nat.log_mono_right ?_)
    by_cases h : Nonempty (Fiber (label H) i)
    · exact (card_range_le_fiber H hreg i h.some).trans (by simpa only [Nat.card_fin] using
        (Finite.card_subtype_le (fun x => label H x = i)))
    · let := not_nonempty_iff.mp h
      exact (Nat.card_unique (α := (restrict H i).range)).le.trans hn
  choose t ht using fun i =>
    (exists_closure_range_eq_of_rank_le (H := (restrict H i).range) (hd i)).imp fun _ h => h.1
  let u : Tuple (label H) := fun j i => t i j
  have hu (i : Fin n) : component u i = (restrict H i).range := ht i
  refine ⟨u, hu, ?_⟩
  intro h hh
  let g : H := ⟨h, hh⟩
  let s : Product u := fun i => ⟨restrict H i g, by rw [hu]; exact ⟨g, rfl⟩⟩
  exact ⟨s, Equiv.ext fun _ => rfl⟩

theorem sum_fibers (f : Fin n → Fin n) : ∑ i, Nat.card (Fiber f i) = n := by
  exact Nat.card_sigma.symm.trans ((Nat.card_congr (Equiv.sigmaFiberEquiv f)).trans (Nat.card_fin n))

private theorem three_mul_le_pow (a : ℕ) : 3 * a ≤ 3 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    cases a with
    | zero => decide
    | succ a =>
      rw [pow_succ (3 : ℕ) (a + 1)]
      omega

theorem exists_cover (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    (hreg : RegularOrbitImages H) (hp : IsPGroup 3 H) : ∃ (f : Fin n → Fin n) (t : Tuple f) (a : ℕ),
      a ≤ n / 3 ∧ Nat.card (Product t) = 3 ^ a ∧ H ≤ (realize t).range := by
  classical
  obtain ⟨u, hu, hH⟩ := exists_tuple hn H hreg
  have hpower (i : Fin n) : ∃ a, Nat.card (component u i) = 3 ^ a ∧
      3 * a ≤ Nat.card (Fiber (label H) i) := by
    rw [hu i]
    let r := restrict H i
    have hr := hp.of_surjective r.rangeRestrict r.rangeRestrict_surjective
    obtain ⟨a, ha⟩ := hr.exists_card_eq
    refine ⟨a, ha, ?_⟩
    by_cases h : Nonempty (Fiber (label H) i)
    · exact (three_mul_le_pow a).trans (ha ▸ card_range_le_fiber H hreg i h.some)
    · let := not_nonempty_iff.mp h
      have hc : Nat.card r.range = 1 := Nat.card_unique
      have hzero : a = 0 := by
        by_contra h
        have hh := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ a by omega)
        omega
      simp [hzero]
  choose a ha hb using hpower
  refine ⟨label H, u, ∑ i, a i, ?_, ?_, hH⟩
  · have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
    rw [← Finset.mul_sum, sum_fibers] at hs
    omega
  · rw [Nat.card_pi]
    simp only [ha, Finset.prod_pow_eq_pow_sum]

theorem cube_le_three_pow (m : ℕ) : m ^ 3 ≤ 3 ^ m := by
  by_cases hm : m < 3
  · interval_cases m <;> decide
  · replace hm : 3 ≤ m := by omega
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hh : (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        nlinarith only [Nat.zero_le k, Nat.zero_le (k^2), Nat.zero_le (k^3)]
      exact hh.trans (by rw [pow_succ (3 : ℕ) m, Nat.mul_comm (3 ^ m)]; exact Nat.mul_le_mul_left _ ih)

theorem exists_odd_cover (hn : 0 < n) (H : Subgroup (Equiv.Perm (Fin n)))
    (hreg : RegularOrbitImages H) (hodd : Odd (Nat.card H)) :
    ∃ (f : Fin n → Fin n) (t : Tuple f), Odd (Nat.card (Product t)) ∧
      Nat.card (Product t) ≤ 3 ^ (n / 3 + 1) ∧ H ≤ (realize t).range := by
  classical
  obtain ⟨u, hu, hH⟩ := exists_tuple hn H hreg
  refine ⟨label H, u, ?_, ?_, hH⟩
  · rw [Nat.card_pi]
    exact Finset.prod_induction _ Odd (fun _ _ h₁ h₂ => h₁.mul h₂) odd_one fun i _ => by
      rw [hu]
      exact hodd.of_dvd_nat (Subgroup.card_range_dvd _)
  · have hb (i : Fin n) : Nat.card (component u i) ^ 3 ≤ 3 ^ Nat.card (Fiber (label H) i) := by
      rw [hu i]
      by_cases h : Nonempty (Fiber (label H) i)
      · exact (Nat.pow_le_pow_left (card_range_le_fiber H hreg i h.some) 3).trans (cube_le_three_pow _)
      · let := not_nonempty_iff.mp h
        rw [Nat.card_unique (α := (restrict H i).range), one_pow]
        exact Nat.pow_pos (by decide : 0 < 3)
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.zero_le _)
    calc
      _ = ∏ i, (Nat.card (component u i)) ^ 3 := by rw [Nat.card_pi, Finset.prod_pow]
      _ ≤ ∏ i, 3 ^ Nat.card (Fiber (label H) i) := Finset.prod_le_prod' fun i _ => hb i
      _ = 3 ^ n := by rw [Finset.prod_pow_eq_pow_sum, sum_fibers]
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem card_subgroups_of_cover (P : Subgroup (Equiv.Perm (Fin n)) → Prop) (budget : ℕ)
    (hcover : ∀ H, P H → ∃ (f : Fin n → Fin n) (t : Tuple f),
      Nat.card (Subgroup (Product t)) ≤ budget ∧ H ≤ (realize t).range) :
    Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // P H} ≤
      n^n * n.factorial ^ (Nat.log 2 n) * budget := by
  classical
  let Code := (f : Fin n → Fin n) × Tuple f
  let Good := {c : Code // Nat.card (Subgroup (Product c.2)) ≤ budget}
  let A := {H : Subgroup (Equiv.Perm (Fin n)) // P H}
  have cover (x : A) : ∃ c : Good, x.val ≤ (realize c.val.2).range := by
    obtain ⟨f, t, hb, h⟩ := hcover x.val x.property
    exact ⟨⟨⟨f,t⟩, hb⟩, h⟩
  choose code hcode using cover
  let target (c : Good) := Subgroup (Product c.val.2)
  let encode (x : A) : (c : Good) × target c :=
    ⟨code x, x.val.comap (realize (code x).val.2)⟩
  let decode (y : (c : Good) × target c) := y.2.map (realize y.1.val.2)
  have hd (x : A) : decode (encode x) = x.val := Subgroup.map_comap_eq_self (hcode x)
  have hinj : Function.Injective encode := fun x y h =>
    Subtype.ext ((hd x).symm.trans ((congrArg decode h).trans (hd y)))
  have ht (f : Fin n → Fin n) : Nat.card (Tuple f) ≤ n.factorial ^ (Nat.log 2 n) := by
    rw [Nat.card_fun, Nat.card_fin]
    apply Nat.pow_le_pow_left
    simpa only [Nat.card_perm, Nat.card_fin] using
      Nat.card_le_card_of_injective (combine f) (combine_injective f)
  have hcodecard : Nat.card Good ≤ n^n * n.factorial ^ (Nat.log 2 n) := calc
    _ ≤ Nat.card Code := Finite.card_subtype_le _
    _ = ∑ f, Nat.card (Tuple f) := Nat.card_sigma
    _ ≤ ∑ _f : Fin n → Fin n, n.factorial ^ (Nat.log 2 n) := Finset.sum_le_sum fun f _ => ht f
    _ = _ := by simp
  calc
    _ ≤ Nat.card ((c : Good) × target c) := Nat.card_le_card_of_injective encode hinj
    _ = ∑ c, Nat.card (target c) := Nat.card_sigma
    _ ≤ ∑ _c : Good, budget := Finset.sum_le_sum fun c _ => c.2
    _ = Nat.card Good * _ := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hcodecard

end Erdos1162.AbelianOrbit
end M839

section M949
open MulAction

namespace Erdos1162

theorem eq_one_or_eq_ofAdd_one : ∀ c : (Multiplicative (ZMod 2)), c = 1 ∨ c = Multiplicative.ofAdd 1 := by
  decide +kernel

theorem ofAdd_one_ne_one : (Multiplicative.ofAdd 1 : (Multiplicative (ZMod 2))) ≠ 1 := by
  decide +kernel

private theorem pow_three_eq_self : ∀ s : (Multiplicative (ZMod 2)), s ^ 3 = s := by
  decide +kernel

private theorem mul_pow_three_eq_one : ∀ s : (Multiplicative (ZMod 2)), s * s ^ 3 = 1 := by
  decide +kernel

private theorem mul_self_eq_one : ∀ s : (Multiplicative (ZMod 2)), s * s = 1 := by
  decide +kernel

private theorem eq_mul_of_ne : ∀ a b c : (Multiplicative (ZMod 2)), c ≠ 1 → a ≠ b → a = b * c := by
  decide +kernel

namespace WreathProduct

theorem toPerm_inl_apply {B Q I Y : Type*} [Group B] [Group Q] [MulAction Q I] [MulAction B Y]
    (b : I → B) (x : Y × I) : toPerm B Q I Y (SemidirectProduct.inl b) x = (b x.2 • x.1, x.2) := by
  simp [smul_def]

variable {B Q I : Type*} [CommGroup B] [Group Q] [MulAction Q I] [Fintype I]

def coordinateProduct : WreathProduct B Q I →* B where
  toFun w := ∏ i, w.left i
  map_one' := by simp
  map_mul' w v := by
    simp only [mul_left_apply, Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv (MulAction.toPerm w.right⁻¹) _ _ fun _ => rfl

@[simp]
theorem coordinateProduct_apply (w : WreathProduct B Q I) :
    coordinateProduct w = ∏ i, w.left i :=
  rfl

end WreathProduct

section Plane

def sumZeroPlane : Set (Fin 3 → (Multiplicative (ZMod 2))) :=
  {v | ∏ i, v i = 1}

theorem mem_sumZeroPlane {v : Fin 3 → (Multiplicative (ZMod 2))} : v ∈ sumZeroPlane ↔ ∏ i, v i = 1 :=
  Iff.rfl

instance decidableMemSumZeroPlane : DecidablePred (· ∈ sumZeroPlane) :=
  fun v => inferInstanceAs (Decidable (∏ i, v i = 1))

def toSumZeroPlane (v : Fin 3 → (Multiplicative (ZMod 2))) : sumZeroPlane :=
  ⟨v * fun _ => ∏ i, v i, by
    rw [mem_sumZeroPlane]
    simp only [Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact mul_pow_three_eq_one _⟩

theorem coe_toSumZeroPlane (v : Fin 3 → (Multiplicative (ZMod 2))) :
    (toSumZeroPlane v : Fin 3 → (Multiplicative (ZMod 2))) = v * fun _ => ∏ i, v i :=
  rfl

theorem toSumZeroPlane_coe (v : sumZeroPlane) : toSumZeroPlane v = v := by
  refine Subtype.ext ?_
  rw [coe_toSumZeroPlane, mem_sumZeroPlane.mp v.2]
  exact mul_one _

theorem toSumZeroPlane_mul_const (v : Fin 3 → (Multiplicative (ZMod 2))) (c : (Multiplicative (ZMod 2))) :
    toSumZeroPlane (v * fun _ => c) = toSumZeroPlane v := by
  refine Subtype.ext (funext fun j => ?_)
  simp only [coe_toSumZeroPlane, Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [mul_mul_mul_comm, mul_pow_three_eq_one, mul_one]

theorem existsUnique_sumZeroPlane_mul_const (v : Fin 3 → (Multiplicative (ZMod 2))) :
    ∃! p : sumZeroPlane × (Multiplicative (ZMod 2)), (p.1 : Fin 3 → (Multiplicative (ZMod 2))) * (fun _ => p.2) = v := by
  refine ⟨(toSumZeroPlane v, ∏ i, v i), funext fun j => ?_, fun ⟨p, c⟩ h => ?_⟩
  · simp only [coe_toSumZeroPlane, Pi.mul_apply, mul_assoc, mul_self_eq_one, mul_one]
  · have hc : c = ∏ i, v i := by
      rw [← h]
      simp only [Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mem_sumZeroPlane.mp p.2, one_mul, pow_three_eq_self]
    refine Prod.ext ?_ hc
    change p = toSumZeroPlane v
    rw [← h, toSumZeroPlane_mul_const, toSumZeroPlane_coe]

theorem comp_mem_sumZeroPlane_iff (σ : Equiv.Perm (Fin 3)) {v : Fin 3 → (Multiplicative (ZMod 2))} :
    v ∘ σ ∈ sumZeroPlane ↔ v ∈ sumZeroPlane := by
  simp only [mem_sumZeroPlane, Function.comp_apply, Equiv.prod_comp]

instance mulActionSumZeroPlane :
    MulAction (WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3)) sumZeroPlane where
  smul w v := toSumZeroPlane fun j => w.left j * (v : Fin 3 → (Multiplicative (ZMod 2))) (w.right⁻¹ • j)
  one_smul v := by
    change toSumZeroPlane (fun j => 1 * (v : Fin 3 → (Multiplicative (ZMod 2))) (1⁻¹ • j)) = v
    simp only [one_mul, inv_one, one_smul]
    exact toSumZeroPlane_coe v
  mul_smul w w' v := by
    change toSumZeroPlane _ = toSumZeroPlane fun j =>
      w.left j * (toSumZeroPlane fun k => w'.left k * (v : Fin 3 → (Multiplicative (ZMod 2))) (w'.right⁻¹ • k) :
        Fin 3 → (Multiplicative (ZMod 2))) (w.right⁻¹ • j)
    simp only [coe_toSumZeroPlane, Pi.mul_apply]
    rw [show (fun j => w.left j * (w'.left (w.right⁻¹ • j) *
        (v : Fin 3 → (Multiplicative (ZMod 2))) (w'.right⁻¹ • w.right⁻¹ • j) *
          ∏ i, w'.left i * (v : Fin 3 → (Multiplicative (ZMod 2))) (w'.right⁻¹ • i))) =
        (fun j => w.left j * (w'.left (w.right⁻¹ • j) *
          (v : Fin 3 → (Multiplicative (ZMod 2))) (w'.right⁻¹ • w.right⁻¹ • j))) *
          fun _ => ∏ i, w'.left i * (v : Fin 3 → (Multiplicative (ZMod 2))) (w'.right⁻¹ • i) from
        funext fun j => (mul_assoc _ _ _).symm, toSumZeroPlane_mul_const]
    congr 1
    funext j
    simp only [WreathProduct.mul_left_apply, SemidirectProduct.mul_right, mul_inv_rev, mul_smul,
      mul_assoc]

theorem smul_sumZeroPlane_def (w : WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3))
    (v : sumZeroPlane) :
    w • v = toSumZeroPlane fun j => w.left j * (v : Fin 3 → (Multiplicative (ZMod 2))) (w.right⁻¹ • j) :=
  rfl

noncomputable def sumZeroPlaneEquivFin : sumZeroPlane ≃ Fin 4 :=
  Fintype.equivFinOfCardEq (by decide +kernel)

end Plane

section Isomorphism

noncomputable def wreathToPermFourProd :
    WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3) →* Equiv.Perm (Fin 4) × (Multiplicative (ZMod 2)) :=
  (numberedPermHom _ sumZeroPlaneEquivFin).prod WreathProduct.coordinateProduct

theorem wreathToPermFourProd_injective : Function.Injective wreathToPermFourProd := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have h₁ : numberedPermHom _ sumZeroPlaneEquivFin w = 1 := congrArg Prod.fst hw
  have h₂ : ∏ i, w.left i = 1 := congrArg Prod.snd hw
  have hfix (v : sumZeroPlane) : w • v = v := by
    have hv := congrArg (fun p : Equiv.Perm (Fin 4) => p (sumZeroPlaneEquivFin v)) h₁
    simp only [numberedPermHom_apply, Equiv.Perm.coe_one, id_eq] at hv
    exact sumZeroPlaneEquivFin.injective hv
  have hleft : w.left = 1 := by
    have h := congrArg Subtype.val (hfix ⟨1, by simp [mem_sumZeroPlane]⟩)
    rw [smul_sumZeroPlane_def, coe_toSumZeroPlane] at h
    simp only [Pi.one_apply, mul_one, h₂] at h
    funext j
    simpa using congrFun h j
  have hright : w.right = 1 := by
    have hfix' (v : sumZeroPlane) (j : Fin 3) :
        (v : Fin 3 → (Multiplicative (ZMod 2))) (w.right⁻¹ j) = (v : Fin 3 → (Multiplicative (ZMod 2))) j := by
      have h := congrFun (congrArg Subtype.val (hfix v)) j
      rw [smul_sumZeroPlane_def, coe_toSumZeroPlane] at h
      have hprod : ∏ i, (v : Fin 3 → (Multiplicative (ZMod 2))) (w.right⁻¹ i) = 1 :=
        (Fintype.prod_equiv w.right⁻¹ _ _ fun _ => rfl).trans (mem_sumZeroPlane.mp v.2)
      simpa only [hleft, Pi.one_apply, one_mul, Equiv.Perm.smul_def, Pi.mul_apply, hprod,
        mul_one] using h
    rw [← inv_eq_one]
    refine Equiv.ext fun i => ?_
    rw [Equiv.Perm.one_apply]
    have hmem : (fun j => if j = i then 1 else Multiplicative.ofAdd 1 : Fin 3 → (Multiplicative (ZMod 2))) ∈
        sumZeroPlane := by
      rw [mem_sumZeroPlane]
      revert i
      decide +kernel
    have h : (if w.right⁻¹ i = i then (1 : (Multiplicative (ZMod 2))) else Multiplicative.ofAdd 1) =
        if i = i then 1 else Multiplicative.ofAdd 1 :=
      hfix' ⟨_, hmem⟩ i
    rw [ite_eq_left rfl] at h
    by_contra hi
    rw [ite_eq_right hi] at h
    exact ofAdd_one_ne_one h
  exact WreathProduct.ext (fun j => congrFun hleft j) hright

private theorem card_wreathProduct_three_pairs :
    Nat.card (WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3)) = 48 := by
  rw [WreathProduct.card, Nat.card_perm, Nat.card_fin, Nat.card_eq_fintype_card]
  rfl

noncomputable def wreathEquivPermFourProd :
    WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3) ≃* Equiv.Perm (Fin 4) × (Multiplicative (ZMod 2)) :=
  MulEquiv.ofBijective wreathToPermFourProd
    (wreathToPermFourProd_injective.bijective_of_nat_card_le (by
      rw [card_wreathProduct_three_pairs, Nat.card_prod, Nat.card_perm, Nat.card_fin,
        Nat.card_eq_fintype_card]
      rfl))

@[simp]
theorem wreathEquivPermFourProd_apply (w : WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3)) :
    wreathEquivPermFourProd w = wreathToPermFourProd w :=
  rfl

@[simp]
theorem snd_wreathEquivPermFourProd_apply (w : WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3)) :
    (wreathEquivPermFourProd w).2 = ∏ i, w.left i :=
  rfl

def simultaneousInterchange : WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3) :=
  SemidirectProduct.inl fun _ => Multiplicative.ofAdd 1

theorem simultaneousInterchange_mem_center : simultaneousInterchange ∈ Subgroup.center
    (WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3)) := by
  rw [Subgroup.mem_center_iff]
  intro w
  refine WreathProduct.ext (fun j => ?_) ?_
  · simp only [simultaneousInterchange, WreathProduct.mul_left_apply, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, inv_one, one_smul, mul_comm]
  · simp only [simultaneousInterchange, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      mul_one, one_mul]

theorem zpowers_simultaneousInterchange_le_center :
    Subgroup.zpowers simultaneousInterchange ≤
      Subgroup.center (WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3)) :=
  Subgroup.zpowers_le.mpr simultaneousInterchange_mem_center

theorem wreathEquivPermFourProd_simultaneousInterchange :
    wreathEquivPermFourProd simultaneousInterchange = (1, Multiplicative.ofAdd 1) := by
  refine Prod.ext ?_ ?_
  · refine Equiv.ext fun i => ?_
    obtain ⟨v, rfl⟩ := sumZeroPlaneEquivFin.surjective i
    change numberedPermHom _ sumZeroPlaneEquivFin simultaneousInterchange _ = _
    rw [numberedPermHom_apply, Equiv.Perm.coe_one, id_eq, smul_sumZeroPlane_def]
    congr 1
    simp only [simultaneousInterchange, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      inv_one, one_smul]
    rw [show (fun j => Multiplicative.ofAdd (1 : ZMod 2) * (v : Fin 3 → (Multiplicative (ZMod 2))) j) =
        (v : Fin 3 → (Multiplicative (ZMod 2))) * fun _ => Multiplicative.ofAdd 1 from funext fun j => mul_comm _ _,
      toSumZeroPlane_mul_const, toSumZeroPlane_coe]
  · simp only [snd_wreathEquivPermFourProd_apply, simultaneousInterchange,
      SemidirectProduct.left_inl, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_three_eq_self _

theorem map_zpowers_simultaneousInterchange :
    (Subgroup.zpowers simultaneousInterchange).map
        (wreathEquivPermFourProd : WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3) →*
          Equiv.Perm (Fin 4) × (Multiplicative (ZMod 2))) =
      (MonoidHom.inr (Equiv.Perm (Fin 4)) (Multiplicative (ZMod 2))).range := by
  rw [MonoidHom.map_zpowers, MonoidHom.coe_ofClass,
    wreathEquivPermFourProd_simultaneousInterchange]
  refine le_antisymm (Subgroup.zpowers_le.mpr ⟨_, rfl⟩) ?_
  rintro _ ⟨c, rfl⟩
  rcases eq_one_or_eq_ofAdd_one c with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _

end Isomorphism

section Stabilizer

def pairPartitionStabilizer : Subgroup (Equiv.Perm ((Multiplicative (ZMod 2)) × Fin 3)) where
  carrier := {π | ∃ σ : Equiv.Perm (Fin 3), ∀ x, (π x).2 = σ x.2}
  one_mem' := ⟨1, fun _ => rfl⟩
  mul_mem' := by
    rintro π π' ⟨σ, hσ⟩ ⟨σ', hσ'⟩
    exact ⟨σ * σ', fun x => by simp only [Equiv.Perm.mul_apply, hσ, hσ']⟩
  inv_mem' := by
    rintro π ⟨σ, hσ⟩
    refine ⟨σ⁻¹, fun x => ?_⟩
    rw [Equiv.Perm.eq_inv_iff_eq, ← hσ, ← Equiv.Perm.mul_apply, mul_inv_cancel,
      Equiv.Perm.one_apply]

theorem mem_pairPartitionStabilizer {π : Equiv.Perm ((Multiplicative (ZMod 2)) × Fin 3)} :
    π ∈ pairPartitionStabilizer ↔ ∃ σ : Equiv.Perm (Fin 3), ∀ x, (π x).2 = σ x.2 :=
  Iff.rfl

theorem range_toPerm_eq_pairPartitionStabilizer :
    (WreathProduct.toPerm (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3) (Multiplicative (ZMod 2))).range = pairPartitionStabilizer := by
  ext π
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w.right, fun x => rfl⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨fun j => (π (1, σ⁻¹ j)).1, σ⟩, Equiv.ext fun x => ?_⟩
    obtain ⟨c, i⟩ := x
    refine Prod.ext ?_ (hσ (c, i)).symm
    change (π (1, σ⁻¹ (σ i))).1 * c = (π (c, i)).1
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    by_cases hc : c = 1
    · rw [hc, mul_one]
    · have hne : (π (c, i)).1 ≠ (π (1, i)).1 := fun h => hc (congrArg Prod.fst
        (π.injective (Prod.ext h ((hσ (c, i)).trans (hσ (1, i)).symm))))
      exact (eq_mul_of_ne _ _ _ hc hne).symm

noncomputable def wreathEquivPairPartitionStabilizer :
    WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3) ≃* pairPartitionStabilizer :=
  (MonoidHom.ofInjective WreathProduct.toPerm_injective).trans
    (MulEquiv.subgroupCongr range_toPerm_eq_pairPartitionStabilizer)

@[simp]
theorem coe_wreathEquivPairPartitionStabilizer_apply
    (w : WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3)) :
    (wreathEquivPairPartitionStabilizer w : Equiv.Perm ((Multiplicative (ZMod 2)) × Fin 3)) =
      WreathProduct.toPerm (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3) (Multiplicative (ZMod 2)) w :=
  rfl

noncomputable def pairPartitionStabilizerEquiv :
    pairPartitionStabilizer ≃* Equiv.Perm (Fin 4) × (Multiplicative (ZMod 2)) :=
  wreathEquivPairPartitionStabilizer.symm.trans wreathEquivPermFourProd

@[simp]
theorem pairPartitionStabilizerEquiv_wreathEquivPairPartitionStabilizer
    (w : WreathProduct (Multiplicative (ZMod 2)) (Equiv.Perm (Fin 3)) (Fin 3)) :
    pairPartitionStabilizerEquiv (wreathEquivPairPartitionStabilizer w) =
      wreathEquivPermFourProd w := by
  simp [pairPartitionStabilizerEquiv]

end Stabilizer

end Erdos1162
end M949

section M1010
open Equiv
open scoped BigOperators

namespace Erdos1162

open WreathProduct

variable {A Q I : Type*} [Group A] [Group Q] [MulAction Q I] [Fintype I]

def signedWreathTotalSign :
    WreathProduct (Multiplicative (ZMod 2)) Q I →*
      Multiplicative (ZMod 2) × Q where
  toFun w := (∏ i, w.left i, w.right)
  map_one' := by simp
  map_mul' x y := by
    apply Prod.ext
    · change (∏ i, x.left i*y.left (x.right⁻¹ • i)) = (∏ i, x.left i)*(∏ i, y.left i)
      rw [Finset.prod_mul_distrib]
      exact congrArg ((∏ i, x.left i) * ·)
        (Equiv.prod_comp (MulAction.toPerm (β := I) x.right⁻¹) y.left)
    · rfl

variable (φ : A →* WreathProduct (Multiplicative (ZMod 2)) Q I)

private theorem diagonal_totalSign (hI : Fintype.card I = 3) (a : A)
    (hdiag : ∀ i j : I, (φ a).left i = (φ a).left j) (j : I) :
    (∏ i, (φ a).left i) = (φ a).left j := by
  have h : (∏ i, (φ a).left i) = ∏ _i : I, (φ a).left j :=
    Finset.prod_congr rfl (fun i _ => hdiag i j)
  rw [h,Finset.prod_const,Finset.card_univ,hI]
  apply Multiplicative.toAdd.injective
  rw [pow_succ,pow_two]
  exact (by decide : ∀ x : ZMod 2, x+x+x=x) _

theorem diagonal_signed_range_injective (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j) :
    Function.Injective (signedWreathTotalSign.comp φ.range.subtype) := by
  let f := signedWreathTotalSign.comp φ.range.subtype
  apply (MonoidHom.ker_eq_bot_iff f).mp
  apply le_bot_iff.mp
  intro w hw
  obtain ⟨a,ha⟩ := w.property
  have hwa : φ.rangeRestrict a = w := Subtype.ext ha
  subst w
  have h := MonoidHom.mem_ker.mp hw
  change ((∏ i, (φ a).left i),(φ a).right) = (1,1) at h
  have ht := congrArg Prod.snd h
  have hs := congrArg Prod.fst h
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext j
    exact (diagonal_totalSign φ hI a (hdiag a ht) j).symm.trans hs
  · exact ht

private theorem binary_sign_cases (u v : Multiplicative (ZMod 2)) (hu : u ≠ 1) :
    v = 1 ∨ v = u := by
  have h := (by decide : ∀ u v : ZMod 2, u ≠ 0 → v = 0 ∨ v = u) u.toAdd v.toAdd
    (fun he => hu (Multiplicative.toAdd.injective he))
  rcases h with hv | hv
  · exact Or.inl (Multiplicative.toAdd.injective hv)
  · exact Or.inr (Multiplicative.toAdd.injective hv)

theorem diagonal_signed_range_surjective (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j)
    (htop : Function.Surjective (fun a : A => (φ a).right))
    (hne : ∃ a : A, (φ a).right = 1 ∧ ∃ i : I, (φ a).left i ≠ 1) :
    Function.Surjective (signedWreathTotalSign.comp φ.range.subtype) := by
  let f := signedWreathTotalSign.comp φ.range.subtype
  change Function.Surjective f
  obtain ⟨a,ha,i,hi⟩ := hne
  have hb (v : Multiplicative (ZMod 2)) : ∃ x : φ.range, f x = (v,1) := by
    rcases binary_sign_cases ((φ a).left i) v hi with rfl | rfl
    · exact ⟨1,f.map_one⟩
    · exact ⟨φ.rangeRestrict a,Prod.ext (diagonal_totalSign φ hI a (hdiag a ha) i) ha⟩
  rintro ⟨s,q⟩
  obtain ⟨b,hbq⟩ := htop q
  let x := φ.rangeRestrict b
  obtain ⟨y,hy⟩ := hb (s*(f x).1⁻¹)
  refine ⟨y*x,?_⟩
  rw [map_mul,hy]
  apply Prod.ext
  · change s*(f x).1⁻¹*(f x).1 = s
    rw [inv_mul_cancel_right]
  · change 1*(f x).2 = q
    rw [one_mul]
    exact hbq

noncomputable def diagonalSignedQuotientEquiv (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j)
    (htop : Function.Surjective (fun a : A => (φ a).right))
    (hne : ∃ a : A, (φ a).right = 1 ∧ ∃ i : I, (φ a).left i ≠ 1) :
    A ⧸ φ.ker ≃* Multiplicative (ZMod 2) × Q :=
  (QuotientGroup.quotientKerEquivRange φ).trans
    (MulEquiv.ofBijective (signedWreathTotalSign.comp φ.range.subtype)
      ⟨diagonal_signed_range_injective φ hI hdiag,diagonal_signed_range_surjective φ hI hdiag htop hne⟩)

@[simp] theorem diagonalSignedQuotientEquiv_mk' (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j)
    (htop : Function.Surjective (fun a : A => (φ a).right))
    (hne : ∃ a : A, (φ a).right = 1 ∧ ∃ i : I, (φ a).left i ≠ 1) (a : A) :
    diagonalSignedQuotientEquiv φ hI hdiag htop hne (QuotientGroup.mk' φ.ker a) =
      ((∏ i, (φ a).left i),(φ a).right) := rfl

theorem diagonal_signed_range_has_five_label_action [FaithfulSMul Q I]
    (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j) :
    ∃ f : φ.range →* Perm (Fin 5), Function.Injective f := by
  let C := Multiplicative (ZMod 2)
  let : Fintype C := Fintype.ofEquiv (ZMod 2) Multiplicative.toAdd.symm
  let e : C ⊕ I ≃ Fin 5 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,hI,Fintype.card_congr (Multiplicative.toAdd : C ≃ ZMod 2),ZMod.card])
  let f := signedWreathTotalSign.comp φ.range.subtype
  let g : C × Q →* Perm (C ⊕ I) := (Perm.sumCongrHom C I).comp
    ((MulAction.toPermHom C C).prodMap (MulAction.toPermHom Q I))
  have hg : Function.Injective g := Perm.sumCongrHom_injective.comp
    (MulAction.toPerm_injective.prodMap MulAction.toPerm_injective)
  exact ⟨e.permCongrHom.toMonoidHom.comp (g.comp f),e.permCongrHom.injective.comp
    (hg.comp (diagonal_signed_range_injective φ hI hdiag))⟩

theorem diagonal_signed_quotient_has_five_label_action [FaithfulSMul Q I]
    (hI : Fintype.card I = 3)
    (hdiag : ∀ a : A, (φ a).right = 1 → ∀ i j : I, (φ a).left i = (φ a).left j) :
    ∃ f : A ⧸ φ.ker →* Perm (Fin 5), Function.Injective f := by
  obtain ⟨f,hf⟩ := diagonal_signed_range_has_five_label_action φ hI hdiag
  let e := QuotientGroup.quotientKerEquivRange φ
  exact ⟨f.comp e.toMonoidHom,hf.comp e.injective⟩

end Erdos1162
end M1010

section M1032
open Equiv Finset MulAction

namespace Erdos1162

theorem no_support_four_involution_of_pairing_bounds
    (M : Subgroup (Perm (Fin 9))) [IsPretransitive M (Fin 9)]
    (hpair : ∀ p q : Perm (Fin 9), p ∈ M → q ∈ M → p ^ 2 = 1 → q ^ 2 = 1 →
      p.support.card = 4 → q.support.card = 4 →
      (p.support ∩ q.support).card ≠ 1 ∧ (p.support ∩ q.support).card ≠ 3) :
    ∀ p ∈ M, p ^ 2 = 1 → p.support.card ≠ 4 := by
  classical
  let : Fintype M := Fintype.ofFinite M
  intro p hp hp₂ hp₄
  let A := p.support
  have hA : A.card = 4 := hp₄
  let t (g : M) : Perm (Fin 9) := g.val * p * g.val⁻¹
  have htmem (g : M) : t g ∈ M := M.mul_mem (M.mul_mem g.property hp) (M.inv_mem g.property)
  have htmap (g : M) : (t g).support = A.map g.val.toEmbedding := Perm.support_conj
  have ht₄ (g : M) : (t g).support.card = 4 := by
    rw [htmap, card_map, hA]
  have ht₂ (g : M) : t g ^ 2 = 1 := by
    change ((MulAut.conj g.val) p) ^ 2 = 1
    rw [← map_pow, hp₂, map_one]
  let cost (g : M) := (A.filter fun a => g • a ∈ A).card
  have hcost (g : M) : cost g = (A ∩ (t g).support).card := by
    rw [htmap, inter_comm, ← filter_mem_eq_inter, filter_map, card_map]
    rfl
  let k := Nat.card (stabilizer M (0 : Fin 9))
  have hk : 0 < k := Nat.card_pos
  have hcard (a : Fin 9) :
      (univ.filter fun g : M => g • a ∈ A).card = A.card * k := by
    obtain ⟨g, hg⟩ := exists_smul_eq M a (0 : Fin 9)
    rw [bochert_image_card a A, Nat.card_congr (stabilizerEquivStabilizer hg.symm).toEquiv]
  have hsum : ∑ g : M, cost g = 16 * k := by
    calc
      ∑ g : M, cost g = ∑ g : M, ∑ a ∈ A, if g • a ∈ A then 1 else 0 := by
        simp only [cost, sum_boole, Nat.cast_id]
      _ = ∑ a ∈ A, ∑ g : M, if g • a ∈ A then 1 else 0 := sum_comm
      _ = _ := by
        simp_rw [sum_boole, hcard]
        simp [hA, ← Nat.mul_assoc]
  have hM : Fintype.card M = 9 * k := by
    have h := (stabilizer M (0 : Fin 9)).card_mul_index
    rw [index_stabilizer_of_transitive, Nat.card_fin,
      Nat.card_eq_fintype_card (α := M)] at h
    simpa only [k, Nat.mul_comm] using h.symm
  obtain ⟨g, hg⟩ : ∃ g : M, cost g ≤ 1 := by
    by_contra! h
    have hl : 2 * Fintype.card M ≤ ∑ g : M, cost g := by
      calc
        _ = ∑ _ : M, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum fun g _ => h g
    rw [hsum, hM] at hl
    omega
  let B := (t g).support
  have hABcard : (A ∩ B).card = 0 := by
    have hne := (hpair p (t g) hp (htmem g) hp₂ (ht₂ g) hp₄ (ht₄ g)).1
    rw [hcost] at hg
    change (A ∩ B).card ≠ 1 at hne
    change (A ∩ B).card ≤ 1 at hg
    omega
  have hAB : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hABcard)
  have hB : B.card = 4 := ht₄ g
  have hUnion : (A ∪ B).card = 8 := by rw [card_union_of_disjoint hAB, hA, hB]
  obtain ⟨r, hr⟩ : ∃ r : Fin 9, r ∉ A ∪ B := by
    by_contra! h
    have hc : A ∪ B = univ := eq_univ_of_forall h
    rw [hc, card_univ, Fintype.card_fin] at hUnion
    omega
  have hCover : insert r (A ∪ B) = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem hr, hUnion, Fintype.card_fin]
  obtain ⟨a, ha⟩ : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨h, hh⟩ := exists_smul_eq M a r
  let C := (t h).support
  have hrC : r ∈ C := by
    change r ∈ (t h).support
    rw [htmap]
    exact mem_map.mpr ⟨a, ha, hh⟩
  have hDecomp : (A ∩ C) ∪ (B ∩ C) = C.erase r := by
    ext x
    rw [mem_union, mem_inter, mem_inter, mem_erase]
    constructor
    · rintro (⟨hxA, hxC⟩ | ⟨hxB, hxC⟩)
      · exact ⟨fun hx => hr (mem_union.mpr (Or.inl (hx ▸ hxA))), hxC⟩
      · exact ⟨fun hx => hr (mem_union.mpr (Or.inr (hx ▸ hxB))), hxC⟩
    · rintro ⟨hx, hxC⟩
      have hmem : x ∈ insert r (A ∪ B) := by
        rw [hCover]
        exact mem_univ x
      obtain hxr | hxAB := mem_insert.mp hmem
      · exact (hx hxr).elim
      · exact (mem_union.mp hxAB).imp (fun hxA => ⟨hxA, hxC⟩) (fun hxB => ⟨hxB, hxC⟩)
  have hDisj : Disjoint (A ∩ C) (B ∩ C) :=
    hAB.mono inter_subset_left inter_subset_left
  have hC : C.card = 4 := ht₄ h
  have hAdd : (A ∩ C).card + (B ∩ C).card = 3 := by
    rw [← card_union_of_disjoint hDisj, hDecomp, card_erase_of_mem hrC, hC]
  obtain ⟨hAC₁, hAC₃⟩ : (A ∩ C).card ≠ 1 ∧ (A ∩ C).card ≠ 3 :=
    hpair p (t h) hp (htmem h) hp₂ (ht₂ h) hp₄ (ht₄ h)
  obtain ⟨hBC₁, hBC₃⟩ : (B ∩ C).card ≠ 1 ∧ (B ∩ C).card ≠ 3 :=
    hpair (t g) (t h) (htmem g) (htmem h) (ht₂ g) (ht₂ h) (ht₄ g) (ht₄ h)
  omega

end Erdos1162
end M1032

section M13
open Equiv

namespace Erdos1162

local instance {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q] : Finite (G →* Q) :=
  Finite.of_injective (fun f : G →* Q => (f : G → Q)) DFunLike.coe_injective

private theorem rank_permutation_sylow_le {b p : ℕ} [Fact p.Prime]
    (J : Subgroup (Perm (Fin b))) (P : Sylow p J) : Group.rank P ≤ b := by
  obtain ⟨S, hS⟩ := (P.isPGroup'.map J.subtype).exists_le_sylow
  let incl (x : P) : S := ⟨x.val.val, hS ⟨x.val, x.property, rfl⟩⟩
  have hi : Function.Injective incl := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun s : S => s.val) h))
  have hc := (Nat.card_le_card_of_injective incl hi).trans (card_permutation_sylow_le_two_pow b p S)
  exact (rank_le_natLog_card P).trans ((Nat.log_mono_right hc).trans_eq (Nat.log_pow (by decide) _))

private theorem card_hom_le_rank {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q] :
    Nat.card (G →* Q) ≤ (Nat.card Q) ^ Group.rank G := by
  classical
  obtain ⟨S, hcard, hgen⟩ := Group.rank_spec G
  let restrict (f : G →* Q) (x : S) := f x
  have hi : Function.Injective restrict := by
    intro f g h
    exact MonoidHom.eq_of_eqOn_dense hgen (fun x hx => congrFun h ⟨x,hx⟩)
  simpa only [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe, hcard]
    using Nat.card_le_card_of_injective restrict hi

private theorem card_sylow_hom_le {b p : ℕ} [Fact p.Prime] (J : Subgroup (Perm (Fin b)))
    (P : Sylow p J) (Q : Type*) [Group Q] [Finite Q] :
    Nat.card (↥P →* Q) ≤ Nat.card Q * (p^(Nat.card Q).factorization p)^b := by
  classical
  let : Fintype (Sylow p Q) := Fintype.ofFinite _
  have lift (f : ↥P →* Q) : ∃ S : Sylow p Q, f.range ≤ S.toSubgroup :=
    (P.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  let enc (f : ↥P →* Q) : Σ S : Sylow p Q, (↥P →* ↥S) :=
    ⟨(lift f).choose, f.codRestrict _ (fun x => (lift f).choose_spec ⟨x,rfl⟩)⟩
  let forget (z : Σ S : Sylow p Q, (↥P →* ↥S)) := z.1.toSubgroup.subtype.comp z.2
  have hi : Function.Injective enc := fun _ _ h => congrArg forget h
  let S : Sylow p Q := Classical.choice inferInstance
  have hcount := (Subgroup.normalizer (S : Set Q)).card_quotient_dvd_card
  rw [← S.card_eq_card_quotient_normalizer] at hcount
  apply (Nat.card_le_card_of_injective enc hi).trans
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Sylow p Q, (p^(Nat.card Q).factorization p)^b := by
      apply Finset.sum_le_sum
      intro T _
      apply card_hom_le_rank.trans
      rw [show Nat.card ↥T = p^(Nat.card Q).factorization p from T.card_eq_multiplicity]
      exact Nat.pow_le_pow_right (pow_pos (Fact.out : p.Prime).pos _) (rank_permutation_sylow_le J P)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      exact Nat.mul_le_mul_right _ (Nat.le_of_dvd Nat.card_pos hcount)

theorem card_permutation_subgroup_hom_le {b : ℕ} (J : Subgroup (Perm (Fin b)))
    (Q : Type*) [Group Q] [Finite Q] :
    Nat.card (J →* Q) ≤ (Nat.card Q) ^ ((Nat.card Q).primeFactors.card + b) := by
  classical
  let primes := (Nat.card Q).primeFactors
  let P (p : ℕ) : Sylow p J := Classical.choice inferInstance
  let restrict (f : J →* Q) (p : primes) := f.comp (P p.val).toSubgroup.subtype
  have hi : Function.Injective restrict := by
    intro f g h
    let E := f.eqLocus g
    have htop : E = ⊤ := by
      apply Subgroup.index_eq_one.mp
      by_contra hn
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
      let : Fact p.Prime := ⟨hp⟩
      apply (P p).not_dvd_index (hd.trans (Subgroup.index_dvd_of_le (K := E) (H := (P p).toSubgroup) ?_))
      intro x hx
      change f x = g x
      by_cases hq : p ∣ Nat.card Q
      · exact DFunLike.congr_fun (congrFun h ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hq,Nat.card_pos.ne'⟩⟩) ⟨x,hx⟩
      · have trivial (a : J →* Q) : a x = 1 := by
          let A := (P p).toSubgroup.map a
          let y : A := ⟨a x, ⟨x,hx,rfl⟩⟩
          have hy : y = 1 := by
            by_contra hne
            obtain ⟨k,hk⟩ := IsPGroup.iff_orderOf.mp ((P p).isPGroup'.map a) y
            cases k with
            | zero => exact hne (orderOf_eq_one_iff.mp (by simpa using hk))
            | succ k =>
              exact hq ((hk ▸ dvd_pow_self p (Nat.succ_ne_zero k)).trans
                ((orderOf_dvd_natCard y).trans A.card_subgroup_dvd_card))
          exact congrArg Subtype.val hy
        rw [trivial f, trivial g]
    exact MonoidHom.ext fun x => (show x ∈ E from htop ▸ Subgroup.mem_top x)
  apply (Nat.card_le_card_of_injective restrict hi).trans
  rw [Nat.card_pi]
  calc
    _ ≤ ∏ p : primes, Nat.card Q * (p.val^(Nat.card Q).factorization p.val)^b := by
      apply Finset.prod_le_prod' fun p _ => ?_
      let : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
      exact card_sylow_hom_le J (P p.val) Q
    _ = _ := by
      have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := Q)).ne'
      rw [Nat.prod_factorization_eq_prod_primeFactors] at hprod
      have he : (∏ p : primes, p.val^(Nat.card Q).factorization p.val) = Nat.card Q :=
        (Finset.prod_coe_sort primes (fun p => p^(Nat.card Q).factorization p)).trans hprod
      rw [Finset.prod_mul_distrib, Finset.prod_pow, he, pow_add]
      simp [primes]

private theorem natLog_card_le {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hk : Nat.card G ≤ 2^k) : Nat.log 2 (Nat.card G) ≤ k :=
  (Nat.log_mono_right hk).trans_eq (Nat.log_pow (by decide) _)

theorem small_orbit_quotient_maps_le {b k : ℕ} (J : Subgroup (Perm (Fin b)))
    (L : Type*) [Group L] [Finite L] (hk : Nat.card L ≤ 2^k) :
    Nat.card (OrbitQuotientMap J L) ≤ 2 ^ (k*(b+2*k)) := by
  classical
  let : Fintype {N : Subgroup L // N.Normal} := Fintype.ofFinite _
  have hr (N : Subgroup L) : Group.rank N ≤ k :=
    (rank_le_natLog_card N).trans (natLog_card_le ((Nat.le_of_dvd Nat.card_pos N.card_subgroup_dvd_card).trans hk))
  let enc (N : {N : Subgroup L // N.Normal}) : {N : Subgroup L // Group.rank N ≤ k} := ⟨N.val, hr N.val⟩
  have hN := (Nat.card_le_card_of_injective enc (fun _ _ h => Subtype.ext (congrArg (fun s : {N : Subgroup L // Group.rank N ≤ k} => s.val) h))).trans
    ((card_subgroup_rank_le_le_pow _ k).trans (Nat.pow_le_pow_left hk k))
  rw [OrbitQuotientMap, Nat.card_sigma]
  calc
    _ ≤ ∑ _ : {N : Subgroup L // N.Normal}, 2 ^ (k*(k+b)) := by
      apply Finset.sum_le_sum
      intro N _
      let := N.property
      let Q := L ⧸ N.val
      have hQ : Nat.card Q ≤ 2^k := (Nat.le_of_dvd Nat.card_pos N.val.card_quotient_dvd_card).trans hk
      have hp : (Nat.card Q).primeFactors.card ≤ k :=
        (List.toFinset_card_le _).trans ((primeFactors_length_le_log Nat.card_pos.ne').trans (natLog_card_le hQ))
      apply (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans (card_permutation_subgroup_hom_le J Q |>.trans ?_)
      calc
        _ ≤ (2^k)^(k+b) := (Nat.pow_le_pow_left hQ _).trans (Nat.pow_le_pow_right (by positivity) (Nat.add_le_add_right hp b))
        _ = _ := (pow_mul ..).symm
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      apply (Nat.mul_le_mul_right _ hN).trans_eq
      rw [← pow_mul, ← pow_add]
      congr 1
      ring

def HasSmallLocalAction {n : ℕ} (w M : ℕ) (H : Subgroup (Perm (Fin n))) : Prop :=
  ∃ L : Subgroup (Perm (Fin w)), Nat.card L ≤ M ∧ ∃ u, InducesLocalAction H u L

theorem card_small_local_actions_le (b w k M : ℕ) (hM : M ≤ 2^k) :
    Nat.card {H : Subgroup (Perm (Fin (b+w))) // HasSmallLocalAction w M H} ≤
      (b+w).descFactorial w * (w.factorial^k * 2^(k*(b+2*k))) * Nat.card (Subgroup (Perm (Fin b))) := by
  classical
  let T := {L : Subgroup (Perm (Fin w)) // Nat.card L ≤ M}
  let A (t : T) := {H : Subgroup (Perm (Fin (b+w))) // ∃ u, InducesLocalAction H u t.val}
  let mark (H : {H : Subgroup (Perm (Fin (b+w))) // HasSmallLocalAction w M H}) : Σ t : T, A t :=
    ⟨⟨H.property.choose, H.property.choose_spec.1⟩, H.val, H.property.choose_spec.2⟩
  have hi : Function.Injective mark := fun _ _ h => Subtype.ext (congrArg (fun x : Σ t : T, A t => x.2.val) h)
  let enc (t : T) : {L : Subgroup (Perm (Fin w)) // Group.rank L ≤ k} :=
    ⟨t.val, (rank_le_natLog_card t.val).trans (natLog_card_le (t.property.trans hM))⟩
  have he : Function.Injective enc := fun _ _ h =>
    Subtype.ext (congrArg (fun t : {L : Subgroup (Perm (Fin w)) // Group.rank L ≤ k} => t.val) h)
  have hc : Nat.card T ≤ w.factorial ^ k := by
    simpa only [Nat.card_perm, Nat.card_fin] using (Nat.card_le_card_of_injective enc he).trans (card_subgroup_rank_le_le_pow _ k)
  apply (Nat.card_le_card_of_injective mark hi).trans
  rw [Nat.card_sigma]
  let D := (b+w).descFactorial w * (Nat.card (Subgroup (Perm (Fin b))) * 2^(k*(b+2*k)))
  calc
    _ ≤ ∑ _ : T, D := by
      apply Finset.sum_le_sum
      intro t _
      apply (card_subgroups_with_local_action_le_sum b w t.val).trans
      apply Nat.mul_le_mul_left
      apply (Finset.sum_le_sum (fun J _ => small_orbit_quotient_maps_le J t.val (t.property.trans hM))).trans_eq
      simp [Nat.card_eq_fintype_card]
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      apply (Nat.mul_le_mul_right D hc).trans_eq
      dsimp [D]
      ring

end Erdos1162
end M13

section M32
open Filter PowerSeries

namespace Erdos1162

theorem card_configuration_eq_benchmark (n : ℕ) :
    (Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) : ℝ) =
      subgroupCountBenchmark n := by
  let R := n / 2
  let ε := decide (n % 2 = 1)
  have hdeg : 2 * R + ε.toNat = n := degree_from_rank_parity n
  have hε : ε.toNat = n % 2 := by dsimp [R] at hdeg; omega
  change (Nat.card (LabelledConfiguration R ε) : ℝ) =
    n.factorial * (Nat.card (Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) *
      coeff R ((1 + C (1 / 6 : ℝ) * X) ^ (n % 2) *
        (exp ℝ).subst (C (1 / 2 : ℝ) * X + C (1 / 6 : ℝ) * X ^ 2 + C (1 / 384 : ℝ) * X ^ 4))
  conv_rhs => rw [← hε, coeff_profile_series]
  change (Nat.card (Σ p : ↥(profileFiber R ε), ProfileLayout ε p.val ×
    Submodule (ZMod 2) (Fin R → ZMod 2)) : ℝ) = _
  rw [Nat.card_sigma, Nat.cast_sum]
  simp only [Nat.card_prod, Nat.cast_mul]
  simp_rw [card_profileLayout (R := R) (ε := ε) (hp := Subtype.property _), hdeg]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_coe_sort]
  ring

theorem configuration_count_ratio (hcount : SubgroupCountingAsymptotic) :
    Tendsto (fun n => (Nat.card (LabelledConfiguration (n / 2) (decide (n % 2 = 1))) : ℝ) /
      Nat.card (Subgroup (Equiv.Perm (Fin n)))) atTop (nhds 1) := by
  have h := hcount.inv₀ (by norm_num)
  simpa only [card_configuration_eq_benchmark, inv_div, inv_one] using h

end Erdos1162
end M32

section M42
namespace Erdos1162

theorem BinaryOrbitBlock.card_group {d k c : ℕ} {N : Subgroup (Equiv.Perm (Fin d))}
    (M : BinaryOrbitBlock d k c N) : Nat.card M.group = c * 2 ^ k := by
  have h := M.quotient.ker.card_mul_index
  rw [M.card_ker, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr M.quotient_surjective, Subgroup.card_top] at h
  change c * Nat.card (Fin k → ZMod 2) = _ at h
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod 2),
    ZMod.card] using h.symm

theorem profileOrbitType_eq_of_degree_card
    (M : ∀ i, BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
      (profileOrbitKernelCard i) (profileOrbitNormalizer i))
    {i j : Fin 6} (hd : profileOrbitDegree i = profileOrbitDegree j)
    (hc : Nat.card (M i).group = Nat.card (M j).group) : i = j := by
  rw [(M i).card_group, (M j).card_group] at hc
  have h : Function.Injective (fun t : Fin 6 =>
    (profileOrbitDegree t, profileOrbitKernelCard t * 2 ^ profileOrbitRank t)) := by decide
  exact h (Prod.ext hd hc)

theorem block_type_eq_of_conjugate
    (M : ∀ i, BinaryOrbitBlock (profileOrbitDegree i) (profileOrbitRank i)
      (profileOrbitKernelCard i) (profileOrbitNormalizer i))
    {i j : Fin 6} (e : Fin (profileOrbitDegree i) ≃ Fin (profileOrbitDegree j))
    (he : (M i).group.map e.permCongrHom.toMonoidHom = (M j).group) : i = j := by
  have hd : profileOrbitDegree i = profileOrbitDegree j := by
    simpa only [Nat.card_fin] using Nat.card_congr e
  have hc := congrArg (fun H : Subgroup (Equiv.Perm (Fin (profileOrbitDegree j))) =>
    Nat.card H) he
  change Nat.card ((M i).group.map _) = Nat.card (M j).group at hc
  rw [Subgroup.card_map_of_injective e.permCongrHom.injective] at hc
  exact profileOrbitType_eq_of_degree_card M hd hc

end Erdos1162
end M42

section M45
namespace Erdos1162

abbrev ProfileBlock (ε : Bool) (p : OrbitProfile) := Σ i : Fin 6, Fin (profileMultiplicity ε p i)

theorem profileOrbitRank_le_four (i : Fin 6) : profileOrbitRank i ≤ 4 := by
  fin_cases i <;> decide

variable {R : ℕ} {ε : Bool}

theorem card_profileBlock_le (p : ↥(profileFiber R ε)) :
    Nat.card (ProfileBlock ε p.val) ≤ R + 1 := by
  obtain ⟨⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩, hp⟩ := p
  obtain ⟨hs, hr⟩ := mem_profileFiber.mp hp
  simp only [ProfileBlock, Nat.card_sigma, Nat.card_fin]
  cases ε <;> cases s <;> simp_all [Fin.sum_univ_succ, profileMultiplicity, profileRank,
    lightDegree] <;> omega

abbrev ProfileCoordinate (ε : Bool) (p : OrbitProfile) :=
  Σ i : ProfileBlock ε p, Fin (profileOrbitRank i.1)

theorem card_profileCoordinate (p : ↥(profileFiber R ε)) :
    Fintype.card (ProfileCoordinate ε p.val) = R := by
  obtain ⟨⟨⟨⟨⟨b, v⟩, a⟩, e⟩, s⟩, hp⟩ := p
  obtain ⟨hs, hr⟩ := mem_profileFiber.mp hp
  simp only [ProfileCoordinate, ProfileBlock, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  cases ε <;> cases s <;> simp_all [Fin.sum_univ_succ, profileMultiplicity, profileOrbitRank,
    profileRank, lightDegree] <;> omega

noncomputable def configurationCoordinates (p : ↥(profileFiber R ε)) :
    (Fin R → ZMod 2) ≃ₗ[ZMod 2] ((i : ProfileBlock ε p.val) → Fin (profileOrbitRank i.1) → ZMod 2) :=
  let e := Fintype.equivFinOfCardEq (card_profileCoordinate p)
  { toFun := fun f i j => f (e ⟨i, j⟩)
    invFun := fun g k => g (e.symm k).1 (e.symm k).2
    left_inv := fun f => funext fun k => congrArg f (e.apply_symm_apply k)
    right_inv := fun g => by
      funext i j
      exact congrArg (fun x : ProfileCoordinate ε p.val => g x.1 x.2) (e.symm_apply_apply ⟨i, j⟩)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

noncomputable def configurationProjection (p : ↥(profileFiber R ε)) (i : ProfileBlock ε p.val) :
    (Fin R → ZMod 2) →ₗ[ZMod 2] (Fin (profileOrbitRank i.1) → ZMod 2) :=
  (LinearMap.proj i).comp (configurationCoordinates p).toLinearMap

theorem configurationProjection_surjective (p : ↥(profileFiber R ε)) (i : ProfileBlock ε p.val) :
    Function.Surjective (configurationProjection p i) := by
  classical
  intro v
  exact ⟨(configurationCoordinates p).symm (Function.update 0 i v),
    by simp [configurationProjection]⟩

noncomputable def configurationQuotientEquiv (p : ↥(profileFiber R ε)) :
    Multiplicative (Fin R → ZMod 2) ≃*
      ((i : ProfileBlock ε p.val) → Multiplicative (Fin (profileOrbitRank i.1) → ZMod 2)) where
  toFun := fun v i => Multiplicative.ofAdd (configurationProjection p i v.toAdd)
  invFun := fun w => Multiplicative.ofAdd ((configurationCoordinates p).symm (fun i => (w i).toAdd))
  left_inv := (configurationCoordinates p).left_inv
  right_inv := (configurationCoordinates p).right_inv
  map_mul' := fun v w => funext fun i => (configurationProjection p i).map_add v.toAdd w.toAdd

def ConfigurationFull (x : LabelledConfiguration R ε) : Prop :=
  ∀ i, x.2.2.map (configurationProjection x.1 i) = ⊤

end Erdos1162
end M45
