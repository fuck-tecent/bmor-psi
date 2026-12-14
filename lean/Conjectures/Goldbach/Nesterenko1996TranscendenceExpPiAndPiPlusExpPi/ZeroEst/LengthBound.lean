import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.OrderStep
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.ZeroEst.Generators
import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.DLength
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module

/-!
# Multiplicity–Length Bounds and Unmixedness for Nesterenko's Zero Estimate

This module proves the three algebraic length bounds needed for Nesterenko's D-lemma:
1. `length_quot_le_resultant_exp`: for admissible primes `𝔭 ≤ 𝔮` (`dim 𝔭 = m' + 1`, `dim 𝔮 = m'`)
   and homogeneous `Q ∉ 𝔭` with `Q ∈ 𝔮`, the local length of `(CoordRing 𝔭)_𝔮 / ⟨Q⟩` is at most
   the multiplicity `e` of `chowForm 𝔮` in `resultant 𝔭 Q`.
2. `isSMulRegular_mod_two_at_dim0`: elementary Macaulay unmixedness for `⟨F, Dtilde F⟩` in
   `(ℂ[z][x₁, x₂, x₃])_{𝔯_aff}` when `F` is irreducible, `Dtilde F ∉ ⟨F⟩`, and `Q` avoids all
   minimal primes of `⟨F, Dtilde F⟩` inside `𝔯_aff`.
3. `length_dim0_triple_le`: Euler-characteristic prime-filtration bound
   `length((S_𝔯) / ⟨F, Dtilde F, Q⟩) ≤ ∑_{𝔮_j ≤ 𝔯} e_j * c'_{j, 𝔯}`.
-/

namespace Nesterenko1996.ZeroEst

open MvPolynomial Nesterenko1996.ChowForm

section AbstractLengthTools

/-- Two-filtration cancellation lemma: if `M₁ ≤ M₂` are `A₀`-modules, `q : M₂ →ₗ[A₀] M₂` is
injective and maps `M₁` into `M₁`, and `M₂ ⧸ M₁` has finite `A₀`-length, then
`length(M₁ ⧸ q(M₁)) = length(M₂ ⧸ q(M₂))`! -/
lemma length_coker_eq_of_submodule_finite
    {A₀ M₂ : Type*} [CommRing A₀] [AddCommGroup M₂] [Module A₀ M₂]
    (M₁ : Submodule A₀ M₂) (q : M₂ →ₗ[A₀] M₂) (hq_inj : Function.Injective q)
    (hq_maps : ∀ x ∈ M₁, q x ∈ M₁)
    (hfin : Module.length A₀ (M₂ ⧸ M₁) ≠ ⊤) :
    let q₁ : M₁ →ₗ[A₀] M₁ :=
      { toFun := fun x => ⟨q x.1, hq_maps x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add q x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul q r x.1) }
    Module.length A₀ (M₁ ⧸ LinearMap.range q₁) = Module.length A₀ (M₂ ⧸ LinearMap.range q) := by
  intro q₁
  let N : Submodule A₀ M₂ := Submodule.map q M₁
  have hN_le_M1 : N ≤ M₁ := by
    rintro _ ⟨x, hx, rfl⟩; exact hq_maps x hx
  have hN_le_qM2 : N ≤ LinearMap.range q := by
    rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  -- Short exact sequence 1: `0 → M₁/N → M₂/N → M₂/M₁ → 0`
  have hlen1 : Module.length A₀ (M₂ ⧸ N) =
      Module.length A₀ (M₁ ⧸ LinearMap.range q₁) + Module.length A₀ (M₂ ⧸ M₁) := by
    let f1 : (M₁ ⧸ LinearMap.range q₁) →ₗ[A₀] (M₂ ⧸ N) :=
      Submodule.liftQ _ (N.mkQ.comp M₁.subtype) (by
        rintro x ⟨y, hy⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        refine ⟨y.1, y.2, congr_arg Subtype.val hy⟩)
    let g1 : (M₂ ⧸ N) →ₗ[A₀] (M₂ ⧸ M₁) := Submodule.factor hN_le_M1
    have hf1_inj : Function.Injective f1 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker] at hz
      change N.mkQ x.1 = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨y, hy, hyx⟩
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
    have hg1_surj : Function.Surjective g1 := Submodule.factor_surjective hN_le_M1
    have hex1 : Function.Exact f1 g1 := by
      intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      constructor
      · intro hker
        change M₁.mkQ x = 0 at hker
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
        exact ⟨Submodule.Quotient.mk ⟨x, hker⟩, rfl⟩
      · rintro ⟨w, hw⟩
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        rw [← hw]
        change M₁.mkQ y.1 = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact y.2
    exact Module.length_eq_add_of_exact f1 g1 hf1_inj hg1_surj hex1
  -- Short exact sequence 2: `0 → M₂/M₁ →[q] M₂/N → M₂/q(M₂) → 0`
  have hlen2 : Module.length A₀ (M₂ ⧸ N) =
      Module.length A₀ (M₂ ⧸ M₁) + Module.length A₀ (M₂ ⧸ LinearMap.range q) := by
    let f2 : (M₂ ⧸ M₁) →ₗ[A₀] (M₂ ⧸ N) :=
      Submodule.liftQ _ (N.mkQ.comp q) (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨x, hx, rfl⟩)
    let g2 : (M₂ ⧸ N) →ₗ[A₀] (M₂ ⧸ LinearMap.range q) := Submodule.factor hN_le_qM2
    have hf2_inj : Function.Injective f2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker] at hz
      change N.mkQ (q x) = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨y, hy, hyx⟩
      rw [Submodule.Quotient.mk_eq_zero]
      rwa [hq_inj hyx] at hy
    have hg2_surj : Function.Surjective g2 := Submodule.factor_surjective hN_le_qM2
    have hex2 : Function.Exact f2 g2 := by
      intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      constructor
      · intro hker
        change (LinearMap.range q).mkQ x = 0 at hker
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
        rcases hker with ⟨y, rfl⟩
        exact ⟨Submodule.Quotient.mk y, rfl⟩
      · rintro ⟨w, hw⟩
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        rw [← hw]
        change (LinearMap.range q).mkQ (q y) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨y, rfl⟩
    exact Module.length_eq_add_of_exact f2 g2 hf2_inj hg2_surj hex2
  have heq : Module.length A₀ (M₁ ⧸ LinearMap.range q₁) + Module.length A₀ (M₂ ⧸ M₁) =
      Module.length A₀ (M₂ ⧸ M₁) + Module.length A₀ (M₂ ⧸ LinearMap.range q) :=
    hlen1.symm.trans hlen2
  rw [add_comm (Module.length A₀ (M₂ ⧸ M₁))] at heq
  exact WithTop.add_right_cancel hfin heq

/-- Localizing a finite-length `A₀`-module `W` (which is also a `C`-module for an `A₀`-algebra `C`)
at any multiplicative submonoid `S ⊆ C` does not increase its `A₀`-length! -/
lemma length_localizedModule_le
    {A₀ C : Type*} [CommRing A₀] [CommRing C] [Algebra A₀ C]
    (S : Submonoid C) :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module C W] [Module A₀ W] [IsScalarTower A₀ C W],
      Module.length A₀ W ≤ (n : ENat) →
      Module.length A₀ (LocalizedModule S W) ≤ Module.length A₀ W := by
  intro n
  induction n with
  | zero =>
    intro W _ _ _ _ hle
    have h0 : Module.length A₀ W = 0 := le_antisymm hle zero_le
    have : Subsingleton W := Module.length_eq_zero_iff.mp h0
    have : Subsingleton (LocalizedModule S W) := by
      refine ⟨fun a b => ?_⟩
      induction a using LocalizedModule.induction_on with
      | h w₁ s₁ =>
        induction b using LocalizedModule.induction_on with
        | h w₂ s₂ =>
          rw [Subsingleton.elim w₁ 0, Subsingleton.elim w₂ 0]
          simp
    rw [Module.length_eq_zero, h0]
  | succ n ih =>
    intro W _ _ _ _ hle
    by_cases hsub : Subsingleton W
    · have := hsub
      have h0 : Module.length A₀ W = 0 := Module.length_eq_zero
      exact ih (by rw [h0]; exact zero_le)
    · rw [not_subsingleton_iff_nontrivial] at hsub
      have := hsub
      have hfinW : Module.length A₀ W ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top (n + 1)) hle
      have : IsArtinian A₀ W :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfinW)).2
      -- Find a minimal nonzero `C`-submodule `M₀ ≤ W` using `wellFounded_lt` on `Submodule A₀ W`!
      have hne_set : {N : Submodule C W | N ≠ ⊥}.Nonempty := ⟨⊤, top_ne_bot⟩
      let S_A0 : Set (Submodule A₀ W) := (fun N : Submodule C W => N.restrictScalars A₀) '' {N : Submodule C W | N ≠ ⊥}
      have hS_ne : S_A0.Nonempty := hne_set.image _
      have hwf : WellFounded ((· < ·) : Submodule A₀ W → Submodule A₀ W → Prop) :=
        wellFounded_lt
      let M_A0 := hwf.min S_A0 hS_ne
      have hM_mem : M_A0 ∈ S_A0 := hwf.min_mem S_A0 hS_ne
      rcases hM_mem with ⟨M₀, hM₀_ne, hM₀_eq⟩
      dsimp only at hM₀_eq
      have hM₀_min : ∀ N : Submodule C W, N ≤ M₀ → N = ⊥ ∨ N = M₀ := by
        intro N hNle
        by_cases hNbot : N = ⊥
        · exact Or.inl hNbot
        · right
          have hN_in : N.restrictScalars A₀ ∈ S_A0 := ⟨N, hNbot, rfl⟩
          have hnotlt : ¬ N.restrictScalars A₀ < M₀.restrictScalars A₀ := fun hlt => by
            rw [hM₀_eq] at hlt
            exact hwf.not_lt_min S_A0 hN_in hlt
          have hle_A0 : N.restrictScalars A₀ ≤ M₀.restrictScalars A₀ := hNle
          by_contra hne
          have hne_A0 : N.restrictScalars A₀ ≠ M₀.restrictScalars A₀ := fun h =>
            hne (by ext x; exact SetLike.ext_iff.mp h x)
          exact hnotlt (lt_of_le_of_ne hle_A0 hne_A0)
      -- Short exact sequence `0 → M₀ → W → W/M₀ → 0` gives `length(W) = length(M₀) + length(W/M₀)`
      have hlen_W : Module.length A₀ W = Module.length A₀ M₀ + Module.length A₀ (W ⧸ M₀) := by
        let f := M₀.subtype.restrictScalars A₀
        let g := M₀.mkQ.restrictScalars A₀
        exact Module.length_eq_add_of_exact f g Subtype.val_injective (Submodule.mkQ_surjective M₀)
          (fun x => by
            constructor
            · intro hx
              have hx' : x ∈ M₀ := (Submodule.Quotient.mk_eq_zero M₀).mp hx
              exact ⟨⟨x, hx'⟩, rfl⟩
            · rintro ⟨⟨y, hy⟩, rfl⟩
              exact (Submodule.Quotient.mk_eq_zero M₀).mpr hy)
      have hM₀_pos : 0 < Module.length A₀ M₀ := by
        rw [Module.length_pos_iff, nontrivial_iff]
        obtain ⟨x, hxM, hx0⟩ : ∃ x ∈ M₀, x ≠ 0 := by
          by_contra h; push Not at h
          exact hM₀_ne ((Submodule.eq_bot_iff M₀).mpr h)
        exact ⟨⟨x, hxM⟩, 0, fun heq => hx0 (congr_arg Subtype.val heq)⟩
      have hQ_le : Module.length A₀ (W ⧸ M₀) ≤ (n : ENat) := by
        have h1 : (1 : ENat) ≤ Module.length A₀ M₀ := Order.one_le_iff_pos.mpr hM₀_pos
        have h2 : (1 : ENat) + Module.length A₀ (W ⧸ M₀) ≤ (n : ENat) + 1 := by
          calc (1 : ENat) + Module.length A₀ (W ⧸ M₀)
              ≤ Module.length A₀ M₀ + Module.length A₀ (W ⧸ M₀) := add_le_add_left h1 _
            _ = Module.length A₀ W := hlen_W.symm
            _ ≤ (n + 1 : ℕ) := hle
            _ = (n : ENat) + 1 := by push_cast; rfl
        rw [add_comm (1 : ENat)] at h2
        exact ENat.add_le_add_iff_right (ENat.natCast_ne_top 1) |>.mp h2
      have hIH := ih hQ_le
      -- Short exact sequence of localizations `0 → S⁻¹ M₀ → S⁻¹ W → S⁻¹ (W/M₀) → 0`
      let fS : LocalizedModule S M₀ →ₗ[A₀] LocalizedModule S W :=
        (LocalizedModule.map S M₀.subtype).restrictScalars A₀
      let gS : LocalizedModule S W →ₗ[A₀] LocalizedModule S (W ⧸ M₀) :=
        (LocalizedModule.map S M₀.mkQ).restrictScalars A₀
      have hfS_inj : Function.Injective fS := by
        intro a b hab
        induction a using LocalizedModule.induction_on with
        | h x₁ s₁ =>
          induction b using LocalizedModule.induction_on with
          | h x₂ s₂ =>
            dsimp only [fS, LinearMap.coe_restrictScalars] at hab
            rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.mk_eq] at hab
            rw [LocalizedModule.mk_eq]
            rcases hab with ⟨u, hu⟩
            exact ⟨u, Subtype.ext hu⟩
      have hgS_surj : Function.Surjective gS := by
        intro y
        induction y using LocalizedModule.induction_on with
        | h q s =>
          obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective M₀ q
          refine ⟨LocalizedModule.mk w s, ?_⟩
          dsimp only [gS, LinearMap.coe_restrictScalars]
          rw [LocalizedModule.map_mk]
      have hexS : Function.Exact fS gS := by
        intro z
        induction z using LocalizedModule.induction_on with
        | h w s =>
          constructor
          · intro h0
            dsimp only [gS, LinearMap.coe_restrictScalars] at h0
            rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (S := S) (1 : S),
              LocalizedModule.mk_eq] at h0
            rcases h0 with ⟨u, hu⟩
            simp only [one_smul, smul_zero] at hu
            have huw : (u : C) • w ∈ M₀ := by
              rw [← Submodule.Quotient.mk_eq_zero]
              have hu' : M₀.mkQ ((u : C) • w) = 0 := by
                rw [map_smul]
                exact hu
              exact hu'
            refine ⟨LocalizedModule.mk ⟨(u : C) • w, huw⟩ (u * s), ?_⟩
            dsimp only [fS, LinearMap.coe_restrictScalars]
            rw [LocalizedModule.map_mk, Submodule.subtype_apply, LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            rw [one_smul, one_smul]
            change (s : C) • (u : C) • w = ((u * s : S) : C) • w
            rw [Submonoid.coe_mul, mul_comm, mul_smul]
          · rintro ⟨a, ha⟩
            rw [← ha]
            induction a using LocalizedModule.induction_on with
            | h x t =>
              dsimp only [fS, gS, LinearMap.coe_restrictScalars]
              rw [LocalizedModule.map_mk, LocalizedModule.map_mk, Submodule.subtype_apply,
                Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M₀).mpr x.2, LocalizedModule.zero_mk]
      have hlen_SW : Module.length A₀ (LocalizedModule S W) =
          Module.length A₀ (LocalizedModule S M₀) + Module.length A₀ (LocalizedModule S (W ⧸ M₀)) :=
        Module.length_eq_add_of_exact fS gS hfS_inj hgS_surj hexS
      -- Bound `Module.length A₀ (LocalizedModule S M₀) ≤ Module.length A₀ M₀` by minimality of `M₀`!
      have hlen_SM0 : Module.length A₀ (LocalizedModule S M₀) ≤ Module.length A₀ M₀ := by
        by_cases hkill : ∃ s : S, ∀ x : M₀, (s : C) • x = 0
        · rcases hkill with ⟨s, hs⟩
          have : Subsingleton (LocalizedModule S M₀) := by
            refine ⟨fun a b => ?_⟩
            induction a using LocalizedModule.induction_on with
            | h x₁ t₁ =>
              induction b using LocalizedModule.induction_on with
              | h x₂ t₂ =>
                rw [LocalizedModule.mk_eq]
                refine ⟨s, ?_⟩
                change (s : C) • (t₂ : C) • x₁ = (s : C) • (t₁ : C) • x₂
                rw [smul_comm (s : C) (t₂ : C), hs x₁, smul_zero, smul_comm (s : C) (t₁ : C),
                  hs x₂, smul_zero]
          rw [Module.length_eq_zero]; exact zero_le
        · push Not at hkill
          -- Every `s ∈ S` acts bijectively on `M₀`, so `M₀ ≃ₗ[A₀] LocalizedModule S M₀`!
          have hbij : ∀ s : S, Function.Bijective (fun x : M₀ => (s : C) • x) := fun s => by
            let sm : M₀ →ₗ[C] M₀ := LinearMap.lsmul C M₀ (s : C)
            have hker : LinearMap.ker sm = ⊥ := by
              let K : Submodule C W := Submodule.map M₀.subtype (LinearMap.ker sm)
              have hKle : K ≤ M₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
              rcases hM₀_min K hKle with hbot | htop
              · rw [Submodule.eq_bot_iff]; intro x hx
                have : x.1 ∈ K := ⟨x, hx, rfl⟩
                rw [hbot, Submodule.mem_bot] at this
                exact Subtype.ext this
              · exfalso
                obtain ⟨x, hx⟩ := hkill s
                have hxK : x.1 ∈ K := by rw [htop]; exact x.2
                rcases hxK with ⟨y, hy, hyx⟩
                have hxy : y = x := Subtype.ext hyx
                rw [hxy] at hy
                exact hx hy
            have hrng : LinearMap.range sm = ⊤ := by
              let R : Submodule C W := Submodule.map M₀.subtype (LinearMap.range sm)
              have hRle : R ≤ M₀ := by rintro _ ⟨x, _, rfl⟩; exact x.2
              rcases hM₀_min R hRle with hbot | htop
              · exfalso
                obtain ⟨x, hx⟩ := hkill s
                have hsm_mem : (sm x).1 ∈ R := ⟨sm x, ⟨x, rfl⟩, rfl⟩
                rw [hbot, Submodule.mem_bot] at hsm_mem
                exact hx (Subtype.ext hsm_mem)
              · rw [Submodule.eq_top_iff']; intro x
                have hxR : x.1 ∈ R := by rw [htop]; exact x.2
                rcases hxR with ⟨y, ⟨z, rfl⟩, hyx⟩
                exact ⟨z, Subtype.ext hyx⟩
            exact ⟨LinearMap.ker_eq_bot.mp hker, LinearMap.range_eq_top.mp hrng⟩
          let ιM : M₀ →ₗ[A₀] LocalizedModule S M₀ :=
            (LocalizedModule.mkLinearMap S M₀).restrictScalars A₀
          have hιM_bij : Function.Bijective ιM := by
            constructor
            · intro x y hxy
              change LocalizedModule.mk x 1 = LocalizedModule.mk y 1 at hxy
              rw [LocalizedModule.mk_eq] at hxy
              rcases hxy with ⟨u, hu⟩
              simp only [one_smul] at hu
              exact (hbij u).1 hu
            · intro z
              induction z using LocalizedModule.induction_on with
              | h x s =>
                obtain ⟨y, hy⟩ := (hbij s).2 x
                refine ⟨y, ?_⟩
                change LocalizedModule.mk y 1 = LocalizedModule.mk x s
                rw [LocalizedModule.mk_eq]
                exact ⟨1, by simp only [one_smul]; exact hy⟩
          rw [(LinearEquiv.ofBijective ιM hιM_bij).length_eq]
      rw [hlen_SW, hlen_W]
      exact add_le_add hlen_SM0 hIH

/-- Determinant of a matrix whose rows other than `i₀` are diagonal equals the product of its
diagonal entries. -/
lemma det_eq_prod_diag_of_row_diag {A : Type*} [CommRing A] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) A) (i₀ : Fin d)
    (hdiag : ∀ i : Fin d, i ≠ i₀ → ∀ j : Fin d, j ≠ i → M i j = 0) :
    M.det = ∏ i : Fin d, M i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
  · simp
  · intro σ _ hσ1
    -- If `∀ i ≠ i₀, σ⁻¹ i = i`, then `σ⁻¹ i₀ = i₀` by injectivity, so `σ = 1`!
    have hex : ∃ i : Fin d, i ≠ i₀ ∧ σ⁻¹ i ≠ i := by
      by_contra hall; push Not at hall
      apply hσ1
      ext j
      have hinv : ∀ i : Fin d, σ⁻¹ i = i := fun i => by
        by_cases hi : i = i₀
        · subst hi
          by_contra hne
          have h1 := hall (σ⁻¹ i) hne
          exact hne (σ⁻¹.injective h1)
        · exact hall i hi
      have := congr_arg σ (hinv j)
      change σ (σ.symm j) = σ j at this
      rw [σ.apply_symm_apply] at this
      exact congr_arg Fin.val this.symm
    obtain ⟨i, hi_ne, hinv_ne⟩ := hex
    set j := σ⁻¹ i
    have hσj : σ j = i := σ.apply_symm_apply i
    have hM0 : M (σ j) j = 0 := hdiag (σ j) (hσj.symm ▸ hi_ne) j (hσj.symm ▸ hinv_ne)
    rw [Finset.prod_eq_zero (f := fun k => M (σ k) k) (Finset.mem_univ j) hM0, smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Determinant–length theorem over a DVR `A₀` with uniformizer `ϖ`: for any endomorphism
`T : (Fin d → A₀) →ₗ[A₀] (Fin d → A₀)` with `det T ≠ 0` and `ϖ ^ (n + 1) ∤ det T`,
`Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range T) ≤ n`! -/
lemma length_coker_det_of_dvr
    {A₀ : Type*} [CommRing A₀] [IsDomain A₀] [IsDiscreteValuationRing A₀]
    {ϖ : A₀} (hϖ : Irreducible ϖ) {d : ℕ} :
    ∀ (n : ℕ) (T : (Fin d → A₀) →ₗ[A₀] (Fin d → A₀)),
      LinearMap.det T ≠ 0 → ¬ (ϖ ^ (n + 1) ∣ LinearMap.det T) →
      Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range T) ≤ (n : ENat) := by
  classical
  have hmax_eq : IsLocalRing.maximalIdeal A₀ = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hspan_max : (Ideal.span ({ϖ} : Set A₀)).IsMaximal :=
    hmax_eq ▸ IsLocalRing.maximalIdeal.isMaximal A₀
  have hunit_of_not_dvd : ∀ a : A₀, a ≠ 0 → ¬ (ϖ ∣ a) → IsUnit a := fun a ha hndvd => by
    obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    rcases k with _ | k
    · simp
    · exfalso; exact hndvd ⟨(u : A₀) * ϖ ^ k, by rw [pow_succ]; ring⟩
  have hlen_zero_of_unit : ∀ T : (Fin d → A₀) →ₗ[A₀] (Fin d → A₀),
      IsUnit (LinearMap.det T) →
      Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range T) = 0 := fun T hdet => by
    have hsurj : Function.Surjective T := by
      let M : Matrix (Fin d) (Fin d) A₀ := LinearMap.toMatrix' T
      have hM_det : IsUnit M.det := by rwa [LinearMap.det_toMatrix']
      obtain ⟨u, hu⟩ := hM_det
      intro y
      refine ⟨(u⁻¹ : A₀ˣ).1 • M.adjugate.mulVec y, ?_⟩
      have hT : ∀ x, T x = M.mulVec x := fun x => by
        rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rw [hT, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, ← hu, Units.inv_mul, one_smul]
    have hrng : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrng]
    have : Subsingleton ((Fin d → A₀) ⧸ (⊤ : Submodule A₀ (Fin d → A₀))) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.length_eq_zero
  intro n
  induction n with
  | zero =>
    intro T hdet0 hndvd
    rw [pow_one] at hndvd
    rw [hlen_zero_of_unit T (hunit_of_not_dvd _ hdet0 hndvd)]
    exact zero_le
  | succ n ih =>
    intro T hdet0 hndvd
    by_cases hdvd : ϖ ∣ LinearMap.det T
    · -- Reduce `M = toMatrix' T` mod `ϖ` over the field `k = A₀ ⧸ Ideal.span {ϖ}`
      have : Ideal.IsMaximal (Ideal.span ({ϖ} : Set A₀)) := hspan_max
      let k := A₀ ⧸ Ideal.span ({ϖ} : Set A₀)
      let π : A₀ →+* k := Ideal.Quotient.mk (Ideal.span {ϖ})
      let M : Matrix (Fin d) (Fin d) A₀ := LinearMap.toMatrix' T
      have hM_det_eq : M.det = LinearMap.det T := LinearMap.det_toMatrix' T
      let Mbar : Matrix (Fin d) (Fin d) k := M.map π
      have hMbar_det : Mbar.det = 0 := by
        rw [show Mbar.det = π M.det from (RingHom.map_det π M).symm, hM_det_eq]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd)
      have hMT_det : Mbar.transpose.det = 0 := by rw [Matrix.det_transpose, hMbar_det]
      obtain ⟨vbar, hvbar_ne, hvbar_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMT_det
      have hex_i0 : ∃ i₀ : Fin d, vbar i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hvbar_ne (funext h)
      obtain ⟨i₀, hi₀_ne⟩ := hex_i0
      let v : Fin d → A₀ := fun i => Quotient.out (vbar i)
      have hv_π : ∀ i : Fin d, π (v i) = vbar i := fun i => Quotient.out_eq (vbar i)
      have hvi0_ndvd : ¬ (ϖ ∣ v i₀) := fun h =>
        hi₀_ne (by rw [← hv_π i₀]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h))
      have hvi0_ne : v i₀ ≠ 0 := fun h => hvi0_ndvd (by rw [h]; exact dvd_zero ϖ)
      obtain ⟨u, hu⟩ := hunit_of_not_dvd (v i₀) hvi0_ne hvi0_ndvd
      -- Elementary invertible linear map `E : (Fin d → A₀) ≃ₗ[A₀] (Fin d → A₀)`
      let Efun : (Fin d → A₀) → (Fin d → A₀) := fun x i =>
        if i = i₀ then ∑ j : Fin d, v j * x j else x i
      let Einv : (Fin d → A₀) → (Fin d → A₀) := fun y i =>
        if i = i₀ then (u⁻¹ : A₀ˣ).1 * (y i₀ - ∑ j ∈ Finset.univ.erase i₀, v j * y j) else y i
      have hE_lin : ∀ (a b : A₀) (x y : Fin d → A₀),
          Efun (a • x + b • y) = a • Efun x + b • Efun y := fun a b x y => by
        ext i; dsimp only [Efun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        · rfl
      have hE_left : Function.LeftInverse Einv Efun := fun x => by
        ext i; dsimp only [Einv, Efun]
        by_cases hi : i = i₀
        · subst hi
          rw [ite_eq_left rfl, ite_eq_left rfl]
          have hsum : ∑ j ∈ Finset.univ.erase i, v j * (if j = i then ∑ r : Fin d, v r * x r else x j) =
              ∑ j ∈ Finset.univ.erase i, v j * x j :=
            Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
          rw [hsum, ← Finset.add_sum_erase Finset.univ (fun j => v j * x j) (Finset.mem_univ i), add_sub_cancel_right,
            ← mul_assoc, ← hu, Units.inv_mul, one_mul]
        · rw [ite_eq_right hi, ite_eq_right hi]
      have hE_right : Function.RightInverse Einv Efun := fun y => by
        ext i; dsimp only [Einv, Efun]
        by_cases hi : i = i₀
        · subst hi
          rw [ite_eq_left rfl]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hsum : ∑ j ∈ Finset.univ.erase i,
              v j * (if j = i then (u⁻¹ : A₀ˣ).1 * (y i - ∑ r ∈ Finset.univ.erase i, v r * y r) else y j) =
              ∑ j ∈ Finset.univ.erase i, v j * y j :=
            Finset.sum_congr rfl fun j hj => by rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
          rw [ite_eq_left rfl, hsum, ← mul_assoc, ← hu, Units.mul_inv, one_mul, sub_add_cancel]
        · rw [ite_eq_right hi, ite_eq_right hi]
      let E : (Fin d → A₀) ≃ₗ[A₀] (Fin d → A₀) :=
        { toFun := Efun
          invFun := Einv
          map_add' := fun x y => by simpa using hE_lin 1 1 x y
          map_smul' := fun a x => by simpa using hE_lin a 0 x 0
          left_inv := hE_left
          right_inv := hE_right }
      -- Compute `det E = v i₀`
      have hE_det : LinearMap.det E.toLinearMap = v i₀ := by
        rw [← LinearMap.det_toMatrix']
        have hM_E : ∀ i j, LinearMap.toMatrix' E.toLinearMap i j =
            if i = i₀ then v j else if i = j then 1 else 0 := fun i j => by
          rw [LinearMap.toMatrix'_apply]
          change Efun (Pi.single j (1 : A₀)) i = _
          dsimp only [Efun]
          by_cases hi : i = i₀
          · rw [ite_eq_left hi, ite_eq_left hi]
            rw [Finset.sum_eq_single j]
            · simp [Pi.single_eq_same]
            · intro r _ hr; simp [Pi.single_eq_of_ne hr]
            · intro h; exact (h (Finset.mem_univ j)).elim
          · rw [ite_eq_right hi, ite_eq_right hi]
            by_cases hij : i = j
            · subst hij; rw [ite_eq_left rfl, Pi.single_eq_same]
            · rw [ite_eq_right hij, Pi.single_eq_of_ne hij]
        rw [det_eq_prod_diag_of_row_diag _ i₀ (fun i hi j hj => by rw [hM_E, ite_eq_right hi, ite_eq_right hj.symm])]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hM_E, ite_eq_left rfl]
        have hprod1 : ∏ i ∈ Finset.univ.erase i₀, LinearMap.toMatrix' E.toLinearMap i i = 1 :=
          Finset.prod_eq_one fun i hi => by rw [hM_E, ite_eq_right (Finset.ne_of_mem_erase hi), ite_eq_left rfl]
        rw [hprod1, mul_one]
      -- Row `i₀` of `E ∘ T` is divisible by `ϖ`, so `E ∘ T = D_ϖ ∘ T'`!
      have hET_dvd : ∀ x : Fin d → A₀, ϖ ∣ E (T x) i₀ := fun x => by
        rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
        change π (E (T x) i₀) = 0
        rw [show E (T x) i₀ = ∑ j : Fin d, v j * T x j by simp [E, Efun]]
        have hTx : ∀ j, T x j = M.mulVec x j := fun j => by
          simp [M]
        simp_rw [hTx, map_sum, map_mul, hv_π]
        have hmul : ∀ j, π (M.mulVec x j) = ∑ c : Fin d, Mbar j c * π (x c) := fun j => by
          simp [Matrix.mulVec, dotProduct, Mbar]
        simp_rw [hmul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun c _ => ?_
        have hcol : ∑ j : Fin d, vbar j * (Mbar j c * π (x c)) =
            (Mbar.transpose.mulVec vbar c) * π (x c) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcol, congr_fun hvbar_mul c, Pi.zero_apply, zero_mul]
      -- Construct `D_ϖ` and `T'` via `LinearMap.toMatrix'`!
      let Dϖ : (Fin d → A₀) →ₗ[A₀] (Fin d → A₀) :=
        { toFun := fun x i => if i = i₀ then ϖ * x i else x i
          map_add' := fun x y => by ext i; dsimp only [Pi.add_apply]; split_ifs <;> ring
          map_smul' := fun a x => by ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
      have hDϖ_det : LinearMap.det Dϖ = ϖ := by
        rw [← LinearMap.det_toMatrix']
        have hM_D : ∀ i j, LinearMap.toMatrix' Dϖ i j =
            if i = j then (if i = i₀ then ϖ else 1) else 0 := fun i j => by
          rw [LinearMap.toMatrix'_apply]
          change (if i = i₀ then ϖ * (Pi.single j (1 : A₀) : Fin d → A₀) i else (Pi.single j (1 : A₀) : Fin d → A₀) i) = _
          by_cases hij : i = j
          · subst hij; simp [Pi.single_eq_same]
          · simp [hij]
        rw [det_eq_prod_diag_of_row_diag _ i₀ (fun i _ j hj => by rw [hM_D, ite_eq_right hj.symm])]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hM_D, ite_eq_left rfl, ite_eq_left rfl]
        have hprod1 : ∏ i ∈ Finset.univ.erase i₀, LinearMap.toMatrix' Dϖ i i = 1 :=
          Finset.prod_eq_one fun i hi => by rw [hM_D, ite_eq_left rfl, ite_eq_right (Finset.ne_of_mem_erase hi)]
        rw [hprod1, mul_one]
      have hDϖ_inj : Function.Injective Dϖ := fun x y hxy => by
        ext i
        have hi := congr_fun hxy i
        change (if i = i₀ then ϖ * x i else x i) = (if i = i₀ then ϖ * y i else y i) at hi
        split_ifs at hi
        · exact mul_left_cancel₀ hϖ.ne_zero hi
        · exact hi
      let M' : Matrix (Fin d) (Fin d) A₀ := fun i c =>
        if i = i₀ then Classical.choose (hET_dvd (Pi.single c 1))
        else E (T (Pi.single c 1)) i
      let T' : (Fin d → A₀) →ₗ[A₀] (Fin d → A₀) := Matrix.toLin' M'
      have hcomp : E.toLinearMap.comp T = Dϖ.comp T' := by
        apply LinearMap.pi_ext'
        intro c
        ext i
        change E (T (Pi.single c 1)) i = Dϖ (M'.mulVec (Pi.single c 1)) i
        have hcol : M'.mulVec (Pi.single c 1) = fun j => M' j c := by
          ext j
          rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
          · simp [Pi.single_eq_same]
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro h; exact (h (Finset.mem_univ c)).elim
        rw [hcol]
        change E (T (Pi.single c 1)) i = if i = i₀ then ϖ * M' i c else M' i c
        dsimp only [M']
        split_ifs with hi
        · subst hi; exact Classical.choose_spec (hET_dvd (Pi.single c 1))
        · rfl
      -- Compare determinants: `v i₀ * det T = ϖ * det T'`
      have hdet_eq : v i₀ * LinearMap.det T = ϖ * LinearMap.det T' := by
        have h1 := congr_arg LinearMap.det hcomp
        rw [LinearMap.det_comp, LinearMap.det_comp, hE_det, hDϖ_det] at h1
        exact h1
      have hdetT'_ne : LinearMap.det T' ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at hdet_eq
        exact mul_ne_zero hvi0_ne hdet0 hdet_eq
      have hdetT'_ndvd : ¬ (ϖ ^ (n + 1) ∣ LinearMap.det T') := fun ⟨q, hq⟩ => by
        apply hndvd
        refine ⟨(u⁻¹ : A₀ˣ).1 * q, ?_⟩
        have h1 : v i₀ * LinearMap.det T = ϖ ^ (n + 2) * q := by
          rw [hdet_eq, hq, pow_succ']; ring
        have h2 := congr_arg ((u⁻¹ : A₀ˣ).1 * ·) h1
        rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at h2
        rw [h2]; ring
      have hIH : Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range T') ≤ (n : ENat) :=
        ih T' hdetT'_ne hdetT'_ndvd
      -- Compute `length ((Fin d → A₀) ⧸ range (Dϖ ∘ T')) ≤ n + 1` via short exact sequence!
      have hrng_le : LinearMap.range (Dϖ.comp T') ≤ LinearMap.range Dϖ := by
        rintro _ ⟨x, rfl⟩; exact ⟨T' x, rfl⟩
      let fD : ((Fin d → A₀) ⧸ LinearMap.range T') →ₗ[A₀] ((Fin d → A₀) ⧸ LinearMap.range (Dϖ.comp T')) :=
        Submodule.liftQ _ ((LinearMap.range (Dϖ.comp T')).mkQ.comp Dϖ) (by
          rintro _ ⟨x, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨x, rfl⟩)
      let gD : ((Fin d → A₀) ⧸ LinearMap.range (Dϖ.comp T')) →ₗ[A₀] ((Fin d → A₀) ⧸ LinearMap.range Dϖ) :=
        Submodule.factor hrng_le
      have hfD_inj : Function.Injective fD := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rw [LinearMap.mem_ker] at hz
        change (LinearMap.range (Dϖ.comp T')).mkQ (Dϖ x) = 0 at hz
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
        rcases hz with ⟨y, hy⟩
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨y, hDϖ_inj hy⟩
      have hexD : Function.Exact fD gD := by
        intro z
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        constructor
        · intro h0
          change (LinearMap.range Dϖ).mkQ x = 0 at h0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
          rcases h0 with ⟨y, rfl⟩
          exact ⟨Submodule.Quotient.mk y, rfl⟩
        · rintro ⟨w, hw⟩
          rw [← hw]
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
          change (LinearMap.range Dϖ).mkQ (Dϖ y) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact ⟨y, rfl⟩
      have hlen_DT' : Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range (Dϖ.comp T')) =
          Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range T') +
            Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range Dϖ) :=
        Module.length_eq_add_of_exact fD gD hfD_inj (Submodule.factor_surjective hrng_le) hexD
      -- Show `(Fin d → A₀) ⧸ LinearMap.range Dϖ ≃ₗ[A₀] A₀ ⧸ Ideal.span {ϖ}` has length `1`!
      have hlen_Dϖ : Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range Dϖ) = 1 := by
        let proj : (Fin d → A₀) →ₗ[A₀] (A₀ ⧸ Ideal.span ({ϖ} : Set A₀)) :=
          (Ideal.Quotient.mkₐ A₀ (Ideal.span ({ϖ} : Set A₀))).toLinearMap.comp (LinearMap.proj i₀)
        let eQ : ((Fin d → A₀) ⧸ LinearMap.range Dϖ) →ₗ[A₀] (A₀ ⧸ Ideal.span ({ϖ} : Set A₀)) :=
          Submodule.liftQ _ proj (by
            rintro _ ⟨x, rfl⟩
            rw [LinearMap.mem_ker]
            change Ideal.Quotient.mk (Ideal.span {ϖ}) (if i₀ = i₀ then ϖ * x i₀ else x i₀) = 0
            rw [ite_eq_left rfl, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_span_singleton.mpr ⟨x i₀, rfl⟩)
        have heQ_bij : Function.Bijective eQ := by
          constructor
          · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro z hz
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
            rw [LinearMap.mem_ker] at hz
            change Ideal.Quotient.mk (Ideal.span {ϖ}) (x i₀) = 0 at hz
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hz
            rcases hz with ⟨q, hq⟩
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨fun i => if i = i₀ then q else x i, ?_⟩
            ext i; change (if i = i₀ then ϖ * (if i = i₀ then q else x i) else if i = i₀ then q else x i) = x i
            split_ifs with hi
            · subst hi; exact hq.symm
            · rfl
          · intro y
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
            refine ⟨Submodule.Quotient.mk (Pi.single i₀ a), ?_⟩
            change Ideal.Quotient.mk (Ideal.span {ϖ}) ((Pi.single i₀ a : Fin d → A₀) i₀) = _
            rw [Pi.single_eq_same]
        rw [(LinearEquiv.ofBijective eQ heQ_bij).length_eq,
          show Ideal.span ({ϖ} : Set A₀) = IsLocalRing.maximalIdeal A₀ ^ 1 by rw [pow_one, hmax_eq],
          IsDiscreteValuationRing.length_quotient_pow_maximalIdeal A₀ 1]
        rfl
      -- Finally `E` induces `(Fin d → A₀) ⧸ range T ≃ₗ[A₀] (Fin d → A₀) ⧸ range (E ∘ T)`!
      let eE : ((Fin d → A₀) ⧸ LinearMap.range T) ≃ₗ[A₀]
          ((Fin d → A₀) ⧸ LinearMap.range (E.toLinearMap.comp T)) :=
        Submodule.quotEquivOfEq _ _ (by rfl) |>.trans <|
          LinearEquiv.ofBijective
            (Submodule.liftQ _ ((LinearMap.range (E.toLinearMap.comp T)).mkQ.comp E.toLinearMap) (by
              rintro _ ⟨x, rfl⟩
              rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                Submodule.Quotient.mk_eq_zero]
              exact ⟨x, rfl⟩))
            ⟨by
              rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
              intro z hz
              obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
              rw [LinearMap.mem_ker] at hz
              change (LinearMap.range (E.toLinearMap.comp T)).mkQ (E x) = 0 at hz
              rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
              rcases hz with ⟨y, hy⟩
              rw [Submodule.Quotient.mk_eq_zero]
              exact ⟨y, E.injective hy⟩,
            by
              intro z
              obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
              exact ⟨Submodule.Quotient.mk (E.symm y), by
                change (LinearMap.range (E.toLinearMap.comp T)).mkQ (E (E.symm y)) = _
                rw [E.apply_symm_apply]; rfl⟩⟩
      rw [eE.length_eq, hcomp, hlen_DT', hlen_Dϖ]
      calc Module.length A₀ ((Fin d → A₀) ⧸ LinearMap.range T') + 1
          ≤ (n : ENat) + 1 := add_le_add hIH le_rfl
        _ = ((n + 1 : ℕ) : ENat) := by push_cast; rfl
    · rw [hlen_zero_of_unit T (hunit_of_not_dvd _ hdet0 hdvd)]
      exact zero_le

/-- Localization of a UFD `R` at a height-1 prime `Ideal.span {p}` (for irreducible `p`) is a DVR
with uniformizer `algebraMap R _ p`, preserving non-divisibility by `p ^ (n + 1)`. -/
lemma isDiscreteValuationRing_atPrime_span_irreducible
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {p : R} (hp : Irreducible p) :
    let 𝔓 : Ideal R := Ideal.span {p}
    haveI : 𝔓.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
    let A₀ := Localization.AtPrime 𝔓
    IsDiscreteValuationRing A₀ ∧
    Irreducible (algebraMap R A₀ p) ∧
    (∀ (a : R) (n : ℕ), ¬ (p ^ (n + 1) ∣ a) →
      ¬ ((algebraMap R A₀ p) ^ (n + 1) ∣ algebraMap R A₀ a)) := by
  classical
  let 𝔓 : Ideal R := Ideal.span {p}
  have h𝔓_prime : 𝔓.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp.prime
  have : 𝔓.IsPrime := h𝔓_prime
  let A₀ := Localization.AtPrime 𝔓
  have hι_inj : Function.Injective (algebraMap R A₀) :=
    IsLocalization.injective A₀ (Ideal.primeCompl_le_nonZeroDivisors 𝔓)
  have hfact : ∀ a : R, a ≠ 0 → ∃ (k : ℕ) (b : R), ¬ (p ∣ b) ∧ a = b * p ^ k := by
    intro a ha
    have hex : ∃ n : ℕ, ¬ (p ^ (n + 1) ∣ a) := by
      let : NormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
      refine ⟨(UniqueFactorizationMonoid.normalizedFactors a).card + 1, fun hdvd => ?_⟩
      have hcard := Multiset.card_le_card
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero _ hp.ne_zero) ha).mp hdvd)
      have hp_pow : (UniqueFactorizationMonoid.normalizedFactors (p ^ ((UniqueFactorizationMonoid.normalizedFactors a).card + 1 + 1))).card =
          (UniqueFactorizationMonoid.normalizedFactors a).card + 1 + 1 := by
        rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.card_nsmul,
          UniqueFactorizationMonoid.normalizedFactors_irreducible hp, Multiset.card_singleton, mul_one]
      omega
    let k := Nat.find hex
    have hk_ndvd : ¬ (p ^ (k + 1) ∣ a) := Nat.find_spec hex
    have hk_dvd : p ^ k ∣ a := by
      rcases hk_eq : k with _ | k'
      · simp
      · by_contra hnd
        exact Nat.find_min hex (show k' < k by omega) hnd
    rcases hk_dvd with ⟨b, hb⟩
    refine ⟨k, b, ?_, by rw [hb, mul_comm]⟩
    intro hpb
    rcases hpb with ⟨c, rfl⟩
    exact hk_ndvd ⟨c, by rw [hb, pow_succ]; ring⟩
  have hϖ_ne : algebraMap R A₀ p ≠ 0 := fun h0 => hp.ne_zero (hι_inj (h0.trans (map_zero _).symm))
  have hϖ_not_unit : ¬ IsUnit (algebraMap R A₀ p) := by
    intro hu
    have hmem : algebraMap R A₀ p ∈ IsLocalRing.maximalIdeal A₀ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self p)
    exact (IsLocalRing.maximalIdeal.isMaximal A₀).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hmem hu)
  have hϖ_irr : Irreducible (algebraMap R A₀ p) := by
    refine ⟨hϖ_not_unit, fun x y hxy => ?_⟩
    obtain ⟨⟨a₁, s₁⟩, hx⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl x
    obtain ⟨⟨a₂, s₂⟩, hy⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl y
    dsimp only at hx hy; subst hx hy
    have ha1_ne : a₁ ≠ 0 := fun h0 => hϖ_ne (by rw [hxy, h0, IsLocalization.mk'_zero, zero_mul])
    have ha2_ne : a₂ ≠ 0 := fun h0 => hϖ_ne (by rw [hxy, h0, IsLocalization.mk'_zero, mul_zero])
    obtain ⟨k₁, b₁, hb₁, rfl⟩ := hfact a₁ ha1_ne
    obtain ⟨k₂, b₂, hb₂, rfl⟩ := hfact a₂ ha2_ne
    have hs1 : ¬ (p ∣ s₁.1) := fun h => s₁.2 (Ideal.mem_span_singleton.mpr h)
    have hs2 : ¬ (p ∣ s₂.1) := fun h => s₂.2 (Ideal.mem_span_singleton.mpr h)
    have hmul_eq : algebraMap R A₀ (p * (s₁.1 * s₂.1)) = algebraMap R A₀ (b₁ * p ^ k₁ * (b₂ * p ^ k₂)) := by
      rw [map_mul, hxy, ← IsLocalization.mk'_mul, mul_comm,
        show algebraMap R A₀ (s₁.1 * s₂.1) = algebraMap R A₀ (s₁ * s₂).1 from rfl,
        IsLocalization.mk'_spec' A₀ _ (s₁ * s₂)]
    have hR_eq : p * (s₁.1 * s₂.1) = b₁ * b₂ * p ^ (k₁ + k₂) := by
      have h1 := hι_inj hmul_eq
      rw [h1, pow_add]; ring
    have hk_le : k₁ + k₂ ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ k₁ + k₂ := by omega
      have hdvd2 : p ^ 2 ∣ p * (s₁.1 * s₂.1) := by
        rw [hR_eq]
        exact dvd_mul_of_dvd_right (pow_dvd_pow p h2) _
      rcases hdvd2 with ⟨c, hc⟩
      have hdiv : p ∣ s₁.1 * s₂.1 := ⟨c, mul_left_cancel₀ hp.ne_zero (by rw [hc, pow_two]; ring)⟩
      rcases hp.prime.dvd_or_dvd hdiv with h1 | h2 <;> contradiction
    have hunit_of_ndvd : ∀ (b : R) (s : 𝔓.primeCompl), ¬ (p ∣ b) → IsUnit (IsLocalization.mk' A₀ b s) := by
      intro b s hb
      have hb_mem : b ∈ 𝔓.primeCompl := fun h => hb (Ideal.mem_span_singleton.mp h)
      refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' A₀ s.1 ⟨b, hb_mem⟩, ?_⟩
      rw [← IsLocalization.mk'_mul, mul_comm b s.1]
      exact IsLocalization.mk'_self' A₀ (x := s * ⟨b, hb_mem⟩)
    rcases (show k₁ = 0 ∨ k₂ = 0 by omega) with rfl | rfl
    · left; rw [pow_zero, mul_one]; exact hunit_of_ndvd b₁ s₁ hb₁
    · right; rw [pow_zero, mul_one]; exact hunit_of_ndvd b₂ s₂ hb₂
  have hdvr : IsDiscreteValuationRing A₀ := by
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨algebraMap R A₀ p, hϖ_irr, ?_⟩
    intro x hx
    obtain ⟨⟨a, s⟩, hxm⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl x
    dsimp only at hxm; subst hxm
    have ha_ne : a ≠ 0 := fun h0 => hx (by rw [h0, IsLocalization.mk'_zero])
    obtain ⟨k, b, hb, rfl⟩ := hfact a ha_ne
    have hb_mem : b ∈ 𝔓.primeCompl := fun h => hb (Ideal.mem_span_singleton.mp h)
    have hu : IsUnit (IsLocalization.mk' A₀ b s) := by
      refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' A₀ s.1 ⟨b, hb_mem⟩, ?_⟩
      rw [← IsLocalization.mk'_mul, mul_comm b s.1]
      exact IsLocalization.mk'_self' A₀ (x := s * ⟨b, hb_mem⟩)
    obtain ⟨u, hu_eq⟩ := hu
    refine ⟨k, u, ?_⟩
    rw [hu_eq, ← map_pow, ← IsLocalization.mk'_one (M := 𝔓.primeCompl) A₀ (p ^ k),
      ← IsLocalization.mk'_mul, mul_comm (p ^ k) b, one_mul]
  refine ⟨hdvr, hϖ_irr, fun a n hndvd ⟨y, hy⟩ => ?_⟩
  obtain ⟨⟨c, s⟩, hym⟩ := IsLocalization.mk'_surjective 𝔓.primeCompl y
  dsimp only at hym; subst hym
  have hmul : algebraMap R A₀ (a * s.1) = algebraMap R A₀ (p ^ (n + 1) * c) := by
    rw [map_mul, map_mul, map_pow, hy, mul_assoc, mul_comm (IsLocalization.mk' A₀ c s),
      IsLocalization.mk'_spec' A₀ c s]
  have hR_eq : a * s.1 = p ^ (n + 1) * c := hι_inj hmul
  have hs_ndvd : ¬ (p ∣ s.1) := fun h => s.2 (Ideal.mem_span_singleton.mpr h)
  have hcop : ∀ (m : ℕ) (x : R), p ^ m ∣ x * s.1 → p ^ m ∣ x := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro x hd
      have hp_dvd_xs : p ∣ x * s.1 := dvd_trans ⟨p ^ m, by rw [pow_succ']⟩ hd
      have hp_dvd_x : p ∣ x := (hp.prime.dvd_or_dvd hp_dvd_xs).resolve_right hs_ndvd
      rcases hp_dvd_x with ⟨x', rfl⟩
      have hd' : p ^ m ∣ x' * s.1 := by
        rcases hd with ⟨q, hq⟩
        exact ⟨q, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hq, pow_succ']; ring)⟩
      rcases ih x' hd' with ⟨q, hq⟩
      exact ⟨q, by rw [hq, pow_succ']; ring⟩
  exact hndvd (hcop (n + 1) a ⟨c, hR_eq⟩)

/-- Adjoining polynomial variables `σ` and localizing at the extended prime
`𝔮C = ker (MvPolynomial.map (Ideal.Quotient.mk 𝔮))` does not decrease local length of `R_𝔮 ⧸ ⟨q⟩`. -/
lemma length_le_length_mvPoly_atPrime
    {R σ : Type*} [CommRing R] [IsDomain R]
    (𝔮 : Ideal R) [𝔮.IsPrime] (q : R) :
    let 𝔮C : Ideal (MvPolynomial σ R) := RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk 𝔮))
    haveI : 𝔮C.IsPrime := RingHom.ker_isPrime _
    Module.length (Localization.AtPrime 𝔮)
      (Localization.AtPrime 𝔮 ⧸ Ideal.span {algebraMap R (Localization.AtPrime 𝔮) q}) ≤
    Module.length (Localization.AtPrime 𝔮C)
      (Localization.AtPrime 𝔮C ⧸ Ideal.span {algebraMap (MvPolynomial σ R) (Localization.AtPrime 𝔮C) (MvPolynomial.C q)}) := by
  classical
  let 𝔮C : Ideal (MvPolynomial σ R) := RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk 𝔮))
  have : 𝔮C.IsPrime := RingHom.ker_isPrime _
  let B₀ := Localization.AtPrime 𝔮
  let B := Localization.AtPrime 𝔮C
  have hmem_𝔮C : ∀ f : MvPolynomial σ R, f ∈ 𝔮C ↔ ∀ e : σ →₀ ℕ, f.coeff e ∈ 𝔮 := fun f => by
    change MvPolynomial.map (Ideal.Quotient.mk 𝔮) f = 0 ↔ _
    rw [MvPolynomial.ext_iff]
    refine forall_congr' fun e => ?_
    rw [MvPolynomial.coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem]
  have hC_mem : ∀ r : R, MvPolynomial.C (σ := σ) r ∈ 𝔮C ↔ r ∈ 𝔮 := fun r => by
    rw [hmem_𝔮C]
    constructor
    · intro h; simpa using h 0
    · intro hr e; rw [MvPolynomial.coeff_C]; split_ifs; exacts [hr, 𝔮.zero_mem]
  -- Local ring hom `ι : B₀ →+* B` lifting `MvPolynomial.C`
  let ι : B₀ →+* B := IsLocalization.map (M := 𝔮.primeCompl) (T := 𝔮C.primeCompl) B
    MvPolynomial.C (fun s hs hmem => hs ((hC_mem s).mp hmem))
  have hι_C : ∀ r : R, ι (algebraMap R B₀ r) = algebraMap (MvPolynomial σ R) B (MvPolynomial.C r) :=
    fun r => IsLocalization.map_eq _ r
  have hB_inj : Function.Injective (algebraMap (MvPolynomial σ R) B) :=
    IsLocalization.injective B (Ideal.primeCompl_le_nonZeroDivisors 𝔮C)
  -- Core faithfulness: `I < J` in `Ideal B₀` implies `Ideal.map ι I < Ideal.map ι J` in `Ideal B`!
  have hmap_strict : ∀ {I J : Ideal B₀}, I < J → Ideal.map ι I < Ideal.map ι J := by
    intro I J hlt
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) ?_
    intro heq
    apply hlt.ne
    apply le_antisymm hlt.le
    intro x hxJ
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl x
    have hunit_s : IsUnit (algebraMap R B₀ s.1) := IsLocalization.map_units B₀ s
    have haJ : algebraMap R B₀ a ∈ J := by
      have := J.mul_mem_left (algebraMap R B₀ s.1) hxJ
      rwa [IsLocalization.mk'_spec' B₀ a s] at this
    have ha_mapI : ι (algebraMap R B₀ a) ∈ Ideal.map ι I := by
      rw [heq]; exact Ideal.mem_map_of_mem ι haJ
    -- Every element of `Ideal.map ι I` has denominator `t ∈ 𝔮C.primeCompl` with numerator coeffs in `I`
    have hclear : ∀ y ∈ Ideal.map ι I,
        ∃ (t : 𝔮C.primeCompl) (h : MvPolynomial σ R),
          algebraMap (MvPolynomial σ R) B t.1 * y = algebraMap (MvPolynomial σ R) B h ∧
          ∀ e : σ →₀ ℕ, algebraMap R B₀ (h.coeff e) ∈ I := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨z, hzI, rfl⟩
        obtain ⟨⟨b, u⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl z
        have hbI : algebraMap R B₀ b ∈ I := by
          have := I.mul_mem_left (algebraMap R B₀ u.1) hzI
          rwa [IsLocalization.mk'_spec' B₀ b u] at this
        let t : 𝔮C.primeCompl := ⟨MvPolynomial.C u.1, fun h => u.2 ((hC_mem u.1).mp h)⟩
        refine ⟨t, MvPolynomial.C b, ?_, fun e => ?_⟩
        · dsimp only [t]
          rw [← hι_C u.1, ← map_mul, IsLocalization.mk'_spec' B₀ b u, hι_C b]
        · rw [MvPolynomial.coeff_C]; split_ifs
          · exact hbI
          · rw [map_zero]; exact I.zero_mem
      · exact ⟨1, 0, by simp, fun _ => by simp⟩
      · rintro y₁ y₂ _ _ ⟨t₁, h₁, heq₁, hc₁⟩ ⟨t₂, h₂, heq₂, hc₂⟩
        refine ⟨t₁ * t₂, t₂.1 * h₁ + t₁.1 * h₂, ?_, fun e => ?_⟩
        · rw [Submonoid.coe_mul, map_mul, mul_add, map_add, map_mul, map_mul]
          calc algebraMap _ B t₁.1 * algebraMap _ B t₂.1 * y₁ + algebraMap _ B t₁.1 * algebraMap _ B t₂.1 * y₂
              = algebraMap _ B t₂.1 * (algebraMap _ B t₁.1 * y₁) +
                  algebraMap _ B t₁.1 * (algebraMap _ B t₂.1 * y₂) := by ring
            _ = algebraMap _ B t₂.1 * algebraMap _ B h₁ + algebraMap _ B t₁.1 * algebraMap _ B h₂ := by
                  rw [heq₁, heq₂]
        · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
          refine I.add_mem ?_ ?_
          · rw [MvPolynomial.coeff_mul, map_sum]
            exact I.sum_mem fun ab _ => by rw [map_mul]; exact I.mul_mem_left _ (hc₁ ab.2)
          · rw [MvPolynomial.coeff_mul, map_sum]
            exact I.sum_mem fun ab _ => by rw [map_mul]; exact I.mul_mem_left _ (hc₂ ab.2)
      · rintro r y _ ⟨t, h, heq, hc⟩
        obtain ⟨⟨f, u⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔮C.primeCompl r
        refine ⟨u * t, f * h, ?_, fun e => ?_⟩
        · rw [Submonoid.coe_mul, map_mul, smul_eq_mul, map_mul]
          calc algebraMap _ B u.1 * algebraMap _ B t.1 * (IsLocalization.mk' B f u * y)
              = (algebraMap _ B u.1 * IsLocalization.mk' B f u) * (algebraMap _ B t.1 * y) := by ring
            _ = algebraMap _ B f * algebraMap _ B h := by rw [IsLocalization.mk'_spec' B f u, heq]
        · rw [MvPolynomial.coeff_mul, map_sum]
          exact I.sum_mem fun ab _ => by rw [map_mul]; exact I.mul_mem_left _ (hc ab.2)
    obtain ⟨t, h, hth, hcI⟩ := hclear _ ha_mapI
    rw [hι_C a, ← map_mul] at hth
    have hpoly : t.1 * MvPolynomial.C a = h := hB_inj hth
    have hex_e : ∃ e : σ →₀ ℕ, t.1.coeff e ∉ 𝔮 := by
      by_contra hall; push Not at hall
      exact t.2 ((hmem_𝔮C t.1).mpr hall)
    obtain ⟨e₀, he₀⟩ := hex_e
    have hcoeff_eq : t.1.coeff e₀ * a = h.coeff e₀ := by
      have h1 := congr_arg (fun p : MvPolynomial σ R => p.coeff e₀) hpoly
      rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm] at h1
      exact h1
    have hmulI : algebraMap R B₀ (t.1.coeff e₀) * algebraMap R B₀ a ∈ I := by
      rw [← map_mul, hcoeff_eq]; exact hcI e₀
    have hunit_t : IsUnit (algebraMap R B₀ (t.1.coeff e₀)) :=
      IsLocalization.map_units B₀ (⟨t.1.coeff e₀, he₀⟩ : 𝔮.primeCompl)
    obtain ⟨ut, hut⟩ := hunit_t
    have haI : algebraMap R B₀ a ∈ I := by
      have := I.mul_mem_left (ut⁻¹ : B₀ˣ).1 hmulI
      rwa [← mul_assoc, ← hut, Units.inv_mul, one_mul] at this
    obtain ⟨us, hus⟩ := hunit_s
    have hmul_eq : algebraMap R B₀ s.1 * IsLocalization.mk' B₀ a s = algebraMap R B₀ a :=
      IsLocalization.mk'_spec' B₀ a s
    have := I.mul_mem_left (us⁻¹ : B₀ˣ).1 (hmul_eq.symm ▸ haI)
    rwa [← mul_assoc, ← hus, Units.inv_mul, one_mul] at this
  -- Push forward any `LTSeries` in `Submodule B₀ (B₀ ⧸ I₀)` to `Submodule B (B ⧸ I₁)`!
  set I₀ : Ideal B₀ := Ideal.span {algebraMap R B₀ q}
  set I₁ : Ideal B := Ideal.span {algebraMap (MvPolynomial σ R) B (MvPolynomial.C q)}
  have hI₁_eq : Ideal.map ι I₀ = I₁ := by
    rw [show I₀ = Ideal.span {algebraMap R B₀ q} from rfl, Ideal.map_span, Set.image_singleton,
      hι_C q]
  change Module.length B₀ (B₀ ⧸ I₀) ≤ Module.length B (B ⧸ I₁)
  rw [Module.length_quotient, Module.length_quotient, ← WithBot.coe_le_coe,
    Order.coheight_eq_krullDim_Ici, Order.coheight_eq_krullDim_Ici]
  refine Order.krullDim_le_of_strictMono
    (f := fun J : Set.Ici I₀ => (⟨Ideal.map ι J.1, hI₁_eq ▸ Ideal.map_mono J.2⟩ : Set.Ici I₁)) ?_
  intro J₁ J₂ hlt
  exact hmap_strict hlt

/-- If an `A₀`-linear equivalence `e : S' ≃ₗ[A₀] M'` intertwines multiplication by `q' : S'`
with an `A₀`-endomorphism `f : M' →ₗ[A₀] M'`, then `S' ⧸ Ideal.span {q'}` and `M' ⧸ range f`
have the same `A₀`-module length. -/
private lemma length_quot_span_eq_of_equiv_mul
    {A₀ S' M : Type*} [CommRing A₀] [CommRing S'] [Module A₀ S']
    [AddCommGroup M] [Module A₀ M] (N : Submodule A₀ M)
    (e : S' ≃ₗ[A₀] N) (q' : S')
    [Module A₀ (S' ⧸ Ideal.span {q'})]
    (hmk_smul : ∀ (r : A₀) (x : S'),
      Ideal.Quotient.mk (Ideal.span {q'}) (r • x) = r • Ideal.Quotient.mk (Ideal.span {q'}) x)
    (f : N →ₗ[A₀] N)
    (heq : ∀ x : S', e (q' * x) = f (e x)) :
    Module.length A₀ (S' ⧸ Ideal.span {q'}) = Module.length A₀ (N ⧸ LinearMap.range f) := by
  let I : Ideal S' := Ideal.span {q'}
  let fQuot : (S' ⧸ I) →ₗ[A₀] (N ⧸ LinearMap.range f) :=
    { toFun := Quotient.lift (fun x => Submodule.Quotient.mk (e x)) (by
        intro x y hxy
        have hsub : x - y ∈ I := Ideal.Quotient.eq.mp (Quotient.sound hxy)
        rw [Ideal.mem_span_singleton] at hsub
        rcases hsub with ⟨r, hr⟩
        rw [Submodule.Quotient.eq, ← map_sub, hr, heq]
        exact ⟨e r, rfl⟩)
      map_add' := fun a b => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        change Submodule.Quotient.mk (e (x + y)) = Submodule.Quotient.mk (e x) + Submodule.Quotient.mk (e y)
        rw [map_add]; rfl
      map_smul' := fun r a => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        rw [← hmk_smul r x]
        change Submodule.Quotient.mk (e (r • x)) = r • Submodule.Quotient.mk (e x)
        rw [map_smul]; rfl }
  have hfQuot_bij : Function.Bijective fQuot := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [LinearMap.mem_ker] at hz
      change Submodule.Quotient.mk (e x) = 0 at hz
      rw [Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨y, hy⟩
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine ⟨e.symm y, e.injective ?_⟩
      rw [heq, e.apply_symm_apply, hy]
    · intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨Ideal.Quotient.mk I (e.symm y), by
        change Submodule.Quotient.mk (e (e.symm y)) = _
        rw [e.apply_symm_apply]⟩
  exact (LinearEquiv.ofBijective fQuot hfQuot_bij).length_eq

set_option maxHeartbeats 600000 in
/-- Abstract DVR–norm multiplicity bound over abstract types `{A₀ E L C}`: if `A₀` is a DVR with
uniformizer `ϖ`, `E = Frac(A₀)`, `L / E` is finite separable, `C ⊆ integralClosure A₀ L` has
`Frac(C) = L`, `S ⊆ C \ {0}` is a multiplicative submonoid, and `q ∈ C \ {0}` has
`ϖ ^ (n + 1) ∤ Norm_{L/E}(q)`, then `Module.length A₀ (Localization S ⧸ ⟨q⟩) ≤ n`! -/
lemma length_quot_le_of_dvr_integral
    {A₀ E L C : Type*}
    [CommRing A₀] [IsDomain A₀] [IsDiscreteValuationRing A₀]
    {ϖ : A₀} (hϖ : Irreducible ϖ)
    [Field E] [Algebra A₀ E] [IsFractionRing A₀ E]
    [Field L] [Algebra E L] [FiniteDimensional E L] [Algebra.IsSeparable E L]
    [Algebra A₀ L] [IsScalarTower A₀ E L]
    [CommRing C] [IsDomain C] [Algebra A₀ C] [Algebra C L] [IsScalarTower A₀ C L]
    (hCL_inj : Function.Injective (algebraMap C L))
    (hC_int : ∀ x : C, IsIntegral A₀ (algebraMap C L x))
    (hL_frac : ∀ y : L, ∃ c₁ c₂ : C, c₂ ≠ 0 ∧ algebraMap C L c₂ * y = algebraMap C L c₁)
    (S : Submonoid C) (_hS0 : (0 : C) ∉ S)
    {q : C} (hq : q ≠ 0) {normQ : A₀}
    (hnormQ : algebraMap A₀ E normQ = Algebra.norm E (algebraMap C L q))
    {n : ℕ} (hndvd : ¬ (ϖ ^ (n + 1) ∣ normQ)) :
    Module.length A₀ (Localization S ⧸ Ideal.span {algebraMap C (Localization S) q}) ≤ (n : ENat) := by
  classical
  have hA₀E_inj : Function.Injective (algebraMap A₀ E) := IsFractionRing.injective A₀ E
  have hA₀L_inj : Function.Injective (algebraMap A₀ L) := by
    rw [IsScalarTower.algebraMap_eq A₀ E L]
    exact (algebraMap E L).injective.comp hA₀E_inj
  -- Step 1: `B := integralClosure A₀ L` is a finite free `A₀`-module of rank `d`
  let B := integralClosure A₀ L
  have : IsNoetherian A₀ B := IsIntegralClosure.isNoetherian A₀ E L B
  have : Module.Finite A₀ B := Module.finite_def.mpr (IsNoetherian.noetherian (⊤ : Submodule A₀ B))
  have : Module.IsTorsionFree A₀ B := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro a x hax
    have hval : algebraMap A₀ L a * (x : L) = 0 := by
      have := congr_arg Subtype.val hax
      simpa [Algebra.smul_def] using this
    rcases mul_eq_zero.mp hval with ha | hx
    · left; exact hA₀L_inj (ha.trans (map_zero _).symm)
    · right; exact Subtype.ext hx
  have : Module.Free A₀ B := Module.free_of_finite_type_torsion_free'
  let bRaw := Module.Free.chooseBasis A₀ B
  let : Fintype (Module.Free.ChooseBasisIndex A₀ B) := Module.Free.ChooseBasisIndex.fintype A₀ B
  let d := Fintype.card (Module.Free.ChooseBasisIndex A₀ B)
  let b : Module.Basis (Fin d) A₀ B := bRaw.reindex (Fintype.equivFin _)
  -- Step 2: `b` extends to an `E`-basis `bL` of `L`
  have hbL_li : LinearIndependent E (fun i : Fin d => ((b i : B) : L)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hmk : ∀ i : Fin d, ∃ p : A₀ × nonZeroDivisors A₀, IsLocalization.mk' E p.1 p.2 = g i :=
      fun i => IsLocalization.mk'_surjective (nonZeroDivisors A₀) (g i)
    let den : Fin d → nonZeroDivisors A₀ := fun i => (Classical.choose (hmk i)).2
    let num : Fin d → A₀ := fun i => (Classical.choose (hmk i)).1
    let D : nonZeroDivisors A₀ := ∏ i : Fin d, den i
    have hDg : ∀ i : Fin d, ∃ a : A₀, algebraMap A₀ E a = algebraMap A₀ E D.1 * g i := fun i => by
      refine ⟨num i * ∏ j ∈ Finset.univ.erase i, (den j).1, ?_⟩
      have hgi : algebraMap A₀ E (den i).1 * g i = algebraMap A₀ E (num i) := by
        rw [← Classical.choose_spec (hmk i), IsLocalization.mk'_spec' E]
      have hD_split : D.1 = (den i).1 * ∏ j ∈ Finset.univ.erase i, (den j).1 := by
        change (nonZeroDivisors A₀).subtype (∏ j : Fin d, den j) = _
        rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        rfl
      rw [hD_split, map_mul, map_mul]
      calc algebraMap A₀ E (num i) * algebraMap A₀ E (∏ j ∈ Finset.univ.erase i, (den j).1)
          = (algebraMap A₀ E (den i).1 * g i) * algebraMap A₀ E (∏ j ∈ Finset.univ.erase i, (den j).1) := by rw [hgi]
        _ = algebraMap A₀ E (den i).1 * algebraMap A₀ E (∏ j ∈ Finset.univ.erase i, (den j).1) * g i := by ring
    let a : Fin d → A₀ := fun i => Classical.choose (hDg i)
    have ha : ∀ i : Fin d, algebraMap A₀ E (a i) = algebraMap A₀ E D.1 * g i :=
      fun i => Classical.choose_spec (hDg i)
    have hsumB : ∑ i : Fin d, a i • b i = 0 := by
      apply Subtype.ext
      change B.val (∑ i : Fin d, a i • b i) = 0
      rw [map_sum]
      simp only [Subalgebra.coe_val, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
      have h1 : ∑ i : Fin d, algebraMap A₀ L (a i) * (b i : L) =
          algebraMap A₀ L D.1 * ∑ i : Fin d, g i • (b i : L) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [IsScalarTower.algebraMap_apply A₀ E L, ha i, map_mul,
          ← IsScalarTower.algebraMap_apply A₀ E L, Algebra.smul_def, mul_assoc]
      rw [h1, hg, mul_zero]
    have ha0 := Fintype.linearIndependent_iff.mp b.linearIndependent a hsumB
    have hD_ne : algebraMap A₀ E D.1 ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero D.2 (hA₀E_inj (h0.trans (map_zero _).symm))
    intro i
    have h0 := ha i
    rw [ha0 i, map_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left hD_ne
  have hbL_sp : ⊤ ≤ Submodule.span E (Set.range fun i : Fin d => ((b i : B) : L)) := by
    intro y _
    have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A₀ E L B
    obtain ⟨⟨xB, sB⟩, hy_eq⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) y
    -- `sB ≠ 0` in `B` is integral over `A₀`, so `∃ a ∈ A₀ \ {0}` divisible by `sB` in `B`!
    have hs_ne : (sB : L) ≠ 0 := fun h0 =>
      nonZeroDivisors.ne_zero sB.2 (Subtype.ext h0)
    have hs_int : IsIntegral A₀ (sB : L) := sB.1.2
    -- Even simpler: `y` is algebraic over `E`, so `∃ a ∈ A₀ \ {0}` with `a * y ∈ B`!
    have hy_intE : IsIntegral E y := Algebra.IsIntegral.isIntegral y
    obtain ⟨p, hp_mon, hp_root⟩ := hy_intE
    have hclear_p : ∃ s : nonZeroDivisors A₀, ∀ k : ℕ, ∃ c : A₀,
        algebraMap A₀ E c = algebraMap A₀ E s.1 * p.coeff k := by
      have hmk : ∀ k ∈ p.support, ∃ r : A₀ × nonZeroDivisors A₀, IsLocalization.mk' E r.1 r.2 = p.coeff k :=
        fun k _ => IsLocalization.mk'_surjective (nonZeroDivisors A₀) (p.coeff k)
      let s : nonZeroDivisors A₀ := ∏ k ∈ p.support,
        if hk : k ∈ p.support then (Classical.choose (hmk k hk)).2 else 1
      refine ⟨s, fun k => ?_⟩
      by_cases hk : k ∈ p.support
      · let r := Classical.choose (hmk k hk)
        have hr : algebraMap A₀ E r.2.1 * p.coeff k = algebraMap A₀ E r.1 := by
          rw [← Classical.choose_spec (hmk k hk), IsLocalization.mk'_spec' E]
        refine ⟨r.1 * ∏ j ∈ p.support.erase k,
          (if hj : j ∈ p.support then (Classical.choose (hmk j hj)).2 else 1).1, ?_⟩
        have hs_split : s.1 = r.2.1 * ∏ j ∈ p.support.erase k,
            (if hj : j ∈ p.support then (Classical.choose (hmk j hj)).2 else 1).1 := by
          change (nonZeroDivisors A₀).subtype (∏ j ∈ p.support,
            if hj : j ∈ p.support then (Classical.choose (hmk j hj)).2 else 1) = _
          rw [map_prod, ← Finset.mul_prod_erase p.support _ hk]
          simp only [Submonoid.coe_subtype, dite_eq_left hk]
          rfl
        rw [hs_split, map_mul, map_mul]
        calc algebraMap A₀ E r.1 * _ = (algebraMap A₀ E r.2.1 * p.coeff k) * _ := by rw [hr]
          _ = algebraMap A₀ E r.2.1 * _ * p.coeff k := by ring
      · exact ⟨0, by rw [Polynomial.notMem_support_iff.mp hk, mul_zero, map_zero]⟩
    obtain ⟨s, hs_coeff⟩ := hclear_p
    -- `(s • y)` satisfies a monic polynomial over `A₀`!
    have hsy_int : IsIntegral A₀ (algebraMap A₀ L s.1 * y) := by
      set m := p.natDegree
      let qA : Polynomial A₀ := Polynomial.X ^ m +
        ∑ k ∈ Finset.range m, Polynomial.C (Classical.choose (hs_coeff k) * s.1 ^ (m - 1 - k)) * Polynomial.X ^ k
      refine ⟨qA, ?_, ?_⟩
      · have hdeg : (∑ k ∈ Finset.range m, Polynomial.C (Classical.choose (hs_coeff k) * s.1 ^ (m - 1 - k)) *
            Polynomial.X ^ k).degree < (Polynomial.X ^ m : Polynomial A₀).degree := by
          rw [Polynomial.degree_X_pow]
          refine (Polynomial.degree_sum_le _ _).trans_lt ?_
          refine (Finset.sup_lt_iff (WithBot.bot_lt_coe m)).mpr fun k hk => ?_
          exact (Polynomial.degree_C_mul_X_pow_le k _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk))
        exact (Polynomial.monic_X_pow m).add_of_left hdeg
      · have hcalc : Polynomial.eval₂ (algebraMap A₀ L) (algebraMap A₀ L s.1 * y) qA =
            (algebraMap A₀ L s.1) ^ m * Polynomial.eval₂ (algebraMap E L) y p := by
          dsimp only [qA]
          rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow]
          have hsum_A : Polynomial.eval₂ (algebraMap A₀ L) (algebraMap A₀ L s.1 * y)
              (∑ k ∈ Finset.range m, Polynomial.C (Classical.choose (hs_coeff k) * s.1 ^ (m - 1 - k)) * Polynomial.X ^ k) =
              ∑ k ∈ Finset.range m, Polynomial.eval₂ (algebraMap A₀ L) (algebraMap A₀ L s.1 * y)
                (Polynomial.C (Classical.choose (hs_coeff k) * s.1 ^ (m - 1 - k)) * Polynomial.X ^ k) :=
            map_sum (Polynomial.eval₂RingHom (algebraMap A₀ L) (algebraMap A₀ L s.1 * y)) _ _
          have hsum_E : Polynomial.eval₂ (algebraMap E L) y
              (∑ k ∈ Finset.range (m + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k) =
              ∑ k ∈ Finset.range (m + 1), Polynomial.eval₂ (algebraMap E L) y
                (Polynomial.C (p.coeff k) * Polynomial.X ^ k) :=
            map_sum (Polynomial.eval₂RingHom (algebraMap E L) y) _ _
          rw [hsum_A]
          conv_rhs => rw [p.as_sum_range_C_mul_X_pow, hsum_E,
            Finset.sum_range_succ, hp_mon.coeff_natDegree, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            map_one, one_mul, Polynomial.eval₂_X_pow, mul_add]
          rw [add_comm, mul_pow]
          refine congr_arg₂ (· + ·) ?_ rfl
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hklt : k < m := Finset.mem_range.mp hk
          rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_mul,
            Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, map_pow, mul_pow,
            IsScalarTower.algebraMap_apply A₀ E L (Classical.choose (hs_coeff k)),
            Classical.choose_spec (hs_coeff k), map_mul, ← IsScalarTower.algebraMap_apply A₀ E L]
          have hexp : 1 + (m - 1 - k) + k = m := by omega
          calc algebraMap A₀ L s.1 * algebraMap E L (p.coeff k) * algebraMap A₀ L s.1 ^ (m - 1 - k) *
                (algebraMap A₀ L s.1 ^ k * y ^ k)
              = algebraMap A₀ L s.1 ^ (1 + (m - 1 - k) + k) * (algebraMap E L (p.coeff k) * y ^ k) := by
                  rw [pow_add, pow_add, pow_one]; ring
            _ = algebraMap A₀ L s.1 ^ m * (algebraMap E L (p.coeff k) * y ^ k) := by rw [hexp]
        rw [hcalc, hp_root, mul_zero]
    let syB : B := ⟨algebraMap A₀ L s.1 * y, hsy_int⟩
    have hsy_exp : syB = ∑ i : Fin d, b.repr syB i • b i := (b.sum_repr syB).symm
    have hy_eq_sum : y = ∑ i : Fin d, ((algebraMap A₀ E s.1)⁻¹ * algebraMap A₀ E (b.repr syB i)) • ((b i : B) : L) := by
      have hsE_ne : algebraMap A₀ E s.1 ≠ 0 := fun h0 =>
        nonZeroDivisors.ne_zero s.2 (hA₀E_inj (h0.trans (map_zero _).symm))
      have hsL_ne : algebraMap A₀ L s.1 ≠ 0 := fun h0 =>
        nonZeroDivisors.ne_zero s.2 (hA₀L_inj (h0.trans (map_zero _).symm))
      apply mul_left_cancel₀ hsL_ne
      have hLHS : algebraMap A₀ L s.1 * y = ∑ i : Fin d, algebraMap A₀ L (b.repr syB i) * (b i : L) := by
        have := congr_arg Subtype.val hsy_exp
        simpa [syB, Algebra.smul_def] using this
      rw [hLHS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, map_inv₀, ← IsScalarTower.algebraMap_apply A₀ E L,
        ← IsScalarTower.algebraMap_apply A₀ E L]
      field_simp [hsL_ne]
    rw [hy_eq_sum]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bL : Module.Basis (Fin d) E L := Module.Basis.mk hbL_li hbL_sp
  -- Step 3: `C ↪ B` via `hC_int`, and `det(· q_B on B) = normQ`
  let ιCB : C →+* B :=
    { toFun := fun x => ⟨algebraMap C L x, hC_int x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  let : Algebra C B := ιCB.toAlgebra
  have : IsScalarTower A₀ C B := IsScalarTower.of_algebraMap_eq fun a => Subtype.ext
    (IsScalarTower.algebraMap_apply A₀ C L a)
  let mulB : C → (B →ₗ[A₀] B) := fun c =>
    { toFun := fun x => ιCB c * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun a x => by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Algebra.smul_def, RingHom.id_apply, ιCB]
        ring }
  let T_of : C → ((Fin d → A₀) →ₗ[A₀] (Fin d → A₀)) := fun c =>
    (b.equivFun.toLinearMap.comp (mulB c)).comp b.equivFun.symm.toLinearMap
  have hdet_eq_norm : ∀ c : C, algebraMap A₀ E (LinearMap.det (T_of c)) =
      Algebra.norm E (algebraMap C L c) := fun c => by
    rw [Algebra.norm_apply, ← LinearMap.det_toMatrix bL, ← LinearMap.det_toMatrix' (T_of c)]
    rw [RingHom.map_det]
    refine congr_arg Matrix.det ?_
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply]
    have hmul_j : mulB c (b j) = ∑ k : Fin d, (b.equivFun (mulB c (b j)) k) • b k :=
      (b.sum_equivFun (mulB c (b j))).symm
    have hL_j : Algebra.lmul E L (algebraMap C L c) (bL j) =
        ∑ k : Fin d, (algebraMap A₀ E (b.equivFun (mulB c (b j)) k)) • bL k := by
      have := congr_arg Subtype.val hmul_j
      simpa [bL, mulB, ιCB, Algebra.smul_def, IsScalarTower.algebraMap_apply A₀ E L] using this
    have hcoord : bL.repr (Algebra.lmul E L (algebraMap C L c) (bL j)) i =
        algebraMap A₀ E (b.equivFun (mulB c (b j)) i) := by
      have hsum_app : ∀ f : Fin d → (Fin d →₀ E), (∑ k : Fin d, f k) i = ∑ k : Fin d, f k i := fun f =>
        map_sum (Finsupp.applyAddHom i) f Finset.univ
      rw [hL_j, map_sum, hsum_app, Finset.sum_eq_single i]
      · rw [map_smul, bL.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro k _ hk
        rw [map_smul, bL.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hk.symm, smul_zero]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hcoord]
    have hT_single : T_of c (Pi.single j 1) i = b.equivFun (mulB c (b j)) i := by
      dsimp only [T_of]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap, show b.equivFun.symm (Pi.single j 1) = b j from by
          apply b.equivFun.injective; rw [b.equivFun.apply_symm_apply]; ext r
          by_cases h : j = r <;> simp [h]]
    rw [hT_single]
  have hdet_q : LinearMap.det (T_of q) = normQ := hA₀E_inj ((hdet_eq_norm q).trans hnormQ.symm)
  have hnormQ_ne : normQ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hnormQ
    have hqL_ne : algebraMap C L q ≠ 0 := fun h => hq (hCL_inj (h.trans (map_zero _).symm))
    exact (Algebra.norm_ne_zero_iff.mpr hqL_ne) hnormQ.symm
  -- Step 4: `length_{A₀}(B ⧸ q B) ≤ n`, hence `length_{A₀}(S⁻¹ B ⧸ q S⁻¹ B) ≤ n`!
  have hlen_Bq : Module.length A₀ (B ⧸ LinearMap.range (mulB q)) ≤ (n : ENat) := by
    let eB : (B ⧸ LinearMap.range (mulB q)) ≃ₗ[A₀] ((Fin d → A₀) ⧸ LinearMap.range (T_of q)) :=
      LinearEquiv.ofBijective
        (Submodule.liftQ _ ((LinearMap.range (T_of q)).mkQ.comp b.equivFun.toLinearMap) (by
          rintro _ ⟨x, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          refine ⟨b.equivFun x, ?_⟩
          dsimp only [T_of]; simp))
        ⟨by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          rw [LinearMap.mem_ker] at hz
          change (LinearMap.range (T_of q)).mkQ (b.equivFun x) = 0 at hz
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
          rcases hz with ⟨y, hy⟩
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
          simpa [T_of] using hy,
        by
          intro z
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          exact ⟨Submodule.Quotient.mk (b.equivFun.symm y), by
            change (LinearMap.range (T_of q)).mkQ (b.equivFun (b.equivFun.symm y)) = _
            rw [b.equivFun.apply_symm_apply]; rfl⟩⟩
    rw [eB.length_eq]
    exact length_coker_det_of_dvr hϖ n (T_of q) (hdet_q ▸ hnormQ_ne) (hdet_q ▸ hndvd)
  -- Identify `LocalizedModule S (B ⧸ q B) ≃ₗ[A₀] LocalizedModule S B ⧸ q • ⊤`
  let q_locB : LocalizedModule S B →ₗ[A₀] LocalizedModule S B :=
    (LocalizedModule.map S (LinearMap.lsmul C B q)).restrictScalars A₀
  have hlen_SBq : Module.length A₀ (LocalizedModule S B ⧸ LinearMap.range q_locB) ≤ (n : ENat) := by
    let Q_B := B ⧸ LinearMap.range (LinearMap.lsmul C B q)
    have hlen_QB : Module.length A₀ Q_B ≤ (n : ENat) := by
      let fQ : (B ⧸ LinearMap.range (mulB q)) →ₗ[A₀] Q_B :=
        Submodule.liftQ _ ((LinearMap.range (LinearMap.lsmul C B q)).mkQ.restrictScalars A₀) (by
          rintro _ ⟨x, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.coe_restrictScalars, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact ⟨x, rfl⟩)
      have hfQ_bij : Function.Bijective fQ := by
        constructor
        · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          rw [LinearMap.mem_ker] at hz
          change (LinearMap.range (LinearMap.lsmul C B q)).mkQ x = 0 at hz
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
          rcases hz with ⟨y, hy⟩
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨y, hy⟩
        · intro z
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          exact ⟨Submodule.Quotient.mk x, rfl⟩
      rw [← (LinearEquiv.ofBijective fQ hfQ_bij).length_eq]; exact hlen_Bq
    have hloc_le := length_localizedModule_le S n (W := Q_B) hlen_QB
    -- `LocalizedModule S B ⧸ range q_locB ≃ₗ[A₀] LocalizedModule S Q_B`
    let gSB : LocalizedModule S B →ₗ[A₀] LocalizedModule S Q_B :=
      (LocalizedModule.map S (LinearMap.range (LinearMap.lsmul C B q)).mkQ).restrictScalars A₀
    let eLoc : (LocalizedModule S B ⧸ LinearMap.range q_locB) →ₗ[A₀] LocalizedModule S Q_B :=
      Submodule.liftQ _ gSB (by
        rintro _ ⟨a, rfl⟩
        rw [LinearMap.mem_ker]
        induction a using LocalizedModule.induction_on with
        | h x s =>
          dsimp only [gSB, q_locB, LinearMap.coe_restrictScalars]
          rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LinearMap.lsmul_apply,
            Submodule.mkQ_apply,
            show Submodule.Quotient.mk (q • x) = (0 : Q_B) from
              (Submodule.Quotient.mk_eq_zero (LinearMap.range (LinearMap.lsmul C B q))).mpr ⟨x, rfl⟩,
            LocalizedModule.zero_mk])
    have heLoc_bij : Function.Bijective eLoc := by
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rw [LinearMap.mem_ker] at hz
        induction a using LocalizedModule.induction_on with
        | h x s =>
          dsimp only [eLoc, Submodule.liftQ_apply, gSB, LinearMap.coe_restrictScalars] at hz
          rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (S := S) (1 : S),
            LocalizedModule.mk_eq] at hz
          rcases hz with ⟨u, hu⟩
          simp only [one_smul, smul_zero] at hu
          have hux : (u : C) • x ∈ LinearMap.range (LinearMap.lsmul C B q) := by
            rw [← Submodule.Quotient.mk_eq_zero]
            have hu' : (LinearMap.range (LinearMap.lsmul C B q)).mkQ ((u : C) • x) = 0 := by
              rw [map_smul]; exact hu
            exact hu'
          rcases hux with ⟨y, hy⟩
          rw [Submodule.Quotient.mk_eq_zero]
          refine ⟨LocalizedModule.mk y (u * s), ?_⟩
          dsimp only [q_locB, LinearMap.coe_restrictScalars]
          rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          rw [one_smul, one_smul]
          change (s : C) • (q • y) = ((u * s : S) : C) • x
          rw [Submonoid.coe_mul, mul_comm, mul_smul, ← hy]; rfl
      · intro y
        induction y using LocalizedModule.induction_on with
        | h z s =>
          obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
          refine ⟨Submodule.Quotient.mk (LocalizedModule.mk x s), ?_⟩
          dsimp only [eLoc, Submodule.liftQ_apply, gSB, LinearMap.coe_restrictScalars]
          rw [LocalizedModule.map_mk]
    rw [(LinearEquiv.ofBijective eLoc heLoc_bij).length_eq]
    exact hloc_le.trans hlen_QB
  -- Step 5: `M₁ := range (Localization S → LocalizedModule S B)` has finite-length quotient!
  let M₁ : Submodule A₀ (LocalizedModule S B) :=
    Submodule.map ((LocalizedModule.map S (Algebra.linearMap C B)).restrictScalars A₀) ⊤
  have hfin_quot : Module.length A₀ (LocalizedModule S B ⧸ M₁) ≠ ⊤ := by
    -- Clear denominators of `b 0, ..., b (d - 1)` in `C` via `hL_frac`!
    have hden : ∀ i : Fin d, ∃ c : C, c ≠ 0 ∧ ∃ x : C, algebraMap C L c * (b i : L) = algebraMap C L x := fun i => by
      obtain ⟨c₁, c₂, hc₂, heq⟩ := hL_frac (b i : L)
      exact ⟨c₂, hc₂, c₁, heq⟩
    let c₀ : C := ∏ i : Fin d, Classical.choose (hden i)
    have hc₀_ne : c₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (Classical.choose_spec (hden i)).1
    have hc₀_maps : ∀ x : B, ∃ r : C, ιCB c₀ * x = ιCB r := by
      intro x
      have hbi : ∀ i : Fin d, ∃ r : C, ιCB c₀ * b i = ιCB r := fun i => by
        obtain ⟨_, r_i, hr_i⟩ := Classical.choose_spec (hden i)
        refine ⟨(∏ j ∈ Finset.univ.erase i, Classical.choose (hden j)) * r_i, Subtype.ext ?_⟩
        change algebraMap C L c₀ * (b i : L) = _
        have hc_split : c₀ = (∏ j ∈ Finset.univ.erase i, Classical.choose (hden j)) * Classical.choose (hden i) := by
          dsimp only [c₀]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
        rw [hc_split, map_mul, map_mul, mul_assoc, hr_i]; simp [ιCB]
      rw [← b.sum_repr x, Finset.mul_sum]
      refine ⟨∑ i : Fin d, algebraMap A₀ C (b.repr x i) * Classical.choose (hbi i), ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← Classical.choose_spec (hbi i)]
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Algebra.smul_def, Subalgebra.coe_algebraMap, ιCB,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← IsScalarTower.algebraMap_apply A₀ C L]
      ring
    -- `a₀ := det (T_of c₀) ≠ 0` divides into `c₀ * B` via `Matrix.mul_adjugate`, so `a₀ • B ⊆ C`!
    let a₀ : A₀ := LinearMap.det (T_of c₀)
    have ha₀_ne : a₀ ≠ 0 := fun h0 => by
      have h1 := hdet_eq_norm c₀
      rw [show LinearMap.det (T_of c₀) = a₀ from rfl, h0, map_zero] at h1
      exact (Algebra.norm_ne_zero_iff.mpr fun h => hc₀_ne (hCL_inj (h.trans (map_zero _).symm))) h1.symm
    have ha₀_in_c₀B : ∃ w : B, algebraMap A₀ B a₀ = ιCB c₀ * w := by
      let M := LinearMap.toMatrix' (T_of c₀)
      let y : Fin d → A₀ := M.adjugate.mulVec (b.equivFun 1)
      refine ⟨b.equivFun.symm y, ?_⟩
      apply b.equivFun.injective
      have hT : T_of c₀ y = a₀ • b.equivFun 1 := by
        have hM : T_of c₀ y = M.mulVec y := by rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
        rw [hM, show y = M.adjugate.mulVec (b.equivFun 1) from rfl, Matrix.mulVec_mulVec,
          Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.det_toMatrix']
      have hLHS : b.equivFun (algebraMap A₀ B a₀) = a₀ • b.equivFun 1 := by
        rw [Algebra.algebraMap_eq_smul_one, map_smul]
      rw [hLHS, ← hT]
      dsimp only [T_of, mulB]; simp
    obtain ⟨w₀, hw₀⟩ := ha₀_in_c₀B
    have ha₀_le : LinearMap.range (a₀ • (LinearMap.id : B →ₗ[A₀] B)) ≤
        (LinearMap.range (Algebra.linearMap C B)).restrictScalars A₀ := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨r, hr⟩ := hc₀_maps (w₀ * x)
      refine ⟨r, ?_⟩
      change ιCB r = a₀ • x
      rw [← hr, Algebra.smul_def, hw₀, mul_assoc]
    -- `B ⧸ a₀ • B` has finite `A₀`-length (by `length_coker_det_of_dvr` on `a₀ • id`!)
    obtain ⟨k, u, hu_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha₀_ne hϖ
    have hndvd_ad : ¬ (ϖ ^ (k * d + 1) ∣ a₀ ^ d) := by
      intro ⟨t, ht⟩
      have hpow : a₀ ^ d = (u : A₀) ^ d * ϖ ^ (k * d) := by
        rw [hu_eq, mul_pow, ← pow_mul]
      rw [hpow, pow_succ] at ht
      have h1 : (u : A₀) ^ d = ϖ * t := mul_left_cancel₀ (pow_ne_zero (k * d) hϖ.ne_zero)
        (by rw [mul_comm (ϖ ^ (k * d)), ht]; ring)
      exact hϖ.not_isUnit (isUnit_of_dvd_unit ⟨t, h1⟩ (u.isUnit.pow d))
    have hdet_aid : LinearMap.det (a₀ • (LinearMap.id : (Fin d → A₀) →ₗ[A₀] (Fin d → A₀))) = a₀ ^ d := by
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]
    have hlen_Ba0 : Module.length A₀ (B ⧸ LinearMap.range (a₀ • (LinearMap.id : B →ₗ[A₀] B))) ≤ ((k * d : ℕ) : ENat) := by
      let eA : (B ⧸ LinearMap.range (a₀ • (LinearMap.id : B →ₗ[A₀] B))) ≃ₗ[A₀]
          ((Fin d → A₀) ⧸ LinearMap.range (a₀ • (LinearMap.id : (Fin d → A₀) →ₗ[A₀] (Fin d → A₀)))) :=
        LinearEquiv.ofBijective
          (Submodule.liftQ _ ((LinearMap.range _).mkQ.comp b.equivFun.toLinearMap) (by
            rintro _ ⟨x, rfl⟩
            rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero]
            exact ⟨b.equivFun x, by simp⟩))
          ⟨by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro z hz
            obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
            rw [LinearMap.mem_ker] at hz
            change (LinearMap.range _).mkQ (b.equivFun x) = 0 at hz
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
            rcases hz with ⟨y, hy⟩
            rw [Submodule.Quotient.mk_eq_zero]
            refine ⟨b.equivFun.symm y, b.equivFun.injective ?_⟩
            change b.equivFun (a₀ • b.equivFun.symm y) = b.equivFun x
            rw [map_smul, b.equivFun.apply_symm_apply]
            exact hy,
          by
            intro z
            obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
            exact ⟨Submodule.Quotient.mk (b.equivFun.symm y), by
              change (LinearMap.range _).mkQ (b.equivFun (b.equivFun.symm y)) = _
              rw [b.equivFun.apply_symm_apply]; rfl⟩⟩
      rw [eA.length_eq]
      exact length_coker_det_of_dvr hϖ (k * d) _ (by rw [hdet_aid]; exact pow_ne_zero d ha₀_ne)
        (by rw [hdet_aid]; exact hndvd_ad)
    let Q_BC := B ⧸ LinearMap.range (Algebra.linearMap C B)
    have hlen_QBC : Module.length A₀ Q_BC ≤ ((k * d : ℕ) : ENat) :=
      (Module.length_le_of_surjective (Submodule.factor ha₀_le) (Submodule.factor_surjective ha₀_le)).trans hlen_Ba0
    have hloc_QBC : Module.length A₀ (LocalizedModule S Q_BC) ≤ ((k * d : ℕ) : ENat) :=
      (length_localizedModule_le S (k * d) (W := Q_BC) hlen_QBC).trans hlen_QBC
    -- `LocalizedModule S B ⧸ M₁ ≃ₗ[A₀] LocalizedModule S Q_BC`
    let gM₁ : LocalizedModule S B →ₗ[A₀] LocalizedModule S Q_BC :=
      (LocalizedModule.map S (LinearMap.range (Algebra.linearMap C B)).mkQ).restrictScalars A₀
    let eM₁ : (LocalizedModule S B ⧸ M₁) →ₗ[A₀] LocalizedModule S Q_BC :=
      Submodule.liftQ _ gM₁ (by
        rintro _ ⟨a, _, rfl⟩
        rw [LinearMap.mem_ker]
        induction a using LocalizedModule.induction_on with
        | h c s =>
          dsimp only [gM₁, LinearMap.coe_restrictScalars]
          rw [LocalizedModule.map_mk, LocalizedModule.map_mk, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero (LinearMap.range (Algebra.linearMap C B))).mpr ⟨c, rfl⟩,
            LocalizedModule.zero_mk])
    have heM₁_inj : Function.Injective eM₁ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker] at hz
      induction a using LocalizedModule.induction_on with
      | h x s =>
        dsimp only [eM₁, Submodule.liftQ_apply, gM₁, LinearMap.coe_restrictScalars] at hz
        rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (S := S) (1 : S),
          LocalizedModule.mk_eq] at hz
        rcases hz with ⟨u, hu⟩
        simp only [one_smul, smul_zero] at hu
        have hux : (u : C) • x ∈ LinearMap.range (Algebra.linearMap C B) := by
          rw [← Submodule.Quotient.mk_eq_zero]
          have hu' : (LinearMap.range (Algebra.linearMap C B)).mkQ ((u : C) • x) = 0 := by
            rw [map_smul]; exact hu
          exact hu'
        rcases hux with ⟨c, hc⟩
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨LocalizedModule.mk c (u * s), trivial, ?_⟩
        dsimp only [LinearMap.coe_restrictScalars]
        rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        rw [one_smul, one_smul]
        change (s : C) • Algebra.linearMap C B c = ((u * s : S) : C) • x
        rw [Submonoid.coe_mul, mul_comm, mul_smul, ← hc]
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top (k * d))
      ((Module.length_le_of_injective eM₁ heM₁_inj).trans hloc_QBC)
  -- Step 6: Apply `length_coker_eq_of_submodule_finite` to `M₁ ≤ LocalizedModule S B` with `q_locB`!
  have hq_locB_inj : Function.Injective q_locB := by
    intro a₁ a₂ h
    induction a₁ using LocalizedModule.induction_on with
    | h x₁ s₁ =>
      induction a₂ using LocalizedModule.induction_on with
      | h x₂ s₂ =>
        dsimp only [q_locB, LinearMap.coe_restrictScalars] at h
        rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.mk_eq] at h
        rw [LocalizedModule.mk_eq]
        rcases h with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        have hqB_ne : ιCB q ≠ 0 := fun h0 => hq (hCL_inj ((congr_arg Subtype.val h0).trans (map_zero _).symm))
        change (u : C) • (s₂ : C) • (q • x₁) = (u : C) • (s₁ : C) • (q • x₂) at hu
        change (u : C) • (s₂ : C) • x₁ = (u : C) • (s₁ : C) • x₂
        simp only [Algebra.smul_def] at hu ⊢
        apply mul_left_cancel₀ hqB_ne
        calc ιCB q * (ιCB u.1 * (ιCB s₂.1 * x₁))
            = ιCB u.1 * (ιCB s₂.1 * (ιCB q * x₁)) := by ring
          _ = ιCB u.1 * (ιCB s₁.1 * (ιCB q * x₂)) := hu
          _ = ιCB q * (ιCB u.1 * (ιCB s₁.1 * x₂)) := by ring
  have hq_maps : ∀ z ∈ M₁, q_locB z ∈ M₁ := by
    rintro _ ⟨a, _, rfl⟩
    induction a using LocalizedModule.induction_on with
    | h c s =>
      refine ⟨LocalizedModule.mk (q * c) s, trivial, ?_⟩
      dsimp only [q_locB, LinearMap.coe_restrictScalars]
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]
      congr 1
      change ιCB (q * c) = q • ιCB c
      rw [map_mul]; rfl
  have hlen_M₁ := length_coker_eq_of_submodule_finite M₁ q_locB hq_locB_inj hq_maps hfin_quot
  -- Finally identify `Localization S ⧸ ⟨q⟩ ≃ₗ[A₀] M₁ ⧸ range q₁`!
  let eLocC : LocalizedModule S C ≃ₗ[C] Localization S :=
    IsLocalizedModule.iso S (Algebra.linearMap C (Localization S))
  let ιC : Localization S →ₗ[A₀] M₁ :=
    { toFun := fun z => ⟨LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm z), ⟨_, trivial, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by
        change LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm (x + y)) =
          LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm x) +
          LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm y)
        rw [map_add, map_add])
      map_smul' := fun r x => Subtype.ext (by
        change LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm (r • x)) =
          r • LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm x)
        have hsmul : ∀ (a : A₀) (w : Localization S),
            eLocC.symm (a • w) = algebraMap A₀ C a • eLocC.symm w := fun a w => by
          apply eLocC.injective
          rw [LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply,
            algebraMap_smul]
        rw [hsmul, ← algebraMap_smul (Localization S) (algebraMap A₀ C r) (eLocC.symm x),
          map_smul, algebraMap_smul, algebraMap_smul]) }
  have hιC_bij : Function.Bijective ιC := by
    constructor
    · intro x y hxy
      obtain ⟨ax, rfl⟩ := eLocC.surjective x
      obtain ⟨ay, rfl⟩ := eLocC.surjective y
      have h1 := congr_arg Subtype.val hxy
      dsimp only [ιC, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h1
      congr 1
      induction ax using LocalizedModule.induction_on with
      | h c₁ s₁ =>
        induction ay using LocalizedModule.induction_on with
        | h c₂ s₂ =>
          rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.mk_eq] at h1
          rw [LocalizedModule.mk_eq]
          rcases h1 with ⟨u, hu⟩
          refine ⟨u, hCL_inj ?_⟩
          change (algebraMap C L) (u.1 * (s₂.1 * c₁)) = (algebraMap C L) (u.1 * (s₁.1 * c₂))
          have hv := congr_arg Subtype.val hu
          change algebraMap C L u.1 * (algebraMap C L s₂.1 * algebraMap C L c₁) =
            algebraMap C L u.1 * (algebraMap C L s₁.1 * algebraMap C L c₂) at hv
          rw [map_mul, map_mul, map_mul, map_mul]
          exact hv
    · rintro ⟨_, ⟨a, _, rfl⟩⟩
      refine ⟨eLocC a, Subtype.ext ?_⟩
      change LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm (eLocC a)) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
  let eC : Localization S ≃ₗ[A₀] M₁ := LinearEquiv.ofBijective ιC hιC_bij
  -- Match `Ideal.span {algebraMap C (Localization S) q}` with `LinearMap.range q₁` under `eC`!
  let q₁ : M₁ →ₗ[A₀] M₁ :=
    { toFun := fun x => ⟨q_locB x.1, hq_maps x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add q_locB x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul q_locB r x.1) }
  have heC_q : ∀ x : Localization S, eC (algebraMap C (Localization S) q * x) = q₁ (eC x) := by
    intro x
    obtain ⟨a, rfl⟩ := eLocC.surjective x
    induction a using LocalizedModule.induction_on with
    | h c s =>
      apply Subtype.ext
      have h1 : algebraMap C (Localization S) q * eLocC (LocalizedModule.mk c s) =
          eLocC (LocalizedModule.mk (q * c) s) := by
        rw [← Algebra.smul_def, ← map_smul, LocalizedModule.smul'_mk, smul_eq_mul]
      rw [h1]
      change LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm (eLocC (LocalizedModule.mk (q * c) s))) =
        q_locB (LocalizedModule.map S (Algebra.linearMap C B) (eLocC.symm (eLocC (LocalizedModule.mk c s))))
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      dsimp only [q_locB, LinearMap.coe_restrictScalars]
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.map_mk]
      congr 1
      change ιCB (q * c) = q • ιCB c
      rw [map_mul]; rfl
  have heQuot_len := length_quot_span_eq_of_equiv_mul (A₀ := A₀) M₁ eC (algebraMap C (Localization S) q)
    (fun r x => by
      change (Ideal.Quotient.mkₐ A₀ (Ideal.span {algebraMap C (Localization S) q})) (r • x) = _
      exact map_smul _ r x)
    q₁ heC_q
  rw [heQuot_len, hlen_M₁]
  exact hlen_SBq

end AbstractLengthTools

end Nesterenko1996.ZeroEst
