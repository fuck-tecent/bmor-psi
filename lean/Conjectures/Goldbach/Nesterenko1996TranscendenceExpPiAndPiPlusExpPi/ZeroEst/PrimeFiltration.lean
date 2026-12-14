import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Module

/-!
# Prime-Filtration Length Bound for Multiplication by a Non-Zero-Divisor

For a Noetherian ring `A`, an ideal `I : Ideal A`, and an element `Q : A` which is a
non-zero-divisor on `A ⧸ I`, if every prime `𝔭 ≥ I` either satisfies `Q ∈ 𝔭 ∧ 𝔭.IsMaximal`
or belongs to a finite set `S : Finset (Ideal A)` (with `Q ∉ 𝔭`), then

  `Module.length A (A ⧸ (I ⊔ Ideal.span {Q})) ≤`
    `∑ 𝔮 ∈ S, Module.length (Localization.AtPrime 𝔮) (Localization.AtPrime 𝔮 ⧸ Ideal.map _ I) *`
      `Module.length A (A ⧸ (𝔮 ⊔ Ideal.span {Q}))`.

The proof uses `IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime` and an elementary
8-line double-filtration identity (no Snake Lemma required!).
-/

namespace Nesterenko1996.ZeroEst

section PrimeFiltrationLength

/-- Elementary double-filtration identity for multiplication by `Q` on a submodule `N ≤ M` when
multiplication by `Q` is injective on `M`:
`length(M / Q M) + length(ker(Q on M/N)) = length(N / Q N) + length((M/N) / Q(M/N))`. -/
lemma length_coker_smul_add_ker_eq
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (N : Submodule A M) (Q : A)
    (hQ_inj : Function.Injective (fun x : M => Q • x)) :
    let μM : M →ₗ[A] M := LinearMap.lsmul A M Q
    let μN : N →ₗ[A] N := LinearMap.lsmul A N Q
    let μP : (M ⧸ N) →ₗ[A] (M ⧸ N) := LinearMap.lsmul A (M ⧸ N) Q
    Module.length A (M ⧸ LinearMap.range μM) + Module.length A (LinearMap.ker μP) =
      Module.length A (N ⧸ LinearMap.range μN) + Module.length A ((M ⧸ N) ⧸ LinearMap.range μP) := by
  classical
  let μM : M →ₗ[A] M := LinearMap.lsmul A M Q
  let μN : N →ₗ[A] N := LinearMap.lsmul A N Q
  let μP : (M ⧸ N) →ₗ[A] (M ⧸ N) := LinearMap.lsmul A (M ⧸ N) Q
  let K : Submodule A N := Submodule.comap N.subtype (LinearMap.range μM)
  -- Eq 1: `0 → N ⧸ K → M ⧸ range μM → (M ⧸ N) ⧸ range μP → 0`
  have hlen1 : Module.length A (M ⧸ LinearMap.range μM) =
      Module.length A (N ⧸ K) + Module.length A ((M ⧸ N) ⧸ LinearMap.range μP) := by
    let f1 : (N ⧸ K) →ₗ[A] (M ⧸ LinearMap.range μM) :=
      Submodule.liftQ K ((LinearMap.range μM).mkQ.comp N.subtype) (by
        intro x hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hx)
    let g1 : (M ⧸ LinearMap.range μM) →ₗ[A] ((M ⧸ N) ⧸ LinearMap.range μP) :=
      Submodule.liftQ (LinearMap.range μM) ((LinearMap.range μP).mkQ.comp N.mkQ) (by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨N.mkQ x, by change Q • N.mkQ x = N.mkQ (Q • x); rw [map_smul]⟩)
    have hf1_inj : Function.Injective f1 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker] at hz
      change (LinearMap.range μM).mkQ x.1 = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact (Submodule.Quotient.mk_eq_zero K).mpr hz
    have hg1_surj : Function.Surjective g1 := by
      intro z
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ p
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hex1 : Function.Exact f1 g1 := by
      intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      constructor
      · intro h0
        change (LinearMap.range μP).mkQ (N.mkQ x) = 0 at h0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
        rcases h0 with ⟨p, hp⟩
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ p
        have hsub : x - Q • y ∈ N := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
          exact sub_eq_zero.mpr (by simpa [μP] using hp.symm)
        refine ⟨Submodule.Quotient.mk ⟨x - Q • y, hsub⟩, ?_⟩
        change Submodule.Quotient.mk (x - Q • y) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        exact ⟨-y, by change Q • (-y) = x - Q • y - x; rw [smul_neg]; abel⟩
      · rintro ⟨w, hw⟩
        rw [← hw]
        obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ w
        change (LinearMap.range μP).mkQ (N.mkQ x'.1) = 0
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr x'.2]; rfl
    exact Module.length_eq_add_of_exact f1 g1 hf1_inj hg1_surj hex1
  -- Eq 2: `0 → K ⧸ range μN → N ⧸ range μN → N ⧸ K → 0`
  have hle : LinearMap.range μN ≤ K := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.1, rfl⟩
  let qK := Submodule.comap K.subtype (LinearMap.range μN)
  have hlen2 : Module.length A (N ⧸ LinearMap.range μN) =
      Module.length A (K ⧸ qK) + Module.length A (N ⧸ K) := by
    let f2 : (K ⧸ qK) →ₗ[A] (N ⧸ LinearMap.range μN) :=
      Submodule.liftQ qK ((LinearMap.range μN).mkQ.comp K.subtype) (fun _ hx => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact hx)
    let g2 : (N ⧸ LinearMap.range μN) →ₗ[A] (N ⧸ K) := Submodule.factor hle
    have hf2_inj : Function.Injective f2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker] at hz
      change (LinearMap.range μN).mkQ x.1 = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact (Submodule.Quotient.mk_eq_zero qK).mpr hz
    have hex2 : Function.Exact f2 g2 := by
      intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      constructor
      · intro h0
        change K.mkQ x = 0 at h0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
        exact ⟨Submodule.Quotient.mk ⟨x, h0⟩, rfl⟩
      · rintro ⟨w, hw⟩
        rw [← hw]
        obtain ⟨x', rfl⟩ := Submodule.Quotient.mk_surjective _ w
        change K.mkQ x'.1 = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact x'.2
    exact Module.length_eq_add_of_exact f2 g2 hf2_inj (Submodule.factor_surjective hle) hex2
  -- Step 3: `LinearMap.ker μP ≃ₗ[A] K ⧸ qK` via `[x] ↦ [Q • x]`!
  have hlen3 : Module.length A (LinearMap.ker μP) = Module.length A (K ⧸ qK) := by
    let φ : LinearMap.ker μP →ₗ[A] (K ⧸ qK) :=
      { toFun := fun z =>
          let x := Quotient.out z.1
          have hxQ : Q • x ∈ N := by
            have h1 : μP z.1 = 0 := z.2
            have h2 : N.mkQ (Q • x) = 0 := by
              rw [map_smul]; change μP (Submodule.Quotient.mk x) = 0
              rw [show (Submodule.Quotient.mk x : M ⧸ N) = z.1 from Quotient.out_eq z.1]
              exact h1
            exact (Submodule.Quotient.mk_eq_zero N).mp h2
          Submodule.Quotient.mk ⟨⟨Q • x, hxQ⟩, ⟨x, rfl⟩⟩
        map_add' := fun z₁ z₂ => by
          set x₁ := Quotient.out z₁.1
          set x₂ := Quotient.out z₂.1
          set x₁₂ := Quotient.out (z₁ + z₂).1
          have hdiff : x₁₂ - (x₁ + x₂) ∈ N := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add]
            have h1 : (Submodule.Quotient.mk x₁ : M ⧸ N) = z₁.1 := Quotient.out_eq z₁.1
            have h2 : (Submodule.Quotient.mk x₂ : M ⧸ N) = z₂.1 := Quotient.out_eq z₂.1
            have h12 : (Submodule.Quotient.mk x₁₂ : M ⧸ N) = (z₁ + z₂).1 := Quotient.out_eq (z₁ + z₂).1
            rw [h1, h2, h12]; exact sub_self _
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
          refine ⟨⟨x₁₂ - (x₁ + x₂), hdiff⟩, Subtype.ext ?_⟩
          change Q • (x₁₂ - (x₁ + x₂)) = Q • x₁₂ - (Q • x₁ + Q • x₂)
          rw [smul_sub, smul_add]
        map_smul' := fun r z => by
          set x := Quotient.out z.1
          set xr := Quotient.out (r • z).1
          have hdiff : xr - r • x ∈ N := by
            rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
            have h1 : (Submodule.Quotient.mk x : M ⧸ N) = z.1 := Quotient.out_eq z.1
            have h2 : (Submodule.Quotient.mk xr : M ⧸ N) = (r • z).1 := Quotient.out_eq (r • z).1
            rw [h1, h2]; exact sub_self _
          change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
          refine ⟨⟨xr - r • x, hdiff⟩, Subtype.ext ?_⟩
          change Q • (xr - r • x) = Q • xr - r • (Q • x)
          rw [smul_sub, smul_comm Q r x] }
    have hφ_bij : Function.Bijective φ := by
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        rw [LinearMap.mem_ker] at hz
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hz
        rw [Submodule.Quotient.mk_eq_zero] at hz
        rcases hz with ⟨y, hy⟩
        have hQx : Q • y.1 = Q • Quotient.out z.1 := congr_arg Subtype.val hy
        have hyx : y.1 = Quotient.out z.1 := hQ_inj hQx
        apply Subtype.ext
        rw [← Quotient.out_eq z.1, ← hyx]
        exact (Submodule.Quotient.mk_eq_zero N).mpr y.2
      · intro w
        obtain ⟨⟨y, x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        have hxker : (Submodule.Quotient.mk x : M ⧸ N) ∈ LinearMap.ker μP := by
          rw [LinearMap.mem_ker]
          change N.mkQ (Q • x) = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change Q • x = y.1 at hx; rw [hx]; exact y.2
        refine ⟨⟨Submodule.Quotient.mk x, hxker⟩, ?_⟩
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Submodule.Quotient.eq]
        set x' := Quotient.out (Submodule.Quotient.mk x : M ⧸ N)
        have hdiff : x' - x ∈ N := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
          rw [show (Submodule.Quotient.mk x' : M ⧸ N) = Submodule.Quotient.mk x from Quotient.out_eq _,
            sub_self]
        refine ⟨⟨x' - x, hdiff⟩, Subtype.ext ?_⟩
        change Q • (x' - x) = Q • x' - y.1
        rw [smul_sub, show Q • x = y.1 from hx]
    exact (LinearEquiv.ofBijective φ hφ_bij).length_eq
  dsimp only
  rw [hlen1, hlen2, hlen3]
  ac_rfl

/-- Any maximal ideal `𝔪 : Ideal A` has quotient `A ⧸ 𝔪` of length `1`. -/
private lemma length_quot_maximal {A : Type*} [CommRing A] {𝔪 : Ideal A} (h𝔪 : 𝔪.IsMaximal) :
    Module.length A (A ⧸ 𝔪) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff]
  have : 𝔪.IsMaximal := h𝔪
  have : Nontrivial (A ⧸ 𝔪) := Submodule.Quotient.nontrivial_iff.mpr h𝔪.ne_top
  refine ⟨fun N => ?_⟩
  let I : Ideal A := Submodule.comap (Ideal.Quotient.mkₐ A 𝔪).toLinearMap N
  have hle : 𝔪 ≤ I := fun a ha => by
    change Ideal.Quotient.mk 𝔪 a ∈ N
    rw [(Ideal.Quotient.eq_zero_iff_mem (I := 𝔪)).mpr ha]
    exact N.zero_mem
  by_cases htop : I = ⊤
  · right
    rw [Submodule.eq_top_iff']
    intro z; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ I := by rw [htop]; trivial
    exact ha
  · left
    have heq : 𝔪 = I := h𝔪.eq_of_le htop hle
    rw [Submodule.eq_bot_iff]
    intro z hz; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    have ha : a ∈ 𝔪 := by rw [heq]; exact hz
    exact (Ideal.Quotient.eq_zero_iff_mem (I := 𝔪)).mpr ha

/-- Transporting `length(M ⧸ Q • M)` across an `A`-linear equivalence. -/
private lemma length_coker_lsmul_eq_of_equiv
    {A M₁ M₂ : Type*} [CommRing A] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (e : M₁ ≃ₗ[A] M₂) (Q : A) :
    Module.length A (M₁ ⧸ LinearMap.range (LinearMap.lsmul A M₁ Q)) =
      Module.length A (M₂ ⧸ LinearMap.range (LinearMap.lsmul A M₂ Q)) := by
  let f : (M₁ ⧸ LinearMap.range (LinearMap.lsmul A M₁ Q)) →ₗ[A]
      (M₂ ⧸ LinearMap.range (LinearMap.lsmul A M₂ Q)) :=
    Submodule.liftQ _ ((LinearMap.range (LinearMap.lsmul A M₂ Q)).mkQ.comp e.toLinearMap) (by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨e x, by rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, LinearEquiv.coe_toLinearMap, map_smul]⟩)
  have hf_bij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [LinearMap.mem_ker] at hz
      change (LinearMap.range _).mkQ (e x) = 0 at hz
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      rcases hz with ⟨y, hy⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨e.symm y, e.injective ?_⟩
      rw [LinearMap.lsmul_apply, map_smul, e.apply_symm_apply]
      exact hy
    · intro z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      exact ⟨Submodule.Quotient.mk (e.symm y), by
        change (LinearMap.range _).mkQ (e (e.symm y)) = _
        rw [e.apply_symm_apply]; rfl⟩
  exact (LinearEquiv.ofBijective f hf_bij).length_eq

/-- For `N₁ ≤ N₂` in `Submodule A M`, `Submodule.comap N₂.subtype N₁` has the same `Q`-cokernel
length as `N₁`. -/
private lemma length_coker_lsmul_comap_eq
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {N₁ N₂ : Submodule A M} (hle : N₁ ≤ N₂) (Q : A) :
    Module.length A (Submodule.comap N₂.subtype N₁ ⧸
        LinearMap.range (LinearMap.lsmul A (Submodule.comap N₂.subtype N₁) Q)) =
      Module.length A (N₁ ⧸ LinearMap.range (LinearMap.lsmul A N₁ Q)) := by
  let e : Submodule.comap N₂.subtype N₁ ≃ₗ[A] N₁ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact length_coker_lsmul_eq_of_equiv e Q

/-- Transporting `Module.length (Localization S) (LocalizedModule S _)` across an `A`-linear equiv. -/
private lemma length_localizedModule_eq_of_equiv
    {A M₁ M₂ : Type*} [CommRing A] [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (S : Submonoid A) (e : M₁ ≃ₗ[A] M₂) :
    Module.length (Localization S) (LocalizedModule S M₁) =
      Module.length (Localization S) (LocalizedModule S M₂) := by
  let eL : LocalizedModule S M₁ ≃ₗ[Localization S] LocalizedModule S M₂ :=
    LinearEquiv.ofLinearMap (LocalizedModule.map S e.toLinearMap)
      (LocalizedModule.map S e.symm.toLinearMap)
      (by ext x; induction x using LocalizedModule.induction_on with
          | h a t =>
            change LocalizedModule.map S e.toLinearMap (LocalizedModule.map S e.symm.toLinearMap (LocalizedModule.mk a t)) = _
            rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LinearEquiv.coe_toLinearMap,
              LinearEquiv.coe_toLinearMap, e.apply_symm_apply]; rfl)
      (by ext x; induction x using LocalizedModule.induction_on with
          | h a t =>
            change LocalizedModule.map S e.symm.toLinearMap (LocalizedModule.map S e.toLinearMap (LocalizedModule.mk a t)) = _
            rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LinearEquiv.coe_toLinearMap,
              LinearEquiv.coe_toLinearMap, e.symm_apply_apply]; rfl)
  exact eL.length_eq

/-- For `N₁ ≤ N₂` in `Submodule A M`, localizing `Submodule.comap N₂.subtype N₁` has the same
length as localizing `N₁`. -/
private lemma length_localizedModule_comap_eq
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (S : Submonoid A) {N₁ N₂ : Submodule A M} (hle : N₁ ≤ N₂) :
    Module.length (Localization S) (LocalizedModule S (Submodule.comap N₂.subtype N₁)) =
      Module.length (Localization S) (LocalizedModule S N₁) := by
  let e : Submodule.comap N₂.subtype N₁ ≃ₗ[A] N₁ :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact length_localizedModule_eq_of_equiv S e

/-- Exactness of localization on module lengths along `0 → N → M → M ⧸ N → 0`. -/
private lemma length_localizedModule_add_of_submodule
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (S : Submonoid A) (N : Submodule A M) :
    Module.length (Localization S) (LocalizedModule S M) =
      Module.length (Localization S) (LocalizedModule S N) +
      Module.length (Localization S) (LocalizedModule S (M ⧸ N)) := by
  let fL := LocalizedModule.map S N.subtype
  let gL := LocalizedModule.map S N.mkQ
  have hfL_inj : Function.Injective fL := by
    intro a b hab
    induction a using LocalizedModule.induction_on with
    | h x₁ t₁ =>
      induction b using LocalizedModule.induction_on with
      | h x₂ t₂ =>
        rw [LocalizedModule.map_mk, LocalizedModule.map_mk, LocalizedModule.mk_eq] at hab
        rw [LocalizedModule.mk_eq]
        rcases hab with ⟨u, hu⟩
        exact ⟨u, Subtype.ext hu⟩
  have hgL_surj : Function.Surjective gL := by
    intro y
    induction y using LocalizedModule.induction_on with
    | h q t =>
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
      exact ⟨LocalizedModule.mk x t, by rw [LocalizedModule.map_mk]⟩
  have hexL : Function.Exact fL gL := by
    intro z
    induction z using LocalizedModule.induction_on with
    | h x t =>
      constructor
      · intro h0
        rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (S := S) (1 : S),
          LocalizedModule.mk_eq] at h0
        rcases h0 with ⟨u, hu⟩
        simp only [one_smul, smul_zero] at hu
        have hux : (u : A) • x ∈ N := by
          rw [← Submodule.Quotient.mk_eq_zero]
          have hu' : N.mkQ ((u : A) • x) = 0 := by rw [map_smul]; exact hu
          exact hu'
        refine ⟨LocalizedModule.mk ⟨(u : A) • x, hux⟩ (u * t), ?_⟩
        rw [LocalizedModule.map_mk, Submodule.subtype_apply, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        rw [one_smul, one_smul]
        change (t : A) • (u : A) • x = ((u * t : S) : A) • x
        rw [Submonoid.coe_mul, mul_comm, mul_smul]
      · rintro ⟨a, ha⟩
        rw [← ha]
        induction a using LocalizedModule.induction_on with
        | h y r =>
          rw [LocalizedModule.map_mk, LocalizedModule.map_mk, Submodule.subtype_apply,
            Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr y.2, LocalizedModule.zero_mk]
  exact Module.length_eq_add_of_exact fL gL hfL_inj hgL_surj hexL

/-- Helper: `algebraMap A (Localization S) s • mk x s = mk x 1` in `LocalizedModule S M`. -/
private lemma algebraMap_smul_localizedModule_mk
    {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (S : Submonoid A) (x : M) (s : S) :
    algebraMap A (Localization S) s.1 • LocalizedModule.mk x s = LocalizedModule.mk x 1 := by
  rw [algebraMap_smul, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  rw [one_smul, one_smul, one_smul]
  rfl

/-- Localizing `A ⧸ I` at `𝔮.primeCompl` has the same `Localization.AtPrime 𝔮`-length as
`Localization.AtPrime 𝔮 ⧸ Ideal.map (algebraMap A _) I`. -/
private lemma length_localizedModule_quot_ideal
    {A : Type*} [CommRing A] (I 𝔮 : Ideal A) [𝔮.IsPrime] :
    Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (A ⧸ I)) =
      Module.length (Localization.AtPrime 𝔮)
        (Localization.AtPrime 𝔮 ⧸ Ideal.map (algebraMap A (Localization.AtPrime 𝔮)) I) := by
  classical
  let A𝔮 := Localization.AtPrime 𝔮
  let I𝔮 : Ideal A𝔮 := Ideal.map (algebraMap A A𝔮) I
  let fA : (A ⧸ I) →ₗ[A] (A𝔮 ⧸ I𝔮) :=
    Submodule.liftQ I ((Ideal.Quotient.mkₐ A I𝔮).toLinearMap.comp (Algebra.linearMap A A𝔮)) (by
      intro a ha
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Algebra.linearMap_apply]
      change Ideal.Quotient.mk I𝔮 (algebraMap A A𝔮 a) = 0
      exact (Ideal.Quotient.eq_zero_iff_mem (I := I𝔮)).mpr (Ideal.mem_map_of_mem _ ha))
  have hunit : ∀ s : 𝔮.primeCompl, IsUnit ((algebraMap A (Module.End A (A𝔮 ⧸ I𝔮))) s.1) := fun s => by
    obtain ⟨v, hv⟩ := IsLocalization.map_units A𝔮 s
    rw [Module.End.isUnit_iff]
    refine ⟨fun x y hxy => ?_, fun y => ⟨(v⁻¹ : A𝔮ˣ).1 • y, ?_⟩⟩
    · have h1 : algebraMap A A𝔮 s.1 • x = algebraMap A A𝔮 s.1 • y := by
        simpa [algebraMap_smul] using hxy
      have h2 := congr_arg ((v⁻¹ : A𝔮ˣ).1 • ·) h1
      simpa [smul_smul, ← hv, Units.inv_mul] using h2
    · change (s : A) • ((v⁻¹ : A𝔮ˣ).1 • y) = y
      rw [← algebraMap_smul A𝔮 s.1, smul_smul, ← hv, Units.mul_inv, one_smul]
  let φ : LocalizedModule 𝔮.primeCompl (A ⧸ I) →ₗ[A𝔮] (A𝔮 ⧸ I𝔮) :=
    LocalizedModule.lift 𝔮.primeCompl fA hunit
  have hφ_mk : ∀ (a : A) (s : 𝔮.primeCompl),
      φ (LocalizedModule.mk (Ideal.Quotient.mk I a) s) =
        Ideal.Quotient.mk I𝔮 (IsLocalization.mk' A𝔮 a s) := fun a s => by
    obtain ⟨v, hv⟩ := IsLocalization.map_units A𝔮 s
    suffices h : algebraMap A A𝔮 s.1 • φ (LocalizedModule.mk (Ideal.Quotient.mk I a) s) =
        algebraMap A A𝔮 s.1 • Ideal.Quotient.mk I𝔮 (IsLocalization.mk' A𝔮 a s) by
      have h2 := congr_arg ((v⁻¹ : A𝔮ˣ).1 • ·) h
      simpa [smul_smul, ← hv, Units.inv_mul] using h2
    rw [← map_smul, algebraMap_smul_localizedModule_mk]
    have hlift : φ (LocalizedModule.mk (Ideal.Quotient.mk I a) 1) = fA (Ideal.Quotient.mk I a) :=
      LocalizedModule.lift_mk_one 𝔮.primeCompl fA hunit (Ideal.Quotient.mk I a)
    rw [hlift]
    change Ideal.Quotient.mk I𝔮 (algebraMap A A𝔮 a) =
      Ideal.Quotient.mk I𝔮 (algebraMap A A𝔮 s.1 * IsLocalization.mk' A𝔮 a s)
    rw [IsLocalization.mk'_spec' A𝔮 a s]
  have hφ_bij : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      induction z using LocalizedModule.induction_on with
      | h q s =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [hφ_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
        obtain ⟨⟨⟨b, hbI⟩, u⟩, hbu⟩ := (IsLocalization.mem_map_algebraMap_iff 𝔮.primeCompl A𝔮).mp hz
        have heq_mk : IsLocalization.mk' A𝔮 a s = IsLocalization.mk' A𝔮 b u := by
          obtain ⟨vu, hvu⟩ := IsLocalization.map_units A𝔮 u
          suffices h : algebraMap A A𝔮 u.1 * IsLocalization.mk' A𝔮 a s =
              algebraMap A A𝔮 u.1 * IsLocalization.mk' A𝔮 b u by
            have h2 := congr_arg ((vu⁻¹ : A𝔮ˣ).1 * ·) h
            simpa [← mul_assoc, ← hvu, Units.inv_mul] using h2
          rw [IsLocalization.mk'_spec' A𝔮 b u, mul_comm (algebraMap A A𝔮 u.1), ← hbu]
        have heq_alg : algebraMap A A𝔮 (u.1 * a) = algebraMap A A𝔮 (s.1 * b) :=
          (IsLocalization.mk'_eq_iff_eq (M := 𝔮.primeCompl) (S := A𝔮)).mp heq_mk
        obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists 𝔮.primeCompl A𝔮).mp heq_alg
        rw [← LocalizedModule.zero_mk (S := 𝔮.primeCompl) (1 : 𝔮.primeCompl), LocalizedModule.mk_eq]
        refine ⟨w * u, ?_⟩
        simp only [one_smul, smul_zero]
        change Ideal.Quotient.mk I ((w.1 * u.1) * a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        have hrel : (w.1 * u.1) * a = (w.1 * s.1) * b := by
          have h1 : w.1 * (u.1 * a) = w.1 * (s.1 * b) := by
            simpa [mul_comm, mul_left_comm] using hw
          rw [mul_assoc, h1, ← mul_assoc]
        rw [hrel]
        exact I.mul_mem_left _ hbI
    · intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective 𝔮.primeCompl x
      dsimp only at hx; subst hx
      exact ⟨LocalizedModule.mk (Ideal.Quotient.mk I a) s, hφ_mk a s⟩
  exact (LinearEquiv.ofBijective φ hφ_bij).length_eq

/-- Localizing `A ⧸ 𝔮` at `𝔮.primeCompl` has `Localization.AtPrime 𝔮`-length `1`. -/
private lemma length_localizedModule_quot_prime_self
    {A : Type*} [CommRing A] (𝔮 : Ideal A) [𝔮.IsPrime] :
    Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (A ⧸ 𝔮)) = 1 := by
  rw [length_localizedModule_quot_ideal 𝔮 𝔮, Localization.AtPrime.map_eq_maximalIdeal]
  exact length_quot_maximal (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime 𝔮))

set_option maxHeartbeats 600000 in
/-- Main prime-filtration length bound: if `Q` is a non-zero-divisor on `A ⧸ I` over a Noetherian
ring `A`, and every prime `𝔭 ≥ I` either satisfies `Q ∈ 𝔭 ∧ 𝔭.IsMaximal` or lies in `S`, then
`length_A(A ⧸ (I ⊔ ⟨Q⟩)) ≤ ∑ 𝔮 ∈ S.attach, length_{A_𝔮}(A_𝔮 ⧸ I A_𝔮) * length_A(A ⧸ (𝔮 ⊔ ⟨Q⟩))`. -/
theorem length_quot_smul_le_sum_primes
    {A : Type*} [CommRing A] [IsNoetherianRing A]
    (I : Ideal A) (Q : A)
    (hQ_reg : Function.Injective (fun x : A ⧸ I => Q • x))
    (S : Finset (Ideal A))
    (hS_prime : ∀ 𝔮 ∈ S, 𝔮.IsPrime)
    (hcover : ∀ 𝔭 : Ideal A, 𝔭.IsPrime → I ≤ 𝔭 →
      (Q ∈ 𝔭 → 𝔭.IsMaximal) ∧ (Q ∉ 𝔭 → 𝔭 ∈ S)) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {Q})) ≤
      ∑ 𝔮 ∈ S.attach,
        (have : 𝔮.1.IsPrime := hS_prime 𝔮.1 𝔮.2;
          Module.length (Localization.AtPrime 𝔮.1)
            (Localization.AtPrime 𝔮.1 ⧸ Ideal.map (algebraMap A (Localization.AtPrime 𝔮.1)) I)) *
        Module.length A (A ⧸ (𝔮.1 ⊔ Ideal.span {Q})) := by
  classical
  let M := A ⧸ I
  obtain ⟨s, hs_head, hs_last⟩ := IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime A M
  -- Extract prime `𝔭 i` and iso `(s i.succ / s i) ≃ₗ[A] A / 𝔭 i` for each step `i : Fin s.length`
  have hstep : ∀ i : Fin s.length,
      ∃ (𝔭 : Ideal A) (_ : 𝔭.IsPrime),
        Nonempty ((s i.succ ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) ≃ₗ[A] (A ⧸ 𝔭)) := by
    intro i
    have hrel := s.step i
    rcases hrel with ⟨_, p, ⟨e⟩⟩
    exact ⟨p.1, p.2, ⟨e⟩⟩
  let 𝔭 : Fin s.length → Ideal A := fun i => Classical.choose (hstep i)
  have h𝔭_prime : ∀ i : Fin s.length, (𝔭 i).IsPrime := fun i =>
    Classical.choose (Classical.choose_spec (hstep i))
  have h𝔭_iso : ∀ i : Fin s.length,
      Nonempty ((s i.succ ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) ≃ₗ[A] (A ⧸ 𝔭 i)) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hstep i))
  -- Every `𝔭 i` contains `I` (since `I` annihilates `M = A ⧸ I`, hence `A ⧸ 𝔭 i`!)
  have hI_le : ∀ i : Fin s.length, I ≤ 𝔭 i := fun i a ha => by
    obtain ⟨e⟩ := h𝔭_iso i
    have h0 : a • (Ideal.Quotient.mk (𝔭 i) (1 : A)) = 0 := by
      have hx : a • e.symm (Ideal.Quotient.mk (𝔭 i) 1) = 0 := by
        obtain ⟨⟨x, _⟩, hx_eq⟩ := Submodule.Quotient.mk_surjective _ (e.symm (Ideal.Quotient.mk (𝔭 i) 1))
        rw [← hx_eq, ← Submodule.Quotient.mk_smul]
        have haM : a • x = 0 := by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          change Ideal.Quotient.mk I (a * r) = 0
          exact (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr (I.mul_mem_right r ha)
        rw [show a • (⟨x, _⟩ : s i.succ) = 0 from Subtype.ext haM]; rfl
      simpa using congr_arg e hx
    change Ideal.Quotient.mk (𝔭 i) (a * 1) = 0 at h0
    rw [mul_one] at h0
    exact (Ideal.Quotient.eq_zero_iff_mem (I := 𝔭 i)).mp h0
  -- Inductively compute `length(s k / Q • s k)` over `k ≤ s.length`!
  have hlen_prefix : ∀ k (hk : k ≤ s.length),
      Module.length A (s ⟨k, Nat.lt_succ_of_le hk⟩ ⧸
        LinearMap.range (LinearMap.lsmul A (s ⟨k, Nat.lt_succ_of_le hk⟩) Q)) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s.length => i.1 < k ∧ Q ∉ 𝔭 i),
        Module.length A (A ⧸ (𝔭 i ⊔ Ideal.span {Q})) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hbot : s ⟨0, Nat.lt_succ_of_le hk⟩ = ⊥ := hs_head
      have : Subsingleton (s ⟨0, Nat.lt_succ_of_le hk⟩ ⧸
          LinearMap.range (LinearMap.lsmul A (s ⟨0, Nat.lt_succ_of_le hk⟩) Q)) := by
        have : Subsingleton (s ⟨0, Nat.lt_succ_of_le hk⟩) := by
          rw [hbot]; infer_instance
        infer_instance
      rw [Module.length_eq_zero]
      simp
    | succ k ih =>
      intro hk
      let idx : Fin s.length := ⟨k, hk⟩
      let N : Submodule A (s idx.succ) := Submodule.comap (s idx.succ).subtype (s idx.castSucc)
      have hQ_sub : Function.Injective (fun x : s idx.succ => Q • x) := fun x y hxy =>
        Subtype.ext (hQ_reg (congr_arg Subtype.val hxy))
      have hstep_eq := length_coker_smul_add_ker_eq N Q hQ_sub
      -- Identify `N ≃ₗ[A] s idx.castSucc`
      have hle_step : s idx.castSucc ≤ s idx.succ := (s.step idx).1
      have hlen_N := length_coker_lsmul_comap_eq hle_step Q
      -- Transport `ker` and `coker` of `Q •` across `e : (s idx.succ ⧸ N) ≃ₗ[A] (A ⧸ 𝔭 idx)`
      obtain ⟨e⟩ := h𝔭_iso idx
      have hker_eq : Module.length A (LinearMap.ker (LinearMap.lsmul A (s idx.succ ⧸ N) Q)) =
          Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q)) := by
        let eK : LinearMap.ker (LinearMap.lsmul A (s idx.succ ⧸ N) Q) ≃ₗ[A]
            LinearMap.ker (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q) :=
          { toFun := fun x => ⟨e x.1, by
              rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← map_smul,
                show Q • x.1 = 0 from x.2, map_zero]⟩
            invFun := fun y => ⟨e.symm y.1, by
              rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← map_smul,
                show Q • y.1 = 0 from y.2, map_zero]⟩
            map_add' := fun _ _ => Subtype.ext (map_add e _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul e _ _)
            left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
            right_inv := fun _ => Subtype.ext (e.apply_symm_apply _) }
        exact eK.length_eq
      have hcok_eq := length_coker_lsmul_eq_of_equiv e Q
      dsimp only at hstep_eq
      rw [hlen_N, hker_eq, hcok_eq] at hstep_eq
      -- Split filter at `idx`
      have hfilt : Finset.univ.filter (fun i : Fin s.length => i.1 < k + 1 ∧ Q ∉ 𝔭 i) =
          if Q ∉ 𝔭 idx then
            insert idx (Finset.univ.filter (fun i : Fin s.length => i.1 < k ∧ Q ∉ 𝔭 i))
          else
            Finset.univ.filter (fun i : Fin s.length => i.1 < k ∧ Q ∉ 𝔭 i) := by
        ext i; by_cases hQ : Q ∉ 𝔭 idx
        · rw [ite_eq_left hQ]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hlt, hiQ⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr ⟨h, hiQ⟩
            · exact Or.inl h
          · rintro (heq | ⟨hlt, hiQ⟩)
            · exact ⟨by rw [heq]; exact Nat.lt_succ_self k, by rwa [show i = idx from Fin.ext heq]⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hiQ⟩
        · rw [ite_eq_right hQ]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hiQ⟩
            refine ⟨?_, hiQ⟩
            have hne : i ≠ idx := fun heq => hQ (heq ▸ hiQ)
            have : i.1 ≠ k := fun h => hne (Fin.ext h)
            omega
          · rintro ⟨hlt, hiQ⟩; exact ⟨by omega, hiQ⟩
      have hidx_notMem : idx ∉ Finset.univ.filter (fun i : Fin s.length => i.1 < k ∧ Q ∉ 𝔭 i) := by
        simp [idx]
      by_cases hQ : Q ∈ 𝔭 idx
      · -- `Q ∈ 𝔭 idx` ⇒ `𝔭 idx` is maximal ⇒ `ker = A/𝔭`, `coker = A/𝔭`, both length `1`, cancel!
        have hmax : (𝔭 idx).IsMaximal := (hcover (𝔭 idx) (h𝔭_prime idx) (hI_le idx)).1 hQ
        have hQ_zero : LinearMap.lsmul A (A ⧸ 𝔭 idx) Q = 0 := by
          apply LinearMap.ext; intro z
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
          change Ideal.Quotient.mk (𝔭 idx) (Q * a) = 0
          exact (Ideal.Quotient.eq_zero_iff_mem (I := 𝔭 idx)).mpr ((𝔭 idx).mul_mem_right a hQ)
        have hker_top : Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q)) = 1 := by
          rw [hQ_zero, LinearMap.ker_zero, Submodule.topEquiv.length_eq]
          exact length_quot_maximal hmax
        have hcok_bot : Module.length A ((A ⧸ 𝔭 idx) ⧸ LinearMap.range (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q)) = 1 := by
          rw [hQ_zero, LinearMap.range_zero, (Submodule.quotEquivOfEqBot ⊥ rfl).length_eq]
          exact length_quot_maximal hmax
        rw [hker_top, hcok_bot] at hstep_eq
        have hcancel := WithTop.add_right_cancel (ENat.natCast_ne_top 1) hstep_eq
        rw [hfilt, ite_eq_right (not_not.mpr hQ), ← ih (Nat.le_of_succ_le hk)]
        exact hcancel
      · -- `Q ∉ 𝔭 idx` ⇒ `ker = ⊥` and `(A/𝔭) / Q(A/𝔭) ≃ A / (𝔭 ⊔ ⟨Q⟩)`!
        have hker_bot : Module.length A (LinearMap.ker (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q)) = 0 := by
          have : LinearMap.ker (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q) = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro z hz
            obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
            rw [LinearMap.mem_ker] at hz
            change Ideal.Quotient.mk (𝔭 idx) (Q * a) = 0 at hz
            rw [Ideal.Quotient.eq_zero_iff_mem] at hz
            have ha := ((h𝔭_prime idx).mem_or_mem hz).resolve_left hQ
            exact (Ideal.Quotient.eq_zero_iff_mem (I := 𝔭 idx)).mpr ha
          rw [this]; exact Module.length_eq_zero
        have hcok_iso : Module.length A ((A ⧸ 𝔭 idx) ⧸ LinearMap.range (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q)) =
            Module.length A (A ⧸ (𝔭 idx ⊔ Ideal.span {Q})) := by
          let fSup : (A ⧸ (𝔭 idx ⊔ Ideal.span {Q})) →ₗ[A]
              ((A ⧸ 𝔭 idx) ⧸ LinearMap.range (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q)) :=
            Submodule.liftQ (𝔭 idx ⊔ Ideal.span {Q})
              ((LinearMap.range (LinearMap.lsmul A (A ⧸ 𝔭 idx) Q)).mkQ.comp (Ideal.Quotient.mkₐ A (𝔭 idx)).toLinearMap)
              (by
                intro a ha
                rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                  Submodule.Quotient.mk_eq_zero]
                rw [Submodule.mem_sup] at ha
                rcases ha with ⟨b, hb, c, hc, rfl⟩
                rw [Ideal.mem_span_singleton] at hc
                rcases hc with ⟨d, rfl⟩
                refine ⟨Ideal.Quotient.mk (𝔭 idx) d, ?_⟩
                change Ideal.Quotient.mk (𝔭 idx) (Q * d) = Ideal.Quotient.mk (𝔭 idx) (b + Q * d)
                rw [map_add, (Ideal.Quotient.eq_zero_iff_mem (I := 𝔭 idx)).mpr hb, zero_add])
          have hfSup_bij : Function.Bijective fSup := by
            constructor
            · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
              intro z hz
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
              rw [LinearMap.mem_ker] at hz
              change (LinearMap.range _).mkQ (Ideal.Quotient.mk (𝔭 idx) a) = 0 at hz
              rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
              rcases hz with ⟨w, hw⟩
              obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective w
              change Ideal.Quotient.mk (𝔭 idx) (Q * d) = Ideal.Quotient.mk (𝔭 idx) a at hw
              have hsub : a - Q * d ∈ 𝔭 idx := (Ideal.Quotient.eq (I := 𝔭 idx)).mp hw.symm
              rw [Ideal.Quotient.eq_zero_iff_mem]
              have ha_eq : a = (a - Q * d) + Q * d := by ring
              rw [ha_eq]
              exact Ideal.add_mem _ (Ideal.mem_sup_left hsub)
                (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨d, rfl⟩))
            · intro z
              obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
              obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective w
              exact ⟨Ideal.Quotient.mk _ a, rfl⟩
          exact (LinearEquiv.ofBijective fSup hfSup_bij).length_eq.symm
        rw [hker_bot, add_zero, hcok_iso] at hstep_eq
        have hIH := ih (Nat.le_of_succ_le hk)
        rw [hfilt, ite_eq_left hQ, Finset.sum_insert hidx_notMem, add_comm (Module.length A (A ⧸ (𝔭 idx ⊔ Ideal.span {Q})))]
        exact hstep_eq.trans (congr_arg (· + _) hIH)
  -- Evaluate at `k = s.length` and connect `s.last = ⊤` to `A ⧸ (I ⊔ Ideal.span {Q})`
  have htop_len : Module.length A (A ⧸ (I ⊔ Ideal.span {Q})) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s.length => Q ∉ 𝔭 i),
        Module.length A (A ⧸ (𝔭 i ⊔ Ideal.span {Q})) := by
    have hfull := hlen_prefix s.length le_rfl
    have hfilt_eq : Finset.univ.filter (fun i : Fin s.length => i.1 < s.length ∧ Q ∉ 𝔭 i) =
        Finset.univ.filter (fun i : Fin s.length => Q ∉ 𝔭 i) := by
      ext i; simp
    rw [hfilt_eq] at hfull
    rw [← hfull]
    -- `A ⧸ (I ⊔ Ideal.span {Q}) ≃ₗ[A] s.last ⧸ range (Q •)`
    let eTop : M ≃ₗ[A] s ⟨s.length, Nat.lt_succ_self _⟩ :=
      Submodule.topEquiv.symm.trans (LinearEquiv.ofEq ⊤ _ hs_last.symm)
    let fTop : (A ⧸ (I ⊔ Ideal.span {Q})) →ₗ[A]
        (s ⟨s.length, Nat.lt_succ_self _⟩ ⧸ LinearMap.range (LinearMap.lsmul A _ Q)) :=
      Submodule.liftQ (I ⊔ Ideal.span {Q})
        ((LinearMap.range _).mkQ.comp (eTop.toLinearMap.comp (Ideal.Quotient.mkₐ A I).toLinearMap))
        (by
          intro a ha
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          rw [Submodule.mem_sup] at ha
          rcases ha with ⟨b, hb, c, hc, rfl⟩
          rw [Ideal.mem_span_singleton] at hc
          rcases hc with ⟨d, rfl⟩
          refine ⟨eTop (Ideal.Quotient.mk I d), ?_⟩
          change Q • eTop (Ideal.Quotient.mk I d) = eTop (Ideal.Quotient.mk I (b + Q * d))
          rw [← map_smul]; congr 1
          change Ideal.Quotient.mk I (Q * d) = Ideal.Quotient.mk I (b + Q * d)
          rw [map_add, (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr hb, zero_add])
    have hfTop_bij : Function.Bijective fTop := by
      constructor
      · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro z hz
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [LinearMap.mem_ker] at hz
        change (LinearMap.range _).mkQ (eTop (Ideal.Quotient.mk I a)) = 0 at hz
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
        rcases hz with ⟨w, hw⟩
        obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (eTop.symm w)
        have hQd : Ideal.Quotient.mk I (Q * d) = Ideal.Quotient.mk I a := by
          apply eTop.injective
          change eTop (Q • Ideal.Quotient.mk I d) = _
          rw [map_smul, hd, eTop.apply_symm_apply]; exact hw
        have hsub : a - Q * d ∈ I := (Ideal.Quotient.eq (I := I)).mp hQd.symm
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [show a = (a - Q * d) + Q * d by ring]
        exact Ideal.add_mem _ (Ideal.mem_sup_left hsub)
          (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨d, rfl⟩))
      · intro z
        obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (eTop.symm w)
        refine ⟨Ideal.Quotient.mk _ a, ?_⟩
        change (LinearMap.range _).mkQ (eTop (Ideal.Quotient.mk I a)) = _
        rw [ha, eTop.apply_symm_apply]; rfl
    exact (LinearEquiv.ofBijective fTop hfTop_bij).length_eq
  -- Group the sum by `𝔮 ∈ S`, and bound multiplicity of `𝔮` by localizing `s` at `𝔮.primeCompl`!
  have hmult_le : ∀ (𝔮 : Ideal A) (h𝔮S : 𝔮 ∈ S),
      have : 𝔮.IsPrime := hS_prime 𝔮 h𝔮S
      ((Finset.univ.filter (fun i : Fin s.length => 𝔭 i = 𝔮)).card : ENat) ≤
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸ Ideal.map (algebraMap A (Localization.AtPrime 𝔮)) I) := by
    intro 𝔮 h𝔮S
    have : 𝔮.IsPrime := hS_prime 𝔮 h𝔮S
    let A𝔮 := Localization.AtPrime 𝔮
    -- Inductively bound `#{i < k | 𝔭 i = 𝔮} ≤ length_{A𝔮}(LocalizedModule 𝔮.primeCompl (s k))`
    have hloc_prefix : ∀ k (hk : k ≤ s.length),
        ((Finset.univ.filter (fun i : Fin s.length => i.1 < k ∧ 𝔭 i = 𝔮)).card : ENat) ≤
          Module.length A𝔮 (LocalizedModule 𝔮.primeCompl (s ⟨k, Nat.lt_succ_of_le hk⟩)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        let idx : Fin s.length := ⟨k, hk⟩
        let N : Submodule A (s idx.succ) := Submodule.comap (s idx.succ).subtype (s idx.castSucc)
        have hle_step : s idx.castSucc ≤ s idx.succ := (s.step idx).1
        have hlen_L := length_localizedModule_add_of_submodule 𝔮.primeCompl N
        have hlen_LN := length_localizedModule_comap_eq 𝔮.primeCompl hle_step
        change ((Finset.univ.filter (fun i : Fin s.length => i.1 < k + 1 ∧ 𝔭 i = 𝔮)).card : ENat) ≤
          Module.length (Localization 𝔮.primeCompl) (LocalizedModule 𝔮.primeCompl (s idx.succ))
        rw [hlen_L, hlen_LN]
        have hIH := ih (Nat.le_of_succ_le hk)
        by_cases heq : 𝔭 idx = 𝔮
        · obtain ⟨e⟩ := h𝔭_iso idx
          have h1 : Module.length (Localization 𝔮.primeCompl) (LocalizedModule 𝔮.primeCompl (s idx.succ ⧸ N)) = 1 := by
            rw [length_localizedModule_eq_of_equiv 𝔮.primeCompl e, heq]
            exact length_localizedModule_quot_prime_self 𝔮
          rw [h1]
          have hcard : (Finset.univ.filter (fun i : Fin s.length => i.1 < k + 1 ∧ 𝔭 i = 𝔮)).card =
              (Finset.univ.filter (fun i : Fin s.length => i.1 < k ∧ 𝔭 i = 𝔮)).card + 1 := by
            have hset : Finset.univ.filter (fun i : Fin s.length => i.1 < k + 1 ∧ 𝔭 i = 𝔮) =
                insert idx (Finset.univ.filter (fun i : Fin s.length => i.1 < k ∧ 𝔭 i = 𝔮)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
              constructor
              · rintro ⟨hlt, hp⟩
                rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
                · exact Or.inr ⟨h, hp⟩
                · exact Or.inl h
              · rintro (h | ⟨hlt, hp⟩)
                · exact ⟨by rw [h]; exact Nat.lt_succ_self k, by rwa [show i = idx from Fin.ext h]⟩
                · exact ⟨Nat.lt_succ_of_lt hlt, hp⟩
            rw [hset, Finset.card_insert_of_notMem (by simp [idx])]
          rw [hcard, Nat.cast_add, Nat.cast_one]
          exact add_le_add hIH le_rfl
        · have hcard : (Finset.univ.filter (fun i : Fin s.length => i.1 < k + 1 ∧ 𝔭 i = 𝔮)).card =
              (Finset.univ.filter (fun i : Fin s.length => i.1 < k ∧ 𝔭 i = 𝔮)).card := by
            congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hp⟩
              refine ⟨?_, hp⟩
              have hne : i ≠ idx := fun h => heq (h ▸ hp)
              have : i.1 ≠ k := fun h => hne (Fin.ext h)
              omega
            · rintro ⟨hlt, hp⟩; exact ⟨by omega, hp⟩
          rw [hcard]
          exact hIH.trans le_self_add
    have hfull := hloc_prefix s.length le_rfl
    have hfilt_eq : Finset.univ.filter (fun i : Fin s.length => i.1 < s.length ∧ 𝔭 i = 𝔮) =
        Finset.univ.filter (fun i : Fin s.length => 𝔭 i = 𝔮) := by ext i; simp
    rw [hfilt_eq] at hfull
    let eLast : s ⟨s.length, Nat.lt_succ_self _⟩ ≃ₗ[A] M :=
      (LinearEquiv.ofEq _ ⊤ hs_last).trans Submodule.topEquiv
    have hlen_last : Module.length (Localization.AtPrime 𝔮)
        (LocalizedModule 𝔮.primeCompl (s ⟨s.length, Nat.lt_succ_self _⟩)) =
        Module.length (Localization.AtPrime 𝔮)
          (Localization.AtPrime 𝔮 ⧸ Ideal.map (algebraMap A (Localization.AtPrime 𝔮)) I) := by
      rw [length_localizedModule_eq_of_equiv 𝔮.primeCompl eLast]
      exact length_localizedModule_quot_ideal I 𝔮
    exact hfull.trans_eq hlen_last
  -- Combine `htop_len` and `hmult_le` by fibering over `𝔮 ∈ S.attach`!
  rw [htop_len]
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin s.length => Q ∉ 𝔭 i),
        Module.length A (A ⧸ (𝔭 i ⊔ Ideal.span {Q}))
      = ∑ 𝔮 ∈ S, ∑ i ∈ (Finset.univ.filter (fun i : Fin s.length => Q ∉ 𝔭 i)).filter (fun i => 𝔭 i = 𝔮),
          Module.length A (A ⧸ (𝔭 i ⊔ Ideal.span {Q})) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := 𝔭)]
        intro i hi
        exact (hcover (𝔭 i) (h𝔭_prime i) (hI_le i)).2 (Finset.mem_filter.mp hi).2
    _ = ∑ 𝔮 ∈ S.attach, ∑ i ∈ (Finset.univ.filter (fun i : Fin s.length => Q ∉ 𝔭 i)).filter (fun i => 𝔭 i = 𝔮.1),
          Module.length A (A ⧸ (𝔭 i ⊔ Ideal.span {Q})) := (Finset.sum_attach S _).symm
    _ ≤ ∑ 𝔮 ∈ S.attach,
          (have : 𝔮.1.IsPrime := hS_prime 𝔮.1 𝔮.2;
            Module.length (Localization.AtPrime 𝔮.1)
              (Localization.AtPrime 𝔮.1 ⧸ Ideal.map (algebraMap A (Localization.AtPrime 𝔮.1)) I)) *
          Module.length A (A ⧸ (𝔮.1 ⊔ Ideal.span {Q})) := by
        refine Finset.sum_le_sum fun 𝔮 _ => ?_
        have hconst : ∑ i ∈ (Finset.univ.filter (fun i : Fin s.length => Q ∉ 𝔭 i)).filter (fun i => 𝔭 i = 𝔮.1),
            Module.length A (A ⧸ (𝔭 i ⊔ Ideal.span {Q})) =
            (((Finset.univ.filter (fun i : Fin s.length => Q ∉ 𝔭 i)).filter (fun i => 𝔭 i = 𝔮.1)).card : ENat) *
              Module.length A (A ⧸ (𝔮.1 ⊔ Ideal.span {Q})) := by
          rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
            Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        have hcard_le : (((Finset.univ.filter (fun i : Fin s.length => Q ∉ 𝔭 i)).filter (fun i => 𝔭 i = 𝔮.1)).card : ENat) ≤
            ((Finset.univ.filter (fun i : Fin s.length => 𝔭 i = 𝔮.1)).card : ENat) :=
          Nat.cast_le.mpr (Finset.card_le_card (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi.2))
        exact mul_le_mul_of_nonneg_right (hcard_le.trans (hmult_le 𝔮.1 𝔮.2)) zero_le

end PrimeFiltrationLength

end Nesterenko1996.ZeroEst
