import Conjectures.Cuts.Refute8ea49e588c2cf24eec29be7d.AlgA

namespace JacobsonRefute.Alg

noncomputable section

section IdealizerNoetherianity

def idealizerSubalg {T : Type*} [Ring T] [Algebra ℂ T] (I : Submodule Tᵐᵒᵖ T) :
    Subalgebra ℂ T :=
  { carrier := { x : T | ∃ c : ℂ, x - algebraMap ℂ T c ∈ I }
    mul_mem' := by
      rintro x y ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      refine ⟨c₁ * c₂, ?_⟩
      have heq : x * y - algebraMap ℂ T (c₁ * c₂) =
          (x - algebraMap ℂ T c₁) * y + (y - algebraMap ℂ T c₂) * algebraMap ℂ T c₁ := by
        rw [map_mul, sub_mul, sub_mul, Algebra.commutes c₁ y, Algebra.commutes c₁ (algebraMap ℂ T c₂)]
        abel
      rw [heq]
      exact I.add_mem (I.smul_mem (MulOpposite.op y) h₁)
        (I.smul_mem (MulOpposite.op (algebraMap ℂ T c₁)) h₂)
    , add_mem' := by
      rintro x y ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
      refine ⟨c₁ + c₂, ?_⟩
      have heq : x + y - algebraMap ℂ T (c₁ + c₂) =
          (x - algebraMap ℂ T c₁) + (y - algebraMap ℂ T c₂) := by
        rw [map_add]; abel
      rw [heq]
      exact I.add_mem h₁ h₂
    algebraMap_mem' := fun c => ⟨c, by simp⟩ }

def rightMulOnQuot {T : Type*} [Ring T] [Algebra ℂ T] (I : Submodule Tᵐᵒᵖ T) (a : T) :
    (T ⧸ I.restrictScalars ℂ) →ₗ[ℂ] (T ⧸ I.restrictScalars ℂ) :=
  Submodule.mapQ (I.restrictScalars ℂ) (I.restrictScalars ℂ)
    { toFun := fun x => x * a
      map_add' := fun x y => add_mul x y a
      map_smul' := fun c x => by
        simp [Algebra.smul_def, mul_assoc] }
    (fun x hx => I.smul_mem (MulOpposite.op a) hx)

@[simp]
theorem rightMulOnQuot_mk {T : Type*} [Ring T] [Algebra ℂ T] (I : Submodule Tᵐᵒᵖ T) (a x : T) :
    rightMulOnQuot I a ((I.restrictScalars ℂ).mkQ x) = (I.restrictScalars ℂ).mkQ (x * a) := rfl

theorem idealizer_isUnit_of_not_mem {T : Type*} [Ring T] [Algebra ℂ T]
    {𝔪 : Ideal T} (hlocal : ∀ a : T, a ∉ 𝔪 → IsUnit a) (hnt : 𝔪 ≠ ⊤)
    {I : Submodule Tᵐᵒᵖ T} (hI_le : (I : Set T) ⊆ (𝔪 : Set T))
    (r : idealizerSubalg I) (hr : (r : T) ∉ I) : IsUnit r := by
  rcases r.2 with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    simp only [map_zero, sub_zero] at hc
    exact hr hc
  have hr_not_m : (r : T) ∉ 𝔪 := by
    intro hrm
    have hcm : algebraMap ℂ T c ∈ 𝔪 := by
      have heq : algebraMap ℂ T c = (r : T) - ((r : T) - algebraMap ℂ T c) := by abel
      rw [heq]
      exact 𝔪.sub_mem hrm (hI_le hc)
    have h1m : (1 : T) ∈ 𝔪 := by
      have : (1 : T) = algebraMap ℂ T c⁻¹ * algebraMap ℂ T c := by
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      rw [this]
      exact 𝔪.mul_mem_left _ hcm
    exact hnt (Ideal.eq_top_of_isUnit_mem 𝔪 h1m isUnit_one)
  obtain ⟨u, hu⟩ := hlocal (r : T) hr_not_m
  have hinv_mem : ((u⁻¹ : Tˣ) : T) ∈ idealizerSubalg I := by
    refine ⟨c⁻¹, ?_⟩
    have heq : ((u⁻¹ : Tˣ) : T) - algebraMap ℂ T c⁻¹ =
        -(((r : T) - algebraMap ℂ T c) * (algebraMap ℂ T c⁻¹ * ((u⁻¹ : Tˣ) : T))) := by
      have hcomm : algebraMap ℂ T c⁻¹ * ((r : T) - algebraMap ℂ T c) =
          ((r : T) - algebraMap ℂ T c) * algebraMap ℂ T c⁻¹ :=
        Algebra.commutes c⁻¹ _
      rw [← mul_assoc, ← hcomm, mul_assoc, sub_mul, mul_sub, ← hu]
      have h1 : algebraMap ℂ T c⁻¹ * ((u : T) * ((u⁻¹ : Tˣ) : T)) = algebraMap ℂ T c⁻¹ := by
        rw [Units.mul_inv, mul_one]
      have h2 : algebraMap ℂ T c⁻¹ * (algebraMap ℂ T c * ((u⁻¹ : Tˣ) : T)) = ((u⁻¹ : Tˣ) : T) := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      rw [h1, h2, neg_sub]
    rw [heq]
    exact I.neg_mem (I.smul_mem (MulOpposite.op (algebraMap ℂ T c⁻¹ * ((u⁻¹ : Tˣ) : T))) hc)
  refine isUnit_iff_exists.mpr ⟨⟨((u⁻¹ : Tˣ) : T), hinv_mem⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (r : T) * ((u⁻¹ : Tˣ) : T) = 1
    rw [← hu, Units.mul_inv]
  · change ((u⁻¹ : Tˣ) : T) * (r : T) = 1
    rw [← hu, Units.inv_mul]

theorem idealizer_mem_jacobson_iff {T : Type*} [Ring T] [Algebra ℂ T]
    {𝔪 : Ideal T} (hlocal : ∀ a : T, a ∉ 𝔪 → IsUnit a) (hnt : 𝔪 ≠ ⊤)
    {I : Submodule Tᵐᵒᵖ T} (hI_le : (I : Set T) ⊆ (𝔪 : Set T))
    (r : idealizerSubalg I) :
    r ∈ Ring.jacobson (idealizerSubalg I) ↔ (r : T) ∈ I := by
  have h1_not_m : (1 : T) ∉ 𝔪 := fun h1 => hnt (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one)
  have : Nontrivial (idealizerSubalg I) := ⟨⟨1, 0, fun h => by
    have h10 : (1 : T) = 0 := congr_arg Subtype.val h
    exact h1_not_m (h10.symm ▸ 𝔪.zero_mem)⟩⟩
  constructor
  · intro hr
    by_contra hrI
    have hunit : IsUnit r := idealizer_isUnit_of_not_mem hlocal hnt hI_le r hrI
    have htop : Ring.jacobson (idealizerSubalg I) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ hr hunit
    exact (Ring.jacobson_lt_top (idealizerSubalg I)).ne htop
  · intro hrI
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hyr : ((y * r : idealizerSubalg I) : T) ∈ I := by
      rcases y.2 with ⟨c, hc⟩
      have heq : (y : T) * (r : T) =
          ((y : T) - algebraMap ℂ T c) * (r : T) + (r : T) * algebraMap ℂ T c := by
        rw [sub_mul, Algebra.commutes c (r : T)]
        abel
      change (y : T) * (r : T) ∈ I
      rw [heq]
      exact I.add_mem (I.smul_mem (MulOpposite.op (r : T)) hc)
        (I.smul_mem (MulOpposite.op (algebraMap ℂ T c)) hrI)
    have hnotI : ((y * r + 1 : idealizerSubalg I) : T) ∉ I := by
      intro hmem
      have h1I : (1 : T) ∈ I := by
        have heq : (1 : T) = ((y * r + 1 : idealizerSubalg I) : T) -
            ((y * r : idealizerSubalg I) : T) := by
          change (1 : T) = ((y : T) * (r : T) + 1) - (y : T) * (r : T)
          abel
        rw [heq]
        exact I.sub_mem hmem hyr
      exact h1_not_m (hI_le h1I)
    obtain ⟨u, hu⟩ := idealizer_isUnit_of_not_mem hlocal hnt hI_le (y * r + 1) hnotI
    refine ⟨(u⁻¹ : (idealizerSubalg I)ˣ), ?_⟩
    rw [Submodule.mem_bot]
    have hmul : (u⁻¹ : (idealizerSubalg I)ˣ) * (y * r + 1) = 1 := by
      rw [← hu, Units.inv_mul]
    rw [mul_add, mul_one, ← mul_assoc] at hmul
    exact sub_eq_zero.mpr hmul

private abbrev rightModOverIdealizer {T : Type*} [Ring T] [Algebra ℂ T] (I : Submodule Tᵐᵒᵖ T)
    (M : Type*) [AddCommGroup M] [Module Tᵐᵒᵖ M] : Module (idealizerSubalg I)ᵐᵒᵖ M :=
  Module.compHom M (idealizerSubalg I).val.toRingHom.op

private theorem isNoetherian_of_finite_complex {T : Type*} [Ring T] [Algebra ℂ T]
    (I : Submodule Tᵐᵒᵖ T) (M : Type*) [AddCommGroup M] [Module Tᵐᵒᵖ M]
    [Module ℂ M] [IsScalarTower ℂ Tᵐᵒᵖ M] [Module.Finite ℂ M] :
    @IsNoetherian (idealizerSubalg I)ᵐᵒᵖ M _ _ (rightModOverIdealizer I M) := by
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ M := rightModOverIdealizer I M
  rw [← monotone_stabilizes_iff_noetherian]
  intro f
  let toComplex : Submodule (idealizerSubalg I)ᵐᵒᵖ M → Submodule ℂ M := fun N =>
    { carrier := N
      zero_mem' := N.zero_mem
      , add_mem' := fun ha hb => N.add_mem ha hb
      smul_mem' := fun c x hx => by
        have hsm : c • x = MulOpposite.op (algebraMap ℂ (idealizerSubalg I) c) • x := by
          have h1 : MulOpposite.op (algebraMap ℂ (idealizerSubalg I) c) • x =
              MulOpposite.op (algebraMap ℂ T c) • x := rfl
          rw [h1, ← MulOpposite.algebraMap_apply, ← smul_one_smul Tᵐᵒᵖ c x, Algebra.smul_def,
            mul_one]
        rw [hsm]
        exact N.smul_mem _ hx }
  have hmono : Monotone (toComplex ∘ f) := fun a b hab x hx => f.monotone hab hx
  have : IsNoetherian ℂ M := isNoetherian_of_isNoetherianRing_of_finite ℂ M
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨toComplex ∘ f, hmono⟩
  refine ⟨n, fun m hm => ?_⟩
  ext x
  have hEq : toComplex (f n) = toComplex (f m) := hn m hm
  change x ∈ toComplex (f n) ↔ x ∈ toComplex (f m)
  rw [hEq]

private theorem quot_mkQ_isNoetherian_step {T : Type*} [Ring T] [Algebra ℂ T]
    (I : Submodule Tᵐᵒᵖ T) (M : Type*) [AddCommGroup M] [Module Tᵐᵒᵖ M]
    (hstep : ∀ (N : ℕ →o @Submodule (idealizerSubalg I)ᵐᵒᵖ M _ _ (rightModOverIdealizer I M)),
      (∃ m, ∃ v ∈ N m, ∃ i ∈ I, MulOpposite.op i • v ≠ 0) →
      ∃ n, ∀ k ≥ n, N n = N k)
    (hkill : ∀ (N : ℕ →o @Submodule (idealizerSubalg I)ᵐᵒᵖ M _ _ (rightModOverIdealizer I M)),
      (∀ k, ∀ v ∈ N k, ∀ i ∈ I, MulOpposite.op i • v = 0) →
      ∃ n, ∀ k ≥ n, N n = N k) :
    @IsNoetherian (idealizerSubalg I)ᵐᵒᵖ M _ _ (rightModOverIdealizer I M) := by
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ M := rightModOverIdealizer I M
  rw [← monotone_stabilizes_iff_noetherian]
  intro N
  by_cases h : ∃ m, ∃ v ∈ N m, ∃ i ∈ I, MulOpposite.op i • v ≠ 0
  · exact hstep N h
  · push Not at h
    exact hkill N h

private theorem span_mul_ideal_le {T : Type*} [Ring T] [Algebra ℂ T]
    (I : Submodule Tᵐᵒᵖ T) (M : Type*) [AddCommGroup M] [Module Tᵐᵒᵖ M]
    (P : @Submodule (idealizerSubalg I)ᵐᵒᵖ M _ _ (rightModOverIdealizer I M)) :
    (Submodule.span Tᵐᵒᵖ { w : M | ∃ v ∈ P, ∃ i ∈ I, w = MulOpposite.op i • v } : Set M) ⊆
      (P : Set M) := by
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ M := rightModOverIdealizer I M
  intro w hw
  have hstrong : ∀ t : T, MulOpposite.op t • w ∈ P := by
    induction hw using Submodule.span_induction with
    | mem x hx =>
      intro t
      rcases hx with ⟨v, hv, i, hi, rfl⟩
      have hit : i * t ∈ I := I.smul_mem (MulOpposite.op t) hi
      let rit : idealizerSubalg I := ⟨i * t, ⟨0, by simpa using hit⟩⟩
      have heq : MulOpposite.op t • (MulOpposite.op i • v) = MulOpposite.op rit • v := by
        rw [smul_smul, ← MulOpposite.op_mul]
        rfl
      rw [heq]
      exact P.smul_mem (MulOpposite.op rit) hv
    | zero => intro t; rw [smul_zero]; exact P.zero_mem
    | add x y _ _ hx hy => intro t; rw [smul_add]; exact P.add_mem (hx t) (hy t)
    | smul s x _ hx =>
      intro t
      have heq : MulOpposite.op t • (s • x) = MulOpposite.op (MulOpposite.unop s * t) • x := by
        rw [smul_smul, MulOpposite.op_mul, MulOpposite.op_unop]
      rw [heq]
      exact hx (MulOpposite.unop s * t)
  simpa using hstrong 1

private theorem idealizer_isNoetherian_op_quot_I {T : Type*} [Ring T] [Algebra ℂ T]
    {I : Submodule Tᵐᵒᵖ T}
    (hfull : ∀ a : T, (∀ i ∈ I, a * i ∈ I) → a ∈ idealizerSubalg I)
    (hcodim : ∀ G : Submodule Tᵐᵒᵖ T, I < G → Module.Finite ℂ (T ⧸ G.restrictScalars ℂ)) :
    @IsNoetherian (idealizerSubalg I)ᵐᵒᵖ (T ⧸ I) _ _ (rightModOverIdealizer I (T ⧸ I)) := by
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ (T ⧸ I) := rightModOverIdealizer I (T ⧸ I)
  apply quot_mkQ_isNoetherian_step I (T ⧸ I)
  · intro N ⟨m, v, hv, i, hi, hne⟩
    let K : Submodule Tᵐᵒᵖ (T ⧸ I) :=
      Submodule.span Tᵐᵒᵖ { w : T ⧸ I | ∃ u ∈ N m, ∃ j ∈ I, w = MulOpposite.op j • u }
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have hmem : MulOpposite.op i • v ∈ K := Submodule.subset_span ⟨v, hv, i, hi, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hne hmem
    have hK_le : ∀ k ≥ m, ∀ w ∈ K, w ∈ N k := fun k hk w hw =>
      N.monotone hk (span_mul_ideal_le I (T ⧸ I) (N m) hw)
    let G : Submodule Tᵐᵒᵖ T := K.comap I.mkQ
    have hIG : I < G := by
      refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => hK_ne ?_)
      · change I.mkQ x ∈ K
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr hx]
        exact K.zero_mem
      · rw [Submodule.eq_bot_iff]
        intro w hw
        obtain ⟨x, rfl⟩ := I.mkQ_surjective w
        have hxG : x ∈ G := hw
        rw [← heq] at hxG
        exact (Submodule.Quotient.mk_eq_zero I).mpr hxG
    have hfinG : Module.Finite ℂ (T ⧸ G.restrictScalars ℂ) := hcodim G hIG
    let _ : Module (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ I) ⧸ K) := rightModOverIdealizer I ((T ⧸ I) ⧸ K)
    let fQ1 : (T ⧸ I) →ₗ[ℂ] (T ⧸ G.restrictScalars ℂ) :=
      (I.restrictScalars ℂ).liftQ (G.restrictScalars ℂ).mkQ (fun x hx => by
        rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hIG.le hx)
    let fQ2 : ((T ⧸ I) ⧸ K) →ₗ[ℂ] (T ⧸ G.restrictScalars ℂ) :=
      (K.restrictScalars ℂ).liftQ fQ1 (fun w hw => by
        obtain ⟨x, rfl⟩ := I.mkQ_surjective w
        rw [LinearMap.mem_ker]
        change (G.restrictScalars ℂ).mkQ x = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hw)
    let eQ : ((T ⧸ I) ⧸ K) ≃ₗ[ℂ] (T ⧸ G.restrictScalars ℂ) :=
      LinearEquiv.ofBijective fQ2
        ⟨by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          obtain ⟨w, rfl⟩ := K.mkQ_surjective z
          obtain ⟨x, rfl⟩ := I.mkQ_surjective w
          change (G.restrictScalars ℂ).mkQ x = 0 at hz
          have hxG : x ∈ G := (Submodule.Quotient.mk_eq_zero _).mp hz
          exact (Submodule.Quotient.mk_eq_zero K).mpr hxG,
         by
          intro z
          obtain ⟨x, rfl⟩ := (G.restrictScalars ℂ).mkQ_surjective z
          exact ⟨K.mkQ (I.mkQ x), rfl⟩⟩
    have hfinQ : Module.Finite ℂ ((T ⧸ I) ⧸ K) := Module.Finite.equiv eQ.symm
    have hNoethQ : IsNoetherian (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ I) ⧸ K) :=
      isNoetherian_of_finite_complex I ((T ⧸ I) ⧸ K)
    let mkR : (T ⧸ I) →ₗ[(idealizerSubalg I)ᵐᵒᵖ] ((T ⧸ I) ⧸ K) :=
      { toFun := K.mkQ
        map_add' := fun _ _ => map_add K.mkQ _ _
        map_smul' := fun _ _ => rfl }
    let chain : ℕ →o Submodule (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ I) ⧸ K) :=
      ⟨fun j => (N (m + j)).map mkR,
        fun a b hab => Submodule.map_mono (N.monotone (Nat.add_le_add_left hab m))⟩
    obtain ⟨j₀, hj₀⟩ := monotone_stabilizes_iff_noetherian.mpr hNoethQ chain
    refine ⟨m + j₀, fun k hk => le_antisymm (N.monotone hk) ?_⟩
    intro x hx
    have hk_eq : k = m + (k - m) := by omega
    have hmap : mkR x ∈ chain j₀ := by
      rw [hj₀ (k - m) (by omega)]
      exact ⟨x, hk_eq ▸ hx, rfl⟩
    rcases hmap with ⟨y, hy, hyx⟩
    have hdiff : x - y ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero K]
      change mkR (x - y) = 0
      rw [map_sub, hyx, sub_self]
    have hdiffN : x - y ∈ N (m + j₀) := hK_le (m + j₀) (Nat.le_add_right m j₀) (x - y) hdiff
    have : x = (x - y) + y := by abel
    rw [this]
    exact (N (m + j₀)).add_mem hdiffN hy
  · intro N hkill
    let V : Submodule ℂ (T ⧸ I) := Submodule.span ℂ {I.mkQ 1}
    have hV_fin : Module.Finite ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_singleton _)
    have hV_noeth : IsNoetherian ℂ V := isNoetherian_of_isNoetherianRing_of_finite ℂ V
    have hsubV : ∀ k, ∀ v ∈ N k, v ∈ V := by
      intro k v hv
      obtain ⟨a, rfl⟩ := I.mkQ_surjective v
      have ha : ∀ i ∈ I, a * i ∈ I := by
        intro i hi
        have h0 := hkill k (I.mkQ a) hv i hi
        exact (Submodule.Quotient.mk_eq_zero I).mp h0
      obtain ⟨c, hc⟩ := hfull a ha
      have heq : I.mkQ a = c • I.mkQ 1 := by
        have hdiff : I.mkQ a - I.mkQ (algebraMap ℂ T c) = 0 := by
          rw [← map_sub]
          exact (Submodule.Quotient.mk_eq_zero I).mpr hc
        have h1 : I.mkQ a = I.mkQ (algebraMap ℂ T c) := sub_eq_zero.mp hdiff
        rw [h1]
        have hsm : c • I.mkQ (1 : T) = MulOpposite.op (algebraMap ℂ T c) • I.mkQ 1 := by
          rw [← MulOpposite.algebraMap_apply, ← smul_one_smul Tᵐᵒᵖ c (I.mkQ 1), Algebra.smul_def,
            mul_one]
        rw [hsm, ← map_smul]
        congr 1
        change algebraMap ℂ T c = 1 * algebraMap ℂ T c
        rw [one_mul]
      rw [heq]
      exact Submodule.smul_mem V c (Submodule.subset_span rfl)
    let toV : ℕ → Submodule ℂ V := fun k =>
      { carrier := { v : V | v.1 ∈ N k }
        zero_mem' := (N k).zero_mem
        , add_mem' := fun ha hb => (N k).add_mem ha hb
        smul_mem' := fun c v hv => by
          have hsm : (c • v).1 = MulOpposite.op (algebraMap ℂ (idealizerSubalg I) c) • v.1 := by
            have h1 : MulOpposite.op (algebraMap ℂ (idealizerSubalg I) c) • v.1 =
                MulOpposite.op (algebraMap ℂ T c) • v.1 := rfl
            rw [h1, ← MulOpposite.algebraMap_apply]
            change c • v.1 = algebraMap ℂ Tᵐᵒᵖ c • v.1
            rw [← smul_one_smul Tᵐᵒᵖ c v.1, Algebra.smul_def, mul_one]
          change (c • v).1 ∈ N k
          rw [hsm]
          exact (N k).smul_mem _ hv }
    have hmono : Monotone toV := fun a b hab v hv => N.monotone hab hv
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hV_noeth ⟨toV, hmono⟩
    refine ⟨n, fun k hk => le_antisymm (N.monotone hk) ?_⟩
    intro v hv
    have hvV : v ∈ V := hsubV k v hv
    have hEq : toV n = toV k := hn k hk
    have hmem : (⟨v, hvV⟩ : V) ∈ toV n := by
      rw [hEq]
      exact hv
    exact hmem

private theorem idealizer_isNoetherian_op_ambient {T : Type*} [Ring T] [Algebra ℂ T]
    [IsNoetherian Tᵐᵒᵖ T] {I : Submodule Tᵐᵒᵖ T}
    (hfull : ∀ a : T, (∀ i ∈ I, a * i ∈ I) → a ∈ idealizerSubalg I)
    (hcodim : ∀ G : Submodule Tᵐᵒᵖ T, I < G → Module.Finite ℂ (T ⧸ G.restrictScalars ℂ)) :
    @IsNoetherian (idealizerSubalg I)ᵐᵒᵖ T _ _ (rightModOverIdealizer I T) := by
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ T := rightModOverIdealizer I T
  have hQI : @IsNoetherian (idealizerSubalg I)ᵐᵒᵖ (T ⧸ I) _ _ (rightModOverIdealizer I (T ⧸ I)) :=
    idealizer_isNoetherian_op_quot_I hfull hcodim
  by_contra hnot
  let S_bad : Set (Submodule Tᵐᵒᵖ T) :=
    { G | ¬ @IsNoetherian (idealizerSubalg I)ᵐᵒᵖ (T ⧸ G) _ _ (rightModOverIdealizer I (T ⧸ G)) }
  have hne : S_bad.Nonempty := by
    refine ⟨⊥, ?_⟩
    intro hbot
    let _ : Module (idealizerSubalg I)ᵐᵒᵖ (T ⧸ (⊥ : Submodule Tᵐᵒᵖ T)) :=
      rightModOverIdealizer I (T ⧸ (⊥ : Submodule Tᵐᵒᵖ T))
    let e : (T ⧸ (⊥ : Submodule Tᵐᵒᵖ T)) ≃ₗ[(idealizerSubalg I)ᵐᵒᵖ] T :=
      { toFun := (⊥ : Submodule Tᵐᵒᵖ T).liftQ LinearMap.id (fun _ h => h)
        invFun := (⊥ : Submodule Tᵐᵒᵖ T).mkQ
        left_inv := fun z => by obtain ⟨x, rfl⟩ := (⊥ : Submodule Tᵐᵒᵖ T).mkQ_surjective z; rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun r z => by
          obtain ⟨x, rfl⟩ := (⊥ : Submodule Tᵐᵒᵖ T).mkQ_surjective z
          rfl }
    exact hnot (isNoetherian_of_linearEquiv e)
  obtain ⟨G, hG_bad, hG_max⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S_bad hne
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ (T ⧸ G) := rightModOverIdealizer I (T ⧸ G)
  have hquot_noeth : ∀ K : Submodule Tᵐᵒᵖ (T ⧸ G), K ≠ ⊥ →
      @IsNoetherian (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ G) ⧸ K) _ _
        (rightModOverIdealizer I ((T ⧸ G) ⧸ K)) := by
    intro K hK_ne
    let G' : Submodule Tᵐᵒᵖ T := K.comap G.mkQ
    have hGG' : G < G' := by
      refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => hK_ne ?_)
      · change G.mkQ x ∈ K
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero G).mpr hx]
        exact K.zero_mem
      · rw [Submodule.eq_bot_iff]
        intro w hw
        obtain ⟨x, rfl⟩ := G.mkQ_surjective w
        have hxG' : x ∈ G' := hw
        rw [← heq] at hxG'
        exact (Submodule.Quotient.mk_eq_zero G).mpr hxG'
    have hG'_noeth :
        @IsNoetherian (idealizerSubalg I)ᵐᵒᵖ (T ⧸ G') _ _ (rightModOverIdealizer I (T ⧸ G')) := by
      by_contra hbad
      exact hG_max G' hbad hGG'
    let _ : Module (idealizerSubalg I)ᵐᵒᵖ (T ⧸ G') := rightModOverIdealizer I (T ⧸ G')
    let _ : Module (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ G) ⧸ K) := rightModOverIdealizer I ((T ⧸ G) ⧸ K)
    let gQ : (T ⧸ G') →ₗ[(idealizerSubalg I)ᵐᵒᵖ] ((T ⧸ G) ⧸ K) :=
      { toFun := G'.liftQ (K.mkQ.comp G.mkQ) (fun x hx => by
          rw [LinearMap.mem_ker]
          exact (Submodule.Quotient.mk_eq_zero K).mpr hx)
        map_add' := fun _ _ => map_add _ _ _
        map_smul' := fun r z => by
          obtain ⟨x, rfl⟩ := G'.mkQ_surjective z
          rfl }
    let e : (T ⧸ G') ≃ₗ[(idealizerSubalg I)ᵐᵒᵖ] ((T ⧸ G) ⧸ K) :=
      LinearEquiv.ofBijective gQ
        ⟨by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          obtain ⟨x, rfl⟩ := G'.mkQ_surjective z
          change K.mkQ (G.mkQ x) = 0 at hz
          have hxG' : x ∈ G' := (Submodule.Quotient.mk_eq_zero K).mp hz
          exact (Submodule.Quotient.mk_eq_zero G').mpr hxG',
         by
          intro z
          obtain ⟨w, rfl⟩ := K.mkQ_surjective z
          obtain ⟨x, rfl⟩ := G.mkQ_surjective w
          exact ⟨G'.mkQ x, rfl⟩⟩
    exact isNoetherian_of_linearEquiv e
  apply hG_bad
  apply quot_mkQ_isNoetherian_step I (T ⧸ G)
  · intro N ⟨m, v, hv, i, hi, hne⟩
    let K : Submodule Tᵐᵒᵖ (T ⧸ G) :=
      Submodule.span Tᵐᵒᵖ { w : T ⧸ G | ∃ u ∈ N m, ∃ j ∈ I, w = MulOpposite.op j • u }
    have hK_ne : K ≠ ⊥ := by
      intro hbot
      have hmem : MulOpposite.op i • v ∈ K := Submodule.subset_span ⟨v, hv, i, hi, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hne hmem
    have hK_le : ∀ k ≥ m, ∀ w ∈ K, w ∈ N k := fun k hk w hw =>
      N.monotone hk (span_mul_ideal_le I (T ⧸ G) (N m) hw)
    have hNoethQ := hquot_noeth K hK_ne
    let _ : Module (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ G) ⧸ K) := rightModOverIdealizer I ((T ⧸ G) ⧸ K)
    let mkR : (T ⧸ G) →ₗ[(idealizerSubalg I)ᵐᵒᵖ] ((T ⧸ G) ⧸ K) :=
      { toFun := K.mkQ
        map_add' := fun _ _ => map_add K.mkQ _ _
        map_smul' := fun _ _ => rfl }
    let chain : ℕ →o Submodule (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ G) ⧸ K) :=
      ⟨fun j => (N (m + j)).map mkR,
        fun a b hab => Submodule.map_mono (N.monotone (Nat.add_le_add_left hab m))⟩
    obtain ⟨j₀, hj₀⟩ := monotone_stabilizes_iff_noetherian.mpr hNoethQ chain
    refine ⟨m + j₀, fun k hk => le_antisymm (N.monotone hk) ?_⟩
    intro x hx
    have hk_eq : k = m + (k - m) := by omega
    have hmap : mkR x ∈ chain j₀ := by
      rw [hj₀ (k - m) (by omega)]
      exact ⟨x, hk_eq ▸ hx, rfl⟩
    rcases hmap with ⟨y, hy, hyx⟩
    have hdiff : x - y ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero K]
      change mkR (x - y) = 0
      rw [map_sub, hyx, sub_self]
    have hdiffN : x - y ∈ N (m + j₀) := hK_le (m + j₀) (Nat.le_add_right m j₀) (x - y) hdiff
    have : x = (x - y) + y := by abel
    rw [this]
    exact (N (m + j₀)).add_mem hdiffN hy
  · intro N hkill
    by_cases hall : ∀ k, N k = ⊥
    · exact ⟨0, fun k _ => by rw [hall 0, hall k]⟩
    · push Not at hall
      rcases hall with ⟨k₀, hk₀⟩
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk₀
      let φ : T →ₗ[Tᵐᵒᵖ] (T ⧸ G) :=
        { toFun := fun t => MulOpposite.op t • v
          map_add' := fun a b => by rw [MulOpposite.op_add, add_smul]
          map_smul' := fun s t => by
            change MulOpposite.op (t * MulOpposite.unop s) • v = s • (MulOpposite.op t • v)
            rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul] }
      let K : Submodule Tᵐᵒᵖ (T ⧸ G) := LinearMap.range φ
      have hK_ne : K ≠ ⊥ := by
        intro hbot
        have hvK : v ∈ K := ⟨1, by change MulOpposite.op (1 : T) • v = v; simp⟩
        rw [hbot, Submodule.mem_bot] at hvK
        exact hv0 hvK
      let K_R : Submodule (idealizerSubalg I)ᵐᵒᵖ (T ⧸ G) :=
        { carrier := K
          zero_mem' := K.zero_mem
          , add_mem' := fun ha hb => K.add_mem ha hb
          smul_mem' := fun r x hx =>
            K.smul_mem (MulOpposite.op ((MulOpposite.unop r : idealizerSubalg I) : T)) hx }
      let _ : Module (idealizerSubalg I)ᵐᵒᵖ (T ⧸ I) := rightModOverIdealizer I (T ⧸ I)
      let phiBar : (T ⧸ I) →ₗ[(idealizerSubalg I)ᵐᵒᵖ] K_R :=
        { toFun := fun z =>
            ⟨I.liftQ φ (fun i hi => by
              rw [LinearMap.mem_ker]
              exact hkill k₀ v hv i hi) z,
              by
                obtain ⟨t, rfl⟩ := I.mkQ_surjective z
                exact ⟨t, rfl⟩⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun r z => by
            obtain ⟨t, rfl⟩ := I.mkQ_surjective z
            apply Subtype.ext
            change (I.liftQ φ _) (MulOpposite.op ((MulOpposite.unop r : idealizerSubalg I) : T) •
              I.mkQ t) = MulOpposite.op ((MulOpposite.unop r : idealizerSubalg I) : T) • φ t
            rw [← map_smul, Submodule.mkQ_apply, Submodule.liftQ_apply, map_smul] }
      have hphiBar_surj : Function.Surjective phiBar := by
        rintro ⟨w, t, rfl⟩
        exact ⟨I.mkQ t, Subtype.ext rfl⟩
      have hK_noeth : IsNoetherian (idealizerSubalg I)ᵐᵒᵖ K_R :=
        isNoetherian_of_surjective phiBar (LinearMap.range_eq_top.mpr hphiBar_surj)
      have hQ_noeth := hquot_noeth K hK_ne
      let _ : Module (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ G) ⧸ K) := rightModOverIdealizer I ((T ⧸ G) ⧸ K)
      let mkK_R : (T ⧸ G) →ₗ[(idealizerSubalg I)ᵐᵒᵖ] ((T ⧸ G) ⧸ K) :=
        { toFun := K.mkQ
          map_add' := fun _ _ => map_add K.mkQ _ _
          map_smul' := fun _ _ => rfl }
      let qMap : ((T ⧸ G) ⧸ K_R) →ₗ[(idealizerSubalg I)ᵐᵒᵖ] ((T ⧸ G) ⧸ K) :=
        K_R.liftQ mkK_R (fun x hx => by
          rw [LinearMap.mem_ker]
          exact (Submodule.Quotient.mk_eq_zero K).mpr hx)
      let eQ : ((T ⧸ G) ⧸ K_R) ≃ₗ[(idealizerSubalg I)ᵐᵒᵖ] ((T ⧸ G) ⧸ K) :=
        LinearEquiv.ofBijective qMap
          ⟨by
            rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
            intro z hz
            obtain ⟨x, rfl⟩ := K_R.mkQ_surjective z
            change K.mkQ x = 0 at hz
            exact (Submodule.Quotient.mk_eq_zero K_R).mpr ((Submodule.Quotient.mk_eq_zero K).mp hz),
           by
            intro z
            obtain ⟨x, rfl⟩ := K.mkQ_surjective z
            exact ⟨K_R.mkQ x, rfl⟩⟩
      have hQR_noeth : IsNoetherian (idealizerSubalg I)ᵐᵒᵖ ((T ⧸ G) ⧸ K_R) :=
        isNoetherian_of_linearEquiv eQ.symm
      have hM_noeth : IsNoetherian (idealizerSubalg I)ᵐᵒᵖ (T ⧸ G) :=
        (isNoetherian_iff_submodule_quotient K_R).mpr ⟨hK_noeth, hQR_noeth⟩
      exact monotone_stabilizes_iff_noetherian.mpr hM_noeth N

theorem idealizer_isNoetherian_op {T : Type*} [Ring T] [Algebra ℂ T]
    [IsNoetherian Tᵐᵒᵖ T] {I : Submodule Tᵐᵒᵖ T}
    (hfull : ∀ a : T, (∀ i ∈ I, a * i ∈ I) → a ∈ idealizerSubalg I)
    (hcodim : ∀ G : Submodule Tᵐᵒᵖ T, I < G → Module.Finite ℂ (T ⧸ G.restrictScalars ℂ)) :
    IsNoetherian (idealizerSubalg I)ᵐᵒᵖ (idealizerSubalg I) := by
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ T := rightModOverIdealizer I T
  have hT : IsNoetherian (idealizerSubalg I)ᵐᵒᵖ T :=
    idealizer_isNoetherian_op_ambient hfull hcodim
  let incl : idealizerSubalg I →ₗ[(idealizerSubalg I)ᵐᵒᵖ] T :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact isNoetherian_of_injective incl Subtype.val_injective

private theorem left_ore_of_noetherian_domain {T : Type*} [Ring T] [NoZeroDivisors T]
    [IsNoetherianRing T] (x y : T) (hy : y ≠ 0) :
    ∃ c : T, c ≠ 0 ∧ ∃ d : T, c * x = d * y := by
  classical
  by_cases hx : x = 0
  · subst hx
    have h10 : (1 : T) ≠ 0 := fun h1 => hy (by rw [← one_mul y, h1, zero_mul])
    exact ⟨1, h10, 0, by simp⟩
  let L : ℕ → Ideal T := fun n =>
    Ideal.span (((Finset.range (n + 1)).image (fun k : ℕ => y * x ^ k) : Finset T) : Set T)
  have hmono : Monotone L := by
    intro a b hab
    apply Ideal.span_mono
    intro z hz
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hz ⊢
    rcases hz with ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨L, hmono⟩
  have hmem : y * x ^ (N + 1) ∈ L N := by
    have hEq : L N = L (N + 1) := hN (N + 1) (Nat.le_succ N)
    rw [hEq]
    apply Ideal.subset_span
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨N + 1, Nat.lt_succ_self (N + 1), rfl⟩
  rw [Submodule.mem_span_finset] at hmem
  rcases hmem with ⟨f, _, hf_sum⟩
  let a : ℕ → T := fun k => f (y * x ^ k)
  by_cases hinj : Set.InjOn (fun k : ℕ => y * x ^ k) (Finset.range (N + 1) : Set ℕ)
  · have hsum_eq : ∑ k ∈ Finset.range (N + 1), a k * (y * x ^ k) = y * x ^ (N + 1) := by
      have h1 := Finset.sum_image (f := fun z => f z • z) (g := fun k : ℕ => y * x ^ k)
        (s := Finset.range (N + 1)) (fun k₁ hk₁ k₂ hk₂ heq => hinj hk₁ hk₂ heq)
      rw [h1] at hf_sum
      simpa [a, smul_eq_mul] using hf_sum
    let S_nz : Finset ℕ := (Finset.range (N + 1)).filter (fun k => a k ≠ 0)
    have hSnz_ne : S_nz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ k ∈ Finset.range (N + 1), a k * (y * x ^ k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hnot : k ∉ S_nz := by rw [hempty]; exact Finset.notMem_empty k
        have ha0 : a k = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hk, hne⟩)
        rw [ha0, zero_mul]
      rw [h0] at hsum_eq
      exact mul_ne_zero hy (pow_ne_zero (N + 1) hx) hsum_eq.symm
    let m : ℕ := S_nz.min' hSnz_ne
    have hm_mem : m ∈ S_nz := Finset.min'_mem S_nz hSnz_ne
    have hm_le_N : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1)
    have ham_ne : a m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hlt_zero : ∀ k ∈ Finset.range (N + 1), k < m → a k = 0 := by
      intro k hk hkm
      by_contra hne
      have hk_in : k ∈ S_nz := Finset.mem_filter.mpr ⟨hk, hne⟩
      have hle : m ≤ k := Finset.min'_le S_nz k hk_in
      omega
    let S_gt : Finset ℕ := (Finset.range (N + 1)).filter (fun k => m < k)
    let c : T := y * x ^ (N - m) - ∑ k ∈ S_gt, a k * (y * x ^ (k - m - 1))
    have hcx_xm : (c * x - a m * y) * x ^ m = 0 := by
      have hcx : c * x = y * x ^ (N + 1 - m) - ∑ k ∈ S_gt, a k * (y * x ^ (k - m)) := by
        simp only [c, sub_mul, Finset.sum_mul, mul_assoc, ← pow_succ]
        have h1 : N - m + 1 = N + 1 - m := by omega
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hmk : m < k := (Finset.mem_filter.mp hk).2
        have h2 : k - m - 1 + 1 = k - m := by omega
        rw [h2]
      rw [hcx, sub_mul, sub_mul, Finset.sum_mul]
      have hterm1 : y * x ^ (N + 1 - m) * x ^ m = y * x ^ (N + 1) := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      have hterm2 : (∑ k ∈ S_gt, a k * (y * x ^ (k - m)) * x ^ m) =
          ∑ k ∈ S_gt, a k * (y * x ^ k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hmk : m < k := (Finset.mem_filter.mp hk).2
        rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hmk)]
      rw [hterm1, hterm2]
      have hsplit : ∑ k ∈ Finset.range (N + 1), a k * (y * x ^ k) =
          a m * (y * x ^ m) + ∑ k ∈ S_gt, a k * (y * x ^ k) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun k => m < k)]
        rw [add_comm]
        congr 1
        rw [Finset.sum_eq_single m]
        · intro k hk hkm
          have hk_range : k ∈ Finset.range (N + 1) := (Finset.mem_filter.mp hk).1
          have hkle : ¬ m < k := (Finset.mem_filter.mp hk).2
          rw [hlt_zero k hk_range (by omega), zero_mul]
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le_N), Nat.lt_irrefl m⟩)).elim
      rw [← hsum_eq, hsplit, mul_assoc (a m)]
      abel
    have hxm_ne : x ^ m ≠ 0 := pow_ne_zero m hx
    have hcx_eq : c * x = a m * y := sub_eq_zero.mp ((mul_eq_zero.mp hcx_xm).resolve_right hxm_ne)
    have hc_ne : c ≠ 0 := by
      intro hc0
      rw [hc0, zero_mul] at hcx_eq
      exact mul_ne_zero ham_ne hy hcx_eq.symm
    exact ⟨c, hc_ne, a m, hcx_eq⟩
  · unfold Set.InjOn at hinj
    push Not at hinj
    rcases hinj with ⟨k₁, _, k₂, _, heq, hne⟩
    have hex : ∃ a b : ℕ, a < b ∧ y * x ^ a = y * x ^ b := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨k₁, k₂, hlt, heq⟩
      · exact ⟨k₂, k₁, hgt, heq.symm⟩
    rcases hex with ⟨a, b, hab, hpow_eq⟩
    have hdiff : y * x ^ a * (x ^ (b - a) - 1) = 0 := by
      rw [mul_sub, mul_one, mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hab), hpow_eq,
        sub_self]
    have hxa_ne : y * x ^ a ≠ 0 := mul_ne_zero hy (pow_ne_zero a hx)
    have hxba : x ^ (b - a) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hxa_ne)
    let c : T := y * x ^ (b - a - 1)
    have hcx : c * x = 1 * y := by
      simp only [c, mul_assoc, ← pow_succ, one_mul]
      have h1 : b - a - 1 + 1 = b - a := by omega
      rw [h1, hxba, mul_one]
    have hc_ne : c ≠ 0 := mul_ne_zero hy (pow_ne_zero _ hx)
    exact ⟨c, hc_ne, 1, hcx⟩

private theorem idealizer_finite_inter_quot_IH {T : Type*} [Ring T] [Algebra ℂ T]
    [NoZeroDivisors T] [IsNoetherianRing T] {I : Submodule Tᵐᵒᵖ T}
    (hfred : ∀ a : T, a ≠ 0 →
      Module.Finite ℂ (LinearMap.ker (rightMulOnQuot I a)) ∧
      Module.Finite ℂ ((T ⧸ I.restrictScalars ℂ) ⧸ LinearMap.range (rightMulOnQuot I a)))
    (H : Ideal T) (hH_ne : H ≠ ⊥) :
    let IH : Submodule ℂ T := I.restrictScalars ℂ * H.restrictScalars ℂ
    let H' : Submodule ℂ T := H.restrictScalars ℂ
    let I' : Submodule ℂ T := I.restrictScalars ℂ
    let IH_sub : Submodule ℂ H' := IH.comap H'.subtype
    let A_sub : Submodule ℂ H' := (I' ⊓ H').comap H'.subtype
    Module.Finite ℂ (A_sub.map IH_sub.mkQ) := by
  classical
  intro IH H' I' IH_sub A_sub
  have hIH_le_I : IH ≤ I' := by
    rw [Submodule.mul_le]
    intro i hi h _
    exact I.smul_mem (MulOpposite.op h) hi
  have hIH_le_H : IH ≤ H' := by
    rw [Submodule.mul_le]
    intro i _ h hh
    exact H.mul_mem_left i hh
  obtain ⟨h, hhH, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hH_ne
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian H
  let a : F → T := fun j => j.1
  have haH : ∀ j : F, a j ∈ H := fun j => by
    rw [← hF]; exact Submodule.subset_span j.2
  have hore : ∀ j : F, ∃ b : T, b ≠ 0 ∧ ∃ d : T, b * a j = d * h :=
    fun j => left_ore_of_noetherian_domain (a j) h hh0
  choose b hb0 d hbd using hore
  let V₀ : Submodule ℂ T := (Ideal.span {h}).restrictScalars ℂ ⊔ IH
  have hV₀_le_H : V₀ ≤ H' := by
    refine sup_le ?_ hIH_le_H
    intro x hx
    change x ∈ Ideal.span {h} at hx
    exact (Ideal.span_singleton_le_iff_mem H).mpr hhH hx
  let V_sub : Submodule ℂ H' := V₀.comap H'.subtype
  let V : Submodule ℂ (H' ⧸ IH_sub) := V_sub.map IH_sub.mkQ
  let W : Submodule ℂ (H' ⧸ IH_sub) := A_sub.map IH_sub.mkQ
  have hWV_fin : Module.Finite ℂ (W ⊓ V : Submodule ℂ (H' ⧸ IH_sub)) := by
    let mulH : T →ₗ[ℂ] H' :=
      { toFun := fun t => ⟨t * h, H.mul_mem_left t hhH⟩
        map_add' := fun x y => Subtype.ext (add_mul x y h)
        map_smul' := fun c x => Subtype.ext (by
          change (c • x) * h = c • (x * h)
          rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]) }
    let φ₀ : T →ₗ[ℂ] (H' ⧸ IH_sub) := IH_sub.mkQ.comp mulH
    have hker : I' ≤ LinearMap.ker φ₀ := by
      intro i hi
      rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero IH_sub).mpr (Submodule.mul_mem_mul hi hhH)
    let φ : (T ⧸ I') →ₗ[ℂ] (H' ⧸ IH_sub) := I'.liftQ φ₀ hker
    let ψ : LinearMap.ker (rightMulOnQuot I h) →ₗ[ℂ] (H' ⧸ IH_sub) :=
      φ.comp (LinearMap.ker (rightMulOnQuot I h)).subtype
    have hrange : LinearMap.range ψ = W ⊓ V := by
      apply le_antisymm
      · rintro _ ⟨⟨z, hz⟩, rfl⟩
        obtain ⟨t, rfl⟩ := I'.mkQ_surjective z
        have hthI : t * h ∈ I' := (Submodule.Quotient.mk_eq_zero I').mp hz
        refine ⟨?_, ?_⟩
        · refine ⟨⟨t * h, H.mul_mem_left t hhH⟩, ⟨hthI, H.mul_mem_left t hhH⟩, rfl⟩
        · refine ⟨⟨t * h, H.mul_mem_left t hhH⟩, ?_, rfl⟩
          exact Submodule.mem_sup_left (Ideal.mul_mem_left _ t (Ideal.subset_span rfl))
      · intro y hy
        rcases hy with ⟨⟨⟨x, hxH⟩, ⟨hxI, _⟩, rfl⟩, ⟨⟨x', hx'H⟩, hx'V, hx'eq⟩⟩
        have hdiff : x - x' ∈ IH := by
          have h0 : IH_sub.mkQ (⟨x, hxH⟩ - ⟨x', hx'H⟩) = 0 := by
            rw [map_sub, hx'eq, sub_self]
          exact (Submodule.Quotient.mk_eq_zero IH_sub).mp h0
        have hxV : x ∈ V₀ := by
          have : x = (x - x') + x' := by abel
          rw [this]
          exact V₀.add_mem (Submodule.mem_sup_right hdiff) hx'V
        rcases Submodule.mem_sup.mp hxV with ⟨p, hp, u, hu, hpu⟩
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hp
        have hthI : t * h ∈ I' := by
          have : t * h = x - u := by rw [ht, ← hpu]; abel
          rw [this]
          exact I'.sub_mem hxI (hIH_le_I hu)
        have hker_mem : I'.mkQ t ∈ LinearMap.ker (rightMulOnQuot I h) :=
          (Submodule.Quotient.mk_eq_zero I').mpr hthI
        refine ⟨⟨I'.mkQ t, hker_mem⟩, ?_⟩
        change IH_sub.mkQ ⟨t * h, H.mul_mem_left t hhH⟩ = IH_sub.mkQ ⟨x, hxH⟩
        symm
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change x - t * h ∈ IH
        have : x - t * h = u := by rw [ht, ← hpu]; abel
        rw [this]
        exact hu
    have hker_fin : Module.Finite ℂ (LinearMap.ker (rightMulOnQuot I h)) := (hfred h hh0).1
    rw [← hrange]
    exact Module.Finite.range ψ
  have hQ_fin : Module.Finite ℂ ((H' ⧸ IH_sub) ⧸ V) := by
    let g_j : ∀ j : F, ((T ⧸ I') ⧸ LinearMap.range (rightMulOnQuot I (b j))) →ₗ[ℂ] (H' ⧸ V_sub) :=
      fun j =>
        let mulAj : T →ₗ[ℂ] H' :=
          { toFun := fun t => ⟨t * a j, H.mul_mem_left t (haH j)⟩
            map_add' := fun x y => Subtype.ext (add_mul x y (a j))
            map_smul' := fun c x => Subtype.ext (by
              change (c • x) * a j = c • (x * a j)
              rw [Algebra.smul_def, Algebra.smul_def, mul_assoc]) }
        let f₀ : T →ₗ[ℂ] (H' ⧸ V_sub) := V_sub.mkQ.comp mulAj
        have hf₀_ker : I' ≤ LinearMap.ker f₀ := by
          intro i hi
          rw [LinearMap.mem_ker]
          exact (Submodule.Quotient.mk_eq_zero V_sub).mpr
            (Submodule.mem_sup_right (Submodule.mul_mem_mul hi (haH j)))
        let f₁ : (T ⧸ I') →ₗ[ℂ] (H' ⧸ V_sub) := I'.liftQ f₀ hf₀_ker
        have hf₁_ker : LinearMap.range (rightMulOnQuot I (b j)) ≤ LinearMap.ker f₁ := by
          rintro _ ⟨z, rfl⟩
          obtain ⟨t, rfl⟩ := I'.mkQ_surjective z
          rw [LinearMap.mem_ker]
          have hval : f₁ (rightMulOnQuot I (b j) (I'.mkQ t)) =
              V_sub.mkQ ⟨t * b j * a j, H.mul_mem_left (t * b j) (haH j)⟩ := rfl
          rw [hval, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change t * b j * a j ∈ V₀
          rw [mul_assoc, hbd j, ← mul_assoc]
          exact Submodule.mem_sup_left (Ideal.mul_mem_left _ (t * d j) (Ideal.subset_span rfl))
        (LinearMap.range (rightMulOnQuot I (b j))).liftQ f₁ hf₁_ker
    let Ψ : (∀ j : F, (T ⧸ I') ⧸ LinearMap.range (rightMulOnQuot I (b j))) →ₗ[ℂ] (H' ⧸ V_sub) :=
      { toFun := fun f => ∑ j : F, g_j j (f j)
        map_add' := fun f₁ f₂ => by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun c f => by simp [map_smul, Finset.smul_sum] }
    have hΨ_surj : Function.Surjective Ψ := by
      intro z
      obtain ⟨⟨x, hxH⟩, rfl⟩ := V_sub.mkQ_surjective z
      have hx_span : x ∈ Submodule.span T (F : Set T) := by rw [hF]; exact hxH
      rw [Submodule.mem_span_finset] at hx_span
      rcases hx_span with ⟨c, _, hc_sum⟩
      let elem : ∀ j : F, (T ⧸ I') ⧸ LinearMap.range (rightMulOnQuot I (b j)) :=
        fun j => (LinearMap.range (rightMulOnQuot I (b j))).mkQ (I'.mkQ (c j.1))
      refine ⟨elem, ?_⟩
      have hval : Ψ elem = ∑ j : F, V_sub.mkQ ⟨c j.1 * a j, H.mul_mem_left (c j.1) (haH j)⟩ := rfl
      rw [hval, ← map_sum]
      congr 1
      apply Subtype.ext
      change H'.subtype (∑ j : F, ⟨c j.1 * a j, H.mul_mem_left (c j.1) (haH j)⟩) = x
      rw [map_sum]
      change (∑ j : F, c j.1 * j.1) = x
      rw [Finset.sum_coe_sort F (fun y => c y * y)]
      simpa [smul_eq_mul] using hc_sum
    have hprod_fin :
        Module.Finite ℂ (∀ j : F, (T ⧸ I') ⧸ LinearMap.range (rightMulOnQuot I (b j))) := by
      have : ∀ j : F, Module.Finite ℂ ((T ⧸ I') ⧸ LinearMap.range (rightMulOnQuot I (b j))) :=
        fun j => (hfred (b j) (hb0 j)).2
      exact Module.Finite.pi
    have hHV_fin : Module.Finite ℂ (H' ⧸ V_sub) := Module.Finite.of_surjective Ψ hΨ_surj
    have hIH_le_V : IH_sub ≤ V_sub := fun x hx => Submodule.mem_sup_right hx
    let qHV : (H' ⧸ IH_sub) →ₗ[ℂ] (H' ⧸ V_sub) :=
      IH_sub.liftQ V_sub.mkQ (fun x hx => by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero V_sub).mpr (hIH_le_V hx))
    let qHV2 : ((H' ⧸ IH_sub) ⧸ V) →ₗ[ℂ] (H' ⧸ V_sub) :=
      V.liftQ qHV (by
        rintro _ ⟨x, hx, rfl⟩
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero V_sub).mpr hx)
    let eQ : ((H' ⧸ IH_sub) ⧸ V) ≃ₗ[ℂ] (H' ⧸ V_sub) :=
      LinearEquiv.ofBijective qHV2
        ⟨by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro z hz
          obtain ⟨w, rfl⟩ := V.mkQ_surjective z
          obtain ⟨x, rfl⟩ := IH_sub.mkQ_surjective w
          change V_sub.mkQ x = 0 at hz
          have hxV : x ∈ V_sub := (Submodule.Quotient.mk_eq_zero V_sub).mp hz
          exact (Submodule.Quotient.mk_eq_zero V).mpr ⟨x, hxV, rfl⟩,
         by
          intro z
          obtain ⟨x, rfl⟩ := V_sub.mkQ_surjective z
          exact ⟨V.mkQ (IH_sub.mkQ x), rfl⟩⟩
    exact Module.Finite.equiv eQ.symm
  let W_inter_V : Submodule ℂ W := V.comap W.subtype
  have hWiV_fin : Module.Finite ℂ W_inter_V := by
    let fWiV : W_inter_V →ₗ[ℂ] (W ⊓ V : Submodule ℂ (H' ⧸ IH_sub)) :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let e : W_inter_V ≃ₗ[ℂ] (W ⊓ V : Submodule ℂ (H' ⧸ IH_sub)) :=
      LinearEquiv.ofBijective fWiV
        ⟨fun a b hab => by
          have h1 : (fWiV a).1 = (fWiV b).1 := congr_arg Subtype.val hab
          exact Subtype.ext (Subtype.ext h1),
         fun y => ⟨⟨⟨y.1, y.2.1⟩, y.2.2⟩, rfl⟩⟩
    exact Module.Finite.equiv e.symm
  have hWq_fin : Module.Finite ℂ (W ⧸ W_inter_V) := by
    let incl : (W ⧸ W_inter_V) →ₗ[ℂ] ((H' ⧸ IH_sub) ⧸ V) :=
      W_inter_V.liftQ (V.mkQ.comp W.subtype) (fun x hx => (Submodule.Quotient.mk_eq_zero V).mpr hx)
    have hinj : Function.Injective incl := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨w, rfl⟩ := W_inter_V.mkQ_surjective z
      change V.mkQ w.1 = 0 at hz
      exact (Submodule.Quotient.mk_eq_zero W_inter_V).mpr ((Submodule.Quotient.mk_eq_zero V).mp hz)
    have : IsNoetherian ℂ ((H' ⧸ IH_sub) ⧸ V) :=
      isNoetherian_of_isNoetherianRing_of_finite ℂ ((H' ⧸ IH_sub) ⧸ V)
    have : IsNoetherian ℂ (W ⧸ W_inter_V) := isNoetherian_of_injective incl hinj
    exact ⟨IsNoetherian.noetherian (⊤ : Submodule ℂ (W ⧸ W_inter_V))⟩
  exact Module.Finite.of_submodule_quotient W_inter_V

theorem idealizer_isNoetherianRing {T : Type*} [Ring T] [Algebra ℂ T]
    [NoZeroDivisors T] [IsNoetherianRing T] {I : Submodule Tᵐᵒᵖ T}
    (hfred : ∀ a : T, a ≠ 0 →
      Module.Finite ℂ (LinearMap.ker (rightMulOnQuot I a)) ∧
      Module.Finite ℂ ((T ⧸ I.restrictScalars ℂ) ⧸ LinearMap.range (rightMulOnQuot I a))) :
    IsNoetherianRing (idealizerSubalg I) := by
  classical
  let R := idealizerSubalg I
  rw [isNoetherianRing_iff_ideal_fg]
  intro L
  by_cases hL0 : L = ⊥
  · subst hL0; exact Submodule.fg_bot
  let H : Ideal T := Ideal.span ((Subtype.val : R → T) '' (L : Set R))
  have hH_ne : H ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hxL, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL0
    have hmem : (x : T) ∈ H := Ideal.subset_span ⟨x, hxL, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hx0 (Subtype.ext hmem)
  obtain ⟨S₀, hS₀⟩ := IsNoetherian.noetherian H
  have hfin_lift : ∀ s ∈ S₀, ∃ F : Finset R, (∀ x ∈ F, x ∈ L) ∧
      s ∈ Ideal.span ((Subtype.val : R → T) '' (F : Set R)) := by
    intro s hs
    have hsH : s ∈ H := by rw [← hS₀]; exact Submodule.subset_span hs
    obtain ⟨U, hU_sub, hsU⟩ := Submodule.mem_span_finite_of_mem_span hsH
    have hpick : ∀ u : U, ∃ x : R, x ∈ L ∧ (x : T) = u.1 := fun u => hU_sub u.2
    choose px hpxL hpx_eq using hpick
    refine ⟨U.attach.image px, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hx
      rcases hx with ⟨u, hu, rfl⟩
      exact hpxL ⟨u, hu⟩
    · refine Ideal.span_mono ?_ hsU
      intro u hu
      exact ⟨px ⟨u, hu⟩, Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨⟨u, hu⟩, Finset.mem_attach _ _, rfl⟩), hpx_eq ⟨u, hu⟩⟩
  let F_each : S₀ → Finset R := fun s => Classical.choose (hfin_lift s.1 s.2)
  let F : Finset R := S₀.attach.biUnion F_each
  have hFL : ∀ x ∈ F, x ∈ L := by
    intro x hx
    simp only [F, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at hx
    rcases hx with ⟨s, hs, hxF⟩
    exact (Classical.choose_spec (hfin_lift s hs)).1 x hxF
  have hH_eq : H = Ideal.span ((Subtype.val : R → T) '' (F : Set R)) := by
    apply le_antisymm
    · rw [← hS₀, Submodule.span_le]
      intro s hs
      have h1 := (Classical.choose_spec (hfin_lift s hs)).2
      refine Ideal.span_mono (Set.image_mono ?_) h1
      intro x hx
      simp only [F, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨s, hs, hx⟩
    · exact Ideal.span_mono (Set.image_mono fun x hx => hFL x hx)
  let L₀ : Ideal R := Ideal.span (F : Set R)
  have hL₀_le_L : L₀ ≤ L := Ideal.span_le.mpr fun x hx => hFL x hx
  let IH : Submodule ℂ T := I.restrictScalars ℂ * H.restrictScalars ℂ
  let H' : Submodule ℂ T := H.restrictScalars ℂ
  let I' : Submodule ℂ T := I.restrictScalars ℂ
  have hIH_in_L₀ : ∀ y ∈ IH, ∃ r : R, r ∈ L₀ ∧ (r : T) = y := by
    intro y hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro i hi h hh
      have hhH : h ∈ H := hh
      rw [hH_eq] at hhH
      have hh_span : h ∈ Submodule.span T ((Subtype.val : R → T) '' (F : Set R)) := hhH
      rw [← Finset.coe_image, Submodule.mem_span_finset] at hh_span
      rcases hh_span with ⟨c, _, hc_sum⟩
      have hterm : ∀ z ∈ F.image (Subtype.val : R → T),
          ∃ r : R, r ∈ L₀ ∧ (r : T) = i * (c z * z) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, hxF, rfl⟩
        have hic_mem : i * c (x : T) ∈ I := I.smul_mem (MulOpposite.op (c (x : T))) hi
        let r_ic : R := ⟨i * c (x : T), ⟨0, by simpa using hic_mem⟩⟩
        refine ⟨r_ic * x, Ideal.mul_mem_left L₀ r_ic (Ideal.subset_span hxF), ?_⟩
        change (i * c (x : T)) * (x : T) = i * (c (x : T) * (x : T))
        rw [mul_assoc]
      choose rx hrxL₀ hrx_eq using hterm
      refine ⟨∑ z ∈ (F.image (Subtype.val : R → T)).attach, rx z.1 z.2,
        Ideal.sum_mem L₀ fun z _ => hrxL₀ z.1 z.2, ?_⟩
      change R.val (∑ z ∈ (F.image (Subtype.val : R → T)).attach, rx z.1 z.2) = i * h
      rw [map_sum]
      calc
        ∑ z ∈ (F.image (Subtype.val : R → T)).attach, (rx z.1 z.2 : T)
            = ∑ z ∈ (F.image (Subtype.val : R → T)).attach, i * (c z.1 * z.1) := by
              refine Finset.sum_congr rfl fun z _ => hrx_eq z.1 z.2
        _ = ∑ z ∈ F.image (Subtype.val : R → T), i * (c z * z) :=
              Finset.sum_attach _ (fun z => i * (c z * z))
        _ = i * ∑ z ∈ F.image (Subtype.val : R → T), c z * z := (Finset.mul_sum _ _ _).symm
        _ = i * h := by rw [← hc_sum]; rfl
    · intro a b ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
      exact ⟨r₁ + r₂, L₀.add_mem hr₁ hr₂, by change (r₁ : T) + (r₂ : T) = a + b; rw [h₁, h₂]⟩
  let IH_sub : Submodule ℂ H' := IH.comap H'.subtype
  let A_sub : Submodule ℂ H' := (I' ⊓ H').comap H'.subtype
  have hW_fin : Module.Finite ℂ (A_sub.map IH_sub.mkQ) :=
    idealizer_finite_inter_quot_IH hfred H hH_ne
  let L_sub : Submodule ℂ H' :=
    { carrier := { x : H' | ∃ r : R, r ∈ L ∧ (r : T) = x.1 }
      zero_mem' := ⟨0, L.zero_mem, rfl⟩
      , add_mem' := by
        rintro a b ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩
        exact ⟨r₁ + r₂, L.add_mem hr₁ hr₂, by change (r₁ : T) + (r₂ : T) = a.1 + b.1; rw [h₁, h₂]⟩
      smul_mem' := by
        rintro c a ⟨r, hr, h1⟩
        refine ⟨algebraMap ℂ R c * r, L.mul_mem_left _ hr, ?_⟩
        change algebraMap ℂ T c * (r : T) = c • a.1
        rw [h1, Algebra.smul_def] }
  let L_mod : Submodule ℂ (H' ⧸ IH_sub) := L_sub.map IH_sub.mkQ
  let L_inter : Submodule ℂ L_mod := (A_sub.map IH_sub.mkQ).comap L_mod.subtype
  have hL_inter_fin : Module.Finite ℂ L_inter := by
    let f : L_inter →ₗ[ℂ] (A_sub.map IH_sub.mkQ) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective f := fun a b hab => by
      have h1 : (f a).1 = (f b).1 := congr_arg Subtype.val hab
      exact Subtype.ext (Subtype.ext h1)
    have : IsNoetherian ℂ (A_sub.map IH_sub.mkQ) :=
      isNoetherian_of_isNoetherianRing_of_finite ℂ _
    have : IsNoetherian ℂ L_inter := isNoetherian_of_injective f hinj
    exact ⟨IsNoetherian.noetherian (⊤ : Submodule ℂ L_inter)⟩
  have hL_quot_fin : Module.Finite ℂ (L_mod ⧸ L_inter) := by
    have hIH_le_I : IH ≤ I' := by
      rw [Submodule.mul_le]
      intro i hi h _
      exact I.smul_mem (MulOpposite.op h) hi
    let V1 : Submodule ℂ (T ⧸ I') := Submodule.span ℂ {I'.mkQ 1}
    have hV1_fin : Module.Finite ℂ V1 := Module.Finite.span_of_finite ℂ (Set.finite_singleton _)
    let q0 : (H' ⧸ IH_sub) →ₗ[ℂ] (T ⧸ I') :=
      IH_sub.liftQ (I'.mkQ.comp H'.subtype) (fun x hx => (Submodule.Quotient.mk_eq_zero I').mpr (hIH_le_I hx))
    let q1 : L_mod →ₗ[ℂ] V1 :=
      { toFun := fun z => ⟨q0 z.1, by
          rcases z.2 with ⟨x, ⟨r, _, hr_eq⟩, hxz⟩
          rw [← hxz]
          change I'.mkQ x.1 ∈ V1
          rw [← hr_eq]
          rcases r.2 with ⟨c, hc⟩
          have heq : I'.mkQ (r : T) = c • I'.mkQ 1 := by
            have hsub : I'.mkQ ((r : T) - algebraMap ℂ T c) = 0 :=
              (Submodule.Quotient.mk_eq_zero I').mpr hc
            rw [map_sub] at hsub
            rw [sub_eq_zero.mp hsub]
            rw [← map_smul, Algebra.smul_def, mul_one]
          rw [heq]
          exact Submodule.smul_mem V1 c (Submodule.subset_span rfl)⟩
        map_add' := fun _ _ => Subtype.ext (map_add q0 _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul q0 _ _) }
    have hker : L_inter ≤ LinearMap.ker q1 := by
      intro z hz
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      rcases hz with ⟨x, ⟨hxI, _⟩, hxz⟩
      change q0 (L_mod.subtype z) = 0
      rw [← hxz]
      exact (Submodule.Quotient.mk_eq_zero I').mpr hxI
    let q2 : (L_mod ⧸ L_inter) →ₗ[ℂ] V1 := L_inter.liftQ q1 hker
    have hinj : Function.Injective q2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      obtain ⟨w, rfl⟩ := L_inter.mkQ_surjective z
      rcases w with ⟨y, hy⟩
      rcases hy with ⟨x, hxL, rfl⟩
      have h0 : I'.mkQ x.1 = 0 := congr_arg Subtype.val hz
      have hxI : x.1 ∈ I' := (Submodule.Quotient.mk_eq_zero I').mp h0
      exact (Submodule.Quotient.mk_eq_zero L_inter).mpr ⟨x, ⟨hxI, x.2⟩, rfl⟩
    have : IsNoetherian ℂ V1 := isNoetherian_of_isNoetherianRing_of_finite ℂ V1
    have : IsNoetherian ℂ (L_mod ⧸ L_inter) := isNoetherian_of_injective q2 hinj
    exact ⟨IsNoetherian.noetherian (⊤ : Submodule ℂ (L_mod ⧸ L_inter))⟩
  have hL_mod_fin : Module.Finite ℂ L_mod := Module.Finite.of_submodule_quotient L_inter
  obtain ⟨G_mod, hG_mod⟩ := Module.Finite.fg_top (R := ℂ) (M := L_mod)
  have hlift_G : ∀ g : G_mod, ∃ r : R, r ∈ L ∧ ∃ hrH : (r : T) ∈ H,
      IH_sub.mkQ ⟨(r : T), hrH⟩ = g.1.1 := by
    intro g
    rcases g.1.2 with ⟨x, ⟨r, hrL, hr_eq⟩, hx_eq⟩
    refine ⟨r, hrL, hr_eq ▸ x.2, ?_⟩
    have : (⟨(r : T), hr_eq ▸ x.2⟩ : H') = x := Subtype.ext hr_eq
    rw [this, hx_eq]
  choose gr hgrL hgrH hgr_eq using hlift_G
  let G : Finset R := G_mod.attach.image gr
  refine ⟨F ∪ G, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    intro r hr
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hr) with hrF | hrG
    · exact hFL r hrF
    · simp only [G, Finset.mem_image, Finset.mem_attach, true_and] at hrG
      rcases hrG with ⟨g, rfl⟩
      exact hgrL g
  · intro r hrL
    have hrH : (r : T) ∈ H := Ideal.subset_span ⟨r, hrL, rfl⟩
    let z : L_mod := ⟨IH_sub.mkQ ⟨(r : T), hrH⟩, ⟨⟨(r : T), hrH⟩, ⟨r, hrL, rfl⟩, rfl⟩⟩
    have hz_span : z ∈ Submodule.span ℂ (G_mod : Set L_mod) := by rw [hG_mod]; exact Submodule.mem_top
    rw [Submodule.mem_span_finset] at hz_span
    rcases hz_span with ⟨c, _, hc_sum⟩
    let r_G : R := ∑ g ∈ G_mod.attach, algebraMap ℂ R (c g.1) * gr g
    have hrG_span : r_G ∈ Ideal.span ((F ∪ G : Finset R) : Set R) := by
      refine Ideal.sum_mem _ fun g _ => ?_
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_union_right F
        (Finset.mem_image.mpr ⟨g, Finset.mem_attach _ _, rfl⟩))
    have hdiff_IH : ((r - r_G : R) : T) ∈ IH := by
      have hrG_H : (r_G : T) ∈ H := by
        change R.val (∑ g ∈ G_mod.attach, algebraMap ℂ R (c g.1) * gr g) ∈ H
        rw [map_sum]
        refine H.sum_mem fun g _ => ?_
        change algebraMap ℂ T (c g.1) * (gr g : T) ∈ H
        exact H.mul_mem_left _ (hgrH g)
      have hmk_eq : IH_sub.mkQ ⟨(r : T), hrH⟩ = IH_sub.mkQ ⟨(r_G : T), hrG_H⟩ := by
        have h1 : z.1 = (∑ g ∈ G_mod, c g • g).1 := congr_arg Subtype.val hc_sum.symm
        change z.1 = _
        rw [h1]
        have hsum_val : (∑ g ∈ G_mod, c g • g).1 = ∑ g ∈ G_mod, c g • g.1 := by
          change L_mod.subtype (∑ g ∈ G_mod, c g • g) = _
          rw [map_sum]; rfl
        rw [hsum_val, ← Finset.sum_attach G_mod (fun g => c g • g.1)]
        have hsum_rG : (⟨(r_G : T), hrG_H⟩ : H') =
            ∑ g ∈ G_mod.attach, c g.1 • (⟨(gr g : T), hgrH g⟩ : H') := by
          apply Subtype.ext
          change R.val (∑ g ∈ G_mod.attach, algebraMap ℂ R (c g.1) * gr g) =
            H'.subtype (∑ g ∈ G_mod.attach, c g.1 • (⟨(gr g : T), hgrH g⟩ : H'))
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          change algebraMap ℂ T (c g.1) * (gr g : T) = c g.1 • (gr g : T)
          rw [Algebra.smul_def]
        rw [hsum_rG, map_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_smul, hgr_eq g]
      have h0 : IH_sub.mkQ (⟨(r : T), hrH⟩ - ⟨(r_G : T), hrG_H⟩) = 0 := by
        rw [map_sub, hmk_eq, sub_self]
      exact (Submodule.Quotient.mk_eq_zero IH_sub).mp h0
    obtain ⟨r₀, hr₀L₀, hr₀_eq⟩ := hIH_in_L₀ _ hdiff_IH
    have hr₀_eq' : r - r_G = r₀ := Subtype.ext hr₀_eq.symm
    have hr₀_span : r₀ ∈ Ideal.span ((F ∪ G : Finset R) : Set R) :=
      Ideal.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hr₀L₀
    have : r = r₀ + r_G := by rw [← hr₀_eq']; abel
    rw [this]
    exact Ideal.add_mem _ hr₀_span hrG_span

theorem idealizer_pow_le_TI {T : Type*} [Ring T] [Algebra ℂ T]
    [IsNoetherianRing T] [IsNoetherian Tᵐᵒᵖ T]
    {𝔪 : Ideal T} [𝔪.IsTwoSided]
    (hlocal : ∀ a : T, a ∉ 𝔪 → IsUnit a) (hnt : 𝔪 ≠ ⊤)
    {I : Submodule Tᵐᵒᵖ T}
    (hfull : ∀ a : T, (∀ i ∈ I, a * i ∈ I) → a ∈ idealizerSubalg I)
    (hcodim : ∀ G : Submodule Tᵐᵒᵖ T, I < G → Module.Finite ℂ (T ⧸ G.restrictScalars ℂ)) :
    ∃ d : ℕ, 𝔪 ^ d ≤ Ideal.span (I : Set T) := by
  let TI : Ideal T := Ideal.span (I : Set T)
  have hTI_two : TI.IsTwoSided := by
    refine ⟨fun b ha => ?_⟩
    induction ha using Submodule.span_induction with
    | mem x hx => exact Ideal.subset_span (I.smul_mem (MulOpposite.op b) hx)
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact TI.add_mem hx hy
    | smul r x _ hx =>
      change (r * x) * b ∈ TI
      rw [mul_assoc]
      exact TI.mul_mem_left r hx
  let TI_op : Submodule Tᵐᵒᵖ T :=
    { carrier := TI
      zero_mem' := TI.zero_mem
      , add_mem' := fun ha hb => TI.add_mem ha hb
      smul_mem' := fun r x hx => hTI_two.mul_mem_of_left (MulOpposite.unop r) hx }
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ T := rightModOverIdealizer I T
  let _ : Module (idealizerSubalg I)ᵐᵒᵖ (T ⧸ TI_op) := rightModOverIdealizer I (T ⧸ TI_op)
  have hT_noeth : IsNoetherian (idealizerSubalg I)ᵐᵒᵖ T :=
    idealizer_isNoetherian_op_ambient hfull hcodim
  let mkR : T →ₗ[(idealizerSubalg I)ᵐᵒᵖ] (T ⧸ TI_op) :=
    { toFun := TI_op.mkQ
      map_add' := fun _ _ => map_add TI_op.mkQ _ _
      map_smul' := fun _ _ => rfl }
  have hQ_R_noeth : IsNoetherian (idealizerSubalg I)ᵐᵒᵖ (T ⧸ TI_op) :=
    isNoetherian_of_surjective mkR (LinearMap.range_eq_top.mpr TI_op.mkQ_surjective)
  have hQ_C_noeth : IsNoetherian ℂ (T ⧸ TI_op) := by
    rw [← monotone_stabilizes_iff_noetherian]
    intro f
    let toR : Submodule ℂ (T ⧸ TI_op) → Submodule (idealizerSubalg I)ᵐᵒᵖ (T ⧸ TI_op) := fun N =>
      { carrier := N
        zero_mem' := N.zero_mem
        , add_mem' := fun ha hb => N.add_mem ha hb
        smul_mem' := fun r z hz => by
          obtain ⟨x, rfl⟩ := TI_op.mkQ_surjective z
          rcases (MulOpposite.unop r).2 with ⟨c, hc⟩
          have heq : r • TI_op.mkQ x = c • TI_op.mkQ x := by
            have hdiff : x * ((MulOpposite.unop r : idealizerSubalg I) : T) - c • x ∈ TI_op := by
              have h1 : x * ((MulOpposite.unop r : idealizerSubalg I) : T) - c • x =
                  x * (((MulOpposite.unop r : idealizerSubalg I) : T) - algebraMap ℂ T c) := by
                rw [mul_sub, Algebra.smul_def, Algebra.commutes c x]
              rw [h1]
              exact TI.mul_mem_left x (Ideal.subset_span hc)
            have h0 : TI_op.mkQ (x * ((MulOpposite.unop r : idealizerSubalg I) : T) - c • x) = 0 :=
              (Submodule.Quotient.mk_eq_zero TI_op).mpr hdiff
            rw [map_sub] at h0
            have h2 := sub_eq_zero.mp h0
            have hsm : TI_op.mkQ (c • x) = c • TI_op.mkQ x := by
              rw [← smul_one_smul Tᵐᵒᵖ c x, ← smul_one_smul Tᵐᵒᵖ c (TI_op.mkQ x), map_smul]
            change TI_op.mkQ (x * ((MulOpposite.unop r : idealizerSubalg I) : T)) = c • TI_op.mkQ x
            rw [h2, hsm]
          rw [heq]
          exact N.smul_mem c hz }
    have hmono : Monotone (toR ∘ f) := fun a b hab z hz => f.monotone hab hz
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hQ_R_noeth ⟨toR ∘ f, hmono⟩
    refine ⟨n, fun m hm => ?_⟩
    ext z
    have hEq : toR (f n) = toR (f m) := hn m hm
    change z ∈ toR (f n) ↔ z ∈ toR (f m)
    rw [hEq]
  have hQ_C_fin : Module.Finite ℂ (T ⧸ TI_op) :=
    ⟨IsNoetherian.noetherian (⊤ : Submodule ℂ (T ⧸ TI_op))⟩
  have hQ_C_art : IsArtinian ℂ (T ⧸ TI_op) := isArtinian_of_fg_of_artinian'
  let mkC : T →ₗ[ℂ] (T ⧸ TI_op) :=
    { toFun := TI_op.mkQ
      map_add' := fun _ _ => map_add TI_op.mkQ _ _
      map_smul' := fun c x => by
        change TI_op.mkQ (c • x) = c • TI_op.mkQ x
        rw [← smul_one_smul Tᵐᵒᵖ c x, ← smul_one_smul Tᵐᵒᵖ c (TI_op.mkQ x), map_smul] }
  let D : ℕ → Submodule ℂ (T ⧸ TI_op) := fun n => ((𝔪 ^ n).restrictScalars ℂ).map mkC
  have hanti : Monotone (fun n => OrderDual.toDual (D n)) := fun a b hab =>
    Submodule.map_mono (fun x hx => Ideal.pow_le_pow_right hab hx)
  obtain ⟨d, hd⟩ := IsArtinian.monotone_stabilizes ⟨fun n => OrderDual.toDual (D n), hanti⟩
  refine ⟨d, ?_⟩
  have hstab : D d = D (d + 1) := hd (d + 1) (Nat.le_succ d)
  have hm_le_jac : 𝔪 ≤ Ring.jacobson T := by
    intro x hx
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hyx : y * x ∈ 𝔪 := 𝔪.mul_mem_left y hx
    have hnotm : y * x + 1 ∉ 𝔪 := by
      intro hmem
      have h1 : (1 : T) ∈ 𝔪 := by
        have : (1 : T) = (y * x + 1) - y * x := by abel
        rw [this]
        exact 𝔪.sub_mem hmem hyx
      exact hnt (Ideal.eq_top_of_isUnit_mem 𝔪 h1 isUnit_one)
    obtain ⟨u, hu⟩ := hlocal (y * x + 1) hnotm
    refine ⟨(u⁻¹ : Tˣ), ?_⟩
    rw [Submodule.mem_bot]
    have hmul : (u⁻¹ : Tˣ) * (y * x + 1) = 1 := by rw [← hu, Units.inv_mul]
    rw [mul_add, mul_one, ← mul_assoc] at hmul
    exact sub_eq_zero.mpr hmul
  let N : Submodule T (T ⧸ TI) := Submodule.map TI.mkQ (𝔪 ^ d)
  have hQ_T_noeth : IsNoetherian T (T ⧸ TI) :=
    isNoetherian_of_surjective TI.mkQ (LinearMap.range_eq_top.mpr TI.mkQ_surjective)
  have hN_fg : N.FG := hQ_T_noeth.noetherian N
  have hN_le : N ≤ Ring.jacobson T • N := by
    have hsm : 𝔪 • N = Submodule.map TI.mkQ (𝔪 ^ (d + 1)) := by
      rw [← Submodule.map_smul'', Ideal.smul_eq_mul, ← ideal_pow_succ_eq_mul_pow 𝔪 d]
    have hN_eq : N = Submodule.map TI.mkQ (𝔪 ^ (d + 1)) := by
      apply le_antisymm
      · rintro z ⟨x, hx, rfl⟩
        have hmemD : TI_op.mkQ x ∈ D (d + 1) := by
          rw [← hstab]
          exact ⟨x, hx, rfl⟩
        rcases hmemD with ⟨y, hy, hyx⟩
        have hyx' : TI_op.mkQ y = TI_op.mkQ x := hyx
        have hdiff : x - y ∈ TI := by
          have h0 : TI_op.mkQ (x - y) = 0 := by rw [map_sub, hyx', sub_self]
          exact (Submodule.Quotient.mk_eq_zero TI_op).mp h0
        have heqQ : TI.mkQ x = TI.mkQ y := by
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          exact hdiff
        exact ⟨y, hy, heqQ.symm⟩
      · exact Submodule.map_mono (Ideal.pow_le_pow_right (Nat.le_succ d))
    calc
      N = 𝔪 • N := by rw [hsm, ← hN_eq]
      _ ≤ Ring.jacobson T • N := Submodule.smul_mono_left hm_le_jac
  have hN_bot : N = ⊥ := hN_fg.eq_bot_of_le_jacobson_smul hN_le
  intro x hx
  have h0 : TI.mkQ x = 0 := by
    have hmem : TI.mkQ x ∈ N := ⟨x, hx, rfl⟩
    rw [hN_bot, Submodule.mem_bot] at hmem
    exact hmem
  exact (Submodule.Quotient.mk_eq_zero TI).mp h0

end IdealizerNoetherianity

section BimodTensorAndTriMat

private def bimodTensorRel (T I K : Type*) [Ring T] [AddCommGroup I] [Module Tᵐᵒᵖ I]
    [AddCommGroup K] [Module T K] : Submodule ℤ ((I × K) →₀ ℤ) :=
  Submodule.span ℤ
    ({ x | ∃ i₁ i₂ k, x = Finsupp.single (i₁ + i₂, k) 1 - Finsupp.single (i₁, k) 1 -
          Finsupp.single (i₂, k) 1 } ∪
     { x | ∃ i k₁ k₂, x = Finsupp.single (i, k₁ + k₂) 1 - Finsupp.single (i, k₁) 1 -
          Finsupp.single (i, k₂) 1 } ∪
     { x | ∃ t : T, ∃ i k, x = Finsupp.single (MulOpposite.op t • i, k) 1 -
          Finsupp.single (i, t • k) 1 })

def BimodTensor (T I K : Type*) [Ring T] [AddCommGroup I] [Module Tᵐᵒᵖ I]
    [AddCommGroup K] [Module T K] :=
  ((I × K) →₀ ℤ) ⧸ bimodTensorRel T I K

namespace BimodTensor

section Basic

variable {T I K : Type*} [Ring T] [AddCommGroup I] [Module Tᵐᵒᵖ I] [AddCommGroup K] [Module T K]

instance : AddCommGroup (BimodTensor T I K) :=
  Submodule.Quotient.addCommGroup (bimodTensorRel T I K)

def tmul (i : I) (k : K) : BimodTensor T I K :=
  (bimodTensorRel T I K).mkQ (Finsupp.single (i, k) 1)

theorem tmul_add_left (i₁ i₂ : I) (k : K) :
    tmul (T := T) (i₁ + i₂) k = tmul i₁ k + tmul i₂ k := by
  have hmem : Finsupp.single (i₁ + i₂, k) (1 : ℤ) - Finsupp.single (i₁, k) 1 -
      Finsupp.single (i₂, k) 1 ∈ bimodTensorRel T I K :=
    Submodule.subset_span (Or.inl (Or.inl ⟨i₁, i₂, k, rfl⟩))
  have h0 : (bimodTensorRel T I K).mkQ
      (Finsupp.single (i₁ + i₂, k) (1 : ℤ) - Finsupp.single (i₁, k) 1 -
        Finsupp.single (i₂, k) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  rw [map_sub, map_sub] at h0
  have h0' : (tmul (T := T) (i₁ + i₂) k - tmul i₁ k) - tmul i₂ k = 0 := h0
  rw [← sub_eq_zero, ← sub_sub]
  exact h0'

theorem tmul_add_right (i : I) (k₁ k₂ : K) :
    tmul (T := T) i (k₁ + k₂) = tmul i k₁ + tmul i k₂ := by
  have hmem : Finsupp.single (i, k₁ + k₂) (1 : ℤ) - Finsupp.single (i, k₁) 1 -
      Finsupp.single (i, k₂) 1 ∈ bimodTensorRel T I K :=
    Submodule.subset_span (Or.inl (Or.inr ⟨i, k₁, k₂, rfl⟩))
  have h0 : (bimodTensorRel T I K).mkQ
      (Finsupp.single (i, k₁ + k₂) (1 : ℤ) - Finsupp.single (i, k₁) 1 -
        Finsupp.single (i, k₂) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  rw [map_sub, map_sub] at h0
  have h0' : (tmul (T := T) i (k₁ + k₂) - tmul i k₁) - tmul i k₂ = 0 := h0
  rw [← sub_eq_zero, ← sub_sub]
  exact h0'

theorem tmul_bal (t : T) (i : I) (k : K) :
    tmul (T := T) (MulOpposite.op t • i) k = tmul i (t • k) := by
  have hmem : Finsupp.single (MulOpposite.op t • i, k) (1 : ℤ) -
      Finsupp.single (i, t • k) 1 ∈ bimodTensorRel T I K :=
    Submodule.subset_span (Or.inr ⟨t, i, k, rfl⟩)
  have h0 : (bimodTensorRel T I K).mkQ
      (Finsupp.single (MulOpposite.op t • i, k) (1 : ℤ) - Finsupp.single (i, t • k) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hmem
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

@[simp]
theorem tmul_zero_left (k : K) : tmul (T := T) (0 : I) k = 0 := by
  have h := tmul_add_left (T := T) (0 : I) 0 k
  rw [add_zero] at h
  have hsub := congr_arg (fun z => z - tmul (T := T) (0 : I) k) h
  simpa using hsub.symm

@[simp]
theorem tmul_zero_right (i : I) : tmul (T := T) i (0 : K) = 0 := by
  have h := tmul_add_right (T := T) i (0 : K) 0
  rw [add_zero] at h
  have hsub := congr_arg (fun z => z - tmul (T := T) i (0 : K)) h
  simpa using hsub.symm

theorem tmul_neg_left (i : I) (k : K) : tmul (T := T) (-i) k = -tmul i k := by
  apply eq_neg_of_add_eq_zero_left
  rw [← tmul_add_left, neg_add_cancel, tmul_zero_left]

theorem tmul_zsmul_left (n : ℤ) (i : I) (k : K) : tmul (T := T) (n • i) k = n • tmul i k := by
  let f : I →+ BimodTensor T I K :=
    { toFun := fun x => tmul x k
      map_zero' := tmul_zero_left k
      map_add' := fun x y => tmul_add_left x y k }
  exact map_zsmul f n i

theorem induction_on {P : BimodTensor T I K → Prop} (z : BimodTensor T I K)
    (h0 : P 0) (htmul : ∀ i k, P (tmul i k))
    (hadd : ∀ x y, P x → P y → P (x + y)) : P z := by
  obtain ⟨f, rfl⟩ := (bimodTensorRel T I K).mkQ_surjective z
  induction f using Finsupp.induction with
  | zero => rw [map_zero]; exact h0
  | single_add p n g _ _ ih =>
    rw [map_add]
    refine hadd _ _ ?_ ih
    have hsingle : Finsupp.single p n = n • Finsupp.single p (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsingle, map_zsmul]
    change n • tmul p.1 p.2 |> P
    rw [← tmul_zsmul_left]
    exact htmul (n • p.1) p.2

def lift {G : Type*} [AddCommGroup G] (f : I → K → G)
    (hadd_left : ∀ i₁ i₂ k, f (i₁ + i₂) k = f i₁ k + f i₂ k)
    (hadd_right : ∀ i k₁ k₂, f i (k₁ + k₂) = f i k₁ + f i k₂)
    (hbal : ∀ (t : T) (i : I) (k : K), f (MulOpposite.op t • i) k = f i (t • k)) :
    BimodTensor T I K →+ G :=
  let F : ((I × K) →₀ ℤ) →ₗ[ℤ] G := Finsupp.linearCombination ℤ (fun p : I × K => f p.1 p.2)
  have hker : bimodTensorRel T I K ≤ LinearMap.ker F := by
    rw [bimodTensorRel, Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hx with (⟨i₁, i₂, k, rfl⟩ | ⟨i, k₁, k₂, rfl⟩) | ⟨t, i, k, rfl⟩
    · simp [F, hadd_left]
    · simp [F, hadd_right]
    · simp [F, hbal]
  ((bimodTensorRel T I K).liftQ F hker).toAddMonoidHom

@[simp]
theorem lift_tmul {G : Type*} [AddCommGroup G] (f : I → K → G)
    (hadd_left : ∀ i₁ i₂ k, f (i₁ + i₂) k = f i₁ k + f i₂ k)
    (hadd_right : ∀ i k₁ k₂, f i (k₁ + k₂) = f i k₁ + f i k₂)
    (hbal : ∀ (t : T) (i : I) (k : K), f (MulOpposite.op t • i) k = f i (t • k))
    (i : I) (k : K) :
    lift f hadd_left hadd_right hbal (tmul i k) = f i k := by
  show Finsupp.linearCombination ℤ (fun p : I × K => f p.1 p.2) (Finsupp.single (i, k) 1) = f i k
  simp

theorem hom_ext {G : Type*} [AddCommGroup G] {f g : BimodTensor T I K →+ G}
    (h : ∀ i k, f (tmul i k) = g (tmul i k)) : f = g := by
  ext z
  refine induction_on (P := fun z => f z = g z) z ?_ ?_ ?_
  · rw [map_zero, map_zero]
  · exact h
  · intro x y hx hy; rw [map_add, map_add, hx, hy]

theorem tmul_sum_left {ι : Type*} (s : Finset ι) (g : ι → I) (k : K) :
    tmul (T := T) (∑ j ∈ s, g j) k = ∑ j ∈ s, tmul (g j) k := by
  let φ : I →+ BimodTensor T I K :=
    { toFun := fun i => tmul i k
      map_zero' := tmul_zero_left k
      map_add' := fun a b => tmul_add_left a b k }
  exact map_sum φ g s

theorem tmul_sum_right {ι : Type*} (s : Finset ι) (i : I) (g : ι → K) :
    tmul (T := T) i (∑ j ∈ s, g j) = ∑ j ∈ s, tmul i (g j) := by
  let φ : K →+ BimodTensor T I K :=
    { toFun := fun k => tmul i k
      map_zero' := tmul_zero_right i
      map_add' := fun a b => tmul_add_right i a b }
  exact map_sum φ g s

end Basic

section Modules

variable {T I K : Type*} [Ring T] [AddCommGroup I] [Module Tᵐᵒᵖ I] [AddCommGroup K] [Module T K]

private def lsmulHom {R : Type*} [Ring R] [Module R I] [SMulCommClass R Tᵐᵒᵖ I] (r : R) :
    BimodTensor T I K →+ BimodTensor T I K :=
  lift (fun i k => tmul (T := T) (r • i) k)
    (fun i₁ i₂ k => by rw [smul_add, tmul_add_left])
    (fun i k₁ k₂ => tmul_add_right (r • i) k₁ k₂)
    (fun t i k => by rw [smul_comm r (MulOpposite.op t) i, tmul_bal])

instance (priority := 50) instModuleLeft {R : Type*} [Ring R] [Module R I]
    [SMulCommClass R Tᵐᵒᵖ I] : Module R (BimodTensor T I K) :=
  { smul := fun r x => lsmulHom r x
    one_smul := fun x => by
      refine induction_on (P := fun x => lsmulHom (1 : R) x = x) x ?_ ?_ ?_
      · exact map_zero (lsmulHom (1 : R))
      · intro i k; change lsmulHom (1 : R) (tmul i k) = tmul i k; simp [lsmulHom]
      · intro a b ha hb
        have ha' : lsmulHom (1 : R) a = a := ha
        have hb' : lsmulHom (1 : R) b = b := hb
        change lsmulHom (1 : R) (a + b) = a + b
        rw [map_add, ha', hb']
    mul_smul := fun r s x => by
      refine induction_on (P := fun x => lsmulHom (r * s) x = lsmulHom r (lsmulHom s x)) x ?_ ?_ ?_
      · change lsmulHom (r * s) 0 = lsmulHom r (lsmulHom s 0)
        simp
      · intro i k
        change lsmulHom (r * s) (tmul i k) = lsmulHom r (lsmulHom s (tmul i k))
        simp [lsmulHom, mul_smul]
      · intro a b ha hb
        change lsmulHom (r * s) (a + b) = lsmulHom r (lsmulHom s (a + b))
        rw [map_add, map_add, map_add]
        exact congr_arg₂ (· + ·) ha hb
    smul_zero := fun r => map_zero (lsmulHom r)
    smul_add := fun r x y => map_add (lsmulHom r) x y
    , add_smul := fun r s x => by
      refine induction_on (P := fun x => lsmulHom (r + s) x = lsmulHom r x + lsmulHom s x) x ?_ ?_ ?_
      · change lsmulHom (r + s) 0 = lsmulHom r 0 + lsmulHom s 0; simp
      · intro i k
        change lsmulHom (r + s) (tmul i k) = lsmulHom r (tmul i k) + lsmulHom s (tmul i k)
        simp [lsmulHom, add_smul, tmul_add_left]
      · intro a b ha hb
        change lsmulHom (r + s) (a + b) = lsmulHom r (a + b) + lsmulHom s (a + b)
        rw [map_add, map_add, map_add]
        have h1 : lsmulHom (r + s) a = lsmulHom r a + lsmulHom s a := ha
        have h2 : lsmulHom (r + s) b = lsmulHom r b + lsmulHom s b := hb
        rw [h1, h2]
        abel
    zero_smul := fun x => by
      refine induction_on (P := fun x => lsmulHom (0 : R) x = 0) x ?_ ?_ ?_
      · exact map_zero (lsmulHom (0 : R))
      · intro i k
        change lsmulHom (0 : R) (tmul i k) = 0
        simp [lsmulHom]
      · intro a b ha hb
        have ha' : lsmulHom (0 : R) a = 0 := ha
        have hb' : lsmulHom (0 : R) b = 0 := hb
        change lsmulHom (0 : R) (a + b) = 0
        rw [map_add, ha', hb', add_zero] }

@[simp]
theorem smul_tmul {R : Type*} [Ring R] [Module R I] [SMulCommClass R Tᵐᵒᵖ I]
    (r : R) (i : I) (k : K) :
    r • tmul (T := T) i k = tmul (r • i) k :=
  lift_tmul _ _ _ _ i k

private def rsmulHom {R' : Type*} [Ring R'] [Module R'ᵐᵒᵖ K] [SMulCommClass T R'ᵐᵒᵖ K]
    (s : R'ᵐᵒᵖ) : BimodTensor T I K →+ BimodTensor T I K :=
  lift (fun i k => tmul (T := T) i (s • k))
    (fun i₁ i₂ k => tmul_add_left i₁ i₂ (s • k))
    (fun i k₁ k₂ => by rw [smul_add, tmul_add_right])
    (fun t i k => by rw [tmul_bal, smul_comm t s k])

instance (priority := 60) instModuleRight {R' : Type*} [Ring R'] [Module R'ᵐᵒᵖ K]
    [SMulCommClass T R'ᵐᵒᵖ K] : Module R'ᵐᵒᵖ (BimodTensor T I K) :=
  { smul := fun s x => rsmulHom s x
    one_smul := fun x => by
      refine induction_on (P := fun x => rsmulHom (1 : R'ᵐᵒᵖ) x = x) x ?_ ?_ ?_
      · exact map_zero (rsmulHom (1 : R'ᵐᵒᵖ))
      · intro i k; change rsmulHom (1 : R'ᵐᵒᵖ) (tmul i k) = tmul i k; simp [rsmulHom]
      · intro a b ha hb
        have ha' : rsmulHom (1 : R'ᵐᵒᵖ) a = a := ha
        have hb' : rsmulHom (1 : R'ᵐᵒᵖ) b = b := hb
        change rsmulHom (1 : R'ᵐᵒᵖ) (a + b) = a + b
        rw [map_add, ha', hb']
    mul_smul := fun s₁ s₂ x => by
      refine induction_on (P := fun x => rsmulHom (s₁ * s₂) x = rsmulHom s₁ (rsmulHom s₂ x)) x ?_ ?_ ?_
      · change rsmulHom (s₁ * s₂) 0 = rsmulHom s₁ (rsmulHom s₂ 0); simp
      · intro i k
        change rsmulHom (s₁ * s₂) (tmul i k) = rsmulHom s₁ (rsmulHom s₂ (tmul i k))
        simp [rsmulHom, mul_smul]
      · intro a b ha hb
        change rsmulHom (s₁ * s₂) (a + b) = rsmulHom s₁ (rsmulHom s₂ (a + b))
        rw [map_add, map_add, map_add]
        exact congr_arg₂ (· + ·) ha hb
    smul_zero := fun s => map_zero (rsmulHom s)
    smul_add := fun s x y => map_add (rsmulHom s) x y
    , add_smul := fun s₁ s₂ x => by
      refine induction_on (P := fun x => rsmulHom (s₁ + s₂) x = rsmulHom s₁ x + rsmulHom s₂ x) x ?_ ?_ ?_
      · change rsmulHom (s₁ + s₂) 0 = rsmulHom s₁ 0 + rsmulHom s₂ 0; simp
      · intro i k
        change rsmulHom (s₁ + s₂) (tmul i k) = rsmulHom s₁ (tmul i k) + rsmulHom s₂ (tmul i k)
        simp [rsmulHom, add_smul, tmul_add_right]
      · intro a b ha hb
        change rsmulHom (s₁ + s₂) (a + b) = rsmulHom s₁ (a + b) + rsmulHom s₂ (a + b)
        rw [map_add, map_add, map_add]
        have h1 : rsmulHom (s₁ + s₂) a = rsmulHom s₁ a + rsmulHom s₂ a := ha
        have h2 : rsmulHom (s₁ + s₂) b = rsmulHom s₁ b + rsmulHom s₂ b := hb
        rw [h1, h2]
        abel
    zero_smul := fun x => by
      refine induction_on (P := fun x => rsmulHom (0 : R'ᵐᵒᵖ) x = 0) x ?_ ?_ ?_
      · exact map_zero (rsmulHom (0 : R'ᵐᵒᵖ))
      · intro i k
        change rsmulHom (0 : R'ᵐᵒᵖ) (tmul i k) = 0
        simp [rsmulHom]
      · intro a b ha hb
        have ha' : rsmulHom (0 : R'ᵐᵒᵖ) a = 0 := ha
        have hb' : rsmulHom (0 : R'ᵐᵒᵖ) b = 0 := hb
        change rsmulHom (0 : R'ᵐᵒᵖ) (a + b) = 0
        rw [map_add, ha', hb', add_zero] }

@[simp]
theorem op_smul_tmul {R' : Type*} [Ring R'] [Module R'ᵐᵒᵖ K] [SMulCommClass T R'ᵐᵒᵖ K]
    (s : R'ᵐᵒᵖ) (i : I) (k : K) :
    s • tmul (T := T) i k = tmul i (s • k) :=
  lift_tmul _ _ _ _ i k

instance (priority := 50) instSMulCommClass {R R' : Type*} [Ring R] [Ring R']
    [Module R I] [SMulCommClass R Tᵐᵒᵖ I] [Module R'ᵐᵒᵖ K] [SMulCommClass T R'ᵐᵒᵖ K] :
    SMulCommClass R R'ᵐᵒᵖ (BimodTensor T I K) where
  smul_comm r s x := by
    refine induction_on (P := fun x => r • s • x = s • r • x) x ?_ ?_ ?_
    · simp
    · intro i k
      rw [op_smul_tmul, smul_tmul, smul_tmul, op_smul_tmul]
    · intro a b ha hb
      rw [smul_add, smul_add, smul_add, smul_add, ha, hb]

theorem finite_left {R : Type*} [Ring R] [Module R I] [SMulCommClass R Tᵐᵒᵖ I]
    [Module.Finite R I] [Module.Finite T K] :
    Module.Finite R (BimodTensor T I K) := by
  classical
  obtain ⟨S_I, hS_I⟩ := Module.Finite.fg_top (R := R) (M := I)
  obtain ⟨S_K, hS_K⟩ := Module.Finite.fg_top (R := T) (M := K)
  let F : Finset (BimodTensor T I K) := (S_I ×ˢ S_K).image fun p => tmul p.1 p.2
  refine ⟨⟨F, eq_top_iff.mpr fun z _ => ?_⟩⟩
  refine induction_on (P := fun z => z ∈ Submodule.span R (F : Set (BimodTensor T I K))) z ?_ ?_ ?_
  · exact Submodule.zero_mem _
  · intro i k
    have hk : k ∈ Submodule.span T (S_K : Set K) := by rw [hS_K]; exact Submodule.mem_top
    rw [Submodule.mem_span_finset] at hk
    rcases hk with ⟨t, _, ht_sum⟩
    rw [← ht_sum, tmul_sum_right]
    refine Submodule.sum_mem _ fun y hy => ?_
    rw [← tmul_bal]
    have hi : MulOpposite.op (t y) • i ∈ Submodule.span R (S_I : Set I) := by
      rw [hS_I]; exact Submodule.mem_top
    rw [Submodule.mem_span_finset] at hi
    rcases hi with ⟨r, _, hr_sum⟩
    rw [← hr_sum, tmul_sum_left]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [← smul_tmul]
    refine Submodule.smul_mem _ (r x) (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

theorem finite_right {R' : Type*} [Ring R'] [Module R'ᵐᵒᵖ K] [SMulCommClass T R'ᵐᵒᵖ K]
    [Module.Finite Tᵐᵒᵖ I] [Module.Finite R'ᵐᵒᵖ K] :
    Module.Finite R'ᵐᵒᵖ (BimodTensor T I K) := by
  classical
  obtain ⟨S_I, hS_I⟩ := Module.Finite.fg_top (R := Tᵐᵒᵖ) (M := I)
  obtain ⟨S_K, hS_K⟩ := Module.Finite.fg_top (R := R'ᵐᵒᵖ) (M := K)
  let F : Finset (BimodTensor T I K) := (S_I ×ˢ S_K).image fun p => tmul p.1 p.2
  refine ⟨⟨F, eq_top_iff.mpr fun z _ => ?_⟩⟩
  refine induction_on (P := fun z => z ∈ Submodule.span R'ᵐᵒᵖ (F : Set (BimodTensor T I K))) z ?_ ?_ ?_
  · exact Submodule.zero_mem _
  · intro i k
    have hi : i ∈ Submodule.span Tᵐᵒᵖ (S_I : Set I) := by rw [hS_I]; exact Submodule.mem_top
    rw [Submodule.mem_span_finset] at hi
    rcases hi with ⟨t, _, ht_sum⟩
    rw [← ht_sum, tmul_sum_left]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hbal : tmul (T := T) (t x • x) k = tmul x (MulOpposite.unop (t x) • k) := by
      have : t x = MulOpposite.op (MulOpposite.unop (t x)) := (MulOpposite.op_unop (t x)).symm
      conv_lhs => rw [this]
      exact tmul_bal (MulOpposite.unop (t x)) x k
    rw [hbal]
    have hk : MulOpposite.unop (t x) • k ∈ Submodule.span R'ᵐᵒᵖ (S_K : Set K) := by
      rw [hS_K]; exact Submodule.mem_top
    rw [Submodule.mem_span_finset] at hk
    rcases hk with ⟨s, _, hs_sum⟩
    rw [← hs_sum, tmul_sum_right]
    refine Submodule.sum_mem _ fun y hy => ?_
    rw [← op_smul_tmul]
    refine Submodule.smul_mem _ (s y) (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
  · intro a b ha hb
    exact Submodule.add_mem _ ha hb

end Modules

end BimodTensor

structure TriMat (R M R' : Type*) where
  r : R
  m : M
  s : R'

namespace TriMat

theorem ext {R M R' : Type*} {a b : TriMat R M R'}
    (hr : a.r = b.r) (hm : a.m = b.m) (hs : a.s = b.s) : a = b := by
  cases a; cases b; congr

section AddStruct

variable {R M R' : Type*} [Ring R] [Ring R'] [AddCommGroup M]

instance : Zero (TriMat R M R') := ⟨⟨0, 0, 0⟩⟩
instance : One (TriMat R M R') := ⟨⟨1, 0, 1⟩⟩
instance : Add (TriMat R M R') := ⟨fun a b => ⟨a.r + b.r, a.m + b.m, a.s + b.s⟩⟩
instance : Neg (TriMat R M R') := ⟨fun a => ⟨-a.r, -a.m, -a.s⟩⟩
instance : Sub (TriMat R M R') := ⟨fun a b => ⟨a.r - b.r, a.m - b.m, a.s - b.s⟩⟩

@[simp] theorem zero_r : (0 : TriMat R M R').r = 0 := rfl
@[simp] theorem zero_m : (0 : TriMat R M R').m = 0 := rfl
@[simp] theorem zero_s : (0 : TriMat R M R').s = 0 := rfl
@[simp] theorem one_r : (1 : TriMat R M R').r = 1 := rfl
@[simp] theorem one_m : (1 : TriMat R M R').m = 0 := rfl
@[simp] theorem one_s : (1 : TriMat R M R').s = 1 := rfl
@[simp] theorem add_r (a b : TriMat R M R') : (a + b).r = a.r + b.r := rfl
@[simp] theorem add_m (a b : TriMat R M R') : (a + b).m = a.m + b.m := rfl
@[simp] theorem add_s (a b : TriMat R M R') : (a + b).s = a.s + b.s := rfl
@[simp] theorem neg_r (a : TriMat R M R') : (-a).r = -a.r := rfl
@[simp] theorem neg_m (a : TriMat R M R') : (-a).m = -a.m := rfl
@[simp] theorem neg_s (a : TriMat R M R') : (-a).s = -a.s := rfl
@[simp] theorem sub_r (a b : TriMat R M R') : (a - b).r = a.r - b.r := rfl
@[simp] theorem sub_m (a b : TriMat R M R') : (a - b).m = a.m - b.m := rfl
@[simp] theorem sub_s (a b : TriMat R M R') : (a - b).s = a.s - b.s := rfl

end AddStruct

section MulStruct

variable {R M R' : Type*} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [Module R'ᵐᵒᵖ M]

instance : Mul (TriMat R M R') :=
  ⟨fun a b => ⟨a.r * b.r, a.r • b.m + MulOpposite.op b.s • a.m, a.s * b.s⟩⟩

@[simp] theorem mul_r (a b : TriMat R M R') : (a * b).r = a.r * b.r := rfl
@[simp] theorem mul_m (a b : TriMat R M R') :
    (a * b).m = a.r • b.m + MulOpposite.op b.s • a.m := rfl
@[simp] theorem mul_s (a b : TriMat R M R') : (a * b).s = a.s * b.s := rfl

end MulStruct

section RingStruct

variable {R M R' : Type*} [Ring R] [Ring R'] [AddCommGroup M]
  [Module R M] [Module R'ᵐᵒᵖ M] [SMulCommClass R R'ᵐᵒᵖ M]

instance : Ring (TriMat R M R') :=
  { zero_add := fun a => by apply TriMat.ext <;> simp
    , add_assoc := fun a b c => by apply TriMat.ext <;> simp [add_assoc]
    , add_zero := fun a => by apply TriMat.ext <;> simp
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun a => by apply TriMat.ext <;> simp
    , add_comm := fun a b => by apply TriMat.ext <;> simp [add_comm]
    sub_eq_add_neg := fun a b => by apply TriMat.ext <;> simp [sub_eq_add_neg]
    left_distrib := fun a b c => by
      apply TriMat.ext
      · exact mul_add _ _ _
      · simp only [mul_m, add_m, add_s, smul_add, MulOpposite.op_add, add_smul]
        abel
      · exact mul_add _ _ _
    right_distrib := fun a b c => by
      apply TriMat.ext
      · exact add_mul _ _ _
      · simp only [mul_m, add_m, add_r, add_smul, smul_add]
        abel
      · exact add_mul _ _ _
    zero_mul := fun a => by apply TriMat.ext <;> simp
    mul_zero := fun a => by apply TriMat.ext <;> simp
    one_mul := fun a => by apply TriMat.ext <;> simp
    mul_one := fun a => by apply TriMat.ext <;> simp
    mul_assoc := fun a b c => by
      apply TriMat.ext
      · exact mul_assoc _ _ _
      · simp only [mul_m, mul_r, mul_s, mul_smul, smul_add, MulOpposite.op_mul]
        rw [smul_comm a.r (MulOpposite.op c.s) b.m]
        abel
      · exact mul_assoc _ _ _ }

theorem isNoetherianRing [IsNoetherianRing R] [IsNoetherianRing R'] [Module.Finite R M] :
    IsNoetherianRing (TriMat R M R') := by
  let J_M : Ideal (TriMat R M R') :=
    { carrier := { x | x.r = 0 ∧ x.s = 0 }
      zero_mem' := ⟨rfl, rfl⟩
      , add_mem' := fun ⟨hr₁, hs₁⟩ ⟨hr₂, hs₂⟩ => ⟨by simp [hr₁, hr₂], by simp [hs₁, hs₂]⟩
      smul_mem' := fun a x ⟨hr, hs⟩ => ⟨by simp [hr], by simp [hs]⟩ }
  have hJM_noeth : IsNoetherian (TriMat R M R') J_M := by
    rw [← monotone_stabilizes_iff_noetherian]
    intro f
    let toM : Submodule (TriMat R M R') J_M → Submodule R M := fun N =>
      { carrier := { m : M | (⟨⟨0, m, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) ∈ N }
        zero_mem' := N.zero_mem
        , add_mem' := fun {a b} ha hb => by
          have hadd : (⟨⟨0, a + b, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) =
              ⟨⟨0, a, 0⟩, ⟨rfl, rfl⟩⟩ + ⟨⟨0, b, 0⟩, ⟨rfl, rfl⟩⟩ := by
            apply Subtype.ext; apply TriMat.ext <;> simp
          change (⟨⟨0, a + b, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) ∈ N
          rw [hadd]
          exact N.add_mem ha hb
        smul_mem' := fun r m hm => by
          have h1 : (⟨r, 0, 0⟩ : TriMat R M R') • (⟨⟨0, m, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) =
              (⟨⟨0, r • m, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) := by
            apply Subtype.ext; apply TriMat.ext <;> simp
          change (⟨⟨0, r • m, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) ∈ N
          rw [← h1]
          exact N.smul_mem ⟨r, 0, 0⟩ hm }
    have hmono : Monotone (toM ∘ f) := fun a b hab m hm => f.monotone hab hm
    have : IsNoetherian R M := isNoetherian_of_isNoetherianRing_of_finite R M
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨toM ∘ f, hmono⟩
    refine ⟨n, fun k hk => ?_⟩
    have hEq : toM (f n) = toM (f k) := hn k hk
    ext ⟨⟨r, m, s⟩, hr, hs⟩
    dsimp at hr hs
    subst hr; subst hs
    change m ∈ toM (f n) ↔ m ∈ toM (f k)
    rw [hEq]
  have hQ_noeth : IsNoetherian (TriMat R M R') (TriMat R M R' ⧸ J_M) := by
    let π : TriMat R M R' →+* R × R' :=
      { toFun := fun x => (x.r, x.s)
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hπ_surj : Function.Surjective π := fun p => ⟨⟨p.1, 0, p.2⟩, rfl⟩
    have hprod_noeth : IsNoetherianRing (R × R') := by
      change IsNoetherian (R × R') (R × R')
      rw [← monotone_stabilizes_iff_noetherian]
      intro f
      let toR : Ideal (R × R') → Ideal R := fun I =>
        { carrier := { r : R | (r, (0 : R')) ∈ I }
          zero_mem' := I.zero_mem
          , add_mem' := fun ha hb => by simpa using I.add_mem ha hb
          smul_mem' := fun a r hr => by simpa using I.mul_mem_left (a, (0 : R')) hr }
      let toR' : Ideal (R × R') → Ideal R' := fun I =>
        { carrier := { s : R' | ((0 : R), s) ∈ I }
          zero_mem' := I.zero_mem
          , add_mem' := fun ha hb => by simpa using I.add_mem ha hb
          smul_mem' := fun a s hs => by simpa using I.mul_mem_left ((0 : R), a) hs }
      have hmono1 : Monotone (toR ∘ f) := fun a b hab r hr => f.monotone hab hr
      have hmono2 : Monotone (toR' ∘ f) := fun a b hab s hs => f.monotone hab hs
      obtain ⟨n₁, hn₁⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨toR ∘ f, hmono1⟩
      obtain ⟨n₂, hn₂⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨toR' ∘ f, hmono2⟩
      refine ⟨max n₁ n₂, fun k hk => le_antisymm (f.monotone hk) ?_⟩
      intro ⟨r, s⟩ hrs
      have h1 : (r, (0 : R')) ∈ f k := by simpa using (f k).smul_mem ((1 : R), (0 : R')) hrs
      have h2 : ((0 : R), s) ∈ f k := by simpa using (f k).smul_mem ((0 : R), (1 : R')) hrs
      have hEq1 : toR (f n₁) = toR (f k) := hn₁ k (le_trans (le_max_left _ _) hk)
      have hEq2 : toR' (f n₂) = toR' (f k) := hn₂ k (le_trans (le_max_right _ _) hk)
      have hr_in : (r, (0 : R')) ∈ f (max n₁ n₂) := by
        have : r ∈ toR (f n₁) := by rw [hEq1]; exact h1
        exact f.monotone (le_max_left n₁ n₂) this
      have hs_in : ((0 : R), s) ∈ f (max n₁ n₂) := by
        have : s ∈ toR' (f n₂) := by rw [hEq2]; exact h2
        exact f.monotone (le_max_right n₁ n₂) this
      have hpair : (r, s) = (r, (0 : R')) + ((0 : R), s) := by ext <;> simp
      rw [hpair]
      exact (f (max n₁ n₂)).add_mem hr_in hs_in
    rw [← monotone_stabilizes_iff_noetherian]
    intro f
    let mapP0 : TriMat R M R' →ₛₗ[π] (R × R') :=
      { toFun := π
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let mapP : (TriMat R M R' ⧸ J_M) →ₛₗ[π] (R × R') :=
      J_M.liftQ mapP0 (fun x ⟨hr, hs⟩ => by rw [LinearMap.mem_ker]; exact Prod.ext hr hs)
    have hmapP_inj : Function.Injective mapP := by
      intro z₁ z₂ h
      obtain ⟨x₁, rfl⟩ := J_M.mkQ_surjective z₁
      obtain ⟨x₂, rfl⟩ := J_M.mkQ_surjective z₂
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hp : (x₁.r, x₁.s) = (x₂.r, x₂.s) := h
      exact ⟨sub_eq_zero.mpr (congr_arg Prod.fst hp), sub_eq_zero.mpr (congr_arg Prod.snd hp)⟩
    have : RingHomSurjective π := ⟨hπ_surj⟩
    let toProd : Submodule (TriMat R M R') (TriMat R M R' ⧸ J_M) → Ideal (R × R') :=
      fun N => Submodule.map mapP N
    have hmono : Monotone (toProd ∘ f) := fun a b hab => Submodule.map_mono (f.monotone hab)
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hprod_noeth ⟨toProd ∘ f, hmono⟩
    refine ⟨n, fun k hk => le_antisymm (f.monotone hk) ?_⟩
    intro z hz
    have hEq : toProd (f n) = toProd (f k) := hn k hk
    have hz_in : mapP z ∈ toProd (f n) := by rw [hEq]; exact ⟨z, hz, rfl⟩
    rcases hz_in with ⟨w, hw, hwz⟩
    rw [← hmapP_inj hwz]
    exact hw
  exact (isNoetherian_iff_submodule_quotient J_M).mpr ⟨hJM_noeth, hQ_noeth⟩

theorem isNoetherian_op [IsNoetherian Rᵐᵒᵖ R] [IsNoetherian R'ᵐᵒᵖ R'] [Module.Finite R'ᵐᵒᵖ M] :
    IsNoetherian (TriMat R M R')ᵐᵒᵖ (TriMat R M R') := by
  let J_M : Submodule (TriMat R M R')ᵐᵒᵖ (TriMat R M R') :=
    { carrier := { x | x.r = 0 ∧ x.s = 0 }
      zero_mem' := ⟨rfl, rfl⟩
      , add_mem' := fun ⟨hr₁, hs₁⟩ ⟨hr₂, hs₂⟩ => ⟨by simp [hr₁, hr₂], by simp [hs₁, hs₂]⟩
      smul_mem' := fun a x ⟨hr, hs⟩ =>
        ⟨by change x.r * (MulOpposite.unop a).r = 0; simp [hr],
         by change x.s * (MulOpposite.unop a).s = 0; simp [hs]⟩ }
  have hJM_noeth : IsNoetherian (TriMat R M R')ᵐᵒᵖ J_M := by
    rw [← monotone_stabilizes_iff_noetherian]
    intro f
    let toM : Submodule (TriMat R M R')ᵐᵒᵖ J_M → Submodule R'ᵐᵒᵖ M := fun N =>
      { carrier := { m : M | (⟨⟨0, m, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) ∈ N }
        zero_mem' := N.zero_mem
        , add_mem' := fun {a b} ha hb => by
          have hadd : (⟨⟨0, a + b, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) =
              ⟨⟨0, a, 0⟩, ⟨rfl, rfl⟩⟩ + ⟨⟨0, b, 0⟩, ⟨rfl, rfl⟩⟩ := by
            apply Subtype.ext; apply TriMat.ext <;> simp
          change (⟨⟨0, a + b, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) ∈ N
          rw [hadd]
          exact N.add_mem ha hb
        smul_mem' := fun s m hm => by
          have h1 : MulOpposite.op (⟨0, 0, MulOpposite.unop s⟩ : TriMat R M R') •
              (⟨⟨0, m, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) = (⟨⟨0, s • m, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) := by
            apply Subtype.ext; apply TriMat.ext <;> simp
          change (⟨⟨0, s • m, 0⟩, ⟨rfl, rfl⟩⟩ : J_M) ∈ N
          rw [← h1]
          exact N.smul_mem (MulOpposite.op ⟨0, 0, MulOpposite.unop s⟩) hm }
    have hmono : Monotone (toM ∘ f) := fun a b hab m hm => f.monotone hab hm
    have : IsNoetherianRing R'ᵐᵒᵖ := (isNoetherian_op_iff_isNoetherianRing_op R').mp inferInstance
    have : IsNoetherian R'ᵐᵒᵖ M := isNoetherian_of_isNoetherianRing_of_finite R'ᵐᵒᵖ M
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨toM ∘ f, hmono⟩
    refine ⟨n, fun k hk => ?_⟩
    have hEq : toM (f n) = toM (f k) := hn k hk
    ext ⟨⟨r, m, s⟩, hr, hs⟩
    dsimp at hr hs
    subst hr; subst hs
    change m ∈ toM (f n) ↔ m ∈ toM (f k)
    rw [hEq]
  have hQ_noeth : IsNoetherian (TriMat R M R')ᵐᵒᵖ (TriMat R M R' ⧸ J_M) := by
    let π : (TriMat R M R')ᵐᵒᵖ →+* Rᵐᵒᵖ × R'ᵐᵒᵖ :=
      { toFun := fun x => (MulOpposite.op (MulOpposite.unop x).r,
          MulOpposite.op (MulOpposite.unop x).s)
        map_one' := rfl
        map_mul' := fun a b => by ext <;> simp [MulOpposite.op_mul]
        map_zero' := rfl
        map_add' := fun a b => by ext <;> simp }
    have hπ_surj : Function.Surjective π := fun p =>
      ⟨MulOpposite.op ⟨MulOpposite.unop p.1, 0, MulOpposite.unop p.2⟩, by ext <;> rfl⟩
    have : IsNoetherianRing Rᵐᵒᵖ := (isNoetherian_op_iff_isNoetherianRing_op R).mp inferInstance
    have : IsNoetherianRing R'ᵐᵒᵖ := (isNoetherian_op_iff_isNoetherianRing_op R').mp inferInstance
    have hprod_noeth : IsNoetherianRing (Rᵐᵒᵖ × R'ᵐᵒᵖ) := by
      change IsNoetherian (Rᵐᵒᵖ × R'ᵐᵒᵖ) (Rᵐᵒᵖ × R'ᵐᵒᵖ)
      rw [← monotone_stabilizes_iff_noetherian]
      intro f
      let toR : Ideal (Rᵐᵒᵖ × R'ᵐᵒᵖ) → Ideal Rᵐᵒᵖ := fun I =>
        { carrier := { r : Rᵐᵒᵖ | (r, (0 : R'ᵐᵒᵖ)) ∈ I }
          zero_mem' := I.zero_mem
          , add_mem' := fun ha hb => by simpa using I.add_mem ha hb
          smul_mem' := fun a r hr => by simpa using I.mul_mem_left (a, (0 : R'ᵐᵒᵖ)) hr }
      let toR' : Ideal (Rᵐᵒᵖ × R'ᵐᵒᵖ) → Ideal R'ᵐᵒᵖ := fun I =>
        { carrier := { s : R'ᵐᵒᵖ | ((0 : Rᵐᵒᵖ), s) ∈ I }
          zero_mem' := I.zero_mem
          , add_mem' := fun ha hb => by simpa using I.add_mem ha hb
          smul_mem' := fun a s hs => by simpa using I.mul_mem_left ((0 : Rᵐᵒᵖ), a) hs }
      have hmono1 : Monotone (toR ∘ f) := fun a b hab r hr => f.monotone hab hr
      have hmono2 : Monotone (toR' ∘ f) := fun a b hab s hs => f.monotone hab hs
      obtain ⟨n₁, hn₁⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨toR ∘ f, hmono1⟩
      obtain ⟨n₂, hn₂⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨toR' ∘ f, hmono2⟩
      refine ⟨max n₁ n₂, fun k hk => le_antisymm (f.monotone hk) ?_⟩
      intro ⟨r, s⟩ hrs
      have h1 : (r, (0 : R'ᵐᵒᵖ)) ∈ f k := by
        simpa using (f k).smul_mem ((1 : Rᵐᵒᵖ), (0 : R'ᵐᵒᵖ)) hrs
      have h2 : ((0 : Rᵐᵒᵖ), s) ∈ f k := by
        simpa using (f k).smul_mem ((0 : Rᵐᵒᵖ), (1 : R'ᵐᵒᵖ)) hrs
      have hEq1 : toR (f n₁) = toR (f k) := hn₁ k (le_trans (le_max_left _ _) hk)
      have hEq2 : toR' (f n₂) = toR' (f k) := hn₂ k (le_trans (le_max_right _ _) hk)
      have hr_in : (r, (0 : R'ᵐᵒᵖ)) ∈ f (max n₁ n₂) := by
        have : r ∈ toR (f n₁) := by rw [hEq1]; exact h1
        exact f.monotone (le_max_left n₁ n₂) this
      have hs_in : ((0 : Rᵐᵒᵖ), s) ∈ f (max n₁ n₂) := by
        have : s ∈ toR' (f n₂) := by rw [hEq2]; exact h2
        exact f.monotone (le_max_right n₁ n₂) this
      have hpair : (r, s) = (r, (0 : R'ᵐᵒᵖ)) + ((0 : Rᵐᵒᵖ), s) := by ext <;> simp
      rw [hpair]
      exact (f (max n₁ n₂)).add_mem hr_in hs_in
    rw [← monotone_stabilizes_iff_noetherian]
    intro f
    let mapP0 : TriMat R M R' →ₛₗ[π] (Rᵐᵒᵖ × R'ᵐᵒᵖ) :=
      { toFun := fun x => (MulOpposite.op x.r, MulOpposite.op x.s)
        map_add' := fun _ _ => by ext <;> simp
        map_smul' := fun a x => by
          ext
          · change MulOpposite.op (x.r * (MulOpposite.unop a).r) =
              MulOpposite.op (MulOpposite.unop a).r * MulOpposite.op x.r
            rw [MulOpposite.op_mul]
          · change MulOpposite.op (x.s * (MulOpposite.unop a).s) =
              MulOpposite.op (MulOpposite.unop a).s * MulOpposite.op x.s
            rw [MulOpposite.op_mul] }
    let mapP : (TriMat R M R' ⧸ J_M) →ₛₗ[π] (Rᵐᵒᵖ × R'ᵐᵒᵖ) :=
      J_M.liftQ mapP0 (fun x ⟨hr, hs⟩ => by
        rw [LinearMap.mem_ker]
        exact Prod.ext (by simp [mapP0, hr]) (by simp [mapP0, hs]))
    have hmapP_inj : Function.Injective mapP := by
      intro z₁ z₂ h
      obtain ⟨x₁, rfl⟩ := J_M.mkQ_surjective z₁
      obtain ⟨x₂, rfl⟩ := J_M.mkQ_surjective z₂
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hp : (MulOpposite.op x₁.r, MulOpposite.op x₁.s) =
          (MulOpposite.op x₂.r, MulOpposite.op x₂.s) := h
      exact ⟨sub_eq_zero.mpr (MulOpposite.op_injective (congr_arg Prod.fst hp)),
        sub_eq_zero.mpr (MulOpposite.op_injective (congr_arg Prod.snd hp))⟩
    have : RingHomSurjective π := ⟨hπ_surj⟩
    let toProd : Submodule (TriMat R M R')ᵐᵒᵖ (TriMat R M R' ⧸ J_M) → Ideal (Rᵐᵒᵖ × R'ᵐᵒᵖ) :=
      fun N => Submodule.map mapP N
    have hmono : Monotone (toProd ∘ f) := fun a b hab => Submodule.map_mono (f.monotone hab)
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hprod_noeth ⟨toProd ∘ f, hmono⟩
    refine ⟨n, fun k hk => le_antisymm (f.monotone hk) ?_⟩
    intro z hz
    have hEq : toProd (f n) = toProd (f k) := hn k hk
    have hz_in : mapP z ∈ toProd (f n) := by rw [hEq]; exact ⟨z, hz, rfl⟩
    rcases hz_in with ⟨w, hw, hwz⟩
    rw [← hmapP_inj hwz]
    exact hw
  exact (isNoetherian_iff_submodule_quotient J_M).mpr ⟨hJM_noeth, hQ_noeth⟩

theorem jacobson_iInf_ne_bot {I : Ideal R} {K : Ideal R'}
    (hI : I ≤ Ring.jacobson R) (hK : K ≤ Ring.jacobson R')
    (hI2 : I.IsTwoSided) (hK2 : K.IsTwoSided)
    (m : M) (hm0 : m ≠ 0) (hm : ∀ n : ℕ, m ∈ (I ^ n) • (⊤ : Submodule R M)) :
    (⨅ n : ℕ, Ring.jacobson (TriMat R M R') ^ n) ≠ 0 := by
  let J₀ : Ideal (TriMat R M R') :=
    { carrier := { x | x.r ∈ I ∧ x.s ∈ K }
      zero_mem' := ⟨I.zero_mem, K.zero_mem⟩
      , add_mem' := fun ⟨hr₁, hs₁⟩ ⟨hr₂, hs₂⟩ => ⟨I.add_mem hr₁ hr₂, K.add_mem hs₁ hs₂⟩
      smul_mem' := fun a x ⟨hr, hs⟩ => ⟨I.mul_mem_left a.r hr, K.mul_mem_left a.s hs⟩ }
  have hJ₀_two : J₀.IsTwoSided :=
    ⟨fun b ⟨hr, hs⟩ => ⟨hI2.mul_mem_of_left b.r hr, hK2.mul_mem_of_left b.s hs⟩⟩
  have hJ₀_le : J₀ ≤ Ring.jacobson (TriMat R M R') := by
    intro x ⟨hxr, hxs⟩
    rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
    intro y
    have hrJ : x.r ∈ Ideal.jacobson (⊥ : Ideal R) := by rw [Ideal.jacobson_bot]; exact hI hxr
    have hsJ : x.s ∈ Ideal.jacobson (⊥ : Ideal R') := by rw [Ideal.jacobson_bot]; exact hK hxs
    obtain ⟨a, ha⟩ := Ideal.mem_jacobson_iff.mp hrJ y.r
    obtain ⟨c, hc⟩ := Ideal.mem_jacobson_iff.mp hsJ y.s
    rw [Submodule.mem_bot, sub_eq_zero] at ha hc
    have ha1 : a * (y.r * x.r + 1) = 1 := by rw [mul_add, mul_one, ← mul_assoc]; exact ha
    have hc1 : c * (y.s * x.s + 1) = 1 := by rw [mul_add, mul_one, ← mul_assoc]; exact hc
    let β : M := y.r • x.m + MulOpposite.op x.s • y.m
    let u : TriMat R M R' := ⟨a, -(MulOpposite.op c • (a • β)), c⟩
    refine ⟨u, ?_⟩
    rw [Submodule.mem_bot, sub_eq_zero]
    have hmul : u * (y * x + 1) = 1 := by
      apply TriMat.ext
      · exact ha1
      · simp only [u, mul_m, add_m, one_m, add_zero, add_s, one_s, mul_s, β]
        rw [smul_neg, ← mul_smul, ← MulOpposite.op_mul, hc1, MulOpposite.op_one, one_smul, add_neg_cancel]
      · exact hc1
    rw [mul_add, mul_one, ← mul_assoc] at hmul
    exact hmul
  have hmem_pow : ∀ (n : ℕ) (x : M), x ∈ (I ^ n) • (⊤ : Submodule R M) →
      (⟨0, x, 0⟩ : TriMat R M R') ∈ J₀ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [Submodule.pow_one]
      exact ⟨I.zero_mem, K.zero_mem⟩
    | succ n ih =>
      intro x hx
      rw [ideal_pow_succ_eq_mul_pow I n, Submodule.mul_smul] at hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro i hi y hy
        have hiy : (⟨0, i • y, 0⟩ : TriMat R M R') =
            (⟨i, 0, 0⟩ : TriMat R M R') * (⟨0, y, 0⟩ : TriMat R M R') := by
          apply TriMat.ext <;> simp
        rw [hiy, ideal_pow_succ_eq_mul_pow J₀ (n + 1)]
        exact Ideal.mul_mem_mul ⟨hi, K.zero_mem⟩ (ih y hy)
      · intro x₁ x₂ hx₁ hx₂
        have hadd : (⟨0, x₁ + x₂, 0⟩ : TriMat R M R') =
            (⟨0, x₁, 0⟩ : TriMat R M R') + (⟨0, x₂, 0⟩ : TriMat R M R') := by
          apply TriMat.ext <;> simp
        rw [hadd]
        exact Ideal.add_mem _ hx₁ hx₂
  intro hbot
  have h0_mem : (⟨0, m, 0⟩ : TriMat R M R') ∈ ⨅ n : ℕ, Ring.jacobson (TriMat R M R') ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    have h1 : (⟨0, m, 0⟩ : TriMat R M R') ∈ J₀ ^ (n + 1) := hmem_pow n m (hm n)
    have h2 : J₀ ^ (n + 1) ≤ J₀ ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
    have h3 : J₀ ^ n ≤ Ring.jacobson (TriMat R M R') ^ n := by
      clear h1 h2
      induction n with
      | zero => rw [Submodule.pow_zero, Submodule.pow_zero]
      | succ n ihn =>
        rw [Submodule.pow_succ, Submodule.pow_succ]
        exact Ideal.mul_mono ihn hJ₀_le
    exact h3 (h2 h1)
  rw [hbot, Ideal.zero_eq_bot, Submodule.mem_bot] at h0_mem
  exact hm0 (congr_arg TriMat.m h0_mem)

end RingStruct

end TriMat

end BimodTensorAndTriMat

end

end JacobsonRefute.Alg
