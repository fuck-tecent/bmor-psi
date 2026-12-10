import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Defs
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Bridge
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.EF

/-!
L-joshi-abc-alpoge-sharp-mordell-disc-height-infimum 主文件。
题面定义见 Defs（DLSpec，逐字搬运）。块 B、C 在本文件；块 D 在 Bridge；块 E、F 在 EF。
-/

noncomputable section

theorem dlMapNeZero {F G M : Type*} [GroupWithZero G] [MulZeroOneClass M] [Nontrivial M]
    [FunLike F G M] [MonoidWithZeroHomClass F G M] (f : F) {a : G} : f a ≠ 0 ↔ a ≠ 0 :=
  map_ne_zero f

namespace DLSpec

open AlgebraicGeometry CategoryTheory

/-! ## 块 B 的辅助引理（DLB） -/

namespace BlockB

open Polynomial IntermediateField NumberField

section Alg
variable {F K : Type} [Field F] [Field K] [Algebra F K]




theorem transc_of_not_mem (R : Subalgebra F K) (hval : ∀ z : K, z ∈ R ∨ z⁻¹ ∈ R)
    {u : K} (hu : u ∉ R) : Transcendental F u := by
  intro halg
  have hw : u⁻¹ ∈ R := (hval u).resolve_left hu
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (zero_mem R)
  obtain ⟨p, hp0, hpu⟩ := halg
  -- reverse polynomial vanishes at u⁻¹
  have hinv : Invertible u := invertibleOfNonzero hu0
  have hrev : aeval u⁻¹ p.reverse = 0 := by
    have := (eval₂_reverse_eq_zero_iff (algebraMap F K) u p).mpr (by rwa [aeval_def] at hpu)
    rwa [aeval_def, ← invOf_eq_inv]
  -- p.reverse = C c0 + X * q, c0 = leading coeff ≠ 0
  set r := p.reverse
  have hc0 : r.coeff 0 ≠ 0 := by
    rw [coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hp0
  obtain ⟨q, hq⟩ : X ∣ r - C (r.coeff 0) := by
    rw [X_dvd_iff]; simp
  have hr : r = C (r.coeff 0) + X * q := by rw [← hq]; ring
  rw [hr, map_add, aeval_C, map_mul, aeval_X] at hrev
  have hqm : aeval u⁻¹ q ∈ R := by
    have := aeval_subalgebra_coe q R ⟨u⁻¹, hw⟩
    rw [← this]; exact (aeval (⟨u⁻¹, hw⟩ : R) q).2
  have hc : algebraMap F K (r.coeff 0) ≠ 0 := by simpa using hc0
  have hkey : u = -(algebraMap F K (r.coeff 0))⁻¹ * aeval u⁻¹ q := by
    have h1 : aeval u⁻¹ q = -(algebraMap F K (r.coeff 0)) * u := by
      have : u * (algebraMap F K (r.coeff 0) + u⁻¹ * aeval u⁻¹ q) = 0 := by rw [hrev, mul_zero]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul] at this
      linear_combination this
    rw [h1]; field_simp
  apply hu
  rw [hkey, ← map_inv₀]
  exact mul_mem (neg_mem (Subalgebra.algebraMap_mem _ _)) hqm

theorem mobius (R : Subalgebra F K) (hval : ∀ z : K, z ∈ R ∨ z⁻¹ ∈ R)
    {u₀ u : K} (h₀ : F⟮u₀⟯ = ⊤) (h : F⟮u⟯ = ⊤) (hu₀ : u₀ ∉ R) (hu : u ∉ R) :
    ∃ a b : F, a ≠ 0 ∧ u = algebraMap F K a * u₀ + algebraMap F K b := by
  have ht := transc_of_not_mem R hval hu₀
  let e := RatFunc.algEquivOfTranscendental u₀ ht
  let φ : RatFunc F →ₐ[F] K := (F⟮u₀⟯).val.comp e.toAlgHom
  have hφ : ∀ s, φ s = aeval u₀ s.num / aeval u₀ s.denom := fun s =>
    RatFunc.algEquivOfTranscendental_apply u₀ ht s
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hsurj : ∀ z : K, ∃ s, φ s = z := by
    intro z
    have hz : z ∈ F⟮u₀⟯ := h₀ ▸ IntermediateField.mem_top
    exact ⟨e.symm ⟨z, hz⟩, by simp [φ]⟩
  obtain ⟨r, hr⟩ := hsurj u
  have hrtop : F⟮r⟯ = ⊤ := by
    have hmap : (F⟮r⟯).map φ = ⊤ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton, hr, h]
    rw [eq_top_iff]
    intro s _
    have : φ s ∈ (F⟮r⟯).map φ := hmap ▸ IntermediateField.mem_top
    obtain ⟨t, ht', hts⟩ := this
    rwa [← hinj hts]
  have hfin : Module.finrank F⟮r⟯ (RatFunc F) = 1 := by
    rw [hrtop]; exact IntermediateField.finrank_top
  rw [RatFunc.finrank_eq_max_natDegree] at hfin
  have hn : r.num.natDegree ≤ 1 := hfin ▸ le_max_left _ _
  have hd : r.denom.natDegree ≤ 1 := hfin ▸ le_max_right _ _
  have hconst : ∀ c : F, u ≠ algebraMap F K c := fun c hc =>
    hu (hc ▸ Subalgebra.algebraMap_mem _ _)
  have hnum := eq_X_add_C_of_natDegree_le_one hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hd0 | hd1
  · have hden : r.denom = 1 := (Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp hd0
    rw [← hr, hφ, hden, hnum] at hu hconst ⊢
    refine ⟨r.num.coeff 1, r.num.coeff 0, ?_, by simp⟩
    intro ha
    apply hconst (r.num.coeff 0)
    simp [ha]
  · exfalso
    have hden := Polynomial.Monic.eq_X_add_C (RatFunc.monic_denom r) hd1
    set c := r.denom.coeff 0
    have hne : u₀ + algebraMap F K c ∉ R := by
      intro hm
      apply hu₀
      have := sub_mem hm (Subalgebra.algebraMap_mem R c)
      simpa using this
    have hinv := (hval _).resolve_left hne
    have hne0 : u₀ + algebraMap F K c ≠ 0 := by
      intro h0; apply hne; rw [h0]; exact zero_mem R
    apply hu
    rw [← hr, hφ, hden, hnum]
    simp only [map_add, map_mul, aeval_C, aeval_X]
    have : (algebraMap F K (r.num.coeff 1) * u₀ + algebraMap F K (r.num.coeff 0)) /
        (u₀ + algebraMap F K c) = algebraMap F K (r.num.coeff 1) +
        (algebraMap F K (r.num.coeff 0) - algebraMap F K (r.num.coeff 1) * algebraMap F K c) *
          (u₀ + algebraMap F K c)⁻¹ := by
      field_simp; ring
    rw [this]
    exact add_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (sub_mem (Subalgebra.algebraMap_mem _ _)
        (mul_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.algebraMap_mem _ _))) hinv)


end Alg

section Ht



/-- Cauchy bound for a root of a monic polynomial, for any absolute value. -/
theorem cauchy_bound {E : Type} [Field E] (v : AbsoluteValue E ℝ) {p : E[X]} (hm : p.Monic)
    {x : E} (hx : p.eval x = 0) :
    v x ≤ max 1 (∑ k ∈ Finset.range p.natDegree, v (p.coeff k)) := by
  by_contra hcon
  rw [not_le, max_lt_iff] at hcon
  obtain ⟨h1, h2⟩ := hcon
  set m := p.natDegree with hmdef
  have hm0 : m ≠ 0 := by
    intro h0
    have : p = 1 := hm.natDegree_eq_zero.mp h0
    rw [this, eval_one] at hx; exact one_ne_zero hx
  rw [eval_eq_sum_range, Finset.sum_range_succ, ← hmdef, hm.coeff_natDegree, one_mul] at hx
  have hxm : x ^ m = -∑ k ∈ Finset.range m, p.coeff k * x ^ k := by linear_combination hx
  have hle : v x ^ m ≤ (∑ k ∈ Finset.range m, v (p.coeff k)) * v x ^ (m - 1) := by
    rw [← map_pow, hxm, AbsoluteValue.map_neg]
    refine (AbsoluteValue.sum_le v _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [map_mul, map_pow]
    have hk' : k ≤ m - 1 := by have := Finset.mem_range.mp hk; omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le hk') (v.nonneg _)
  have hpos : 0 < v x ^ (m - 1) := pow_pos (lt_trans one_pos h1) _
  have : v x ^ m = v x * v x ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this] at hle
  have := lt_of_le_of_lt hle (mul_lt_mul_of_pos_right h2 hpos)
  exact lt_irrefl _ this

theorem finprod_le_one_of {α : Type*} (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (h1 : ∀ a, f a ≤ 1) :
    ∏ᶠ a, f a ≤ 1 := by
  by_cases hfin : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hfin.toFinset) (by simp)]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hfin]

theorem root_integral {F E : Type} [Field F] [Field E] [NumberField E] [Algebra F E]
    {g : F[X]} (hm : g.Monic) (hc : ∀ k, IsIntegral ℤ (g.coeff k)) {x : E}
    (hx : aeval x g = 0) : IsIntegral ℤ x := by
  have hlift : g.map (algebraMap F E) ∈ lifts (algebraMap (𝓞 E) E) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_map]
    have : IsIntegral ℤ (algebraMap F E (g.coeff k)) := (hc k).algebraMap
    exact ⟨⟨_, this⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hlift (hm.map _)
  have : IsIntegral (𝓞 E) x := ⟨q, hqm, by
    rw [eval₂_eq_eval_map, hq, Polynomial.eval_map, ← aeval_def, hx]⟩
  exact isIntegral_trans x this

theorem finitePlace_le_one {E : Type} [Field E] [NumberField E] (w : FinitePlace E) {x : E}
    (hx : IsIntegral ℤ x) : w x ≤ 1 := by
  have : x = algebraMap (𝓞 E) E ⟨x, hx⟩ := rfl
  rw [this, ← FinitePlace.norm_embedding_eq w]
  exact FinitePlace.norm_le_one (K := E) (FinitePlace.maximalIdeal w) _

theorem height_bound {F : Type} [Field F] [NumberField F] (f₀ : F[X]) (hm : f₀.Monic) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (n : ℕ)
      (β : Fin n → E), (∀ i, aeval (β i) f₀ = 0) →
      Height.logHeight (fun p : Fin n × Fin n => β p.1 - β p.2) ≤ Module.finrank ℚ E * H := by
  classical
  obtain ⟨d, hd0, hd⟩ := exists_integral_multiples ℤ ℚ (L := F)
    (Finset.image f₀.coeff (Finset.range (f₀.natDegree + 1)))
  set m := f₀.natDegree with hmdef
  set g := f₀.scaleRoots (d : F) with hgdef
  have hgm : g.Monic := (monic_scaleRoots_iff _).mpr hm
  have hgc : ∀ k, IsIntegral ℤ (g.coeff k) := by
    intro k
    rw [hgdef, coeff_scaleRoots]
    rcases lt_trichotomy k m with hk | hk | hk
    · have h1 : IsIntegral ℤ ((d : F) * f₀.coeff k) := by
        have := hd (f₀.coeff k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
        rwa [zsmul_eq_mul] at this
      obtain ⟨j, hj⟩ : ∃ j, m - k = j + 1 := ⟨m - k - 1, by omega⟩
      have : f₀.coeff k * (d : F) ^ (m - k) = ((d : F) * f₀.coeff k) * (d : F) ^ j := by
        rw [hj, pow_succ]; ring
      rw [← hmdef, this]
      have hdI : IsIntegral ℤ (d : F) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := F) (x := d))
      exact h1.mul (hdI.pow j)
    · subst hk; rw [← hmdef, Nat.sub_self, pow_zero, mul_one, hm.coeff_natDegree]
      exact isIntegral_one
    · rw [coeff_eq_zero_of_natDegree_lt hk, zero_mul]; exact isIntegral_zero
  set M : ℝ := ∑ v : InfinitePlace F, ∑ k ∈ Finset.range g.natDegree, v (g.coeff k) with hM
  set B : ℝ := 2 * max 1 M with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [le_max_left 1 M]
  refine ⟨Real.log B, Real.log_nonneg hB1, ?_⟩
  intro E _ _ _ n β hβ
  set dE : E := algebraMap F E (d : F) with hdE
  have hdE0 : dE ≠ 0 := by
    rw [hdE, dlMapNeZero]; exact_mod_cast hd0
  set γ : Fin n → E := fun i => dE * β i with hγ
  have hγr : ∀ i, aeval (γ i) g = 0 := fun i => scaleRoots_aeval_eq_zero (hβ i)
  have hγi : ∀ i, IsIntegral ℤ (γ i) := fun i => root_integral hgm hgc (hγr i)
  -- archimedean bound on each γ i
  have hγw : ∀ (w : InfinitePlace E) i, w (γ i) ≤ max 1 M := by
    intro w i
    have hev : (g.map (algebraMap F E)).eval (γ i) = 0 := by
      rw [Polynomial.eval_map, ← aeval_def, hγr i]
    refine (cauchy_bound w.1 (hgm.map _) hev).trans (max_le_max le_rfl ?_)
    rw [hgm.natDegree_map]
    have : ∑ k ∈ Finset.range g.natDegree, w.1 ((g.map (algebraMap F E)).coeff k) =
        ∑ k ∈ Finset.range g.natDegree, (w.comap (algebraMap F E)) (g.coeff k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coeff_map, InfinitePlace.comap_apply]; rfl
    rw [this, hM]
    exact Finset.single_le_sum (f := fun v : InfinitePlace F =>
      ∑ k ∈ Finset.range g.natDegree, v (g.coeff k))
      (fun v _ => Finset.sum_nonneg fun k _ => by positivity) (Finset.mem_univ _)
  set x : Fin n × Fin n → E := fun p => β p.1 - β p.2 with hx
  set y : Fin n × Fin n → E := fun p => γ p.1 - γ p.2 with hy
  have hxy : y = dE • x := by
    funext p; simp [hy, hx, hγ, mul_sub]
  rw [← Height.logHeight_smul_eq_logHeight x hdE0, ← hxy]
  by_cases hy0 : y = 0
  · rw [hy0, Height.logHeight_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hB1)
  obtain ⟨p0, hp0⟩ : ∃ p, y p ≠ 0 := by
    by_contra hc; push Not at hc; exact hy0 (funext hc)
  have : Nonempty (Fin n × Fin n) := ⟨p0⟩
  have hs0 : ∀ φ : Fin n × Fin n → ℝ, (∀ p, 0 ≤ φ p) → 0 ≤ ⨆ i, φ i :=
    fun φ h => le_ciSup_of_le (Set.finite_range φ).bddAbove p0 (h p0)
  have hfin : ∏ᶠ v : FinitePlace E, ⨆ i, v (y i) ≤ 1 := by
    apply finprod_le_one_of
    · intro v; exact hs0 _ (fun _ => apply_nonneg _ _)
    · intro v; apply ciSup_le; intro p
      exact finitePlace_le_one v ((hγi p.1).sub (hγi p.2))
  have hfin0 : 0 ≤ ∏ᶠ v : FinitePlace E, ⨆ i, v (y i) :=
    finprod_nonneg fun v => hs0 _ (fun _ => apply_nonneg _ _)
  have harch : ∏ v : InfinitePlace E, (⨆ i, v (y i)) ^ v.mult ≤ B ^ Module.finrank ℚ E := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg
      (hs0 _ (fun _ => apply_nonneg _ _)) _) fun v _ => ?_
    refine pow_le_pow_left₀ (hs0 _ (fun _ => apply_nonneg _ _))
      ?_ _
    apply ciSup_le; intro p
    calc v (y p) ≤ v (γ p.1) + v (γ p.2) := by
          simp only [hy]; exact (AbsoluteValue.sub_le_add v.1 _ _)
      _ ≤ B := by rw [hB]; linarith [hγw v p.1, hγw v p.2]
  have hmul : Height.mulHeight y ≤ B ^ Module.finrank ℚ E := by
    rw [NumberField.mulHeight_eq hy0]
    calc _ ≤ B ^ Module.finrank ℚ E * 1 :=
          mul_le_mul harch hfin hfin0 (pow_nonneg (by linarith) _)
      _ = _ := mul_one _
  rw [Height.logHeight_eq_log_mulHeight]
  calc Real.log (Height.mulHeight y) ≤ Real.log (B ^ Module.finrank ℚ E) :=
        Real.log_le_log (Height.mulHeight_pos y) hmul
    _ = _ := by rw [Real.log_pow]


end Ht

section Geo
/-- Copied from MarkedReduction (GoodReduction.lean on main, by jixinwang99). -/
theorem valuation_at_etale_chart {A B : Type} [CommRing A] [IsPrincipalIdealRing A]
    [IsNoetherianRing A] [CommRing B] [IsDomain B] (g : A →+* B) (hg : g.Etale)
    (q : Ideal B) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  letI : Algebra A B := g.toAlgebra
  haveI : Algebra.Etale A B := RingHom.etale_algebraMap.mp hg
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let p := q.comap (algebraMap A B)
  haveI : q.LiesOver p := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver p q
  have h := ((Algebra.isUnramifiedAt_iff_map_eq A p q).mp inferInstance).2
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (Localization.AtPrime q)).out 5 2).mp
  rw [← h]
  exact Submodule.IsPrincipal.map_ringHom (algebraMap A (Localization.AtPrime q))
    (inferInstance : Submodule.IsPrincipal p)

theorem valuation_at_smooth_curve_chart {K B : Type} [Field K] [CommRing B] [IsDomain B]
    [Algebra K B] [Algebra.IsStandardSmoothOfRelativeDimension 1 K B]
    (q : Ideal B) [q.IsPrime] : ValuationRing (Localization.AtPrime q) := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  haveI : IsPrincipalIdealRing (MvPolynomial (Fin 1) K) :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K B
  exact valuation_at_etale_chart g.toRingHom hg q

theorem curve_stalk_valuation {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] (x : X) :
    ValuationRing (X.presheaf.stalk x) := by
  obtain ⟨U, hU, V, hV, hx, hVU, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  have htop : U = ⊤ := by
    apply top_unique
    intro y _
    have : y = f x := Subsingleton.elim _ _
    exact this ▸ hVU hx
  subst U
  let eK := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
  letI : Field Γ(Spec (.of K), ⊤) := (eK.isField (Field.toIsField K)).toField
  letI : Nonempty V := ⟨⟨x, hx⟩⟩
  letI := (f.appLE ⊤ V hVU).hom.toAlgebra
  have hstd : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(X, V) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).mp hs
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  have hval := valuation_at_smooth_curve_chart (K := Γ(Spec (.of K), ⊤)) q
  letI := ((X.presheaf.germ V x hx).hom).toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) q := hV.isLocalization_stalk ⟨x,hx⟩
  let e := IsLocalization.algEquiv q.primeCompl (X.presheaf.stalk x) (Localization.AtPrime q)
  apply ValuationRing.iff_dvd_total.mpr
  refine ⟨fun a b => ?_⟩
  exact ((ValuationRing.iff_dvd_total.mp hval).total (e a) (e b)).imp
    (map_dvd_iff e).mp (map_dvd_iff e).mp


end Geo

end BlockB

/-! ## 通用部分（已证） -/

theorem isGLB_of {S : Set ℝ} (hne : S.Nonempty) (hb : BddBelow S) : IsGLB S (sInf S) :=
  isGLB_csInf hne hb

section Blocks

variable (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hs : AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) (hp : AlgebraicGeometry.IsProper hom)
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X)
    (hcl : ∀ y ∈ Δ, IsClosed {y}) (hoff : x.1 (IsLocalRing.closedPoint F) ∉ Δ)

/-- 块 A1（已证）：(i) 对 h 向上封闭。 -/
theorem partI_mono {h h' : ℝ} (hh : h ≤ h') (H : PartI F X hom hi x Δ h) :
    PartI F X hom hi x Δ h' := by
  intro E _ _ _ u f n α hP hf
  refine (H E u f n α hP hf).trans ?_
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

theorem DH_mono {g : ℕ} {U : Subalgebra F (LaurentSeries F)} (I : Ideal U) {r r' : ℝ}
    (hr : r ≤ r') (H : DH g I r) : DH g I r' := by
  obtain ⟨E, i1, i2, i3, χ, μ, ν, h1, h2, h3, h4, h5, h6⟩ := H
  exact ⟨E, i1, i2, i3, χ, μ, ν, h1, h2, h3, h4, h5,
    h6.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))⟩

/-- 块 A2（已证）：(ii) 对 h 向上封闭。 -/
theorem partII_mono {h h' : ℝ} (hh : h ≤ h') (H : PartII F X hom hi x Δ h) :
    PartII F X hom hi x Δ h' := by
  intro j I hg hj hI
  exact DH_mono F I (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)) (H j I hg hj hI)

/-- 块 A3（已证）：亏格 0 时 (ii) 空真。 -/
theorem partII_of_gn_zero (h0 : gn F X hom hi = 0) (h : ℝ) : PartII F X hom hi x Δ h := by
  intro j I hg
  exact absurd hg (by simp [h0])

/-! ## 待做块 -/

include hs hp in
/-- 块 B：(i) 对足够大的 h 成立（u 全是 a·u₀+b，根差高度一致有界）。 -/
theorem partI_eventually : ∃ H : ℝ, ∀ h, H ≤ h → PartI F X hom hi x Δ h := by
  letI hI : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI hA : Algebra F X.functionField := A F X hom
  have hs' := hs
  set y₀ := x.1 (IsLocalRing.closedPoint F) with hy₀
  have : Nonempty (⊤ : X.Opens) := ⟨⟨y₀, trivial⟩⟩
  have hF : ∀ c : F, algebraMap F X.functionField c ∈ LR y₀ := by
    intro c
    have e := X.presheaf.germ_stalkSpecializes (U := ⊤) (show y₀ ∈ (⊤ : X.Opens) from trivial)
      ((genericPoint_spec X).specializes (show y₀ ∈ (⊤ : Set X) from trivial))
    exact ⟨_, (congrArg (fun φ => φ.hom ((CategoryTheory.CategoryStruct.comp
      (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of F)).inv hom.appTop).hom c)) e).trans rfl⟩
  have hv : ValuationRing (X.presheaf.stalk y₀) := BlockB.curve_stalk_valuation hom y₀
  let R : Subalgebra F X.functionField :=
    { (LR y₀) with algebraMap_mem' := hF }
  have hval : ∀ z, z ∈ R ∨ z⁻¹ ∈ R := by
    intro z
    rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk y₀) z with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩
  by_cases hex : ∃ u₀ f₀, Poly F X hom inferInstance inferInstance x Δ u₀ f₀
  · obtain ⟨u₀, f₀, hP₀⟩ := hex
    obtain ⟨H, -, hH⟩ := BlockB.height_bound f₀ hP₀.2.2.1
    refine ⟨H, fun h hh => ?_⟩
    intro E _ _ _ u f n α hP hf
    obtain ⟨a, b, ha, hu⟩ := BlockB.mobius R hval hP₀.1 hP.1 hP₀.2.1 hP.2.1
    set q : Polynomial F := Polynomial.C a⁻¹ * (Polynomial.X - Polynomial.C b) with hqdef
    have hdvd : f ∣ f₀.comp q := by
      rw [hP.2.2.2]
      have hq : Polynomial.aeval u q = u₀ := by
        rw [hqdef, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
          hu, add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      rw [Polynomial.aeval_comp, hq]
      exact (hP₀.2.2.2 f₀).mp dvd_rfl
    set aE := algebraMap F E a with haEdef
    set β : Fin n → E := fun i => aE⁻¹ * (α i - algebraMap F E b) with hβdef
    have hβ : ∀ i, Polynomial.aeval (β i) f₀ = 0 := by
      intro i
      obtain ⟨r, hr⟩ := hdvd
      have h1 : Polynomial.aeval (α i) f = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hf, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have h2 : Polynomial.aeval (α i) (f₀.comp q) = 0 := by rw [hr, map_mul, h1, zero_mul]
      rw [Polynomial.aeval_comp] at h2
      have h3 : Polynomial.aeval (α i) q = β i := by
        rw [hqdef, map_mul, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C,
          map_inv₀]
      rwa [h3] at h2
    have hb := hH E n β hβ
    have haE : aE ≠ 0 := by rw [haEdef]; exact (dlMapNeZero _).mpr ha
    have hxy : (fun p : Fin n × Fin n => α p.1 - α p.2) =
        aE • (fun p : Fin n × Fin n => β p.1 - β p.2) := by
      funext p
      simp only [hβdef, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hxy, Height.logHeight_smul_eq_logHeight _ haE]
    exact hb.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  · refine ⟨0, fun h _ => ?_⟩
    intro E _ _ _ u f n α hP
    exact absurd ⟨u, f, hP⟩ hex

/-- 块 C：只要 (i) 有一个见证（u, f），S 里的 h 都 ≥ 0。 -/
theorem partI_lower
    (hu : letI _ : AlgebraicGeometry.IsIntegral X :=
            AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
          letI _ : Algebra F X.functionField := A F X hom
          ∃ u f, Poly F X hom inferInstance inferInstance x Δ u f)
    (h : ℝ) (H : PartI F X hom hi x Δ h) : 0 ≤ h := by
  obtain ⟨u, f, hP⟩ := hu
  let L := Polynomial.SplittingField f
  have : NumberField L := NumberField.of_module_finite F L
  have hs := Polynomial.SplittingField.splits f
  have hm : (f.map (algebraMap F L)).Monic := hP.2.2.1.map _
  let l := (f.map (algebraMap F L)).roots.toList
  let α : Fin l.length → L := fun i => l.get i
  have hprod : f.map (algebraMap F L) =
      ∏ i : Fin l.length, ((Polynomial.X : Polynomial L) - Polynomial.C (α i)) := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hm]
    show _ = ∏ i : Fin l.length, ((Polynomial.X : Polynomial L) - Polynomial.C l[i.1])
    rw [Fin.prod_univ_fun_getElem l (fun r => (Polynomial.X : Polynomial L) - Polynomial.C r)]
    conv_lhs => rw [← Multiset.coe_toList (f.map (algebraMap F L)).roots]
    rw [Multiset.map_coe, Multiset.prod_coe]
  have H1 := H L u f l.length α hP hprod
  have H0 := Height.logHeight_nonneg (fun p : Fin l.length × Fin l.length => α p.1 - α p.2)
  have hpos : (0 : ℝ) < Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  by_contra hneg
  rw [not_le] at hneg
  have := mul_neg_of_pos_of_neg hpos hneg
  linarith


/-! ## 总装 -/

include hs hp hcl hoff in
theorem nonempty : {h | DL F X hom hi x Δ h}.Nonempty := by
  obtain ⟨H1, hH1⟩ := partI_eventually F X hom hs hp hi x Δ
  by_cases h0 : gn F X hom hi = 0
  · exact ⟨H1, hH1 H1 le_rfl, partII_of_gn_zero F X hom hi x Δ h0 H1⟩
  · obtain ⟨H2, hH2⟩ := partII_eventually' F X hom hs hp hi x Δ hcl hoff (Nat.pos_of_ne_zero h0)
    exact ⟨max H1 H2, hH1 _ (le_max_left _ _), hH2 _ (le_max_right _ _)⟩

include hs hp hcl hoff in
theorem bddBelow : BddBelow {h | DL F X hom hi x Δ h} := by
  by_cases h0 : gn F X hom hi = 0
  · refine ⟨0, fun h hh => ?_⟩
    exact partI_lower F X hom hi x Δ (exists_poly_of_gn_zero F X hom hs hp hi x Δ hcl hoff h0) h hh.1
  · obtain ⟨L, hL⟩ := partII_lower' F X hom hs hp hi x Δ hcl hoff (Nat.pos_of_ne_zero h0)
    exact ⟨L, fun h hh => hL h hh.2⟩

include hs hp hcl hoff in
theorem core : IsGLB {h | DL F X hom hi x Δ h} (sInf {h | DL F X hom hi x Δ h}) :=
  isGLB_of (nonempty F X hom hs hp hi x Δ hcl hoff) (bddBelow F X hom hs hp hi x Δ hcl hoff)

end Blocks

end DLSpec

end

theorem Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum : (let Sch := (AlgebraicGeometry.Scheme.{0});
let Pt := (fun (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) => {x : AlgebraicGeometry.Spec (CommRingCat.of F) ⟶ X // CategoryTheory.CategoryStruct.comp x hom = CategoryTheory.CategoryStruct.id _});
let Pw := (fun (F : Type) [Field F] [NumberField F] (Q : (X : Sch) → (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) → (AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) → (AlgebraicGeometry.IsProper hom) → (AlgebraicGeometry.GeometricallyIntegral hom) → (x : Pt F X hom) → (Δ : Finset X) → (∀ y ∈ Δ, IsClosed {y}) → (x.1 (IsLocalRing.closedPoint F) ∉ Δ) → Prop) => ∀ (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) (hs : AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) (hp : AlgebraicGeometry.IsProper hom) (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X) (hcl : ∀ y ∈ Δ, IsClosed {y}) (hoff : x.1 (IsLocalRing.closedPoint F) ∉ Δ), Q X hom hs hp hi x Δ hcl hoff);
let LR := (fun {X : Sch} [AlgebraicGeometry.IsIntegral X] (y : X) => (algebraMap (X.presheaf.stalk y) X.functionField).range);
let gn := (fun (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) (_ : AlgebraicGeometry.GeometricallyIntegral hom) => letI _ : AlgebraicGeometry.IsIntegral X := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom; letI _ : Algebra F X.functionField := (CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of F)).inv hom.appTop) (X.presheaf.germ ⊤ (genericPoint X) trivial)).hom.toAlgebra; Module.finrank F ↥(⨅ x : X, Submodule.span F {s | ∃ c ∈ LR x, ∃ u ∈ LR x, s = c • KaehlerDifferential.D F X.functionField u}));
let bd := (fun (F : Type) [Field F] [NumberField F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F)) (x : Pt F X hom) (Δ : Finset X) => {l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F) | ¬ ∃ (𝒳 Z : Sch) (t : 𝒳 ⟶ AlgebraicGeometry.Spec (CommRingCat.of (l.valuation F).valuationSubring)) (i : X ⟶ 𝒳) (z : Z ⟶ 𝒳), AlgebraicGeometry.Smooth t ∧ AlgebraicGeometry.IsProper t ∧ CategoryTheory.IsPullback i hom t (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (l.valuation F).valuationSubring.subtype)) ∧ AlgebraicGeometry.IsClosedImmersion z ∧ AlgebraicGeometry.Etale (CategoryTheory.CategoryStruct.comp z t) ∧ i ⁻¹' Set.range z = (insert (x.1 (IsLocalRing.closedPoint F)) Δ : Set X)});
let A := (fun (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    [hInt : AlgebraicGeometry.IsIntegral X] =>
  (CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (CommRingCat.of F)).inv hom.appTop)
      (X.presheaf.germ ⊤ (genericPoint X) trivial)).hom.toAlgebra);
let HR := (fun (F : Type) [Field F] [NumberField F] (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) (a b B : ℝ) =>
  a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(NumberField.discr F : ℝ)| + B);
let VA := (fun {X : Sch} [AlgebraicGeometry.IsIntegral X] (y : X) (f : X.functionField) =>
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y), algebraMap _ X.functionField a = f);
let Poly := (fun (F : Type) [Field F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (_ : AlgebraicGeometry.IsIntegral X) (_ : Algebra F X.functionField) (x : Pt F X hom) (Δ : Finset X)
    (u : X.functionField) (f : Polynomial F) =>
  IntermediateField.adjoin F {u} = ⊤ ∧ u ∉ LR (x.1 (IsLocalRing.closedPoint F)) ∧ f.Monic ∧
  ∀ p : Polynomial F, f ∣ p ↔ ∀ y ∈ Δ, VA y (Polynomial.aeval u p));
let IDD := (fun {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F (LaurentSeries F)} (g : ℕ) (χ : Fin n → A →ₐ[F] E) (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] LaurentSeries E) (μ : E) => μ ≠ 0 ∧ (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧ ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ (c : A →₀ E) (f : LaurentSeries E), f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ (∀ m, v (f.coeff m) ≤ 1) ∧ ∀ i, v (c.sum fun a e => e * χ i a) ≤ 1);
let J := (fun {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] LaurentSeries F) =>
  Algebra.adjoin F (j '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap F K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P}));
let DH := (fun {F : Type} [Field F] [NumberField F] (g : ℕ) {U : Subalgebra F (LaurentSeries F)}
      (I : Ideal U) (h : ℝ) =>
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (χ : Fin (Module.finrank F (U ⧸ I)) → U →ₐ[F] E)
    (μ : NumberField.InfinitePlace E → E) (ν : NumberField.FinitePlace E → E),
    Function.Injective χ ∧ (∀ i, ∀ f ∈ I, χ i f = 0) ∧
    (∀ v, ∃ ι : U →ₐ[F] LaurentSeries E, IDD g χ v.1 ι (μ v)) ∧
    (∀ v, ∃ ι : U →ₐ[F] LaurentSeries E, IDD g χ v.1 ι (ν v)) ∧
    {v : NumberField.FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : NumberField.InfinitePlace E, v.mult * Real.log (v (μ v)) +
      ∑ᶠ v : NumberField.FinitePlace E, Real.log (v (ν v))) ≤ Module.finrank F E * h);
let DL := (fun (F : Type) [Field F] [NumberField F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X) (h : ℝ) =>
    letI _ : AlgebraicGeometry.IsIntegral X := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom;
    letI _ : Algebra F X.functionField := A F X hom;
    (∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (u : X.functionField) (f : Polynomial F) (n : ℕ) (α : Fin n → E),
      Poly F X hom inferInstance inferInstance x Δ u f →
      f.map (algebraMap F E) = ∏ i : Fin n, ((Polynomial.X : Polynomial E) - Polynomial.C (α i)) →
        Height.logHeight (fun p : Fin n × Fin n => α p.1 - α p.2) ≤ Module.finrank ℚ E * h) ∧
    ∀ (j : X.functionField →ₐ[F] LaurentSeries F) (I : Ideal (J j)),
      0 < gn F X hom hi →
      ((∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ LR (x.1 (IsLocalRing.closedPoint F))) →
      (∀ f (a : J j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ Δ, VA y f)) →
      DH (gn F X hom hi) I (Module.finrank ℚ F * h));
let Con := (fun (F : Type) [Field F] [NumberField F] (X : Sch) (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (x : Pt F X hom) (Δ : Finset X) =>
    (∑ᶠ l ∈ bd F X hom x Δ, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(NumberField.discr F : ℝ)|) / Module.finrank ℚ F);
∀ (F : Type) [Field F] [NumberField F],
  Pw F (fun X hom _ _ hi x Δ _ _ => 2 < 2 * gn F X hom hi + (∑ y ∈ Δ, hom.residueDegree y) →
    IsGLB {h | DL F X hom hi x Δ h} (sInf {h | DL F X hom hi x Δ h}))) := by
  intro Sch Pt Pw LR gn bd A HR VA Poly IDD J DH DL Con F _ _ X hom hs hp hi x Δ hcl hoff _
  exact DLSpec.core F X hom hs hp hi x Δ hcl hoff
