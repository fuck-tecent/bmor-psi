import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Defs
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Bridge
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Exp
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Glue
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Geo
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.Mu

/-!
DL 块 E、F 的总装（DGL 负责）。签名与 scratch/DL/Spec.lean 的 partII_eventually / partII_lower 相同，
另外加了 hcl、hoff。

块 E 路线：对任意 j（满足展开条件）和 I：
  j₀ := DLExp.exists_good_expansion（FFHyp 来自 B4a_toFF，O = stalkVS x₀，有理性来自 DLBridge.isRat_pt）；
  J j₀ 满足 DLGeo.geo_facts 的 G4（k ∈ [2g, 4g] 都有元素）；Eisenstein 界来自 j₀；
  DLGlue.quot_fin_red（j₀ 的理想 I₀）+ DLGlue.DH_eventually 得 DH g I₀ (r) 对大 r 成立；
  再用 DLGlue.DH_transport 把 (j₀, I₀) 搬到 (j, I)。I₀ 需要自己构造（{a | 对应函数在 Δ 各点为零}，
  理想性用 J j₀ 的元素在 Δ 各点正则）。
块 F 路线：取 j = j₀、I = I₀，PartII h ⇒ DH g I₀ ([F:ℚ] h) ⇒ 得到 E、μ、ν 和各位的 IDD。
  用 DLMu.mu_bound（U = J j₀，p = 2g；前提来自 geo_facts 的 G1–G4，g ≥ 1）给出各位上 μ、ν 的上界，
  再用 DLGlue.sum_infinitePlace_comap / finsum_log_finitePlace 求和（F3）得到 h 的下界。
-/

namespace DLSpec

noncomputable section

variable (F : Type) [Field F] [NumberField F] (X : Sch)
    (hom : X ⟶ AlgebraicGeometry.Spec (CommRingCat.of F))
    (hs : AlgebraicGeometry.SmoothOfRelativeDimension 1 hom) (hp : AlgebraicGeometry.IsProper hom)
    (hi : AlgebraicGeometry.GeometricallyIntegral hom) (x : Pt F X hom) (Δ : Finset X)
    (hcl : ∀ y ∈ Δ, IsClosed {y}) (hoff : x.1 (IsLocalRing.closedPoint F) ∉ Δ)

include hs hp hcl hoff in
/-- J j 的元素在 Δ 各点正则（j 满足展开条件）。 -/
theorem J_sub_LR :
    letI _ : AlgebraicGeometry.IsIntegral X :=
      AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
    letI _ : Algebra F X.functionField := A F X hom
    ∀ (j : X.functionField →ₐ[F] LaurentSeries F),
      ((∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ LR (x.1 (IsLocalRing.closedPoint F))) →
      ∀ f : X.functionField, j f ∈ J j → ∀ y ∈ Δ, f ∈ LR y := by
  letI hInt : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI hAlg : Algebra F X.functionField := A F X hom
  intro j hj f hf y hy
  haveI := hs
  haveI := hp
  have hx0c := DLGlue.isClosed_section_point hom x.1 x.2
  rw [DLGlue.J_eq] at hf
  obtain ⟨f', hf', hjf⟩ := Subalgebra.mem_map.mp hf
  have hff : f' = f := RingHom.injective j.toRingHom hjf
  subst hff
  have hne : y ≠ x.1 (IsLocalRing.closedPoint F) := fun h => hoff (h ▸ hy)
  obtain ⟨z, hz, hz0⟩ := DLGlue.exists_mem_LR_not_mem hom _ y hx0c hne
  have hv : ValuationRing (X.presheaf.stalk y) := DLGlue.curve_stalk_valuation hom y
  let Ry : Subalgebra F X.functionField :=
    { (LR y) with algebraMap_mem' := fun c => DLBridge.alg_mem_stalk hom y hv c }
  have hS : DLGlue.Sset j ⊆ Ry := fun g hg =>
    hg (PluriRankB4a.stalkVS y hv) (fun a => DLBridge.alg_mem_stalk hom y hv a)
      ⟨z, hz, by have := (hj.2 z).not.mpr hz0; push Not at this; exact this⟩
  exact Algebra.adjoin_le hS hf'

/-- J j 的元素都来自 K。 -/
theorem J_pre {K : Type} [Field K] [Algebra F K] (j : K →ₐ[F] LaurentSeries F) (a : J j) :
    ∃ f : K, j f = a.1 := by
  have : a.1 ∈ (Algebra.adjoin F (DLGlue.Sset j)).map j := by rw [← DLGlue.J_eq]; exact a.2
  obtain ⟨f, -, hf⟩ := Subalgebra.mem_map.mp this
  exact ⟨f, hf⟩

include hs hp hcl hoff in
/-- 理想 I₀：在 Δ 各点为零的元素。 -/
theorem exists_I0 :
    letI _ : AlgebraicGeometry.IsIntegral X :=
      AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
    letI _ : Algebra F X.functionField := A F X hom
    ∀ (j : X.functionField →ₐ[F] LaurentSeries F),
      ((∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ LR (x.1 (IsLocalRing.closedPoint F))) →
      ∃ I : Ideal (J j), ∀ f (a : J j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ Δ, VA y f) := by
  letI hInt : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI hAlg : Algebra F X.functionField := A F X hom
  intro j hj
  have hjinj : Function.Injective j := RingHom.injective j.toRingHom
  have hreg := J_sub_LR F X hom hs hp hi x Δ hcl hoff j hj
  let I : Ideal (J j) :=
    { carrier := {a | ∀ f, j f = a.1 → ∀ y ∈ Δ, VA y f}
      zero_mem' := by
        intro f hf y _
        have : f = 0 := hjinj (by rw [hf, map_zero]; rfl)
        subst this
        exact ⟨0, Ideal.zero_mem _, map_zero _⟩, add_mem' := by
        intro a b ha hb f hf y hy
        obtain ⟨fa, hfa⟩ := J_pre F j a
        obtain ⟨fb, hfb⟩ := J_pre F j b
        have : f = fa + fb := hjinj (by rw [hf, map_add, hfa, hfb]; rfl)
        subst this
        obtain ⟨sa, hsa, ea⟩ := ha fa hfa y hy
        obtain ⟨sb, hsb, eb⟩ := hb fb hfb y hy
        exact ⟨sa + sb, Ideal.add_mem _ hsa hsb, by rw [map_add, ea, eb]⟩
      smul_mem' := by
        intro c b hb f hf y hy
        obtain ⟨fc, hfc⟩ := J_pre F j c
        obtain ⟨fb, hfb⟩ := J_pre F j b
        have : f = fc * fb := hjinj (by rw [hf, map_mul, hfc, hfb]; rfl)
        subst this
        obtain ⟨sb, hsb, eb⟩ := hb fb hfb y hy
        obtain ⟨t, ht⟩ := hreg fc (hfc ▸ c.2) y hy
        exact ⟨t * sb, Ideal.mul_mem_left _ _ hsb, by rw [map_mul, ht, eb]⟩ }
  refine ⟨I, fun f a hfa => ⟨fun h => h f hfa, fun h f' hf' => ?_⟩⟩
  have : f' = f := hjinj (hf'.trans hfa.symm)
  rw [this]; exact h

include hs hp in
/-- 好的展开 j₀（Eisenstein 界）。 -/
theorem exists_j0 :
    letI _ : AlgebraicGeometry.IsIntegral X :=
      AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
    letI _ : Algebra F X.functionField := A F X hom
    ∃ j : X.functionField →ₐ[F] LaurentSeries F,
      ((∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ LR (x.1 (IsLocalRing.closedPoint F))) ∧
      ∀ f : X.functionField, ∃ (D : NumberField.RingOfIntegers F) (C R : ℝ), D ≠ 0 ∧
        (∀ m : ℤ, IsIntegral ℤ (((D : F)) ^ (m - (j f).order + 1).toNat * (j f).coeff m)) ∧
        ∀ (σ : F →+* ℂ) (m : ℤ), ‖σ ((j f).coeff m)‖ ≤ C * R ^ (m - (j f).order).toNat := by
  letI hInt : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI hAlg : Algebra F X.functionField := A F X hom
  haveI := hs
  haveI := hp
  haveI := hi
  obtain ⟨hK, -⟩ := PluriRank.B4a_toFF F X hom
  have hv : ValuationRing (X.presheaf.stalk (x.1 (IsLocalRing.closedPoint F))) :=
    DLGlue.curve_stalk_valuation hom _
  have ht : ∃ t : X.functionField, Transcendental F t := by
    obtain ⟨t, ht, -, -⟩ := hK.sep; exact ⟨t, ht⟩
  have hR := DLBridge.isRat_pt hom x hv ht
  obtain ⟨j, hj, he⟩ := DLExp.exists_good_expansion F X.functionField hK _ hR
  exact ⟨j, ⟨hj.1, fun f => hj.2 f⟩, he⟩

include hs hp hcl hoff in
/-- 块 E。 -/
theorem partII_eventually' (hg : 0 < gn F X hom hi) :
    ∃ H : ℝ, ∀ h, H ≤ h → PartII F X hom hi x Δ h := by
  letI hInt : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI hAlg : Algebra F X.functionField := A F X hom
  obtain ⟨j₀, hj₀, heis₀⟩ := exists_j0 F X hom hs hp hi x
  obtain ⟨I₀, hI₀⟩ := exists_I0 F X hom hs hp hi x Δ hcl hoff j₀ hj₀
  obtain ⟨-, -, -, G4⟩ := DLGeo.geo_facts F X hom hs hp hi x j₀ hj₀
  have hfr := DLGlue.quot_fin_red F X hom hs hp hi x Δ hcl hoff j₀ I₀ hj₀ hI₀
  set g := gn F X hom hi with hgdef
  have hng : ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ a : J j₀, a.1.order = -(k : ℤ) := by
    intro k hk
    obtain ⟨a, ha, hord⟩ := G4 k hk.1 (by have := hk.1; omega)
    exact ⟨⟨a, ha⟩, hord⟩
  have heis : ∀ a : J j₀, ∃ (D : NumberField.RingOfIntegers F) (C R : ℝ), D ≠ 0 ∧
      (∀ m : ℤ, IsIntegral ℤ (((D : F)) ^ (m - a.1.order + 1).toNat * a.1.coeff m)) ∧
      ∀ (σ : F →+* ℂ) (m : ℤ), ‖σ (a.1.coeff m)‖ ≤ C * R ^ (m - a.1.order).toNat := by
    intro a
    obtain ⟨f, hf⟩ := J_pre F j₀ a
    rw [← hf]
    exact heis₀ f
  obtain ⟨H, hH⟩ := DLGlue.DH_eventually (J j₀) I₀ g hfr.1 hfr.2 hng heis
  have hq : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine ⟨H / Module.finrank ℚ F, fun h hh => ?_⟩
  intro j I _ hj hI
  have hr : H ≤ Module.finrank ℚ F * h := by
    rw [div_le_iff₀ hq] at hh; linarith
  exact DLGlue.DH_transport (LR (x.1 (IsLocalRing.closedPoint F))) j₀ j hj₀ hj
    (fun f => ∀ y ∈ Δ, VA y f) I₀ I hI₀ hI g _ (hH _ hr)

/-- DLMu.mu_bound 的命题（块 F 以它为前提）。 -/
def MuStmt : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (U : Subalgebra F (LaurentSeries F)),
    (∀ u ∈ U, u ≠ 0 → u.order ≤ 0) →
    (∀ z : LaurentSeries F, (∃ a ∈ U, ∃ b ∈ U, b ≠ 0 ∧ z * b = a) → IsIntegral U z → z ∈ U) →
    ∀ {p : ℕ}, 2 ≤ p → p ∈ DLF2b.Nset U → p + 1 ∈ DLF2b.Nset U → 1 ∉ DLF2b.Nset U →
    ∃ (a₀ : NumberField.RingOfIntegers F) (D : ℕ) (C : ℝ), a₀ ≠ 0 ∧ 0 < D ∧
      ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : AbsoluteValue E ℝ)
        (ι : U →ₐ[F] LaurentSeries E) (μ : E), μ ≠ 0 →
        (∀ f : U, (ι f).order = f.1.order ∧
          (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) →
        (∀ k ∈ ({p, p + 1} : Finset ℕ), ∃ (c : U →₀ E) (f : LaurentSeries E),
          f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
          ∀ m, v (f.coeff m) ≤ 1) →
        (IsNonarchimedean v → v (algebraMap F E a₀) * v μ ^ D ≤ 1) ∧
        (¬ IsNonarchimedean v → v μ ≤ C)

theorem infinitePlace_not_nonarch {E : Type} [Field E] [NumberField E]
    (v : NumberField.InfinitePlace E) : ¬ IsNonarchimedean v.1 := by
  intro h
  have h2 := h 1 1
  have e2 : v.1 (1 + 1) = 2 := by
    show v (1 + 1) = 2
    rw [← NumberField.InfinitePlace.norm_embedding_eq, map_add, map_one]; norm_num
  rw [e2, map_one, max_self] at h2
  norm_num at h2

theorem finitePlace_nonarch {E : Type} [Field E] [NumberField E]
    (v : NumberField.FinitePlace E) : IsNonarchimedean v.1 :=
  fun a b => NumberField.FinitePlace.add_le v a b

/-- IDD 给出 mu_bound 需要的 k ∈ {p, p+1} 条件。 -/
theorem idd_pq {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {U : Subalgebra F (LaurentSeries F)} (g : ℕ) (hg : 1 ≤ g) (χ : Fin n → U →ₐ[F] E)
    (v : AbsoluteValue E ℝ) (ι : U →ₐ[F] LaurentSeries E) (μ : E) (h : IDD g χ v ι μ) :
    ∀ k ∈ ({2 * g, 2 * g + 1} : Finset ℕ), ∃ (c : U →₀ E) (f : LaurentSeries E),
      f = (c.sum fun a e => e • ι a) ∧ f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧
      ∀ m, v (f.coeff m) ≤ 1 := by
  intro k hk
  have hk' : k ∈ Set.Icc (2 * g) (4 * g) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> constructor <;> omega
  obtain ⟨c, f, h1, h2, h3, h4, -⟩ := h.2.2 k hk'
  exact ⟨c, f, h1, h2, h3, h4⟩

include hs hp hcl hoff in
/-- 块 F（以 mu_bound 的命题为前提）。 -/
theorem partII_lower_aux (hmu : MuStmt) (hg : 0 < gn F X hom hi) :
    ∃ L : ℝ, ∀ h, PartII F X hom hi x Δ h → L ≤ h := by
  letI hInt : AlgebraicGeometry.IsIntegral X :=
    AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton hom
  letI hAlg : Algebra F X.functionField := A F X hom
  obtain ⟨j₀, hj₀, -⟩ := exists_j0 F X hom hs hp hi x
  obtain ⟨I₀, hI₀⟩ := exists_I0 F X hom hs hp hi x Δ hcl hoff j₀ hj₀
  obtain ⟨G1, G2, G3, G4⟩ := DLGeo.geo_facts F X hom hs hp hi x j₀ hj₀
  set g := gn F X hom hi with hgdef
  have hNk : ∀ k : ℕ, 2 * g ≤ k → k ∈ DLF2b.Nset (J j₀) := by
    intro k hk
    obtain ⟨a, ha, hord⟩ := G4 k hk (by omega)
    refine ⟨a, ha, ?_, hord⟩
    intro h0; rw [h0, HahnSeries.order_zero] at hord; omega
  have h1 : 1 ∉ DLF2b.Nset (J j₀) := by
    rintro ⟨a, ha, -, hord⟩
    exact G3 hg a ha (by exact_mod_cast hord)
  obtain ⟨a₀, D, C, ha₀, hD, hb⟩ := hmu (J j₀) G1 G2 (p := 2 * g) (by omega) (hNk _ le_rfl)
    (hNk _ (by omega)) h1
  set C' := max C 1
  set N : ℝ := |(Algebra.norm ℚ ((a₀ : NumberField.RingOfIntegers F) : F) : ℝ)|
  have hq : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨-(Real.log C' + Real.log N / (D * Module.finrank ℚ F)), fun h hP => ?_⟩
  obtain ⟨E, iF, iN, iA, χ, μ, ν, -, -, hμ, hν, hfin, hht⟩ :=
    hP j₀ I₀ hg hj₀ hI₀
  have he : (0 : ℝ) < Module.finrank F E := by exact_mod_cast Module.finrank_pos
  -- 无穷位
  have hinf : ∀ w : NumberField.InfinitePlace E, Real.log (w (μ w)) ≤ Real.log C' := by
    intro w
    obtain ⟨ι, hι⟩ := hμ w
    have hb' := (hb E w.1 ι (μ w) hι.1 hι.2.1 (idd_pq g (by omega) χ w.1 ι (μ w) hι)).2
      (infinitePlace_not_nonarch w)
    have hpos : 0 < w (μ w) := w.1.pos hι.1
    exact Real.log_le_log hpos (hb'.trans (le_max_left _ _))
  have hsinf : ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) ≤
      Module.finrank ℚ E * Real.log C' := by
    calc _ ≤ ∑ w : NumberField.InfinitePlace E, (w.mult : ℝ) * Real.log C' :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hinf w) (by positivity)
      _ = _ := by
          rw [← Finset.sum_mul, ← NumberField.InfinitePlace.sum_mult_eq]; push_cast; ring
  -- 有限位
  have hfinv : ∀ w : NumberField.FinitePlace E, Real.log (w (ν w)) ≤
      -(1 / (D : ℝ)) * Real.log (w (algebraMap F E (a₀ : F))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb' := (hb E w.1 ι (ν w) hι.1 hι.2.1 (idd_pq g (by omega) χ w.1 ι (ν w) hι)).1
      (finitePlace_nonarch w)
    have hpos : 0 < w (ν w) := w.1.pos hι.1
    have ha0 : algebraMap F E (a₀ : F) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (algebraMap F E).injective]; exact_mod_cast ha₀
    have hapos : 0 < w (algebraMap F E (a₀ : F)) := w.1.pos ha0
    have hb'' : w (algebraMap F E (a₀ : F)) * w (ν w) ^ D ≤ 1 := hb'
    have hl := Real.log_le_log (mul_pos hapos (pow_pos hpos D)) hb''
    rw [Real.log_one, Real.log_mul hapos.ne' (pow_pos hpos D).ne', Real.log_pow] at hl
    rw [show -(1 / (D : ℝ)) * Real.log (w (algebraMap F E (a₀ : F))) =
      (-Real.log (w (algebraMap F E (a₀ : F)))) / D by ring, le_div_iff₀ hDpos]
    linarith
  have hsupp1 : (Function.support fun w : NumberField.FinitePlace E => Real.log (w (ν w))).Finite := by
    refine hfin.subset ?_
    intro w hw; simp only [Function.mem_support] at hw
    simp only [Set.mem_ofPred_eq]
    intro h1; apply hw; rw [h1, Real.log_one]
  have ha0 : algebraMap F E (a₀ : F) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap F E).injective]; exact_mod_cast ha₀
  have hsupp2 : (Function.support fun w : NumberField.FinitePlace E =>
      -(1 / (D : ℝ)) * Real.log (w (algebraMap F E (a₀ : F)))).Finite := by
    refine (NumberField.FinitePlace.hasFiniteMulSupport ha0).subset ?_
    intro w hw; simp only [Function.mem_support] at hw
    simp only [Function.mem_mulSupport]
    intro h1; apply hw; rw [h1, Real.log_one, mul_zero]
  have hsfin : ∑ᶠ w : NumberField.FinitePlace E, Real.log (w (ν w)) ≤
      Module.finrank F E * Real.log N / D := by
    calc _ ≤ ∑ᶠ w : NumberField.FinitePlace E, -(1 / (D : ℝ)) * Real.log (w (algebraMap F E (a₀ : F))) :=
          finsum_le_finsum hsupp1 hsupp2 hfinv
      _ = -(1 / (D : ℝ)) * ∑ᶠ w : NumberField.FinitePlace E, Real.log (w (algebraMap F E (a₀ : F))) :=
          (mul_finsum _ _).symm
      _ = _ := by
          rw [DLGlue.finsum_log_finitePlace a₀ ha₀]
          field_simp
          rfl
  have hEQ : (Module.finrank ℚ E : ℝ) = Module.finrank F E * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have key : Module.finrank F E * Module.finrank ℚ F *
      (-(Real.log C' + Real.log N / (D * Module.finrank ℚ F))) ≤
      Module.finrank F E * Module.finrank ℚ F * h := by
    have e1 : Module.finrank F E * Module.finrank ℚ F *
        (-(Real.log C' + Real.log N / (D * Module.finrank ℚ F))) =
        -(Module.finrank ℚ E * Real.log C' + Module.finrank F E * Real.log N / D) := by
      rw [hEQ]; field_simp
    rw [e1]
    have : (Module.finrank F E : ℝ) * (Module.finrank ℚ F * h) =
        Module.finrank F E * Module.finrank ℚ F * h := by ring
    linarith
  exact le_of_mul_le_mul_left key (by positivity)

include hs hp hcl hoff in
/-- 块 F。 -/
theorem partII_lower' (hg : 0 < gn F X hom hi) :
    ∃ L : ℝ, ∀ h, PartII F X hom hi x Δ h → L ≤ h :=
  partII_lower_aux F X hom hs hp hi x Δ hcl hoff
    (fun U hU1 hUn _ hp2 hpN hqN h1 => DLMu.mu_bound U hU1 hUn hp2 hpN hqN h1) hg

end

end DLSpec
