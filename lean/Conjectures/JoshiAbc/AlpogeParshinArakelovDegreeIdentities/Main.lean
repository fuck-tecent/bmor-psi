import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Defs
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Points
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Index
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Fin
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Bridge
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Pos
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Wedge
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Degree
import Conjectures.JoshiAbc.AlpogeParshinArakelovDegreeIdentities.Reduce
import Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B4a
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.B1

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped ENNReal

set_option maxHeartbeats 4000000 in
theorem ArakDeg.main : (let jac := (fun {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1)) A) => (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det);
let sec := (fun (X : AlgebraicGeometry.Scheme) (U : X.Opens) => X.presheaf.obj (Opposite.op U));
let pre := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : T.Opens) => (TopologicalSpace.Opens.map f.base).obj U);
let chart := (fun {X T : AlgebraicGeometry.Scheme} (f : X ⟶ T) (U : X.Opens) (δ : sec X U → sec X U) => ∃ (V : T.Opens) (h : U ≤ pre f V), AlgebraicGeometry.IsAffineOpen U ∧ AlgebraicGeometry.IsAffineOpen V ∧ letI := (f.appLE V U h).hom.toAlgebra; ∃ d : Derivation (sec T V) (sec X U) (sec X U), (∀ a, d a = δ a) ∧ (∃ (n : ℕ) (P : Algebra.Presentation (sec T V) (sec X U) (Fin (n + 1)) (Fin n)), ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jac P.relation p)) ∧ Algebra.FormallyUnramified (sec T V) (sec X U ⧸ Ideal.span (Set.range d)));
let model := (fun {E R : Type} [Field E] [CommRing R] [Algebra R E] {C X : AlgebraicGeometry.Scheme} (t : C ⟶ AlgebraicGeometry.Spec (.of E)) (f : X ⟶ AlgebraicGeometry.Spec (.of R)) (i : C ⟶ X) => CategoryTheory.IsPullback i t f (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap R E))) ∧ AlgebraicGeometry.IsProper f ∧ AlgebraicGeometry.Flat f ∧ AlgebraicGeometry.GeometricallyReduced f ∧ ∀ y, ∃ U δ, y ∈ U ∧ chart f U δ);
let ints := (fun (E : Type) [Field E] => NumberField.RingOfIntegers E);
let alg := (fun {E : Type} [Field E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (t : C ⟶ AlgebraicGeometry.Spec (.of E)) => ((CategoryTheory.CategoryStruct.comp (CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.Scheme.ΓSpecIso (.of E)).inv t.appTop) (C.presheaf.germ ⊤ (genericPoint C) trivial)).hom).toAlgebra);
let res := (fun {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) => (CategoryTheory.CategoryStruct.comp (i.app U) (C.presheaf.germ _ _ h)).hom);
let pw := (fun {E K : Type} [Field E] [Field K] [Algebra E K] (m : ℕ) (ω : KaehlerDifferential E K) => PiTensorProduct.tprod K (fun _ : Fin m => ω));
let gen := (fun {E : Type} [Field E] {C X T : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ T) (i : C ⟶ X) (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) => ∃ δ, chart f U δ ∧ ∀ a, KaehlerDifferential.D E C.functionField (res i U h a) = res i U h (δ a) • ϑ);
let gs := (fun {E : Type} [Field E] [NumberField E] {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ) => (⨅ (U : X.Opens) (h : genericPoint C ∈ pre i U) (ϑ : KaehlerDifferential E C.functionField) (_ : gen f i U h ϑ), Submodule.span (ints E) (Set.range fun a => res i U h a • pw m ϑ) : Submodule (ints E) (TensorPower C.functionField m (KaehlerDifferential E C.functionField))));
let frame := (fun {E : Type} [Field E] [NumberField E] {C X : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] [Algebra E C.functionField] (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ) {n : ℕ} (ξ : Fin n → gs f i m) (s : Fin n → C.functionField) (t : C.functionField) => Module.finrank (ints E) (gs f i m) = n ∧ LinearIndependent (ints E) ξ ∧ Transcendental E t ∧ ∀ j, (ξ j).1 = s j • pw m (KaehlerDifferential.D E C.functionField t));
let hv := (fun {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (p : AlgebraicGeometry.Spec (.of ℂ) ⟶ C) (f : C.functionField) (z : ℂ) => ∃ a, algebraMap _ C.functionField a = f ∧ AlgebraicGeometry.Scheme.stalkClosedPointTo p a = z);
let integ := (fun {E : Type} [Field E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (q : C ⟶ AlgebraicGeometry.Spec (.of E)) (a : NNReal) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.functionField) (t : C.functionField) (c : Fin n → ℂ) => MeasureTheory.lintegral (a • MeasureTheory.volume) (fun T => ∑' p : {p : (AlgebraicGeometry.Spec (.of ℂ) ⟶ C) × (Fin n → ℂ) // CategoryTheory.CategoryStruct.comp p.1 q = AlgebraicGeometry.Spec.map (CommRingCat.ofHom σ) ∧ hv p.1 t T ∧ ∀ j, hv p.1 (s j) (p.2 j)}, ENorm.eNorm (∑ j, c j * p.1.2 j) ^ (2 / m : ℝ)));
let wedge := (fun {E : Type} [Field E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (q : C ⟶ AlgebraicGeometry.Spec (.of E)) (a : NNReal) (σ : E →+* ℂ) (m : ℕ) {n : ℕ} (s : Fin n → C.functionField) (t : C.functionField) => ⨅ (γ : Matrix (Fin n) (Fin n) ℂ) (_ : γ.det = 1), ∏ k, integ q a σ m s t (γ k) ^ (m / 2 : ℝ));
let index := (fun (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) => Nat.card (↥(ExteriorAlgebra.exteriorPower R n M) ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ}));
let degree := (fun {E : Type} [Field E] [NumberField E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (q : C ⟶ AlgebraicGeometry.Spec (.of E)) {M : Type} [AddCommGroup M] [Module (ints E) M] {m n : ℕ} (a : NNReal) (ξ : Fin n → M) (s : Fin n → C.functionField) (t : C.functionField) => Real.log (index (ints E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedge q a σ m s t).toReal);
let mass := (fun {E : Type} [Field E] {C : AlgebraicGeometry.Scheme} [AlgebraicGeometry.IsIntegral C] (q : C ⟶ AlgebraicGeometry.Spec (.of E)) (σ : E →+* ℂ) (m : ℕ) (s t : C.functionField) => MeasureTheory.lintegral MeasureTheory.volume (fun T => ∑' p : {p : (AlgebraicGeometry.Spec (.of ℂ) ⟶ C) × ℂ // CategoryTheory.CategoryStruct.comp p.1 q = AlgebraicGeometry.Spec.map (CommRingCat.ofHom σ) ∧ hv p.1 t T ∧ hv p.1 s p.2}, ENorm.eNorm p.1.2 ^ (2 / m : ℝ)));
(∀ (E : Type) [Field E] [NumberField E] (C : AlgebraicGeometry.Scheme) (q : C ⟶ AlgebraicGeometry.Spec (.of E)) [AlgebraicGeometry.SmoothOfRelativeDimension 1 q] [AlgebraicGeometry.IsProper q] [AlgebraicGeometry.GeometricallyIntegral q] (X : AlgebraicGeometry.Scheme) (f : X ⟶ AlgebraicGeometry.Spec (.of (ints E))) (i : C ⟶ X) (m : ℕ), letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton q; letI : Algebra E C.functionField := alg q; model q f i → 0 < m → (∀ t, Transcendental E t → ∃ (n : ℕ) (ξ : Fin n → gs f i m) (s : Fin n → C.functionField), frame f i m ξ s t) ∧
∀ (n : ℕ) (ξ : Fin n → gs f i m) s t (a : NNReal), frame f i m ξ s t → 0 < a →
  index (ints E) ξ ≠ 0 ∧ index (ints E) ξ = Nat.card (gs f i m ⧸ Submodule.span (ints E) (.range ξ)) ∧
  (∀ σ, 0 < wedge q a σ m s t ∧ wedge q a σ m s t < ⊤ ∧ ∀ c ≠ 0, 0 < integ q a σ m s t c ∧ integ q a σ m s t c < ⊤) ∧
  (∀ σ (c : Fin n → E), integ q a σ m s t (fun j => σ (c j)) = a * mass q σ m (∑ j, c j • s j) t) ∧
  ∀ (ξ' : Fin n → gs f i m) s' t', frame f i m ξ' s' t' → degree (m := m) q 1 ξ' s' t' = degree (m := m) q a ξ s t + Module.finrank ℚ E * (n * m / 2 * Real.log a))) := by
  have hGS := Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan
  intro jac sec pre chart model ints alg res pw gen gs frame hv integ wedge index degree mass E _ _ C q _ _ _ X f i m hmodel hm
  letI : AlgebraicGeometry.IsIntegral C := AlgebraicGeometry.GeometricallyIntegral.isIntegral_of_subsingleton q
  letI : Algebra E C.functionField :=
    (((Scheme.ΓSpecIso (.of E)).inv ≫ q.appTop) ≫ C.presheaf.germ ⊤ (genericPoint C) trivial).hom.toAlgebra
  have hB4 := PluriRank.B4a_toFF E C q
  have hK : PluriRank.FFHyp E C.functionField := hB4.1
  have hfinite : Module.Finite (ints E) (gs f i m) := (hGS E C q X f i m hmodel hm).1
  have hspan := (hGS E C q X f i m hmodel hm).2
  have hreg : ∀ x ∈ gs f i m, x ∈ PluriRank.ffPluri E C.functionField m := by
    intro x hx
    have h1 : x ∈ Submodule.span E (gs f i m : Set (TensorPower C.functionField m
        (KaehlerDifferential E C.functionField))) := Submodule.subset_span hx
    rw [hspan] at h1
    rw [← hB4.2 m hm]
    rw [PluriRank.regPluri, Submodule.mem_iInf]
    intro y
    have h2 := (Submodule.mem_iInf _).1 h1 y
    exact (Submodule.mem_iInf _).1 h2 (Set.notMem_empty y)
  have hST : IsScalarTower (ints E) E (TensorPower C.functionField m
      (KaehlerDifferential E C.functionField)) := inferInstance
  have hNZ : NoZeroSMulDivisors (ints E) (gs f i m) := ArakDeg.nzsd _
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨hfd, hdt, hsp⟩ := ArakDeg.coord_of_transcendental hK t ht
    obtain ⟨ξ, hξ⟩ := exists_linearIndependent_of_le_finrank (R := ints E) (M := gs f i m) le_rfl
    have hex := fun j => ParshinGSFS.tensorPower_eq_smul m (KaehlerDifferential.D E C.functionField t) hsp (ξ j).1
    exact ⟨_, ξ, fun j => (hex j).choose, rfl, hξ, ht, fun j => (hex j).choose_spec⟩
  · intro n
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hp : (0 : ℝ) < 2 / m := by positivity
    have hcount : Countable E := ArakDeg.countable_nf E
    have hfacts : ∀ (ξ : Fin n → gs f i m) (s : Fin n → C.functionField) (t : C.functionField),
        frame f i m ξ s t →
        LinearIndependent E s ∧
        (∀ (a' : NNReal) (σ : E →+* ℂ) (c : Fin n → ℂ),
          integ q a' σ m s t c = a' * ArakDeg.Igen σ t (ArakDeg.lin c s (2 / m))) ∧
        (∀ (a' : NNReal), 0 < a' → ∀ (σ : E →+* ℂ), 0 < wedge q a' σ m s t ∧ wedge q a' σ m s t < ⊤ ∧
          ∀ c, c ≠ 0 → 0 < integ q a' σ m s t c ∧ integ q a' σ m s t c < ⊤) ∧
        (∀ (a' : NNReal) (σ : E →+* ℂ) (l : ℂ) (c : Fin n → ℂ),
          (integ q a' σ m s t (l • c)) ^ ((m : ℝ) / 2) = ‖l‖ₑ * (integ q a' σ m s t c) ^ ((m : ℝ) / 2)) := by
      intro ξ s t hfr
      obtain ⟨hn, hξ, ht, hξs⟩ := hfr
      obtain ⟨hfd, hdt, hsp⟩ := ArakDeg.coord_of_transcendental hK t ht
      have halg : Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) C.functionField :=
        Algebra.IsAlgebraic.of_finite _ _
      have hsE : LinearIndependent E s := ArakDeg.s_linIndep (gs f i m) ξ hξ s _ hξs
      have hmeas : ∀ (σ : E →+* ℂ) (c : Fin n → ℂ), Measurable (fun T : ℂ => ∑' τ : {τ : C.functionField →+* ℂ //
          τ.comp (algebraMap E C.functionField) = σ ∧ τ t = T}, ArakDeg.lin c s (2 / m) τ.1) :=
        fun σ c => ArakDeg.B_meas hK σ t ht c s _ hp.le
      have hmeas1 : ∀ (σ : E →+* ℂ) (j : Fin n), Measurable (fun T : ℂ => ∑' τ : {τ : C.functionField →+* ℂ //
          τ.comp (algebraMap E C.functionField) = σ ∧ τ t = T}, ‖τ.1 (s j)‖ₑ ^ (2 / m : ℝ)) := by
        intro σ j
        convert hmeas σ (Pi.single j 1) using 3 with T τ
        simp [ArakDeg.lin, Pi.single_apply]
      have hfin1 : ∀ (σ : E →+* ℂ) (j : Fin n), ArakDeg.Igen σ t (fun τ => ‖τ (s j)‖ₑ ^ (2 / m : ℝ)) < ⊤ := by
        intro σ j
        exact ArakDeg.B_fin_core hK σ t ht m hm (s j) (by rw [← hξs j]; exact hreg _ (ξ j).2) hfd hdt
      have hlinfin : ∀ (σ : E →+* ℂ) (c : Fin n → ℂ), ArakDeg.Igen σ t (ArakDeg.lin c s (2 / m)) < ⊤ :=
        fun σ c => ArakDeg.Igen_lin_fin σ t s _ hp (hmeas1 σ) (hfin1 σ) c
      have hI : ∀ (a' : NNReal) (σ : E →+* ℂ) (c : Fin n → ℂ),
          integ q a' σ m s t c = a' * ArakDeg.Igen σ t (ArakDeg.lin c s (2 / m)) :=
        fun a' σ c => ArakDeg.integ_eq C q σ t a' m s c halg
      have hom : ∀ (a' : NNReal) (σ : E →+* ℂ) (l : ℂ) (c : Fin n → ℂ),
          (integ q a' σ m s t (l • c)) ^ ((m : ℝ) / 2) = ‖l‖ₑ * (integ q a' σ m s t c) ^ ((m : ℝ) / 2) := by
        intro a' σ l c
        rw [hI, hI, ArakDeg.Igen_smul σ t l c s _ hp.le, mul_left_comm,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (2 / (m : ℝ)) * (m / 2) = 1 by field_simp, ENNReal.rpow_one]
      refine ⟨hsE, hI, fun a' ha' σ => ?_, hom⟩
      have ha0 : (a' : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha'.ne'
      have hIc : ∀ (c : Fin n → ℂ), c ≠ 0 →
          0 < integ q a' σ m s t c ∧ integ q a' σ m s t c < ⊤ := by
        intro c hc
        rw [hI]
        exact ⟨ENNReal.mul_pos ha0 (ArakDeg.B_pos hK σ t ht s hsE c hc _).ne',
          ENNReal.mul_lt_top ENNReal.coe_lt_top (hlinfin σ c)⟩
      have hlsc : ∀ (c : Fin n → ℂ) (cs : ℕ → Fin n → ℂ), Tendsto cs atTop (𝓝 c) →
          integ q a' σ m s t c ≤ liminf (fun j => integ q a' σ m s t (cs j)) atTop := by
        intro c cs hcs
        have e : ∀ c', integ q a' σ m s t c' = ∫⁻ T, ∑' τ : {τ : C.functionField →+* ℂ //
            τ.comp (algebraMap E C.functionField) = σ ∧ τ t = T}, ArakDeg.lin c' s (2 / m) τ.1
              ∂((a' : ℝ≥0∞) • volume) := by
          intro c'
          rw [hI, lintegral_smul_measure, ArakDeg.Igen, smul_eq_mul]
        simp only [e]
        exact ArakDeg.lin_lsc _ σ t s _ hp.le (hmeas σ) c cs hcs
      have hW := ArakDeg.W_pos_fin (fun c => integ q a' σ m s t c) ((m : ℝ) / 2) (by positivity)
        (fun c => by rw [hI]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hlinfin σ c))
        (fun c hc => (hIc c hc).1) (hom a' σ) hlsc
      exact ⟨hW.1, hW.2, hIc⟩
    intro ξ s t a hfr ha
    obtain ⟨hsE, hI, hC, hom⟩ := hfacts ξ s t hfr
    have hidx := ArakDeg.index_card hfr.1 ξ hfr.2.1
    have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha.ne'
    obtain ⟨hn, hξ, ht, hξs⟩ := hfr
    obtain ⟨hfd, hdt, hsp⟩ := ArakDeg.coord_of_transcendental hK t ht
    have halg : Algebra.IsAlgebraic (IntermediateField.adjoin E {t}) C.functionField :=
      Algebra.IsAlgebraic.of_finite _ _
    refine ⟨fun h => hidx.2 (hidx.1 ▸ h), hidx.1, fun σ => hC a ha σ, fun σ c => ?_, fun ξ' s' t' hfr' => ?_⟩
    · rw [hI, show mass q σ m (∑ j, c j • s j) t = ArakDeg.Igen σ t
          (fun τ => ‖τ (∑ j, c j • s j)‖ₑ ^ (2 / m : ℝ)) from ArakDeg.mass_eq C q σ t m _ halg]
      congr 1
      unfold ArakDeg.Igen
      congr 1
      funext T
      refine tsum_congr fun τ => ?_
      simp only [ArakDeg.lin]
      congr 2
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply τ.1 (algebraMap E _), τ.2.1]
    · obtain ⟨hsE', hI', hC', hom'⟩ := hfacts ξ' s' t' hfr'
      have hidx' := ArakDeg.index_card hfr'.1 ξ' hfr'.2.1
      obtain ⟨hn', hξ', ht', hξs'⟩ := hfr'
      obtain ⟨hfd', hdt', hsp'⟩ := ArakDeg.coord_of_transcendental hK t' ht'
      obtain ⟨u, hu⟩ := hsp' (KaehlerDifferential.D E C.functionField t)
      have hvE : ∀ (ζ : Fin n → gs f i m), LinearIndependent (ints E) ζ →
          LinearIndependent E (fun k => ((ζ k : gs f i m) : TensorPower C.functionField m
            (KaehlerDifferential E C.functionField))) := by
        intro ζ hζ
        exact (LinearIndependent.iff_fractionRing (ints E) E).1
          (hζ.map' (gs f i m).subtype (Submodule.ker_subtype _))
      have hspanE : Submodule.span E (Set.range fun k => ((ξ k : gs f i m) : TensorPower C.functionField m
            (KaehlerDifferential E C.functionField))) =
          Submodule.span E (gs f i m : Set (TensorPower C.functionField m
            (KaehlerDifferential E C.functionField))) := by
        have hFD : FiniteDimensional E (Submodule.span E (gs f i m : Set (TensorPower C.functionField m
            (KaehlerDifferential E C.functionField)))) := by
          obtain ⟨T, hT⟩ := Module.Finite.iff_fg.1 hfinite
          rw [← hT, Submodule.span_span_of_tower]
          exact FiniteDimensional.span_finset E T
        apply Submodule.eq_of_le_of_finrank_eq
        · exact Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact (ξ k).2)
        · rw [finrank_span_eq_card (hvE ξ hξ), Fintype.card_fin, ← PluriRank.B1_rank (gs f i m) hfinite, hn]
      have hPex : ∀ j, ∃ c : Fin n → E, ∑ k, c k • ((ξ k : gs f i m) : TensorPower C.functionField m
            (KaehlerDifferential E C.functionField)) = (ξ' j : gs f i m) := by
        intro j
        have : ((ξ' j : gs f i m) : TensorPower C.functionField m (KaehlerDifferential E C.functionField)) ∈
            Submodule.span E (Set.range fun k => ((ξ k : gs f i m) : TensorPower C.functionField m
              (KaehlerDifferential E C.functionField))) := by
          rw [hspanE]; exact Submodule.subset_span (ξ' j).2
        exact (Submodule.mem_span_range_iff_exists_fun E).1 this
      choose P hP using hPex
      set Pm : Matrix (Fin n) (Fin n) E := Matrix.of P with hPm_def
      have hPm : ∀ j, ((ξ' j : gs f i m) : TensorPower C.functionField m (KaehlerDifferential E C.functionField)) =
          ∑ k, Pm j k • ((ξ k : gs f i m) : TensorPower C.functionField m (KaehlerDifferential E C.functionField)) :=
        fun j => (hP j).symm
      have hidxc := ArakDeg.index_change (gs f i m) hn ξ ξ' hξ hξ' Pm hPm
      have hw' : PiTensorProduct.tprod C.functionField
          (fun _ : Fin m => KaehlerDifferential.D E C.functionField t') ≠ 0 :=
        ParshinGSFS.tprod_ne_zero' m hdt'
      have hwt : PiTensorProduct.tprod C.functionField
          (fun _ : Fin m => KaehlerDifferential.D E C.functionField t) =
          u ^ m • PiTensorProduct.tprod C.functionField
            (fun _ : Fin m => KaehlerDifferential.D E C.functionField t') := by
        rw [hu]
        have := (PiTensorProduct.tprod C.functionField
          (s := fun _ : Fin m => KaehlerDifferential E C.functionField)).map_smul_univ (fun _ => u)
            (fun _ => KaehlerDifferential.D E C.functionField t')
        simpa [Finset.prod_const] using this
      have hξs2 : ∀ k, ((ξ k : gs f i m) : TensorPower C.functionField m (KaehlerDifferential E C.functionField)) =
          s k • (u ^ m • PiTensorProduct.tprod C.functionField
            (fun _ : Fin m => KaehlerDifferential.D E C.functionField t')) := by
        intro k
        rw [← hwt]
        exact hξs k
      have hs' : ∀ j, s' j = u ^ m * ∑ k, algebraMap E C.functionField (Pm j k) * s k := by
        intro j
        apply smul_left_injective C.functionField hw'
        show s' j • _ = (u ^ m * ∑ k, algebraMap E C.functionField (Pm j k) * s k) • _
        calc s' j • PiTensorProduct.tprod C.functionField
              (fun _ : Fin m => KaehlerDifferential.D E C.functionField t')
            = ((ξ' j : gs f i m) : TensorPower C.functionField m (KaehlerDifferential E C.functionField)) :=
              (hξs' j).symm
          _ = ∑ k, Pm j k • (s k • (u ^ m • PiTensorProduct.tprod C.functionField
                (fun _ : Fin m => KaehlerDifferential.D E C.functionField t'))) := by
              rw [hPm j]; simp only [hξs2]
          _ = _ := by
              rw [Finset.mul_sum, Finset.sum_smul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← algebraMap_smul C.functionField (Pm j k), smul_smul, smul_smul]
              congr 1
              ring
      have hdet : Pm.det ≠ 0 := by
        intro h0
        obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
        apply hw0
        have hli := hvE ξ' hξ'
        rw [Fintype.linearIndependent_iff] at hli
        funext j
        apply hli w
        calc ∑ j, w j • ((ξ' j : gs f i m) : TensorPower C.functionField m (KaehlerDifferential E C.functionField))
            = ∑ j, w j • ∑ k, Pm j k • ((ξ k : gs f i m) : TensorPower C.functionField m
                (KaehlerDifferential E C.functionField)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hPm j]
          _ = ∑ k, (Matrix.vecMul w Pm k) • ((ξ k : gs f i m) : TensorPower C.functionField m
                (KaehlerDifferential E C.functionField)) := by
              simp only [Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
              rw [Finset.sum_comm]
          _ = 0 := by simp [hw]
      have hrel : ∀ (σ : E →+* ℂ) (c : Fin n → ℂ),
          integ q 1 σ m s' t' c = integ q 1 σ m s t (Matrix.vecMul c (Pm.map σ)) := by
        intro σ c
        rw [hI', hI, ArakDeg.B_cov hK σ t t' ht ht' u hu (Matrix.vecMul c (Pm.map σ)) s _ hp.le]
        congr 1
        unfold ArakDeg.Igen
        congr 1
        funext T
        refine tsum_congr fun τ => ?_
        have hτ : ∀ e : E, τ.1 (algebraMap E C.functionField e) = σ e := fun e => by
          rw [← RingHom.comp_apply, τ.2.1]
        have hsum : ∑ j, c j * τ.1 (s' j) =
            τ.1 u ^ m * ∑ k, Matrix.vecMul c (Pm.map σ) k * τ.1 (s k) := by
          simp only [hs', map_mul, map_pow, map_sum, hτ, Matrix.vecMul, dotProduct, Matrix.map_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        simp only [ArakDeg.lin, hsum, enorm_mul, enorm_pow, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        rw [mul_comm]
        congr 1
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show (m : ℝ) * (2 / m) = 2 by field_simp,
          ENNReal.rpow_two]
      have hw1 : ∀ σ : E →+* ℂ, wedge q 1 σ m s' t' = ‖σ Pm.det‖ₑ * wedge q 1 σ m s t := by
        intro σ
        have hdm : (Pm.map σ).det = σ Pm.det := (RingHom.map_det σ Pm).symm
        have hA : (Pm.map σ).det ≠ 0 := by
          rw [hdm]; exact (map_ne_zero σ).2 hdet
        have := ArakDeg.W_vecMul (fun c => integ q 1 σ m s t c) ((m : ℝ) / 2) (hom 1 σ) (Pm.map σ) hA
        rw [hdm] at this
        show ArakDeg.W (fun c => integ q 1 σ m s' t' c) ((m : ℝ) / 2) =
          ‖σ Pm.det‖ₑ * ArakDeg.W (fun c => integ q 1 σ m s t c) ((m : ℝ) / 2)
        simp only [hrel]
        exact this
      have hwa : ∀ σ : E →+* ℂ, wedge q a σ m s t =
          ((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) ^ n * wedge q 1 σ m s t := by
        intro σ
        show ArakDeg.W (fun c => integ q a σ m s t c) ((m : ℝ) / 2) =
          ((a : ℝ≥0∞) ^ ((m : ℝ) / 2)) ^ n * ArakDeg.W (fun c => integ q 1 σ m s t c) ((m : ℝ) / 2)
        have e : (fun c => integ q a σ m s t c) = fun c => (a : ℝ≥0∞) * integ q 1 σ m s t c := by
          funext c; rw [hI, hI, ENNReal.coe_one, one_mul]
        rw [e, ArakDeg.W_const_mul _ _ (by positivity) _ ha0 ENNReal.coe_ne_top]
      have hX := fun σ => hC 1 one_pos σ
      have hidx0 : (0 : ℝ) < (index (ints E) ξ : ℝ) := by
        have h := hidx.2
        rw [← hidx.1] at h
        exact_mod_cast Nat.pos_of_ne_zero h
      have key := ArakDeg.deg_identity (fun σ : E →+* ℂ => wedge q 1 σ m s t) (fun σ => (hX σ).1)
        (fun σ => (hX σ).2.1) (fun σ => σ Pm.det) (fun σ => (map_ne_zero σ).2 hdet) a ha ((m : ℝ) / 2) n
        (index (ints E) ξ) (index (ints E) ξ') hidx0
        (by
          rw [show index (ints E) ξ = Nat.card (↥(gs f i m) ⧸ Submodule.span (ints E) (Set.range ξ))
            from hidx.1, show index (ints E) ξ' = Nat.card (↥(gs f i m) ⧸ Submodule.span (ints E)
            (Set.range ξ')) from hidx'.1, hidxc, ArakDeg.norm_prod_embeddings])
      show Real.log (index (ints E) ξ') - ∑ σ : E →+* ℂ, Real.log (wedge q 1 σ m s' t').toReal =
        Real.log (index (ints E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedge q a σ m s t).toReal +
          Module.finrank ℚ E * (n * m / 2 * Real.log a)
      simp only [hw1, hwa]
      rw [key, NumberField.Embeddings.card E ℂ]
      ring
