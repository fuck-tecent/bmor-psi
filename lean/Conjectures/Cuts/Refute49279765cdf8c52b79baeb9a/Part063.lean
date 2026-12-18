import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part043
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part046
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part048
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part049
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part062
import Conjectures.Erdos.ProgressionsPort.G0053

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration RationalFilteredNilmanifold
open Module VectorPolynomial
open scoped BigOperators TensorProduct

section SaturatedGeometry

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s n r : ℕ}
  (D : RationalFilteredNilmanifold L s n) (R : D.DegreeRankStructure r)

theorem intrinsicTypeII_saturated_geometry
    (W : LieSubalgebra ℚ ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).AssociatedGraded) (η : L →ₗ[ℚ] ℚ)
    (hTop : ∀ z ∈ ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer W s, pairFrequency η (-η) z = 0) :
    let A := ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer W
    let U := intrinsicTypeIIAxisSaturatedLayer R.filtration A
    (∀ d, U d ≤ D.filtration.layer d) ∧
    (∀ d, R.filtration.layer d 2 ≤ U d) ∧
    ∀ {I : Type*} (weight : I → ℕ) (a : FreeMagma I),
      lieTreeWeight weight a = s → a.length = r →
      ∀ x : I → L, (∀ i, x i ∈ U (weight i)) → η (lieTreeEval x a) = 0 := by
  intro A U
  have hLayer (d : ℕ) : D.filtration.layer d = R.filtration.layer d 1 := by
    rw [← R.filtration.rank_zero_eq_one]
    change D.filtration.layer d = R.filtration.associatedDegree.layer d
    rw [R.associated]
  have hA (d : ℕ) (z : PairAlgebra L L) (hz : z ∈ A d) :
      intrinsicTypeIIFirstProjection z ∈ R.filtration.layer d 1 ∧
      intrinsicTypeIISecondProjection z ∈ R.filtration.layer d 1 := by
    have hz' := ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer_le W d hz
    change z ∈ (NilpotentLieFiltration.pi (fun i => (pairModels D D i).filtration)).layer d at hz'
    rw [NilpotentLieFiltration.mem_pi_layer] at hz'
    rw [← hLayer]
    exact ⟨hz' true, hz' false⟩
  have hU (d : ℕ) : U d ≤ D.filtration.layer d := by
    rw [hLayer]
    exact intrinsicTypeIIAxisSaturatedLayer_le_rank_one R.filtration A (fun d z hz => (hA d z hz).1) d
  refine ⟨hU, intrinsicTypeIIAxisSaturatedLayer_rank_two_le R.filtration A, ?_⟩
  intro I weight a hd hr x hx
  exact intrinsicTypeIIAxisSaturatedLayer_top_bracket_frequency R.filtration A weight a hd hr hA
    (fun _ _ _ _ hx hy => ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer_lie_mem W hx hy) η hTop x hx

end SaturatedGeometry

theorem exists_typeII_orbit_of_saturated_rows
    {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s n r : ℕ}
    {J : Fin s → Type*} [∀ d, Fintype (J d)]
    (D : RationalFilteredNilmanifold L s n) (R : D.DegreeRankStructure r) (hs : 1 ≤ s)
    (ω : Fin n → ℕ) (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (A : Fin s → Submodule ℚ L)
    (hA : ∀ d, A d ≤ D.filtration.layer (d.val + 1))
    (hRankTwo : ∀ d, R.filtration.layer (d.val + 1) 2 ≤ A d)
    (η : ∀ d, L →ₗ[ℚ] (J d → ℚ)) (hker : ∀ d, LinearMap.ker (η d) = A d)
    {B l : ℕ} (hB : 1 ≤ B) (hl : 0 < l)
    (hheight : ∀ d i j, RationalHeightLE (η d (D.basis i) j) B)
    {p X : ℝ} (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p)
    (hJ : ∀ d, (Fintype.card (J d) : ℝ) ≤ p)
    (hBp : (B : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (hX : Real.exp (separationBudget p) ≤ X)
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (a : ∀ d, J d → ℤ)
    (hnear : ∀ d j, |(l : ℝ) * realifyCoordinateMap (η d)
      (coefficients g.log (Finsupp.single () (d.val + 1))) j - (a d j : ℝ)| ≤
        Real.exp p / X ^ (d.val + 1)) :
    let w : Unit → ℕ := fun _ => 1
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((s : ℝ) * (p + 2) ^ 36) ∧
      ∃ ε U ρ : D.filtration.realification.PolynomialOrbit w,
        D.filtration.realification.polynomialOrbitEval w 0 ε = 1 ∧
        D.filtration.realification.polynomialOrbitEval w 0 U = 1 ∧
        D.filtration.realification.polynomialOrbitEval w 0 ρ = 1 ∧
        CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => X) (Real.exp ((p + 2) ^ 18 + p)) ε.log ∧
        CoefficientGrid (D.basis.baseChange ℝ) m ρ.log ∧ ε * U * ρ = g ∧
        ∀ d : Fin s, coefficients U.log (Finsupp.single () (d.val + 1)) ∈ (A d).baseChange ℝ := by
  intro w
  have hx (d : Fin s) : coefficients g.log (Finsupp.single () (d.val + 1)) ∈
      (D.filtration.layer (d.val + 1)).baseChange ℝ := by
    change coefficients g.log (Finsupp.single () (d.val + 1)) ∈ D.filtration.realification.layer (d.val + 1)
    have h := (D.filtration.realification.adapted_iff_coefficients _ _).mp g.adapted
      (Finsupp.single () (d.val + 1))
    simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using h
  have hι : (Fintype.card (Fin n) : ℝ) ≤ p := by simpa only [Fintype.card_fin] using hn
  have hlift (d : Fin s) := exists_typeI_layer_coefficient_lifts
    D.basis (D.filtration.layer (d.val + 1)) (A d) {i | d.val + 1 ≤ ω i} (hF _)
    (η d) (hker d) hB hl (Nat.succ_pos d.val) (hheight d) hp hι (hJ d) hBp hlp hX
    (coefficients g.log (Finsupp.single () (d.val + 1))) (hx d) (a d) (hnear d)
  choose m hm hmp e q he hq heBound hqGrid hres using hlift
  have hres' (d : Fin s) : coefficients g.log (Finsupp.single () (d.val + 1)) - (e d + q d) ∈
      (A d ⊔ R.filtration.layer (d.val + 1) 2).baseChange ℝ := by
    rw [sup_eq_left.mpr (hRankTwo d)]
    exact hres d
  obtain ⟨hmprod, _, ε, K, U, ρ, _, _, hε0, hK0, hU0, hρ0, hslow, hgrid, hprod, hlayer⟩ :=
    exists_rank_two_reassembly_of_layers D R hs g hg A hA e q he hq
      ((Real.exp_pos _).trans_le hX) (Real.exp_pos _).le heBound m hm hqGrid hres'
  have hmBound : ((∏ d, m d : ℕ) : ℝ) ≤ Real.exp ((s : ℝ) * (p + 2) ^ 36) := by
    rw [Nat.cast_prod, Real.exp_nat_mul]
    calc
      _ ≤ ∏ _ : Fin s, Real.exp ((p + 2) ^ 36) := by gcongr with d; exact hmp d
      _ = _ := by simp
  refine ⟨∏ d, m d, hmprod, hmBound, ε, K * U, ρ, hε0, ?_, hρ0, hslow, hgrid, ?_, ?_⟩
  · rw [map_mul, hK0, hU0, mul_one]
  · simpa only [mul_assoc] using hprod
  · intro d
    let α : Unit →₀ ℕ := Finsupp.single () (d.val + 1)
    have hBCH := R.polynomialOrbit_mul_coefficient_sub_mem_rank_two hs (fun _ : Unit => 1) α K U
    simp only [α, Finsupp.weight_single, smul_eq_mul, mul_one] at hBCH
    have hle := Submodule.baseChange_mono ℝ (hRankTwo d)
    have hsum := Submodule.add_mem ((A d).baseChange ℝ) (hle hBCH)
      (Submodule.add_mem _ (hle (hlayer d).1) (hlayer d).2)
    simpa only [sub_add_cancel] using hsum

theorem exists_typeII_orbit_of_bounded_dilation_rows (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {n r : ℕ}
        {J : Fin s → Type*} [∀ d, Fintype (J d)]
        (D : RationalFilteredNilmanifold L s n) (R : D.DegreeRankStructure r)
        (ω : Fin n → ℕ) (_hF : ∀ k, D.filtration.layer k = Submodule.span ℚ (D.basis '' {i | k ≤ ω i}))
        (A : Fin s → Submodule ℚ L) (_hA : ∀ d, A d ≤ D.filtration.layer (d.val + 1))
        (_hRankTwo : ∀ d, R.filtration.layer (d.val + 1) 2 ≤ A d)
        (η : ∀ d, L →ₗ[ℚ] (J d → ℚ)) (_hker : ∀ d, LinearMap.ker (η d) = A d)
        (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (_hg : D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
        (θ : ∀ j, J j → Bool → ℝ),
      (∀ d j, θ d j true = realifyCoordinateMap (η d)
        (coefficients g.log (Finsupp.single () (d.val + 1))) j) →
      ∀ {B l : ℕ}, 1 ≤ B →
      (∀ d i j, RationalHeightLE (η d (D.basis i) j) B) →
      ∀ {t H X₀ X : ℝ}, 1 ≤ t → (n : ℝ) ≤ t → (∀ d, (Fintype.card (J d) : ℝ) ≤ t) →
      (B : ℝ) ≤ Real.exp t → 0 ≤ H → H ≤ Real.exp t →
      (Fintype.card ((Σ j : Fin s, J j) × Bool) : ℝ) ≤ t →
      Real.exp ((C : ℝ) * t) ≤ l → Real.exp ((C : ℝ) * t) ≤ X₀ / l →
      0 < X → X * Real.exp (-t) ≤ X₀ →
      Real.exp (separationBudget ((C : ℝ) * t ^ 2)) ≤ X →
      ∀ (S : Finset (ℕ × ℕ)), S ⊆ dyadicDilationInterval l ×ˢ dyadicDilationInterval l →
      Real.exp (-t) * ((dyadicDilationInterval l).card : ℝ) ^ 2 ≤ S.card →
      ∀ (m : ∀ j, J j → ℕ), (∀ j i, 0 < m j i) → (∀ j i, (m j i : ℝ) ≤ Real.exp t) →
      (∀ d ∈ S, ∀ j i, ∃ a : ℤ,
        |((m j i : ℝ) * θ j i true) * (d.1 : ℝ) ^ (j.val + 1) +
          ((m j i : ℝ) * θ j i false) * (d.2 : ℝ) ^ (j.val + 1) - a| ≤
            H / (X₀ / l) ^ (j.val + 1)) →
      let p := (C : ℝ) * t ^ 2
      let w : Unit → ℕ := fun _ => 1
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((s : ℝ) * (p + 2) ^ 36) ∧
        ∃ ε U ρ : D.filtration.realification.PolynomialOrbit w,
          D.filtration.realification.polynomialOrbitEval w 0 ε = 1 ∧
          D.filtration.realification.polynomialOrbitEval w 0 U = 1 ∧
          D.filtration.realification.polynomialOrbitEval w 0 ρ = 1 ∧
          CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => X) (Real.exp ((p + 2) ^ 18 + p)) ε.log ∧
          CoefficientGrid (D.basis.baseChange ℝ) q ρ.log ∧ ε * U * ρ = g ∧
          ∀ d : Fin s, coefficients U.log (Finsupp.single () (d.val + 1)) ∈ (A d).baseChange ℝ := by
  obtain ⟨C, hC, hrec⟩ := exists_uniform_typeII_coefficient_recovery s
  refine ⟨C, hC, ?_⟩
  intro L _ _ n r J _ D R ω hF A hA hRankTwo η hker g hg θ hθ
    B l hB hheight t H X₀ X ht hn hJ hBt hH hHt hcard hl hside hX hX₀ hsep S hS hdense
    m hm hmt hnear p w
  have htp : t ≤ p := by
    have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
    dsimp only [p]
    calc
      t ≤ t ^ 2 := le_self_pow₀ ht (by decide)
      _ = 1 * t ^ 2 := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hC' (sq_nonneg t)
  have hp : 0 ≤ p := (zero_le_one.trans ht).trans htp
  obtain ⟨q, hq, hqp, happ⟩ :=
    hrec θ m hm l ht hH hHt hmt hcard hl hside hX hX₀ S hS hdense hnear
  have hnear' (d : Fin s) (j : J d) : ∃ a : ℤ, |(q : ℝ) * realifyCoordinateMap (η d)
      (coefficients g.log (Finsupp.single () (d.val + 1))) j - (a : ℝ)| ≤
        Real.exp p / X ^ (d.val + 1) := by
    simpa only [hθ] using happ d j true
  choose a ha using hnear'
  exact exists_typeII_orbit_of_saturated_rows D R hs ω hF A hA hRankTwo η hker
    hB hq hheight hp (hn.trans htp) (fun d => (hJ d).trans htp)
    (hBt.trans (Real.exp_le_exp.mpr htp)) hqp hsep g hg a ha

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}

private def intrinsicTypeIIOppositeAxis : L →ₗ⁅ℚ⁆ PairAlgebra L L :=
  liePiSingle (M := BoolLieFamily L L) false

private def typeIIHorizontalComponentQuotient
    (G : DegreeRankLieFiltration L s r) (j : ℕ) (V : Submodule ℚ (PairAlgebra L L))
    (T : L →ₗ[ℚ] PairAlgebra L L) (hT : ∀ x ∈ G.layer j 2, T x ∈ intrinsicTypeIIPairRankTwo G j) :
    G.HigherHorizontal j →ₗ[ℚ] (PairAlgebra L L ⧸ (V ⊔ intrinsicTypeIIPairRankTwo G j)) :=
  (G.higherHorizontalKernel j).liftQ
    (((V ⊔ intrinsicTypeIIPairRankTwo G j).mkQ.comp T).comp (G.layer j 1).subtype)
    (by
      intro x hx
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      exact (show intrinsicTypeIIPairRankTwo G j ≤ V ⊔ intrinsicTypeIIPairRankTwo G j from le_sup_right)
        (hT x.val hx))

private def typeIIPairedHorizontalQuotient
    (G : DegreeRankLieFiltration L s r) (j : ℕ) (V : Submodule ℚ (PairAlgebra L L)) :
    (Fin 4 → G.HigherHorizontal j) →ₗ[ℚ] (PairAlgebra L L ⧸ (V ⊔ intrinsicTypeIIPairRankTwo G j)) :=
  (typeIIHorizontalComponentQuotient G j V intrinsicTypeIIAxisLieHom.toLinearMap
    (fun _ hx => ⟨hx, Submodule.zero_mem _⟩)).comp (LinearMap.proj 0) +
  (typeIIHorizontalComponentQuotient G j V intrinsicTypeIIOppositeAxis.toLinearMap
    (fun _ hx => ⟨Submodule.zero_mem _, hx⟩)).comp (LinearMap.proj 2)

private theorem typeIIPairedHorizontalQuotient_layerHorizontalMap
    (G : DegreeRankLieFiltration L s r) (A : ℕ → Submodule ℚ (PairAlgebra L L))
    (hA : ∀ j x, x ∈ A j → ∀ i, (intrinsicTypeIIFourSlotMap (L := L)) x i ∈ G.layer j 1)
    (j : ℕ) (V : Submodule ℚ (PairAlgebra L L)) (x : A j) :
    typeIIPairedHorizontalQuotient G j V (G.layerHorizontalMap A (intrinsicTypeIIFourSlotMap (L := L)) hA j x) =
      (V ⊔ intrinsicTypeIIPairRankTwo G j).mkQ x.val := by
  let K := V ⊔ intrinsicTypeIIPairRankTwo G j
  change K.mkQ (intrinsicTypeIIAxisLieHom (intrinsicTypeIIFirstProjection x.val)) +
    K.mkQ (intrinsicTypeIIOppositeAxis (intrinsicTypeIISecondProjection x.val)) = K.mkQ x.val
  rw [← map_add]
  apply congrArg K.mkQ
  funext i
  cases i
  · change (0 : L) + intrinsicTypeIISecondProjection x.val = intrinsicTypeIISecondProjection x.val
    exact zero_add _
  · change intrinsicTypeIIFirstProjection x.val + (0 : L) = intrinsicTypeIIFirstProjection x.val
    exact add_zero _

set_option maxRecDepth 4096 in
theorem exists_typeII_bounded_horizontal_rows_with_coordinates {σ ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : DegreeRankLieFiltration L s r) (F : NilpotentLieFiltration (PairAlgebra L L) s)
    (hΦ : ∀ j x, x ∈ F.layer j → ∀ i, (intrinsicTypeIIFourSlotMap (L := L)) x i ∈ G.layer j 1)
    (A : ℕ → Submodule ℚ (PairAlgebra L L)) (hA : ∀ j, A j ≤ F.layer j)
    (b : Basis ι ℚ (PairAlgebra L L)) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) (v : κ → PairAlgebra L L) :
    let j := Finsupp.weight w α
    let K := A j ⊔ intrinsicTypeIIPairRankTwo G j
    Submodule.span ℚ (Set.range v) = K →
    ∀ {H : ℕ}, 1 ≤ H → (∀ a i, RationalHeightLE (b.repr (v a) i) H) →
    ∀ {p : ℝ}, 0 ≤ p → (Fintype.card κ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
    ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
    ∃ m : ℕ, m ≤ Fintype.card ι ∧
    ∃ row : Fin m → (Fin 4 → G.HigherHorizontal j) →ₗ[ℚ] ℚ,
    ∃ ξ : PairAlgebra L L →ₗ[ℚ] (Fin m → ℚ),
      (∀ i, G.layerHorizontalImage A (intrinsicTypeIIFourSlotMap (L := L)) (fun k x hx => hΦ k x (hA k hx)) j ≤
        LinearMap.ker (row i)) ∧
      (∀ i (z : SymbolBasisIndex w ω), RationalHeightLE
        (row i (G.projectedHorizontalSymbolCoefficient F (intrinsicTypeIIFourSlotMap (L := L)) hΦ w α (F.polynomialSymbolBasis b ω hF w z))) B) ∧
      LinearMap.ker ξ = K ∧
      LinearMap.ker (ξ.comp intrinsicTypeIIAxisLieHom.toLinearMap) = intrinsicTypeIIAxisSaturatedLayer G A j ∧
      (∀ k i, RationalHeightLE (ξ (b k) i) B) ∧
      ∀ (x : F.layer j) i, row i (G.layerHorizontalMap F.layer (intrinsicTypeIIFourSlotMap (L := L)) hΦ j x) = ξ x.val i := by
  classical
  intro j K hspan H hH hheight p hp hκ hHexp
  obtain ⟨B, hB, hBexp, m, hm, f, hf⟩ :=
    exists_submodule_quotient_basis_exp b K v hspan hH hheight hp hκ hHexp
  let qMap := typeIIPairedHorizontalQuotient G j (A j)
  let row (i : Fin m) := (f.coord i).comp qMap
  let ξ := f.equivFun.toLinearMap.comp K.mkQ
  have hrow (A' : ℕ → Submodule ℚ (PairAlgebra L L))
      (hA' : ∀ k x, x ∈ A' k → ∀ i, (intrinsicTypeIIFourSlotMap (L := L)) x i ∈ G.layer k 1)
      (x : A' j) (i : Fin m) :
      row i (G.layerHorizontalMap A' (intrinsicTypeIIFourSlotMap (L := L)) hA' j x) = ξ x.val i := by
    change f.repr (qMap (G.layerHorizontalMap A' (intrinsicTypeIIFourSlotMap (L := L)) hA' j x)) i = f.repr (K.mkQ x.val) i
    exact congrArg (fun z => f.repr z i)
      (typeIIPairedHorizontalQuotient_layerHorizontalMap G A' hA' j (A j) x)
  have hker : LinearMap.ker ξ = K := by
    ext x
    rw [LinearMap.mem_ker]
    change f.equivFun (K.mkQ x) = 0 ↔ x ∈ K
    rw [f.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero K
  have haxis : LinearMap.ker (ξ.comp intrinsicTypeIIAxisLieHom.toLinearMap) =
      intrinsicTypeIIAxisSaturatedLayer G A j := by
    rw [LinearMap.ker_comp, hker] <;> rfl
  refine ⟨B, hB, hBexp, m, hm, row, ξ, ?_, ?_, hker, haxis, (fun k i => hf i k), ?_⟩
  · intro i x hx
    obtain ⟨y, rfl⟩ := hx
    have hy : y.val ∈ LinearMap.ker ξ := by
      rw [hker]
      exact (show A j ≤ K from le_sup_left) y.property
    rw [LinearMap.mem_ker, hrow A (fun k z hz => hΦ k z (hA k hz))]
    exact congrFun (LinearMap.mem_ker.mp hy) i
  · intro i z
    by_cases hz : z.val.1 = α
    · rw [F.polynomialSymbolBasis_apply, G.projectedHorizontalSymbolCoefficient_symbol, hrow F.layer hΦ]
      change RationalHeightLE (f.repr (K.mkQ (coefficients
        ((F.adaptedMonomialBasis b ω hF w ⟨z.val, z.property.le⟩ : F.adaptedLieSubalgebra w) :
          VectorPolynomial σ ℚ (PairAlgebra L L)) α)) i) B
      rw [F.adaptedMonomialBasis_coe, coefficients_monomial]
      simpa only [hz, Finsupp.single_eq_same] using hf i z.val.2
    · rw [projectedHorizontalCoefficient_basis_eq_zero G F (intrinsicTypeIIFourSlotMap (L := L)) hΦ b ω hF w α z hz, map_zero]
      exact rationalHeightLE_zero hB
  · exact hrow F.layer hΦ

theorem typeII_projected_row_eq_ambient_coordinate {σ ι J : Type*}
    (G : DegreeRankLieFiltration L s r) (F : NilpotentLieFiltration (PairAlgebra L L) s)
    (hΦ : ∀ j x, x ∈ F.layer j → ∀ i, (intrinsicTypeIIFourSlotMap (L := L)) x i ∈ G.layer j 1)
    (b : Basis ι ℚ (PairAlgebra L L)) (ω : ι → ℕ)
    (hF : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) (ξ : PairAlgebra L L →ₗ[ℚ] (J → ℚ)) (i : J)
    (row : (Fin 4 → G.HigherHorizontal (Finsupp.weight w α)) →ₗ[ℚ] ℚ)
    (hrow : ∀ x : F.layer (Finsupp.weight w α),
      row (G.layerHorizontalMap F.layer (intrinsicTypeIIFourSlotMap (L := L)) hΦ (Finsupp.weight w α) x) = ξ x.val i)
    (p : F.realification.adaptedLieSubalgebra w) :
    projectedHorizontalRow G F (intrinsicTypeIIFourSlotMap (L := L)) hΦ w α row (F.realPolynomialSymbolMap b ω hF w p) =
      realifyCoordinateMap ξ (coefficients p.val α) i := by
  obtain ⟨x, rfl⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hF p
  rw [F.realPolynomialSymbolMap_apply, F.realAdaptedPolynomialTensor_coe,
    F.realSymbolOfPolynomial_realAdaptedPolynomialMap]
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    rw [F.realAdaptedPolynomialMap_coefficient_tmul, realifyCoordinateMap_tmul]
    let P := G.projectedHorizontalSymbolCoefficient F (intrinsicTypeIIFourSlotMap (L := L)) hΦ w α
    change (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ)
      (row.baseChange ℝ (P.baseChange ℝ (a ⊗ₜ[ℚ] F.polynomialSymbolMap w p))) = _
    simp only [LinearMap.baseChange_tmul, P, G.projectedHorizontalSymbolCoefficient_symbol,
      TensorProduct.AlgebraTensorModule.rid_tmul, Rat.smul_def, mul_comm]
    exact congrArg (fun z : ℚ => a * (z : ℝ)) (hrow ⟨coefficients p.val α, p.property α⟩)
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, Pi.add_apply, hx, hy]

end PrimeUniformity

end
