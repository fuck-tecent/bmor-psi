import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPR09

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module WronskianRatioBounds.IsEquivEdge -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

def binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_2 : Prop := ∀ (K F : Type) [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K]
  [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (b : Fin 4 → F) (X L : Γ) (mvPolynomialInProof : K),
  FourTermEighthPowers.SubMatrixRelEqCases D b → InfDetFinDimData K S.finsuppStrictBound → Nonempty S.Dir → FourTermEighthPowers.Flat S b X → FourTermEighthPowers.EtaleCoordinatesCondition_4 S b L →
  S.finsuppStrictBound (algebraMap K F mvPolynomialInProof) = L → ∃ c : K, ‖c‖ = 1 ∧ MaxMvPolynomialCondition D b mvPolynomialInProof c S.finsuppStrictBound ∧ ∀ d, MaxMvPolynomialCondition D b mvPolynomialInProof c (S.w d)

theorem univImage_27 {F : Type} [Field F] (N : ℕ) (L : List F) : (univImage N L).Finite := by
  refine ((Set.Finite.pi' fun _ : Fin L.length => Set.finite_Icc (-(N : ℤ)) N).image
    fun e => ∏ i, L.get i ^ e i).subset ?_
  rintro g ⟨e, he, rfl⟩
  exact ⟨e, fun i => abs_le.1 (he i), rfl⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F} {T T' : (F → F) → Set F}
theorem finiteIUnionToFinite (a : Fin 4 → F) : (FourTermEighthPowers.algebraMapIdentity D a).Finite := by
  refine (Set.finite_iUnion fun q : Fin 4 × Fin 4 => Set.toFinite
    ({a q.1, a q.1 ^ 8 + a q.2 ^ 8, a q.1 ^ 8 - a q.2 ^ 8, coordinateWronskian D a q.1 q.2} : Set F)).subset ?_
  rintro g ⟨i, j, h⟩
  exact Set.mem_iUnion.2 ⟨(i, j), h⟩
def finiteRoot (C : Complex 2 K F D B T) (h : ∀ δ, T' δ ⊆ T δ) : Complex 2 K F D B T' where
  V := C.V
  finite := C.finite
  root := C.root
  S := C.S
  Edge := C.Edge
  symm := C.symm
  kinds x d := (C.kinds x d).imp id (Or.imp id fun ⟨n, hn, u, a1, a2, a3, a4Impl, ackBound_2⟩ =>
    ⟨n, hn, u, a1, a2, a3, a4Impl, fun g hg => ackBound_2 g (h _ hg)⟩)
  edge e e' he := ⟨(C.edge e e' he).1, (C.edge e e' he).2.imp fun _ b => ⟨b.1, fun g hg => b.2 g (h _ hg)⟩⟩
  conn := C.conn
def coreFiniteRoot {C : Complex 2 K F D B T} (c : Core C) (h : ∀ δ, T' δ ⊆ T δ) : Core (finiteRoot C h) where
  core := c.core
  up := c.up
  toFunInvFun := c.toFunInvFun
  height := c.height
  side := c.side
  full := c.full
  marks u hu hg := by
    obtain ⟨x, d, m⟩ := c.marks u hu hg
    exact ⟨x, d, fun g hg => m.1 g (h _ hg), m.2⟩
theorem algebraMapIdentity_26 (C : Complex 2 K F D B T) (k : K) (h : ∀ δ, algebraMap K F k ∈ T δ) (x : C.V) :
    (C.S x).finsuppStrictBound (algebraMap K F k) = (C.S C.root).finsuppStrictBound (algebraMap K F k) := by
  induction C.conn x with
  | refl => rfl
  | @tail y z _ s ih =>
    obtain ⟨d, d', s⟩ := s
    obtain ⟨len, -, b⟩ := (C.edge _ _ s).2
    have b1Impl : logLeNatAbs ((C.S z).w d' (algebraMap K F k)) = logLeNatAbs ((C.S y).w d (algebraMap K F k)) -
      len * primrecSucc ((C.S y).w d (algebraMap K F k)) := (b _ (h _)).2.1
    rw [(C.S y).const, Int.cast_zero, mul_zero, sub_zero, (C.S y).size, (C.S z).size] at b1Impl
    rw [← ih]
    rcases eq_or_ne (algebraMap K F k) 0 with e | e
    · simp [e]
    · have c1 := (C.S z).finsuppStrictBound.ne_zero_iff.2 e
      have c3Impl := (C.S y).finsuppStrictBound.ne_zero_iff.2 e
      exact le_antisymm ((multiplicativeIff c1 c3Impl).2 (Or.inr ⟨b1Impl, by rw [(C.S y).hPrimrecSuccEqZero, (C.S z).hPrimrecSuccEqZero]⟩))
        ((multiplicativeIff c3Impl c1).2 (Or.inr ⟨b1Impl.symm, by rw [(C.S y).hPrimrecSuccEqZero, (C.S z).hPrimrecSuccEqZero]⟩))
def TotalDegreeCondition (D : Derivation K F F) (b : Fin 4 → F) (k : K) (w : Valuation F Γ) : Prop :=
  (∀ i j, w (coordinateWronskian D b i j) ≤ w (algebraMap K F k * b 3 ^ 2)) ∧ ∃ i j, w (algebraMap K F k * b 3 ^ 2) ≤ w (coordinateWronskian D b i j)
variable {b : Fin 4 → F} {k : K} {w w' : Valuation F Γ}
theorem TotalDegreeCondition.isomorphicImpl_2 (h : TotalDegreeCondition D b k w) (e : w'.IsEquiv w) : TotalDegreeCondition D b k w' :=
  ⟨fun i j => (e _ _).2 (h.1 i j), h.2.imp fun _ z => z.imp fun _ z => (e _ _).2 z⟩
theorem TotalDegreeCondition.maxWronskianRatio (h : TotalDegreeCondition D b k w) (h0 : b 3 ≠ 0) (h3 : w (b 3) = maxCoordinateValuation w b) : maxWronskianRatio D w b = w (algebraMap K F k) := by
  obtain ⟨h1, i, j, h2⟩ := h
  rw [FourTermSeventhPowers.maxWronskianRatio, ← h3, div_eq_iff (pow_ne_zero 2 (w.ne_zero_iff.2 h0)), ← map_pow, ← map_mul]
  exact le_antisymm (Finset.sup_le fun q _ => h1 q.1 q.2) (h2.trans
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))))
theorem TotalDegreeCondition.evalIffFilter (h : TotalDegreeCondition D b k w) (s : FourTermEighthPowers.SubMatrixRelEqCases D b) : k ≠ 0 := by
  rintro rfl
  exact s.atTopAlgebraMap 0 1 (by decide) (by simpa using h.1 0 1)
theorem existsExistsMaxScale (S : DualNumberInProof 2 K F D) (h0 : b 3 ≠ 0) : ∃ k, TotalDegreeCondition D b k S.finsuppStrictBound := by
  obtain ⟨⟨i, j⟩, h⟩ := Finite.exists_max fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2)
  obtain ⟨k, hk⟩ := S.scale (coordinateWronskian D b i j / b 3 ^ 2)
  rw [map_div₀, div_eq_iff (S.finsuppStrictBound.ne_zero_iff.2 (pow_ne_zero 2 h0)), ← map_mul] at hk
  exact ⟨k, fun i' j' => (h (i', j')).trans hk.le, i, j, hk.ge⟩
theorem powBoundInProof_53 (_h0 : b 3 ≠ 0) (h3 : w (b 3) = maxCoordinateValuation w b) (i j : Fin 4) : w (coordinateWronskian D b i j / b 3 ^ 2) ≤ maxWronskianRatio D w b := by
  rw [map_div₀, map_pow, h3, FourTermSeventhPowers.maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))) le_rfl
end

variable {K F : Type} [NormedField K] [IsUltrametricDist K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  {D : Derivation K F F}
omit [IsUltrametricDist K] in
theorem powIdentity_557 (p1 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring) (p2 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl) (S : DualNumberInProof 2 K F D) {a : Fin 4 → F} {ζ : F} {X : Γ}
    (hPowIdentity_39 : ζ ^ 8 = -1) (hs : FourTermEighthPowers.SubMatrixRelEqCases D a) (hd : Nonempty S.Dir) (hO : ∀ d, FourTermEighthPowers.PostCarrier D (S.w d) (S.δ d) a ζ X)
    {w : Valuation F Γ} (hw : w ∈ valuationInProof K (a 1 / a 3)) (he : S.finsuppStrictBound.IsEquiv w) :
    S.finsuppStrictBound (a 3) = maxCoordinateValuation S.finsuppStrictBound a ∧ maxWronskianRatio D S.finsuppStrictBound a ^ 2 = X := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have up : ∀ d i, S.w d (a i) = maxCoordinateValuation (S.w d) a → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := fun d i h => by
    obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv S.finsuppStrictBound a
    exact le_antisymm (leSupMemUnivLe_2 _ _ _) (hk ▸ lamLeB S d (h ▸ leSupMemUnivLe_2 _ _ _))
  have hValuePos_12 : ∀ m, S.finsuppStrictBound (a m) ≠ maxCoordinateValuation S.finsuppStrictBound a → ∀ d i, i ≠ m → S.w d (a i) = maxCoordinateValuation (S.w d) a := fun m h d i hi => by
    have := maxIdentity_51 hPowIdentity_39 (p1 K F D _ _ a _ X (oneStrictBound_2 S d normBoundInProof_5) hPowIdentity_39 hs (hO d)).1 i m hi
    rcases max_choice (S.w d (a i)) (S.w d (a m)) with b | b
    · exact b.symm.trans this
    · exact (h (up d m (b.symm.trans this))).elim
  have t1 : S.finsuppStrictBound (a 1) = S.finsuppStrictBound (a 3) := by
    have := he.eq_one_iff_eq_one.2 (oneIdentity_91 hw)
    rwa [map_div₀, div_eq_one_iff_eq (S.finsuppStrictBound.ne_zero_iff.2 (hs.ne 3))] at this
  have h3 : S.finsuppStrictBound (a 3) = maxCoordinateValuation S.finsuppStrictBound a := by_contra fun h => h (t1.symm.trans (up hd.some 1 (hValuePos_12 3 h _ 1 (by decide))))
  have all : ∀ m, S.finsuppStrictBound (a m) = maxCoordinateValuation S.finsuppStrictBound a := fun m => by_contra fun h => by
    obtain ⟨c, hc⟩ := S.regular (a 1 / a 3) fun d => by
      rw [map_div₀, hValuePos_12 m h d 1 (fun z => h (z ▸ t1.trans h3)), ← hValuePos_12 m h d 3 (fun z => h (z ▸ h3)),
        div_self ((S.w d).ne_zero_iff.2 (hs.ne 3))]
    have := hw.2 (Polynomial.X - Polynomial.C c)
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at this
    refine (he.lt_one_iff_lt_one.1 hc).not_ge ?_
    rw [this]
    refine le_trans ?_ (Finset.le_sup (b := 1) (by simp))
    simp
  obtain ⟨e, heImpl⟩ := valuationCondition_19 K F D S ((finiteIUnionToFinite (D := D) a).toFinset.erase 0) (Finset.notMem_erase _ _) hd
  have cmp : ∀ g ∈ FourTermEighthPowers.algebraMapIdentity D a, S.w e g = S.finsuppStrictBound g := fun g hg => by
    rcases eq_or_ne g 0 with rfl | g0Impl
    · simp
    · exact eqOrNeNeZeroIffEq S e (heImpl g (Finset.mem_erase.2 ⟨g0Impl, (Set.Finite.mem_toFinset _).2 hg⟩))
  have c1 : ∀ i, S.w e (a i) = S.finsuppStrictBound (a i) := fun i => cmp _ ⟨i, i, Or.inl rfl⟩
  have c3Impl : maxCoordinateValuation (S.w e) a = maxCoordinateValuation S.finsuppStrictBound a := by simp only [maxCoordinateValuation, c1]
  have ofNatCond : ∀ i j, S.w e (coordinateWronskian D a i j) = S.finsuppStrictBound (coordinateWronskian D a i j) := fun i j => cmp _ ⟨i, j, Or.inr (Or.inr (Or.inr rfl))⟩
  have b := (p2 K F D _ _ a _ X (oneStrictBound_2 S e normBoundInProof_5) hPowIdentity_39 hs (hO e) fun i => by rw [c1, c3Impl, all]).2.1
  simp only [maxWronskianRatio, c3Impl, ofNatCond] at b ⊢
  exact ⟨h3, b⟩
omit [IsUltrametricDist K] [IsAlgClosed K] in
theorem indepConditionGt {V : Type} [Finite V] (S : V → DualNumberInProof 2 K F D) {b : Fin 4 → F} {l : K} (W : FourTermEighthPowers.FrameGenusCondition) (hf : PairSpaceCondition D)
    (hc : IsCurveFunctionField K F) (s : FourTermEighthPowers.SubMatrixRelEqCases D b) (analyticAtInProof : l ≠ 0) (hN : ∀ x, InfDetFinDimData K (S x).finsuppStrictBound)
    (evalEqFderiv : ∀ w ∈ valuationInProof K (b 1 / b 3), ∃ x, (S x).finsuppStrictBound.IsEquiv w)
    (h : ∀ x, (∃ w ∈ valuationInProof K (b 1 / b 3), (S x).finsuppStrictBound.IsEquiv w) → (S x).finsuppStrictBound (b 3) = maxCoordinateValuation (S x).finsuppStrictBound b ∧
      (∀ i j, (S x).finsuppStrictBound (coordinateWronskian D b i j / b 3 ^ 2) ≤ (S x).finsuppStrictBound (algebraMap K F l)) ∧
      (S x).finsuppStrictBound (coordinateWronskian D b 2 0 / (b 3 ^ 2 * algebraMap K F l) - b 0 / b 3 * (b 2 / b 3)) < 1) :
    IndepCondition D (fun j => b j / b 3) l := by
  have le : ∀ g, (∀ x, (∃ w ∈ valuationInProof K (b 1 / b 3), (S x).finsuppStrictBound.IsEquiv w) → (S x).finsuppStrictBound g ≤ 1) → Le K (b 1 / b 3) g 1 :=
    fun g z => by simpa using hcInProof_2 S (c := 1) hN evalEqFderiv fun x hx => by simpa using z x hx
  refine ⟨hf, hc, divNeZeroDivPowGt s, powBoundOneBound_5 hf W (divNeZeroDivPowGt s), div_self (s.ne 3), analyticAtInProof,
    fun i j => ⟨le _ fun x hx => ?_, le _ fun x hx => ?_⟩, scaleIsEmptyOrNonempty S hN evalEqFderiv fun x hx => ?_⟩
  · rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((S x).finsuppStrictBound.ne_zero_iff.2 (s.ne 3))), (h x hx).1]
    exact leSupMemUnivLe_2 _ _ _
  · rw [natDegreeEqEval, powIdentity_229 b (s.ne 3), map_div₀,
      div_le_one₀ (zero_lt_iff.2 ((S x).finsuppStrictBound.ne_zero_iff.2 ((map_ne_zero _).2 analyticAtInProof)))]
    exact (h x hx).2.1 j i
  · rw [natDegreeEqEval, powIdentity_229 b (s.ne 3), div_div]
    exact (h x hx).2.2

theorem interCondition_2 (p1 : binaryPolynomialBinaryPolynomial_4.colIdentityMemValuationSubring) (p2 : binaryPolynomialBinaryPolynomial_4.BinaryPolynomialImpl) (sf : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist_2) (subringInProof_8 : binaryPolynomialBinaryPolynomial_4.NormedFieldIsUltrametricDist) (caImpl : binaryPolynomialBinaryPolynomial_4.SupportMonomialCondition)
    (efImpl : binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition_2) (zMod_11 : binaryPolynomialBinaryPolynomial_4.NormedFieldDerivationCondition) : InterCondition := by
  intro hR pderivInProof_11 hAnalyticAtLeMax W hP hboundInProof K F _ _ _ _ _ _ D a ζ h2 hζ hf hc hW hs
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hPowIdentity_39 : algebraMap K F ζ ^ 8 = -1 := by rw [← map_pow, hζ, map_neg, map_one]
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → Fin 4 → F, b = fun i => FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a := ⟨_, rfl⟩
  have constantCoeffEqAdd : ∀ i, FourTermEighthPowers.SubMatrixRelEqCases D (b i) := fun i => hb ▸ finCasesInProof_4 hPowIdentity_39 (D.map_algebraMap ζ) hs i
  have b0Impl : b 0 = a := by rw [hb]; rfl
  have ms := powBoundOneBound_5 hf W hs
  have hk : ∀ i, ∃ k, ∃ w ∈ valuationInProof K (b i 1 / b i 3), TotalDegreeCondition D (b i) k w := fun i => by
    obtain ⟨C, ⟨c⟩, h1, -⟩ := hW {1, b i 1 / b i 3} (fun _ => {b i 1 / b i 3}) (Set.toFinite _) fun _ => Set.toFinite _
    obtain ⟨x, hx⟩ := elimInProof_16.existsValuationCondition_2 C c (fun x => (h1 x).2) (Or.inl rfl) (Or.inr rfl) (fun _ => rfl) fun z => by
      rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul] at z
      exact (constantCoeffEqAdd i).atTopAlgebraMap 3 1 (by decide)
        ((mul_eq_zero.1 z).resolve_left (pow_ne_zero 2 (inv_ne_zero ((constantCoeffEqAdd i).ne 3))))
    obtain ⟨k, hk⟩ := existsExistsMaxScale (C.S x) ((constantCoeffEqAdd i).ne 3)
    exact ⟨k, _, hx, hk⟩
  choose k w hw hz using hk
  obtain ⟨E, submoduleZMod, hE⟩ : ∃ E : Set F, E.Finite ∧ ∀ i j l, algebraMapMvPolynomial_3 D (b i) (k i) j l ∈ E ∧ b i j / b i l ∈ E ∧
      la D a j l / algebraMap K F (k 0) ∈ E ∧ algebraMap K F (k i) ∈ E :=
    ⟨_, Set.finite_iUnion fun q : Fin 3 × Fin 4 × Fin 4 => Set.toFinite ({algebraMapMvPolynomial_3 D (b q.1) (k q.1) q.2.1 q.2.2,
      b q.1 q.2.1 / b q.1 q.2.2, la D a q.2.1 q.2.2 / algebraMap K F (k 0), algebraMap K F (k q.1)} : Set F),
      fun i j l => ⟨Set.mem_iUnion.2 ⟨(i, j, l), Or.inl rfl⟩, Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inl rfl)⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inl rfl))⟩,
        Set.mem_iUnion.2 ⟨(i, j, l), Or.inr (Or.inr (Or.inr rfl))⟩⟩⟩
  obtain ⟨C, ⟨c⟩, h1, h3, h4⟩ := hW (FourTermEighthPowers.algebraMapIdentity D a ∪ Set.range fun q : Fin 3 × Fin 4 => b q.1 q.2)
    (fun δ => FourTermEighthPowers.algebraMapIff D δ a (algebraMap K F ζ) ∪ E) ((finiteIUnionToFinite a).union (Set.finite_range _))
    fun _ => (univImage_27 _ _).union submoduleZMod
  have := C.finite
  have hN := fun x => (h1 x).2
  have evalEqFderiv := fun i => h3 (b i 1) (Or.inr ⟨(i, 1), rfl⟩) (b i 3) (Or.inr ⟨(i, 3), rfl⟩)
  have hd : ∀ x, Nonempty (C.S x).Dir := fun x => ⟨c.up x⟩
  have ce := fun i => algebraMapIdentity_26 C (k i) fun _ => Or.inr (hE i 0 0).2.2.2
  have hAlgebraMapIffNorm : ∀ x {y : K}, ‖y‖ < 1 → (C.S x).finsuppStrictBound (algebraMap K F y) < 1 := fun x y h =>
    lt_of_not_ge fun z => h.not_ge (by simpa using (hN x 1 y).1 (by simpa using z))
  have triImpl : ∀ {x y z : K}, ‖x - y‖ < 1 → ‖y - z‖ < 1 → ‖x - z‖ < 1 := fun h h' => by
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
    rwa [sub_add_sub_cancel] at this
  have sub : ∀ δ, FourTermEighthPowers.algebraMapIff D δ a (algebraMap K F ζ) ⊆ FourTermEighthPowers.algebraMapIff D δ a (algebraMap K F ζ) ∪ E :=
    fun _ => Set.subset_union_left
  obtain ⟨X, -, hO | ⟨i, L, hF⟩⟩ := hP K F D a ζ _ (finiteRoot C sub) hζ hs ms Set.subset_union_left (coreFiniteRoot c sub)
  · replace hO : ∀ x d, FourTermEighthPowers.PostCarrier D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F ζ) X := hO
    have comapIffValuation := evalEqFderiv 0
    have hw0 := hw 0
    have hz0Impl := hz 0
    have hE0 := fun j l => (hE 0 j l).2.1
    rw [b0Impl] at comapIffValuation hw0 hz0Impl hE0
    obtain ⟨y, hy⟩ := comapIffValuation _ hw0
    have hX : ∀ x, (C.S x).finsuppStrictBound (algebraMap K F (k 0)) ^ 2 = X := fun x => by
      obtain ⟨g1, g2⟩ := powIdentity_557 p1 p2 (C.S y) hPowIdentity_39 hs (hd y) (hO y) hw0 hy
      rw [ce, ← ce 0 y, ← (hz0Impl.isomorphicImpl_2 hy).maxWronskianRatio (hs.ne 3) g1, g2]
    have mv : ∀ {polynomialMvPolynomial padicValNatInProof : Fin 4 → K} {v : Valuation F Γ}, (∀ y : K, ‖y‖ < 1 → v (algebraMap K F y) < 1) →
        AlgebraMapMvPolynomialCondition D a (k 0) polynomialMvPolynomial v → (∀ i, ‖polynomialMvPolynomial i - padicValNatInProof i‖ < 1) → AlgebraMapMvPolynomialCondition D a (k 0) padicValNatInProof v := fun hvImpl h r i j hi hj => by
      convert Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h i j hi hj) (hvImpl _ (r j))) (hvImpl _ (r i)) using 2
      simp only [map_sub]; ring
    obtain ⟨⟨polynomialMvPolynomial, t3Impl, t0, tendstoGtCoeff⟩, intermediateFieldAdjoin_53⟩ := caImpl K F D _ _ C {polynomialMvPolynomial : Fin 4 → K // polynomialMvPolynomial 3 = 0 ∧ polynomialMvPolynomial 0 = polynomialMvPolynomial 1 + polynomialMvPolynomial 2 ∧ ∀ i, ‖polynomialMvPolynomial i‖ ≤ 1}
      (fun x θ => AlgebraMapMvPolynomialCondition D a (k 0) θ.1 (C.S x).finsuppStrictBound ∧ ∀ d, AlgebraMapMvPolynomialCondition D a (k 0) θ.1 ((C.S x).w d))
      (fun e θ => AlgebraMapMvPolynomialCondition D a (k 0) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ∀ i, ‖θ.1 i - θ'.1 i‖ < 1)
      ⟨fun _ _ => by simp, fun h i => by rw [norm_sub_rev]; exact h i, fun h h' i => triImpl (h i) (h' i)⟩
      (fun x _ _ h r => ⟨mv (fun _ => hAlgebraMapIffNorm x) h.1 r, fun d => mv (fun _ z => oneStrictBound_2 _ d (hAlgebraMapIffNorm x z)) (h.2 d) r⟩)
      (fun x => by
        obtain ⟨polynomialMvPolynomial, a1, a2, a3, a4Impl, ackBound_2⟩ := mvPolynomialHaveI p1 p2 K F D (C.S x) a ζ X (k 0) h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
        exact ⟨⟨polynomialMvPolynomial, a1, a2, a3⟩, ⟨a4Impl, ackBound_2⟩, ackBound_2⟩)
      fun e e' θ θ' he s s' => zMod_11 K F D _ _ C a (k 0) θ.1 θ'.1 e e' hs.ne h4 hN (fun _ i j => Or.inr (hE 0 i j).2.2.1)
        (fun _ i j => Or.inr (hE0 i j)) θ.2.2.2 θ'.2.2.2 θ.2.1 θ'.2.1 θ.2.2.1 θ'.2.2.1 (fun q hq => maxIdentity_51 hPowIdentity_39
          (p1 K F D _ _ a _ X (oneStrictBound_2 _ e'.2 normBoundInProof_5) hPowIdentity_39 hs (hO e'.1 e'.2)).1 q.1 q.2 hq) he s s'
    have go := fun x => mvPolynomialHaveI_2 p1 p2 valuationCondition_19 K F D (C.S x) a ζ X (k 0) polynomialMvPolynomial h2 hζ hs ms (hN x) (hd x) (hO x) (hX x)
      t3Impl t0 tendstoGtCoeff (intermediateFieldAdjoin_53 x).1 (intermediateFieldAdjoin_53 x).2
    obtain ⟨v, hvImpl⟩ := IsAlgClosed.exists_pow_nat_eq (polynomialMvPolynomial 2 / polynomialMvPolynomial 1) (by norm_num : 0 < 8)
    obtain ⟨g1, -, -, -, g2⟩ := go y ⟨_, hw0, hy⟩
    obtain ⟨v1, v2, -⟩ := g2 v hvImpl
    refine ⟨0, k 0 * polynomialMvPolynomial 1, indepConditionGt C.S W hf hc hs (mul_ne_zero (hz0Impl.evalIffFilter hs) fun z => by simp [z] at g1) hN comapIffValuation
      fun x hx => ⟨(go x hx).2.1 3, (go x hx).2.2.1, (go x hx).2.2.2.1⟩, Or.inl ⟨v, v1, v2, ?_, ?_⟩⟩ <;> rw [v1]
    · exact scaleIsEmptyOrNonempty C.S hN comapIffValuation fun x hx => ((go x hx).2.2.2.2 v hvImpl).2.2.1
    · exact scaleIsEmptyOrNonempty C.S hN comapIffValuation fun x hx => ((go x hx).2.2.2.2 v hvImpl).2.2.2
  · have signIdentity := subringInProof_8 K F D a ζ _ (finiteRoot C sub) X L i h2 hζ hf hc hs ms Set.subset_union_left (coreFiniteRoot c sub) hN hR pderivInProof_11 hAnalyticAtLeMax
      hF (hboundInProof K F D a ζ _ (finiteRoot C sub) hζ hs ms Set.subset_union_left (coreFiniteRoot c sub) X i L hF)
    have e : FourTermEighthPowers.evalEqZero_3 (algebraMap K F ζ) i a = b i := by rw [hb]
    rw [e] at hF signIdentity
    replace hF : ∀ x, FourTermEighthPowers.Flat (C.S x) (b i) X ∧ FourTermEighthPowers.EtaleCoordinatesCondition_4 (C.S x) (b i) L := hF
    have s := constantCoeffEqAdd i
    have q3Impl := fun x => (C.S x).finsuppStrictBound.ne_zero_iff.2 (s.ne 3)
    have subInProof_11 : ∀ x, (∃ w ∈ valuationInProof K (b i 1 / b i 3), (C.S x).finsuppStrictBound.IsEquiv w) →
        (∀ j, (C.S x).finsuppStrictBound (b i j) = maxCoordinateValuation (C.S x).finsuppStrictBound (b i)) ∧ maxWronskianRatio D (C.S x).finsuppStrictBound (b i) = L ∧
        (C.S x).finsuppStrictBound (b i 2 / b i 3 - 1) < 1 ∧ (C.S x).finsuppStrictBound (b i 0 / b i 3 - b i 1 / b i 3) < 1 := by
      rintro x ⟨w, hw, he⟩
      have t1 := he.eq_one_iff_eq_one.2 (oneIdentity_91 hw)
      rw [map_div₀, div_eq_one_iff_eq (q3Impl x)] at t1
      obtain ⟨σ, hσ, -⟩ := (hF x).1.2.2.1.1
      obtain ⟨g1, g2⟩ := powStrictBound_21 _ D _ s.ne s.eq t1 σ hσ
      have continuousLinearMapInProof := (hF x).2.1
      rw [FourTermEighthPowers.inlIdentityInr, smallerPairValuationRatio, g1 0, g1 1, g1 2, g1 3, max_self, min_self, div_self (g1 3 ▸ q3Impl x), div_one] at continuousLinearMapInProof
      exact ⟨g1, continuousLinearMapInProof, subStrictBound_6 _ normBoundInProof_5 s.ne s.eq g1 g2⟩
    obtain ⟨y, hy⟩ := evalEqFderiv i _ (hw i)
    have hL : ∀ x, (C.S x).finsuppStrictBound (algebraMap K F (k i)) = L := fun x => by
      obtain ⟨g1, g2, -⟩ := subInProof_11 y ⟨_, hw i, hy⟩
      rw [ce, ← ce i y, ← ((hz i).isomorphicImpl_2 hy).maxWronskianRatio (s.ne 3) (g1 3), g2]
    obtain ⟨⟨m, m1⟩, hm⟩ := caImpl K F D _ _ C {m : K // ‖m‖ = 1} (fun x θ => MaxMvPolynomialCondition D (b i) (k i) θ.1 (C.S x).finsuppStrictBound)
      (fun e θ => MaxMvPolynomialCondition D (b i) (k i) θ.1 ((C.S e.1).w e.2)) (fun θ θ' => ‖θ.1 - θ'.1‖ < 1)
      ⟨fun _ => by simp, fun h => by rwa [norm_sub_rev], triImpl⟩
      (fun x _ _ h r j l a1 a2 a3 a4Impl => by
        convert Valuation.map_add_lt _ (h j l a1 a2 a3 a4Impl) (hAlgebraMapIffNorm x r) using 2
        rw [map_sub]; ring)
      (fun x => by
        obtain ⟨m, a1, a2, a3⟩ := sf K F D (C.S x) (b i) X L (k i) s (hN x) (hd x) (hF x).1 (hF x).2 (hL x)
        exact ⟨⟨m, a1⟩, a2, a3⟩)
      fun e e' θ θ' he s1 s2 => efImpl K F D _ _ C (b i) (k i) θ.1 θ'.1 e e' s.ne h4 hN (fun _ j l => Or.inr (hE i j l).1)
        (fun _ j l => Or.inr (hE i j l).2.1) θ.2.le θ'.2.le he s1 s2
    have m0 : m ≠ 0 := fun z => by simp [z] at m1
    have mvPolynomialInProof := (hz i).evalIffFilter s
    refine ⟨i, k i * m, ?_⟩
    rw [e]
    refine ⟨indepConditionGt C.S W hf hc s (mul_ne_zero mvPolynomialInProof m0) hN (evalEqFderiv i) fun x hx => ?_,
      Or.inr ⟨⟨scaleIsEmptyOrNonempty C.S hN (evalEqFderiv i) fun x hx => (subInProof_11 x hx).2.2.1,
        scaleIsEmptyOrNonempty C.S hN (evalEqFderiv i) fun x hx => (subInProof_11 x hx).2.2.2⟩, signIdentity⟩⟩
    obtain ⟨g1, g2, -⟩ := subInProof_11 x hx
    have w1Impl : (C.S x).finsuppStrictBound (algebraMap K F m) = 1 := le_antisymm (by simpa using (hN x m 1).2 (by simp [m1]))
      (by simpa using (hN x 1 m).2 (by simp [m1]))
    have one : ∀ j, (C.S x).finsuppStrictBound (b i j / b i 3) = 1 := fun j => by rw [map_div₀, g1 j, ← g1 3, div_self (q3Impl x)]
    refine ⟨g1 3, fun j l => ?_, ?_⟩
    · rw [map_mul, map_mul, w1Impl, mul_one, hL, ← g2]; exact powBoundInProof_53 (s.ne 3) (g1 3) j l
    · have continuousLinearMapInProof := hm x 0 2 (Or.inl rfl) (Or.inl rfl) (by rw [g1 0, g1 1, max_self]) (by rw [g1 2, g1 3, max_self])
      have := s.ne 0; have := s.ne 2; have := s.ne 3
      have := (map_ne_zero (algebraMap K F)).2 mvPolynomialInProof; have := (map_ne_zero (algebraMap K F)).2 m0
      rw [show coordinateWronskian D (b i) 2 0 / (b i 3 ^ 2 * algebraMap K F (k i * m)) - b i 0 / b i 3 * (b i 2 / b i 3) =
        (algebraMapMvPolynomial_3 D (b i) (k i) 0 2 - algebraMap K F m) * (b i 0 / b i 3) * (b i 2 / b i 3) / algebraMap K F m by
          rw [algebraMapMvPolynomial_3, map_mul]; field_simp, map_div₀, map_mul, map_mul, one, one, w1Impl, mul_one, mul_one, div_one]
      exact continuousLinearMapInProof

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.TermT5 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

theorem powEqZero_45 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p k l w b c G i h n Q u a d : B}
    (hs : s ^ 2 + t + p ^ 2 * s - (p ^ 2 * (1 + p ^ 2 * h) * Q + k * t ^ 2 + l * 1) = (p ^ 2) ^ 2 * G)
    (hr : r ^ 2 = Q + (p ^ 2) ^ 2 * n) (hu : (1 + p ^ 2 * h) ^ 2 + u = (p ^ 2) ^ 2 * i)
    (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r) (h8Impl : (p ^ 2) ^ 8 = 0) :
    (t + (p ^ 2) ^ 2 * u * (a + p ^ 2 * d)) ^ 2 + (1 + ((p ^ 2) ^ 2 * u) ^ 2 * (1 + (p ^ 2) ^ 2 * (k + b ^ 2))) * t ^ 2 -
      ((p ^ 2) ^ 2 * u) ^ 2 * ((1 + p ^ 2 * w) ^ 2 + (p ^ 2) ^ 2 * (l + c ^ 2 + (1 + p ^ 2 * w))) *
        (1 + (p ^ 2) ^ 2 * u * a) = 0 := by
  have hd2Impl : d ^ 2 = b ^ 2 * t ^ 2 + c ^ 2 + p ^ 2 * r ^ 2 := by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero])) (d + b * t + c + p * r) * hd
  generalize p ^ 2 = f at *
  linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) f ^ 4 * u ^ 2 * ((a + 1 + t + f * (s + w) + f ^ 2) * ha + f ^ 2 * hd2Impl + f ^ 2 * hs + f ^ 3 * hr + f ^ 2 * a * hu) +
    u ^ 2 * (G + Q * h + a * c ^ 2 * u + a * f * u * w + a * h ^ 2 + a * i + a * l * u + a * u * w ^ 2 + a * u + f * n) * h8Impl
theorem eEqF {e f x : ℝ} (e0 : 0 < e) (e1 : e < 1) (pairIdentity : 0 < f) (f1 : f < 1)
    (h : x ≤ max ((e ^ 2) ^ 2) (f ^ 2 * e ^ 2)) (h1 : e ^ 3 < e ^ 2 * f → x = e ^ 2 * f)
    (h2 : e ^ 2 * f < e ^ 3 → x = e ^ 3) : e = f := by
  have p : 0 < e ^ 2 := by positivity
  have a : ∀ {u v : ℝ}, u < v → e ^ 2 * u < e ^ 2 * v := fun z => mul_lt_mul_of_pos_left z p
  rcases lt_trichotomy e f with b | b | b
  · rw [h1 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < f by nlinarith)])
      (by linarith [a (show f ^ 2 < f by nlinarith)]))).elim
  · exact b
  · rw [h2 (by linarith [a b])] at h
    exact (h.not_gt (max_lt (by linarith [a (show e ^ 2 < e by nlinarith)])
      (by linarith [a (show f ^ 2 < e by nlinarith)]))).elim

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
theorem mvPowerSeries_2.fin {C : RealDepData K t} {μ π a δ s w b c r n Q : subringInProof_32 K t} (N : mvPowerSeries_2 C μ π a δ s w b c r n Q)
    (sp : ∀ k k' m, addSubgroupLam k → addSubgroupLam k' → addSubgroupLam m → m ≠ 0 → pairedWronskianRatio ((sumIffAeval K t) * C.x' - C.x * C.t' - k * C.x * (sumIffAeval K t)) ≤ pairedWronskianRatio (μ * m) →
      pairedWronskianRatio (C.z' - k' * C.z) ≤ pairedWronskianRatio (μ * m) → ∃ j, addSubgroupLam j ∧ pairedWronskianRatio (C.p - j * C.x * C.z) ≤ pairedWronskianRatio m) :
    pairedWronskianRatio ((π ^ 2) ^ 16) = 1 / 2 ∧ pairedWronskianRatio (μ ^ 8 - 2) < 1 / 2 ∧
    (∃ k k', addSubgroupLam k ∧ addSubgroupLam k' ∧ pairedWronskianRatio (C.z ^ 8 - k * (sumIffAeval K t) ^ 8 - k') ≤ pairedWronskianRatio ((π ^ 2) ^ 28)) ∧
    (∃ j, addSubgroupLam j ∧ pairedWronskianRatio (C.p - j * C.x * C.z) ≤ pairedWronskianRatio ((π ^ 2) ^ 24)) ∧ ∃ k k', addSubgroupLam k ∧ addSubgroupLam k' ∧ pairedWronskianRatio (k - 1) < 1 ∧
      pairedWronskianRatio (k' ^ 4 - 2) < 1 / 2 ∧ pairedWronskianRatio (C.x ^ 2 + k * (sumIffAeval K t) ^ 2 - k' * C.z) ≤ pairedWronskianRatio ((π ^ 2) ^ 8) := by
  have := N.twoInProof_3; have := N.padicIntDistinct; have := N.cc; have := N.cbImpl
  have twoInProof := N.twoInProof
  have twoInProof_2 := N.twoInProof_2
  have valueNeZero_2 := N.tomatrixInProof_2.valueNeZero_2
  have toOverBaseChange := N.tomatrixInProof_2.toOverBaseChange
  have hφ : pairedWronskianRatio (π ^ 2) < 1 := (congrArg pairedWronskianRatio (pow_two π)).trans_lt ((nonnegativeBound _ _).trans_lt N.hπ)
  obtain ⟨tendstoGtAtTop, h0⟩ := powIdentity_265 μ _ a N.two
  rw [← N.hz] at h0
  obtain ⟨j, cjImpl, hj⟩ : ∃ j, addSubgroupLam j ∧ pairedWronskianRatio (C.p - j * C.x * C.z) ≤ pairedWronskianRatio (μ ^ 7) := by
    obtain ⟨b1Impl, b2Impl⟩ := N.both (m := μ * μ ^ 7) addSubgroupLam.aevalIff addSubgroupLam.aevalIff addSubgroupLam.aevalIff (by
      rw [h0, zero_mul, zero_mul, sub_zero, mul_assoc, ← pow_succ']; exact nonnegativeBound _ _)
    exact sp _ _ _ (by (repeat' with_reducible first | exact addSubgroupLam.aevalIff | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul)) (by (repeat' with_reducible first | exact addSubgroupLam.aevalIff | apply addSubgroupLam.mul)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.pow)) (pow_ne_zero 7 valueNeZero_2) b1Impl b2Impl
  obtain ⟨e, k, l, g, L, ce, matrixInProof_23, cl, hg, hL, b1Impl, b2Impl, b3Impl⟩ :=
    N.rangeEqIdeal cjImpl (hj.trans ((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeBound (μ ^ 2) (μ ^ 5))))
  have ne : pairedWronskianRatio e ^ 2 = pairedWronskianRatio μ := by
    rw [← primrecSuccNonneg_2, ← nonnegativeIdentity μ]
    refine nonnegativeIdentity_2 ?_
    rw [sub_neg_eq_add, nonnegativeIdentity]
    refine (b2Impl.trans hL).trans_lt (max_lt ((congrArg pairedWronskianRatio (pow_two μ)).trans_lt (twoInProof.valuationStrictBound_2 valueNeZero_2 N.hμ)) ?_)
    exact (congrArg pairedWronskianRatio (by ring)).trans_lt (twoInProof.valuationStrictBound_2 valueNeZero_2 ((nonnegativeBound _ (π ^ 2)).trans_lt hφ))
  have efImpl : pairedWronskianRatio e = pairedWronskianRatio (π ^ 2) := by
    have a1 : pairedWronskianRatio (μ * π ^ 2) = pairedWronskianRatio e ^ 2 * pairedWronskianRatio (π ^ 2) := by rw [twoInProof.primrecSuccNonneg_3, ne]
    refine eEqF (x := pairedWronskianRatio (μ * π ^ 2 + e ^ 3)) (nonnegativePos fun z => (nonnegativePos valueNeZero_2).ne' (by rw [← ne, z, evalEqZero_25]; norm_num))
      (lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [ne, one_pow]; exact N.hμ)) (nonnegativePos toOverBaseChange) hφ ?_ (fun z => ?_) fun z => ?_
    · rw [ne, ← primrecSuccNonneg_2, ← primrecSuccNonneg_2, ← (twoInProof_2.pow 2).primrecSuccNonneg_3]; exact b3Impl.trans hL
    · rw [← a1] at z ⊢
      exact nonnegativeIdentity_2 (by rwa [add_sub_cancel_left, primrecSuccNonneg_2])
    · rw [← a1, ← primrecSuccNonneg_2] at z
      rw [← primrecSuccNonneg_2]; exact nonnegativeIdentity_2 (by rwa [add_sub_cancel_right])
  have nm : pairedWronskianRatio μ = pairedWronskianRatio ((π ^ 2) ^ 2) := by rw [← ne, efImpl, primrecSuccNonneg_2 (π ^ 2)]
  have valuationBound : max (pairedWronskianRatio (μ ^ 2)) (pairedWronskianRatio ((π ^ 2) ^ 2 * μ)) ≤ pairedWronskianRatio (((π ^ 2) ^ 2) ^ 2) := by
    rw [(twoInProof_2.pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2 μ, primrecSuccNonneg_2 ((π ^ 2) ^ 2), nm, ← pow_two, max_self]
  replace hL := hL.trans valuationBound
  obtain ⟨η, rfl, commuteInProof_15, -⟩ := twoInProof_2.mulIdentity_10 efImpl.le
  replace commuteInProof_15 := commuteInProof_15 ce
  have hNonnegativeEqMatrixSubfield : pairedWronskianRatio η = 1 := by
    rw [twoInProof_2.primrecSuccNonneg_3] at efImpl; exact mul_left_cancel₀ (nonnegativePos toOverBaseChange).ne' (efImpl.trans (mul_one _).symm)
  obtain ⟨u, rfl, isUnitComap, -⟩ := (twoInProof_2.pow 2).mulIdentity_10 nm.le
  replace isUnitComap := isUnitComap twoInProof
  obtain ⟨G, rfl, -⟩ := (twoInProof_2.pow 2).mulIdentity_10 (nonnegativeBound_2 two_ne_zero (b1Impl.trans hL))
  obtain ⟨m, rfl, -⟩ := (twoInProof_2.pow 2).mulIdentity_10 (nonnegativeBound_2 two_ne_zero (N.hn.trans valuationBound))
  obtain ⟨i, h4, -⟩ := ((twoInProof_2.pow 2).pow 2).mulIdentity_10 (b2Impl.trans hL)
  obtain ⟨x, hx, -⟩ := ((twoInProof_2.pow 2).pow 2).mulIdentity_10 (b3Impl.trans hL)
  replace h4 : η ^ 2 + u = (π ^ 2) ^ 2 * i := mul_left_cancel₀ (pow_ne_zero 2 toOverBaseChange) (by linear_combination h4)
  replace hx : u + η ^ 3 = π ^ 2 * x := mul_left_cancel₀ (pow_ne_zero 3 toOverBaseChange) (by linear_combination hx)
  obtain ⟨h, hη, -⟩ := twoInProof_2.mulIdentity_10 (g := η - 1) (by
    have := nonnegativeBound (π ^ 2) (x - π ^ 2 * i)
    rwa [show π ^ 2 * (x - π ^ 2 * i) = η ^ 2 * (η - 1) by linear_combination h4 - hx, (commuteInProof_15.pow 2).primrecSuccNonneg_3, primrecSuccNonneg_2 η, hNonnegativeEqMatrixSubfield,
      one_pow, one_mul] at this)
  obtain rfl : η = 1 + π ^ 2 * h := by linear_combination hη
  obtain ⟨R, -⟩ := C.red [] trivial
  have powIdentity_6 : ∀ v, R.ρ v u = 1 := fun v => by
    have := congrArg (R.ρ v) h4
    simp only [map_add, map_mul, map_pow, map_one] at this
    rw [R.z N.hπ] at this
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, neg_zero])) this
  have mulMemOfReal : ∀ {y z : subringInProof_32 K t}, y = 2 * z → (∀ v, R.ρ v z = 0) → pairedWronskianRatio y < 1 / 2 := fun a1 a2 =>
    ((congrArg pairedWronskianRatio a1).trans_lt ((addSubgroupLam.contDiffAtEqFderiv_2 2).valuationStrictBound_2 C.valueNeZero_38 ((R.ker _).2 a2))).trans_eq C.n2Impl
  obtain ⟨k1Impl, k2Impl, c1, hAddEqBy, hβ⟩ : ∃ k1Impl k2Impl, addSubgroupLam k1Impl ∧ addSubgroupLam k2Impl ∧ pairedWronskianRatio (C.z ^ 8 - ((π ^ 2) ^ 2 * u) ^ 8 * k1Impl * (sumIffAeval K t) ^ 8 -
      (1 + ((π ^ 2) ^ 2 * u) ^ 8 * k2Impl)) ≤ pairedWronskianRatio ((π ^ 2) ^ 28) := by
    refine ⟨1 + (π ^ 2) ^ 8 * k ^ 4, (1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4), by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow), by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow), ?_⟩
    obtain ⟨B, _, ψ, g1, hψ⟩ := nonnegativeBound_8 ((π ^ 2) ^ 12)
    obtain ⟨W, hW, -⟩ := (twoInProof_2.pow 12).mulIdentity_10 (hψ (a ^ 8 + (π ^ 2) ^ 8 * a ^ 4 - (1 + (π ^ 2) ^ 8 * k ^ 4) * (sumIffAeval K t) ^ 8 -
      ((1 + π ^ 2 * w) ^ 8 + (π ^ 2) ^ 8 * ((1 + π ^ 2 * w) ^ 4 + l ^ 4))) (by
        have a0 := congrArg ψ N.two
        have a1 := congrArg (fun y => ψ y ^ 4) (show s ^ 2 + (sumIffAeval K t) + π ^ 2 * s =
          k * (sumIffAeval K t) ^ 2 + l + π ^ 2 * ((1 + π ^ 2 * h) * Q + π ^ 2 * G) by linear_combination hg)
        rw [show a = (sumIffAeval K t) + (1 + π ^ 2 * w) + π ^ 2 * s by linear_combination N.ha]
        generalize (1 + π ^ 2 * h) * Q + π ^ 2 * G = y at a1
        generalize 1 + π ^ 2 * w = z
        simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at g1 a0 a1 ⊢
        have two : (2 : B) = 0 := by linear_combination a0 + ψ u ^ 4 * ψ π ^ 8 * g1
        linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) ψ π ^ 16 * a1 + ψ y ^ 4 * g1))
    exact (congrArg pairedWronskianRatio (by linear_combination h0 + ((π ^ 2) ^ 2 * u) ^ 8 * hW)).trans_le
      (nonnegativeBound _ (u ^ 8 * (W + (π ^ 2) ^ 8 * u ^ 2 * tendstoGtAtTop)))
  have derivativeInProof_2 : pairedWronskianRatio u = 1 := le_antisymm (succGt _) (le_of_not_gt fun z => one_ne_zero ((powIdentity_6 R.root).symm.trans (R.z z _)))
  refine ⟨?_, mulMemOfReal (z := u ^ 4 - 1) (by linear_combination -u ^ 4 * N.two) fun v => ?_,
    ⟨_, _, (twoInProof.pow 8).mul c1, addSubgroupLam.ackMembership.add ((twoInProof.pow 8).mul hAddEqBy), hβ⟩, ?_,
    1 + ((π ^ 2) ^ 2 * u) ^ 2 * (1 + (π ^ 2) ^ 2 * (k + b ^ 2)),
    ((π ^ 2) ^ 2 * u) ^ 2 * ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))), by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow), by (repeat' with_reducible first | assumption | exact addSubgroupLam.ackMembership | apply addSubgroupLam.add | apply addSubgroupLam.mul | apply addSubgroupLam.pow), ?_, ?_, ?_⟩
  · rw [← C.n2Impl, show (2 : subringInProof_32 K t) = u ^ 4 * (π ^ 2) ^ 16 by linear_combination N.two, (isUnitComap.pow 4).primrecSuccNonneg_3, primrecSuccNonneg_2 u, derivativeInProof_2,
      one_pow, one_mul]
  · rw [map_sub, map_pow, powIdentity_6, map_one, one_pow, sub_self]
  · obtain ⟨W, hW, -⟩ := (twoInProof_2.pow 28).mulIdentity_10 hβ
    obtain ⟨V, hV, -⟩ := (twoInProof.pow 7).mulIdentity_10 hj
    obtain ⟨b1Impl, b2Impl⟩ := N.both (m := (π ^ 2) ^ 28) ((twoInProof.pow 8).mul c1) ((twoInProof.pow 8).mul hAddEqBy) cjImpl
      ((congrArg pairedWronskianRatio (by linear_combination C.p * hW + ((π ^ 2) ^ 2 * u) ^ 8 * (k1Impl * (sumIffAeval K t) ^ 8 + k2Impl) * hV)).trans_le
        (nonnegativeBound _ (W * C.p + (π ^ 2) ^ 2 * u ^ 15 * (k1Impl * (sumIffAeval K t) ^ 8 + k2Impl) * V)))
    have e : pairedWronskianRatio ((π ^ 2) ^ 28) = pairedWronskianRatio ((π ^ 2) ^ 2 * u * (π ^ 2) ^ 26) := by
      rw [show (π ^ 2) ^ 2 * u * (π ^ 2) ^ 26 = u * (π ^ 2) ^ 28 by ring, isUnitComap.primrecSuccNonneg_3, derivativeInProof_2, one_mul]
    obtain ⟨j', coreCondition_6, hj'⟩ := sp _ _ _ (by (repeat' with_reducible first | assumption | apply addSubgroupLam.existsCharZeroIsAlgClosed | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.pow)) (pow_ne_zero 26 toOverBaseChange) (b1Impl.trans e.le) (b2Impl.trans e.le)
    exact ⟨j', coreCondition_6, hj'.trans ((congrArg pairedWronskianRatio (by ring)).trans_le (nonnegativeBound ((π ^ 2) ^ 24) ((π ^ 2) ^ 2)))⟩
  · rw [add_sub_cancel_left, pow_two ((π ^ 2) ^ 2 * u), mul_assoc]; exact (nonnegativeBound _ _).trans_lt N.hμ
  · have a1 : ∀ v, R.ρ v ((1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w))) = 1 := fun v => by
      simp only [map_add, map_mul, map_pow, map_one]
      rw [R.z N.hπ]; ring
    generalize (1 + π ^ 2 * w) ^ 2 + (π ^ 2) ^ 2 * (l + c ^ 2 + (1 + π ^ 2 * w)) = y at a1
    exact mulMemOfReal (z := u ^ 4 * y ^ 4 - 1) (by linear_combination -u ^ 4 * y ^ 4 * N.two) fun v => by
      rw [map_sub, map_mul, map_pow, map_pow, powIdentity_6, a1, map_one]; ring
  · obtain ⟨B, _, ψ, g1, hψ⟩ := nonnegativeBound_8 ((π ^ 2) ^ 8)
    refine hψ _ ?_
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ hg
    have a2 := congrArg ψ N.hr
    have a3 := congrArg ψ h4
    have a4Impl := congrArg ψ N.ha
    have ackBound_2 := congrArg ψ N.hd
    rw [N.hx, N.hz]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at g1 a0 a1 a2 a3 a4Impl ackBound_2 ⊢
    exact powEqZero_45 (by rw [a0, g1, mul_zero]) a1 a2 a3 a4Impl ackBound_2 g1

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module WronskianRatioBounds.InjectiveGt -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers.InvMemClassProdEqMulTheory
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem mulMemUnivImage_2 {L : List F} {N : ℕ} (hN : 1 ≤ N) {x y : F} (hx : x ∈ L)
    (hy : y ∈ L) : x * y⁻¹ ∈ univImage N L := by
  by_cases hxy : x = y
  · subst hxy
    by_cases h0 : x = 0
    · subst h0
      obtain ⟨k, hk⟩ := List.mem_iff_get.1 hx
      refine ⟨Pi.single k 1, fun i => ?_, ?_⟩
      · by_cases h : i = k
        · subst h; simpa using (show (1 : ℤ) ≤ N by exact_mod_cast hN)
        · simp [h]
      · rw [Finset.prod_eq_single k]
        · simpa using hk.symm
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ k) h
    · rw [mul_inv_cancel₀ h0]
      exact ⟨0, fun i => by simp, by simp⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hx
  obtain ⟨l, rfl⟩ := List.mem_iff_get.1 hy
  have existsDenCast : k ≠ l := fun h => hxy (by rw [h])
  refine ⟨fun i => if i = k then 1 else if i = l then -1 else 0, fun i => ?_, ?_⟩
  · have : (1 : ℤ) ≤ N := by exact_mod_cast hN
    show |(if i = k then (1 : ℤ) else if i = l then -1 else 0)| ≤ N
    split_ifs <;> simp <;> omega
  · rw [Finset.prod_eq_mul k l existsDenCast]
    · simp [existsDenCast.symm]
    · intro c _ hc; simp [hc.1, hc.2]
    · intro h; exact absurd (Finset.mem_univ k) h
    · intro h; exact absurd (Finset.mem_univ l) h

variable {u : Valuation F Γ}

theorem algebraMapEqOne_4 (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 := by
  have e : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 (by simpa using hc)
  have a := hu.1 (algebraMap K F c)
  have b := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
  rw [← hx] at a b ⊢
  simp [logLeNatAbs, primrecSucc] at a b
  have : x = 1 := by
    apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
  simp [this]

theorem valueEqZero_15 : logLeNatAbs (1 : Γ) = 0 := by simp [logLeNatAbs]; rfl
theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by simp [primrecSucc]; rfl

theorem primrecSuccPos (hu : PlaceImpl K u) {g : F} (hg : g ≠ 0) (h : u g < 1) : 0 < primrecSucc (u g) := by
  have ne : u g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  by_contra b
  push Not at b
  have : (1 : Γ) ≤ u g := (multiplicativeIff one_ne_zero ne).2 (Or.inr ⟨by rw [valueEqZero_15, hu.1 g], by rw [normRightCongrRight]; exact b⟩)
  exact h.not_ge this

theorem primrecSuccNeg (hu : PlaceImpl K u) {g : F} (hg : g ≠ 0) (h : 1 < u g) : primrecSucc (u g) < 0 := by
  have ne : u g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  by_contra b
  push Not at b
  have : u g ≤ 1 := (multiplicativeIff ne one_ne_zero).2 (Or.inr ⟨by rw [valueEqZero_15, hu.1 g], by rw [normRightCongrRight]; exact b⟩)
  exact h.not_ge this

theorem placeLtOne_2 {D : Derivation K F F} (hD : PairSpaceCondition D) {x y : F} (hy : y ≠ 0) (hm : x * D y - y * D x ≠ 0) :
    ∃ u : Valuation F Γ, PlaceImpl K u ∧ u (x / y) < 1 := by
  by_contra h
  push Not at h
  have hx : x ≠ 0 := by rintro rfl; exact hm (by simp)
  obtain ⟨c, hc⟩ := hD.const (y / x) fun u hu => calc
    u (y / x) = u (y / x) * 1 := (mul_one _).symm
    _ ≤ u (y / x) * u (x / y) := mul_le_mul' le_rfl (h u hu)
    _ = u (y / x * (x / y)) := (map_mul _ _ _).symm
    _ = 1 := by rw [div_mul_div_comm, mul_comm y x, div_self (mul_ne_zero hx hy), map_one]
  have e : y = algebraMap K F c * x := by rw [← hc, div_mul_cancel₀ y hx]
  apply hm
  rw [e, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  ring

theorem injectiveGt [IsAlgClosed K] (hC : IsCurveFunctionField K F) (hu : PlaceImpl K u) {g : F} (hg0 : g ≠ 0) (hg : u g < 1)
    {y : F} (hy : u y ≤ 1) : ∃ c : K, u (y - algebraMap K F c) < 1 := by
  obtain ⟨⟨t0, ht0Impl, hfd⟩, halImpl⟩ := hC
  have hk : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := fun c hc => algebraMapEqOne_4 hu hc
  have tr : ∀ s : F, (∃ c : K, s = t0 - algebraMap K F c) ∨ s = t0⁻¹ → Transcendental K s := by
    rintro s hs ha
    obtain ⟨c', hc'⟩ := halImpl s ha
    rcases hs with ⟨c, rfl⟩ | rfl
    · exact ht0Impl (by
        rw [show t0 = algebraMap K F (c' + c) by rw [map_add, hc', sub_add_cancel]]
        exact isAlgebraic_algebraMap _)
    · exact ht0Impl (by
        rw [show t0 = algebraMap K F c'⁻¹ by rw [map_inv₀, hc', inv_inv]]
        exact isAlgebraic_algebraMap _)
  by_cases A : ∃ c0 : K, u (t0 - algebraMap K F c0) < 1
  · obtain ⟨c0, h1⟩ := A
    have e : K⟮t0 - algebraMap K F c0⟯ = K⟮t0⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        exact sub_mem (mem_adjoin_simple_self K t0) (IntermediateField.algebraMap_mem _ c0)
      · rw [adjoin_simple_le_iff]
        have := AddMemClass.add_mem (mem_adjoin_simple_self K (t0 - algebraMap K F c0)) (IntermediateField.algebraMap_mem K⟮t0 - algebraMap K F c0⟯ c0)
        rwa [sub_add_cancel] at this
    have : FiniteDimensional K⟮t0 - algebraMap K F c0⟯ F := e ▸ hfd
    exact algebraMapLtOne_2 u hk (tr _ (Or.inl ⟨c0, rfl⟩)) h1 hy
  by_cases B : 1 < u t0
  · have hT0NeIsAlgebraicZero : t0 ≠ 0 := fun z => ht0Impl (z ▸ isAlgebraic_zero)
    have h1 : u t0⁻¹ < 1 := by
      rw [map_inv₀]
      have p : 0 < u t0 := zero_lt_one.trans B
      calc (u t0)⁻¹ = (u t0)⁻¹ * 1 := (mul_one _).symm
        _ < (u t0)⁻¹ * u t0 := mul_lt_mul_of_pos_left B (inv_pos.2 p)
        _ = 1 := inv_mul_cancel₀ p.ne'
    have e : K⟮t0⁻¹⟯ = K⟮t0⟯ := by
      apply le_antisymm
      · rw [adjoin_simple_le_iff]; exact InvMemClass.inv_mem (mem_adjoin_simple_self K t0)
      · rw [adjoin_simple_le_iff]
        have := InvMemClass.inv_mem (mem_adjoin_simple_self K t0⁻¹)
        rwa [inv_inv] at this
    have : FiniteDimensional K⟮t0⁻¹⟯ F := e ▸ hfd
    exact algebraMapLtOne_2 u hk (tr _ (Or.inr rfl)) h1 hy
  push Not at A B
  exfalso
  have hallImpl : ∀ c : K, u (t0 - algebraMap K F c) = 1 := fun c => le_antisymm (u.map_sub_le B (by
    rcases eq_or_ne c 0 with rfl | e
    · simp
    · exact (hk c e).le)) (A c)
  have aevalEqEvalEval : ∀ P : K[X], P ≠ 0 → u (aeval t0 P) = 1 := fun P h0 => cNeValuation u hk hallImpl _ P h0 rfl
  have hE : ∀ e : K⟮t0⟯, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K (e : F)).1 e.2
    have e0 : (e : F) ≠ 0 := fun z => he (Subtype.ext z)
    have tendstoGtAtTop : aeval t0 r ≠ 0 := fun z => e0 (by rw [hrs, z, zero_div])
    have s0 : aeval t0 s ≠ 0 := fun z => e0 (by rw [hrs, z, div_zero])
    rw [hrs, map_div₀, aevalEqEvalEval r (fun z => tendstoGtAtTop (by rw [z, map_zero])), aevalEqEvalEval s (fun z => s0 (by rw [z, map_zero])), div_one]
  have hI : IsIntegral K⟮t0⟯ g := Algebra.IsIntegral.isIntegral g
  have c0 := minpoly.coeff_zero_ne_zero hI hg0
  have ev := minpoly.aeval K⟮t0⟯ g
  rw [aeval_eq_sum_range, Finset.sum_range_succ'] at ev
  have hlt : u (∑ i ∈ Finset.range (minpoly K⟮t0⟯ g).natDegree,
      (minpoly K⟮t0⟯ g).coeff (i + 1) • g ^ (i + 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    have hc : u (algebraMap K⟮t0⟯ F ((minpoly K⟮t0⟯ g).coeff (i + 1))) ≤ 1 := by
      rcases eq_or_ne ((minpoly K⟮t0⟯ g).coeff (i + 1)) 0 with z | z
      · rw [z, map_zero, map_zero]; exact zero_le_one
      · exact (hE _ z).le
    have hp : u g ^ (i + 1) < 1 := by
      rw [pow_succ]; exact (mul_le_mul' (pow_le_one' hg.le i) le_rfl).trans_lt (by rwa [one_mul])
    exact (mul_le_mul' hc le_rfl).trans_lt (by rwa [one_mul])
  have h0 : u (algebraMap K⟮t0⟯ F ((minpoly K⟮t0⟯ g).coeff 0)) = 1 := hE _ c0
  rw [pow_zero, Algebra.smul_def, mul_one] at ev
  rw [eq_neg_of_add_eq_zero_right ev, Valuation.map_neg] at h0
  exact hlt.ne h0

end Arithmetic.TwoAdicEighthPowers.InvMemClassProdEqMulTheory
end
end

/- Source module TwoAdicResidueFields.IndepConditionNormZero -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers.elimInProof_16 Arithmetic.TwoAdicEighthPowers.StdElimCondition Arithmetic.TwoAdicEighthPowers.SupportMonomialCondition_2 Arithmetic.TwoAdicEighthPowers.AlgEtaleCoordinatesCondition Arithmetic.TwoAdicEighthPowers.ArithmeticBoundConditionCondition

set_option maxHeartbeats 600000 in
theorem indepConditionNormZero : ForAllDataIndepConditionCondition := by
  intro K F _ _ _ _ _ _ D a la h2
  show SubringOrderExponentTestData D → IndepCondition D a la → SubReadSurjReadData D a la
  intro hW hs G μ κ π y0Impl y1Impl hG hμ hμ1 hsi hAlgebraMapNeMapPow hκ hy0 hy1 hslImpl
  have hπ : π ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hκ
    nlinarith [norm_nonneg (2 * κ), sq_nonneg μ]
  have hD : D (a 1) ≠ 0 := by
    have := hs.bindEqAdd.atTopAlgebraMap 1 3 (by decide)
    intro h; apply this
    rw [coordinateWronskian, hs.one, Derivation.map_one_eq_zero, h]; ring
  have ht0Impl : a 1 ≠ 0 := hs.bindEqAdd.ne 1
  let Y : (F → F) → F := fun δ => (algebraMap K F κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 3 / algebraMap K F la - y0Impl) / algebraMap K F π
  let Y' : (F → F) → F := fun δ =>
    (-(algebraMap K F κ * SubgroupMemPtsMulActionEquivMapOf.scaledDifferentialMinor D δ a 1) / (a 1 * algebraMap K F la) - y1Impl) / algebraMap K F π
  let base : Set F := {1, a 1, y0Impl, y1Impl} ∪ Set.range a ∪ Set.range (fun ijImpl : Fin 4 × Fin 4 => natDegreeEqEval D a la ijImpl.1 ijImpl.2) ∪
    Prod.snd '' G
  let algebraMapIff : (F → F) → Set F := fun δ => {a 1, (a 1)⁻¹, algebraMap K F (8 * κ / π), Y δ, Y' δ, Y δ / 1 ^ 3,
    Y' δ / 1 ^ 3, Y δ / a 1 ^ 3, Y' δ / a 1 ^ 3} ∪ Set.range a ∪
    Set.range (fun ijImpl : Fin 4 × Fin 4 => natDegreeEqEval D a la ijImpl.1 ijImpl.2) ∪ Prod.snd '' G ∪ (fun s : ℕ × F => s.2 / a 1 ^ s.1) '' G
  have hbf : base.Finite :=
    (((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)
  have htf : ∀ δ, (algebraMapIff δ).Finite := fun δ =>
    ((((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_range _)).union (hG.image _)).union (hG.image _)
  obtain ⟨C, ⟨core⟩, hcnImpl, hcov, hlast⟩ := hW base algebraMapIff hbf htf
  have hN : ∀ x, InfDetFinDimData K (C.S x).finsuppStrictBound := fun x => (hcnImpl x).2
  have hc : ∀ x, LevelSeven.PrimrecSuccBaseCondition (C.S x) ∅ := fun x => (hcnImpl x).1
  have h1 : (1 : F) ∈ base := by simp [base]
  have ha1Impl : a 1 ∈ base := by simp [base]
  have hab : ∀ i, a i ∈ base := fun i => by simp [base]
  have hpb : ∀ i j, natDegreeEqEval D a la i j ∈ base := fun i j => Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have hyb : y0Impl ∈ base ∧ y1Impl ∈ base := ⟨by simp [base], by simp [base]⟩
  have hBaseMembership : ∀ s ∈ G, s.2 ∈ base := fun s hs => Or.inr ⟨s, hs, rfl⟩
  have tendstoFilter_6 : ∀ δ, a 1 ∈ algebraMapIff δ ∧ (a 1)⁻¹ ∈ algebraMapIff δ := fun δ => ⟨by simp [algebraMapIff], by simp [algebraMapIff]⟩
  have hcov' : ∀ w ∈ valuationInProof K (a 1), ∃ x, (C.S x).finsuppStrictBound.IsEquiv w := fun w hw =>
    hcov (a 1) ha1Impl 1 h1 w (by rwa [div_one])
  obtain ⟨x0, hx0⟩ := existsValuationCondition_2 C core hN h1 ha1Impl (fun δ => (tendstoFilter_6 δ).1) hD
  obtain ⟨θ, hθ, hF, hF'⟩ : ∃ θ < 0, FamImpl C Y (a 1) 3 θ ∧ FamImpl C Y' (a 1) 3 θ :=
    EdgeEdgeTheory.famGt_13 C core hN hs h2 hμ hκ hπ hy0 hy1 h1 hab hpb hyb fun δ =>
      ⟨(tendstoFilter_6 δ).1, (tendstoFilter_6 δ).2, by simp [algebraMapIff], fun i => Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))),
        fun i j => Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩)), by simp [algebraMapIff, Y], by simp [algebraMapIff, Y']⟩
  have hflatImpl : ∀ z : C.V, ¬ ValuationCondition_21 C (a 1) z → logLeNatAbs ((C.S z).finsuppStrictBound (a 1)) = 0 → ∀ d, primrecSucc ((C.S z).w d (a 1)) = 0 :=
    fun z hz h0 d => by rw [flat (C.S z) ht0Impl (fun ⟨p, q⟩ => hz (valuationInProof_8 _ (hN z) p q)) h0 d, normRightCongrRight]
  have hsG : ∀ x, ValuationCondition_21 C (a 1) x → (C.S x).finsuppStrictBound (a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0) ≤ 1 := by
    intro x hx
    have L := LastcLtIffLtOfLeIffLeTheory.algebraMapMemEval (C.S x) hx hs h2 hμ hμ1 hsi hAlgebraMapNeMapPow hκ hπ y0Impl y1Impl
    have hs1 : (C.S x).finsuppStrictBound ((algebraMap K F κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) /
        algebraMap K F π) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hπ)))]
      exact hslImpl _ hx π le_rfl
    rw [show a 1 ^ 7 * Y (C.S x).δ0 + Y' (C.S x).δ0 =
      (algebraMap K F κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / algebraMap K F π -
      ((algebraMap K F κ * eeImpl a ^ 2 * natDegreeEqEval D a la 0 2 / 2 - a 1 ^ 7 * y0Impl - y1Impl) / algebraMap K F π -
        a 1 ^ 7 * Y (C.S x).δ0 - Y' (C.S x).δ0) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hs1 L.le)
  have hb := submoduleBound_50 hF hF' hθ ht0Impl ha1Impl hflatImpl hx0 hsG
  refine ⟨fieldIdentity hc hcov' ⟨x0, hx0⟩, completionIdentityGt core hN hc hcov' ⟨x0, hx0⟩ G hD h1 ha1Impl hBaseMembership
    (fun δ => ⟨(tendstoFilter_6 δ).1, (tendstoFilter_6 δ).2, fun s hs => ⟨Or.inl (Or.inr ⟨s, hs, rfl⟩), Or.inr ⟨s, hs, rfl⟩⟩⟩) hlast,
    fun x => Y (C.S x.1).δ0, fun x => Y' (C.S x.1).δ0,
    elimGtSubmodule hN hc hcov' ⟨x0, hx0⟩ hF hθ ht0Impl ha1Impl (fun δ => by simp [algebraMapIff]) (fun δ => by simp [algebraMapIff])
      (fun z => (hb z).1) hlast,
    elimGtSubmodule hN hc hcov' ⟨x0, hx0⟩ hF' hθ ht0Impl ha1Impl (fun δ => by simp [algebraMapIff]) (fun δ => by simp [algebraMapIff])
      (fun z => (hb z).2) hlast,
    fun x => LastcLtIffLtOfLeIffLeTheory.algebraMapMemEval (C.S x.1) x.2 hs h2 hμ hμ1 hsi hAlgebraMapNeMapPow hκ hπ y0Impl y1Impl⟩

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.UEqPow -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ}

theorem uEqPow {t s s' y y' u u' : κ} (ht : t ∉ G.C) (hs : G.H t 1 s) (hs' : G.H t 1 s')
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (hDLeG : s ^ 2 + s = s' ^ 2 + s' * t)
    (e1 : (s + s' * t) ^ 4 * t = t ^ 7 * y + y')
    (e2 : (s ^ 2 + s) ^ 4 * t = t ^ 7 * u + u') :
    ∃ isNonarchimedeanFactorial ∈ G.C, u = isNonarchimedeanFactorial ^ 2 * t ^ 2 ∧ (s ^ 2 + s) ^ 4 = isNonarchimedeanFactorial ^ 2 * (1 + t) ^ 8 := by
  have two := G.two
  obtain ⟨hy2, hy1, -⟩ := low (g := (s + s' * t) ^ 4) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) hy hy' e1
  obtain ⟨hu2, hu1, -⟩ := low (g := (s ^ 2 + s) ^ 4) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | apply submoduleCompletion.H.add | apply submoduleCompletion.H.pow)); decide)) hu hu' e2
  have hka : G.H t 0 (s' ^ 4 + t ^ 2 * y) := equivEqZero (topInProof_8 4) (show G.H t 4 (s' ^ 4 + t ^ 2 * y) by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (show G.H t (4 + 0) (s ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | apply submoduleCompletion.H.add | apply submoduleCompletion.H.pow)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero])) two)
  have e3Impl : u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 = 0 := aevalIff ht (topInProof_8 6)
    (show G.H t 2 (u + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2) by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (show G.H t 4 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + ((s + s' * t) ^ 4 + t ^ 6 * y) ^ 2 +
      (s' ^ 4 + t ^ 2 * y) * t ^ 4 + ((s + s' * t) ^ 4 + t ^ 6 * y)) by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero])) two) (by norm_num)
  have hUEqTwo : u = (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 2 := by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) e3Impl
  have e4 := aevalIff ht (topInProof_8 4) (x := y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4)
    (show G.H t 8 (y ^ 2 + (s' ^ 4 + t ^ 2 * y) + t ^ 2 * y + (s' ^ 4 + t ^ 2 * y) ^ 2 * t ^ 4) by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (show G.H t 2 (((s ^ 2 + s) ^ 4 + t ^ 6 * u) + (s' ^ 4 + t ^ 2 * y) ^ 2) by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | apply submoduleCompletion.H.add | apply submoduleCompletion.H.pow)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) t ^ 6 * hUEqTwo + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * hDLeG) (by norm_num)
  refine ⟨s' ^ 4 + t ^ 2 * y, H.toC hka, hUEqTwo, ?_⟩
  linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) t ^ 4 * e4 + ((s ^ 2 + s) ^ 3 + (s ^ 2 + s) ^ 2 * (s' ^ 2 + s' * t) +
      (s ^ 2 + s) * (s' ^ 2 + s' * t) ^ 2 + (s' ^ 2 + s' * t) ^ 3) * hDLeG
end submoduleCompletion

end Arithmetic.TwoAdicEighthPowers
end
end

/- Source module TwoAdicOcticApproximation.TermT2 -/
section
noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

theorem powIdentity_686 {B : Type} [CommRing B] (m s t : B) (h : 2 = m ^ 4 * 1 ^ 8) :
    ∃ W, (t + m * s) ^ 8 - t ^ 8 = m ^ 8 * ((s ^ 2 + s * t) ^ 4 + m ^ 2 * s ^ 2 * t ^ 6 + m ^ 4 * W) :=
  ⟨m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 17 * s ^ 4 * t ^ 4 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
    7 * m ^ 2 * s ^ 6 * t ^ 2 + m ^ 7 * s ^ 7 * t - (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3), by
    linear_combination ((m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
      m ^ 7 * s ^ 7 * t) * (4 + 2 * m ^ 4 + m ^ 8) + (m ^ 2 * s ^ 2 * t ^ 6 + 17 * m ^ 4 * s ^ 4 * t ^ 4 +
      7 * m ^ 6 * s ^ 6 * t ^ 2) * (2 + m ^ 4) + m ^ 4 * s ^ 4 * t ^ 4 -
      m ^ 8 * (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3)) * h⟩
theorem powIdentity_664 {B : Type} [CommRing B] (two : (2 : B) = 0) {m s r t k l y G i h n N : B}
    (h1 : s ^ 2 + s = k * t ^ 2 + l + y * G) (h2 : (r ^ 2 + r * t) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * t ^ 3) = m ^ 2 * n)
    (h3 : k ^ 2 + l ^ 2 = y ^ 2 * i) (h4 : m = y ^ 2 * h) (hN : N = (t + m * r) * (1 + m * s)) (g1 : y ^ 2 * m = 0)
    (g2 : m ^ 2 = 0) : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 * N =
      y ^ 2 * (i * t ^ 5 + (1 + t) ^ 4 * G ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5)) +
      t ^ 7 * (r ^ 2 + k ^ 2 * t * N + m * (r ^ 2 * s + r * t)) + (s ^ 2 * t + l ^ 2 * N + m * s ^ 2 * r) := by
  have a1 : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 = s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) +
      k ^ 2 * t ^ 8 + l ^ 2 + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) := by
    linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) (1 + t) ^ 4 * (s ^ 2 + s + k * t ^ 2 + l + y * G) * h1 + t ^ 4 * h2 + t ^ 4 * h3 +
      (t ^ 4 * n + m ^ 2 * ((r + s) * s) ^ 4) * g2
  have a2 : N = t + m * (s * t + r) := by linear_combination hN + r * s * g2
  rw [a1]
  linear_combination (s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2)) * a2 +
    (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) * h4 + (s * t + r) * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) * g1 +
    (s * t + r) * t ^ 4 * (s + r * t ^ 3) * g2
theorem submoduleCompletion.hEqPow {κ : Type} [Field κ] {G : submoduleCompletion κ} {t s r k i h g y y' u u' : κ} (ht : t ∉ G.C) (hk : k ∈ G.C)
    (mvPolynomialInProof : k ≠ 0) (hi : i ∈ G.C) (hh' : h ∈ G.C) (hs : G.H t 1 s) (hr : G.H t 1 r) (hg : G.H t 2 g) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u') (mvPolynomialSubring : s ^ 2 + s = k * (1 + t) ^ 2)
    (_erImpl : r ^ 2 + r * t = k * (1 + t) ^ 2)
    (e1 : i * t ^ 5 + (1 + t) ^ 4 * g ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') : ∃ c ∈ G.C, h = 0 ∧ g ^ 2 = c * t ^ 4 + (c + i) ∧ u = c ^ 2 * t ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, e3Impl⟩ := submoduleCompletion.l2Impl ht hg hu hu' e2
  rw [e3Impl] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * t + a + t * b + t ^ 4 * a + t ^ 3 * y + h * (s * t + r ^ 3 * t ^ 2) := ⟨_, rfl⟩
  have existsIsUnitFactorial : G.H t 6 z := by rw [hz]; ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)
  have h1 := (submoduleCompletion.equivEqZero (G := G) (t := t) (k := 7) (j := 0) (x := h * k * s + t * z)
    (y := y' + t * b + h * (s * t + k * t + k * t ^ 3 + k * s * t)) (submoduleCompletion.topInProof_8 3) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, sub_self])) e1 + t ^ 4 * hz + h * t * (s + 1) * mvPolynomialSubring)).toC
  obtain ⟨c, hc⟩ : ∃ c, c = h * k * s + t * z := ⟨_, rfl⟩
  rw [← hc] at h1
  have h2 := (submoduleCompletion.equivEqZero (G := G) (t := t) (j := 0) (y := c + h * k * s) (submoduleCompletion.topInProof_8 1) existsIsUnitFactorial (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero])) hc)).toC
  have hw := mul_mem hh' hk
  obtain ⟨-, b1Impl, b2Impl⟩ := submoduleCompletion.adjoinEqTop ht (add_mem (add_mem (pow_mem h1 2) (mul_mem hw h1)) (mul_mem (pow_mem hw 2) hk))
    (mul_mem hw h2) (add_mem (pow_mem h2 2) (mul_mem (pow_mem hw 2) hk))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero])) (h * k) ^ 2 * mvPolynomialSubring + (c + h * k * s + t * z + h * k) * hc)
  obtain rfl : h = 0 := by
    have : h ^ 4 * k ^ 5 = 0 := by linear_combination (h * k) ^ 2 * b2Impl - h * k * z * b1Impl
    exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 5 mvPolynomialInProof))
  obtain ⟨d, hd, e4, e5⟩ := submoduleCompletion.natDegreeNeEval ha hb hh' hi hh' (submoduleCompletion.expLeNorm (y := y + t * a) (y' := y' + t * b) ht (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | exact submoduleCompletion.H.comapIdentity (by assumption) | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul | apply submoduleCompletion.H.pow)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide)) (by ((with_reducible apply submoduleCompletion.H.mono); (focus (repeat' with_reducible first | assumption | exact submoduleCompletion.H.sumIffAeval | apply submoduleCompletion.H.add | apply submoduleCompletion.H.mul)); decide))
    (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, neg_zero, sub_self])) e1))
  exact ⟨d, hd, rfl, by rw [e3Impl, e4, e5]; ring, by rw [e4]; ring⟩

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
theorem matrixInProof_2.aevalIdentity_8 {C : RealDepData K t} {m s r : subringInProof_32 K t} (N : matrixInProof_2 C m 1 s (r - s)) (grImpl : subgroupEquiv 1 r) : pairedWronskianRatio (r ^ 2 + r * (sumIffAeval K t)) < 1 := by
  by_contra signIdentity
  have valuationLtIsAlgebraic := N.ga; have cm := N.twoInProof; have := C.mvPolynomialInProof_10; have := C.existsIsUnitFactorial; have := C.gp; have := C.subgroupEquiv_12; have := C.subgroupEquiv_8
  have m0 := N.valueNeZero_2
  have hx : C.x = (sumIffAeval K t) + m * r := by linear_combination N.hx
  have hm : pairedWronskianRatio m < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by
    rw [← primrecSuccNonneg_2, show m ^ 4 = 2 by linear_combination -N.two, C.n2Impl]; norm_num)
  have submatrixInProof : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v C.x = R.T v := fun R v => by rw [hx, map_add, map_mul, R.z hm, zero_mul, add_zero]
  have algebraMapEqSingle : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v C.z = 1 := fun R v => by
    rw [N.hz, map_add, map_mul, R.z hm, zero_mul, add_zero, map_one]
  have residueEqZero : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v C.p = R.T v := fun R v => by
    have := R.z C.speed v
    rwa [map_sub, map_mul, submatrixInProof, algebraMapEqSingle, mul_one, sub_eq_zero] at this
  obtain ⟨W, hW⟩ := powIdentity_686 m s 1 N.two
  obtain ⟨W', hW'⟩ := powIdentity_686 m r (sumIffAeval K t) N.two
  rw [← N.hz, one_pow, one_pow, mul_one, mul_one] at hW
  rw [← hx] at hW'
  obtain ⟨n, hn, -⟩ := (cm.pow 2).mulIdentity_10 (g := (r ^ 2 + r * (sumIffAeval K t)) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * (sumIffAeval K t) ^ 3))
    (nonnegativeBound_2 two_ne_zero (by
      obtain ⟨B, _, ψ, g1, hψ⟩ := nonnegativeBound_8 ((m ^ 2) ^ 2)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ (mul_left_cancel₀ (pow_ne_zero 8 m0) (hW.symm.trans
        ((show C.z ^ 8 - 1 = C.x ^ 8 - (sumIffAeval K t) ^ 8 by linear_combination -C.eq).trans hW')))
      refine hψ _ ?_
      generalize r ^ 2 + r * (sumIffAeval K t) = x at *
      generalize s ^ 2 + s = y at *
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at g1 a0 a1 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero, neg_zero, sub_self])) a1 + (ψ W + ψ W') * g1))
  have hDLeG : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v r ^ 2 + R.ρ v r * R.T v := fun R v => by
    have := congrArg (R.ρ v) hn
    simp only [map_add, map_sub, map_mul, map_pow] at this
    rw [R.z hm] at this
    exact (R.G v).xEqY_15 (by linear_combination -this)
  have powMemAddSubmonoid : subgroupEquiv 3 (0 : subringInProof_32 K t) := (subgroupEquiv.distBound_5 addSubgroupLam.aevalIff).mono (by decide)
  obtain ⟨k, matrixInProof_23, hk⟩ : ∃ k, addSubgroupLam k ∧ pairedWronskianRatio (s ^ 2 + s - k ^ 2 * (1 + (sumIffAeval K t)) ^ 2) < 1 := by
    obtain ⟨u, u', isUnitDet_2, hLogMax, e2⟩ := C.logMax_2 (s := (s ^ 2 + s) ^ 4 * C.p) (cm.pow 8) powMemAddSubmonoid powMemAddSubmonoid
      ((congrArg pairedWronskianRatio (by rw [hW]; ring)).trans_lt ((cm.pow 8).valuationStrictBound_2 (pow_ne_zero 8 m0)
        ((nonnegativeBound m (m * (s ^ 2 + m ^ 2 * W) * C.p)).trans_lt hm)))
    obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hs, hr, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.affineHeightGt [(1, s), (1, r), (3, u), (3, u')]
      (s := (s * (1 + (sumIffAeval K t)) + 1 * (r - s) * ((sumIffAeval K t) + m * s)) ^ 4 * C.p) ⟨valuationLtIsAlgebraic, grImpl, isUnitDet_2, hLogMax⟩ addSubgroupLam.ackMembership
      (by rw [nonnegativeEqOne, one_pow, one_mul, pow_two]; exact (nonnegativeBound _ _).trans_lt hm) powMemAddSubmonoid powMemAddSubmonoid (by simp [evalEqZero_25, nonnegativeEqOne])
    replace hs : R.ValuationCondition 1 fun v => R.ρ v s := hs
    replace hu : R.ValuationCondition 3 fun v => R.ρ v u := hu
    have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
    choose c hc e3Impl e4 using fun v => submoduleCompletion.uEqPow (s := R.ρ v s) (s' := R.ρ v r) (u := R.ρ v u) (u' := R.ρ v u') (R.submoduleMembership_4 v)
      (hs.1 v) (hr.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (hDLeG R v) (by
        have := e1 v
        simp only [map_add, map_sub, map_mul, map_pow, map_one] at this
        rw [R.z hm, residueEqZero] at this
        linear_combination this) (by
        have := e2 R v
        simp only [map_add, map_mul, map_pow] at this
        rwa [residueEqZero] at this)
    obtain ⟨d, cd, hd⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 3) (k := 8) (y := fun v => R.T v ^ 2) o addBoundMinpolyIdentity hc 1 1 (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide))
      (fun v d b => submoduleCompletion.powEqOne_8 d b) (hu.congr fun v => (e3Impl v).symm) (KillingFormToSubmoduleCondition.ValuationCondition.congr (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) fun v => (e4 v).symm)
    obtain ⟨k, matrixInProof_23, rfl⟩ := cd.pNeNatDegree four_pos
    refine ⟨k, matrixInProof_23, (R.ker _).2 fun v => ?_⟩
    have := e4 v
    rw [hd v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at this ⊢
    exact sub_eq_zero.2 (KillingFormToSubmoduleCondition.valuationBound_3 (R.G v) 2 _ _ (by linear_combination this))
  have mvPolynomialSubring : ∀ (R : KillingFormToSubmoduleCondition K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v (k ^ 2) * (1 + R.T v) ^ 2 := fun R v => by
    have := R.z hk v
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have hk' : pairedWronskianRatio (r ^ 2 + r * (sumIffAeval K t) - k ^ 2 * (1 + (sumIffAeval K t)) ^ 2) < 1 := (R₀.ker _).2 fun v => by
    have := mvPolynomialSubring R₀ v
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at this ⊢
    linear_combination this - hDLeG R₀ v
  have mulIdentity_16 : pairedWronskianRatio k = 1 := le_antisymm (succGt _) (le_of_not_gt fun b => signIdentity ((congrArg pairedWronskianRatio (by ring)).trans_lt
    (nonnegativeLtR hk' ((nonnegativeBound k (k * (1 + (sumIffAeval K t)) ^ 2)).trans_lt b))))
  obtain ⟨j, cjImpl, hj⟩ : ∃ j, addSubgroupLam j ∧ pairedWronskianRatio (C.p - j * C.x * C.z) ≤ pairedWronskianRatio (m ^ 2) := by
    have b0Impl : pairedWronskianRatio (m * k) = pairedWronskianRatio m := by rw [cm.primrecSuccNonneg_3, mulIdentity_16, mul_one]
    have b1Impl := (C.matrixInProof_104 (y := -(C.z * ((sumIffAeval K t) * C.x' - C.x * C.t'))) (y' := C.x * C.z') (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | apply subgroupEquiv.existsCharZeroIsAlgClosed | apply subgroupEquiv.mul)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | apply subgroupEquiv.mul)); decide))).trans
      ((congrArg pairedWronskianRatio (by rw [← C.eighthPowerDifference, hW]; ring)).trans_le
        (nonnegativeBound (m * m ^ 2) (m ^ 5 * ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p)))
    rw [nonnegativeIdentity, C.mvPolynomialIffMatrix fun R v => by rw [algebraMapEqSingle]; exact one_ne_zero,
      C.mvPolynomialIffMatrix fun R v => by rw [submatrixInProof]; exact submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v), max_le_iff] at b1Impl
    have b2Impl : ∀ {x y : subringInProof_32 K t}, x = m ^ 2 * y → pairedWronskianRatio y < 1 → pairedWronskianRatio x < pairedWronskianRatio (m * k) ^ 2 := fun e h => by
      rw [b0Impl, ← primrecSuccNonneg_2, e]; exact (cm.pow 2).valuationStrictBound_2 (pow_ne_zero 2 m0) h
    obtain ⟨j, cjImpl, hj⟩ := C.nonnegativeBound_7 (cm.mul matrixInProof_23) cm addSubgroupLam.aevalIff addSubgroupLam.aevalIff (nonnegativeNeZero ((nonnegativePos m0).trans_eq b0Impl.symm)) b0Impl.ge (isOfFinOrderLeSpan _)
      (b2Impl (by rw [N.hz]; ring) hk) (b2Impl (by rw [hx]; ring) hk') (by simpa using b1Impl.1) (by simpa using b1Impl.2)
    rw [b0Impl, cm.primrecSuccNonneg_3, mul_div_cancel_left₀ _ (nonnegativePos m0).ne', add_zero, sub_zero] at hj
    exact ⟨j, cjImpl, hj⟩
  have sep : ∀ (n : ℕ) (R : KillingFormToSubmoduleCondition K t) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨b1Impl, b2Impl⟩ := submoduleCompletion.zero' (R.submoduleMembership_4 w) hy ((submoduleCompletion.H.comapIdentity hx).mul (submoduleCompletion.H.sumIffAeval.pow n)) (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G w).two, mul_zero, neg_zero])) e)
    exact ⟨(mul_eq_zero.1 b2Impl).resolve_right (pow_ne_zero n (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 w))), b1Impl⟩
  obtain ⟨k1Impl, k2Impl, c1, c3Impl, -, -, ho⟩ := C.nonnegativeStrictBound_3 (k := 2) (f := (sumIffAeval K t) ^ 2) (f' := 1) (g := s ^ 2 + s) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership)); decide))
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, map_one, mul_one] at e)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | assumption | apply subgroupEquiv.add | apply subgroupEquiv.pow)); decide))
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + s - (k1Impl * (sumIffAeval K t) ^ 2 + k2Impl * 1) = g := ⟨_, rfl⟩
  have subgroupNormSq : subgroupEquiv 2 g := by rw [← hg]; ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | exact subgroupEquiv.distBound_5 addSubgroupLam.ackMembership | apply subgroupEquiv.add | apply subgroupEquiv.intermediateFieldGt | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)
  obtain ⟨L1, -, e1⟩ := primrecSuccNonneg_4 (g ^ 2) (k1Impl ^ 2 + k2Impl ^ 2)
  obtain ⟨L, algebraMapInProof, eL⟩ := primrecSuccNonneg_4 L1 m
  rw [e1] at eL
  obtain ⟨y, subIffAsIdeal, rfl⟩ := algebraMapInProof.pNeNatDegree two_pos
  have b3Impl := (le_max_right _ _).trans eL.ge
  have p0 := (nonnegativePos m0).trans_le b3Impl
  have y0Impl := nonnegativeNeZero p0
  have m1 : pairedWronskianRatio (m ^ 2) < pairedWronskianRatio (y ^ 2) := ((congrArg pairedWronskianRatio (pow_two m)).trans_lt (cm.valuationStrictBound_2 m0 hm)).trans_le b3Impl
  obtain ⟨G, rfl, -, hMulIdentityNonnegativeBound⟩ := subIffAsIdeal.mulIdentity_10 (nonnegativeBound_2 two_ne_zero (((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge))
  replace subgroupNormSq := hMulIdentityNonnegativeBound 2 subgroupNormSq
  obtain ⟨i, hi, ci, -⟩ := algebraMapInProof.mulIdentity_10 (((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge)
  obtain ⟨h, hh', ch, -⟩ := algebraMapInProof.mulIdentity_10 b3Impl
  replace ci := ci (by (repeat' with_reducible first | assumption | apply addSubgroupLam.add | apply addSubgroupLam.pow))
  replace ch := ch cm
  have hg' : s ^ 2 + s = k1Impl * (sumIffAeval K t) ^ 2 + k2Impl + y * G := by linear_combination hg
  obtain ⟨u, u', isUnitDet_2, hLogMax, e2⟩ := C.logMax_2 (π := m ^ 8 * (y ^ 2) ^ 2) (s := G ^ 4 * C.p) (y := m ^ 8 * (k1Impl ^ 4 * (sumIffAeval K t) * C.p))
    (y' := m ^ 8 * (k2Impl ^ 4 * C.p + m ^ 2 * s ^ 2 * (sumIffAeval K t))) (by (repeat' with_reducible first | assumption | apply addSubgroupLam.mul | apply addSubgroupLam.pow)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide))
    ((congrArg pairedWronskianRatio (by rw [hW]; ring)).trans_lt (N.up 8 (f := ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p -
      (y ^ 2) ^ 2 * (G ^ 4 * C.p) - (sumIffAeval K t) ^ 7 * (k1Impl ^ 4 * (sumIffAeval K t) * C.p) - (k2Impl ^ 4 * C.p + m ^ 2 * s ^ 2 * (sumIffAeval K t))) (by
      obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) (nonnegativePos (pow_ne_zero 2 y0Impl))
      have g1 := (hψ _).2 (nonnegativeStrictBound m1 m1.le)
      have g2 := (hψ _).2 (nonnegativeStrictBound ((cm.valuationStrictBound_2 (g := C.p - (sumIffAeval K t)) m0 ((R₀.ker _).2 fun v => by
        rw [map_sub, residueEqZero, sub_self])).trans_le b3Impl) b3Impl)
      have a0 := congrArg ψ N.two
      rw [← hψ, hg']
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      linear_combination (norm := (ring_nf; simp (disch := decide) only [ev two, mul_zero, add_zero])) ψ W * ψ C.p * g1 + ψ s ^ 2 * g2)))
  obtain ⟨R, ⟨o, addBoundMinpolyIdentity, hs, hr, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.affineHeightGt [(1, s), (1, r), (2, G), (3, u), (3, u')]
    (s := j * (i * (sumIffAeval K t) ^ 5 + (1 + (sumIffAeval K t)) ^ 4 * G ^ 2 * (sumIffAeval K t) + h * (s ^ 3 * (sumIffAeval K t) + r ^ 3 * (sumIffAeval K t) ^ 6 + s * (sumIffAeval K t) ^ 5)))
    (y₀ := j * (r ^ 2 + k1Impl ^ 2 * (sumIffAeval K t) * (C.x * C.z) + m * (r ^ 2 * s + r * (sumIffAeval K t))))
    (y₁ := j * (s ^ 2 * (sumIffAeval K t) + k2Impl ^ 2 * (C.x * C.z) + m * s ^ 2 * r)) ⟨valuationLtIsAlgebraic, grImpl, subgroupNormSq, isUnitDet_2, hLogMax⟩ algebraMapInProof
    (by rwa [one_pow, one_mul]) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by ((with_reducible apply subgroupEquiv.mono); (focus (repeat' with_reducible first | exact subgroupEquiv.distBound_5 (by assumption) | assumption | exact subgroupEquiv.sumIffAeval | apply subgroupEquiv.add | apply subgroupEquiv.mul | apply subgroupEquiv.pow)); decide)) (by
      obtain ⟨B, _, ψ, hψ⟩ := tailGt (K := K) (t := t) p0
      have g1 := (hψ _).2 (algebraMapInProof.valuationStrictBound_2 y0Impl hm)
      have g2 := (hψ _).2 m1
      have continuousLinearMapInProof := (hψ _).2 (hj.trans_lt m1)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ hg'
      have a2 := congrArg ψ hn
      have a3 := congrArg ψ hi
      have a4Impl := congrArg ψ hh'
      have ackBound_2 := congrArg ψ (congrArg₂ (· * ·) hx N.hz)
      rw [← hψ]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat] at g1 g2 continuousLinearMapInProof a0 a1 a2 a3 a4Impl ackBound_2 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ m ^ 2 * g2
      have := powIdentity_664 two a1 a2 a3 a4Impl ackBound_2 g1 g2
      generalize (ψ s * (1 + ψ (sumIffAeval K t)) + 1 * (ψ r - ψ s) * (ψ (sumIffAeval K t) + ψ m * ψ s)) ^ 4 = q at this ⊢
      linear_combination ψ j * this + q * continuousLinearMapInProof)
  replace hG : R.ValuationCondition 2 fun v => R.ρ v G := hG
  replace hu : R.ValuationCondition 3 fun v => R.ρ v u := hu
  have hValuationConditionIdentity_3 : R.ValuationCondition 1 fun v => R.T v := addBoundMinpolyIdentity
  choose d hd e3Impl e4 e5 using fun v => submoduleCompletion.hEqPow (s := R.ρ v s) (r := R.ρ v r) (g := R.ρ v G) (u := R.ρ v u)
    (u' := R.ρ v u') (R.submoduleMembership_4 v) (KillingFormToSubmoduleCondition.comapIdentity (matrixInProof_23.pow 2) v) (R.nz (matrixInProof_23.pow 2) (by rw [primrecSuccNonneg_2, mulIdentity_16, one_pow]) v) (KillingFormToSubmoduleCondition.comapIdentity ci v)
    (KillingFormToSubmoduleCondition.comapIdentity ch v) (hs.1 v) (hr.1 v) (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (mvPolynomialSubring R v)
    ((hDLeG R v).symm.trans (mvPolynomialSubring R v)) (by
      have a1 := R.z ((hj.trans_lt m1).trans_le (succGt _)) v
      have a2 := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2
      rw [residueEqZero, submatrixInProof, algebraMapEqSingle] at a1
      rwa [mul_right_cancel₀ (submoduleCompletion.detLogNeZero (R.submoduleMembership_4 v)) (show R.ρ v j * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, residueEqZero] at this)
  obtain ⟨d', cd, hd'⟩ := KillingFormToSubmoduleCondition.existsLtOrGeValuation (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o addBoundMinpolyIdentity hd 1 0 (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide))
    (fun v d b => submoduleCompletion.powEqOne_8 d b) (hu.congr fun v => (e5 v).symm)
    (KillingFormToSubmoduleCondition.ValuationCondition.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i) (by ((apply KillingFormToSubmoduleCondition.ValuationCondition.up o); (focus (repeat' with_reducible first | assumption | exact KillingFormToSubmoduleCondition.ValuationCondition.distBound_5 (by assumption) | apply KillingFormToSubmoduleCondition.ValuationCondition.add' o | apply KillingFormToSubmoduleCondition.ValuationCondition.pow)); decide)) fun v => by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, sub_self])) e4 v)
  obtain ⟨d1, ofNatCond, f1⟩ := cd.pNeNatDegree two_pos
  obtain ⟨d2, ofNatCond_2, f2⟩ := (cd.add ci).pNeNatDegree two_pos
  have realInProof_41 := ho y G d1 d2 subIffAsIdeal (left_ne_zero_of_mul (pow_two y ▸ y0Impl)) hg ofNatCond ofNatCond_2 ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a4Impl := e4 v
    rw [hd' v] at a4Impl
    simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a4Impl ⊢
    exact sub_eq_zero.2 ((R.G v).xEqY_15 (by linear_combination (norm := (ring_nf; simp (disch := decide) only [ev (R.G v).two, mul_zero, add_zero, sub_self])) a4Impl + R.T v ^ 4 * a1 + a2)))
  have a4Impl := e4 R.root
  rw [R.z realInProof_41, zero_pow two_ne_zero] at a4Impl
  obtain ⟨z1Impl, z2Impl⟩ := sep 3 R _ _ (hd _) _ (add_mem (hd _) (KillingFormToSubmoduleCondition.comapIdentity ci _)) a4Impl.symm
  rw [z1Impl, zero_add] at z2Impl
  refine (max_lt (max_lt ?_ ?_) ?_).ne eL.symm
  · rw [mul_pow]; exact algebraMapInProof.valuationStrictBound_2 y0Impl ((congrArg pairedWronskianRatio (pow_two G)).trans_lt ((nonnegativeBound _ _).trans_lt realInProof_41))
  · rw [hi]; exact algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ ci _ z2Impl)
  · exact (congrArg pairedWronskianRatio hh').trans_lt (algebraMapInProof.valuationStrictBound_2 y0Impl (R.hOneStrictBound _ ch _ (e3Impl R.root)))

end Arithmetic.TwoAdicEighthPowers
end
end
