import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module DirectionalValuations.InlPrimrecSucc -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField


namespace inlPrimrecSucc

theorem unfoldPrimrecSuccEq {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ')
    (ho : primrecSucc γ = primrecSucc γ') : γ = γ' := by
  unfold logLeNatAbs at hl
  unfold primrecSucc at ho
  rw [dite_eq_right h0, dite_eq_right h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem oNonneg {A A' M len : ℝ} {o : ℤ} (hlen : 0 < len) (h1 : A' = A - len * o)
    (h2 : A' ≤ M) (h3 : A = M) : 0 ≤ o := by
  have h4 : (0 : ℝ) ≤ len * o := by linarith
  have h5 : (0 : ℝ) ≤ (o : ℝ) := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg hlen hneg]
  exact_mod_cast h5

theorem backRelation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop)
    (hP : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ → P x → P x') (x0 : C.V) (h0 : P x0) (x : C.V) :
    P x := by
  have back : ∀ z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) C.root z →
      P z → P C.root := by
    intro z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hz
      obtain ⟨d, d', he⟩ := hbc
      exact ih (hP _ _ _ _ (C.symm _ _ he) hz)
  have key : ∀ y z, Relation.ReflTransGen (fun y z => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      P y → P z := by
    intro y z h
    induction h with
    | refl => exact id
    | tail _ hbc ih =>
      intro hy
      obtain ⟨d, d', he⟩ := hbc
      exact hP _ _ _ _ he (ih hy)
  exact key _ _ (C.conn x) (back _ (C.conn x0) h0)

theorem powNePrimrecSucc_2 {X : Γ} (hX : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0) :
    X ^ 2 ≠ 0 ∧ primrecSucc (X ^ 2) = 0 := by
  refine ⟨pow_ne_zero 2 hX, ?_⟩
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ),
      primrecSucc (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
    intro m
    unfold primrecSucc
    rw [dite_eq_right WithZero.coe_ne_zero]
    rfl
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp hX
  rw [← WithZero.coe_pow, e, toAdd_pow]
  rw [e] at hPrimrecSuccEqZero_3
  change -((2 • ofLex (Multiplicative.toAdd m)).2) = 0
  rw [Prod.smul_snd]
  have h2 : (ofLex (Multiplicative.toAdd m)).2 = 0 := by linarith
  rw [h2]
  simp

theorem algebraMapEqPow_3 (hT : ForAllDataValCondition) (hE : SubmonoidEndCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (X : Γ) (hX : X ≠ 0) (hPrimrecSuccEqZero_3 : primrecSucc X = 0) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (h : xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2) :
    xi2 D (C.S x').finsuppStrictBound (C.S x').δ0 a (algebraMap K F z) = X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hsq := powNePrimrecSucc_2 hX hPrimrecSuccEqZero_3
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  obtain ⟨g, hgt, h1, h2⟩ := (hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg' => (hg g hg').2.2)).1 _ (Set.mem_insert _ _)
  have hMem_25 : (C.S x).w d g = X ^ 2 := h1.symm.trans h
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hMem_25
    exact hsq.1 hMem_25.symm
  obtain ⟨ho, hl, -⟩ := hg g hgt
  have hd' : xi2 D ((C.S x').w d') ((C.S x').δ d') a (algebraMap K F z) = X ^ 2 := by
    have hLe_2 : (C.S x).δ d = (C.S x').δ d' := hδ
    rw [← hLe_2, h2]
    apply unfoldPrimrecSuccEq (((C.S x').w d').ne_zero_iff.mpr hg0) hsq.1
    · rw [hl, hMem_25, hsq.2]
      simp
    · rw [ho, hMem_25, hsq.2]
      simp
  obtain ⟨hne0, hdir⟩ := hT K F D (C.S x') a z X hz ha
  obtain ⟨-, hlg, -⟩ := hdir d'
  obtain ⟨g0Impl, -, h3, -⟩ := (hE K F D (C.S x').finsuppStrictBound (C.S x').finsuppStrictBound (C.S x').δ0 a (algebraMap K F z)
    hz' ha (fun _ _ => Iff.rfl)).1 _ (Set.mem_insert _ _)
  apply unfoldPrimrecSuccEq hne0 hsq.1
  · rw [← hlg, hd']
  · rw [h3, (C.S x').hPrimrecSuccEqZero, hsq.2]

theorem algebraMapIff_56 (hE : SubmonoidEndCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) (q : Fin 3 × Bool) :
    ToMultisetCondition D ((C.S x).w d) ((C.S x).δ d) (subMemSubmodule a (algebraMap K F z) q) ↔
      ToMultisetCondition D ((C.S x').w d') ((C.S x').δ d') (subMemSubmodule a (algebraMap K F z) q) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, hg⟩ := C.edge _ _ he
  have hmono := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (by rw [← map_pow, hz, map_neg, map_one]) ha (fun g hgt => (hg g hgt).2.2)
  have h := (hmono.2 q).1
  simp only at hδ
  rw [← hδ]
  exact h

theorem algebraMapInProof_88 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (htop : Top S a (algebraMap K F z) X) :
    PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X ∨ ∃ i, MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  by_cases hr : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
  · right
    obtain ⟨q, hq⟩ := hr
    obtain ⟨-, hc⟩ := hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hz' ha q
    obtain ⟨hx, hn, -⟩ := hc hq
    refine ⟨q.1, q.2, hq, ?_, ?_⟩
    · rw [← htop.2.1, hx]; rfl
    · have := htop.2.2.1
      rw [hn] at this
      exact this
  · left
    exact ⟨hr, htop.2.1, htop.2.2.1⟩

theorem algebraMapMapOfNatEq_4 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNeInProof : (2 : F) ≠ 0 := by
    rw [h2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  apply unfoldPrimrecSuccEq
  · exact (Valuation.ne_zero_iff _).mpr hNeInProof
  · exact (Valuation.ne_zero_iff _).mpr hNeInProof
  · exact S.size d 2
  · rw [S.hPrimrecSuccEqZero, h2, S.const d 2]

theorem algebraMapInProof_110 (hC : Choice) (hT : ForAllDataValCondition) (hO : SubalgebraPrimeSpectrumCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (s : Bool) (d : S.Dir)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s))) :
    MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h2InProof_3 : S.w d 2 < 1 := by rw [algebraMapMapOfNatEq_4 S d]; exact h2
  have hex : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) := by
    by_contra hno
    have hout : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X := ⟨hno, htop.2.1, htop.2.2.1⟩
    exact (hO K F D S a z X hz ha htop hout d).1 ⟨(i, s), hr⟩
  obtain ⟨⟨j, t⟩, hj⟩ := hex
  obtain ⟨s', hs'⟩ := ((hT K F D S a z X hz ha).2 d).2.2 j ⟨t, hj⟩
  have hij : i = j :=
    ((hC K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha (j, s')).2 hs').2.2 (i, s) hr
  subst hij
  obtain ⟨hx, hn, -⟩ := (hC K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha (i, t)).2 hj
  refine ⟨t, hj, ?_, ?_⟩
  · exact hx.symm.trans htop.2.1
  · exact hn ▸ htop.2.2.1

theorem algebraMapEqPow_14 (hC : Choice) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3) (d : S.Dir)
    (h : MaxNonnegativeFullCondition D (S.w d) (S.δ d) (evalEqZero_3 (algebraMap K F z) i a) X) :
    xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := by
  obtain ⟨s, hr, hz2, -⟩ := h
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h2 : algebraMap K F 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
    rwa [map_ofNat] at h2
  have hw2Impl : S.w d 2 < 1 := by
    have e : S.w d 2 = S.finsuppStrictBound 2 := by
      apply unfoldPrimrecSuccEq ((S.w d).ne_zero_iff.2 ofMulPow_2) (S.finsuppStrictBound.ne_zero_iff.2 ofMulPow_2) (S.size d 2)
      rw [S.hPrimrecSuccEqZero]
      have hc := S.const d 2
      rwa [map_ofNat] at hc
    rw [e]
    have hs := S.small
    simpa using hs
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hx := ((hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw2Impl (S.ap d) hζ ha (i, s)).2 hr).1
  rw [hx]
  exact hz2

theorem mulEqPrimrecSucc_8 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) :
    logLeNatAbs (γ * η) = logLeNatAbs γ + logLeNatAbs η ∧ primrecSucc (γ * η) = primrecSucc γ + primrecSucc η := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hη
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem powEqPrimrecSucc_2 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) :
    logLeNatAbs (γ ^ n) = n * logLeNatAbs γ ∧ primrecSucc (γ ^ n) = n * primrecSucc γ := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
      toAdd_one, ofLex_zero, Prod.fst_zero, Prod.snd_zero, CharP.cast_eq_zero, zero_mul,
      neg_zero, and_self]
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_8 (pow_ne_zero n hγ) hγ).1,
      (mulEqPrimrecSucc_8 (pow_ne_zero n hγ) hγ).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem ofLexEq {γ η : Γ} {len : ℝ} (h0 : γ = 0 ↔ η = 0) (ho : primrecSucc η = -primrecSucc γ)
    (hl : logLeNatAbs η = logLeNatAbs γ - len * primrecSucc γ) (hγ : primrecSucc γ = 0) : η = γ := by
  by_cases hz : γ = 0
  · rw [hz, ← h0.1 hz]
  · refine unfoldPrimrecSuccEq (fun h => hz (h0.2 h)) hz ?_ ?_
    · rw [hl, hγ]; simp
    · rw [ho, hγ]; simp

theorem powIdentity_1138 {gcdInProof_2 gcdInProof_3 hOneBound_26 hNormEqBy : Γ} {len : ℝ} {n : ℕ} (hn : 0 < n)
    (h1 : gcdInProof_2 = 0 ↔ hOneBound_26 = 0) (hPrimrecSuccIdentity : primrecSucc hOneBound_26 = -primrecSucc gcdInProof_2) (hl1Impl : logLeNatAbs hOneBound_26 = logLeNatAbs gcdInProof_2 - len * primrecSucc gcdInProof_2)
    (h2 : gcdInProof_3 = 0 ↔ hNormEqBy = 0) (hPrimrecSuccIdentity_2 : primrecSucc hNormEqBy = -primrecSucc gcdInProof_3) (hl2Impl : logLeNatAbs hNormEqBy = logLeNatAbs gcdInProof_3 - len * primrecSucc gcdInProof_3)
    (h : gcdInProof_2 = gcdInProof_3 ^ n) : hOneBound_26 = hNormEqBy ^ n := by
  by_cases hz : gcdInProof_3 = 0
  · have e : gcdInProof_2 = 0 := by rw [h, hz, zero_pow hn.ne']
    rw [h1.1 e, h2.1 hz, zero_pow hn.ne']
  · have hLe_52 : hNormEqBy ≠ 0 := fun e => hz (h2.2 e)
    have hSubMemIdeal_2 : gcdInProof_2 ≠ 0 := by rw [h]; exact pow_ne_zero _ hz
    have hOneBound_22 : hOneBound_26 ≠ 0 := fun e => hSubMemIdeal_2 (h1.2 e)
    obtain ⟨a1, a2⟩ := powEqPrimrecSucc_2 hz n
    obtain ⟨b1Impl, b2Impl⟩ := powEqPrimrecSucc_2 hLe_52 n
    refine unfoldPrimrecSuccEq hOneBound_22 (pow_ne_zero _ hLe_52) ?_ ?_
    · rw [hl1Impl, b1Impl, hl2Impl, h, a1, a2]; push_cast; ring
    · rw [hPrimrecSuccIdentity, b2Impl, hPrimrecSuccIdentity_2, h, a2]; ring

theorem gMemUnivImage {F : Type} [Field F] {L : List F} {g : F} {N : ℕ} (hN : 1 ≤ N)
    (hg : g ∈ L) : g ∈ univImage N L := by
  obtain ⟨n, rfl⟩ := List.get_of_mem hg
  refine ⟨fun j => if j = n then 1 else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    · simp only [abs_one]; exact_mod_cast hN
    · simp
  · rw [Finset.prod_eq_single n]
    · simp
    · intro b _ hb; simp [hb]
    · simp

theorem gMemUnivImage_7 {F : Type} [Field F] {L : List F} {g : F} (hg : g ∈ univImage 20 L) :
    g ∈ univImage 200 L := by
  obtain ⟨e, he, rfl⟩ := hg
  exact ⟨e, fun j => (he j).trans (by norm_num), rfl⟩

theorem unfoldMemAppendMem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    equivPermLam_2 D δ (evalEqZero_3 ζ i a) ∈ rangeEqTop D δ a ζ := by
  unfold rangeEqTop
  refine List.mem_append.2 (Or.inr (List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩))
  refine List.mem_flatMap.2 ⟨0, List.mem_finRange 0, ?_⟩
  refine List.mem_append.2 (Or.inl ?_)
  simp [equivPermLam]

theorem oneStrictBound_78 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hNeInProof : (2 : F) ≠ 0 := two_ne_zero
  have e : S.w d 2 = S.finsuppStrictBound 2 := by
    refine unfoldPrimrecSuccEq ((Valuation.ne_zero_iff _).2 hNeInProof) ((Valuation.ne_zero_iff _).2 hNeInProof)
      (S.size d 2) ?_
    rw [S.hPrimrecSuccEqZero 2, h2, S.const d 2]
  rw [e]
  simpa using S.small

theorem fullAlgebraMap_2 (hC : Choice) (hE : SubmonoidEndCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (X : Γ) (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩)
    (htop : Top (C.S x') a (algebraMap K F z) X) (i : Fin 3)
    (h : FullImpl D ((C.S x).w d) ((C.S x).δ d) (evalEqZero_3 (algebraMap K F z) i a) X) :
    FullImpl D ((C.S x').w d') ((C.S x').δ d') (evalEqZero_3 (algebraMap K F z) i a) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ, len, -, homogeneousComponentMemMove⟩ := C.edge _ _ he
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have residueEqZero_2 := htop.2.2.2 d'
  have hX : X ≠ 0 := htop.1.1
  have hPrimrecSuccEqZero_3 : primrecSucc X = 0 := htop.1.2.1
  have hPairwiseGt := (C.S x').ap d'
  change (C.S x).δ d = (C.S x').δ d' at hδ
  rw [← hδ] at residueEqZero_2 hPairwiseGt ⊢
  have hR : ∀ g ∈ algebraMapIff D ((C.S x).δ d) a (algebraMap K F z),
      ((C.S x).w d g = 0 ↔ (C.S x').w d' g = 0) ∧ primrecSucc ((C.S x').w d' g) = -primrecSucc ((C.S x).w d g) ∧
        logLeNatAbs ((C.S x').w d' g) = logLeNatAbs ((C.S x).w d g) - len * primrecSucc ((C.S x).w d g) := by
    intro g hg
    have hm := homogeneousComponentMemMove g hg
    exact ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], hm.1, hm.2.1⟩
  have coreInProof_94 := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z) hz' ha
    (fun g hg => (homogeneousComponentMemMove g hg).2.2)
  have pderivInProof_11 := hC K F D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
    (oneStrictBound_78 (C.S x) d) ((C.S x).ap d) hz' ha
  have hAlgebraMapIdentity_52 := hC K F D ((C.S x').w d') ((C.S x).δ d) a (algebraMap K F z)
    (oneStrictBound_78 (C.S x') d') hPairwiseGt hz' ha
  obtain ⟨⟨s, hr, hz2, -⟩, hnb⟩ := h
  have hr' : ToMultisetCondition D ((C.S x').w d') ((C.S x).δ d) (subMemSubmodule a (algebraMap K F z) (i, s)) :=
    ((coreInProof_94.2 (i, s)).1).1 hr
  obtain ⟨hx1, -⟩ := (pderivInProof_11 (i, s)).2 hr
  obtain ⟨hx1Impl, hLeTransIdentity_3, -⟩ := (hAlgebraMapIdentity_52 (i, s)).2 hr'
  obtain ⟨g, hg, hxg, hxgImpl⟩ := coreInProof_94.1 _ (Or.inl rfl)
  have hX2 : primrecSucc (X ^ 2) = 0 := by rw [(powEqPrimrecSucc_2 hX 2).2, hPrimrecSuccEqZero_3]; simp
  have hMem_25 : (C.S x).w d g = X ^ 2 := by rw [← hxg, hx1]; exact hz2
  have hOfLex_3 : (C.S x').w d' g = (C.S x).w d g :=
    ofLexEq (hR g hg).1 (hR g hg).2.1 (hR g hg).2.2 (by rw [hMem_25]; exact hX2)
  refine ⟨⟨s, hr', ?_, ?_⟩, ?_⟩
  · change maxNonnegative_3 D _ _ (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2
    rw [← hx1Impl, hxgImpl, hOfLex_3, hMem_25]
  · change maxNonnegativeNonnegative D _ _ (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ _
    rw [← hLeTransIdentity_3]
    exact residueEqZero_2
  · rcases hnb with hnb | hnb
    · left
      have hq := (coreInProof_94.2 (i, false)).2.2
      have hs : subMemSubmodule a (algebraMap K F z) (i, false) = evalEqZero_3 (algebraMap K F z) i a := by
        simp [subMemSubmodule, resultantIffRoots]
      rw [hs] at hq
      obtain ⟨g1, hg1, e1, e1'⟩ := hq _ (Or.inr (Or.inr (Or.inr rfl)))
      obtain ⟨g2, hg2, e2, e2'⟩ := hq _ (Or.inr (Or.inl rfl))
      have h1 := hR g1 (gMemUnivImage_7 hg1)
      have h2 := hR g2 (gMemUnivImage_7 hg2)
      rw [e1', e2']
      exact powIdentity_1138 (n := 8) (by norm_num) h1.1 h1.2.1 h1.2.2 h2.1 h2.2.1 h2.2.2
        (by rw [← e1, ← e2]; exact hnb)
    · right
      have hm : equivPermLam_2 D ((C.S x).δ d) (evalEqZero_3 (algebraMap K F z) i a) ∈
          algebraMapIff D ((C.S x).δ d) a (algebraMap K F z) :=
        gMemUnivImage (by norm_num) (unfoldMemAppendMem D _ a _ i)
      rw [ofLexEq (hR _ hm).1 (hR _ hm).2.1 (hR _ hm).2.2 (by rw [hnb]; exact hPrimrecSuccEqZero_3)]
      exact hnb

theorem ofLexIdentity_21 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold logLeNatAbs
  rw [dite_eq_right WithZero.coe_ne_zero]
  rfl

theorem primrecSuccEqOfLex_6 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero]
  rfl

theorem primrecSuccIdentity_112 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, ofLexIdentity_21, primrecSuccEqOfLex_6]
  exact ⟨rfl, neg_zero⟩

theorem mulEqPrimrecSucc_11 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, ofLexIdentity_21, ofLexIdentity_21, ofLexIdentity_21,
    primrecSuccEqOfLex_6, primrecSuccEqOfLex_6, primrecSuccEqOfLex_6]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem primrecSuccIdentity_189 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y ∧ primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_div, ofLexIdentity_21, ofLexIdentity_21, ofLexIdentity_21,
    primrecSuccEqOfLex_6, primrecSuccEqOfLex_6, primrecSuccEqOfLex_6]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd u)).2 - (ofLex (Multiplicative.toAdd u')).2) = _
  ring

theorem powEqPrimrecSucc_6 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    logLeNatAbs (x ^ n) = n * logLeNatAbs x ∧ primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact primrecSuccIdentity_112
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_11 (pow_ne_zero _ hx) hx).1,
      (mulEqPrimrecSucc_11 (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem ltOfLtOfLeZeroLtIffLe_4 {x y : Γ} (hx : x ≠ 0) (hxy : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr hx) hxy).ne'
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [ofLexIdentity_21, ofLexIdentity_21]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))

theorem oneIdentity_453 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : v ζ = 1 := by
  have h8Impl : v ζ ^ 8 = 1 := by rw [← v.map_pow, hz, v.map_neg, v.map_one]
  have h0 : v ζ ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at h8Impl
    exact zero_ne_one h8Impl
  have hp := powEqPrimrecSucc_6 h0 8
  rw [h8Impl, primrecSuccIdentity_112.1, primrecSuccIdentity_112.2] at hp
  apply unfoldPrimrecSuccEq h0 one_ne_zero
  · rw [primrecSuccIdentity_112.1]
    have := hp.1
    push_cast at this
    linarith
  · rw [primrecSuccIdentity_112.2]
    have := hp.2
    push_cast at this
    omega

theorem maxIdentity_234 {x y x' y' : Γ} (hx : logLeNatAbs x = logLeNatAbs x' ∧ (x = 0 ↔ x' = 0))
    (hy : logLeNatAbs y = logLeNatAbs y' ∧ (y = 0 ↔ y' = 0)) :
    logLeNatAbs (max x y) = logLeNatAbs (max x' y') ∧ (max x y = 0 ↔ max x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : max x y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left x y)).ne'
  have hm' : max x' y' ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0Impl) (le_max_left x' y')).ne'
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    exact hy.1
  · rw [max_eq_right h, max_eq_left h']
    have := ltOfLtOfLeZeroLtIffLe_4 h0 h
    have := ltOfLtOfLeZeroLtIffLe_4 h1Impl h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_right h']
    have := ltOfLtOfLeZeroLtIffLe_4 h1 h
    have := ltOfLtOfLeZeroLtIffLe_4 h0Impl h'
    linarith [hx.1, hy.1]
  · rw [max_eq_left h, max_eq_left h']
    exact hx.1

theorem minIdentity_27 {x y x' y' : Γ} (hx : logLeNatAbs x = logLeNatAbs x' ∧ (x = 0 ↔ x' = 0))
    (hy : logLeNatAbs y = logLeNatAbs y' ∧ (y = 0 ↔ y' = 0)) :
    logLeNatAbs (min x y) = logLeNatAbs (min x' y') ∧ (min x y = 0 ↔ min x' y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, min_eq_left zero_le, min_eq_left zero_le]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, min_eq_right zero_le, min_eq_right zero_le]
    exact ⟨rfl, Iff.rfl⟩
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  have hm : min x y ≠ 0 := by rcases min_choice x y with h | h <;> rw [h] <;> assumption
  have hm' : min x' y' ≠ 0 := by rcases min_choice x' y' with h | h <;> rw [h] <;> assumption
  refine ⟨?_, iff_of_false hm hm'⟩
  rcases le_total x y with h | h <;> rcases le_total x' y' with h' | h'
  · rw [min_eq_left h, min_eq_left h']
    exact hx.1
  · rw [min_eq_left h, min_eq_right h']
    have := ltOfLtOfLeZeroLtIffLe_4 h0 h
    have := ltOfLtOfLeZeroLtIffLe_4 h1Impl h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_left h']
    have := ltOfLtOfLeZeroLtIffLe_4 h1 h
    have := ltOfLtOfLeZeroLtIffLe_4 h0Impl h'
    linarith [hx.1, hy.1]
  · rw [min_eq_right h, min_eq_right h']
    exact hy.1

theorem mulIdentity_1551 {x y x' y' : Γ} (hx : logLeNatAbs x = logLeNatAbs x' ∧ (x = 0 ↔ x' = 0))
    (hy : logLeNatAbs y = logLeNatAbs y' ∧ (y = 0 ↔ y' = 0)) :
    logLeNatAbs (x * y) = logLeNatAbs (x' * y') ∧ (x * y = 0 ↔ x' * y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_mul, zero_mul]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, mul_zero, mul_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero h0Impl h1Impl)⟩
  rw [(mulEqPrimrecSucc_11 h0 h1).1, (mulEqPrimrecSucc_11 h0Impl h1Impl).1, hx.1, hy.1]

theorem iffEqOrNeZeroDiv {x y x' y' : Γ} (hx : logLeNatAbs x = logLeNatAbs x' ∧ (x = 0 ↔ x' = 0))
    (hy : logLeNatAbs y = logLeNatAbs y' ∧ (y = 0 ↔ y' = 0)) :
    logLeNatAbs (x / y) = logLeNatAbs (x' / y') ∧ (x / y = 0 ↔ x' / y' = 0) := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, hx.2.mp h0, zero_div, zero_div]
    exact ⟨rfl, Iff.rfl⟩
  rcases eq_or_ne y 0 with h1 | h1
  · rw [h1, hy.2.mp h1, div_zero, div_zero]
    exact ⟨rfl, Iff.rfl⟩
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.2.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.2.mpr h)
  refine ⟨?_, iff_of_false (div_ne_zero h0 h1) (div_ne_zero h0Impl h1Impl)⟩
  rw [(primrecSuccIdentity_189 h0 h1).1, (primrecSuccIdentity_189 h0Impl h1Impl).1, hx.1, hy.1]

theorem powIdentity_1104 {x x' : Γ} (hx : logLeNatAbs x = logLeNatAbs x' ∧ (x = 0 ↔ x' = 0)) (n : ℕ) :
    logLeNatAbs (x ^ n) = logLeNatAbs (x' ^ n) ∧ (x ^ n = 0 ↔ x' ^ n = 0) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ⟨rfl, Iff.rfl⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mulIdentity_1551 ih hx

theorem supIdentity_25 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, logLeNatAbs (f i) = logLeNatAbs (f' i) ∧ (f i = 0 ↔ f' i = 0)) :
    logLeNatAbs (s.sup f) = logLeNatAbs (s.sup f') ∧ (s.sup f = 0 ↔ s.sup f' = 0) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact ⟨rfl, Iff.rfl⟩
  · intro i s _ ih
    rw [Finset.sup_insert, Finset.sup_insert]
    exact maxIdentity_234 (h i) ih

theorem iffZeroIffUnfold_2 {F : Type} [Field F] (v v' : Valuation F Γ)
    (hvImpl : ∀ g, logLeNatAbs (v g) = logLeNatAbs (v' g)) (b : Fin 4 → F) :
    logLeNatAbs (smallerPairValuationRatio v b) = logLeNatAbs (smallerPairValuationRatio v' b) ∧ (smallerPairValuationRatio v b = 0 ↔ smallerPairValuationRatio v' b = 0) := by
  have hg : ∀ g, logLeNatAbs (v g) = logLeNatAbs (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨hvImpl g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold smallerPairValuationRatio maxCoordinateValuation
  exact iffEqOrNeZeroDiv (minIdentity_27 (maxIdentity_234 (hg _) (hg _))
    (maxIdentity_234 (hg _) (hg _))) (supIdentity_25 _ _ _ fun i => hg (b i))

theorem iffZeroIffUnfold {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (hvImpl : ∀ g, logLeNatAbs (v g) = logLeNatAbs (v' g)) (b : Fin 4 → F) :
    logLeNatAbs (maxWronskianRatio D v b) = logLeNatAbs (maxWronskianRatio D v' b) ∧ (maxWronskianRatio D v b = 0 ↔ maxWronskianRatio D v' b = 0) := by
  have hg : ∀ g, logLeNatAbs (v g) = logLeNatAbs (v' g) ∧ (v g = 0 ↔ v' g = 0) :=
    fun g => ⟨hvImpl g, by rw [v.zero_iff, v'.zero_iff]⟩
  unfold maxWronskianRatio maxCoordinateValuation
  exact iffEqOrNeZeroDiv (supIdentity_25 _ _ _ fun q => hg _)
    (powIdentity_1104 (supIdentity_25 _ _ _ fun i => hg (b i)) 2)

theorem valueNeZero_675 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : maxCoordinateValuation v b ≠ 0 := by
  unfold maxCoordinateValuation
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0)))
    (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ 0))).ne'

theorem valueNeZero_358 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) : smallerPairValuationRatio v b ≠ 0 := by
  unfold smallerPairValuationRatio
  refine div_ne_zero ?_ (valueNeZero_675 v b hb)
  rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h]
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 0))) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (hb 2))) (le_max_left _ _)).ne'

theorem valueNeZero_550 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ha : Arithmetic.FourTermEighthPowers.SubMatrixRelEqCases D a) : maxWronskianRatio D v a ≠ 0 := by
  unfold maxWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero _ (valueNeZero_675 v a ha.ne))
  exact (lt_of_lt_of_le (zero_lt_iff.mpr (v.ne_zero_iff.mpr (ha.atTopAlgebraMap 0 1 (by decide))))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (0, 1)))).ne'

theorem algebraMapUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, v (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) : maxWronskianRatio D v b = maxWronskianRatio D v a := by
  have hplImpl : ∀ i j, v (coordinateWronskian D b i j) = v (coordinateWronskian D a (σ i) (σ j)) := by
    intro i j
    have h : coordinateWronskian D b i j = algebraMap K F (c i) * algebraMap K F (c j) * coordinateWronskian D a (σ i) (σ j) := by
      unfold coordinateWronskian
      rw [hb i, hb j, Derivation.leibniz, Derivation.leibniz, D.map_algebraMap, D.map_algebraMap]
      simp only [smul_eq_mul, mul_zero, add_zero]
      ring
    rw [h, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hn : maxCoordinateValuation v b = maxCoordinateValuation v a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      show v (b i) ≤ _
      rw [hb i, map_mul, hc, one_mul]
      exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
    · apply Finset.sup_le
      intro i _
      show v (a i) ≤ _
      have h1 : v (a i) = v (b (σ.symm i)) := by
        rw [hb, map_mul, hc, one_mul, Equiv.apply_symm_apply]
      rw [h1]
      exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ _)
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    show v (coordinateWronskian D b q.1 q.2) ≤ _
    rw [hplImpl]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · apply Finset.sup_le
    intro q _
    show v (coordinateWronskian D a q.1 q.2) ≤ _
    have h1 : v (coordinateWronskian D a q.1 q.2) = v (coordinateWronskian D b (σ.symm q.1) (σ.symm q.2)) := by
      rw [hplImpl, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [h1]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))

theorem algebraMapIdentity_569 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (i : Fin 3) : ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K),
      (∀ j, c j = 1 ∨ c j = z) ∧
        ∀ j, evalEqZero_3 (algebraMap K F z) i a j = algebraMap K F (c j) * a (σ j) := by
  fin_cases i
  · refine ⟨Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    simp [evalEqZero_3]
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl, fun j => ?_⟩
    fin_cases j <;> simp [evalEqZero_3, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, z, 1, z], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp
    · fin_cases j <;> simp [evalEqZero_3, Equiv.swap_apply_of_ne_of_ne]

theorem algebraMapIdentity_532 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (i : Fin 3) : maxWronskianRatio D v (evalEqZero_3 (algebraMap K F z) i a) = maxWronskianRatio D v a := by
  have hvImpl : v (algebraMap K F z) = 1 :=
    oneIdentity_453 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, c, hc, hb⟩ := algebraMapIdentity_569 a z i
  refine algebraMapUnfoldEq D v a _ σ c (fun j => ?_) hb
  rcases hc j with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hvImpl

theorem algebraMapNeZero_22 {K F : Type} [Field K] [Field F] [Algebra K F]
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : ∀ j, a j ≠ 0) (i : Fin 3) :
    ∀ j, evalEqZero_3 (algebraMap K F z) i a j ≠ 0 := by
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  obtain ⟨σ, c, hc, hb⟩ := algebraMapIdentity_569 a z i
  intro j
  rw [hb j]
  refine mul_ne_zero ?_ (ha _)
  rcases hc j with h | h <;> rw [h]
  · rw [map_one]
    exact one_ne_zero
  · exact (map_ne_zero (algebraMap K F)).mpr hz0Impl

theorem gMemUnivImage_8 {F : Type} [Field F] (L : List F) {g : F} (h : g ∈ univImage 20 L) :
    g ∈ univImage 200 L := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, fun i => (he i).trans (by norm_num), rfl⟩

theorem lenIdentity_7 {F : Type} [Field F] (v v' : Valuation F Γ) (T : Set F) (len : ℝ)
    (hT : ∀ g ∈ T, logLeNatAbs (v' g) = logLeNatAbs (v g) - len * primrecSucc (v g))
    (f : Valuation F Γ → Γ) (hf : ∃ g ∈ T, f v = v g ∧ f v' = v' g) :
    logLeNatAbs (f v') = logLeNatAbs (f v) - len * primrecSucc (f v) := by
  obtain ⟨g, hg, h1, h2⟩ := hf
  rw [h1, h2]
  exact hT g hg

theorem lenEqAlgebraMap (hE : SubmonoidEndCondition_2) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (x x' : C.V) (d : (C.S x).Dir) (d' : (C.S x').Dir) (he : C.Edge ⟨x, d⟩ ⟨x', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ ∀ i : Fin 3,
      logLeNatAbs (smallerPairValuationRatio (C.S x').finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (C.S x').finsuppStrictBound a) =
        logLeNatAbs (smallerPairValuationRatio (C.S x).finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (C.S x).finsuppStrictBound a) -
          len * primrecSucc (smallerPairValuationRatio ((C.S x).w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D ((C.S x).w d) a) ∧
      logLeNatAbs (inlIdentityInr D (C.S x').finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a)) =
        logLeNatAbs (inlIdentityInr D (C.S x).finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a)) -
          len * primrecSucc (inlIdentityInr D ((C.S x).w d) (evalEqZero_3 (algebraMap K F z) i a)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨-, len, hlen, edgeInProof_7⟩ := C.edge _ _ he
  have hT : ∀ g ∈ Arithmetic.FourTermEighthPowers.algebraMapIff D ((C.S x).δ d) a (algebraMap K F z),
      primrecSucc ((C.S x').w d' g) = -primrecSucc ((C.S x).w d g) ∧
        logLeNatAbs ((C.S x').w d' g) = logLeNatAbs ((C.S x).w d g) - len * primrecSucc ((C.S x).w d g) ∧
        ((C.S x).w d g ≤ 1 ↔ (C.S x').w d' g ≤ 1) := edgeInProof_7
  obtain ⟨hE1, hE2Impl⟩ := hE K F D ((C.S x).w d) ((C.S x').w d') ((C.S x).δ d) a
    (algebraMap K F z) hz' ha (fun g hg => (hT g hg).2.2)
  have hT' : ∀ g ∈ Arithmetic.FourTermEighthPowers.algebraMapIff D ((C.S x).δ d) a (algebraMap K F z),
      logLeNatAbs ((C.S x').w d' g) = logLeNatAbs ((C.S x).w d g) - len * primrecSucc ((C.S x).w d g) :=
    fun g hg => (hT g hg).2.1
  have hep := lenIdentity_7 _ _ _ len hT' (fun v => maxWronskianRatio D v a)
    (hE1 _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
  refine ⟨len, hlen, fun i => ?_⟩
  obtain ⟨-, -, hq⟩ := hE2Impl (i, false)
  obtain ⟨g, hg, h1, h2⟩ := hq _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hscImpl := lenIdentity_7 _ _ _ len hT' (fun v => smallerPairValuationRatio v (evalEqZero_3 (algebraMap K F z) i a))
    ⟨g, gMemUnivImage_8 _ hg, h1, h2⟩
  have hb := algebraMapNeZero_22 a z hz ha.ne i
  have hs0 : ∀ v : Valuation F Γ, smallerPairValuationRatio v (evalEqZero_3 (algebraMap K F z) i a) ≠ 0 :=
    fun v => valueNeZero_358 v _ hb
  have he0 : ∀ v : Valuation F Γ, maxWronskianRatio D v a ≠ 0 := fun v => valueNeZero_550 D v a ha
  have heightLeFinrank : ∀ (y : C.V) (e : (C.S y).Dir),
      logLeNatAbs (smallerPairValuationRatio (C.S y).finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a)) =
               logLeNatAbs (smallerPairValuationRatio ((C.S y).w e) (evalEqZero_3 (algebraMap K F z) i a)) ∧
        logLeNatAbs (maxWronskianRatio D (C.S y).finsuppStrictBound a) = logLeNatAbs (maxWronskianRatio D ((C.S y).w e) a) := fun y e =>
    ⟨(iffZeroIffUnfold_2 _ _ (fun g => ((C.S y).size e g).symm) _).1,
      (iffZeroIffUnfold D _ _ (fun g => ((C.S y).size e g).symm) a).1⟩
  obtain ⟨k1Impl, k2Impl⟩ := heightLeFinrank x d
  obtain ⟨k3, k4⟩ := heightLeFinrank x' d'
  unfold inlIdentityInr
  rw [algebraMapIdentity_532 D _ a z hz i, algebraMapIdentity_532 D _ a z hz i,
    algebraMapIdentity_532 D _ a z hz i]
  rw [(mulEqPrimrecSucc_11 (hs0 _) (he0 _)).1, (mulEqPrimrecSucc_11 (hs0 _) (he0 _)).1,
    (mulEqPrimrecSucc_11 (hs0 _) (he0 _)).2, (primrecSuccIdentity_189 (he0 _) (hs0 _)).1,
    (primrecSuccIdentity_189 (he0 _) (hs0 _)).1, (primrecSuccIdentity_189 (he0 _) (hs0 _)).2]
  push_cast
  constructor
  · rw [mul_add]
    linarith
  · rw [mul_sub]
    linarith

theorem primrecSuccEqZero_147 : primrecSucc (0 : Γ) = 0 := by
  unfold primrecSucc
  simp

theorem primrecSuccIdentity_236 (x : Γ) : primrecSucc x⁻¹ = -primrecSucc x := by
  by_cases hx : x = 0
  · subst hx
    simp [primrecSuccEqZero_147]
  · obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    rw [← WithZero.coe_inv]
    unfold primrecSucc
    rw [dite_eq_right WithZero.coe_ne_zero, dite_eq_right WithZero.coe_ne_zero]
    simp only [WithZero.unzero_coe, toAdd_inv]
    rfl

theorem primrecSuccIdentity_188 (x y : Γ) : primrecSucc (x * y) = 0 ∨ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  by_cases hx : x = 0
  · left
    subst hx
    simp [primrecSuccEqZero_147]
  by_cases hy : y = 0
  · left
    subst hy
    simp [primrecSuccEqZero_147]
  right
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨h, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  unfold primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero, dite_eq_right WithZero.coe_ne_zero, dite_eq_right WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd g)).2 + (ofLex (Multiplicative.toAdd h)).2) = _
  ring

theorem primrecSuccIdentity_108 (x y : Γ) : primrecSucc (x / y) = 0 ∨ primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  rw [div_eq_mul_inv]
  rcases primrecSuccIdentity_188 x y⁻¹ with h | h
  · exact Or.inl h
  · right
    rw [h, primrecSuccIdentity_236]
    ring

theorem primrecSuccIdentity_149 (x y : Γ) : primrecSucc (max x y) = primrecSucc x ∨ primrecSucc (max x y) = primrecSucc y := by
  rcases max_choice x y with h | h <;> simp [h]

theorem primrecSuccIdentity_133 (x y : Γ) : primrecSucc (min x y) = primrecSucc x ∨ primrecSucc (min x y) = primrecSucc y := by
  rcases min_choice x y with h | h <;> simp [h]

theorem primrecSuccEqZero_146 {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Γ)
    (h : ∀ i, primrecSucc (f i) = 0) : primrecSucc (Finset.univ.sup f) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  rw [hi]
  exact h i

theorem oneIdentity_373 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · have := pow_lt_one₀ (zero_le : (0 : Γ) ≤ w ζ) h1 (n := 8) (by norm_num)
    rw [h8Impl] at this
    exact absurd this (lt_irrefl 1)
  · exact h1
  · have := one_lt_pow₀ h1 (n := 8) (by norm_num)
    rw [h8Impl] at this
    exact absurd this (lt_irrefl 1)

theorem mulIdentity_1366 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F), (∀ j, evalEqZero_3 ζ i a j = c j * a (σ j)) ∧
      ∀ j, c j = 1 ∨ c j = ζ := by
  fin_cases i
  · exact ⟨Equiv.refl _, fun _ => 1, fun j => by simp [evalEqZero_3], fun _ => Or.inl rfl⟩
  · refine ⟨Equiv.swap 1 2, fun _ => 1, fun j => ?_, fun _ => Or.inl rfl⟩
    fin_cases j <;> simp [evalEqZero_3, Equiv.swap_apply_of_ne_of_ne]
  · refine ⟨Equiv.swap 1 3, ![1, ζ, 1, ζ], fun j => ?_, fun j => ?_⟩
    · fin_cases j <;> simp [evalEqZero_3, Equiv.swap_apply_of_ne_of_ne]
    · fin_cases j <;> simp

theorem mapMulOneMulEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 ≃ Fin 4) (c : Fin 4 → F)
    (hb : ∀ j, b j = c j * a (σ j)) (hc : ∀ j, w (c j) = 1 ∧ D (c j) = 0) :
    maxCoordinateValuation w b = maxCoordinateValuation w a ∧ maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hw : ∀ j, w (b j) = w (a (σ j)) := fun j => by rw [hb, map_mul, (hc j).1, one_mul]
  have hplImpl : ∀ p q, w (coordinateWronskian D b p q) = w (coordinateWronskian D a (σ p) (σ q)) := by
    intro p q
    have : coordinateWronskian D b p q = c p * c q * coordinateWronskian D a (σ p) (σ q) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, (hc p).2, (hc q).2, smul_eq_mul]
      ring
    rw [this, map_mul, map_mul, (hc p).1, (hc q).1, one_mul, one_mul]
  have hn : maxCoordinateValuation w b = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun j _ => (hw j).symm ▸
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ j))
    · refine Finset.sup_le fun j _ => ?_
      have := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ (σ.symm j))
      simpa [hw] using this
  refine ⟨hn, ?_⟩
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (hplImpl q.1 q.2).symm ▸
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (σ.symm q.1, σ.symm q.2))
    simpa [hplImpl] using this

theorem minIdentity_26 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : smallerPairValuationRatio w b = min (firstPairValuationRatio w b) (firstPairValuationRatio w (existsFrameFlat b)) := by
  have hn : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b :=
    (mapMulOneMulEq_6 D w b (existsFrameFlat b) ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) (fun _ => 1)
      (fun j => by fin_cases j <;> simp [existsFrameFlat, Equiv.swap_apply_of_ne_of_ne])
      (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)).1
  have hmono : Monotone fun x : Γ => x / maxCoordinateValuation w b := fun x y hxy => by
    simp only [div_eq_mul_inv]
    rw [mul_comm x, mul_comm y]
    exact mul_le_mul_right hxy _
  unfold smallerPairValuationRatio firstPairValuationRatio
  rw [hn]
  simpa [existsFrameFlat] using hmono.map_min

theorem primrecSuccNonneg_21 (hF : ForAllDataValuationIdentityCondition) (hN : SubmonoidEndPlaceCondition) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (B : Set F) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (hm : PlaceMaxCondition K a)
    (hb : algebraMapIdentity D a ⊆ B) (d : S.Dir)
    (hd : S.LeadInlCarrier B d ∨ ∃ n : ℤ, 0 ≤ n ∧ S.AddSubgroupRealCondition (algebraMapIff D (S.δ d) a (algebraMap K F z)) n d) (i : Fin 3) :
    0 ≤ primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (S.w d) a) ∧
      0 ≤ primrecSucc (inlIdentityInr D (S.w d) (evalEqZero_3 (algebraMap K F z) i a)) := by
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := oneIdentity_373 _ _ hAlgebraMapEqMapPow_3
  have aevalMvPolynomial_21 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  obtain ⟨σ, c, hfam, hc⟩ := mulIdentity_1366 (algebraMap K F z) a i
  have hc' : ∀ j, S.w d (c j) = 1 ∧ D (c j) = 0 := fun j => by
    rcases hc j with h | h <;> rw [h]
    · exact ⟨map_one _, D.map_one_eq_zero⟩
    · exact ⟨hζ, aevalMvPolynomial_21⟩
  have permInProof_11 := mapMulOneMulEq_6 D (S.w d) a _ σ c hfam hc'
  have key : primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a)) = 0 ∧ 0 ≤ primrecSucc (maxWronskianRatio D (S.w d) a) := by
    rcases hd with transcendentalAlgebraMap_9 | ⟨n, hn, hend⟩
    · have h := (hF K F D S a z 1 hz ha d B hb transcendentalAlgebraMap_9).2.2
      have haj : ∀ j, primrecSucc (S.w d (a j)) = 0 := fun j => h _ ⟨j, j, Or.inl rfl⟩
      have hFEqMvPolynomial : ∀ j, primrecSucc (S.w d (evalEqZero_3 (algebraMap K F z) i a j)) = 0 := fun j => by
        rw [hfam j, map_mul, (hc' j).1, one_mul]
        exact haj _
      have hnA : primrecSucc (maxCoordinateValuation (S.w d) a) = 0 := primrecSuccEqZero_146 _ haj
      have hPowEqZeroLtIff : primrecSucc (maxCoordinateValuation (S.w d) a ^ 2) = 0 := by
        rw [pow_two]
        rcases primrecSuccIdentity_188 (maxCoordinateValuation (S.w d) a) (maxCoordinateValuation (S.w d) a) with h1 | h1 <;> omega
      constructor
      · unfold smallerPairValuationRatio
        rw [permInProof_11.1]
        have hm : primrecSucc (min (max (S.w d (evalEqZero_3 (algebraMap K F z) i a 0))
            (S.w d (evalEqZero_3 (algebraMap K F z) i a 1))) (max (S.w d (evalEqZero_3 (algebraMap K F z) i a 2))
            (S.w d (evalEqZero_3 (algebraMap K F z) i a 3)))) = 0 := by
          rcases primrecSuccIdentity_133 (max (S.w d (evalEqZero_3 (algebraMap K F z) i a 0))
            (S.w d (evalEqZero_3 (algebraMap K F z) i a 1))) (max (S.w d (evalEqZero_3 (algebraMap K F z) i a 2))
            (S.w d (evalEqZero_3 (algebraMap K F z) i a 3))) with h1 | h1 <;> rw [h1]
          · rcases primrecSuccIdentity_149 (S.w d (evalEqZero_3 (algebraMap K F z) i a 0))
              (S.w d (evalEqZero_3 (algebraMap K F z) i a 1)) with h2 | h2 <;> rw [h2] <;> exact hFEqMvPolynomial _
          · rcases primrecSuccIdentity_149 (S.w d (evalEqZero_3 (algebraMap K F z) i a 2))
              (S.w d (evalEqZero_3 (algebraMap K F z) i a 3)) with h2 | h2 <;> rw [h2] <;> exact hFEqMvPolynomial _
        rcases primrecSuccIdentity_108 _ (maxCoordinateValuation (S.w d) a) with h1 | h1 <;> omega
      · unfold maxWronskianRatio
        have hs : primrecSucc (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) = 0 :=
          primrecSuccEqZero_146 _ fun q => h _ ⟨q.1, q.2, Or.inr (Or.inr (Or.inr rfl))⟩
        rcases primrecSuccIdentity_108
          (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
          (maxCoordinateValuation (S.w d) a ^ 2) with h1 | h1 <;> omega
    · have h := hN K F D S a z 1 hz ha hm d n hn hend
      have h0 := (h.2.2.2 (i, false)).1
      have h1 := (h.2.2.2 (i, true)).1
      simp only [subMemSubmodule, resultantIffRoots] at h0 h1
      refine ⟨?_, h.2.2.1⟩
      rw [minIdentity_26 D]
      rcases primrecSuccIdentity_133 (firstPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a))
        (firstPairValuationRatio (S.w d) (existsFrameFlat (evalEqZero_3 (algebraMap K F z) i a))) with h2 | h2 <;> rw [h2]
      · exact h0
      · exact h1
  obtain ⟨hs, he⟩ := key
  unfold inlIdentityInr
  rw [permInProof_11.2]
  constructor
  · rcases primrecSuccIdentity_188 (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a)) (maxWronskianRatio D (S.w d) a)
      with h | h <;> omega
  · rcases primrecSuccIdentity_108 (maxWronskianRatio D (S.w d) a) (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a))
      with h | h <;> omega

theorem ofLexIdentity_14 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 ∧
      primrecSucc (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  unfold logLeNatAbs primrecSucc
  rw [dite_eq_right WithZero.coe_ne_zero, dite_eq_right WithZero.coe_ne_zero]
  simp

theorem existsMultiplicative {γ : Γ} (h : γ ≠ 0) :
    ∃ m : Multiplicative (ℝ ×ₗ ℤ), (m : Γ) = γ :=
  ⟨_, WithZero.coe_unzero h⟩

theorem valueNeZero_653 {γ γ' : Γ} (h : γ ≠ 0) (hle : γ ≤ γ') : γ' ≠ 0 := by
  rintro rfl
  exact h (le_antisymm hle zero_le)

theorem primrecSuccIff_76 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' ≤ primrecSucc γ := by
  obtain ⟨m, rfl⟩ := existsMultiplicative h
  obtain ⟨m', rfl⟩ := existsMultiplicative h'
  rw [(ofLexIdentity_14 m).1, (ofLexIdentity_14 m').1, (ofLexIdentity_14 m).2,
    (ofLexIdentity_14 m').2, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem ofLexLe {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  rcases (primrecSuccIff_76 h h').1 hle with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

theorem mulEqPrimrecSucc_16 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' ∧ primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' := by
  obtain ⟨m, rfl⟩ := existsMultiplicative h
  obtain ⟨m', rfl⟩ := existsMultiplicative h'
  rw [← WithZero.coe_mul, (ofLexIdentity_14 _).1, (ofLexIdentity_14 _).2,
    (ofLexIdentity_14 m).1, (ofLexIdentity_14 m).2, (ofLexIdentity_14 m').1,
    (ofLexIdentity_14 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 + (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem primrecSuccIdentity_217 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ / γ') = logLeNatAbs γ - logLeNatAbs γ' ∧ primrecSucc (γ / γ') = primrecSucc γ - primrecSucc γ' := by
  obtain ⟨m, rfl⟩ := existsMultiplicative h
  obtain ⟨m', rfl⟩ := existsMultiplicative h'
  rw [← WithZero.coe_div, (ofLexIdentity_14 _).1, (ofLexIdentity_14 _).2,
    (ofLexIdentity_14 m).1, (ofLexIdentity_14 m).2, (ofLexIdentity_14 m').1,
    (ofLexIdentity_14 m').2]
  refine ⟨rfl, ?_⟩
  show -((ofLex (Multiplicative.toAdd m)).2 - (ofLex (Multiplicative.toAdd m')).2) = _
  ring

theorem maxIdentity_145 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (ofLexLe hx hy h)]
  · rw [max_eq_left h, max_eq_left (ofLexLe hy hx h)]

theorem minIdentity_14 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (min x y) = min (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (ofLexLe hx hy h)]
  · rw [min_eq_right h, min_eq_right (ofLexLe hy hx h)]

theorem maxDistinct_7 {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ logLeNatAbs y = logLeNatAbs y') :
    max x y ≠ 0 ∧ max x' y' ≠ 0 ∧ logLeNatAbs (max x y) = logLeNatAbs (max x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6Impl⟩ := hy
  refine ⟨valueNeZero_653 h1 (le_max_left _ _), valueNeZero_653 h2 (le_max_left _ _), ?_⟩
  rw [maxIdentity_145 h1 h4, maxIdentity_145 h2 h5, h3, h6Impl]

theorem minDistinct {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ logLeNatAbs y = logLeNatAbs y') :
    min x y ≠ 0 ∧ min x' y' ≠ 0 ∧ logLeNatAbs (min x y) = logLeNatAbs (min x' y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6Impl⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [minIdentity_14 h1 h4, minIdentity_14 h2 h5, h3, h6Impl]

theorem divNeZeroNe {x x' y y' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : y ≠ 0 ∧ y' ≠ 0 ∧ logLeNatAbs y = logLeNatAbs y') :
    x / y ≠ 0 ∧ x' / y' ≠ 0 ∧ logLeNatAbs (x / y) = logLeNatAbs (x' / y') := by
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨h4, h5, h6Impl⟩ := hy
  refine ⟨div_ne_zero h1 h4, div_ne_zero h2 h5, ?_⟩
  rw [(primrecSuccIdentity_217 h1 h4).1, (primrecSuccIdentity_217 h2 h5).1, h3, h6Impl]

theorem powDistinct_34 {x x' : Γ} (hx : x ≠ 0 ∧ x' ≠ 0 ∧ logLeNatAbs x = logLeNatAbs x') :
    x ^ 2 ≠ 0 ∧ x' ^ 2 ≠ 0 ∧ logLeNatAbs (x ^ 2) = logLeNatAbs (x' ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨pow_ne_zero _ h1, pow_ne_zero _ h2, ?_⟩
  rw [pow_two, pow_two, (mulEqPrimrecSucc_16 h1 h1).1, (mulEqPrimrecSucc_16 h2 h2).1, h3]

theorem supDistinct {F ι : Type} [Field F] (s : Finset ι) (u v : Valuation F Γ)
    (f : ι → F) (hs : ∀ g, logLeNatAbs (u g) = logLeNatAbs (v g)) (q0 : ι) (h0 : q0 ∈ s) (hq0Impl : f q0 ≠ 0) :
    (s.sup fun q => u (f q)) ≠ 0 ∧ (s.sup fun q => v (f q)) ≠ 0 ∧
      logLeNatAbs (s.sup fun q => u (f q)) = logLeNatAbs (s.sup fun q => v (f q)) := by
  have hNeInProof : s.Nonempty := ⟨q0, h0⟩
  obtain ⟨q1Impl, hq1Impl, e1⟩ := Finset.exists_mem_eq_sup s hNeInProof fun q => u (f q)
  obtain ⟨q2Impl, hq2Impl, e2⟩ := Finset.exists_mem_eq_sup s hNeInProof fun q => v (f q)
  have a1 : v (f q1Impl) ≤ v (f q2Impl) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) hq1Impl
  have a2 : u (f q2Impl) ≤ u (f q1Impl) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) hq2Impl
  have a3 : u (f q0) ≤ u (f q1Impl) := by
    rw [← e1]; exact Finset.le_sup (f := fun q => u (f q)) h0
  have a4Impl : v (f q0) ≤ v (f q2Impl) := by
    rw [← e2]; exact Finset.le_sup (f := fun q => v (f q)) h0
  have n1 : u (f q1Impl) ≠ 0 := valueNeZero_653 ((u.ne_zero_iff).2 hq0Impl) a3
  have n2Impl : v (f q2Impl) ≠ 0 := valueNeZero_653 ((v.ne_zero_iff).2 hq0Impl) a4Impl
  have hNeZeroIffDistinct : v (f q1Impl) ≠ 0 := (v.ne_zero_iff).2 ((u.ne_zero_iff).1 n1)
  have hNeZeroIffDistinct_2 : u (f q2Impl) ≠ 0 := (u.ne_zero_iff).2 ((v.ne_zero_iff).1 n2Impl)
  rw [e1, e2]
  refine ⟨n1, n2Impl, le_antisymm ?_ ?_⟩
  · rw [hs]; exact ofLexLe hNeZeroIffDistinct n2Impl a1
  · rw [← hs]; exact ofLexLe hNeZeroIffDistinct_2 n1 a2

theorem primrecSuccEqZero_162 {F ι : Type} [Field F] (s : Finset ι) (v : Valuation F Γ)
    (f : ι → F) (hvImpl : ∀ g, primrecSucc (v g) = 0) (hNeInProof : s.Nonempty) :
    primrecSucc (s.sup fun q => v (f q)) = 0 := by
  obtain ⟨q1Impl, -, e1⟩ := Finset.exists_mem_eq_sup s hNeInProof fun q => v (f q)
  rw [e1]
  exact hvImpl _

theorem primrecSuccIdentity_191 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) :
    primrecSucc (max x y) = 0 ∧ primrecSucc (min x y) = 0 := by
  constructor
  · rcases max_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption

theorem primrecSuccDistinct_3 {x y : Γ} (hx : x ≠ 0 ∧ primrecSucc x = 0) (hy : y ≠ 0 ∧ primrecSucc y = 0) :
    x / y ≠ 0 ∧ primrecSucc (x / y) = 0 := by
  refine ⟨div_ne_zero hx.1 hy.1, ?_⟩
  rw [(primrecSuccIdentity_217 hx.1 hy.1).2, hx.2, hy.2, sub_zero]

theorem powNePrimrecSucc {x : Γ} (hx : x ≠ 0 ∧ primrecSucc x = 0) : x ^ 2 ≠ 0 ∧ primrecSucc (x ^ 2) = 0 := by
  refine ⟨pow_ne_zero _ hx.1, ?_⟩
  rw [pow_two, (mulEqPrimrecSucc_16 hx.1 hx.1).2, hx.2, add_zero]

theorem baseNeZeroIffNe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u v : Valuation F Γ) (b : Fin 4 → F)
    (hs : ∀ g, logLeNatAbs (u g) = logLeNatAbs (v g)) (hb : ∀ k, b k ≠ 0) (hp : coordinateWronskian D b 0 1 ≠ 0) :
    inlIdentityInr D u b ≠ 0 ∧ inlIdentityInr D v b ≠ 0 ∧ logLeNatAbs (inlIdentityInr D u b) = logLeNatAbs (inlIdentityInr D v b) := by
  have base : ∀ k, u (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ logLeNatAbs (u (b k)) = logLeNatAbs (v (b k)) :=
    fun k => ⟨(u.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), hs _⟩
  have hA : (Finset.univ.sup fun k : Fin 4 => u (b k)) ≠ 0 ∧
      (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      logLeNatAbs (Finset.univ.sup fun k : Fin 4 => u (b k)) =
        logLeNatAbs (Finset.univ.sup fun k : Fin 4 => v (b k)) :=
    supDistinct Finset.univ u v b hs 0 (Finset.mem_univ _) (hb 0)
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (coordinateWronskian D b q.1 q.2)) ≠ 0 ∧
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) ≠ 0 ∧
      logLeNatAbs (Finset.univ.sup fun q : Fin 4 × Fin 4 => u (coordinateWronskian D b q.1 q.2)) =
        logLeNatAbs (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) :=
    supDistinct Finset.univ u v (fun q : Fin 4 × Fin 4 => coordinateWronskian D b q.1 q.2) hs (0, 1)
      (Finset.mem_univ _) hp
  have hM := minDistinct (maxDistinct_7 (base 0) (base 1))
    (maxDistinct_7 (base 2) (base 3))
  exact divNeZeroNe (divNeZeroNe hS (powDistinct_34 hA))
    (divNeZeroNe hM hA)

theorem primrecSuccEqZero_145 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hvImpl : ∀ g, primrecSucc (v g) = 0)
    (hb : ∀ k, b k ≠ 0) (hp : coordinateWronskian D b 0 1 ≠ 0) : primrecSucc (inlIdentityInr D v b) = 0 := by
  have hA : (Finset.univ.sup fun k : Fin 4 => v (b k)) ≠ 0 ∧
      primrecSucc (Finset.univ.sup fun k : Fin 4 => v (b k)) = 0 :=
    ⟨(supDistinct Finset.univ v v b (fun _ => rfl) 0 (Finset.mem_univ _) (hb 0)).1,
      primrecSuccEqZero_162 Finset.univ v b hvImpl Finset.univ_nonempty⟩
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) ≠ 0 ∧
      primrecSucc (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) = 0 :=
    ⟨(supDistinct Finset.univ v v (fun q : Fin 4 × Fin 4 => coordinateWronskian D b q.1 q.2)
        (fun _ => rfl) (0, 1) (Finset.mem_univ _) hp).1,
      primrecSuccEqZero_162 Finset.univ v (fun q : Fin 4 × Fin 4 => coordinateWronskian D b q.1 q.2) hvImpl
        Finset.univ_nonempty⟩
  have base : ∀ k, v (b k) ≠ 0 ∧ v (b k) ≠ 0 ∧ logLeNatAbs (v (b k)) = logLeNatAbs (v (b k)) :=
    fun k => ⟨(v.ne_zero_iff).2 (hb k), (v.ne_zero_iff).2 (hb k), rfl⟩
  have hM : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 ∧
      primrecSucc (min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3)))) = 0 :=
    ⟨(minDistinct (maxDistinct_7 (base 0) (base 1))
        (maxDistinct_7 (base 2) (base 3))).1,
      (primrecSuccIdentity_191 (primrecSuccIdentity_191 (hvImpl (b 0)) (hvImpl (b 1))).1
        (primrecSuccIdentity_191 (hvImpl (b 2)) (hvImpl (b 3))).1).2⟩
  exact (primrecSuccDistinct_3 (primrecSuccDistinct_3 hS (powNePrimrecSucc hA))
    (primrecSuccDistinct_3 hM hA)).2

theorem powBoundOneBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : SubMatrixRelEqCases D a) :
    SubMatrixRelEqCases D ![a 0, a 2, a 1, a 3] := by
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, algebraMapInProof_147⟩ := ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · show a 0 ^ 8 + a 3 ^ 8 = a 2 ^ 8 + a 1 ^ 8
    linear_combination heq
  · intro k
    fin_cases k
    exacts [hNeInProof 0, hNeInProof 2, hNeInProof 1, hNeInProof 3]
  · exact ⟨powBoundInProof, oneMemPow, oneBound⟩
  · intro r s hrs
    have hσ : Function.Injective (![0, 2, 1, 3] : Fin 4 → Fin 4) := by decide
    have e : coordinateWronskian D ![a 0, a 2, a 1, a 3] r s =
        coordinateWronskian D a ((![0, 2, 1, 3] : Fin 4 → Fin 4) r) ((![0, 2, 1, 3] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> rfl
    rw [e]
    exact algebraMapInProof_147 _ _ (hσ.ne hrs)

theorem powBoundOneBound_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : SubMatrixRelEqCases D a) (ζ : F) (hζ : ζ ^ 8 = -1)
    (aevalMvPolynomial_21 : D ζ = 0) : SubMatrixRelEqCases D ![a 0, ζ * a 3, a 2, ζ * a 1] := by
  obtain ⟨heq, hNeInProof, ⟨oneMemPow, powBoundInProof, oneBound⟩, algebraMapInProof_147⟩ := ha
  have hValueNonneg_2 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 = (ζ * a 3) ^ 8 + a 2 ^ 8
    linear_combination heq + (a 1 ^ 8 - a 3 ^ 8) * hζ
  · intro k
    fin_cases k
    exacts [hNeInProof 0, mul_ne_zero hValueNonneg_2 (hNeInProof 3), hNeInProof 2, mul_ne_zero hValueNonneg_2 (hNeInProof 1)]
  · show a 0 ^ 8 ≠ (ζ * a 3) ^ 8
    intro h
    apply oneBound
    linear_combination h + a 3 ^ 8 * hζ
  · exact powBoundInProof
  · show a 0 ^ 8 + (ζ * a 1) ^ 8 ≠ 0
    intro h
    apply oneMemPow
    linear_combination h - a 1 ^ 8 * hζ
  · intro r s hrs
    have hσ : Function.Injective (![0, 3, 2, 1] : Fin 4 → Fin 4) := by decide
    have hc : ∀ r, (![1, ζ, 1, ζ] : Fin 4 → F) r ≠ 0 := by
      intro r
      fin_cases r
      exacts [one_ne_zero, hValueNonneg_2, one_ne_zero, hValueNonneg_2]
    have e : coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] r s =
        (![1, ζ, 1, ζ] : Fin 4 → F) r * (![1, ζ, 1, ζ] : Fin 4 → F) s *
          coordinateWronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) r) ((![0, 3, 2, 1] : Fin 4 → Fin 4) s) := by
      fin_cases r <;> fin_cases s <;> simp [coordinateWronskian, Derivation.leibniz, aevalMvPolynomial_21] <;> ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero (hc r) (hc s)) (algebraMapInProof_147 _ _ (hσ.ne hrs))

theorem algebraMapInProof_130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (i : Fin 3) : SubMatrixRelEqCases D (evalEqZero_3 (algebraMap K F z) i a) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  fin_cases i
  · exact ha
  · exact powBoundOneBound_7 D a ha
  · exact powBoundOneBound_8 D a ha _ hζ (D.map_algebraMap z)

theorem algebraMapNePrimrecSucc_2 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (i : Fin 3) :
    SubMatrixRelEqCases D (evalEqZero_3 (algebraMap K F z) i a) ∧ inlIdentityInr D S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) ≠ 0 ∧
      primrecSucc (inlIdentityInr D S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a)) = 0 ∧
      ∀ d, 0 ≤ primrecSucc (inlIdentityInr D (S.w d) (evalEqZero_3 (algebraMap K F z) i a)) →
        inlIdentityInr D (S.w d) (evalEqZero_3 (algebraMap K F z) i a) ≤ inlIdentityInr D S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) := by
  have aevalElim_16 := algebraMapInProof_130 D a z hz ha i
  have hb := aevalElim_16.ne
  have hp := aevalElim_16.atTopAlgebraMap 0 1 (by decide)
  have h0 := baseNeZeroIffNe D S.finsuppStrictBound S.finsuppStrictBound _ (fun _ => rfl) hb hp
  have subgroupZMod_3 := primrecSuccEqZero_145 D S.finsuppStrictBound _ S.hPrimrecSuccEqZero hb hp
  refine ⟨aevalElim_16, h0.1, subgroupZMod_3, fun d hd => ?_⟩
  obtain ⟨hn1, hn2, hl⟩ := baseNeZeroIffNe D (S.w d) S.finsuppStrictBound _ (S.size d) hb hp
  exact (primrecSuccIff_76 hn1 hn2).2 (Or.inr ⟨hl, by rw [subgroupZMod_3]; exact hd⟩)

end inlPrimrecSucc

theorem inlPrimrecSucc : PlaceMaxPermConditionCondition := by
  intro hC hT hF hN coreInProof_94 hE hO hFu hNu hSp K F _ _ _ _ _ D a z B C hz ha hm hb polynomialPadicAlgCl_2
  obtain ⟨⟨inlInProof, dirInProof_11⟩, X, ⟨x0, hTopEqPosOfNeZero⟩, hallImpl⟩ := hE K F D a z B C hz ha hm hb polynomialPadicAlgCl_2
  have hX : X ≠ 0 := hTopEqPosOfNeZero.1.1
  have hPrimrecSuccEqZero_3 : primrecSucc X = 0 := hTopEqPosOfNeZero.1.2.1
  have step : ∀ x d x' d', C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
      xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Top (C.S x') a (algebraMap K F z) X :=
    fun x d x' d' he h => hallImpl x' (inlPrimrecSucc.algebraMapEqPow_3 hT coreInProof_94 K F D a z B C hz ha X hX hPrimrecSuccEqZero_3 x x' d d' he h)
  refine ⟨X, hX, ?_⟩
  rcases inlPrimrecSucc.algebraMapInProof_88 hC K F D (C.S x0) a z X hz ha hTopEqPosOfNeZero with hout | ⟨i, hAlgebraMap_8⟩
  · left
    have hAlgebraMapEqBy_5 : ∀ x, PostCarrier D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) X ∧ Top (C.S x) a (algebraMap K F z) X := by
      refine inlPrimrecSucc.backRelation C _ ?_ x0 ⟨hout, hTopEqPosOfNeZero⟩
      rintro x d x' d' he ⟨subringIdentity_59, htx⟩
      have subgroupZMod_3 := hO K F D (C.S x) a z X hz ha htx subringIdentity_59 d
      have ht' := step x d x' d' he subgroupZMod_3.2.1
      refine ⟨⟨?_, ht'.2.1, ht'.2.2.1⟩, ht'⟩
      rintro ⟨q, hq⟩
      obtain ⟨s, hs⟩ := ((hT K F D (C.S x') a z X hz ha).2 d').2.2 q.1 ⟨q.2, hq⟩
      exact subgroupZMod_3.1 ⟨(q.1, s), (inlPrimrecSucc.algebraMapIff_56 coreInProof_94 K F D a z B C hz ha x x' d d' he (q.1, s)).2 hs⟩
    intro x d
    exact hO K F D (C.S x) a z X hz ha (hAlgebraMapEqBy_5 x).2 (hAlgebraMapEqBy_5 x).1 d
  · by_cases hfull : FullImpl D (C.S x0).finsuppStrictBound (C.S x0).δ0 (evalEqZero_3 (algebraMap K F z) i a) X
    · right
      have hflatImpl : ∀ x, Flat (C.S x) (evalEqZero_3 (algebraMap K F z) i a) X := by
        refine inlPrimrecSucc.backRelation C _ ?_ x0 (hFu K F D (C.S x0) a z X hz ha hTopEqPosOfNeZero i hfull)
        intro x d x' d' he hfx
        have hfd := hfx.2.2.2 d
        have ht' := step x d x' d' he (inlPrimrecSucc.algebraMapEqPow_14 hC K F D (C.S x) a z X hz ha i d hfd.1)
        have hFiniteDimensionalIdentity_4 := inlPrimrecSucc.fullAlgebraMap_2 hC coreInProof_94 K F D a z B C hz ha X x x' d d' he ht' i hfd
        obtain ⟨s, hs, -, -⟩ := hFiniteDimensionalIdentity_4.1
        have hz' := inlPrimrecSucc.algebraMapInProof_110 hC hT hO K F D (C.S x') a z X hz ha ht' i s d' hs
        have hFullEqBy : FullImpl D (C.S x').finsuppStrictBound (C.S x').δ0 (evalEqZero_3 (algebraMap K F z) i a) X := by
          by_contra hn
          exact (hNu K F D (C.S x') a z X hz ha ht' i hz' hn).2.1 d' hFiniteDimensionalIdentity_4
        exact hFu K F D (C.S x') a z X hz ha ht' i hFullEqBy
      have := C.finite
      have : Nonempty C.V := ⟨x0⟩
      obtain ⟨x1, hx1⟩ := Finite.exists_max fun x => logLeNatAbs (inlIdentityInr D (C.S x).finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a))
      generalize hL : inlIdentityInr D (C.S x1).finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) = L at hx1
      have hmax : ∀ x, inlIdentityInr D (C.S x).finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) = L → EtaleCoordinatesCondition_4 (C.S x) (evalEqZero_3 (algebraMap K F z) i a) L := by
        intro x hx
        obtain ⟨hOfLex_4, -, -, hle⟩ := inlPrimrecSucc.algebraMapNePrimrecSucc_2 K F D (C.S x) a z hz ha i
        have hst := hSp K F D (C.S x) (evalEqZero_3 (algebraMap K F z) i a) z X hz hOfLex_4 (hflatImpl x) (fun d => hle d (by
          rcases C.kinds x d with ⟨⟨x', d'⟩, he⟩ | hk | hk
          · obtain ⟨len, hlen, hI⟩ := inlPrimrecSucc.lenEqAlgebraMap coreInProof_94 K F D a z B C hz ha x x' d d' he
            exact inlPrimrecSucc.oNonneg hlen (hI i).2 (hx1 x') (by rw [hx])
          · exact (inlPrimrecSucc.primrecSuccNonneg_21 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).2
          · exact (inlPrimrecSucc.primrecSuccNonneg_21 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).2))
        rw [hx] at hst
        exact hst
      have hM : ∀ x, inlIdentityInr D (C.S x).finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) = L := by
        refine inlPrimrecSucc.backRelation C _ ?_ x1 hL
        intro x d x' d' he hx
        have hst := hmax x hx
        obtain ⟨-, hNeInProof, subgroupZMod_3, -⟩ := inlPrimrecSucc.algebraMapNePrimrecSucc_2 K F D (C.S x) a z hz ha i
        obtain ⟨-, hne', hPrimrecSuccEqZero_8, -⟩ := inlPrimrecSucc.algebraMapNePrimrecSucc_2 K F D (C.S x') a z hz ha i
        obtain ⟨len, -, hI⟩ := inlPrimrecSucc.lenEqAlgebraMap coreInProof_94 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).2
        have h2 : primrecSucc (inlIdentityInr D ((C.S x).w d) (evalEqZero_3 (algebraMap K F z) i a)) = 0 := by
          rw [hst.2.1 d, ← hx]; exact subgroupZMod_3
        rw [h2] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [← hx]
        exact inlPrimrecSucc.unfoldPrimrecSuccEq hne' hNeInProof h1 (by rw [hPrimrecSuccEqZero_8, subgroupZMod_3])
      exact ⟨i, L, fun x => ⟨hflatImpl x, hmax x (hM x)⟩⟩
    · exfalso
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : C.V → ℝ, ∀ x,
          Φ x = logLeNatAbs (smallerPairValuationRatio (C.S x).finsuppStrictBound (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (C.S x).finsuppStrictBound a) := ⟨_, fun _ => rfl⟩
      obtain ⟨Z, hZImpl⟩ : ∃ Z : C.V → Prop, ∀ x, Z x ↔ (Top (C.S x) a (algebraMap K F z) X ∧
          MaxNonnegativeFullCondition D (C.S x).finsuppStrictBound (C.S x).δ0 (evalEqZero_3 (algebraMap K F z) i a) X ∧
          ¬ FullImpl D (C.S x).finsuppStrictBound (C.S x).δ0 (evalEqZero_3 (algebraMap K F z) i a) X) := ⟨_, fun _ => Iff.rfl⟩
      have hnext : ∀ x d x' d', Z x → C.Edge ⟨x, d⟩ ⟨x', d'⟩ →
          xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 → Z x' := by
        intro x d x' d' hx he hxi
        rw [hZImpl] at hx
        have ht' := step x d x' d' he hxi
        obtain ⟨s, hs, -, -⟩ := hx.2.1
        obtain ⟨s', hs'⟩ := ((hT K F D (C.S x) a z X hz ha).2 d).2.2 i ⟨s, hs⟩
        have hr' := (inlPrimrecSucc.algebraMapIff_56 coreInProof_94 K F D a z B C hz ha x x' d d' he (i, s')).1 hs'
        rw [hZImpl]
        refine ⟨ht', inlPrimrecSucc.algebraMapInProof_110 hC hT hO K F D (C.S x') a z X hz ha ht' i s' d' hr', ?_⟩
        intro hf
        have hfl := hFu K F D (C.S x') a z X hz ha ht' i hf
        have hback := inlPrimrecSucc.fullAlgebraMap_2 hC coreInProof_94 K F D a z B C hz ha X x' x d' d (C.symm _ _ he) hx.1 i
          (hfl.2.2.2 d')
        exact (hNu K F D (C.S x) a z X hz ha hx.1 i hx.2.1 hx.2.2).2.1 d hback
      have := C.finite
      obtain ⟨x1, hExistsMaxImageToFinite, hx1⟩ := Set.exists_max_image {x | Z x} Φ (Set.toFinite _)
        ⟨x0, (hZImpl x0).2 ⟨hTopEqPosOfNeZero, hAlgebraMap_8, hfull⟩⟩
      have hM : ∀ x, Z x ∧ Φ x = Φ x1 := by
        refine inlPrimrecSucc.backRelation C _ ?_ x1 ⟨hExistsMaxImageToFinite, rfl⟩
        rintro x d x' d' he ⟨hx, polynomialAeval_27⟩
        have hx' := (hZImpl x).1 hx
        have mvPolynomialInProof_1019 := hNu K F D (C.S x) a z X hz ha hx'.1 i hx'.2.1 hx'.2.2
        have hdir : ∀ d, xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) = X ^ 2 →
            0 ≤ primrecSucc (smallerPairValuationRatio ((C.S x).w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D ((C.S x).w d) a) := by
          intro d hd
          rcases C.kinds x d with ⟨⟨x'', d''⟩, heImpl⟩ | hk | hk
          · have hZImpl_2 := hnext x d x'' d'' hx heImpl hd
            obtain ⟨len, hlen, hI⟩ := inlPrimrecSucc.lenEqAlgebraMap coreInProof_94 K F D a z B C hz ha x x'' d d'' heImpl
            have h2 := hx1 x'' hZImpl_2
            rw [hΦ, hΦ] at h2
            rw [hΦ, hΦ] at polynomialAeval_27
            exact inlPrimrecSucc.oNonneg hlen (hI i).1 h2 polynomialAeval_27
          · exact (inlPrimrecSucc.primrecSuccNonneg_21 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inl hk) i).1
          · exact (inlPrimrecSucc.primrecSuccNonneg_21 hF hN K F D (C.S x) a z B hz ha hm hb d (Or.inr hk) i).1
        obtain ⟨hxi, hMulVecMulVec⟩ := mvPolynomialInProof_1019.2.2 hdir d
        refine ⟨hnext x d x' d' hx he hxi, ?_⟩
        obtain ⟨len, -, hI⟩ := inlPrimrecSucc.lenEqAlgebraMap coreInProof_94 K F D a z B C hz ha x x' d d' he
        have h1 := (hI i).1
        rw [hMulVecMulVec] at h1
        simp only [Int.cast_zero, mul_zero, sub_zero] at h1
        rw [hΦ x', h1, ← hΦ x]
        exact polynomialAeval_27
      have hxm := (hZImpl inlInProof).1 (hM inlInProof).1
      exact (hNu K F D (C.S inlInProof) a z X hz ha hxm.1 i hxm.2.1 hxm.2.2).1 dirInProof_11

end Arithmetic.FourTermEighthPowers
end
end

/- Source module DirectionalValuations.NeZeroIffExistsDir -/
section
noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace neZeroIffExists

theorem withZeroNeZeroIffExistsLt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (subgroupZMod_3 : primrecSucc x = primrecSucc y) (h : x < y) : logLeNatAbs x < logLeNatAbs y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at subgroupZMod_3 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem xLtY {x y : Γ} (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem aEqB_16 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc x = primrecSucc y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem powLePowLeftSuccLeSuccLe {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem primrecSuccIdentity {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem primrecSuccEqZero_32 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [primrecSucc]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity h0 h1, hx, hy, add_zero]

theorem primrecSuccEqZero_127 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem charZeroInProof_9 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem w2Impl {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have := charZeroInProof_9 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply aEqB_16 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.hPrimrecSuccEqZero, e, S.const]

theorem primrecSuccIdentity_206 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  constructor <;> simp [logLeNatAbs, primrecSucc] <;> rfl

theorem oneStrictBound_50 {γ : Γ} (h : logLeNatAbs γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · exact xLtY one_ne_zero (by rw [primrecSuccIdentity_206.1]; exact h) h0

theorem oneBound_383 {γ : Γ} (hl : logLeNatAbs γ ≤ 0) (ho : primrecSucc γ = 0) : γ ≤ 1 := by
  rcases hl.lt_or_eq with h | h
  · exact (oneStrictBound_50 h).le
  · by_cases h0 : γ = 0
    · rw [h0]; exact zero_le
    · exact (aEqB_16 h0 one_ne_zero (h.trans primrecSuccIdentity_206.1.symm)
        (ho.trans primrecSuccIdentity_206.2.symm)).le

theorem valueNonpos_26 {γ : Γ} (h0 : γ ≠ 0) (h : γ ≤ 1) : logLeNatAbs γ ≤ 0 :=
  (powLePowLeftSuccLeSuccLe h0 h).trans primrecSuccIdentity_206.1.le

theorem oneStrictBound_31 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} (h : S.finsuppStrictBound g < 1) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_lt_one
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply oneStrictBound_50
  rw [S.size]
  exact (withZeroNeZeroIffExistsLt h0 one_ne_zero ((S.hPrimrecSuccEqZero g).trans primrecSuccIdentity_206.2.symm) h).trans_eq
    primrecSuccIdentity_206.1

theorem oneBound_468 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g : F} (h : S.w d g ≤ 1) :
    S.finsuppStrictBound g ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply oneBound_383 _ (S.hPrimrecSuccEqZero g)
  rw [← S.size d]
  exact valueNonpos_26 ((Valuation.ne_zero_iff _).mpr hg) h

theorem algebraMapLeOne_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K)
    (h : S.finsuppStrictBound (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) ≤ 1 := by
  by_cases hg : algebraMap K F c = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply oneBound_383 _ (S.const d c)
  rw [S.size d]
  exact valueNonpos_26 ((Valuation.ne_zero_iff _).mpr hg) h

theorem oneBound_416 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {g : F} (hg : S.finsuppStrictBound g ≤ 1) (c : K)
    (hc : S.finsuppStrictBound (g - algebraMap K F c) < 1) (d : S.Dir) : S.w d g ≤ 1 := by
  have h1 : S.finsuppStrictBound (algebraMap K F c) ≤ 1 := by
    have := Valuation.map_sub S.finsuppStrictBound g (g - algebraMap K F c)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hg hc.le)
  have h2 := Valuation.map_add (S.w d) (algebraMap K F c) (g - algebraMap K F c)
  rw [add_sub_cancel] at h2
  exact h2.trans (max_le (algebraMapLeOne_41 S d c h1) (oneStrictBound_31 S d hc).le)

theorem iffValuationNeZeroIff_5 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvImpl : v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_div]
  exact div_le_one₀ (zero_lt_iff.mpr hvImpl)

theorem getMemUnivImage_3 {F : Type} [Field F] {L : List F} (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ univImage 200 L := by
  refine ⟨fun m => if m = p then 1 else if m = q then -1 else 0, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul p q hpq]
    · simp [hpq.symm, div_eq_mul_inv]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem getIdentity_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    ∃ h : k.val + 1 < (FourTermEighthPowers.rangeEqTop D δ a ζ).length,
      (FourTermEighthPowers.rangeEqTop D δ a ζ).get ⟨k.val + 1, h⟩ = a k := by
  have hl : 5 ≤ (FourTermEighthPowers.rangeEqTop D δ a ζ).length := by
    simp [FourTermEighthPowers.rangeEqTop]
  refine ⟨by omega, ?_⟩
  fin_cases k <;> simp [FourTermEighthPowers.rangeEqTop]

theorem getIdentityCondInrMem {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {k i : Fin 4} (h : k ≠ i) :
    a k / a i ∈ FourTermEighthPowers.algebraMapIff D δ a ζ := by
  obtain ⟨hk, algebraMapIdentity_6⟩ := getIdentity_3 D δ a ζ k
  obtain ⟨hi, condInr⟩ := getIdentity_3 D δ a ζ i
  rw [← algebraMapIdentity_6, ← condInr]
  exact getMemUnivImage_3 _ _ fun e => h (Fin.ext (by have := Fin.mk.inj_iff.mp e; omega))

theorem valueNeZero_504 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {a : Fin 4 → F} (ha : FourTermEighthPowers.SubMatrixRelEqCases D a) {i j : Fin 4} (hij : i ≠ j) :
    D (a i / a j) ≠ 0 := by
  intro h0
  apply ha.atTopAlgebraMap i j hij
  have e : a i = a i / a j * a j := (div_mul_cancel₀ _ (ha.ne j)).symm
  have hD : D (a i) = a i / a j * D (a j) := by
    conv_lhs => rw [e]
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  rw [coordinateWronskian, hD, show a j * (a i / a j * D (a j)) = a i * D (a j) by
    field_simp [ha.ne j], sub_self]

theorem oneBound_438 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hNeInProof : ∀ k, a k ≠ 0)
    (hS : ¬ MatrixAlgCondition S a) {i : Fin 4} (hi : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir) (k : Fin 4) :
    S.w d (a k / a i) ≤ 1 := by
  simp only [MatrixAlgCondition, not_exists, not_and, not_forall, not_not] at hS
  obtain ⟨c, hc⟩ := hS i k hi
  refine oneBound_416 S ?_ c hc d
  rw [iffValuationNeZeroIff_5 _ (hNeInProof i), hi]
  exact Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)

theorem lenEdgeEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => FourTermEighthPowers.algebraMapIff D δ a ζ) (hNeInProof : ∀ k, a k ≠ 0) (x y : C.V)
    (d : (C.S x).Dir) (d' : (C.S y).Dir) (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) (hx : ¬ MatrixAlgCondition (C.S x) a)
    {i : Fin 4} (hi : (C.S x).finsuppStrictBound (a i) = maxCoordinateValuation (C.S x).finsuppStrictBound a) :
    (C.S y).finsuppStrictBound (a i) = maxCoordinateValuation (C.S y).finsuppStrictBound a := by
  obtain ⟨-, len, -, hg⟩ := C.edge _ _ he
  have hk : ∀ k, (C.S y).finsuppStrictBound (a k) ≤ (C.S y).finsuppStrictBound (a i) := by
    intro k
    rw [← iffValuationNeZeroIff_5 _ (hNeInProof i)]
    by_cases hki : k = i
    · rw [hki, div_self (hNeInProof i), Valuation.map_one]
    apply oneBound_468 (C.S y) d'
    exact ((hg _ (getIdentityCondInrMem D _ a ζ hki)).2.2).mp
      (oneBound_438 (C.S x) a hNeInProof hx hi d k)
  apply le_antisymm (Finset.le_sup (f := fun k => (C.S y).finsuppStrictBound (a k)) (Finset.mem_univ i))
  exact Finset.sup_le fun k _ => hk k

theorem existsNotExistsExistsMemEqSup {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) {B : Set F} (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ)
    (hC : Core C) (ha : SubMatrixRelEqCases D a) (hB : algebraMapIdentity D a ⊆ B) : ∃ x, MatrixAlgCondition (C.S x) a := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (C.S C.root).finsuppStrictBound (a k)
  have hP : ∀ x, (C.S x).finsuppStrictBound (a i) = maxCoordinateValuation (C.S x).finsuppStrictBound a := by
    intro x
    have hcx := C.conn x
    induction hcx with
    | refl => exact hi.symm
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact lenEdgeEq a ζ C ha.ne _ _ d d' he (hno _) ih
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, d, hlt⟩ := hC.full (a i) (hB ⟨i, i, Or.inl rfl⟩) (a j) (hB ⟨j, j, Or.inl rfl⟩)
    (valueNeZero_504 ha hj.symm)
  have hle := oneBound_438 (C.S x) a ha.ne (hno x) (hP x) d j
  rw [iffValuationNeZeroIff_5 _ (ha.ne i)] at hle
  exact absurd hlt (not_lt.mpr hle)

theorem primrecSuccIdentity_198 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem primrecSuccEqZero_89 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine primrecSuccEqZero_32 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [primrecSucc]
  rw [primrecSuccIdentity_198 h1, hy, neg_zero]

theorem primrecSuccEqZero_80 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [primrecSucc]
    rfl
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_32 ih hx

theorem primrecSuccEqZero_8 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, primrecSucc (f i) = 0) : primrecSucc (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show primrecSucc ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [primrecSucc]
  | insert b s hb ih => rw [Finset.sup_insert]; exact primrecSuccEqZero_127 (h b) ih

theorem primrecSuccIdentity_150 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : ∀ g, primrecSucc (w g) = 0)
    (a : Fin 4 → F) :
    primrecSucc (maxNonnegative_3 D w δ a) = 0 ∧ primrecSucc (maxNonnegativeNonnegative D w δ a) = 0 ∧ primrecSucc (univSup_4 D w δ a) = 0 ∧
      primrecSucc (firstWronskianRatio D w a) = 0 ∧ primrecSucc (maxWronskianRatio D w a) = 0 ∧ primrecSucc (scaledMinorValuationRatio D w δ a 2) = 0 ∧
      primrecSucc (maxScaledMinorRatio D w δ a) = 0 := by
  have hA : ∀ b : Fin 4 → F, primrecSucc (maxCoordinateValuation w b) = 0 := fun b =>
    primrecSuccEqZero_8 _ _ fun i => hw _
  have hep : ∀ b : Fin 4 → F, primrecSucc (maxWronskianRatio D w b) = 0 := fun b =>
    primrecSuccEqZero_89 (primrecSuccEqZero_8 _ _ fun q => hw _) (primrecSuccEqZero_80 (hA b) _)
  have hnn : primrecSucc (pairedWronskianRatio D w a) = 0 :=
    primrecSuccEqZero_89 (primrecSuccEqZero_127 (hw _) (hw _)) (primrecSuccEqZero_80 (hA a) _)
  have hem : primrecSucc (firstPairValuationRatio w a) = 0 := primrecSuccEqZero_89 (primrecSuccEqZero_127 (hw _) (hw _)) (hA a)
  have hnb : primrecSucc (eighthPowerGapRatio w a) = 0 := primrecSuccEqZero_89 (hw _) (primrecSuccEqZero_80 (hA a) _)
  have hmn : ∀ k, primrecSucc (scaledMinorValuationRatio D w δ a k) = 0 := fun k =>
    primrecSuccEqZero_89 (hw _) (primrecSuccEqZero_80 (hA a) _)
  have hjm : primrecSucc (maxScaledMinorRatio D w δ a) = 0 := primrecSuccEqZero_8 _ _ hmn
  have hpos : primrecSucc (weightedWronskianRatio D w a) = 0 := by
    unfold weightedWronskianRatio
    refine primrecSuccEqZero_89 (primrecSuccEqZero_32 (primrecSuccEqZero_80 (hep a) _)
      (primrecSuccEqZero_80 hnb _)) (primrecSuccEqZero_32 (primrecSuccEqZero_80 hem _) (primrecSuccEqZero_127 hnb ?_))
    exact primrecSuccEqZero_32 (hw _) (primrecSuccEqZero_80 hem _)
  have hz2 : primrecSucc (maxNonnegative_3 D w δ a) = 0 := by
    unfold maxNonnegative_3
    refine primrecSuccEqZero_127 (primrecSuccEqZero_127 (primrecSuccEqZero_80 (primrecSuccEqZero_32 hnn (hep a)) _) hpos) ?_
    split_ifs
    · exact primrecSuccEqZero_80 (hw _) _
    · simp [primrecSucc]
  have hnuImpl : ∀ b : Fin 4 → F, primrecSucc (derivativeInProof_2 D w δ b) = 0 := fun b => by
    unfold derivativeInProof_2
    refine primrecSuccEqZero_32 (hA b) ?_
    split_ifs <;> exact hw _
  have algebraMapInProof_177 : primrecSucc (univSup_4 D w δ a) = 0 := primrecSuccEqZero_8 _ _ fun k => hnuImpl _
  refine ⟨hz2, ?_, algebraMapInProof_177, primrecSuccEqZero_89 (hw _) (primrecSuccEqZero_80 (hA a) _), hep a,
    hmn 2, hjm⟩
  unfold maxNonnegativeNonnegative
  split_ifs
  · exact primrecSuccEqZero_32 hnn (hep a)
  · exact algebraMapInProof_177

theorem primrecSuccIdentity_115 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hw : ∀ g, primrecSucc (w g) = 0) :
    primrecSucc (xi2 D w δ a ζ) = 0 ∧ primrecSucc (padicIntIffValuation D w δ a ζ) = 0 := by
  have P := primrecSuccIdentity_150 D w δ hw
  constructor
  · unfold xi2
    split_ifs with h1 h2
    · exact (P _).1
    · exact primrecSuccEqZero_80 (primrecSuccEqZero_127 (primrecSuccEqZero_32 (P _).2.2.2.1 (P a).2.2.2.2.1)
        (primrecSuccEqZero_80 (P _).2.2.2.2.2.1 _)) _
    · exact primrecSuccEqZero_80 (primrecSuccEqZero_127 (P a).2.2.2.2.1 (P a).2.2.2.2.2.2) _
  · unfold padicIntIffValuation
    split_ifs with h1 h2
    · exact (P _).2.1
    · exact (P _).2.2.1
    · exact (P a).2.2.1

theorem xLeY_18 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y)
    (ho : primrecSucc y ≤ primrecSucc x) : x ≤ y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨hl, by omega⟩)

theorem pairIdentityBound_9 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (pairIdentity : C.V → Γ)
    (fd : ∀ x, (C.S x).Dir → Γ) (h0 : ∀ x, pairIdentity x ≠ 0 ∧ primrecSucc (pairIdentity x) = 0)
    (hd : ∀ x d, fd x d ≠ 0 ∧ logLeNatAbs (fd x d) = logLeNatAbs (pairIdentity x))
    (he : ∀ e e' : (Σ x, (C.S x).Dir), C.Edge e e' → primrecSucc (fd e.1 e.2) < 0 →
      logLeNatAbs (fd e.1 e.2) < logLeNatAbs (fd e'.1 e'.2))
    (hn : ∀ x d, (∀ e', ¬ C.Edge ⟨x, d⟩ e') → 0 ≤ primrecSucc (fd x d)) :
    ∃ x₀, ∀ x, pairIdentity x ≤ pairIdentity x₀ ∧ ∀ d, fd x d ≤ pairIdentity x₀ := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => logLeNatAbs (pairIdentity x))
  have rEqZero : ∀ x, pairIdentity x ≤ pairIdentity x₀ := by
    intro x
    rcases (hx₀ x).lt_or_eq with h | h
    · exact (xLtY (h0 x₀).1 h (h0 x).1).le
    · exact (aEqB_16 (h0 x).1 (h0 x₀).1 h (by rw [(h0 x).2, (h0 x₀).2])).le
  refine ⟨x₀, fun x => ⟨rEqZero x, fun d => ?_⟩⟩
  have hle : logLeNatAbs (fd x d) ≤ logLeNatAbs (pairIdentity x₀) := by rw [(hd x d).2]; exact hx₀ x
  rcases hle.lt_or_eq with h | h
  · exact (xLtY (h0 x₀).1 h (hd x d).1).le
  · have subgroupZMod_3 : 0 ≤ primrecSucc (fd x d) := by
      by_cases hE : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', heImpl⟩ := hE
        by_contra hneg
        have h1 : logLeNatAbs (fd x d) < logLeNatAbs (fd e'.1 e'.2) := he ⟨x, d⟩ e' heImpl (not_le.mp hneg)
        have h2 : logLeNatAbs (fd e'.1 e'.2) ≤ logLeNatAbs (pairIdentity x₀) := by rw [(hd e'.1 e'.2).2]; exact hx₀ e'.1
        linarith
      · exact hn x d fun e' heImpl => hE ⟨e', heImpl⟩
    exact xLeY_18 (hd x d).1 (h0 x₀).1 h (by rw [(h0 x₀).2]; exact subgroupZMod_3)

theorem primrecSuccIdentity_183 {F : Type} [Field F] {w w' : Valuation F Γ} {g : F} {x x' : Γ}
    {len : ℝ} (hx : x = w g) (hx' : x' = w' g) (ho : primrecSucc (w' g) = -primrecSucc (w g))
    (hl : logLeNatAbs (w' g) = logLeNatAbs (w g) - len * primrecSucc (w g)) :
    (x' = 0 ↔ x = 0) ∧ primrecSucc x' = -primrecSucc x ∧ logLeNatAbs x' = logLeNatAbs x - len * primrecSucc x := by
  subst hx hx'
  exact ⟨by simp only [Valuation.zero_iff], ho, hl⟩

theorem lenPos (hM : SubmonoidEndCondition_2) {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ) (hz : ζ ^ 8 = -1) (ha : SubMatrixRelEqCases D a)
    (e e' : Σ x, (C.S x).Dir) (h : C.Edge e e') : ∃ len : ℝ, 0 < len ∧
    ((xi2 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      primrecSucc (xi2 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -primrecSucc (xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      logLeNatAbs (xi2 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        logLeNatAbs (xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * primrecSucc (xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) ∧
    ((padicIntIffValuation D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      primrecSucc (padicIntIffValuation D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -primrecSucc (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      logLeNatAbs (padicIntIffValuation D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        logLeNatAbs (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * primrecSucc (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) := by
  have : CharZero F := charZeroInProof_9 (K := K) (F := F)
  obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' h
  rw [← hδ]
  obtain ⟨hf, -⟩ := hM K F D ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) a ζ hz ha
    (fun g hg' => (hg g hg').2.2)
  obtain ⟨g1, hg1, h1, h1Impl⟩ := hf _ (Set.mem_insert _ _)
  obtain ⟨g2, hg2, h2, h2'⟩ := hf _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact ⟨len, hlen, primrecSuccIdentity_183 h1 h1Impl (hg g1 hg1).1 (hg g1 hg1).2.1,
    primrecSuccIdentity_183 h2 h2' (hg g2 hg2).1 (hg g2 hg2).2.1⟩

theorem primrecSuccNonneg_33 (hF : ForAllDataValuationIdentityCondition) (hE : SubmonoidEndPlaceCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (a : Fin 4 → F) (z : K)
    {B : Set F} (C : Complex 2 K F D B fun δ => algebraMapIff D δ a (algebraMap K F z))
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (hm : PlaceMaxCondition K a) (hB : algebraMapIdentity D a ⊆ B) (x : C.V)
    (d : (C.S x).Dir) (hd : ∀ e', ¬ C.Edge ⟨x, d⟩ e') :
    0 ≤ primrecSucc (xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) ∧
      0 ≤ primrecSucc (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact absurd h fun ⟨e', heImpl⟩ => hd e' heImpl
  · obtain ⟨h1, h2, -⟩ := hF K F D (C.S x) a z 1 hz ha d B hB h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hE K F D (C.S x) a z 1 hz ha hm d n hn h
    exact ⟨h1, h2⟩

theorem singleProdEqSingleMem {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ algebraMapIff D δ a ζ := by
  have hlen : 0 < (rangeEqTop D δ a ζ).length := by simp [rangeEqTop]
  refine ⟨Pi.single ⟨0, hlen⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hlen⟩
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single ⟨0, hlen⟩]
    · rw [Pi.single_eq_same, zpow_one]; simp [rangeEqTop]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem rootIdentity_10 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => algebraMapIff D δ a ζ) (x : C.V) :
    (C.S x).finsuppStrictBound 2 = (C.S C.root).finsuppStrictBound 2 := by
  have := charZeroInProof_9 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hc := C.conn x
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨d, d', he⟩ := hbc
    rw [← ih, ← w2Impl (C.S c) d', ← w2Impl (C.S b) d]
    obtain ⟨-, len, -, H⟩ := C.edge ⟨b, d⟩ ⟨c, d'⟩ he
    obtain ⟨-, hl, -⟩ := H 2 (singleProdEqSingleMem D _ a ζ)
    have ho : ∀ (y : C.V) (d : (C.S y).Dir), primrecSucc ((C.S y).w d 2) = 0 := fun y d => by
      rw [e2, (C.S y).const]
    apply aEqB_16 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · simp only at hl
      rw [hl, ho b d]; simp
    · rw [ho c d', ho b d]

theorem xNePrimrecSucc_2 {γ : Γ} (h0 : γ ≠ 0) (subgroupZMod_3 : primrecSucc γ = 0) :
    ∃ X : Γ, X ≠ 0 ∧ primrecSucc X = 0 ∧ X ^ 2 = γ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at subgroupZMod_3
    omega
  refine ⟨((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd g)).1 / 2, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, ?_, ?_⟩
  · simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_ofAdd,
      ofLex_toLex, neg_zero]
  · rw [sq, ← WithZero.coe_mul, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    apply ofLex_inj.mp
    rw [toAdd_mul, ofLex_add, toAdd_ofAdd, ofLex_toLex]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, h2, add_zero]

theorem relationReflTransGen_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop) (x₁ : C.V)
    (h1 : P x₁) (hstepImpl : ∀ x d y d', P x → C.Edge ⟨x, d⟩ ⟨y, d'⟩ → P y) : ∀ x, P x := by
  have hiff : ∀ y z,
      Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      (P y ↔ P z) := by
    intro y z h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact ih.trans ⟨fun hb => hstepImpl _ d _ d' hb he,
        fun hc => hstepImpl _ d' _ d hc (C.symm _ _ he)⟩
  have oneLeExpExp : P C.root := (hiff _ _ (C.conn x₁)).mpr h1
  intro x
  exact (hiff _ _ (C.conn x)).mp oneLeExpExp


theorem sumNeClosedBall : ChoicePermConditionCondition := by
  intro symplecticGroupInProof_19 hmiss_3 hmiss_4 htargetInProof_2 schemeInProof_22 primesCondition_5 K F _ _ _ _ _ D a z B C hz ha hmiss hB polynomialPadicAlgCl_2
  have hCF : CharZero F := charZeroInProof_9 (K := K) (F := F)
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨x₀, hx₀⟩ := pairIdentityBound_9 C
    (fun x => xi2 D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z))
    (fun x d => xi2 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z))
    (fun x => ⟨(symplecticGroupInProof_19 K F D (C.S x) a z 1 hz ha).1,
      (primrecSuccIdentity_115 D (C.S x).finsuppStrictBound (C.S x).δ0 a _ (C.S x).hPrimrecSuccEqZero).1⟩)
    (fun x d => ⟨((symplecticGroupInProof_19 K F D (C.S x) a z 1 hz ha).2 d).1,
      ((symplecticGroupInProof_19 K F D (C.S x) a z 1 hz ha).2 d).2.1⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, ⟨-, -, hl⟩, -⟩ := lenPos primesCondition_5 a _ C hz' ha e e' h
      have hFderivEqBy : ((primrecSucc (xi2 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
          < 0 := by exact_mod_cast hneg
      rw [hl]
      have := mul_neg_of_pos_of_neg hlen hFderivEqBy
      linarith)
    (fun x d h => (primrecSuccNonneg_33 htargetInProof_2 schemeInProof_22 a z C hz ha hmiss hB x d h).1)
  obtain ⟨X, hClosedBallMembership, hNeZeroIffExists_17, hX2⟩ := xNePrimrecSucc_2 (symplecticGroupInProof_19 K F D (C.S x₀) a z 1 hz ha).1
    (primrecSuccIdentity_115 D (C.S x₀).finsuppStrictBound (C.S x₀).δ0 a _ (C.S x₀).hPrimrecSuccEqZero).1
  have hBd : ∀ x, NumberFieldFinrankCondition_5 (C.S x) a (algebraMap K F z) X := fun x =>
    ⟨hClosedBallMembership, hNeZeroIffExists_17, by rw [hX2]; exact (hx₀ x).1, fun d => by rw [hX2]; exact (hx₀ x).2 d⟩
  obtain ⟨inlInProof, hxm⟩ := existsNotExistsExistsMemEqSup a (algebraMap K F z) C polynomialPadicAlgCl_2 ha hB
  obtain ⟨T, hTdef⟩ : ∃ T, T = (C.S C.root).finsuppStrictBound 2 * X := ⟨_, rfl⟩
  have hRootNeValuation : (C.S C.root).finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hT0Impl : T ≠ 0 := by rw [hTdef]; exact mul_ne_zero hRootNeValuation hClosedBallMembership
  have hPrimrecSuccIdentity_9 : primrecSucc T = 0 := by rw [hTdef]; exact primrecSuccEqZero_32 ((C.S C.root).hPrimrecSuccEqZero 2) hNeZeroIffExists_17
  have hEvalGtInl : ∀ x, (C.S x).finsuppStrictBound 2 * X = T := fun x => by rw [hTdef, rootIdentity_10 a _ C x]
  have argumentInProof : ∀ x d, (C.S x).w d 2 * X = T := fun x d => by rw [w2Impl (C.S x) d, hEvalGtInl]
  have hPrimrecSuccIdentity_56 : ∀ x, primrecSucc (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) = 0 := fun x =>
    (primrecSuccIdentity_115 D (C.S x).finsuppStrictBound (C.S x).δ0 a _ (C.S x).hPrimrecSuccEqZero).2
  have hN : ∀ x d, logLeNatAbs (max (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T) =
      logLeNatAbs (max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T) := fun x d => by
    have := hmiss_3 K F D (C.S x) a z X hz ha (hBd x) d
    rw [hEvalGtInl x] at this
    exact this
  have hMaxEqDivNonneg : ∀ x, max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hT0Impl) (le_max_right _ _))
  have hMaxDistinct : ∀ x d, max (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T ≠ 0 :=
    fun x d => ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hT0Impl) (le_max_right _ _))
  obtain ⟨x₁, hx₁⟩ := pairIdentityBound_9 C
    (fun x => max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T)
    (fun x d => max (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T)
    (fun x => ⟨hMaxEqDivNonneg x, primrecSuccEqZero_127 (hPrimrecSuccIdentity_56 x) hPrimrecSuccIdentity_9⟩)
    (fun x d => ⟨hMaxDistinct x d, hN x d⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, -, hz0Impl, -, hl⟩ := lenPos primesCondition_5 a _ C hz' ha e e' h
      rcases max_choice (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) T
        with hm | hm
      · rw [hm] at hneg ⊢
        have hNeInProof : padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z) ≠ 0 := by
          intro h0; rw [h0] at hneg; simp [primrecSucc] at hneg
        have hne' : padicIntIffValuation D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a (algebraMap K F z) ≠ 0 :=
          fun h0 => hNeInProof (hz0Impl.mp h0)
        have hFderivEqBy : ((primrecSucc (padicIntIffValuation D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
            < 0 := by exact_mod_cast hneg
        have := mul_neg_of_pos_of_neg hlen hFderivEqBy
        refine lt_of_lt_of_le ?_ (powLePowLeftSuccLeSuccLe hne' (le_max_left _ T))
        rw [hl]
        linarith
      · rw [hm, hPrimrecSuccIdentity_9] at hneg
        exact absurd hneg (lt_irrefl 0))
    (fun x d h => by
      rcases max_choice (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T with hm | hm
      · rw [hm]; exact (primrecSuccNonneg_33 htargetInProof_2 schemeInProof_22 a z C hz ha hmiss hB x d h).2
      · rw [hm, hPrimrecSuccIdentity_9])
  have hTop : ∀ x, padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) ≤ T ∧
      ∀ d, padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) ≤ T := by
    by_cases hle : padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z) ≤ T
    · have hg : max (padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z)) T = T :=
        max_eq_right hle
      intro x
      refine ⟨le_trans (le_max_left _ T) (le_of_le_of_eq (hx₁ x).1 hg),
        fun d => le_trans (le_max_left _ T) (le_of_le_of_eq ((hx₁ x).2 d) hg)⟩
    · exfalso
      replace hle := not_le.mp hle
      have carrierInProof_25 : ∀ x, T < padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) →
          max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T =
            max (padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z)) T →
          ¬ MatrixAlgCondition (C.S x) a ∧ ∀ d, padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) =
            padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) := by
        intro x hlt heq
        have hg : max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T =
            padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) := max_eq_left hlt.le
        refine hmiss_4 K F D (C.S x) a z X hz ha (hBd x) (by rw [hEvalGtInl x]; exact hlt) (fun d => ?_)
        calc padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
            ≤ max (padicIntIffValuation D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T := le_max_left _ _
          _ ≤ max (padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z)) T := (hx₁ x).2 d
          _ = padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) := by rw [← heq, hg]
      have hallImpl := relationReflTransGen_4 C
        (fun x => T < padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) ∧
          max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T =
            max (padicIntIffValuation D (C.S x₁).finsuppStrictBound (C.S x₁).δ0 a (algebraMap K F z)) T)
        x₁ ⟨hle, rfl⟩ (fun x d y d' hP h => by
          obtain ⟨-, hallImpl⟩ := carrierInProof_25 x hP.1 hP.2
          obtain ⟨len, hlen, -, hz0Impl, subgroupZMod_3, hl⟩ :=
            lenPos primesCondition_5 a _ C hz' ha ⟨x, d⟩ ⟨y, d'⟩ h
          dsimp only at hz0Impl subgroupZMod_3 hl
          have hed := hallImpl d
          have hAlgebraMapDistinct_31 : padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z) ≠ 0 :=
            ne_of_gt (lt_of_le_of_lt zero_le hP.1)
          have hPrimrecSuccEqZero_8 : primrecSucc (padicIntIffValuation D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) = 0 := by
            rw [subgroupZMod_3, hed, hPrimrecSuccIdentity_56 x, neg_zero]
          have hl' : logLeNatAbs (padicIntIffValuation D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) =
              logLeNatAbs (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) := by
            rw [hl, hed, hPrimrecSuccIdentity_56 x]; simp
          have hne' : padicIntIffValuation D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) ≠ 0 := by
            intro h0; exact hAlgebraMapDistinct_31 (hed ▸ hz0Impl.mp h0)
          have hlt' : T < padicIntIffValuation D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) :=
            xLtY hne' (by
              rw [hl']; exact withZeroNeZeroIffExistsLt hT0Impl hAlgebraMapDistinct_31 (by rw [hPrimrecSuccIdentity_9, hPrimrecSuccIdentity_56 x]) hP.1) hT0Impl
          have hMaxIdentity_61 : logLeNatAbs (max (padicIntIffValuation D (C.S y).finsuppStrictBound (C.S y).δ0 a (algebraMap K F z)) T) =
              logLeNatAbs (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) := by
            rw [← hN y d', max_eq_left hlt'.le, hl']
          have hMaxIdentity_62 : max (padicIntIffValuation D (C.S y).finsuppStrictBound (C.S y).δ0 a (algebraMap K F z)) T =
              max (padicIntIffValuation D (C.S x).finsuppStrictBound (C.S x).δ0 a (algebraMap K F z)) T :=
            aEqB_16 (hMaxEqDivNonneg y) (hMaxEqDivNonneg x) (by rw [hMaxIdentity_61, max_eq_left hP.1.le])
              (by rw [primrecSuccEqZero_127 (hPrimrecSuccIdentity_56 y) hPrimrecSuccIdentity_9, primrecSuccEqZero_127 (hPrimrecSuccIdentity_56 x) hPrimrecSuccIdentity_9])
          refine ⟨?_, hMaxIdentity_62.trans hP.2⟩
          by_contra hn
          replace hn := not_lt.mp hn
          rw [max_eq_right hn, max_eq_left hP.1.le] at hMaxIdentity_62
          exact absurd hMaxIdentity_62 (ne_of_lt hP.1))
      exact (carrierInProof_25 inlInProof (hallImpl inlInProof).1 (hallImpl inlInProof).2).1 hxm
  refine ⟨⟨inlInProof, hxm⟩, X, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact ⟨hBd x₀, hX2.symm, by rw [hEvalGtInl x₀]; exact (hTop x₀).1,
      fun d => by rw [argumentInProof x₀ d]; exact (hTop x₀).2 d⟩
  · exact ⟨hBd x, hx, by rw [hEvalGtInl x]; exact (hTop x).1, fun d => by rw [argumentInProof x d]; exact (hTop x).2 d⟩

end neZeroIffExists

theorem neZeroIffExists : ChoicePermConditionCondition := by
  exact neZeroIffExists.sumNeClosedBall

end Arithmetic.FourTermEighthPowers
end
end
