import Conjectures.Goldbach.AlreadFieldsFixed.WeightedVanishingIndex

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 以有限支集表示滤过条件，检验消元和限制映射下的单调性。 -/

/- P.M66072 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP
/-- 由ofCoeff构造genMemSupport。 -/
private def genMemSupport {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)
/-- 由定义得系数恒等式。 -/
private theorem coeffEq_182 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (genMemSupport L G).coeff b = L (G.coeff b) := rfl
/-- 用归纳法证明系数恒等式。 -/
private theorem aevalEq_264 {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (genMemSupport L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : genMemSupport L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeffEq_182, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : genMemSupport L (f + g) = genMemSupport L f + genMemSupport L g := by
      ext b
      simp only [coeffEq_182, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]
/-- 用外延性验证和式恒等式。 -/
private theorem wittVectorEq_123 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (psIdl R fun _ : ι => m + 1)) + aevalId p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (psIdl ℤ fun _ : ι => m + 1)) + aevalId p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [aevalId, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp
/-- 逐点定义wittVectorAevalEq_7。 -/
private def wittVectorAevalEq_7 {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : inrE fun _ : ι => m + 1) : psIdl ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (psIdl ℤ fun _ : ι => m + 1)) + aevalId p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2
/-- 化简后证明和式恒等式。 -/
private theorem wittVectorEqAeval {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : psIdl R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (psIdl R fun _ : ι => m + 1)) + aevalId p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (wittVectorAevalEq_7 p m a v)) G := by
  simp only [ev, wittVectorEq_123 (R := R), WittVector.map_coeff]
  rfl
/-- 用反证法证明PrimeCharPCond_65。 -/
theorem existsDualMapEqBotOfNotMem : PrimeCharPCond_65 := by
  intro hPeriodPair supportedAux_2 p _ m B d K A ι _ _ _ _ _ Z G hB hd hlowAux hspecA γ
  by_contra hγ
  obtain ⟨L, hL, hZImpl⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have hLogDerivIdealSheafIterateLePow : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [hZImpl, Submodule.mem_bot] at this
  let f : psIdl K fun _ : ι => m + 1 := genMemSupport L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeffEq_182 L G
  have key := hPeriodPair supportedAux_2 p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply hlowAux
    intro hKMemSpan
    exact (mem_support_iff.mp hb) (by rw [hcoeff, hLogDerivIdealSheafIterateLePow _ hKMemSpan])
  · intro a ha c hc
    apply hspecA a ha c
    intro submodMatrix_215
    rw [mem_support_iff, wittVectorEqAeval, aevalEq_264, ← wittVectorEqAeval] at hc
    exact hc (hLogDerivIdealSheafIterateLePow _ submodMatrix_215)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
/-- 改写后证明属于submodAux_17。 -/
private lemma prodCoeff {p : ℕ} {m : ℕ} {K S η : Type} [Field K]
    [CommRing S] [Algebra K S] (x : η → WittVector p S) (γ : ProjH fun _ : η => m + 1) :
    γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) ∈
      submodAux_17 p K (m + 1) x (idlEqP p (1 : η → ℝ) γ) := by
  refine ⟨monomial γ (1 : K), ?_, ?_⟩
  · change monomial γ (1 : K) ∈ restrictSupport K _
    rw [mem_restrictSupport_iff]
    intro a ha
    have : a = γ := by simpa using support_monomial_subset ha
    simp only [Set.mem_ofPred_eq, this, le_refl]
  · simp [ev, aeval_monomial]
/-- 改写后证明ev恒等式。 -/
private lemma supp7 {p : ℕ} {m : ℕ} {S η : Type} [CommRing S]
    (x : η → WittVector p S) (F : psIdl S fun _ : η => m + 1) :
    ev S _ x F = ∑ γ ∈ F.support, F.coeff γ * γ.prod (fun v e => (x v.1.1).coeff v.1.2 ^ e) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [ev, aeval_monomial]
  rfl
/-- 由线性关系推出PrimeCharPCond_60。 -/
theorem hmonoWittVector : PrimeCharPCond_60 := by
  intro hL p _ m c d K S ι κ η _ _ _ _ ν w 𝔅 k G hν hG hdegAux
  obtain ⟨hmono, -, hmul, -, -, -, -, hsub⟩ := hL p K (m + 1) η S w
  set y : ι × κ → WittVector p S := fun q => ν q.1 q.2
  set z : ι → WittVector p S := fun l => ν l k
  rw [supp7]
  refine Submodule.sum_mem _ fun γ hγ => ?_
  rw [coeff_map]
  change ev S _ y (G.coeff γ) * _ ∈ _
  rw [supp7, Finset.sum_mul]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hb0Aux : (G.coeff γ).coeff b ≠ 0 := mem_support_iff.mp hb
  have hB : (G.coeff γ).coeff b ∈ 𝔅 := hG γ b
  have h1 := hsub (ι × κ) y c _ (fun q => hν q.1 q.2) (prodCoeff (K := K) y b)
  have h2 := hsub ι z c _ (fun l => hν l k) (prodCoeff (K := K) z γ)
  have h3 := hmul _ _ _ _ h1 h2
  have hle : (c : ℝ) * idlEqP p (1 : ι × κ → ℝ) b + c * idlEqP p (1 : ι → ℝ) γ ≤ ((c * d : ℕ) : ℝ) := by
    have := hdegAux γ b hb0Aux
    rw [← mul_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg c)
  rw [mul_assoc]
  exact Submodule.mul_mem_mul hB (hmono hle h3)
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
/-- 分情形证明PrimeCharPCond_56。 -/
theorem mulEqHaMap : PrimeCharPCond_99 → PrimeCharPCond_108 → PrimeCharPCond_105 →
    PrimeCharPCond_80 → PrimeCharPCond_73 → PrimeCharPCond_56 := by
  intro hC hL hO hR hVBImpl p _ m Γ θ t k c K S σ ν κ η _ _ _ _ _ _ _ _ _ _ ρ Q x v A w 𝔅 I hΓ hk hρ hQ
    hvan hxv hu finrankLog_3 hI hA
  by_cases mulEq_19 : k < t
  · obtain ⟨a', ha', -⟩ := hu.2
    have hAevalGtElim := hVBImpl p m t k K S σ ν ρ Q x mulEq_19 hvan (IsUnit.of_mul_eq_one _ ha')
    subst hAevalGtElim
    have h0 : filter3 p m x v (0 : MatCoeffCarrier K (m + 1) (σ ⊕ ν)) = 0 := by simp [filter3]
    rw [h0, MvPolynomial.coeff_zero]
    exact Submodule.zero_mem _
  · have hMulEqHt : t ≤ k := Nat.le_of_not_lt mulEq_19
    have hcard : card (σ ⊕ ν) ≤ k := by omega
    have hk' : m + Γ + card (σ ⊕ ν) ≤ k := by omega
    have hT : (θ + k + 1) * p ^ m ≤ 2 * k * p ^ m := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨g, hg⟩ := hC p m c k ((θ + k + 1) * p ^ m) K S σ ν η ρ x w hcard hρ
      (fun l => (hxv l).1) hu
    refine hR p m Γ θ t k c K S σ ν κ η ρ Q x g v A w 𝔅 I hΓ hk hMulEqHt hρ hQ hxv hg
      (fun I' hI' => hL p m Γ θ c k _ K S σ ν η ρ Q x g w 𝔅 I' hΓ hk hQ (fun l => (hxv l).1) hg
        finrankLog_3 hI')
      (fun I' hI' htwAux => hO p m Γ t c k _ K S σ ν η ρ Q x g w I' hΓ hk' hT hρ hQ hvan
        (fun l => (hxv l).1) hu hg hI' htwAux) hI hA
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
namespace ArithFixedDegreeCond_13
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 用归纳法证明属于给定集合。 -/
private theorem evalMemI {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B)
    (a h : ι → B) (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))
/-- 用外延性验证mvPolyWittVector恒等式。 -/
private theorem wittVectorEq_132 {K S σ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : Pt p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (i : ν) :
    mvPolyWittVector p K (wittVectorEval p m x g) (ρ i) = WittVector.map C (mvPolyWittVector p K x (ρ i)) +
      eval₂Hom (WittVector.map C) (aevalId p (fun _ : σ ⊕ ν => m + 1) S)
        (aeval g (mvPolyWittVector_8 p ρ x (.inr i))) := by
  set φ := eval₂Hom (WittVector.map (C : S →+* psIdl S fun _ : σ ⊕ ν => m + 1))
    (aevalId p (fun _ : σ ⊕ ν => m + 1) S) with hφ
  have key : ∀ P : MvPolynomial (σ ⊕ ν) (WittVector p K),
      mvPolyWittVector p K (wittVectorEval p m x g) P = φ (aeval g (aeval (fun l => C (x l) + X l)
        (MvPolynomial.map (WittVector.map (algebraMap K S)) P))) := by
    intro P
    have h := congrArg (fun f => f P) (MvPolynomial.ringHom_ext
      (f := mvPolyWittVector p K (wittVectorEval p m x g))
      (g := φ.comp ((aeval g).toRingHom.comp ((aeval (fun l => C (x l) + X l)).toRingHom.comp
        (MvPolynomial.map (WittVector.map (algebraMap K S)))))) ?_ ?_)
    · exact h
    · intro a
      simp only [Arithmetic.submoduleMatrix.RationalPointAux.mvPolyWittVector, coe_eval₂Hom, eval₂_C, RingHom.coe_comp,
        Function.comp_apply, map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
        algebraMap_eq, hφ]
      refine WittVector.ext fun n => ?_
      simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    · intro l
      simp only [Arithmetic.submoduleMatrix.RationalPointAux.mvPolyWittVector, coe_eval₂Hom, eval₂_X, RingHom.coe_comp,
        Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
        map_add, aeval_C, algebraMap_eq, hφ, wittVectorEval]
      rw [eval₂_add, eval₂_C]
  rw [key]
  simp only [mvPolyWittVector_8, Sum.elim_inr, map_sub, aeval_C, algebraMap_eq, hφ, coe_eval₂Hom,
    eval₂_C]
  abel
/-- 改写后证明系数为零。 -/
private theorem mvPolyEqZero_41 {ι R : Type} [CommSemiring R] (i : ι) (I : ι →₀ ℕ)
    (h : Finsupp.single i 1 ≠ I) : (X i : MvPolynomial ι R).coeff I = 0 := by
  classical
  rw [MvPolynomial.coeff_X']
  exact if_neg h
/-- 改写后证明Finsupp.weight恒等式。 -/
private theorem finsupp10 {ι : Type} (ω : ι → ℤ) (s : ι) :
    Finsupp.weight ω (Finsupp.single s (1 : ℕ)) = ω s := by
  rw [Finsupp.weight_apply, Finsupp.sum_single_index] <;> simp
/-- 要求属于idealAux_12。 -/
private def CoeffCond_26 (p m : ℕ) (Γ T : ℕ) {κ S : Type} [CommRing S]
    (a : WittVector p (psIdl S fun _ : κ => m + 1)) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ idealAux_12 p m Γ T κ S
/-- 用归纳法证明CoeffCond_26。 -/
private theorem coeffCondGtAdd (hSub : PhaseSurjectiveSurjectivePhaseData) {Γ T : ℕ} {K S κ : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (hΓ : 2 * m + 2 ≤ Γ)
    (D : MvPolynomial κ (WittVector p S)) (hD : ∀ a ∈ D.support, T < a.degree) :
    CoeffCond_26 p m Γ T (eval₂Hom (WittVector.map C) (aevalId p (fun _ : κ => m + 1) S) D) := by
  classical
  set Φ : ℤ → Submodule K S := fun n => if 0 ≤ n then ⊤ else ⊥ with hΦ
  set ω : (inrE fun _ : κ => m + 1) → ℤ := fun v => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2) with hω
  have hmono : Monotone Φ := by
    intro a b hab
    simp only [hΦ]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact le_top | exact bot_le | omega
  have h1 : (1 : S) ∈ Φ 0 := by simp [hΦ]
  have hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b) := by
    intro a b
    simp only [hΦ]
    split_ifs with ha hb hab <;> simp_all <;> omega
  obtain ⟨haddAux, hprodA, -⟩ := hSub p m K S κ Φ ω hmono h1 hmul
  let nonUnitalSubalgebra : ℤ → WittVector p (psIdl S fun _ : κ => m + 1) → Prop := fun γ a => ∀ j ≤ m, ∀ I,
    (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))
  have hmem : ∀ {n : ℤ} {s : S}, 0 ≤ n → s ∈ Φ n := fun hn => by simp [hΦ, hn]
  have hByEq_303 : ∀ γ γ' a, γ' ≤ γ → nonUnitalSubalgebra γ a → nonUnitalSubalgebra γ' a := by
    intro γ γ' a h ha j hj I
    refine hmono ?_ (ha j hj I)
    have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
    have := mul_le_mul_of_nonneg_left (show γ' - 2 * (j : ℤ) ≤ γ - 2 * j by linarith) hp
    linarith
  have hC : ∀ c : WittVector p S, nonUnitalSubalgebra 0 (WittVector.map C c) := by
    intro c j hj I
    rw [WittVector.map_coeff, coeff_C]
    split_ifs with h
    · subst h
      apply hmem
      have hp : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      have hj0 : (0 : ℤ) ≤ j := by positivity
      rw [map_zero]
      nlinarith
    · exact Submodule.zero_mem _
  have hU : ∀ l, nonUnitalSubalgebra Γ (aevalId p (fun _ : κ => m + 1) S l) := by
    intro l j hj I
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with hjm
    · by_cases h : Finsupp.single (⟨(l, j), hjm⟩ : inrE fun _ : κ => m + 1) 1 = I
      · subst h
        apply hmem
        exact sub_nonneg.mpr (finsupp10 ω _).ge
      · have h0 : (X (⟨(l, j), hjm⟩ : inrE fun _ : κ => m + 1) : psIdl S fun _ : κ => m + 1).coeff
            I = 0 := by
          exact mvPolyEqZero_41 _ _ h
        erw [h0]
        exact Submodule.zero_mem _
    · simp
  have hpowA : ∀ γ a (n : ℕ), nonUnitalSubalgebra γ a → nonUnitalSubalgebra ((n : ℤ) * γ) (a ^ n) := by
    intro γ a n ha
    induction n with
    | zero => simpa using hC 1
    | succ n ih =>
      rw [pow_succ]
      have e : ((n + 1 : ℕ) : ℤ) * γ = (n : ℤ) * γ + γ := by push_cast; ring
      rw [e]
      exact hprodA _ _ _ _ ih ha
  have hmonAux : ∀ (a : κ →₀ ℕ) (s : WittVector p S), nonUnitalSubalgebra ((a.degree : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (aevalId p (fun _ : κ => m + 1) S) (monomial a s)) := by
    intro a s
    rw [coe_eval₂Hom, eval₂_monomial]
    have hSumMemMul : ∀ t : Finset κ, nonUnitalSubalgebra (((∑ l ∈ t, a l : ℕ) : ℤ) * Γ)
        (∏ l ∈ t, aevalId p (fun _ : κ => m + 1) S l ^ a l) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using hC 1
      | insert l t hl ih =>
        rw [Finset.prod_insert hl, Finset.sum_insert hl]
        have e : (((a l + ∑ i ∈ t, a i : ℕ) : ℤ) * Γ) =
            (a l : ℤ) * Γ + ((∑ i ∈ t, a i : ℕ) : ℤ) * Γ := by push_cast; ring
        rw [e]
        exact hprodA _ _ _ _ (hpowA _ _ (a l) (hU l)) ih
    have := hprodA _ _ _ _ (hC s) (hSumMemMul a.support)
    rw [zero_add] at this
    exact this
  have hallAux : nonUnitalSubalgebra (((T + 1 : ℕ) : ℤ) * Γ)
      (eval₂Hom (WittVector.map C) (aevalId p (fun _ : κ => m + 1) S) D) := by
    rw [D.as_sum, map_sum]
    refine Finset.sum_induction _ (nonUnitalSubalgebra (((T + 1 : ℕ) : ℤ) * Γ))
        (fun a b ha hb => (haddAux _ _ _ ha hb).1)
      ?_ ?_
    · intro j hj I
      simp
    · intro a ha
      refine hByEq_303 _ _ _ ?_ (hmonAux a _)
      have := hD a ha
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  intro j hj I hI
  have hmemI := hallAux j hj I
  have hNeA := mem_support_iff.mp hI
  have hnn : 0 ≤ Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j) := by
    by_contra hneg
    have hbot : Φ (Finsupp.weight ω I - p ^ j * (((T + 1 : ℕ) : ℤ) * Γ - 2 * j)) = ⊥ := by
      simp only [hΦ, hneg, ite_false]
    rw [hbot, Submodule.mem_bot] at hmemI
    exact hNeA hmemI
  have hidx : ((index p m Γ I : ℕ) : ℤ) = Finsupp.weight ω I := by
    simp only [index, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, hω]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hvAux : v.1.2 < m + 1 := v.2
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  have hpj : (1 : ℤ) ≤ (p : ℤ) ^ j :=
    one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hLe_67 : (2 * m + 2 : ℤ) ≤ Γ := by exact_mod_cast hΓ
  have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
  have hT0Aux : (0 : ℤ) ≤ T := by positivity
  have hX : (T : ℤ) + 1 ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j := by push_cast; nlinarith
  have hpX := mul_le_mul_of_nonneg_right hpj
      (show (0 : ℤ) ≤ ((T + 1 : ℕ) : ℤ) * Γ - 2 * j by linarith)
  have : (T : ℤ) < index p m Γ I := by rw [hidx]; linarith
  exact_mod_cast this
/-- 逐点验证属于idealAux_12。 -/
private theorem coeffMembership_13 {Γ T : ℕ} {κ S : Type} [CommRing S]
    (a b : WittVector p (psIdl S fun _ : κ => m + 1)) (hb : CoeffCond_26 p m Γ T b) {j : ℕ}
    (hj : j ≤ m) : (a + b).coeff j - a.coeff j ∈ idealAux_12 p m Γ T κ S := by
  set b' : WittVector p (psIdl S fun _ : κ => m + 1) :=
    WittVector.mk p fun i => if i ≤ m then b.coeff i else 0 with hb'
  have htrAux : (a + b).coeff j = (a + b').coeff j := by
    have h1 : WittVector.truncate (j + 1) b = WittVector.truncate (j + 1) b' := by
      refine TruncatedWittVector.ext fun i => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, hb', WittVector.coeff_mk]
      simp [show (i : ℕ) ≤ m by omega]
    have h2 : WittVector.truncate (j + 1) (a + b) = WittVector.truncate (j + 1) (a + b') := by
      rw [map_add, map_add, h1]
    have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) h2
    simpa only [WittVector.coeff_truncate] using this
  have h0 : a.coeff j = (a + 0).coeff j := by rw [add_zero]
  rw [htrAux, h0, WittVector.add_coeff, WittVector.add_coeff]
  have hf : Function.uncurry ![a.coeff, b'.coeff] =
      Function.uncurry ![a.coeff, (0 : WittVector p (psIdl S fun _ : κ => m + 1)).coeff] +
        fun q : Fin 2 × ℕ => if q.1 = 1 then b'.coeff q.2 else 0 := by
    funext ⟨k, i⟩
    fin_cases k <;> simp
  simp only [WittVector.peval, aeval_def]
  rw [hf]
  refine evalMemI _ _ _ _ (fun q => ?_) _
  split_ifs
  · simp only [hb', WittVector.coeff_mk]
    split_ifs with h
    · exact hb _ h
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _
omit [Fact p.Prime] in
/-- 逐点验证属于idealAux_12。 -/
private theorem subMembership_15 {Γ T : ℕ} {K S κ ν : Type} [Field K] [CommRing S] [Algebra K S]
    (a b : Pt p ν (psIdl S fun _ : κ => m + 1))
    (h : ∀ i, ∀ j ≤ m, (a i).coeff j - (b i).coeff j ∈ idealAux_12 p m Γ T κ S)
    (M : MatCoeffCarrier K (m + 1) ν) :
    ev K _ a M - ev K _ b M ∈ idealAux_12 p m Γ T κ S := by
  have hab : (fun v : inrE fun _ : ν => m + 1 => (a v.1.1).coeff v.1.2) =
      (fun v => (b v.1.1).coeff v.1.2) + fun v =>
          (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2 := by
    funext v; simp
  have key := evalMemI (algebraMap K (psIdl S fun _ : κ => m + 1))
    (fun v : inrE fun _ : ν => m + 1 => (b v.1.1).coeff v.1.2)
    (fun v => (a v.1.1).coeff v.1.2 - (b v.1.1).coeff v.1.2) (idealAux_12 p m Γ T κ S)
    (fun v => h _ _ (Nat.lt_succ_iff.mp v.2)) M
  rw [← hab] at key
  simpa only [ev, aeval_def] using key
end ArithFixedDegreeCond_13
open ArithFixedDegreeCond_13 in
/-- 整理多项式得该结论。 -/
theorem subMembershipInr : ArithFixedDegreeCond_13 := by
  intro hSub p _ m Γ c k T K S σ ν η _ _ _ _ _ _ _ _ ρ x g w M hΓ hg
  refine subMembership_15 _ _ (fun i j hj => ?_) M
  obtain ⟨-, -, hgi, -⟩ := hg (Sum.inr i)
  have hD := coeffCondGtAdd (p := p) (K := K) (m := m) (Γ := Γ) (T := T) (κ := σ ⊕ ν) (S := S)
    hSub hΓ _ hgi
  have he : mvPolyWittVector p K (wittVectorEval p m x g) (ρ i) =
      (WittVector.map C (mvPolyWittVector p K x (ρ i)) + aevalId p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) +
        eval₂Hom (WittVector.map C) (aevalId p (fun _ : σ ⊕ ν => m + 1) S)
          (aeval g (mvPolyWittVector_8 p ρ x (.inr i)) - X (.inr i)) := by
    rw [wittVectorEq_132, map_sub]
    simp only [coe_eval₂Hom, eval₂_X]
    ring
  rw [he]
  exact coeffMembership_13 _ _ hD hj
end Arithmetic.FixedDegree
end
end

/- P.M93271 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector maxIdealId)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
namespace ArithFixedDegreeCond_14
variable {p : ℕ}
/-- 逐点定义submodAux_374。 -/
private def submodAux_374 (m : ℕ) (κ K : Type) [Field K] {S η : Type} [CommRing S] [Algebra K S]
    (w : η → WittVector p S) (B α : ℝ) : Submodule K (psIdl S fun _ : κ => m + 1) :=
  { carrier := {f | ∀ I : ProjH fun _ : κ => m + 1,
      f.coeff I ∈ submodAux_17 p K (m + 1) w (α + B * (I.degree : ℝ))}
  , add_mem' := fun ha hb I => by rw [AddMonoidAlgebra.coeff_add]; exact Submodule.add_mem _
                                    (ha I) (hb I)
    zero_mem' := fun I => by rw [AddMonoidAlgebra.coeff_zero]; exact Submodule.zero_mem _
    smul_mem' := fun a f hf I => by rw [MvPolynomial.coeff_smul]; exact Submodule.smul_mem _ a (hf I) }
section Slope
variable {m : ℕ} {κ K S η : Type} [Field K] [CommRing S] [Algebra K S] {w : η → WittVector p S}
/-- 由定义得属于submodAux_374。 -/
private theorem submodIffCoeff_2 {B α : ℝ} {f : psIdl S fun _ : κ => m + 1} :
    f ∈ submodAux_374 m κ K w B α ↔
      ∀ I : ProjH fun _ : κ => m + 1, f.coeff I ∈ submodAux_17 p K (m + 1) w (α + B * (I.degree : ℝ)) :=
  Iff.rfl
/-- 由线性关系推出属于submodAux_374。 -/
private theorem fMemSubmod_5 (hmono : Monotone (submodAux_17 p K (m + 1) w)) {B α α' : ℝ}
    (h : α ≤ α') {f : psIdl S fun _ : κ => m + 1} (hf : f ∈ submodAux_374 m κ K w B α) :
    f ∈ submodAux_374 m κ K w B α' := by
  rw [submodIffCoeff_2] at hf ⊢
  exact fun I => hmono (by linarith) (hf I)
/-- 整理多项式得属于submodAux_374。 -/
private theorem mulMemSubmod_14
    (hmul : ∀ a b y z, y ∈ submodAux_17 p K (m + 1) w a → z ∈ submodAux_17 p K (m + 1) w b →
      y * z ∈ submodAux_17 p K (m + 1) w (a + b))
    {B α β : ℝ} {f f' : psIdl S fun _ : κ => m + 1} (hf : f ∈ submodAux_374 m κ K w B α)
    (hf' : f' ∈ submodAux_374 m κ K w B β) : f * f' ∈ submodAux_374 m κ K w B (α + β) := by
  classical
  rw [submodIffCoeff_2] at hf hf' ⊢
  intro I
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have h := hmul _ _ _ _ (hf q.1) (hf' q.2)
  have he : α + B * (q.1.degree : ℝ) + (β + B * (q.2.degree : ℝ)) =
      α + β + B * (I.degree : ℝ) := by
    rw [← hq, map_add]; push_cast; ring
  rwa [he] at h
/-- 改写后证明属于submodAux_374。 -/
private theorem addMemSubmod_4 {B α : ℝ} {s : S} (hs : s ∈ submodAux_17 p K (m + 1) w α) :
    (C s : psIdl S fun _ : κ => m + 1) ∈ submodAux_374 m κ K w B α := by
  classical
  rw [submodIffCoeff_2]
  intro I
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hs
  · exact Submodule.zero_mem _
/-- 改写后证明属于submodAux_374。 -/
private theorem addMemSubmod_8 (honeA : (1 : S) ∈ submodAux_17 p K (m + 1) w 0) (B : ℝ) :
    (1 : psIdl S fun _ : κ => m + 1) ∈ submodAux_374 m κ K w B 0 := by
  rw [← C_1]; exact addMemSubmod_4 honeA
/-- 改写后证明属于submodAux_374。 -/
private theorem addMemSubmod_3 (honeA : (1 : S) ∈ submodAux_17 p K (m + 1) w 0) (B : ℝ)
    (v : inrE fun _ : κ => m + 1) : (X v : psIdl S fun _ : κ => m + 1) ∈ submodAux_374 m κ K w B (-B) := by
  classical
  rw [submodIffCoeff_2]
  intro I
  rw [coeff_X]
  split_ifs with h
  · subst h; simpa using honeA
  · exact Submodule.zero_mem _
/-- 用归纳法证明属于submodAux_374。 -/
private theorem powMemSubmod_11 (honeA : (1 : S) ∈ submodAux_17 p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ submodAux_17 p K (m + 1) w a → z ∈ submodAux_17 p K (m + 1) w b →
      y * z ∈ submodAux_17 p K (m + 1) w (a + b))
    {B α : ℝ} {f : psIdl S fun _ : κ => m + 1} (hf : f ∈ submodAux_374 m κ K w B α) (n : ℕ) :
    f ^ n ∈ submodAux_374 m κ K w B (n * α) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact addMemSubmod_8 honeA B
  | succ n ih =>
    rw [pow_succ]
    have e : ((n + 1 : ℕ) : ℝ) * α = n * α + α := by push_cast; ring
    rw [e]
    exact mulMemSubmod_14 hmul ih hf
/-- 用归纳法证明属于submodAux_374。 -/
private theorem prodMemSubmod_3 (honeA : (1 : S) ∈ submodAux_17 p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ submodAux_17 p K (m + 1) w a → z ∈ submodAux_17 p K (m + 1) w b →
      y * z ∈ submodAux_17 p K (m + 1) w (a + b))
    {B : ℝ} {ι : Type} (s : Finset ι) (f : ι → psIdl S fun _ : κ => m + 1) (α : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ submodAux_374 m κ K w B (α i)) :
    ∏ i ∈ s, f i ∈ submodAux_374 m κ K w B (∑ i ∈ s, α i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact addMemSubmod_8 honeA B
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulMemSubmod_14 hmul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 整理多项式得属于submodAux_374。 -/
private theorem evalMemSubmod_3 (hmono : Monotone (submodAux_17 p K (m + 1) w))
    (honeA : (1 : S) ∈ submodAux_17 p K (m + 1) w 0)
    (hmul : ∀ a b y z, y ∈ submodAux_17 p K (m + 1) w a → z ∈ submodAux_17 p K (m + 1) w b →
      y * z ∈ submodAux_17 p K (m + 1) w (a + b))
    {A ι : Type} [CommRing A] (h : A →+* psIdl S fun _ : κ => m + 1) (v : ι → psIdl S fun _ : κ => m + 1)
    (P : MvPolynomial ι A) {B γ β δ : ℝ}
    (hP : ∀ a, h (P.coeff a) ∈ submodAux_374 m κ K w B (γ * (a.degree : ℝ)))
    (hvAux : ∀ i, v i ∈ submodAux_374 m κ K w B β) (hδ : ∀ a ∈ P.support, (γ + β) * (a.degree : ℝ) ≤ δ) :
    eval₂ h v P ∈ submodAux_374 m κ K w B δ := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h1 := prodMemSubmod_3 honeA hmul a.support (fun i => v i ^ a i) (fun i => (a i : ℝ) * β)
    fun i _ => powMemSubmod_11 honeA hmul (hvAux i) (a i)
  have h2 := mulMemSubmod_14 hmul (hP a) h1
  refine fMemSubmod_5 hmono ?_ h2
  have e : γ * (a.degree : ℝ) + ∑ i ∈ a.support, (a i : ℝ) * β = (γ + β) * (a.degree : ℝ) := by
    rw [← Finset.sum_mul, Finsupp.degree_apply, Nat.cast_sum]; ring
  rw [e]; exact hδ a ha
/-- 分情形证明属于submodAux_374。 -/
private theorem fMemSubmod_7 (hmono : Monotone (submodAux_17 p K (m + 1) w)) {B α : ℝ}
    (hα : 0 ≤ α) {f : psIdl S fun _ : κ => m + 1} (hf : f ∈ submodAux_374 m κ K w B α)
    (h0 : constantCoeff f = 0) : f ∈ submodAux_374 m κ K w (B + α) 0 := by
  rw [submodIffCoeff_2] at hf ⊢
  intro I
  by_cases hI : I = 0
  · subst hI
    have hc : f.coeff 0 = 0 := by rw [← constantCoeff_eq]; exact h0
    rw [hc]; exact Submodule.zero_mem _
  · have h1 : (1 : ℝ) ≤ I.degree := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff I).1 hI)
    refine hmono ?_ (hf I)
    nlinarith
end Slope
/-- 改写后证明pderiv的上界。 -/
private theorem pderivEqZero {ι R : Type} [CommRing R] (i : ι) (f : MvPolynomial ι R) :
    (pderiv i f).totalDegree ≤ f.totalDegree := by
  classical
  refine Finset.sup_le fun a ha => ?_
  rw [mem_support_iff, coeff_pderiv] at ha
  have h1 : a + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 (left_ne_zero_of_mul ha)
  refine le_trans ?_ (le_totalDegree h1)
  show a.degree ≤ (a + Finsupp.single i 1).degree
  rw [map_add]; exact Nat.le_add_right _ _
/-- 改写后证明matrixDependent的上界。 -/
private theorem matrixDependentLeCard {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) {k : ℕ} (hρ : ∀ i, (ρ i).totalDegree ≤ k) :
    (matrixDependent ρ).totalDegree ≤ card ν * k := by
  rw [matrixDependent, Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprodA : (∏ i, (Matrix.of fun i j => pderiv (Sum.inr j) (ρ i)) (π i) i).totalDegree ≤
      card ν * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ => (pderivEqZero _ _).trans (hρ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]
/-- 由整数约束推出乘积的上界。 -/
private theorem degreeLeIndex [Fact p.Prime] {m Γ : ℕ} {κ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (I : ProjH fun _ : κ => m + 1) : 2 * I.degree ≤ index p m Γ I := by
  rw [index, Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hvAux : v.1.2 < m + 1 := v.2
  have hp1 : 1 ≤ p ^ v.1.2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have h2 : 2 ≤ p ^ v.1.2 * (Γ - 2 * v.1.2) :=
    le_trans (by omega) (Nat.mul_le_mul hp1 (le_refl (Γ - 2 * v.1.2)))
  rw [smul_eq_mul, mul_comm 2]
  exact Nat.mul_le_mul_left _ h2
/-- 用归纳法证明a.degree的上界。 -/
private theorem nLeDegree {m : ℕ} {κ S : Type} [CommRing S]
    {f : psIdl S fun _ : κ => m + 1} (hf : constantCoeff f = 0) (n : ℕ) :
    ∀ a ∈ (f ^ n).support, n ≤ a.degree := by
  classical
  induction n with
  | zero => intro a _; exact Nat.zero_le _
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.1 (support_mul _ _ ha)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mem_support_iff, ← constantCoeff_eq] at hc
      exact hc hf
    have h1 := ih b hb
    have h2 : 1 ≤ c.degree := Nat.one_le_iff_ne_zero.2 (mt (Finsupp.degree_eq_zero_iff c).1 hc0)
    rw [map_add]; omega
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_170 (c k : ℕ) :
    k * c + ((c + k + 2) ^ 4 + (k * k + 1) * c) * k ≤ (c + k + 1) * (c + k + 2) ^ 5 := by
  have mul8 : k ≤ c + k + 2 := by omega
  have hcs : c ≤ c + k + 2 := by omega
  have hs1 : 1 ≤ c + k + 2 := by omega
  have h1 : k * c ≤ (c + k + 2) ^ 4 :=
    calc k * c ≤ (c + k + 2) * (c + k + 2) := Nat.mul_le_mul mul8 hcs
      _ = (c + k + 2) ^ 2 := by ring
      _ ≤ (c + k + 2) ^ 4 := Nat.pow_le_pow_right hs1 (by norm_num)
  have h2 : k * k * k ≤ (c + k + 2) ^ 4 :=
    calc k * k * k ≤ (c + k + 2) * (c + k + 2) * (c + k + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul mul8 mul8) mul8
      _ = (c + k + 2) ^ 3 := by ring
      _ ≤ (c + k + 2) ^ 4 := Nat.pow_le_pow_right hs1 (by norm_num)
  calc k * c + ((c + k + 2) ^ 4 + (k * k + 1) * c) * k
      = 2 * (k * c) + (c + k + 2) ^ 4 * k + k * k * k * c := by ring
    _ ≤ 2 * (c + k + 2) ^ 4 + (c + k + 2) ^ 4 * k + (c + k + 2) ^ 4 * c := by
        have h3 := Nat.mul_le_mul_right c h2
        omega
    _ = 1 * (c + k + 2) ^ 5 := by ring
    _ ≤ (c + k + 1) * (c + k + 2) ^ 5 := Nat.mul_le_mul_right _ (by omega)
/-- 用归纳法证明系数恒等式。 -/
private theorem aevalEqCoeff_3 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (mvPolyWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, mvPolyWittVector, coe_eval₂Hom, eval₂_X]
/-- 用归纳法证明constantCoeff恒等式。 -/
private theorem constantCoeffEq_16 {A ι κ R : Type} [CommRing A] [CommRing R]
    (h : A →+* MvPolynomial κ R) (v : ι → MvPolynomial κ R) (hvAux : ∀ i, constantCoeff (v i) = 0)
    (P : MvPolynomial ι A) : constantCoeff (eval₂ h v P) = constantCoeff (h (constantCoeff P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hvAux]
/-- 改写后证明和式恒等式。 -/
private theorem constantCoeffEqAlgebraMap_2 {m : ℕ} {κ K S : Type} [Field K] [CommRing S] [Algebra K S]
    (r : K) : constantCoeff (algebraMap K (psIdl S fun _ : κ => m + 1) r) = algebraMap K S r := by
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.constantCoeff_C]
/-- 用归纳法证明属于Finset.range。 -/
private theorem rangeEqPow_8 {R : Type} [CommRing R] (u : R) (n : ℕ) :
    (1 + u) * ∑ i ∈ Finset.range n, (-u) ^ i = 1 - (-u) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
end ArithFixedDegreeCond_14
open ArithFixedDegreeCond_14 in
/-- 逐点验证该结论。 -/
theorem hmonoHa : ArithFixedDegreeCond_14 := by
  intro hSLImpl hSub p _ m Γ c k T E K S σ ν η _ _ _ _ _ _ _ _ ρ x g w hΓ hk hT hE hρ hx hu hg
  obtain ⟨hmono, honeA, hmul, -⟩ := hSLImpl p K (m + 1) η S w
  obtain ⟨-, a', ha', hHa⟩ := hu
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set e : ℝ := ((p : ℝ) ^ m)⁻¹ with he
  have he0 : 0 ≤ e := by positivity
  have hpe : (p : ℝ) ^ m * e = 1 := mul_inv_cancel₀ (pow_ne_zero _ hp0.ne')
  have hlev : ∀ (r : ℕ) (b : WittVector p S), OfEquivEquivCond p K (m + 1) w r b →
      b.coeff 0 ∈ submodAux_17 p K (m + 1) w (r * e) := by
    intro r b hb
    refine hmono (le_of_eq ?_) (hb 0 (Nat.succ_pos m))
    rw [he, zero_add, pow_one, pow_succ]
    field_simp
  set z := wittVectorEval p m x g with hz
  set d : ℕ := (c + k + 2) ^ 4 with hd
  set SubalgebraAddBoundMatrixEqData := (mvPolyWittVector p K z (matrixDependent ρ)).coeff 0 with hZ0
  set y : σ ⊕ ν → psIdl S fun _ : σ ⊕ ν => m + 1 := fun l =>
    (eval₂Hom (WittVector.map C) (aevalId p (fun _ : σ ⊕ ν => m + 1) S) (g l)).coeff 0 with hy
  have hzlImpl : ∀ l, (z l).coeff 0 = C ((x l).coeff 0) + y l := by
    intro l
    simp only [hz, hy, wittVectorEval, WittVector.add_coeff_zero, WittVector.map_coeff]
  have huni : ∀ i : σ ⊕ ν, (aevalId p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0 =
      X ⟨(i, 0), Nat.succ_pos m⟩ := by
    intro i
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
  have hy0 : ∀ l, y l ∈ submodAux_374 m (σ ⊕ ν) K w (d * e) 0 := by
    intro l
    have h1 : y l = eval₂ (WittVector.constantCoeff.comp (WittVector.map C))
        (fun i => (aevalId p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) (g l) := by
      simp only [hy, coe_eval₂Hom]
      rw [← WittVector.constantCoeff_apply, eval₂_comp_left]
      rfl
    rw [h1]
    refine evalMemSubmod_3 hmono honeA hmul _ _ _ (γ := d * e) (β := -(d * e)) (fun a => ?_)
      (fun i => ?_) (fun a _ => by simp)
    · rw [RingHom.comp_apply, WittVector.constantCoeff_apply, WittVector.map_coeff]
      refine addMemSubmod_4 (hmono (le_of_eq ?_) (hlev _ _ ((hg l).2.1 a)))
      push_cast; ring
    · rw [huni]; exact addMemSubmod_3 honeA _ _
  have hce : 0 ≤ (c : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he0
  have isAlgAux148 : ∀ l, y l = eval₂ (WittVector.constantCoeff.comp (WittVector.map C))
      (fun i => (aevalId p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) (g l) := by
    intro l
    simp only [hy, coe_eval₂Hom]
    rw [← WittVector.constantCoeff_apply, eval₂_comp_left]
    rfl
  have hyc : ∀ l, constantCoeff (y l) = 0 := by
    intro l
    have hg0 : constantCoeff (g l) = 0 := by
      have h1 := (hg l).1
      rwa [← constantCoeff_eq] at h1
    have hClBallMem : ∀ i : σ ⊕ ν,
        constantCoeff ((aevalId p (fun _ : σ ⊕ ν => m + 1) S i).coeff 0) = 0 := by
      intro i
      rw [huni]
      exact MvPolynomial.constantCoeff_X (R := S) _
    rw [isAlgAux148 l, constantCoeffEq_16 _ _ hClBallMem, hg0, map_zero, map_zero]
  set P0 : MvPolynomial (σ ⊕ ν) K :=
    (matrixDependent ρ).map (WittVector.constantCoeff (p := p) (R := K)) with hP0
  have hAevalEq_106 : SubalgebraAddBoundMatrixEqData = aeval (fun l => (z l).coeff 0) P0 := (aevalEqCoeff_3 z _).symm
  have hJx : (mvPolyWittVector p K x (matrixDependent ρ)).coeff 0 = aeval (fun l => (x l).coeff 0) P0 :=
    (aevalEqCoeff_3 x _).symm
  have ha0 : aeval (fun l => (x l).coeff 0) P0 * a'.coeff 0 = 1 := by
    have h1 := congrArg (fun b : WittVector p S => b.coeff 0) ha'
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero, hJx] using h1
  have hZc : constantCoeff SubalgebraAddBoundMatrixEqData = aeval (fun l => (x l).coeff 0) P0 := by
    rw [hAevalEq_106, aeval_def, eval₂_comp_left, aeval_def]
    congr 1
    · exact RingHom.ext fun r => by rw [RingHom.comp_apply]; exact constantCoeffEqAlgebraMap_2 r
    · funext l
      simp only [Function.comp_apply, hzlImpl, map_add, MvPolynomial.constantCoeff_C, hyc, add_zero]
  set u : psIdl S fun _ : σ ⊕ ν => m + 1 := C (a'.coeff 0) * SubalgebraAddBoundMatrixEqData - 1 with starProjectionAux
  have huc : constantCoeff u = 0 := by
    rw [starProjectionAux, map_sub, map_mul, MvPolynomial.constantCoeff_C, hZc, map_one]
    linear_combination ha0
  have hvAux : ∀ l, (z l).coeff 0 ∈ submodAux_374 m (σ ⊕ ν) K w (d * e) (c * e) := by
    intro l
    rw [hzlImpl]
    exact Submodule.add_mem _ (addMemSubmod_4 (hlev c (x l) (hx l)))
      (fMemSubmod_5 hmono hce (hy0 l))
  have hZs : SubalgebraAddBoundMatrixEqData ∈ submodAux_374 m (σ ⊕ ν) K w (d * e) (((k * k : ℕ) : ℝ) * (c * e)) := by
    rw [hAevalEq_106, aeval_def]
    refine evalMemSubmod_3 hmono honeA hmul _ _ _ (γ := 0) (β := c * e) (fun a => ?_) hvAux
      (fun a ha => ?_)
    · rw [zero_mul, MvPolynomial.algebraMap_apply]
      refine addMemSubmod_4 ?_
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ honeA
    · have h2 : a.degree ≤ (matrixDependent ρ).totalDegree := le_totalDegree (support_map_subset _ _ ha)
      have h3 := matrixDependentLeCard ρ hρ
      have h4 : card ν ≤ k := by
        have h5 := hk
        rw [Fintype.card_sum] at h5
        omega
      have h5 : a.degree ≤ k * k := h2.trans (h3.trans (Nat.mul_le_mul_right _ h4))
      have h6Aux : (a.degree : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast h5
      rw [zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right h6Aux hce
  have hα : 0 ≤ (c : ℝ) * e + ((k * k : ℕ) : ℝ) * (c * e) :=
    (add_nonneg) hce (mul_nonneg (Nat.cast_nonneg _) hce)
  have hus : u ∈ submodAux_374 m (σ ⊕ ν) K w (d * e) (c * e + ((k * k : ℕ) : ℝ) * (c * e)) :=
    Submodule.sub_mem _ (mulMemSubmod_14 hmul (addMemSubmod_4 (hlev c a' hHa)) hZs)
      (fMemSubmod_5 hmono hα (addMemSubmod_8 honeA _))
  have hHmonoEq_2 := fMemSubmod_7 hmono hα hus huc
  set N := E * p ^ m with hN
  set W : psIdl S fun _ : σ ⊕ ν => m + 1 :=
    C (a'.coeff 0) * ∑ n ∈ Finset.range (T + 1), (-u) ^ n with hW
  have hWs : W ∈ submodAux_374 m (σ ⊕ ν) K w (d * e + (c * e + ((k * k : ℕ) : ℝ) * (c * e)))
      (c * e + 0) := by
    rw [hW]
    refine mulMemSubmod_14 hmul (addMemSubmod_4 (hlev c a' hHa))
      (Submodule.sum_mem _ fun n _ => ?_)
    have h1 := powMemSubmod_11 honeA hmul (Submodule.neg_mem _ hHmonoEq_2) n
    rwa [mul_zero] at h1
  refine ⟨W ^ N, fun I hI => ?_, ?_⟩
  · refine hmono ?_ (powMemSubmod_11 honeA hmul hWs N I)
    have hdegAux : I.degree ≤ k * p ^ m := by
      have h1 := (degreeLeIndex (p := p) hΓ I).trans (hI.trans hT)
      rw [mul_assoc] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by norm_num)
    have coeffAux_54 : (I.degree : ℝ) * e ≤ k := by
      have h1 : (I.degree : ℝ) ≤ k * (p : ℝ) ^ m := by exact_mod_cast hdegAux
      calc (I.degree : ℝ) * e ≤ k * (p : ℝ) ^ m * e := mul_le_mul_of_nonneg_right h1 he0
        _ = k := by rw [mul_assoc, hpe, mul_one]
    have key : (N : ℝ) * (c * e + 0) +
        (d * e + (c * e + ((k * k : ℕ) : ℝ) * (c * e))) * (I.degree : ℝ) =
        E * c + (d + (k * k + 1) * c) * ((I.degree : ℝ) * e) := by
      rw [hN]; push_cast
      linear_combination ((E : ℝ) * c) * hpe
    have hA : (E : ℝ) * c ≤ k * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hE)
      (Nat.cast_nonneg c)
    have hB : ((d : ℝ) + (k * k + 1) * c) * ((I.degree : ℝ) * e) ≤ (d + (k * k + 1) * c) * k :=
      mul_le_mul_of_nonneg_left coeffAux_54 (by positivity)
    have hbdAux : k * c + (d + (k * k + 1) * c) * k ≤ (c + k + 1) * (c + k + 2) ^ 5 := by
      rw [hd]; exact powBoundAux_170 c k
    have hbd' : (k : ℝ) * c + ((d : ℝ) + (k * k + 1) * c) * k ≤
        (((c + k + 1) * (c + k + 2) ^ 5 : ℕ) : ℝ) := by exact_mod_cast hbdAux
    linarith [key, hA, hB, hbd']
  · have hUnitsGt : C (a'.coeff 0) * SubalgebraAddBoundMatrixEqData = 1 + u := by rw [starProjectionAux]; ring
    have hprodA : W ^ N * SubalgebraAddBoundMatrixEqData ^ N = (1 - (-u) ^ (T +  1)) ^ N := by
      rw [← mul_pow, hW, ← rangeEqPow_8, ←                      hUnitsGt]; ring
    rw [hprodA]
    have hq : (-u) ^ (T + 1) ∈ idealAux_12 p m                 Γ T (σ ⊕ ν) S := by
      show ∀ a ∈ ((-u) ^ (T + 1)).support, T < index p m Γ a
      intro a ha
      have h1 := nLeDegree (by rw [map_neg, huc, neg_zero]) (T + 1) a ha
      have h2 := degreeLeIndex (p := p) hΓ a
      omega
    obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (1 - (-u) ^ (T + 1)) 1 N
    rw [one_pow] at hr
    rw [hr, show (1 - (-u) ^ (T + 1) - 1 : psIdl S fun _ : σ ⊕ ν => m + 1) = -(-u) ^ (T + 1) by ring]
    exact Ideal.mul_mem_right _ _ (neg_mem hq)
end Arithmetic.FixedDegree
end
end

/- P.M84673 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V
section initAux_5
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R]
omit hp in
/-- 化简后证明系数恒等式。 -/
private theorem wittVectorEqCoeff_7 (x : WittVector p R) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]
/-- 逐点定义wittVector_37。 -/
private def wittVector_37 (n : ℕ) (x : WittVector p R) : WittVector p R :=
  WittVector.mk p fun i => x.coeff (i + n)
/-- 用外延性验证幂恒等式。 -/
private theorem xEqWittVector (x : WittVector p R) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (wittVector_37 n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [wittVectorEqCoeff_7]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, wittVector_37, WittVector.coeff_mk]
  · intro k
    rw [wittVectorEqCoeff_7]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl
/-- 化简后证明系数恒等式。 -/
private theorem coeffEqWittVector (a b : WittVector p R) (n : ℕ) :
    (a + b).coeff n = (WittVector.init (n + 1) a + WittVector.init (n + 1) b).coeff n := by
  have h := congrArg (fun z => WittVector.coeff z n) (WittVector.init_add a b (n + 1))
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte] at h
  exact h
/-- 用外延性验证系数恒等式。 -/
private theorem coeffEq_208 (x y : WittVector p R) (l : ℕ) (hy : ∀ i ≤ l, y.coeff i = 0) :
    (x + y).coeff l = x.coeff l := by
  rw [coeffEqWittVector]
  have h0 : WittVector.init (l + 1) y = 0 := by
    ext i
    rw [wittVectorEqCoeff_7, WittVector.zero_coeff]
    split_ifs with h
    · exact hy i (by omega)
    · rfl
  rw [h0, add_zero]
  simp only [wittVectorEqCoeff_7, Nat.lt_succ_self, ↓reduceIte]
variable [CharP R p]
/-- 用归纳法证明系数恒等式。 -/
private theorem wittVectorEqCoeff_12 (t : R) (g : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := xEqWittVector g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [wittVectorEqCoeff_7]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * wittVector_37 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (wittVector_37 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, wittVector_37,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))
/-- 用归纳法证明所需的z存在。 -/
private theorem powEqWittVector_3 (D : WittVector p R) (hD : D.coeff 0 = 0)
    (k : ℕ) (y : WittVector p R) : ∃ z, y * D ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨e, he⟩ : ∃ e, D = WittVector.verschiebung^[1] e :=
    ⟨D.shift 1, WittVector.eq_iterate_verschiebung fun i hi => by
      rw [Nat.lt_one_iff.1 hi]; exact hD⟩
  induction k with
  | zero => exact ⟨y, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] e, ?_⟩
    rw [pow_succ, ← mul_assoc, hz, he, WittVector.iterate_verschiebung_mul]
end initAux_5
section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type}
  [CommRing S] [Algebra K S] (x : η → WittVector p S)
omit [CharP K p] in
/-- 改写后证明OfEquivEquivCond。 -/
private theorem wittVector_12 (c : ℝ) : UniformlyEncardCond.OfEquivEquivCond p K n x c 0 := fun j _ => by
  rw [WittVector.zero_coeff]; exact Submodule.zero_mem _
/-- 用归纳法证明OfEquivEquivCond。 -/
private theorem wittVectorSucc {c : ℕ} {y : WittVector p S} (hy : UniformlyEncardCond.OfEquivEquivCond p K n x c y) (k : ℕ) :
    UniformlyEncardCond.OfEquivEquivCond p K n x (k * c : ℕ) (y ^ k) := by
  obtain ⟨-, -, -, -, hint, -, hmul, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S x
  induction k with
  | zero =>
    have h := hint 1
    simp only [Int.cast_one] at h
    simpa using h
  | succ k ih =>
    have h := hmul _ _ _ _ ih hy
    rw [pow_succ]
    convert h using 2
    ring_nf
/-- 由整数约束推出OfEquivEquivCond。 -/
private theorem wittVectorTeichmuller_2 (l : η) (hn : 0 < n) :
    UniformlyEncardCond.OfEquivEquivCond p K n x (1 : ℕ) (WittVector.teichmuller p ((x l).coeff 0)) := by
  obtain ⟨-, -, -, hgen, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S x
  intro i hi
  rcases i with _ | i
  · rw [WittVector.teichmuller_coeff_zero]
    simpa using hgen l 0 hn
  · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    exact Submodule.zero_mem _
end Span
/-- 用归纳法证明PrimeCharPCond_55。 -/
theorem charPCharPOfInjectiveAlgebraMap_3 : PrimeCharPCond_55 := by
  intro p _ m σ K S η _ _ _ _ w o o' a hvAux hab j hj
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨-, -, -, hgen, -, haddAux, hmul, -⟩ := UniformlyEncardCond.monotoneWittVector p K (m + 1) η S w
  have hu : ((w o).coeff 0)⁻¹ * (w o).coeff 0 = 1 := inv_mul_cancel₀ hvAux
  set v0 := (w o).coeff 0 with hv0Aux
  set t := WittVector.teichmuller p (v0 ^ σ) with ht
  set τ := WittVector.teichmuller p (v0⁻¹ ^ σ) with hτ
  have hTBound_7 : τ * t = 1 := by rw [ht, hτ, ← map_mul, ← mul_pow, hu, one_pow, map_one]
  set D := t - w o ^ σ with hD
  have hD0 : D.coeff 0 = 0 := by
    rw [hD, ← WittVector.constantCoeff_apply, map_sub, map_pow, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, ht, WittVector.teichmuller_coeff_zero, sub_self]
  have hrec : a = τ * w o' + a * (τ * D) := by
    have h1 : a * t = w o' + a * D := by rw [← hab, hD]; ring_nf
    calc a = a * (τ * t) := by rw [hTBound_7, mul_one]
      _ = τ * (a * t) := by ring_nf
      _ = τ * w o' + a * (τ * D) := by rw [h1]; ring_nf
  have hsum : ∀ r, a = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k + a * (τ * D) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      calc a = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k + a * (τ * D) ^ r := ih
        _ = ∑ k ∈ Finset.range r, τ ^ (k + 1) * w o' * D ^ k +
            (τ * w o' + a * (τ * D)) * (τ * D) ^ r := by rw [← hrec]
        _ = _ := by ring_nf
  have htermA : ∀ k ∈ Finset.range (j + 1),
      t ^ (j + 1) * (τ ^ (k + 1) * w o' * D ^ k) = t ^ (j - k) * w o' * D ^ k := by
    intro k hk
    have hk' : j + 1 = (j - k) + (k + 1) := by have := Finset.mem_range.1 hk; omega
    rw [hk', pow_add]
    calc t ^ (j - k) * t ^ (k + 1) * (τ ^ (k + 1) * w o' * D ^ k)
        = t ^ (j - k) * (τ * t) ^ (k + 1) * w o' * D ^ k := by ring_nf
      _ = _ := by rw [hTBound_7, one_pow, mul_one]
  have hsplit : t ^ (j + 1) * a = ∑ k ∈ Finset.range (j + 1), t ^ (j - k) * w o' * D ^ k +
      t ^ (j + 1) * a * τ ^ (j + 1) * D ^ (j + 1) := by
    conv_lhs => rw [hsum (j + 1)]
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl htermA]
    ring_nf
  have hlhs : (t ^ (j + 1) * a).coeff j = v0 ^ (σ * (j + 1) * p ^ j) * a.coeff j := by
    rw [ht, ← map_pow, wittVectorEqCoeff_12, ← pow_mul, ← pow_mul, mul_assoc]
  obtain ⟨z, hz⟩ := powEqWittVector_3 D hD0 (j + 1) (t ^ (j + 1) * a * τ ^ (j + 1))
  have hlowAux : ∀ i ≤ j, (t ^ (j + 1) * a * τ ^ (j + 1) * D ^ (j + 1)).coeff i = 0 := by
    intro i hi
    rw [hz]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ (by omega)
  rw [← hlhs, hsplit, coeffEq_208 _ _ _ hlowAux]
  have hn : 0 < m + 1 := Nat.succ_pos m
  have hvSImpl : UniformlyEncardCond.OfEquivEquivCond p K (m + 1) w ((1 : ℕ) : ℝ) (w o) := by simpa using hgen o
  have hbSAux : UniformlyEncardCond.OfEquivEquivCond p K (m + 1) w ((1 : ℕ) : ℝ) (w o') := by simpa using hgen o'
  have htS : UniformlyEncardCond.OfEquivEquivCond p K (m + 1) w ((σ * 1 : ℕ) : ℝ) t := by
    rw [ht, map_pow]
    exact wittVectorSucc w (wittVectorTeichmuller_2 w o hn) σ
  have hDS : UniformlyEncardCond.OfEquivEquivCond p K (m + 1) w ((σ * 1 : ℕ) : ℝ) D := by
    have h2 := wittVectorSucc w hvSImpl σ
    rw [hD, sub_eq_add_neg]
    exact (haddAux _ _ _ htS (haddAux _ _ _ h2 h2).2).1
  have hS : UniformlyEncardCond.OfEquivEquivCond p K (m + 1) w ((1 + σ * j : ℕ) : ℝ)
      (∑ k ∈ Finset.range (j + 1), t ^ (j - k) * w o' * D ^ k) := by
    refine Finset.sum_induction _ (fun y => UniformlyEncardCond.OfEquivEquivCond p K (m + 1) w ((1 + σ * j : ℕ) : ℝ) y)
      (fun y z hy hz => (haddAux _ _ _ hy hz).1) (wittVector_12 w _) fun k hk => ?_
    have h := hmul _ _ _ _ (hmul _ _ _ _ (wittVectorSucc w htS (j - k)) hbSAux) (wittVectorSucc w hDS k)
    have hk' : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have e : (j - k) * (σ * 1) + 1 + k * (σ * 1) = 1 + σ * j := by
      rw [mul_one, add_comm _ 1, add_assoc, ← add_mul, Nat.sub_add_cancel hk', mul_comm]
    rw [← e]
    exact h
  have h := hS j (by omega)
  convert h using 2
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp
  ring_nf
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V
/-- 用归纳法证明属于submodAux_17。 -/
private theorem powMemMul (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {y : S} {d : ℝ}
    (hy : y ∈ UniformlyEncardCond.submodAux_17 p K n x d) (k : ℕ) : y ^ k ∈ UniformlyEncardCond.submodAux_17 p K n x (k * d) := by
  obtain ⟨-, honeA, hmul, -⟩ := UniformlyEncardCond.monotoneWittVector p K n η S x
  induction k with
  | zero => simpa using honeA
  | succ k ih =>
    rw [pow_succ]
    convert hmul _ _ _ _ ih hy using 2
    push_cast
    ring
/-- 用归纳法证明属于submodAux_17。 -/
private theorem coeffMemSubmod_4 (hQ : PrimeCharPCond_55) (p : ℕ) [Fact p.Prime] (m N : ℕ)
    (K S : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S) (σ : Fin N → ℕ)
    (hvAux : v.coeff 0 ≠ 0) (hab : ∀ q, a q * v ^ σ q.2 = b q)
    (J : ProjH fun _ : Fin N × Fin N => m + 1) :
    v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J *
        ev K _ a (monomial J 1) ∈ UniformlyEncardCond.submodAux_17 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) J : ℕ) / p ^ m : ℝ) := by
  obtain ⟨-, honeA, hmul, -⟩ :=
    UniformlyEncardCond.monotoneWittVector p K (m + 1) (Option (Fin N × Fin N)) S (fun o => o.elim v b)
  have haddAux : ∀ f g : ProjH fun _ : Fin N × Fin N => m + 1,
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) f *
          ev K _ a (monomial f 1) ∈ UniformlyEncardCond.submodAux_17 p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) f : ℕ) / p ^ m : ℝ) →
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) g *
          ev K _ a (monomial g 1) ∈ UniformlyEncardCond.submodAux_17 p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) g : ℕ) / p ^ m : ℝ) →
      v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) (f + g) *
          ev K _ a (monomial (f + g) 1) ∈ UniformlyEncardCond.submodAux_17 p K (m + 1)
        (fun o : Option (Fin N × Fin N) => o.elim v b)
        ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) (f + g) : ℕ) / p ^ m :
          ℝ) := by
    intro f g hf hg
    have hfg : monomial (f + g) (1 : K) = monomial f 1 * monomial g 1 := by
      rw [monomial_mul_monomial, mul_one]
    convert hmul _ _ _ _ hf hg using 1
    · simp only [map_add, Nat.cast_add, add_div]
    · rw [hfg, map_mul, map_add, pow_add]
      ring
  induction J using Finsupp.induction_linear with
  | zero => simpa using honeA
  | add f g hf hg => exact haddAux f g hf hg
  | single q n =>
    have h1 := hQ p m (σ q.1.1.2) K S (Option (Fin N × Fin N)) (fun o => o.elim v b) none
      (some q.1.1) (a q.1.1) hvAux (hab q.1.1) q.1.2 (Nat.lt_succ_iff.mp q.2)
    have h1Impl : v.coeff 0 ^ Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2)
          (Finsupp.single q 1) * ev K _ a (monomial (Finsupp.single q 1) 1) ∈
        UniformlyEncardCond.submodAux_17 p K (m + 1) (fun o : Option (Fin N × Fin N) => o.elim v b)
          ((Finsupp.weight (fun q => (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2)
            (Finsupp.single q 1) : ℕ) / p ^ m : ℝ) := by
      simpa [Finsupp.weight_single, ev, aeval_monomial] using h1
    induction n with
    | zero => simpa using honeA
    | succ n ih =>
      simp only [Finsupp.single_add]
      exact haddAux _ _ ih h1Impl
/-- 清分母后证明该结论。 -/
theorem hmonoElim : ArithFixedDegreeCond_7 := by
  intro hQ p _ m N K S _ _ _ _ a b v σ J E hvAux hab hE
  obtain ⟨hmono, -, hmul, hgen, -⟩ :=
    UniformlyEncardCond.monotoneWittVector p K (m + 1) (Option (Fin N × Fin N)) S (fun o => o.elim v b)
  have hkeyAux := coeffMemSubmod_4 hQ p m N K S a b v σ hvAux hab J
  set W := Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 =>
    σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J
  set D := Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 =>
    (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2) J
  set P := Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h0 : v.coeff 0 ∈ UniformlyEncardCond.submodAux_17 p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b) (1 / p ^ m : ℝ) := by
    have e : (1 / p ^ m : ℝ) = 1 * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by
      field_simp
      ring
    rw [e]
    exact hgen none 0 (Nat.succ_pos m)
  have poly117 : D ≤ P + W := by
    simp only [D, P, W, Finsupp.weight_apply, ← Finsupp.sum_add]
    refine Finset.sum_le_sum fun q _ => ?_
    simp only [smul_eq_mul]
    have : (1 + σ q.1.1.2 * q.1.2) * p ^ q.1.2 ≤
        p ^ q.1.2 + σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2 := by
      nlinarith [Nat.zero_le (σ q.1.1.2 * p ^ q.1.2)]
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ this
  have hsplit : v.coeff 0 ^ E = v.coeff 0 ^ (E - W) * v.coeff 0 ^ W := by
    rw [← pow_add, Nat.sub_add_cancel hE]
  rw [hsplit, mul_assoc]
  refine hmono ?_ (hmul _ _ _ _ (powMemMul p K (m + 1) _ h0 (E - W)) hkeyAux)
  have hle : ((E - W : ℕ) : ℝ) + D ≤ ((E + P : ℕ) : ℝ) := by exact_mod_cast (by omega)
  calc ((E - W : ℕ) : ℝ) * (1 / p ^ m) + (D : ℝ) / p ^ m
        = (((E - W : ℕ) : ℝ) + D) / p ^ m := by ring
    _ ≤ ((E + P : ℕ) : ℝ) / p ^ m := by gcongr
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V
/-- 化简后证明Finsupp.weight的上界。 -/
private theorem finsuppBound_6 {ι : Type} {w w' : ι → ℕ} (h : ∀ v, w v ≤ w' v) (f : ι →₀ ℕ) :
    Finsupp.weight w f ≤ Finsupp.weight w' f := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)
/-- 整理多项式得乘积恒等式。 -/
private theorem finsuppEq_68 {ι : Type} (w w' : ι → ℕ) (c : ℕ) (f : ι →₀ ℕ) :
    Finsupp.weight (fun v => w v + c * w' v) f = Finsupp.weight w f + c * Finsupp.weight w' f := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 整理多项式得和式恒等式。 -/
private theorem sumEqFinsupp_4 {p m N : ℕ} (c : Fin N × Fin N → ℕ)
    (I : ProjH fun _ : Fin N × Fin N => m + 1) :
    ∑ q, c q * domDeg p I q = Finsupp.weight (fun v => c v.1.1 * p ^ v.1.2) I := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring
/-- 用归纳法证明系数恒等式。 -/
private theorem coeffEq_4 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (v : WittVector p S) (n : ℕ) : (v ^ n).coeff 0 = v.coeff 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 改写后证明submodAux_17的上界。 -/
private theorem monotoneAux_3 {p : ℕ} {K : Type} [Field K] {n : ℕ} {η S : Type}
    [CommRing S] [Algebra K S] (x : η → WittVector p S) {c d : ℝ} (h : c ≤ d) :
    UniformlyEncardCond.submodAux_17 p K n x c ≤ UniformlyEncardCond.submodAux_17 p K n x d := by
  unfold UniformlyEncardCond.submodAux_17 smDep
  refine Submodule.map_mono fun P hP => ?_
  rw [mem_restrictSupport_iff] at hP ⊢
  exact fun a ha => le_trans (hP ha) h
/-- 分情形证明该结论。 -/
theorem hbelowSupport : ArithFixedDegreeCond_12 := by
  intro hDW hSM p _ m N j T y G s K S _ _ _ _ a b v σ I hvAux hab hlowAux hσ hI2 mulLeAdd hcol hdefAux hSumMemPowerset
  by_cases hbelow : ∃ q ∈ I.support, q.1.1.2 < q.1.1.1
  · obtain ⟨q, hq, hlt⟩ := hbelow
    have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    have hu : IsUnit (v ^ σ q.1.1.2) := (WittVector.isUnit_of_coeff_zero_ne_zero v hvAux).pow _
    have ha : a q.1.1 = 0 := by
      have h := hab q.1.1
      rw [hlowAux q.1.1 hlt] at h
      exact hu.mul_left_eq_zero.1 h
    have htRank : ev K _ a (monomial I (1 : K)) = 0 := by
      simp only [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_eq_zero hq ?_
      rw [ha, WittVector.zero_coeff]
      exact zero_pow (Finsupp.mem_support_iff.1 hq)
    rw [htRank, mul_zero]
    exact Submodule.zero_mem _
  push Not at hbelow
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  set e := (T - 2 * y - 1) * p ^ m with he
  have hdiag := hDW p m N j T y I hbelow hI2 mulLeAdd hcol hdefAux
  let dg : Fin N → inrE fun _ : Fin N × Fin N => m + 1 := fun i => ⟨((i, i), 0), Nat.succ_pos m⟩
  have torsionPoints : Function.Injective dg := fun i i' h => by
    simpa [dg] using congrArg (fun w : inrE fun _ : Fin N × Fin N => m + 1 => w.1.1.1) h
  let D : ProjH fun _ : Fin N × Fin N => m + 1 := ∑ i : Fin N with j ≤ i.val, Finsupp.single (dg i) e
  have valuationSubringAux_116 : D ≤ I := by
    refine Finsupp.le_def.2 fun q => ?_
    simp only [D, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases h : ∃ i, j ≤ i.val ∧ dg i = q
    · obtain ⟨i, hi, rfl⟩ := h
      rw [Finset.sum_eq_single i]
      · simpa using hdiag i hi
      · intro i' _ hNeA
        exact ite_eq_right_iff.2 fun h' => absurd (torsionPoints h') hNeA
      · intro h'
        simp [hi] at h'
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro i hi
        exact ite_eq_right_iff.2 fun h' => absurd ⟨i, (Finset.mem_filter.1 hi).2, h'⟩ h
  set J := I - D with hJdef
  have hIJ : I = D + J := (add_tsub_cancel_of_le valuationSubringAux_116).symm
  have hw : ∀ w : (inrE fun _ : Fin N × Fin N => m + 1) → ℕ,
      Finsupp.weight w I = Finsupp.weight w D + Finsupp.weight w J := fun w => by
    conv_lhs => rw [hIJ]
    exact map_add _ _ _
  have hDerivativeEqPos : ∀ w : (inrE fun _ : Fin N × Fin N => m + 1) → ℕ,
      Finsupp.weight w D = ∑ i : Fin N with j ≤ i.val, e * w (dg i) := fun w => by
    simp only [D, map_sum, Finsupp.weight_single, smul_eq_mul]
  have hIdealSpan : ∑ k, σ k * ∑ i, domDeg p I (i, k) =
      Finsupp.weight (fun v : inrE fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) I := by
    rw [← sumEqFinsupp_4 (fun q => σ q.2) I, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hHasFDerivAtEqDifferentiableAt_2 : Finsupp.weight (fun v : inrE fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) D
      = e * ∑ i : Fin N with j ≤ i.val, σ i := by
    rw [hDerivativeEqPos, Finset.mul_sum]
    simp [dg]
  have hMulEq_30 : Finsupp.weight (fun v : inrE fun _ : Fin N × Fin N => m + 1 => p ^ v.1.2) I ≤
      N * T * p ^ m := by
    have h := sumEqFinsupp_4 (p := p) (fun _ => 1) I
    simp only [one_mul] at h
    rw [← h, Fintype.sum_prod_type]
    calc ∑ i, ∑ k, domDeg p I (i, k) ≤ ∑ _i : Fin N, T * p ^ m := Finset.sum_le_sum fun i _ => mulLeAdd i
      _ = N * T * p ^ m := by simp [mul_assoc]
  have f1 : Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 =>
        σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤
      Finsupp.weight (fun v : inrE fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2) J +
        s * Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2) J := by
    rw [← finsuppEq_68]
    refine finsuppBound_6 (fun q => ?_) J
    have h := Nat.mul_le_mul_right (q.1.2 * p ^ q.1.2) (hσ q.1.1.2)
    calc σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2
        = σ q.1.1.2 * p ^ q.1.2 + σ q.1.1.2 * (q.1.2 * p ^ q.1.2) := by ring
      _ ≤ _ := Nat.add_le_add_left h _
  have f2 : s * Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2) J ≤
      s * p ^ m := by
    refine Nat.mul_le_mul_left _ ?_
    have := hw (fun q : inrE fun _ : Fin N × Fin N => m + 1 => q.1.2 * p ^ q.1.2)
    omega
  have f3A := hw (fun v : inrE fun _ : Fin N × Fin N => m + 1 => σ v.1.1.2 * p ^ v.1.2)
  have f4 := hw (fun v : inrE fun _ : Fin N × Fin N => m + 1 => p ^ v.1.2)
  rw [hIdealSpan] at hSumMemPowerset
  set E := G * p ^ m - e * ∑ i : Fin N with j ≤ i.val, σ i with hE
  have hGE : G * p ^ m = E + e * ∑ i : Fin N with j ≤ i.val, σ i := by omega
  have formalMultilinearSeries_3 : Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 =>
      σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E := by omega
  have hrestA := hSM p m N K S a b v σ J E hvAux hab formalMultilinearSeries_3
  have hdegAux : ((E + Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J : ℕ)
      / p ^ m : ℝ) ≤ (G + N * T : ℕ) := by
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.2 hpos) m)]
    have h : E + Finsupp.weight (fun q : inrE fun _ : Fin N × Fin N => m + 1 => p ^ q.1.2) J ≤
        (G + N * T) * p ^ m := by
      rw [add_mul]
      omega
    exact_mod_cast h
  have hzeroA : ∀ q, (a q).coeff 0 * v.coeff 0 ^ σ q.2 = (b q).coeff 0 := fun q => by
    rw [← hab q, WittVector.mul_coeff_zero, coeffEq_4]
  have hmonAux : monomial I (1 : K) = monomial D 1 * monomial J 1 := by
    rw [monomial_mul_monomial, one_mul, ← hIJ]
  have hMonomEqCoeff :
      ev K _ a (monomial D (1 : K)) = ∏ i : Fin N with j ≤ i.val, (a (i, i)).coeff 0 ^ e := by
    simp only [D, monomial_sum_one, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← X_pow_eq_monomial, map_pow]
    congr 1
    exact aeval_X _ _
  have hprodA : (∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ e =
      (∏ i : Fin N with j ≤ i.val, (a (i, i)).coeff 0 ^ e) *
        v.coeff 0 ^ (e * ∑ i : Fin N with j ≤ i.val, σ i) := by
    rw [← Finset.prod_pow, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hzeroA (i, i)]
    ring
  have hkeyAux : v.coeff 0 ^ (G * p ^ m) * ev K _ a (monomial I (1 : K)) =
      (∏ i : Fin N with j ≤ i.val, (b (i, i)).coeff 0) ^ e *
        (v.coeff 0 ^ E * ev K _ a (monomial J (1 : K))) := by
    rw [hmonAux, map_mul, hMonomEqCoeff, hprodA, hGE]
    ring
  rw [hkeyAux]
  exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (monotoneAux_3 _ hdegAux hrestA)
end Arithmetic.FixedDegree
end
end

/- P.M84748 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
section verschiebungAux_2
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
/-- 用外延性验证系数恒等式。 -/
private lemma xEqWittVector_3 (x : WittVector p R) :
    x = WittVector.teichmuller p (x.coeff 0) + WittVector.verschiebung (x.shift 1) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · cases n with
    | zero => simp [WittVector.teichmuller_coeff_zero, WittVector.verschiebung_coeff_zero]
    | succ n =>
      rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, WittVector.verschiebung_coeff_succ,
        WittVector.shift_coeff, zero_add, Nat.add_comm]
  · intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)
/-- 改写后证明系数为零。 -/
private lemma coeffEqZero_30 {x y : WittVector p R} {n : ℕ}
    (hy : ∀ i < n, y.coeff i = 0) : ∀ i < n, (x * y).coeff i = 0 := by
  intro i hi
  rw [WittVector.eq_iterate_verschiebung hy, mul_comm, WittVector.iterate_verschiebung_mul_left]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
/-- 用外延性验证系数恒等式。 -/
private lemma coeffEq_173 {x y : WittVector p R} {n : ℕ} (hy : ∀ i < n, y.coeff i = 0) :
    ∀ i < n, (x + y).coeff i = x.coeff i := by
  intro i hi
  have h0 : WittVector.truncate n y = 0 := by
    ext k
    rw [WittVector.coeff_truncate, hy k k.isLt, TruncatedWittVector.coeff_zero]
  have h : WittVector.truncate n (x + y) = WittVector.truncate n x := by
    rw [map_add, h0, add_zero]
  have := congrArg (fun z => TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n) z) h
  simpa only [WittVector.coeff_truncate] using this
variable [CharP R p]
/-- 用外延性验证WittVector.frobenius恒等式。 -/
private lemma wittVectorEq_102 (r : R) :
    WittVector.frobenius (WittVector.teichmuller p r) = WittVector.teichmuller p (r ^ p) := by
  ext n
  rw [WittVector.coeff_frobenius_charP]
  cases n with
  | zero => simp only [WittVector.teichmuller_coeff_zero]
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      WittVector.teichmuller_coeff_pos p _ _ n.succ_pos, zero_pow (Fact.out : p.Prime).ne_zero]
/-- 用归纳法证明系数恒等式。 -/
private lemma wittVectorEqCoeff_11 (n : ℕ) : ∀ (r : R) (x : WittVector p R),
    (WittVector.teichmuller p r * x).coeff n = r ^ p ^ n * x.coeff n := by
  induction n with
  | zero =>
    intro r x
    simp only [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, pow_zero, pow_one]
  | succ n ih =>
    intro r x
    have h1 : WittVector.teichmuller p r * WittVector.teichmuller p (x.coeff 0) =
        WittVector.teichmuller p (r * x.coeff 0) := (map_mul (WittVector.teichmuller p) _ _).symm
    have h2 : WittVector.teichmuller p r * WittVector.verschiebung (x.shift 1) =
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      rw [mul_comm, ← WittVector.verschiebung_mul_frobenius, wittVectorEq_102, mul_comm]
    have h3 : WittVector.teichmuller p r * x = WittVector.teichmuller p (r * x.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (r ^ p) * x.shift 1) := by
      conv_lhs => rw [xEqWittVector_3 x]
      rw [mul_add, h1, h2]
    rw [h3, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ _ n.succ_pos,
      zero_add, WittVector.verschiebung_coeff_succ, ih, WittVector.shift_coeff, ← pow_mul,
      ← pow_succ', Nat.add_comm 1 n]
    intro k
    cases k with
    | zero => exact Or.inr (WittVector.verschiebung_coeff_zero _)
    | succ k => exact Or.inl (WittVector.teichmuller_coeff_pos p _ _ k.succ_pos)
/-- 用归纳法证明系数为零。 -/
private lemma coeffEqZero_56 {c : WittVector p R} (hc : c.coeff 0 = 0) :
    ∀ k i, i < k → (c ^ k).coeff i = 0 := by
  have hV : c = WittVector.verschiebung^[1] (c.shift 1) :=
    WittVector.eq_iterate_verschiebung (fun i hi => by
      have : i = 0 := by omega
      subst this; exact hc)
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have hk : c ^ k = WittVector.verschiebung^[k] ((c ^ k).shift k) :=
      WittVector.eq_iterate_verschiebung ih
    have h : c ^ (k + 1) = WittVector.verschiebung^[k] ((c ^ k).shift k) *
        WittVector.verschiebung^[1] (c.shift 1) := by
      rw [← hk, ← hV, pow_succ]
    rw [h, WittVector.iterate_verschiebung_mul]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
end verschiebungAux_2
/-- 改写后证明u₁恒等式。 -/
private lemma rangeEq_158 {R : Type} [CommRing R] (u u₁ t : R) (h : u * u₁ = 1) (n : ℕ) :
    u₁ = t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i + u₁ * (1 - u * t) ^ n := by
  have h1 := mul_neg_geom_sum (1 - u * t) n
  rw [sub_sub_cancel] at h1
  linear_combination (-u₁) * h1 + (t * ∑ i ∈ Finset.range n, (1 - u * t) ^ i) * h
/-- 用归纳法证明该结论。 -/
theorem subsingletonOrNontrivialCoeff : ArithFixedDegreeCond_37 := by
  intro hSLImpl hSub p _ m K S _ _ _ _ u u₁ hIdealGtElim j hj
  rcases subsingleton_or_nontrivial S with hS | hS
  · have h0 : u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j = 0 := Subsingleton.elim _ _
    rw [h0]
    exact zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨hmono, honeA, hmul, hgen, -, -, -, -⟩ := hSLImpl p K (m + 1) Unit S (fun _ => u)
  set J := submodAux_17 p K (m + 1) (fun _ : Unit => u) with hJA
  set ub := u.coeff 0 with hubAux
  set b := u₁.coeff 0 with hBEqMat
  have hValueEqZero_17 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : ub * b = 1 := by
    have := congrArg (fun z => WittVector.coeff z 0) hIdealGtElim
    simpa only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] using this
  have hcomp : ∀ i ≤ m, u.coeff i ∈ J (((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m) := by
    intro i hi
    have h := hgen () i (by omega)
    have e : (1 : ℝ) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ (m + 1) = ((p ^ i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      rw [one_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hValueEqZero_17.ne', Nat.cast_pow]
    rw [e] at h
    exact h
  have hu0 : ub ∈ J ((1 : ℕ) / (p : ℝ) ^ m) := by simpa using hcomp 0 (Nat.zero_le _)
  have hpowA : ∀ k : ℕ, ub ^ k ∈ J ((k : ℝ) / (p : ℝ) ^ m) := by
    intro k
    induction k with
    | zero => simpa using honeA
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) / (p : ℝ) ^ m = (k : ℝ) / (p : ℝ) ^ m + (1 : ℕ) / (p : ℝ) ^ m := by
        push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih hu0
  let Φ : ℤ → Submodule K S := fun a =>
    if a < 0 then ⊥ else (J ((a.toNat : ℝ) / (p : ℝ) ^ m)).comap
        (LinearMap.mulLeft K (ub ^ a.toNat))
  have hEquivFinEq : ∀ (a : ℕ) (s : S), s ∈ Φ (a : ℤ) ↔ ub ^ a * s ∈ J ((a : ℝ) / (p : ℝ) ^ m) := by
    intro a s
    simp only [Φ, if_neg (by omega : ¬ ((a : ℤ) < 0)), Int.toNat_natCast, Submodule.mem_comap,
      LinearMap.mulLeft_apply]
  have hBotEq_2 : ∀ a : ℤ, a < 0 → Φ a = ⊥ := by
    intro a ha
    simp only [Φ, if_pos ha]
  have hMonotoneEqBy_3 : Monotone Φ := by
    intro a c hac
    by_cases ha : a < 0
    · rw [hBotEq_2 a ha]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (not_lt.mp ha) hac)
    have hAddLeA : a' ≤ c' := by exact_mod_cast hac
    intro s hs
    rw [hEquivFinEq] at hs ⊢
    have e1 : ub ^ c' * s = ub ^ (c' - a') * (ub ^ a' * s) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hAddLeA]
    have e2 : (c' : ℝ) / (p : ℝ) ^ m = ((c' - a' : ℕ) : ℝ) / (p : ℝ) ^ m + (a' : ℝ) /
        (p : ℝ) ^ m := by
      rw [Nat.cast_sub hAddLeA]; ring
    rw [e1, e2]
    exact hmul _ _ _ _ (hpowA _) hs
  have hByEq_300 : (1 : S) ∈ Φ 0 := by
    have h := (hEquivFinEq 0 1).2 (by simpa using honeA)
    exact h
  have hAddEqBy_88 : ∀ a c, Φ a * Φ c ≤ Φ (a + c) := by
    intro a c
    by_cases ha : a < 0
    · rw [hBotEq_2 a ha, Submodule.bot_mul]; exact bot_le
    by_cases hc : c < 0
    · rw [hBotEq_2 c hc, Submodule.mul_bot]; exact bot_le
    obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp ha)
    obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hc)
    rw [Submodule.mul_le]
    intro s hs t ht
    rw [hEquivFinEq] at hs ht
    rw [← Nat.cast_add, hEquivFinEq]
    have e1 : ub ^ (a' + c') * (s * t) = (ub ^ a' * s) * (ub ^ c' * t) := by ring
    have e2 : ((a' + c' : ℕ) : ℝ) / (p : ℝ) ^ m =
        (a' : ℝ) / (p : ℝ) ^ m + (c' : ℝ) / (p : ℝ) ^ m := by
      push_cast; ring
    rw [e1, e2]
    exact hmul _ _ _ _ hs ht
  have hahnSeries_8 : ∀ (k : ℕ) (s : S), s ∈ J ((k : ℝ) / (p : ℝ) ^ m) → b ^ k * s ∈ Φ (k : ℤ) := by
    intro k s hs
    rw [hEquivFinEq, ← mul_assoc, ← mul_pow, hb, one_pow, one_mul]
    exact hs
  obtain ⟨hAddEqBy_15, hVarArithEq, -⟩ := hSub p m K S Empty Φ (fun _ => 0) hMonotoneEqBy_3 hByEq_300 hAddEqBy_88
  let G : ℤ → WittVector p S → Prop := fun γ a =>
    ∀ j ≤ m, a.coeff j ∈ Φ (-((p : ℤ) ^ j * (γ - 2 * (j : ℤ))))
  have hw : ∀ I : ProjH (fun _ : Empty => m + 1), Finsupp.weight (fun _ => (0 : ℤ)) I = 0 := by
    intro I; simp [Finsupp.weight_apply]
  have hto : ∀ γ a, G γ a → ∀ j ≤ m, ∀ I : ProjH (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* psIdl S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ))) := by
    intro γ a ha j hj I
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_C]
    split_ifs
    · exact ha j hj
    · exact zero_mem _
  have hback : ∀ γ (a : WittVector p S), (∀ j ≤ m, ∀ I : ProjH (fun _ : Empty => m + 1),
      ((WittVector.map (C : S →+* psIdl S fun _ : Empty => m + 1) a).coeff j).coeff I ∈
        Φ (Finsupp.weight (fun _ => (0 : ℤ)) I - (p : ℤ) ^ j * (γ - 2 * (j : ℤ)))) → G γ a := by
    intro γ a ha j hj
    have h := ha j hj 0
    rw [hw, zero_sub, WittVector.map_coeff, MvPolynomial.coeff_zero_C] at h
    exact h
  have hAddEqBy_37 : ∀ γ a c, G γ a → G γ c → G γ (a + c) := by
    intro γ a c ha hc
    have h := (hAddEqBy_15 γ _ _ (hto γ a ha) (hto γ c hc)).1
    rw [← map_add] at h
    exact hback γ _ h
  have hByEq_167 : ∀ γ a, G γ a → G γ (-a) := by
    intro γ a ha
    have h := (hAddEqBy_15 γ _ _ (hto γ a ha) (hto γ a ha)).2
    rw [← map_neg] at h
    exact hback γ _ h
  have hAddEqBy_36 : ∀ γ γ' a c, G γ a → G γ' c → G (γ + γ') (a * c) := by
    intro γ γ' a c ha hc
    have h := hVarArithEq γ γ' _ _ (hto γ a ha) (hto γ' c hc)
    rw [← map_mul] at h
    exact hback (γ + γ') _ h
  have hByEq_311 : ∀ γ, G γ 0 := by
    intro γ j _
    rw [WittVector.zero_coeff]
    exact zero_mem _
  have hByEq_185 : G 0 1 := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.one_coeff_zero]
      simpa using hByEq_300
    | succ j =>
      rw [WittVector.one_coeff_eq_of_pos p S (j + 1) j.succ_pos]
      exact zero_mem _
  have hT : G (-1) (WittVector.teichmuller p b) := by
    intro j _
    cases j with
    | zero =>
      rw [WittVector.teichmuller_coeff_zero]
      have h := hahnSeries_8 1 1 (by
        simpa using hmono (by positivity : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) / (p : ℝ) ^ m) honeA)
      rw [pow_one, mul_one] at h
      have e : -((p : ℤ) ^ (0 : ℕ) * (-1 - 2 * ((0 : ℕ) : ℤ))) = ((1 : ℕ) : ℤ) := by simp
      rw [e]
      exact h
    | succ j =>
      rw [WittVector.teichmuller_coeff_pos p _ _ j.succ_pos]
      exact zero_mem _
  have hA : G 0 (WittVector.teichmuller p b * u) := by
    intro j hj
    rw [wittVectorEqCoeff_11]
    have h := hahnSeries_8 (p ^ j) (u.coeff j) (hcomp j hj)
    cases j with
    | zero =>
      have e : b ^ p ^ 0 * u.coeff 0 = 1 := by
        simp only [pow_zero, pow_one]
        rw [← hubAux, mul_comm, hb]
      rw [e]
      simpa using hByEq_300
    | succ j =>
      refine hMonotoneEqBy_3 ?_ h
      have h1 : (0 : ℤ) < (p : ℤ) ^ (j + 1) :=
        pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      push_cast
      nlinarith
  have hc0 : (1 - WittVector.teichmuller p b * u).coeff 0 = 0 := by
    have h := congrArg (fun z => WittVector.coeff z 0)
      (sub_add_cancel (1 : WittVector p S) (WittVector.teichmuller p b * u))
    simp only [WittVector.add_coeff_zero, WittVector.one_coeff_zero, WittVector.mul_coeff_zero,
      WittVector.teichmuller_coeff_zero] at h
    rw [← hubAux, mul_comm b ub, hb] at h
    linear_combination h
  set c := 1 - WittVector.teichmuller p b * u with hCEqAdd
  have hCoeffMemSubring : G 0 c := by
    rw [hCEqAdd, sub_eq_add_neg]
    exact hAddEqBy_37 0 _ _ hByEq_185 (hByEq_167 0 _ hA)
  have hPowEqPowLePowRight_56 : ∀ i : ℕ, G 0 (c ^ i) := by
    intro i
    induction i with
    | zero => rw [pow_zero]; exact hByEq_185
    | succ i ih =>
      rw [pow_succ]
      have h := hAddEqBy_36 0 0 _ _ ih hCoeffMemSubring
      rw [add_zero] at h
      exact h
  have hRangeEqBy_4 : ∀ n : ℕ, G 0 (∑ i ∈ Finset.range n, c ^ i) := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact hByEq_311 0
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact hAddEqBy_37 0 _ _ ih (hPowEqPowLePowRight_56 n)
  have hEvalNeZero : G (-1) (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1), c ^ i) := by
    have h := hAddEqBy_36 (-1) 0 _ _ hT (hRangeEqBy_4 (m + 1))
    rw [add_zero] at h
    exact h
  have hsplit := rangeEq_158 u u₁ (WittVector.teichmuller p b) hIdealGtElim (m + 1)
  rw [mul_comm u (WittVector.teichmuller p b), ← hCEqAdd] at hsplit
  have hlowAux : ∀ i < m + 1, (u₁ * c ^ (m + 1)).coeff i = 0 :=
    coeffEqZero_30 (coeffEqZero_56 hc0 (m + 1))
  have hj' : u₁.coeff j = (WittVector.teichmuller p b * ∑ i ∈ Finset.range (m + 1),
      c ^ i).coeff j := by
    conv_lhs => rw [hsplit]
    exact coeffEq_173 hlowAux j (by omega)
  have hfin := hEvalNeZero j hj
  rw [← hj'] at hfin
  have e : -((p : ℤ) ^ j * (-1 - 2 * (j : ℤ))) = (((2 * j + 1) * p ^ j : ℕ) : ℤ) := by
    push_cast; ring
  rw [e, hEquivFinEq] at hfin
  exact hfin
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open APF.PPM.WCP
open Finset
/-- 改写后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqInl {α : Type} [Fintype α] (w : α → ℕ) (f : α →₀ ℕ) :
    Finsupp.weight w f = ∑ a, f a * w a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [smul_eq_mul]
/-- 用反证法证明domDeg为零。 -/
private lemma valueEqZero_696 {p m N : ℕ} (I : ProjH fun _ : Fin N × Fin N => m + 1)
    (hsupp : ∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) {i k : Fin N} (hki : k < i) :
    domDeg p I (i, k) = 0 := by
  unfold domDeg
  rw [finsuppEqInl]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h
  · have hvAux : I v = 0 := by
      by_contra hNeA
      have := hsupp v (Finsupp.mem_support_iff.2 hNeA)
      rw [h] at this
      exact absurd this (not_le.2 hki)
    simp [hvAux]
  · simp
/-- 用外延性验证domDeg的上界。 -/
private lemma succPosBound {p m N : ℕ} (I : ProjH fun _ : Fin N × Fin N => m + 1) (i : Fin N) :
    domDeg p I (i, i) ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩ +
      Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I := by
  set v₀ : inrE (fun _ : Fin N × Fin N => m + 1) := ⟨((i, i), 0), Nat.succ_pos m⟩
  have hv₀ : ∑ v, (if v = v₀ then I v else 0) = I v₀ := by simp
  unfold domDeg
  rw [finsuppEqInl, finsuppEqInl, ← hv₀, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with h he
  · subst he
    simp [v₀]
  · have hl : v.1.2 ≠ 0 := by
      intro h0
      exact he (Subtype.ext (Prod.ext h h0))
    have : p ^ v.1.2 ≤ v.1.2 * p ^ v.1.2 :=
      Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hl)
    simpa using Nat.mul_le_mul_left (I v) this
  · simp
  · simp
/-- 逐步推得基数的上界。 -/
private lemma univLeSub_2 (N j : ℕ) :
    (univ.filter fun r : Fin N => j ≤ r.val).card ≤ N - j := by
  calc (univ.filter fun r : Fin N => j ≤ r.val).card
      = ((univ.filter fun r : Fin N => j ≤ r.val).map Fin.valEmbedding).card :=
        (card_map _).symm
    _ ≤ (Finset.Ico j N).card := by
        refine card_le_card fun x hx => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨ha, a.isLt⟩
    _ = N - j := Nat.card_Ico _ _
/-- 用外延性验证和式的上界。 -/
private lemma pLeAdd {N j : ℕ} (t : Fin N → Fin N → ℕ) (P y' : ℕ)
    (ht : ∀ r k, k < r → t r k = 0) (mulLeAdd : ∀ r, ∑ k, t r k ≤ P)
    (hcol : ∀ k, ∑ r, t r k ≤ P)
    (coeff52 : (N - j) * P ≤ ∑ r : Fin N with j ≤ r.val, ∑ k, t r k + y')
    (i : Fin N) (hi : j ≤ i.val) : P ≤ t i i + y' := by
  set S := univ.filter fun r : Fin N => j ≤ r.val with hSdef
  set SmIndepH := univ.filter fun r : Fin N => i < r with univFilter_74
  set idealMvP2 := S.filter fun r => r < i with filterAux_58
  have hiS : i ∈ S := by simp [S, hi]
  have hTrueAnd : i ∉ SmIndepH := by simp [SmIndepH]
  have hUnivEqMul : S.erase i = idealMvP2 ∪ SmIndepH := by
    ext r
    simp only [S, idealMvP2, SmIndepH, mem_erase, mem_filter, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨hNeA, hr⟩
      rcases lt_or_gt_of_ne hNeA with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr h
    · rintro (⟨hr, h⟩ | h)
      · exact ⟨ne_of_lt h, hr⟩
      · exact ⟨ne_of_gt h, le_trans hi (le_of_lt (Fin.lt_def.1 h))⟩
  have hdisj : Disjoint idealMvP2 SmIndepH := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    simp only [idealMvP2, SmIndepH, mem_filter, mem_univ, true_and] at hr hr'
    exact absurd (lt_trans hr.2 hr') (lt_irrefl r)
  have hSumEq_26 : ∑ k, t i k = t i i + ∑ k ∈ SmIndepH, t i k := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · simp only [SmIndepH, mem_filter, mem_univ, true_and] at hk
      exact mem_erase.2 ⟨ne_of_gt hk, mem_univ k⟩
    · simp only [SmIndepH, mem_filter, mem_univ, true_and, not_lt] at hk'
      exact ht i k (lt_of_le_of_ne hk' (ne_of_mem_erase hk))
  have hSumEq_24 : ∀ r ∈ SmIndepH, ∑ k, t r k = ∑ k ∈ SmIndepH, t r k := by
    intro r hr
    simp only [SmIndepH, mem_filter, mem_univ, true_and] at hr
    refine (Finset.sum_subset (subset_univ _) fun k _ hk => ?_).symm
    simp only [SmIndepH, mem_filter, mem_univ, true_and, not_lt] at hk
    exact ht r k (lt_of_le_of_lt hk hr)
  have hcols : ∑ k ∈ SmIndepH, t i k + ∑ r ∈ SmIndepH, ∑ k, t r k ≤ SmIndepH.card * P := by
    rw [sum_congr rfl hSumEq_24]
    calc ∑ k ∈ SmIndepH, t i k + ∑ r ∈ SmIndepH, ∑ k ∈ SmIndepH, t r k
        = ∑ r ∈ insert i SmIndepH, ∑ k ∈ SmIndepH, t r k := by rw [sum_insert hTrueAnd]
      _ ≤ ∑ r, ∑ k ∈ SmIndepH, t r k :=
          sum_le_sum_of_subset (subset_univ _)
      _ = ∑ k ∈ SmIndepH, ∑ r, t r k := sum_comm
      _ ≤ ∑ _k ∈ SmIndepH, P := sum_le_sum fun k _ => hcol k
      _ = SmIndepH.card * P := by rw [sum_const, smul_eq_mul]
  have hlo : ∑ r ∈ idealMvP2, ∑ k, t r k ≤ idealMvP2.card * P := by
    calc ∑ r ∈ idealMvP2, ∑ k, t r k ≤ ∑ _r ∈ idealMvP2, P := sum_le_sum fun r _ => mulLeAdd r
      _ = idealMvP2.card * P := by rw [sum_const, smul_eq_mul]
  have hsplit : ∑ r ∈ S, ∑ k, t r k =
      ∑ k, t i k + (∑ r ∈ idealMvP2, ∑ k, t r k + ∑ r ∈ SmIndepH, ∑ k, t r k) := by
    rw [← add_sum_erase _ _ hiS, hUnivEqMul, sum_union hdisj]
  have hcard : idealMvP2.card + SmIndepH.card + 1 ≤ N - j := by
    have h1 := univLeSub_2 N j
    have h2 := card_erase_add_one hiS
    rw [hUnivEqMul, card_union_of_disjoint hdisj] at h2
    rw [← hSdef] at h1
    omega
  have hmul : (idealMvP2.card + SmIndepH.card + 1) * P ≤ (N - j) * P := Nat.mul_le_mul_right P hcard
  rw [hsplit, hSumEq_26] at coeff52
  nlinarith
/-- 由整数约束推出PrimeSupportCond_3。 -/
theorem hsuppKey : PrimeSupportCond_3 := by
  intro p _ m N j T y I hsupp hW mulLeAdd hcol coeff52 i hi
  have key : T * p ^ m ≤ domDeg p I (i, i) + y * p ^ m :=
    pLeAdd (fun r k => domDeg p I (r, k)) (T * p ^ m) (y * p ^ m)
    (fun r k h => valueEqZero_696 I hsupp h) mulLeAdd hcol (by rw [← mul_assoc]; exact coeff52) i hi
  have hd := succPosBound (p := p) I i
  rw [Nat.sub_mul, Nat.sub_mul, one_mul, mul_assoc]
  omega
end Arithmetic.FixedDegree
end
namespace Arithmetic.FixedDegree
/-- 由sumNeClosedBall推出PrimeCharPCond_34。 -/
theorem diagonalMonom (diagonal : PrimeSupportCond_3) (quotient : PrimeCharPCond_55)
    (monomial : ArithFixedDegreeCond_7) (sumNeClosedBall : ArithFixedDegreeCond_12) : PrimeCharPCond_34 :=
  sumNeClosedBall diagonal (monomial quotient)
/-- 由diagonalMonom推出PrimeCharPCond_34。 -/
theorem diagonalMonomHsuppKey : PrimeCharPCond_34 :=
  diagonalMonom hsuppKey charPCharPOfInjectiveAlgebraMap_3 hmonoElim hbelowSupport
end Arithmetic.FixedDegree
end

/- P.M91705 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
open Arithmetic.V.UniformlyEncardCond (submodAux_17 OfEquivEquivCond)
open Fintype (card)
namespace ArithFixedDegreeCond
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 取elimInr7为⟨(l, v.1.2), v.2⟩。 -/
def elimInr7 {ι : Type} (l : ι) (v : inrE fun _ : Fin 1 => m + 1) : inrE fun _ : ι => m + 1 :=
  ⟨(l, v.1.2), v.2⟩
/-- 用外延性验证Function.Injective。 -/
lemma injectiveInProof_43P59 {ι : Type} (l : ι) : Function.Injective (elimInr7 (m := m) l) := by
  intro v w h
  have h' := congrArg (fun z => z.1.2) h
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim _ _) h'
/-- 由Finsupp.comapDomain构造mulEq_44。 -/
def mulEq_44 {ι : Type} (l : ι) (b : ProjH fun _ : ι => m + 1) : ProjH fun _ : Fin 1 => m + 1 :=
  Finsupp.comapDomain (elimInr7 l) b (injectiveInProof_43P59 l).injOn
/-- 逐点定义filterAux_20。 -/
def filterAux_20 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjH fun _ : ι => m + 1) :
    ProjH fun _ : ι => m + 1 :=
  b.filter fun v => v.1.1 ≠ l
/-- 按条件分段定义mapDomainAux_2。 -/
def mapDomainAux_2 {ι : Type} [DecidableEq ι] (l : ι) (v : inrE fun _ : ι => m + 1) : ℕ :=
  if v.1.1 = l then 0 else p ^ v.1.2
/-- 以求和定义supportFilter_3。 -/
def supportFilter_3 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : ProjH fun _ : ι => m + 1)
    (Q : MatCoeffCarrier K (m + 1) ι) : MatCoeffCarrier K (m + 1) (Fin 1) :=
  ∑ b ∈ Q.support.filter (fun b => filterAux_20 l b = α), monomial (mulEq_44 l b) (Q.coeff b)
/-- 分情形证明和式恒等式。 -/
lemma finsuppEqB {ι : Type} [DecidableEq ι] (l : ι)
    (b : ProjH fun _ : ι => m + 1) : Finsupp.mapDomain (elimInr7 l) (mulEq_44 l b) + filterAux_20 l b = b := by
  ext v
  rw [Finsupp.add_apply]
  by_cases hvAux : v.1.1 = l
  · rw [filterAux_20, Finsupp.filter_apply]
    simp only [ne_eq, hvAux, not_true_eq_false, ↓reduceIte, add_zero]
    let w : inrE fun _ : Fin 1 => m + 1 := ⟨((0 : Fin 1), v.1.2), v.2⟩
    have hw : elimInr7 l w = v := Subtype.ext (Prod.ext hvAux.symm rfl)
    rw [← hw, Finsupp.mapDomain_apply_of_injective (injectiveInProof_43P59 l), mulEq_44,
        Finsupp.comapDomain_apply]
  · rw [filterAux_20, Finsupp.filter_apply]
    simp only [ne_eq, hvAux, not_false_eq_true, ↓reduceIte]
    rw [Finsupp.mapDomain_of_notMem_range, zero_add]
    rintro ⟨w, rfl⟩
    exact hvAux rfl
omit [Fact p.Prime] in
/-- 由domDeg推出和式恒等式。 -/
lemma add15 {ι : Type} [DecidableEq ι] (a b : ProjH fun _ : ι => m + 1) (i : ι) :
    domDeg p (a + b) i = domDeg p a i + domDeg p b i := by
  unfold domDeg
  exact map_add _ a b
omit [Fact p.Prime] in
/-- 用归纳法证明domDeg恒等式。 -/
lemma finsuppEq_71 {ι : Type} [DecidableEq ι] (l : ι)
    (I : ProjH fun _ : Fin 1 => m + 1) (i : ι) :
    domDeg p (Finsupp.mapDomain (elimInr7 l) I) i = if i = l then domDeg p I 0 else 0 := by
  unfold domDeg
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
    split_ifs <;> simp
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index]
    · by_cases h : i = l
      · subst h
        simp [elimInr7, Subsingleton.elim v.1.1 0]
      · simp [elimInr7, h, Ne.symm h]
    · simp
    · simp
omit [Fact p.Prime] in
/-- 改写后证明domDeg为零。 -/
lemma filterEqZero_4 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjH fun _ : ι => m + 1) :
    domDeg p (filterAux_20 l b) l = 0 := by
  unfold domDeg
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hvAux => ?_
  rw [filterAux_20, Finsupp.support_filter, Finset.mem_filter] at hvAux
  simp [hvAux.2]
omit [Fact p.Prime] in
/-- 化简后证明domDeg恒等式。 -/
lemma filterEq_21 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjH fun _ : ι => m + 1)
    {i : ι} (hi : i ≠ l) : domDeg p (filterAux_20 l b) i = domDeg p b i := by
  have h := congrArg (fun a => domDeg p a i) (finsuppEqB l b)
  simp only [add15, finsuppEq_71, hi, ↓reduceIte, zero_add] at h
  exact h
/-- 改写后证明Finsupp.weight为零。 -/
lemma finsuppEqZero_5 {σ : Type} (w : σ → ℕ) (f : σ →₀ ℕ)
    (h : ∀ v ∈ f.support, w v = 0) : Finsupp.weight w f = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hvAux => by rw [h v hvAux, smul_zero]
omit [Fact p.Prime] in
/-- 由domDeg推出domDeg为零。 -/
lemma valEqZero268 {ι : Type} [DecidableEq ι] (a : ProjH fun _ : ι => m + 1) (i : ι)
    (h : ∀ v ∈ a.support, v.1.1 ≠ i) : domDeg p a i = 0 := by
  unfold domDeg
  exact finsuppEqZero_5 _ _ fun v hvAux => if_neg (h v hvAux)
/-- 用外延性验证两项为零。 -/
lemma aEqZero_19 {ι : Type} [DecidableEq ι] (a : ProjH fun _ : ι => m + 1)
    (h : ∀ i, domDeg p a i = 0) : a = 0 := by
  ext v
  have h1 := PrimeCharPCond_7.xBound (p := p) a v
  rw [h] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'
/-- 改写后证明domDeg恒等式。 -/
lemma addEq_463 {K ι : Type} [Field K] [DecidableEq ι]
    {q r a : ProjH fun _ : ι => m + 1} {c : K} (ha : a ∈ (D p K q (monomial r c)).support) :
    domDeg p r = domDeg p a + domDeg p q := by
  obtain ⟨b, hb, h⟩ := add12 ha
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)] at h
  exact h
/-- 由整数约束推出两项为零。 -/
lemma valueEqZero_457 {K ι : Type} [Field K] [DecidableEq ι]
    {q r : ProjH fun _ : ι => m + 1} {c : K} (hD : D p K q (monomial r c) ≠ 0) {i : ι}
    (hr : domDeg p r i = 0) (v : inrE fun _ : ι => m + 1) (hvAux : v.1.1 = i) : q v = 0 := by
  obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  have h := congrFun (addEq_463 ha) i
  simp only [Pi.add_apply] at h
  have hq : domDeg p q v.1.1 = 0 := by rw [hvAux]; omega
  have h1 := PrimeCharPCond_7.xBound (p := p) q v
  rw [hq] at h1
  have hp : 0 < p ^ v.1.2 := pow_pos (Nat.Prime.pos Fact.out) _
  exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp h1)).resolve_right hp.ne'
/-- 由定义得domDeg为零。 -/
lemma finsuppEqZero_6 {ι : Type} [DecidableEq ι] (l : ι)
    (r : ProjH fun _ : Fin 1 => m + 1) {i : ι} (hi : i ≠ l) :
    domDeg p (Finsupp.mapDomain (elimInr7 l) r) i = 0 := by
  refine valEqZero268 _ _ fun v hvAux => ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hvAux)
  exact fun h => hi (h ▸ rfl)
/-- 改写后证明domDeg为零。 -/
lemma filterEqZero_6 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjH fun _ : ι => m + 1) :
    domDeg p (filterAux_20 l b) l = 0 := by
  refine valEqZero268 _ _ fun v hvAux => ?_
  unfold filterAux_20 at hvAux
  rw [Finsupp.support_filter, Finset.mem_filter] at hvAux
  exact hvAux.2
/-- 改写后证明domDeg恒等式。 -/
lemma filterEq_37 {ι : Type} [DecidableEq ι] (l : ι) (b : ProjH fun _ : ι => m + 1) {i : ι}
    (hi : i ≠ l) : domDeg p (filterAux_20 l b) i = domDeg p b i := by
  have e := Finsupp.filter_add_filter_not b fun v : inrE (fun _ : ι => m + 1) => v.1.1 ≠ l
  have h0 : domDeg p (b.filter fun v => ¬ v.1.1 ≠ l) i = 0 := by
    refine valEqZero268 _ _ fun v hvAux => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hvAux
    intro h
    exact hvAux.2 (h ▸ hi)
  conv_rhs => rw [← e]
  unfold domDeg at h0 ⊢
  rw [map_add, h0, add_zero]
  rfl
omit [Fact p.Prime] in
/-- 分情形证明Finsupp.weight恒等式。 -/
lemma finsuppWeight_24 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (f : ProjH fun _ : ι => m + 1) :
    Finsupp.weight (mapDomainAux_2 (p := p) l) f = ∑ i ∈ Finset.univ.erase l, domDeg p f i := by
  rw [PrimeCharPCond_7.sumEqFinsupp_2]
  refine congrArg (fun w => Finsupp.weight w f) (funext fun v => ?_)
  by_cases h : v.1.1 = l <;> simp [mapDomainAux_2, h]
/-- 用反证法证明monomial恒等式。 -/
lemma finsuppWeight_21 {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (l : ι)
    (α b : ProjH fun _ : ι => m + 1)
    (hα : Finsupp.weight (mapDomainAux_2 (p := p) l) b ≤ Finsupp.weight (mapDomainAux_2 (p := p) l) α)
    (hElimInrGtAdd : ∀ v : inrE (fun _ : ι => m + 1), v.1.1 = l → α v = 0) :
    D p K α (monomial (filterAux_20 l b) (1 : K)) = C (if filterAux_20 l b = α then 1 else 0) := by
  have hFinsuppEq_6 : domDeg p α l = 0 := valEqZero268 _ _ fun v hvAux h => (Finsupp.mem_support_iff.mp hvAux) (hElimInrGtAdd v h)
  have hzeroA : ∀ a ∈ (D p K α (monomial (filterAux_20 l b) (1 : K))).support, a = 0 := by
    intro a ha
    have h := addEq_463 ha
    have hl : domDeg p a l = 0 := by
      have := congrFun h l
      simp only [Pi.add_apply, filterEqZero_6] at this
      omega
    have hsum : ∑ i ∈ Finset.univ.erase l, domDeg p (filterAux_20 l b) i =
        ∑ i ∈ Finset.univ.erase l, domDeg p a i + ∑ i ∈ Finset.univ.erase l, domDeg p α i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => congrFun h i
    have hb : ∑ i ∈ Finset.univ.erase l, domDeg p (filterAux_20 l b) i = ∑ i ∈ Finset.univ.erase l, domDeg p b i :=
      Finset.sum_congr rfl fun i hi => filterEq_37 l b (Finset.ne_of_mem_erase hi)
    rw [finsuppWeight_24, finsuppWeight_24] at hα
    have h0 : ∑ i ∈ Finset.univ.erase l, domDeg p a i = 0 := by omega
    refine aEqZero_19 (p := p) a fun i => ?_
    by_cases hi : i = l
    · rw [hi]; exact hl
    · exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  ext n
  rw [coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, ← constantCoeff_eq, constEqCoeff, coeff_monomial]
  · rw [if_neg (Ne.symm hn)]
    by_contra hNeA
    exact hn (hzeroA n (mem_support_iff.mpr hNeA))
/-- 逐点验证shift恒等式。 -/
lemma shiftEqRename {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : Pt p ι S) (g : MatCoeffCarrier K (m + 1) (Fin 1)) :
    shift p m x (rename (elimInr7 l) g) = rename (elimInr7 l) (shift p m (fun _ => x l) g) := by
  unfold shift ev
  rw [aeval_rename]
  have h := MvPolynomial.comp_aeval (R := K)
    (fun v : inrE (fun _ : Fin 1 => m + 1) =>
      (((Pt.map (C : S →+* psIdl S fun _ : Fin 1 => m + 1) (fun _ : Fin 1 => x l) +
        aevalId p (fun _ : Fin 1 => m + 1) S : Pt p (Fin 1) (psIdl S fun _ : Fin 1 => m + 1)) v.1.1).coeff
          v.1.2))
    ((rename (elimInr7 (m := m) l) : psIdl S (fun _ : Fin 1 => m + 1) →ₐ[S] psIdl S fun _ : ι =>
        m + 1).restrictScalars K)
  have h2 := congrArg (fun φ => φ g) h
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2
  rw [h2]
  refine congrArg (fun f => aeval f g) (funext fun v => ?_)
  change (WittVector.map (C : S →+* psIdl S fun _ : ι => m + 1) (x l) +
      aevalId p (fun _ : ι => m + 1) S l).coeff v.1.2 =
    rename (elimInr7 l) ((WittVector.map (C : S →+* psIdl S fun _ : Fin 1 => m + 1) (x l) +
      aevalId p (fun _ : Fin 1 => m + 1) S v.1.1).coeff v.1.2)
  have hw := WittVector.map_coeff (p := p)
    ((rename (elimInr7 (m := m) l) : psIdl S (fun _ : Fin 1 => m + 1) →ₐ[S] psIdl S fun _ : ι => m + 1) :
      psIdl S (fun _ : Fin 1 => m + 1) →+* psIdl S fun _ : ι => m + 1)
    (WittVector.map (C : S →+* psIdl S fun _ : Fin 1 => m + 1) (x l) +
      aevalId p (fun _ : Fin 1 => m + 1) S v.1.1) v.1.2
  simp only [RingHom.coe_coe] at hw
  rw [← hw, map_add]
  congr 2
  · refine WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  · refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff, aevalId, WittVector.coeff_mk]
    split_ifs with hn
    · simp only [RingHom.coe_coe]
      erw [rename_X]
      rfl
    · simp
/-- 改写后证明ev恒等式。 -/
lemma finsuppEq_76 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (l : ι)
    (x : Pt p ι S) (g : MatCoeffCarrier K (m + 1) (Fin 1)) (I : ProjH fun _ : Fin 1 => m + 1) :
    ev K _ x (D p K (Finsupp.mapDomain (elimInr7 l) I) (rename (elimInr7 l) g)) =
      ev K _ (fun _ => x l) (D p K I g) := by
  rw [← PrimeCharPCond_7.mvPolyEqCoeff_2, ← PrimeCharPCond_7.mvPolyEqCoeff_2, shiftEqRename,
    coeff_rename_mapDomain _ (injectiveInProof_43P59 l)]
/-- 用反证法证明和式恒等式。 -/
lemma finsuppWeight_22 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : Pt p ι S) (α b : ProjH fun _ : ι => m + 1)
    (hα : Finsupp.weight (mapDomainAux_2 (p := p) l) b ≤ Finsupp.weight (mapDomainAux_2 (p := p) l) α)
    (hElimInrGtAdd : ∀ v : inrE (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : ProjH fun _ : Fin 1 => m + 1) (c : K) :
    ev K _ x (D p K (Finsupp.mapDomain (elimInr7 l) I + α) (monomial b c)) =
      if filterAux_20 l b = α then ev K _ (fun _ => x l) (D p K I (monomial (mulEq_44 l b) c)) else 0 := by
  have hb : monomial b c =
      monomial (Finsupp.mapDomain (elimInr7 l) (mulEq_44 l b)) c * monomial (filterAux_20 l b) (1 : K) := by
    rw [monomial_mul_monomial, mul_one, finsuppEqB]
  have hq : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (elimInr7 l) I + α),
      q ≠ (Finsupp.mapDomain (elimInr7 l) I, α) →
        D p K q.1 (monomial (Finsupp.mapDomain (elimInr7 l) (mulEq_44 l b)) c) *
          D p K q.2 (monomial (filterAux_20 l b) (1 : K)) = 0 := by
    intro q hq hNeA
    by_contra h0
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    apply hNeA
    refine Prod.ext (Finsupp.ext fun v => ?_) (Finsupp.ext fun v => ?_) <;>
    · have e := DFunLike.congr_fun hsum v
      simp only [Finsupp.coe_add, Pi.add_apply] at e
      by_cases hvAux : v.1.1 = l
      · have h3 := valueEqZero_457 h2 (filterEqZero_6 l b) v hvAux
        have h4 := hElimInrGtAdd v hvAux
        simp only
        omega
      · have h3 := valueEqZero_457 h1 (finsuppEqZero_6 l (mulEq_44 l b) (Ne.symm
          (Ne.symm hvAux))) v rfl
        have h4 : Finsupp.mapDomain (elimInr7 l) I v = 0 := by
          refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨w, hw⟩ => hvAux ?_
          rw [← hw]; rfl
        simp only
        omega
  have hmem : (Finsupp.mapDomain (elimInr7 l) I, α) ∈
      Finset.HasAntidiagonal.antidiagonal (Finsupp.mapDomain (elimInr7 l) I + α) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have hr : monomial (Finsupp.mapDomain (elimInr7 l) (mulEq_44 l b)) c =
      rename (elimInr7 l) (monomial (mulEq_44 l b) c) := (rename_monomial _ _ _).symm
  rw [hb, mulEqHasAntidiagonal, Finset.sum_eq_single (Finsupp.mapDomain (elimInr7 l) I, α) hq
      (fun h => absurd hmem h)]
  rw [finsuppWeight_21 l α b hα hElimInrGtAdd, map_mul, hr, finsuppEq_76]
  split_ifs <;> simp only [C_1, C_0, map_one, map_zero, mul_one, mul_zero]
/-- 改写后证明ev恒等式。 -/
lemma finsuppWeight_7 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
    [DecidableEq ι] (l : ι) (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) (α : ProjH fun _ : ι => m + 1)
    (hα : ∀ b ∈ Q.support, Finsupp.weight (mapDomainAux_2 (p := p) l) b ≤
      Finsupp.weight (mapDomainAux_2 (p := p) l) α)
          (hElimInrGtAdd : ∀ v : inrE (fun _ : ι => m + 1), v.1.1 = l → α v = 0)
    (I : ProjH fun _ : Fin 1 => m + 1) :
    ev K _ (fun _ => x l) (D p K I (supportFilter_3 l α Q)) =
      ev K _ x (D p K (Finsupp.mapDomain (elimInr7 l) I + α) Q) := by
  conv_rhs => rw [Q.as_sum]
  rw [supportFilter_3, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun b hb => (finsuppWeight_22 l x α b (hα b hb) hElimInrGtAdd I _).symm
/-- 改写后证明supportFilter_3非零。 -/
lemma supportFilterNeZero {K ι : Type} [Field K] [DecidableEq ι] (l : ι)
    (Q : MatCoeffCarrier K (m + 1) ι) {b : ProjH fun _ : ι => m + 1} (hb : b ∈ Q.support) :
    supportFilter_3 l (filterAux_20 l b) Q ≠ 0 := by
  intro h
  have hc := congrArg (fun P : MatCoeffCarrier K (m + 1) (Fin 1) => P.coeff (mulEq_44 l b)) h
  simp only [supportFilter_3, coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single b] at hc
  · simp only [coeff_monomial, ↓reduceIte] at hc
    exact (mem_support_iff.mp hb) hc
  · intro b' hb' hNeA
    rw [coeff_monomial, ite_eq_right_iff]
    intro hr
    refine absurd ?_ hNeA
    rw [Finset.mem_filter] at hb'
    rw [← finsuppEqB l b', ← finsuppEqB l b, hr, hb'.2]
  · intro hbnImpl
    exact absurd (Finset.mem_filter.mpr ⟨hb, rfl⟩ :
      b ∈ Q.support.filter (fun b' => filterAux_20 l b' = filterAux_20 l b)) hbnImpl
omit [Fact p.Prime] in
/-- 由整数约束推出domDeg的上界。 -/
lemma powBoundAux_340 {K ι : Type} [Field K] [DecidableEq ι] (l : ι) (α : ProjH fun _ : ι => m + 1)
    (Q : MatCoeffCarrier K (m + 1) ι) {d : ℕ} (hd : ∀ a ∈ Q.support, ∀ i, domDeg p a i ≤ d * p ^ m) :
    ∀ a ∈ (supportFilter_3 l α Q).support, domDeg p a 0 ≤ d * p ^ m := by
  classical
  intro a ha
  rw [supportFilter_3] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  have hab' := support_monomial_subset hab
  rw [Finset.mem_singleton] at hab'
  subst hab'
  have hBMemRoots := (Finset.mem_filter.mp hb).1
  have h := congrArg (fun a => domDeg p a l) (finsuppEqB l b)
  simp only [add15, finsuppEq_71, ↓reduceIte] at h
  have := hd b hBMemRoots l
  omega
/-- 由线性关系推出和式的上界。 -/
lemma finsuppMapDomain_3 {ι : Type} [Fintype ι] [DecidableEq ι] (l : ι)
    (I : ProjH fun _ : Fin 1 => m + 1) (b : ProjH fun _ : ι => m + 1) {d : ℕ}
    (hb : ∀ i, domDeg p b i ≤ d * p ^ m) :
    idlEqP p (1 : ι → ℝ) (Finsupp.mapDomain (elimInr7 l) I + filterAux_20 l b) ≤
      idlEqP p (1 : Fin 1 → ℝ) I + ((card ι - 1) * d : ℕ) := by
  classical
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)) m
  rw [Arithmetic.V.SubIffFam.PrimeCharPCond_7.depE, Arithmetic.V.SubIffFam.PrimeCharPCond_7.depE, Fin.sum_univ_one]
  have hl : l ∈ Finset.univ := Finset.mem_univ l
  have hsum : ∑ i, domDeg p (Finsupp.mapDomain (elimInr7 l) I + filterAux_20 l b) i =
      domDeg p I 0 + ∑ i ∈ Finset.univ.erase l, domDeg p b i := by
    rw [← Finset.add_sum_erase _ _ hl, add15, finsuppEq_71, filterEqZero_4]
    simp only [↓reduceIte, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.ne_of_mem_erase hi
    rw [add15, finsuppEq_71, filterEq_21 l b hi']
    simp only [hi', ↓reduceIte, zero_add]
  have hle : ∑ i ∈ Finset.univ.erase l, domDeg p b i ≤ (card ι - 1) * d * p ^ m := by
    calc ∑ i ∈ Finset.univ.erase l, domDeg p b i ≤ ∑ _i ∈ Finset.univ.erase l, d * p ^ m :=
          Finset.sum_le_sum fun i _ => hb i
      _ = (card ι - 1) * d * p ^ m := by
          rw [Finset.sum_const, Finset.card_erase_of_mem hl, Finset.card_univ, smul_eq_mul,
            mul_assoc]
  rw [hsum, Nat.cast_add, add_div]
  have h2 : ((∑ i ∈ Finset.univ.erase l, domDeg p b i : ℕ) : ℝ) / (p : ℝ) ^ m ≤
      (((card ι - 1) * d : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp]
    exact_mod_cast hle
  linarith
end ArithFixedDegreeCond
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial APF.PPM.WCP
namespace PrimeSupportCond_2
/-- 改写后证明和式恒等式。 -/
theorem sumEqSupport {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (b : ProjH dep) :
    ∑ l, domDeg p b l = ∑ v ∈ b.support, b v * p ^ v.1.2 := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp
/-- 改写后证明idlEqP恒等式。 -/
theorem finsupp4 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ProjH fun _ : ι => m + 1) : idlEqP p 1 b = ((∑ l, domDeg p b l : ℕ) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [sumEqSupport]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp, mul_div_assoc]
end PrimeSupportCond_2
/-- 改写后证明PrimeSupportCond_2。 -/
theorem memRestrictSupportIffPowPos : PrimeSupportCond_2 := by
  intro p _ m K ι _ _ _ P d h
  rw [smDep, mem_restrictSupport_iff]
  intro b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  show idlEqP p 1 b ≤ d
  rw [PrimeSupportCond_2.finsupp4, div_le_iff₀ hp]
  exact_mod_cast h b hb
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open APF.PPM.WCP
namespace PrimeCond_14
/-- 改写后证明和式恒等式。 -/
private theorem sumEqFinsupp_2 {p : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (b : ProjH dep) :
    ∑ l, domDeg p b l = Finsupp.weight (fun v : inrE dep => p ^ v.1.2) b := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp
end PrimeCond_14
open PrimeCond_14 in
/-- 清分母后证明PrimeCond_14。 -/
theorem primeCond_6 : PrimeCond_14 := by
  intro p hp m ι _ _ I
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [sumEqFinsupp_2]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
      one_mul]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp
end Arithmetic.FixedDegree
end
noncomputable section
namespace Arithmetic.FixedDegree
open APF.PPM.WCP Arithmetic.V Arithmetic.V.SubIffFam
/-- 由k'推出PrimeCond_17。 -/
theorem primeCond_3 : PrimeCond_17 := by
  intro p _ m K ι _ _ Q D k k' e ε N hk hQ
  obtain ⟨R, hR, hform⟩ := hQ
  refine ⟨R, depIffSupp.2 fun a ha => (depIffSupp.1 hR a ha).trans (by exact_mod_cast hk), hform⟩
end Arithmetic.FixedDegree
end
end

/- P.M14948 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
noncomputable section
namespace Arithmetic.FixedDegree.CardCondLenCondCond.primeAlgNumbers
open NumberField Arithmetic.V Arithmetic.RelativeForm Arithmetic.FixedDegree Real
section Sign
variable {F : Type} [Field F]
/-- 由整数约束推出两项条件等条件同时成立。 -/
theorem oneBound_98 (w : AbsoluteValue F ℝ) {x u : F} (hx : x ≠ 0) (hu : u ≠ 0)
    (hu₁ : w u ≤ 1) {e : ℤ}
    {δ : ℕ} (hδ : δ ≤ 1) (h₁ : w (x * u ^ (-e)) ≤ 1) (h₂ : w (u ^ (e + δ) / x) ≤ 1) :
    (0 ≤ e → w x ≤ 1) ∧ (e < 0 → 1 ≤ w x) := by
  have ha : 0 < w u := w.pos hu
  have hxp : 0 < w x := w.pos hx
  rw [map_mul, map_zpow₀, zpow_neg] at h₁
  rw [map_div₀, map_zpow₀, div_le_one hxp] at h₂
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have hp : 0 < w u ^ e := zpow_pos ha e
    have : w x ≤ w u ^ e := by
      have := mul_le_mul_of_nonneg_right h₁ hp.le
      rwa [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one, one_mul] at this
    exact this.trans (zpow_le_one₀ ha hu₁ he)
  · exact (one_le_zpow_of_nonpos₀ ha hu₁ (by omega)).trans h₂
end Sign
section primeAlgNumbers
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明和式为零。 -/
theorem infinitePlaceEqZero_2 {x : F} (hx : x ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v x) + ∑ᶠ w : FinitePlace F, log (w x) = 0 := by
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite :=
      FinitePlace.hasFiniteMulSupport hx
  have hsub : Function.support (fun w : FinitePlace F => log (w x)) ⊆ hfin.toFinset :=
      fun w hw => by
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    exact fun h1 => hw (by simp [h1])
  have hsubImpl : Function.mulSupport (fun w : FinitePlace F => w x) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
  have h := congrArg log (prod_abs_eq_one hx)
  rw [finprod_eq_prod_of_mulSupport_subset _ hsubImpl] at h
  rw [log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (by simpa using hx))
    (Finset.prod_ne_zero_iff.2 fun w _ => by simpa using hx), log_prod fun v _ =>
        pow_ne_zero _ (by simpa using hx),
    log_prod fun w _ => by simpa using hx, log_one] at h
  rw [finsum_eq_sum_of_support_subset _ hsub]
  simpa [log_pow] using h
/-- 由hx推出Function.support。 -/
theorem supportAux_5 {x : F} (hx : x ≠ 0) (g : FinitePlace F → ℝ)
    (hg : ∀ w, w x = 1 → g w = 0) :
    (Function.support g).Finite :=
  (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h => hw (hg w h)
/-- 由线性关系推出幂恒等式。 -/
theorem logEq_76 {r : ℝ} (hr : 0 < r) (q : Prop) [Decidable q] (hq : (q → r ≤ 1) ∧ (¬ q → 1 ≤ r))
    (e t : ℕ) :
    log (r ^ (if q then e + t else e)) = e * log r - t * log⁺ r⁻¹ := by
  rw [posLog_apply, log_inv]
  split_ifs with h
  · have : log r ≤ 0 := log_nonpos hr.le (hq.1 h)
    rw [log_pow, max_eq_right (by linarith)]; push_cast; ring
  · have : 0 ≤ log r := log_nonneg (hq.2 h)
    rw [log_pow, max_eq_left (by linarith)]; ring
/-- 整理多项式得幂恒等式。 -/
theorem powEqHeight {φ : Type} {x : F} (hx : x ≠ 0) (p : φ → Prop) [DecidablePred p] (e t : ℕ)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ)
    (ha : ∀ v, (p (a v) → v x ≤ 1) ∧ (¬ p (a v) → 1 ≤ v x))
    (hb : ∀ w, (p (b w) → w x ≤ 1) ∧ (¬ p (b w) → 1 ≤ w x)) :
    infinitePlaceMult_2 (fun f => x ^ (if p f then e + t else e)) a b = t * Height.logHeight₁ x := by
  have h0 : ∀ {r : ℝ}, r = 1 → log r = 0 := fun h => by simp [h]
  have hinf : ∀ v : InfinitePlace F, log (v (x ^ (if p (a v) then e + t else e))) =
      e * log (v x) - t * log⁺ (v x⁻¹) := fun v => by
    rw [map_pow, map_inv₀]; exact logEq_76 (InfinitePlace.pos_iff.2 hx) _ (ha v) e t
  have hfin : ∀ w : FinitePlace F, log (w (x ^ (if p (b w) then e + t else e))) =
      e * log (w x) - t * log⁺ (w x⁻¹) := fun w => by
    rw [map_pow, map_inv₀]; exact logEq_76 (FinitePlace.pos_iff.2 hx) _ (hb w) e t
  have s1 := supportAux_5 hx (fun w => (e : ℝ) * log (w x)) fun w h => by simp [h]
  have s2 := supportAux_5 hx (fun w => (t : ℝ) * log⁺ (w x⁻¹)) fun w h => by simp [map_inv₀, h]
  have hpf := infinitePlaceEqZero_2 hx
  have hh := Height.logHeight₁_inv x
  rw [logHeight₁_eq] at hh
  unfold infinitePlaceMult_2
  simp only [hinf, hfin]
  rw [finsum_sub_distrib s1 s2, ← mul_finsum _ _, ← mul_finsum _ _]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← hh]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (e * log (v x)) = e * ∑ v : InfinitePlace F,
      (v.mult : ℝ) * log (v x) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (t * log⁺ (v x⁻¹)) = t * ∑ v : InfinitePlace F,
      (v.mult : ℝ) * log⁺ (v x⁻¹) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [e1, e2]
  linear_combination (-(e : ℝ)) * hpf
/-- 改写后证明MatrixVecMulCond_2。 -/
theorem keyMatrix_3 {s : ℕ} {x : Fin s ⊕ Fin 0 → F}
    {V : Matrix (Fin s) (Fin s ⊕ Fin 0) F} (hs : 0 < s)
    (hx : ∀ l, x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) {X : ℝ} (hX : 0 ≤ X) :
    MatrixVecMulCond_2 x V X := by
  have key : ∀ l, Matrix.vecMul (x ∘ Sum.inl) V l / x l = 1 := by
    rintro (j | k)
    · simp only [Matrix.vecMul, dotProduct, Function.comp, hV, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact div_self (hx _)
    · exact k.elim0
  refine ⟨x ∘ Sum.inl, fun h => hx (.inl ⟨0, hs⟩) (congrFun h ⟨0, hs⟩), fun w =>
      ⟨0, ?_, fun l => ?_⟩,
    fun w l => ?_⟩
  · simp
  · simp [key l]
  · rw [key l, map_one]
    exact one_le_exp_iff.mpr hX
end primeAlgNumbers
/-- 由多项式不等式推出幂的上界。 -/
theorem finsuppLeCard (K W n s : ℕ) (hn : n ≤ K) (hs : s ≤ n) (h1 : 1 ≤ n) (hW : (K + 1) ^ K ≤ W) :
    3 * 2 * (2 * W + 1) ^ n * n * n.factorial ^ (s + 1) ≤ (W + 2) ^ (4 * K) := by
  have hK : 1 ≤ K := h1.trans hn
  have hKW : K + 1 ≤ W := (Nat.le_self_pow (by omega) _).trans hW
  rcases Nat.lt_or_ge K 2 with hK2 | hK2
  · obtain rfl : n = 1 := by omega
    obtain rfl : K = 1 := by omega
    simp only [pow_one, Nat.factorial_one, one_pow, mul_one]
    nlinarith [Nat.mul_le_mul hKW hKW]
  have h6Aux : 6 * n ≤ (W + 2) ^ 2 := by nlinarith
  have h2 : 2 ^ n ≤ W + 2 :=
    calc 2 ^ n ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hn
      _ ≤ (K + 1) ^ K := Nat.pow_le_pow_left (by omega) _
      _ ≤ W + 2 := by omega
  have hf : n.factorial ≤ W + 2 :=
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (K + 1) ^ K := (Nat.pow_le_pow_left (by omega) n).trans
          (Nat.pow_le_pow_right (by omega) hn)
      _ ≤ W + 2 := by omega
  have hw : (2 * W + 1) ^ n ≤ 2 ^ n * (W + 2) ^ n := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) n
  have hfsImpl : n.factorial ^ (s + 1) ≤ (W + 2) ^ (n + 1) :=
    (Nat.pow_le_pow_left hf _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc 3 * 2 * (2 * W + 1) ^ n * n * n.factorial ^ (s + 1)
      = (6 * n) * (2 * W + 1) ^ n * n.factorial ^ (s + 1) := by ring
    _ ≤ (W + 2) ^ 2 * (2 ^ n * (W + 2) ^ n) * (W + 2) ^ (n + 1) := by gcongr
    _ ≤ (W + 2) ^ 2 * ((W + 2) * (W + 2) ^ n) * (W + 2) ^ (n + 1) := by gcongr
    _ = (W + 2) ^ (2 * n + 4) := by ring
    _ ≤ (W + 2) ^ (4 * K) := Nat.pow_le_pow_right (by omega) (by omega)
end Arithmetic.FixedDegree.CardCondLenCondCond.primeAlgNumbers
end
end
