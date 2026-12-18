import Conjectures.Goldbach.AlreadFieldsFixed.EffectiveLifting
import Conjectures.Goldbach.AlreadFieldsFixed.RelativeTangentConditions

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 用选定坐标表示切向量，并估计分子、分母和层数。 -/

/- P.M61438 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One Arithmetic.V.EffectiveForm.MvPolyBddDegreeCond
open Fintype (card)
open Arithmetic.Variants.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixCond_11
variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r} {c₀ : 𝓛.γ → F}
  {𝒩 : NameKind σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}
/-- 由ArHyperbolicCarrier构造MatrixCondCarrier。 -/
abbrev MatrixCondCarrier (𝓛 : IsAlgClosedCharZeroCond_2 σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)
/-- 由Sum.elim构造finrankEqLogHeight。 -/
def finrankEqLogHeight (𝓛 : IsAlgClosedCharZeroCond_2 σ r) {S : Type} (d : 𝓛.γ → S) (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    MatrixCondCarrier 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (evalEqUniv w) t)
open Classical in
/-- 按条件分段定义mvPolyAux_325。 -/
def mvPolyAux_325 (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (evalEqUniv 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0
/-- 由Sum.elim构造mvPolyAux_50。 -/
def mvPolyAux_50 (𝒩 : NameKind σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : MatrixCondCarrier 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (mvPolyAux_325 𝒩 nm) (X ∘ .inr))
/-- 由定义得evalEqUniv恒等式。 -/
theorem matrixCondEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S)
    (k : ArHyperbolicCarrier ι s s' r') :
    evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl
/-- 由mvPolyAux_325推出BddDegA。 -/
theorem boundedDegreeMvPoly_24 (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    BddDegA 1 (mvPolyAux_325 𝒩 nm k) := by
  unfold mvPolyAux_325
  cases evalEqUniv 𝒩.name k with
  | none => exact boundedDegreeMvPoly_3 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [boundedDegreeMvPoly _, boundedDegreeMvPoly_3 1]
/-- 改写后证明求值恒等式。 -/
theorem aevalEqName_2 (hn : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (mvPolyAux_325 𝒩 nm k) =
        evalEqUniv (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [matrixCondEq]
  unfold mvPolyAux_325
  cases hk : evalEqUniv 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]
/-- 逐点验证求值恒等式。 -/
theorem aevalEq_158 (hn : ∀ k φ, evalEqUniv 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (mvPolyAux_50 𝒩 nm) H) =
      aeval (finrankEqLogHeight 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [mvPolyAux_50, finrankEqLogHeight]
  · simp [mvPolyAux_50, finrankEqLogHeight, aevalEqName_2 hn]
  · simp [mvPolyAux_50, finrankEqLogHeight]
/-- 由多项式不等式推出乘积的上界。 -/
theorem addBound_62 (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ arithmeticVariants N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ arithmeticVariants N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ arithmeticVariants N g W D l' := by
  unfold arithmeticVariants arithmeticVariants_2
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega
variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}
/-- 由整数约束推出维数恒等式。 -/
theorem transfer (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ} (hP : BddDegA b P) (hQ : BddDegA b Q)
    (hb : 2 * (b + 1) ≤ arithmeticVariants (card σ + r) g W D l')
    (h0 : aeval (finrankEqLogHeight 𝓛 c₀ (arithmeticRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 c₀ (arithmeticRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (finrankEqLogHeight 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : BddDegA (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ boundedDegree_6 hP (boundedDegree_5 hQ)
  have hS := aevalLeSupportCoeff hB (mvPolyAux_50 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [boundedDegreeMvPoly _, boundedDegreeMvPoly_24 k, boundedDegreeMvPoly _]
  have := hI _ (boundedDegree (by rw [mul_one]; omega) hS) (by
    rw [aevalEq_158 h.named, h.names, map_sub, h0, sub_self])
  rw [aevalEq_158 h.named, map_sub] at this
  exact sub_eq_zero.mp this
/-- 逐点定义coordinates。 -/
def coordinates {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → MatrixCondCarrier 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))
omit [Fintype σ] [DecidableEq σ] in
/-- 逐点验证维数恒等式。 -/
theorem aevalEqDerivation_2 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (finrankEqLogHeight 𝓛 d w t) (rename (coordinates j) P) = derivationAux_2 d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)
/-- 化简后证明乘积恒等式。 -/
theorem evalE3 (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
        (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : BddDegA 2 (if a = b then 1 else 0 : MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using boundedDegreeMvPoly_4 (σ := MatrixCondCarrier 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num),
                 boundedDegreeMvPoly_3 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (boundedDegree_3 (boundedDegreeMvPoly _) (boundedDegreeMvPoly _)) hC (addBound_62 g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [finrankEqLogHeight, evalEqUniv, arithmeticRelativeForm, h.point.dual, hab, this]
      · simp [finrankEqLogHeight, evalEqUniv, arithmeticRelativeForm, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [finrankEqLogHeight, evalEqUniv] using h1
/-- 清分母后证明和式为零。 -/
theorem tangent (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : BddDegA g R) (col : κ → ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, derivationAux_2 c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, evalEqUniv (arithmeticRelativeForm 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, derivationAux_2 c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * evalEqUniv (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (finrankEqLogHeight 𝓛 d w t) (∑ l, rename (coordinates (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, derivationAux_2 d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * evalEqUniv w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aevalEqDerivation_2]
    rfl
  have hB := boundedDegreeMembership_2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    boundedDegree_3 (boundedDegreeRename (boundedDegreeMvPoly_5 hR (.inr l))
        (coordinates (s := s) (r' := r') (Ξ := Ξ) j))
      (boundedDegree_3 (boundedDegreeMvPoly (.inr (.inl (.inl (j l))) : MatrixCondCarrier 𝓛 s r' Ξ))
          (boundedDegreeMvPoly (.inr (.inl (col l)) : MatrixCondCarrier 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (boundedDegreeMvPoly_3 _) (addBound_62 g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1
/-- 用外延性验证IsUnit。 -/
theorem isUnitGtElim (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (hvAux : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (finrankEqLogHeight 𝓛 d w t) M.det = (Matrix.of fun i j =>
          Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (boundedDegree (by omega) (boundedDegreeMvPoly _))
        (boundedDegree (by omega) (boundedDegreeCard M fun _ _ => boundedDegreeMvPoly _))
    (addBound_62 g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact hvAux (nm p)
end MatrixCond_11
/-- 化简后证明MatrixCond_11。 -/
theorem evalEqTangent : MatrixCond_11 := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI hvAux
  refine ⟨fun a b => MatrixCond_11.evalE3 h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i hi => ?_,
    MatrixCond_11.isUnitGtElim h hI hvAux⟩
  · exact MatrixCond_11.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact MatrixCond_11.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.cAux a).1 i) fun _ => rfl
  · exact MatrixCond_11.tangent h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact MatrixCond_11.tangent h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.cAux a).2 i hi) fun _ => rfl
end Arithmetic.RelativeForm.BinGauss
end
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.Variants.PrAxioms.MatFld
variable {F : Type} [Field F]
/-- 改写后证明BddDegA。 -/
private theorem boundedDegreeMvPoly_13 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : BddDegA g P) : BddDegA g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2
/-- 用归纳法证明subst恒等式。 -/
private theorem renameEq_7 {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]
/-- 逐点验证subst恒等式。 -/
private theorem elimEq_35 {ι γ γ' : Type} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]
/-- 化简后证明求值恒等式。 -/
private theorem aevalEq_15 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = derivationAux_2 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = derivationAux_2 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · rintro (k | l) <;> simp [derivationAux_2]
  exact RingHom.congr_fun h P
/-- 由hk推出pderiv为零。 -/
private theorem pderivEqZero_4 {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk
/-- 用反证法证明该结论。 -/
theorem elimInl_2 : RelativeInequalityAtBddDegree := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (mvPolyAux_104 𝓛 γ' (.inl l)) =
      rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => renameEq_7 c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (mvPolyAux_104 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => elimEq_35 c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact boundedDegreeMvPoly_13 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact boundedDegreeMvPoly_13 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aevalEq_15]
      exact hA.zero i
  · intro v hvAux hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact hvAux _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderivEqZero_4] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have hdetAux := hA.hAevalNeZero
      rw [matrixDependent, AlgHom.map_det] at hdetAux
      by_contra hNeA
      refine hdetAux (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hNeA, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j
end Arithmetic.RelativeForm.BinGauss
end
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Fintype (card)
open Arithmetic.Variants.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixCondCond_4
/-- 改写后证明derivationAux_2恒等式。 -/
private theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl
/-- 逐点定义zMod8。 -/
private def zMod8 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)
/-- 逐点验证Sum.elim。 -/
private theorem elimSym (hB : MvPolyBddDegreeCond) (hIQ : NumDenCond) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (algMapA : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hXEq_9 : q ∘ co = x)
    (hsym : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f) ∧ derivationAux_2 (Sum.elim algMapA c') x (den f) ≠ 0 ∧
      derivationAux_2 (Sum.elim algMapA c') x (den f) * q (sym f) = derivationAux_2 (Sum.elim algMapA c') x (num f))
    (hunit : ∀ f, IsUnit (derivationAux_2 cS (v ∘ co) (den f)) ∧
      v (sym f) * derivationAux_2 cS (v ∘ co) (den f) = derivationAux_2 cS (v ∘ co) (num f))
    (cardAux_136 : ∀ h, BddDegA (2 * (m + 1) * (card Ψ * e + 1)) h → derivationAux_2 (Sum.elim algMapA c') x h = 0 →
      derivationAux_2 cS (v ∘ co) h = 0) :
    MvPolyBddDegreeCond_3 m (Sum.elim algMapA (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim algMapA c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← derivationEqAeval, ← derivationEqAeval]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← derivationEqAeval, ← derivationEqAeval, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← derivationEqAeval] at h0 ⊢
      exact cardAux_136 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim algMapA c') x) (q ∘ sym) ∘ zMod8 =
      Sum.elim algMapA (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hXEq_9 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ zMod8 =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : BddDegA m (rename (zMod8 (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this
/-- 由整数约束推出name.x恒等式。 -/
private theorem nameEq_2 (hB : MvPolyBddDegreeCond) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 σ r} {c₀ : 𝓛.γ → F} {𝒩 : NameKind σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (elimSym_2 : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hXEq_9 : q ∘ co = x)
    (cardAux_136 : MvPolyBddDegreeCond_3 (arithmeticVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := arithmeticVariants (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, arithmeticVariants]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → BddDegA a P →
      BddDegA b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), BddDegA 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg PrimeSubfieldCond.x elimSym_2.names) l
  have algebraMapAux_162 : q (co l) = x l := congrFun hXEq_9 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact algebraMapAux_162.trans hx.symm
    have := cardAux_136 _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := elimSym_2.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : BddDegA m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : BddDegA 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have haddAux : BddDegA 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF haddAux
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans algebraMapAux_162.symm)
    have := cardAux_136 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this
end MatrixCondCond_4
open MatrixCondCond_4 in
/-- 由hB推出MatrixCondCond_4。 -/
theorem numDen : MatrixCondCond_4 := by
  intro hB hIQ hE hC pderiv11 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' matrixMvPoly x V A ν q num den co sym hM
    hXEq_9 elimSym_2 hsym S _ c T Θ v hI hP hT hunit cardAux_136
  have hElimSymEq := elimSym hB hIQ (arithmeticVariants (card σ + r) g W D l') e c₀ c' x
      (c ∘ matrixMvPoly) q v co sym num den
    hXEq_9 hsym hunit cardAux_136
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (nameEq_2 hB elimSym_2 hXEq_9 hElimSymEq (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPoly ∘ Sum.inl) T v elimSym_2 hElimSymEq hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPoly ∘ Sum.inl) v elimSym_2 hElimSymEq hu,
    pderiv11 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ matrixMvPoly ∘ Sum.inl) v elimSym_2 hElimSymEq hu⟩
end Arithmetic.RelativeForm.BinGauss
end
end

/- P.M00463 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.V.MvPolyPolyRootClsData (evalEqZero_4)
open Fintype (card)
open Arithmetic.Variants.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace ArithVariantsCond_2
/-- 由h.1.trans推出BddDegA。 -/
private theorem boundedDegree {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : BddDegA g P)
    (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 化简后证明derivationAux_2恒等式。 -/
private theorem derivationEqAeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    derivationAux_2 c x P = aeval (Sum.elim c x) P := by
  simp [derivationAux_2, aeval_def, algebraMap_int_eq]
/-- 化简后证明求值恒等式。 -/
private theorem aevalEq_15 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = derivationAux_2 c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = derivationAux_2 c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · rintro (k | l) <;> simp [derivationAux_2]
  exact RingHom.congr_fun h P
/-- 用归纳法证明pderiv恒等式。 -/
private theorem pderivEqAeval_2 {γ ι : Type} (c : γ → F) (P : MvPolynomial (γ ⊕ ι) ℤ) (l : ι) :
    pderiv l (subst c P) = subst c (pderiv (Sum.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq =>
    simp only [subst] at hp hq ⊢
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv l (subst c (X i)) =
        subst c (pderiv (Sum.inr l) (X i : MvPolynomial (γ ⊕ ι) ℤ)) := by
      rcases i with k | m
      · simp [subst, pderiv_X]
      · by_cases h : m = l
        · subst h
          simp [subst, pderiv_X]
        · simp [subst, pderiv_X, h]
    simp only [subst] at hp hX ⊢
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX]
/-- 改写后证明Matrix.of非零。 -/
private theorem matrixNeZero_20 {σ γ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} (c : γ → F)
    (e : Fin s ↪ σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (y : σ → F)
    (h : AevalPderivCond (Finset.univ.map e) (fun i => subst c (R i)) y) :
    (Matrix.of fun i j => if i ∈ Finset.univ.map e then (if i = j then (1 : F) else 0)
      else derivationAux_2 c y (pderiv (.inr j) (R i))).det ≠ 0 := by
  intro h0
  obtain ⟨v, hvAux, hZAux⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  apply hvAux
  apply h.2 v
  · intro l hl
    have hl' : ∃ a, e a = l := by simpa using hl
    have := congrFun hZAux l
    simpa [Matrix.mulVec, dotProduct, hl'] using this
  · intro i hi
    have := congrFun hZAux i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hi, ite_false, Pi.zero_apply] at this
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
    rw [pderivEqAeval_2, aevalEq_15, mul_comm]
/-- 用外延性验证Matrix.of非零。 -/
private theorem matrixNeZero_15 {σ ι : Type} [Fintype σ] [DecidableEq σ] {s s' r' : ℕ} (ε : Fin s → σ)
    (x : σ ⊕ ι → F) (hx : ∀ l, x l ≠ 0) (V : Matrix σ (σ ⊕ ι) F) (A : Matrix (Fin s') (σ ⊕ ι) F)
    (ν : Matrix (Fin r') (σ ⊕ ι) F) (span : σ → Fin s' ⊕ Fin r')
    (h : (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i))
        (span j)).det ≠ 0) :
    (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm ε x V A ν).A (.inl i))
        ((arithmeticRelativeForm ε x V A ν).ν (.inl i))
      (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((arithmeticRelativeForm ε x V A ν).A (.inl i))
      ((arithmeticRelativeForm ε x V A ν).ν (.inl i))
      (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [arithmeticRelativeForm, div_eq_inv_mul]
  have hd := Matrix.det_mul_column (fun i => (x (.inl i))⁻¹)
    (Matrix.of fun i j => Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j))
  simp only [Matrix.of_apply] at hd
  rw [hM, hd]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hx _)) h
/-- 由定义得evalEqUniv恒等式。 -/
private theorem matrixCondEq {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : PrimeSubfieldCond ι s s' r' S)
    (k : ArHyperbolicCarrier ι s s' r') : evalEqUniv (z.map f) k = f (evalEqUniv z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl
/-- 逐点验证z.map恒等式。 -/
private theorem zEq_20 {ι S : Type} {s s' r' : ℕ} (f : S → S) (z : PrimeSubfieldCond ι s s' r' S)
    (hf : ∀ k, f (evalEqUniv z k) = evalEqUniv z k) : z.map f = z := by
  cases z
  simp only [PrimeSubfieldCond.map, PrimeSubfieldCond.mk.injEq]
  exact ⟨funext fun l => hf (.inl l), funext fun l => funext fun a => hf (.inr (.inl (l, a))),
    funext fun l => funext fun a => hf (.inr (.inr (.inl (l, a)))),
    funext fun l => funext fun a => hf (.inr (.inr (.inr (l, a))))⟩
section EtaleCoord
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoord σ s s' r)
omit [Fintype σ] [DecidableEq σ] in
/-- 化简后证明κ.radial恒等式。 -/
private theorem polyEq (i : ℕ) : κ.radial i = 0 ∨ κ.radial i = 1 := by
  unfold EtaleCoord.radial
  split_ifs <;> simp
omit [Fintype σ] in
/-- 化简后证明κ.evalE2非零。 -/
private theorem evalEqNeZero_5 [CharZero F] {W : ℕ} (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' F)
    (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular z W) (i : LeadCarrier (σ ⊕ Fin r) r' r) : (κ.evalE2 z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [EtaleCoord.evalE2, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]
/-- 化简后证明κ.mvP4不等。 -/
private theorem prodNeZero_2 {D W l' : ℕ} (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' F) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.Regular z W) : (κ.mvP4 z D W l').1 ≠ 0 ∧ (κ.mvP4 z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [EtaleCoord.mvP4, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]
omit [Fintype σ] in
/-- 由整数约束推出和式的上界。 -/
private theorem evalEqLeAdd {W : ℕ} {S : Type} [CommRing S] (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
    (hL : κ.ShiftCond W) (i : LeadCarrier (σ ⊕ Fin r) r' r) :
    (κ.evalE2 z i).2.2.1.natAbs + (κ.evalE2 z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
      simp only [EtaleCoord.evalE2, EtaleCoord.radial] <;>
    (try have := he l) <;> (try split_ifs) <;> (try simp) <;> omega
/-- 由多项式不等式推出和式的上界。 -/
private theorem mvPolyLeCard_3 {D W l' : ℕ} {S : Type} [CommRing S] (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
    (hL : κ.ShiftCond W) (hD : D ≤ W) :
    (κ.mvP4 z D W l').2.2.1.natAbs + (κ.mvP4 z D W l').2.2.2.natAbs ≤
        4 * (W + 1) * (D + l' + (card σ + r) + 2) := by
  have hS : ∑ l, (κ.e l).natAbs ≤ (card σ + r) * W := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun l => (κ.e l).natAbs) W fun l _ => hL.1 l
    simpa [Fintype.card_sum] using this
  have valuationWithZero_4 : κ.valuationEqOne_2 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
    unfold EtaleCoord.valuationEqOne_2
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have hDW : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.mvP4 z D W l').2.2.1.natAbs ≤ l' + κ.valuationEqOne_2 D W := by
    simp only [EtaleCoord.mvP4]
    rcases polyEq κ (s + r) with h | h <;> rcases polyEq κ s with h' | h' <;>
        simp [h, h'] <;> omega
  have h2 : (κ.mvP4 z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [EtaleCoord.mvP4, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end EtaleCoord
/-- 由多项式不等式推出card的上界。 -/
private theorem cardBound_99 {σ : Type} [Fintype σ] {r r' : ℕ} (hr' : r' ≤ card σ) :
    card (LeadCarrier (σ ⊕ Fin r) r' r) ≤ 3 * (card σ + r + 1) ^ 2 := by
  simp only [LeadCarrier, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow5 {K K' g : ℕ} {h S Λ Y : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y)
    (hS : S ≤ g * Λ)
    (hK : K * (g + 1) ≤ K') : (K : ℝ) * (h + S + Y) ≤ K' * (h + Λ + Y) := by
  have hK' : (K : ℝ) * (g + 1) ≤ K' := by exact_mod_cast hK
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 : h + S + Y ≤ (g + 1) * (h + Λ + Y) := by nlinarith
  calc (K : ℝ) * (h + S + Y) ≤ K * ((g + 1) * (h + Λ + Y)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg K)
    _ = K * (g + 1) * (h + Λ + Y) := by ring
    _ ≤ K' * (h + Λ + Y) := mul_le_mul_of_nonneg_right hK' (by linarith)
/-- 由多项式不等式推出g₀的上界。 -/
private theorem rankLePow (hF : MonotoneCondCond) {a : ℕ} {G G' : ℕ → ℕ} (hS : SubIffFam.MatIsSymmCases a G G') {g g₀ : ℕ}
    (h₀ : g₀ ≤ arithmeticAux a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
  obtain ⟨hcastAux, h9Aux⟩ := hS
  obtain ⟨-, -, hPowEqMatrix⟩ := hF a
  obtain ⟨hmono, -, hsum, -⟩ := hPowEqMatrix G hcastAux
  have h1 : g₀ ≤ G^[1] g := h₀.trans (hcastAux.2 g)
  have h2 : G g₀ ≤ G^[2] g := (hsum 1 g g₀ g₀ h1 h1).2
  have hg : g ≤ G^[2] g := hmono 0 2 g g (by norm_num) le_rfl
  have h3 := (hsum 2 g (G g₀) g h2 hg).1
  have hto : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (hmono i 9 g g hi le_rfl).trans (h9Aux g)
  refine ⟨h1.trans (hto 1 (by norm_num)), h2.trans (hto 2 (by norm_num)), ?_⟩
  refine le_trans ?_ (h3.trans (hto 3 (by norm_num)))
  nlinarith
/-- 由h1推出IsAdmissible。 -/
private theorem isAdmissibleAux_4 {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : BinGauss γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : IsAdmissible g 𝓜 I) (hg : g ≤ g') : IsAdmissible g' 𝓜 I := by
  obtain ⟨h1, h2, hc, hdl, hW, hOneEq_13, hP⟩ := h
  exact ⟨h1, h2, hc.trans hg, boundedDegree hdl hg,
      ⟨hW.1.trans hg, fun k => boundedDegree (hW.2 k) hg⟩,
    fun f => ⟨(hOneEq_13 f).1.trans hg, fun k => boundedDegree ((hOneEq_13 f).2 k) hg⟩, fun β =>
        boundedDegree (hP β) hg⟩
/-- 由h0推出MvPolyAevalCond_2。 -/
private theorem arithmeticOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ}
    {t : σ → F}
    (h : MvPolyAevalCond_2 e r t) (he : e ≤ e') (hr : r ≤ r') : MvPolyAevalCond_2 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩
/-- 由整数约束推出和式的上界。 -/
private theorem natAbsBound_8 (p q : Bool × Bool) (a c : ℤ) (j : Bool × Bool) :
    ((Pi.single p a + Pi.single q c : Bool × Bool → ℤ) j).natAbs ≤ a.natAbs + c.natAbs := by
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> (try simp); omega
/-- 由多项式不等式推出和式的上界。 -/
private theorem addBound_183 (W D l' N : ℕ) : W + 2 ≤ 4 * (W + 1) * (D + l' + N + 2) := by
  nlinarith
end ArithVariantsCond_2
open ArithVariantsCond_2 in
/-- 用反证法证明ArithVariantsCond_2。 -/
theorem hrHl : ArithVariantsCond_2 := by
  intro hC hMidE hSB loc62 hFLeM_2 branchAux_26 hB hF a G G' stepsA hM F _ _ σ γ' _ _ _ s r r' δ g D W l' 𝓛 c₀ ε c' x
      V A ν Λ h0 hsr hr'
    hl' hD hW hsize hγ' hc' hdegAux isInt181 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, coeffAux_53, realAux_35, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB⟩ :=
      branchAux_26 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := arithmeticVariants_6 a g
  obtain ⟨hg₀, hLeRflEq_5, hHgmem_4⟩ := rankLePow hF stepsA hVAddEqB
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m, -, h, -⟩ := hN.2.2
    exact (modularCard.valueNonneg_7 m).trans h
  have hRkE : ∀ y : F, 0 ≤ AbcStatement.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have carrier15 : 0 ≤ height c₀ := by
    unfold height
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hRkE (c₀ k)
    linarith
  have hsum : 1 + ∑ k, AbcStatement.ht (Sum.elim c₀ c' k) = height c₀ + ∑ k, AbcStatement.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, height]
    ring
  have hAbcStatementEq : ∑ k, AbcStatement.ht (c' k) ≤ g * Λ :=
    calc ∑ k, AbcStatement.ht (c' k) ≤ (Finset.univ : Finset γ').card • Λ :=
          Finset.sum_le_card_nsmul _ _ _ fun k _ => hc' k
      _ = card γ' * Λ := by rw [Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * Λ := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ') hΛ
  obtain ⟨span, hspanA⟩ := hSB σ 𝓛.s r' (fun a i => A a (.inl i))
      (fun b i => ν b (.inl i)) fun w => by
    obtain ⟨y, y', h⟩ := hN.2.1 w
    exact ⟨y, y', funext h⟩
  obtain ⟨hFinitePlaceEq_5, hCardEqCardFilterLe, hHgmem_3⟩ :=
    hMidE hB σ γ' s r r' g D W l' 𝓛 ε c' x V A ν span hsize isInt181 (by omega) hν
  set P := aevalMatrixDependent 𝓛 c₀ ε W D l' x V A ν span
  let hEvalDistinctEqPull : Fintype P := hFinitePlaceEq_5.fintype
  have hCardEq_6 : card P ≤ arithmeticVariants_5 (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact hCardEqCardFilterLe
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      BddDegA (arithmeticVariants_4 (card σ + r) g W D l') n ∧ BddDegA (arithmeticVariants_4 (card σ + r) g W D l') d ∧
        derivationAux_2 (Sum.elim c₀ c') x d ≠ 0 ∧
          derivationAux_2 (Sum.elim c₀ c') x d * f = derivationAux_2 (Sum.elim c₀ c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, hd0Aux, hnd⟩ := hHgmem_3 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [derivationEqAeval], by
        rw [derivationEqAeval, derivationEqAeval]; exact hnd⟩
  choose num den hnum hden hden0Impl hnd using hq
  have hNumNeRatFunc : ∀ f : P, derivationAux_2 (Sum.elim c₀ c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (hden0Impl f) f.2.1
  have hCombE := hC σ γ' r g 𝓛 c' x V A hsize isInt181
  have hMLeP := hM g₀ 𝓛.s F (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim c₀ c')
      (𝓛.e.trans Function.Embedding.inl)
    (mvPolyAux_104 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega)
        (fun i => boundedDegree (hCombE.1 i) (by omega))
    hCombE.2 isInt181.ne_zero (fun f => ⟨boundedDegree (hnum f) hb2, boundedDegree (hden f) hb2, hNumNeRatFunc f,
        hden0Impl f⟩)
  rcases hMLeP with hrel | ⟨hSym_4, Φ, rootChainTop, hSubalgebraEqDen, 𝓜, countableMvPolynomial, hMMembership_2, ϑ, v, co, sym, hAddBound_21, hVal, hEvalGtElim, hcoAux, hSym_5, hallAux⟩
  · left
    refine arithmeticOne hrel hLeRflEq_5 ?_
    rw [hsum]
    simpa only [add_zero] using addLePow5 (K := G g₀) (K' := G' g)
        (Y := 0) carrier15 hΛ le_rfl hAbcStatementEq hHgmem_4
  right
  have hsatAux : AevalCond_2 (evalEqZero_4 countableMvPolynomial) countableMvPolynomial := fun p hp => RingHom.mem_ker.1 hp
  obtain ⟨-, hquot, -⟩ := hallAux F countableMvPolynomial _ ϑ v hsatAux hEvalGtElim
  have hvAux : ∀ f : P, v (sym f) = f := by
    intro f
    have h := (hquot f).2
    rw [hAddBound_21.1, hcoAux] at h
    apply mul_left_cancel₀ (hden0Impl f)
    rw [mul_comm, h, hnd f]
  let z := arithmeticRelativeForm ε x V A ν
  have hx : ∀ l, z.x l ≠ 0 := isInt181.ne_zero
  let matA57 : F → Option Φ := fun y => if h : y ∈ P then some (sym ⟨y, h⟩) else none
  have submoduleZMod_127 : ∀ k, (matA57 (evalEqUniv z k)).elim 0 v = evalEqUniv z k := by
    intro k
    by_cases hk : evalEqUniv z k ∈ P
    · simp only [matA57, dite_eq_left hk, Option.elim_some]
      exact hvAux ⟨_, hk⟩
    · simp only [matA57, dite_eq_right hk, Option.elim_none]
      by_contra hNeA
      exact hk ⟨Ne.symm hNeA, Or.inl ⟨k, rfl⟩⟩
  have hmem : ∀ κ : EtaleCoord σ s 𝓛.s r, κ.Regular z W → ∀ y : F, y ≠ 0 →
      (y = κ.algMap z ∨ (∃ i, y = κ.mvPolyAux_31 z i) ∨ y = (κ.mvP4 z D W l').1 / (κ.mvP4 z D W l').2.1 ∨
        ∃ i, y = (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have hEtaleCoordinatesEq : {κ : EtaleCoord σ s 𝓛.s r | κ.Regular z W}.Finite :=
    (loc62 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : EtaleCoord σ s 𝓛.s r | κ.Regular z W}
  let hIsIntegralEqSubtype : Fintype ψ := hEtaleCoordinatesEq.fintype
  have hgmem : ∀ κ : ψ, (κ.1.mvP4 z D W l').1 / (κ.1.mvP4 z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2).1
      (prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have hSubmodEq_11 : ∀ (κ : ψ) i, (κ.1.evalE2 z i).1 ≠ 0 → (κ.1.evalE2 z i).1 / (κ.1.evalE2 z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (evalEqNeZero_5 κ.1 z hx κ.2 i))
        (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : WittVectorData Φ (Bool × Bool) ψ (LeadCarrier (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.mvP4 z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.mvP4 z D W l').2.2.2),
      fun κ i => if h : (κ.1.evalE2 z i).1 = 0 then none else
        some (sym ⟨_, hSubmodEq_11 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.evalE2 z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.evalE2 z i).2.2.2)⟩
  let 𝒩 : NameKind σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map matA57, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.evalE2 z i).1 = 0 → 𝒩.classes.z κ i = none :=
      fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.evalE2 z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, hSubmodEq_11 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.evalE2 z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.evalE2 z i).2.2.2) := fun κ i h => dite_eq_right h
  have hCardEqStep : 𝒩.name.map (fun o => o.elim 0 v) = arithmeticRelativeForm ε x V A ν :=
    zEq_20 (fun y => (matA57 y).elim 0 v) z submoduleZMod_127
  have hElimEq_2 : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν v (Sum.elim co sym) :=
    { size := hsize
      degree := hdegAux
      point := isInt181
      normal := hN.1
      names := hCardEqStep
      named := by
        intro k φ hk
        have hk' : matA57 (evalEqUniv z k) = some φ := (matrixCondEq matA57 z k).symm.trans hk
        by_cases h : evalEqUniv z k ∈ P
        · rw [show matA57 (evalEqUniv z k) = some (sym ⟨_, h⟩) from dite_eq_left h] at hk'
          obtain rfl := Option.some.inj hk'
          exact ⟨.inr _, rfl⟩
        · rw [show matA57 (evalEqUniv z k) = none from dite_eq_right h] at hk'
          cases hk'
      jacobian := ⟨.inr ⟨_, isInt181.hAevalNeZero, Or.inr (Or.inl rfl)⟩, hvAux _⟩
      etale := ⟨.inr ⟨_, matrixNeZero_20 c₀ 𝓛.e 𝓛.R _ isInt181.etale, Or.inr (Or.inr (Or.inl rfl))⟩, hvAux _⟩
      span := ⟨.inr ⟨_, matrixNeZero_15 ε x isInt181.ne_zero V A ν span hspanA,
        Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩, hvAux _⟩
      chartShiftCond := fun κ => κ.2.1
      matrixGt := fun κ => ⟨⟨.inr ⟨_, hmem κ.1 κ.2 _ κ.2.2.1.ne_zero (Or.inl rfl)⟩, hvAux _⟩,
        fun i => ⟨.inr ⟨_, hmem κ.1 κ.2 _ (κ.2.2.2 i).ne_zero (Or.inr (Or.inl ⟨i, rfl⟩))⟩, hvAux _⟩⟩
      classes := by
        intro κ
        refine ⟨⟨.inr _, rfl⟩, fun i μ hμ => ?_⟩
        by_cases h : (κ.1.evalE2 z i).1 = 0
        · rw [hz κ i h] at hμ
          cases hμ
        · rw [hz' κ i h] at hμ
          obtain rfl := Option.some.inj hμ
          exact ⟨.inr _, rfl⟩
      addSubgroupAux_4 := by
        intro κ
        have hg := prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2
        refine ⟨⟨?_, rfl⟩, fun i => ?_⟩
        · change (κ.1.mvP4 z D W l').2.1 * v (sym ⟨_, hgmem κ⟩) = (κ.1.mvP4 z D W l').1
          rw [hvAux]
          exact mul_div_cancel₀ _ hg.2
        · by_cases h : (κ.1.evalE2 z i).1 = 0
          · rw [hz κ i h]
            exact h
          · rw [hz' κ i h]
            refine ⟨?_, rfl⟩
            change (κ.1.evalE2 z i).2.1 * v (sym ⟨_, hSubmodEq_11 κ i h⟩) = (κ.1.evalE2 z i).1
            rw [hvAux]
            exact mul_div_cancel₀ _ (evalEqNeZero_5 κ.1 z hx κ.2 i) }
  refine ⟨hSym_4, Φ, ψ, rootChainTop, hSubalgebraEqDen, hIsIntegralEqSubtype, 𝓜, evalEqZero_4 countableMvPolynomial, countableMvPolynomial, hMMembership_2 ∘ Sum.inl, 𝒩, ϑ, v, isAdmissibleAux_4 hVal hLeRflEq_5,
      ?_, hsatAux,
    ?_, ?_, hEvalGtElim, ?_, hCardEqStep, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ arithmeticVariants_3 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        refine le_trans ?_ (loc62 σ s 𝓛.s r W).2
        exact Set.ncard_le_ncard (fun κ hκ => hκ.1) (loc62 σ s 𝓛.s r W).1
      have hE := cardBound_99 (σ := σ) (r := r) (r' := r') (by omega)
      simp only [Fintype.card_prod, Fintype.card_bool]
      linarith only [hψ, hE, realAux_35, hg₀]
    · exact (natAbsBound_8 _ _ _ _ j).trans ((mvPolyLeCard_3 κ.1 z κ.2.1 hD).trans (hBernoulliEqBernoulli'EqZeroOfOdd.trans hg₀))
    · by_cases h : (κ.1.evalE2 z i).1 = 0
      · rw [hz κ i h] at hμ
        cases hμ
      · rw [hz' κ i h] at hμ
        obtain rfl := Option.some.inj hμ
        exact (natAbsBound_8 _ _ _ _ j).trans ((evalEqLeAdd κ.1 z κ.2.1 i).trans
          ((addBound_183 W D l' (card σ + r)).trans (hBernoulliEqBernoulli'EqZeroOfOdd.trans hg₀)))
  ·
    intro k
    refine (hAddBound_21.2.2 k).trans ?_
    rw [hsum]
    simpa only [add_zero] using addLePow5 (K := G g₀) (K' := G' g)
        (Y := 0) carrier15 hΛ le_rfl hAbcStatementEq hHgmem_4
  ·
    intro S _ c'' T Θ v' hAevalCondEq hpt'
    obtain ⟨hT, hq', cardAux_136⟩ := hallAux S c'' T Θ v' hAevalCondEq hpt'
    have hbound : 2 * (arithmeticVariants (card σ + r) g W D l' + 1) *
        (card P * arithmeticVariants_4 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) coeffAux_53
    exact hFLeM_2 σ γ' hSym_4 Φ ψ P s r r' δ g (arithmeticVariants_4 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜
        (evalEqZero_4 countableMvPolynomial) c' hMMembership_2 x V A ν
      v num den co sym hVal.1 hcoAux hElimEq_2 (fun f =>
          ⟨hnum f, hden f, hden0Impl f, by rw [hvAux]; exact hnd f⟩)
      S c'' T Θ v' hAevalCondEq hpt' (fun i => congrFun hT i) hq'
          (fun h hh h0 => cardAux_136 h (boundedDegree hh hbound) h0)
  ·
    intro f
    refine (hSym_5 f).trans ?_
    rw [hsum]
    exact addLePow5 carrier15 hΛ (Finset.sum_nonneg fun l _ => hRkE (x l)) hAbcStatementEq hHgmem_4
end Arithmetic.RelativeForm.BinGauss
end
end

/- P.M41117 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Fintype (card)
/-- 由整数约束推出和式的上界。 -/
private theorem addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))
/-- 由整数约束推出幂的上界。 -/
private theorem cardLeAnalyticAt {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))
/-- 由多项式不等式推出乘积的上界。 -/
private theorem logBound_6 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := addBound_4 hS.1 y
  have hidAux : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (addBound_4 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (cardLeAnalyticAt hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le hidAux 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y
/-- 由多项式不等式推出G'的上界。 -/
private theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') (y : ℕ) : G y ≤ G' y := by
  have h := logBound_6 hS y
  nlinarith
/-- 由多项式不等式推出乘积的上界。 -/
private theorem cardLePow {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk3 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have e3A : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [e3A]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have e4 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [e4, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm
/-- 由多项式不等式推出幂的上界。 -/
private theorem finrankBound_8 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatIsSymmCases a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (cardLePow hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (logBound_6 hS y)))
/-- 化简后证明logNorm为零。 -/
private theorem normFinrankEqZero (F : Type) [Field F] [NumberField F] : logNorm (0 : 𝓞 F) = 0 := by
  simp [logNorm, Arithmetic.intHt]
/-- 清分母后证明该结论。 -/
theorem hcalcCard_2 : ExplicitInequalitiesEffectiveForm_2 := by
  intro hframesAux a G G' hS hcalc ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with cardAux_146
  set b := y + k with hcposAux_3
  set c := 4 * k with submodAux_696
  have hc : 0 < c := by omega
  have hkbAux : k ≤ b := by omega
  have hKBound : k ≤ c * b := hkbAux.trans (Nat.le_mul_of_pos_left b hc)
  have hIsIntegralEq : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := finrankBound_8 hS hk
  set Q : ℕ := (c * b + 2) ^ G y with hcposAux_4
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M hslAux hz hr hg hM hMJ
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, hPowEqMatrix⟩ := hframesAux F
  have hL1Aux : 1 ≤ logFinrank (G y) F := (hPowEqMatrix (G y)).1
  have hmono : logFinrank (G y) F ≤ logFinrank (G' y) F := (hPowEqMatrix (G y)).2.2 _ (hmonoLeTransLe hS y)
  have hMulEqLeMulOfOneLeRight_2 := scale _ hslAux
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have hk1Aux : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [submodAux_696]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hJJ : J ≤ c * J := by nlinarith
  have hbkAux : (k : ℝ) ≤ b := by exact_mod_cast hkbAux
  have hMulDistinct_2 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have hFieldTermLeMul : ((c * b + 2 : ℕ) : ℝ) ^ G y * logFinrank (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [hcposAux_4]; push_cast; ring
    rw [e]
    nlinarith
  have hC := hcalc F ι κ n s y (c * b) (c * J) le_rfl hIsIntegralEq hn (by exact_mod_cast hFieldTermLeMul)
  obtain ⟨p, hp, σ, hPDvdM, hkp, mvPolyAux_1019⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans hKBound, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ varLocalHeight ((r i).coeff a) := Arithmetic.modularCard.valueNonneg_7 _
      have h2 : (Q : ℝ) * varLocalHeight ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans hJJ)
    (fun j hj => by
      obtain ⟨hg1, hValueNonneg_24, hγ⟩ := hg j hj
      refine ⟨hg1.trans hKBound, fun h0 => ?_, div_nonneg hValueNonneg_24 hcpos.le, ?_⟩
      · rw [h0, normFinrankEqZero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (logNorm (z (u j)) / (c * J)) =
            (g j * (logNorm (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hMulDistinct_2]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hbkAux hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hMulDistinct_2]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJJ hJ0Aux.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hPDvdM, lt_of_le_of_lt hKBound hkp, fun P hP =>
    mvPolyAux_1019 P (Arithmetic.submoduleMatrix.Core.nullBound_2 p _ n hKBound hcpos _ _ γ _ s hP)⟩
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam
  Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize SubmodDenCond MvPDen MvPolyIsHomogCond_5)
open Arithmetic.V.EffectiveForm (BddDegA)
open Fintype (card)
namespace EffectiveFormExplicitInequalities
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulBoundAux_164 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCond a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := powBoundAux_231 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLePow_34 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]
end EffectiveFormExplicitInequalities
open EffectiveFormExplicitInequalities Arithmetic.V.EffectiveForm.MatFld.LiftCond_15 in
/-- 用反证法证明该结论。 -/
theorem hstepNumBound_2 : EffectiveFormExplicitInequalities := by
  intro hL a G G' hstepA numBoundAux bound filter2 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := hstepA.1
  have hmono := hG.1
  have hdegAux : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have coeffAux_54 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hkill⟩ := numBoundAux n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', naturalAux_42, hk'⟩ := hkill k κ A
  set valLtIsAlg : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ valLtIsAlg := by omega
  obtain ⟨ρ, hρ, hmainA⟩ := filter2 γ α β σ den num e u n (max k k') A A κ E valLtIsAlg Q r hσ hn hsize
    (boundedDegree hden (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hr
  have h1 := mulBoundAux_164 hG g
  have h2 := mulBoundAux_164 hG (G g)
  have h3 := mulBoundAux_164 hG (G (G g))
  have h4 := mulBoundAux_164 hG (G (G (G g)))
  have h5 := mulBoundAux_164 hG (G (G (G (G g))))
  have h6Aux := mulBoundAux_164 hG (G (G (G (G (G g)))))
  have h7 := mulBoundAux_164 hG (G (G (G (G (G (G g))))))
  have h8Aux := mulBoundAux_164 hG (G (G (G (G (G (G (G g)))))))
  have h9Aux := mulBoundAux_164 hG (G (G (G (G (G (G (G (G g))))))))
  have ht2Aux : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hA3 : A ≤ G (G (G g)) := (addLePow_34 (by omega) ht2Aux).trans (powBoundAux_231 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have hAddEqHmono : E + k' ≤ G (G (G (G (G g)))) := naturalAux_42.trans (hmono hsum)
  have hPosOfMulPosRight : valLtIsAlg ≤ G (G (G (G (G (G g))))) := by omega
  have coefficientNormAux_5 : G valLtIsAlg ≤ G' g := by
    refine (hmono hPosOfMulPosRight).trans (le_trans ?_ (hstepA.2 g))
    have intermediateFieldIndepConditionMap : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [intermediateFieldIndepConditionMap]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G valLtIsAlg := by positivity
  have kAux : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) coefficientNormAux_5) kAux.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm hfam
  have hJA : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.logA)) kAux.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (modularCard.valueNonneg_7 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0Aux : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmainA F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.EffectiveFormLiftCond_3.denNum_9 hL hP (le_max_left _ _) coefficientNormAux_5 hJA.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hPDvdM hProdEqDerivation
    exact denNum_2 (hk' p (ResGeo.PFC p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hdegAux _ _)
          (fun l => coeffAux_54 l _ _) hProdEqDerivation hτ
      (hfam p s (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM)) (le_max_right _ _)
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.RationalPointAux modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (specialize MvPDen MvPolyIsHomogCond_5 LeadInlCarrier InrInlCarrier XEqGetCond)
open Arithmetic.V.EffectiveForm (BddDegA NumFieldQuotOfSizeCond)
open Arithmetic.V.EffectiveForm.MatFld.EffectiveFormLiftCond (hcoverAux boundedDegree boundedDegree_12 evalDerivationLeMul)
open Fintype (card)
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow_119 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLePow_99 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith
/-- 逐步推得幂的上界。 -/
private theorem powBoundAux_409 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X
/-- 用反证法证明幂至少为一。 -/
private theorem oneLeMin {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (hLamBd4 : 1 ≤ P ^ E * ρ') (hOneBound_51 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have hpreimageSub : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have hPdimT : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (powBoundAux_409 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hT0Aux : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ hT0Aux, mul_min_of_nonneg _ _ hT0Aux, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right hPdimT hValuePos_38.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left hLamBd4 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right hPdimT hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right hpreimageSub (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left hOneBound_51 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5
/-- 用反证法证明该结论。 -/
theorem levelsConclusion : ArithRelativeFormCond_15 := by
  intro levels conclusion scale denominator a G G' hS trueGt merge matrixCard input levelsConclusion_2 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn hCardEq_20 hpostAux idealSpan_48 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hValueNonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := addLePow_119 (s := g + a) (by omega)
  obtain ⟨den, cof, num, hDenCof, hInrEq_14, hBddDegreeEq_6, hpres⟩ :=
    matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (boundedDegree_12 hcover (by omega))
  obtain ⟨infinitePlaceAux_43, hgIImpl⟩ : ∃ infinitePlaceAux_43 : ℕ, infinitePlaceAux_43 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = hcoverAux G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, hMulBound_25, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G infinitePlaceAux_43 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨intermediateFieldAux_7, hGLeM⟩ : ∃ intermediateFieldAux_7 : ℕ, intermediateFieldAux_7 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have hlev := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ hMulBound_25)
  rw [← hgIImpl, ← hk', ← hGLeM] at hlev
  have hCardEqMulLeMul : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h8Aux := addLePow_99 (g + a)
  obtain ⟨ρ', hWideEq, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ)
    den num LeadInlCarrier.isOfFinOrderEqValEq (.inr (.inr 0)) n k' e intermediateFieldAux_7 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hBddDegreeEq_6 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have hGBound_2 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact oneLeMin (by linarith [Nat.cast_nonneg (α := ℝ) Q]) hWideEq hδ hlev
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G intermediateFieldAux_7 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hToRealEqENNReal : (0 : ℝ) < card γ + 3 := by positivity
  have hToRealEqENNReal_2 : (0 : ℝ) < 4 * N + 1 := by positivity
  have kAux : 0 < ρ := by rw [hρ]; positivity
  have algMap148 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have hElimEq_14 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hToRealEqENNReal).mp h1
    linarith
  have hMulEqLeMulOfOneLeLeft : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hToRealEqENNReal_2).mp h1
    linarith
  have hFinrankEqBy_2 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have hcomapAux_2 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hValueNonneg.le]
  refine ⟨ρ, hGBound_2, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G infinitePlaceAux_43) (G intermediateFieldAux_7) (G' g) N den
    cof num δ C H r ρ ρ' hpres idealSpan_48 ?_ hN hTrueGtDen ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) hFinrankEqBy_2 (by omega) hcomapAux_2 kAux algMap148 hElimEq_14 hMulEqLeMulOfOneLeLeft⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e infinitePlaceAux_43 den cof num hn hW hpres (by omega)
      (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega))
      (boundedDegree hInrEq_14 (by omega)) (fun l => boundedDegree (hBddDegreeEq_6 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ hJA hc ht' hValuePos_4
    have hcov := boundedDegree_12 hcover (show g ≤ g + a by omega)
    have hJ0Aux : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left hJ0Aux (by linarith)
    have hMulEqMulLeMulOfNonnegRight : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this hJ0Aux
    rw [hH]
    exact ⟨fun f i => evalDerivationLeMul quot (hcov.2.2.1 f i) hcov.1 hcard hJA c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hMulEqMulLeMulOfNonnegRight) (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight),
      fun f => evalDerivationLeMul quot (hcov.2.2.2 f) hcov.1 hcard hJA c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hMulEqMulLeMulOfNonnegRight) (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight)⟩
end Arithmetic.RelativeForm
end
end

/- P.M79485 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open APF APF.PPM.WCP MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.submoduleMatrix.RationalPointAux
open modularCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (specialize MvPDen MvPolyIsHomogCond_5 LeadInlCarrier InrInlCarrier XEqGetCond)
open Fintype (card)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalities.EffectiveFormLiftCond Arithmetic.V.DegreeOneTransfer.MvPowerSeriesCond in
/-- 用反证法证明IdealMvPolyCond_39。 -/
theorem scaleDenominator_2 : IdealMvPolyCond_39 := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    hquotHB_5 hquotHB_4 hCardEqBy_15 hTrueGtDen hquot hB' hBB' hAddEq_59 hkk' hPowEqBy_126 hHsome_2 hquotHB_2 hquotHB kAux algMap148 hLe_82 hquotHB_3
  classical
  have house := Arithmetic.V.DegreeOneTransfer.finrankFinrankPos
  intro F _ _ J c t ϑ a b hPowLeJ_5 hI hc httAux hValuePos_4 hD oneLeExpExp hβ hfin hinf horder
  have hs1 : 1 ≤ logFinrank B' F := ((scale F).2 B').1
  have hfE : cfAux_2 F ≤ logFinrank B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : logFinrank B F ≤ logFinrank B' F := ((scale F).2 B).2.2 _ hBB'
  have hJ0Aux : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos kAux.le (not_lt.mp h)
    linarith only [this, hPowLeJ_5, hs1]
  have hAckBoundEqMulLeOfLeOneLeft : ρ * J ≤ J := mul_le_of_le_one_left hJ0Aux.le algMap148
  have hJ1 : 1 ≤ J := by linarith only [hAckBoundEqMulLeOfLeOneLeft, hPowLeJ_5, hs1]
  have hMulEqLog : cfAux_2 F ≤ ρ * J := hfE.trans hPowLeJ_5
  have hRels_2 : cfAux_2 F ≤ J := hMulEqLog.trans hAckBoundEqMulLeOfLeOneLeft
  have hd0Aux : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have hk0Aux : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hCard18 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast hquotHB_2
  have real33 : (N : ℝ) ≤ k' := by exact_mod_cast hPowEqBy_126
  have hMinLeLeftEq : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [hLe_82, this]
  have hByEq_19 : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ hk0Aux two_pos]
    nlinarith only [hquotHB]
  obtain ⟨hz, formHeightAux_10⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans hAckBoundEqMulLeOfLeOneLeft) httAux hValuePos_4
  have hLiftLeEq : ∀ f, evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D ≠ 0 ∧
      ht (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, formHeightAux_10 f⟩
  obtain ⟨mat8, pointSubmod_2, hMatrixPointSubmod_2, hMatrixPointSubmod, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, isSymmOneUnivEq, hSubNeNormPosIff, hDenominatorUniv, hytImpl⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => httAux l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCBd2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * cfAux_2 F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right hLe_82 hJ0Aux.le
    nlinarith only [hSc, hMulEqLog, this]
  have hUnivEqBy_2 : ∑ g ∈ Finset.univ, ht (c g) + 2 * cfAux_2 F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right hCard18 hJ0Aux.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left hAckBoundEqMulLeOfLeOneLeft (Nat.cast_nonneg _)
    nlinarith only [hSc, hRels_2, h1, h2]
  have htBImpl : ∑ l ∈ Finset.univ, ht (t l) + 2 * cfAux_2 F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right hHsome_2 hJ0Aux.le
    nlinarith only [hSt, hRels_2, this]
  obtain ⟨nn, ww, matrixAux_43, gg, U, M, μ, hSubPos, hMatrixHnorm_2, hLe_49, hyg, hNormEqLtOfLeOfLt_4, hMatrixHnorm, hU0Aux, hMem_28, hM0Aux, hValuePos_36, formHeightAux_9, hS0, hidAux,
      hnorm⟩ :=
    hCardEqBy_15 F J (fun f i => evalDerivation c t ϑ (𝒜.z f i) / derivationAux_2 c t 𝒜.D)
      (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) a b hRels_2 hz hLiftLeEq hfin hinf
  obtain ⟨pairIdentity, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have hHouseEq : ∀ x : 𝓞 F, 0 ≤ varLocalHeight x := fun x => ((house F).2 x 0).2.2.2.1
  have real32 : 0 ≤ hSubPos := (hHouseEq _).trans (hLe_49 pairIdentity true).2.1
  let x : LeadInlCarrier (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt isSymmOneUnivEq)
    (Sum.elim (fun q => if q.2 = 2 then matrixAux_43 q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : InrInlCarrier ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let zzA : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim mat8 pointSubmod_2
  let τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ InrInlCarrier ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then hMatrixHnorm_2 / J else if q.2 = 3 then (k' : ℝ) else hSubPos / J)
        (fun j => if j = 0 then (k' : ℝ) else varLocalHeight M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => hSubPos / J)
  have hxd : ∀ f s, x (LeadInlCarrier.polynomialMvPoly_5 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = matrixAux_43 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (hytImpl l (Finset.mem_univ _)).1) oneLeExpExp
  dsimp only at hP
  obtain ⟨hHpost_3, -, hHpost_4⟩ := hP
  have hBallMembership_2 := fun j s => inrInlEqInr (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (derivationAux_2 c t 𝒜.D) (fun f => evalDerivation c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPoly_5 f true)) ^ (n * k) /
        (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) =
      ∑ f, (matrixAux_43 f : F) * nn f true ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have frameAux_2 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (LeadInlCarrier.polynomialMvPoly_5 f false)) ^ (n * k) /
        (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have hprodA : ∏ f, evalDerivation c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have hNeA : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (derivationAux_2 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine hHpost_3.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (hNeA hMatrixPointSubmod_2)
    · exact isUnit_iff_ne_zero.mpr (hNeA hSubNeNormPosIff)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (hNeA (hLe_49 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (hNeA hU0Aux)
      · exact isUnit_iff_ne_zero.mpr (hNeA hM0Aux)
    · rw [hBallMembership_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero hprodA hS0)
  have hden : algebraMap (𝓞 F) F (derivationAux_2 c' x den) =
      derivationAux_2 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    algebraMapEqDerivation _ _ _
  have hrel := (hHpost_4 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change derivationAux_2 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (evalDerivation c t ϑ (𝒜.z f i) / derivationAux_2 c t 𝒜.D) := ((hLe_49 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [hBallMembership_2, hBallMembership_2, hS, frameAux_2]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, evalDerivation c t ϑ (𝒜.β f)) * hidAux⟩
  have hMatrixEqMulLeMulOfNonnegRight : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right real33 hJ0Aux.le
  have hptAux : NumFieldDenMvPolyMonData den num k' B ρ' J c' zzA τ mat8 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (hPowLeJ_5.trans (mul_le_mul_of_nonneg_right hMinLeLeftEq hJ0Aux.le))
    · intro o
      cases o with
      | none => exact hMatrixPointSubmod.trans hCBd2
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans hCBd2
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨hDenominatorUniv.trans htBImpl, le_rfl⟩
        | some l => exact ⟨(hytImpl l (Finset.mem_univ _)).2.trans htBImpl, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f false) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hLe_49 f false).2.1
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (nn f true) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hLe_49 f true).2.1
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight (matrixAux_43 f) ≤ hMatrixHnorm_2 / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact (hyg f).1
          · change hMatrixHnorm_2 / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]; exact hMatrixHnorm.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight (gg f) ≤ k' * J
          exact (hyg f).2.trans hMatrixEqMulLeMulOfNonnegRight
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change varLocalHeight U ≤ k' * J
          exact hMem_28.trans hMatrixEqMulLeMulOfNonnegRight
        · refine ⟨?_, ?_⟩
          · change varLocalHeight M ≤ varLocalHeight M / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']
          · change varLocalHeight M / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]
            exact (hValuePos_36.trans (mul_le_mul_of_nonneg_left hRels_2 (Nat.cast_nonneg N))).trans hMatrixEqMulLeMulOfNonnegRight
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change varLocalHeight μ ≤ k' * J
          exact formHeightAux_9.trans hMatrixEqMulLeMulOfNonnegRight
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change varLocalHeight (ww f s i) ≤ hSubPos / J * J
            rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact ((hLe_49 f s).2.2 i).2
          · change hSubPos / J ≤ k'
            rw [div_le_iff₀ hJ0Aux]; exact hNormEqLtOfLeOfLt_4.trans hMatrixEqMulLeMulOfNonnegRight
    · intro h0
      have h0Aux : derivationAux_2 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, h0Aux, map_zero])
    · intro l
      change derivationAux_2 c' x den * w' l = derivationAux_2 c' x (num l)
      apply inj
      rw [map_mul, hden, algebraMapEqDerivation]
      exact hrel l
    · exact ⟨hMatrixPointSubmod_2, (finrankFinrankPosLe mat8).trans (hMatrixPointSubmod.trans hUnivEqBy_2)⟩
  have hAddEqBy_3 : 0 ≤ varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) := by
    have := hHouseEq M
    have := (hHouseEq _).trans (hyg pairIdentity).1
    positivity
  have hNormEqInfinitePlace : (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) + 1 / k') * J ≤
      logNorm (zzA (.inl (.inr (.inr 0)))) := by
    change _ ≤ logNorm U
    have expand : (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J) + 1 / k') * J =
        varLocalHeight M + (hMatrixHnorm_2 + ((n * k : ℕ) : ℝ) * hSubPos) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have subgroupZMod_3 : δ * J ≤
        infinitePlaceMult_2 (fun f => evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ hd0Aux]; linarith only [horder]
    have h_a : (N : ℝ) * cfAux_2 F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left hMulEqLog (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right hquotHB_3 hJ0Aux.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right hByEq_19 hJ0Aux.le
    nlinarith only [hnorm, subgroupZMod_3, hValuePos_36, h_a, h_c, h_e]
  have hfam : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittVectorSubfieldCarrier p), k' < p → IsUnit (s mat8) →
      MvPDen p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) LeadInlCarrier.isOfFinOrderEqValEq
        (.inr (.inr 0)) τ (varLocalHeight M / J + hMatrixHnorm_2 / J + ((n * k : ℕ) : ℝ) * (hSubPos / J)) e k' := by
    intro p _ s hp hsN
    have hu : s mat8 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have hsatAux := mulGt_16 hI mat8 pointSubmod_2 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := hquotHB_5 p (by omega) _ hsatAux
    have hcWImpl : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (pointSubmod_2 g)) := fun g => by
      change s (pointSubmod_2 g) = s mat8 * (↑hsN.unit⁻¹ * s (pointSubmod_2 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (LeadInlCarrier.polynomialMvPoly_5 f true)) ≤ hSubPos / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ hMatrixHnorm_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ hSubPos / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hquotHB_4 ⟨pairIdentity⟩ p (s ∘ c') _ hcWImpl himp τ (hSubPos / J) (hMatrixHnorm_2 / J) (div_nonneg real32 hJ0Aux.le) hτ k' hAddEq_59
  have hform := hTrueGtDen F J _ c' zzA τ mat8 hptAux hAddEqBy_3 hNormEqInfinitePlace hfam
  exact supportDegree house _ mt hSubNeNormPosIff (fun l => isSymmOneUnivEq (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (hytImpl (.inl l) (Finset.mem_univ _)).1) hform
end Arithmetic.RelativeForm
end
namespace Arithmetic.RelativeForm
open Arithmetic.V.SubIffFam
section ContainsSpecialLinearTopCondition
variable {M x y i j : ℕ}
/-- 由整数约束推出和式的上界。 -/
private theorem lamBd8 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega
/-- 由pow_add推出乘积的上界。 -/
private theorem finrankLeMult (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy
/-- 由pow_mul推出幂的上界。 -/
private theorem powBoundAux_680 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j
end ContainsSpecialLinearTopCondition
section CoeffH
variable {a s : ℕ} {G : ℕ → ℕ}
/-- 由整数约束推出大小关系。 -/
private theorem addBound_9 (hG : MonotoneCond a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have hmarkedImpl : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans hmarkedImpl)
    _ ≤ G b := hG.2 b
/-- 改写后证明幂的上界。 -/
private theorem xLePow_8 (hG : MonotoneCond a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact addBound_9 hG hE hx
/-- 由整数约束推出Monotone。 -/
private theorem monotoneGtPow_3 (hG : MonotoneCond a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => xLePow_8 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega
/-- 改写后证明幂的上界。 -/
private theorem powBoundAux_277 (hG : MonotoneCond a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx
/-- 由整数约束推出幂的上界。 -/
private theorem lastBd {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega
/-- 由整数约束推出和式的上界。 -/
private theorem addLePow_111 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega
/-- 由整数约束推出幂的上界。 -/
private theorem xLePow_17 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega
/-- 由整数约束推出幂的上界。 -/
private theorem xLePow_38 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_912 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this
end CoeffH
/-- 由整数约束推出EffectiveFormCond_2。 -/
theorem monoLeRfl_5 : EffectiveFormCond_2 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : MonotoneCond a G := hS.1
  have mono := monotoneGtPow_3 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have hk0Aux : k ≤ G^[0] s := hk
  have hValEq_19 : s + a ≤ G^[1] s :=
    xLePow_8 hG 0 (by norm_num) (lamBd8 (by omega) (lastBd hs0) (xLePow_17 le_rfl))
  have hPowEq_83 : s + n * k ≤ G^[1] s :=
    xLePow_8 hG 0 (by norm_num) (lamBd8 (by omega) (lastBd hs0)
      (finrankLeMult (xLePow_17 hn) (lastBd hk0Aux)))
  have hPowEqPowBound_10 : G (s + a) ≤ G^[2] s := powBoundAux_277 hG hValEq_19
  have hPowEqPowBound_9 : G (s + n * k) ≤ G^[2] s := powBoundAux_277 hG hPowEq_83
  have hPowEqMono_5 : s + a ≤ G^[2] s := hValEq_19.trans (mono (by norm_num))
  have hk2Aux : k ≤ G^[2] s := hk0Aux.trans (mono (by norm_num))
  have B2A : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := lastBd (a := a) hPowEqMono_5
  have hPowOne := addLePow_111 (a := a) hPowEqMono_5
  have morMvPolynomialGt := lastBd (a := a) hPowEqPowBound_10
  have ta := finrankLeMult morMvPolynomialGt (powBoundAux_680 hPowOne 2)
  have algMap3 := lamBd8 B2A (lamBd8 B2A p1 ta) (finrankLeMult pS hPowOne)
  have mapMulMulNeZeroEq := lamBd8 B2A (finrankLeMult hPowOne algMap3) ta
  have hq3 : V.EffectiveForm.MatFld.EffectiveFormLiftCond.hcoverAux G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    xLePow_8 hG 2 (by norm_num) (lamBd8 B2A (lamBd8 B2A mapMulMulNeZeroEq pS)
      (finrankLeMult (xLePow_17 hn) (lastBd hk2Aux)))
  have hPowEq_112 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    xLePow_8 hG 2 (by norm_num) (lamBd8 B2A (lastBd hPowEqPowBound_9) pS)
  have ext11 : N ≤ G^[4] s := hN.trans (powBoundAux_277 hG hq3)
  have hPowEqPowBound_11 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := powBoundAux_277 hG hPowEq_112
  have hPowEqMono_2 : s + a ≤ G^[4] s := hValEq_19.trans (mono (by norm_num))
  have hPowEqMono_11 : G (s + n * k) ≤ G^[4] s := hPowEqPowBound_9.trans (mono (by norm_num))
  have hSBound_4 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have hc4Impl : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have MvPowerSeriesMonomCond : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have hPowOne_2 := addLePow_111 (a := a) hPowEqMono_2
  have lamEqMatrix := lastBd (a := a) ext11
  have hSideEqBy_3 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (lamBd8 MvPowerSeriesMonomCond (lamBd8 MvPowerSeriesMonomCond (lamBd8 MvPowerSeriesMonomCond
      (lamBd8 MvPowerSeriesMonomCond (lastBd hPowEqPowBound_11) lamEqMatrix) (powBoundAux_680 hPowOne_2 4)) (lastBd hPowEqMono_11))
      (finrankLeMult powBoundAux_912 (powBoundAux_680 hPowOne_2 2)))
  have hPowEq_310 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    xLePow_8 hG 4 (by norm_num) (lamBd8 MvPowerSeriesMonomCond (lamBd8 MvPowerSeriesMonomCond (lamBd8 MvPowerSeriesMonomCond (lastBd hc4Impl)
      (xLePow_38 (by norm_num))) (finrankLeMult (lamBd8 MvPowerSeriesMonomCond
        (finrankLeMult (xLePow_38 (by norm_num)) lamEqMatrix) r1) (lastBd hSBound_4))) r1)
  have hPowBoundEq_11 := powBoundAux_277 hG hSideEqBy_3
  have hPowEqMono_12 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := hPowEq_310.trans (mono (by norm_num))
  have h7 := xLePow_8 hG 6 (by norm_num) (lamBd8 (by omega) (lastBd hPowBoundEq_11) (lastBd hPowEqMono_12))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)
end Arithmetic.RelativeForm
end

/- P.M29182 -/
/- 在相对扩张中比较根基、高度和判别式项。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module
namespace ArithRelativeFormCond_17
/-- 用反证法证明所需的S存在。 -/
theorem sumEq_316 {A B : Type} (below : B → A) (t : A → Finset B)
    (ht : ∀ a W, W ∈ t a ↔ below W = a)
    (g : B → ℝ) (hg : (Function.support g).Finite) :
    ∃ S : Finset A, (∀ a ∉ S, ∑ W ∈ t a, g W = 0) ∧ ∑ a ∈ S, ∑ W ∈ t a, g W = ∑ᶠ W, g W := by
  classical
  refine ⟨hg.toFinset.image below, fun a ha => Finset.sum_eq_zero fun W hW => ?_, ?_⟩
  · by_contra hNeA
    exact ha (Finset.mem_image.2 ⟨W, hg.mem_toFinset.2 hNeA, (ht a W).1 hW⟩)
  · rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (by simp),
      ← Finset.sum_fiberwise_of_maps_to (fun W hW => Finset.mem_image_of_mem below hW)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_filter_of_ne (p := (· ∈ hg.toFinset)) fun W _ hNeA => hg.mem_toFinset.2 hNeA]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext W
    simp [ht, and_comm]
/-- 化简后证明Function.support。 -/
theorem supportGtLog_3 {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    (Function.support fun W : FinitePlace L => Real.log (W M)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hM).subset fun W hW => ?_
  intro h
  exact hW (by simp only [h, Real.log_one])
end ArithRelativeFormCond_17
open ArithRelativeFormCond_17 in
/-- 清分母后证明该结论。 -/
theorem belowAlgebraMap : ArithRelativeFormCond_17 := by
  intro hMulEq_11 hLP _ k L σ ι _ _ _ _ _ _ _ x V M β β' G hM hβ hC hG
  classical
  obtain ⟨⟨below, m, hm, hSLeUniv⟩, hinf⟩ := hMulEq_11 k L (algebraMap k L)
  choose t ht hdegAux using hSLeUniv
  have hfkImpl : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hFLNePoly : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 Module.finrank_pos
  have diffExp := supportGtLog_3 hM
  obtain ⟨S, hS0, hLogEq_10⟩ := sumEq_316 below t ht (fun W => β W + Real.log (W M))
      ((hβ.union diffExp).subset
    (Function.support_add _ _))
  refine ⟨S, fun w => finrank ℚ k / finrank ℚ L * ∑ W ∈ t w, (β W + Real.log (W M)),
    fun w => finrank ℚ k / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
      if W.comap (algebraMap k L) = w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0,
    fun w hw => by simp only [hS0 w hw, mul_zero], ?_, fun C hC0Aux =>
                     ⟨fun w smSpan52 => ?_, fun w hw => ?_⟩⟩
  · have spanUniv_33 : ∀ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult)) =
        finrank ℚ k / finrank ℚ L := fun w => by
      field_simp [(Nat.cast_pos.2 w.mult_pos : (0 : ℝ) < w.mult).ne']
    have hInfinitePlaceMult : ∑ w : InfinitePlace k, (w.mult : ℝ) * (finrank ℚ k / (finrank ℚ L * w.mult) *
        ∑ W : InfinitePlace L, if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) * (β' W + Real.log (W M)) else 0) =
        finrank ℚ k / finrank ℚ L * ∑ W : InfinitePlace L,
            (W.mult : ℝ) * (β' W + Real.log (W M)) := by
      simp_rw [← mul_assoc, spanUniv_33, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq]
    have hsplit : ∑ W : InfinitePlace L, (W.mult : ℝ) * (β' W + Real.log (W M)) =
        ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W + ∑ W : InfinitePlace L,
            (W.mult : ℝ) * Real.log (W M) := by
      simp only [mul_add, Finset.sum_add_distrib]
    have h0 := hLP L M hM
    rw [hInfinitePlaceMult, ← Finset.mul_sum, hLogEq_10, finsum_add_distrib hβ diffExp, hsplit]
    calc (finrank ℚ k : ℝ) * G = finrank ℚ k / finrank ℚ L * (finrank ℚ L * G) := by field_simp
      _ ≤ finrank ℚ k / finrank ℚ L * (∑ᶠ W, β W + ∑ W : InfinitePlace L, (W.mult : ℝ) * β' W) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by linear_combination (-((finrank ℚ k : ℝ) / finrank ℚ L)) * h0
  · have hwc : 0 < w C.det := FinitePlace.pos_iff.2 hC0Aux
    have hloc : ∀ W ∈ t w, β W + Real.log (W M) ≤ -((m W : ℝ) * Real.log (w C.det)) := by
      intro W hW
      have hbw := (ht w W).1 hW
      have hU : BGtAdmSub (algebraMap k L) W w := ⟨m W, (hm W).1, fun z => hbw ▸ (hm W).2 z⟩
      have h1 := (hC C hC0Aux).1 w W hU smSpan52
      rw [map_mul, (hm W).2, hbw, Real.log_mul (pow_pos hwc _).ne' (FinitePlace.pos_iff.2 hM).ne',
        Real.log_pow] at h1
      linarith
    have hsum : ∑ W ∈ t w, (β W + Real.log (W M)) ≤
        -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hloc
    have hd : (finrank ℚ k : ℝ) * ∑ W ∈ t w, (m W : ℝ) = finrank ℚ L := by exact_mod_cast hdegAux w
    calc _ ≤ (finrank ℚ k : ℝ) / finrank ℚ L * -((∑ W ∈ t w, (m W : ℝ)) * Real.log (w C.det)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by
          rw [div_mul_eq_mul_div, mul_neg, ← mul_assoc, hd, neg_div, mul_div_cancel_left₀ _ hFLNePoly.ne']
  · have hwc : 0 < w C.det := InfinitePlace.pos_iff.2 hC0Aux
    have hloc : ∀ W : InfinitePlace L, (if W.comap (algebraMap k L) =
        w then (W.mult : ℝ) * (β' W + Real.log (W M))
        else 0) ≤ -Real.log (w C.det) * (if W.comap (algebraMap k L) =
            w then (W.mult : ℝ) else 0) := by
      intro W
      split_ifs with hW
      · have hap : ∀ z, W (algebraMap k L z) = w z := fun z => by
          rw [← InfinitePlace.comap_apply, hW]
        have h1 := (hC C hC0Aux).2 W fun a l => by rw [hap]; exact hw a l
        rw [map_mul, hap, Real.log_mul hwc.ne' (InfinitePlace.pos_iff.2 hM).ne'] at h1
        have hPolyGtMap : (0 : ℝ) < W.mult := Nat.cast_pos.2 W.mult_pos
        nlinarith
      · simp
    have hd : (finrank ℚ k : ℝ) * ∑ W : InfinitePlace L,
        (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) = finrank ℚ L * w.mult := by
      simpa [Finset.sum_ite_eq'] using hinf fun w' => if w' = w then (1 : ℝ) else 0
    have hw0 : (0 : ℝ) < finrank ℚ L * w.mult := mul_pos hFLNePoly (Nat.cast_pos.2 w.mult_pos)
    calc _ ≤ (finrank ℚ k : ℝ) / (finrank ℚ L * w.mult) * ∑ W : InfinitePlace L,
          -Real.log (w C.det) * (if W.comap (algebraMap k L) = w then (W.mult : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun W _ => hloc W) (by positivity)
      _ = _ := by
          rw [← Finset.mul_sum, div_mul_eq_mul_div, mul_left_comm, hd,
              mul_div_cancel_right₀ _ hw0.ne']
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module IsDedekindDomain Arithmetic.AllDegreesForm
namespace ArithVariantsCond_27
/-- 改写后证明order的上界。 -/
theorem orderIff_6 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) {x : K}
    (hx : x ≠ 0) :
    w x < 1 ↔ 0 < order w x := by
  have hvAux : w.maximalIdeal.valuation K x ≠ 0 := by simpa using hx
  have hw : w x = WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)
      (w.maximalIdeal.valuation K x) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding, HeightOneSpectrum.adicAbv_def]
  have hmono := WithZeroMulInt.toNNReal_strictMono
      (HeightOneSpectrum.one_lt_absNorm_nnreal w.maximalIdeal)
  rw [hw, order, Left.neg_pos_iff, WithZero.log_lt_iff_lt_exp hvAux, WithZero.exp_zero,
      ← NNReal.coe_one,
    NNReal.coe_lt_coe, ← map_one (WithZeroMulInt.toNNReal
        (HeightOneSpectrum.absNorm_ne_zero w.maximalIdeal)),
    hmono.lt_iff_lt]
/-- 改写后证明该量至少为一。 -/
theorem logBd2 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {e : FinitePlace F → ℤ} (he : FinitePlaceOrderCond k e) (P : FinitePlace F) : 1 ≤ e P := by
  obtain ⟨w, π, ⟨m, hm, hP⟩, hπ, hPe⟩ := he P
  have hValueNeZero : π ≠ 0 := by
    rintro rfl
    simp [order] at hπ
  have hw : w π < 1 := (orderIff_6 w hValueNeZero).2 (by rw [hπ]; exact one_pos)
  have hlt : P (algebraMap k F π) < 1 := by
    rw [hP]
    exact pow_lt_one₀ (apply_nonneg w π) hw hm.ne'
  have h := (orderIff_6 P ((map_ne_zero _).2 hValueNeZero)).1 hlt
  rw [hPe] at h
  exact h
/-- 由one_lt_absNorm推出绝对范数的上界。 -/
theorem idealBound_3 {F : Type} [Field F] [NumberField F] (P : FinitePlace F) :
    (2 : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm P.maximalIdeal
/-- 用反证法证明Finite。 -/
theorem finitePlaceIsUnramifiedIn (hR : NumFieldFinitePlaceCond_5) {k F : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] {e : FinitePlace F → ℤ} (he : FinitePlaceOrderCond k e) : {P | 2 ≤ e P}.Finite := by
  by_contra hT
  have diffExp : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hT
    (⌈(finrank ℚ F * logRootDiscr F) / Real.log 2⌉₊ + 1)
  have hsum := hR k F s e (fun P _ => he P)
  have htermA : ∀ P ∈ s, Real.log 2 ≤ ((e P : ℝ) - 1) * Real.log
      (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    intro P hP
    have h2 : (2 : ℝ) ≤ e P := by exact_mod_cast (hs hP : 2 ≤ e P)
    have hN := Real.log_le_log two_pos (idealBound_3 P)
    nlinarith
  have hle := Finset.card_nsmul_le_sum s _ _ htermA
  rw [hcard, nsmul_eq_mul] at hle
  have hc := Nat.le_ceil ((finrank ℚ F * logRootDiscr F) / Real.log 2)
  rw [div_le_iff₀ diffExp] at hc
  push_cast at hle
  nlinarith
end ArithVariantsCond_27
open ArithVariantsCond_27 in
/-- 分情形证明ArithVariantsCond_27。 -/
theorem finitePlaceHasFiniteMulSupport_2 : ArithVariantsCond_27 := by
  intro hR k F _ _ _ _ _ d x₀ e hx0 hx1 he
  have hfin : ∀ z : F, z ≠ 0 → {P : FinitePlace F | P z ≠ 1}.Finite :=
    fun z hz => FinitePlace.hasFiniteMulSupport hz
  have hd : (d.factorial : F) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have h1 : (1 - x₀ : F) ≠ 0 := sub_ne_zero.2 (Ne.symm hx1)
  refine ((((hfin _ hd).union (hfin _ hx0)).union (hfin _ h1)).union
      (finitePlaceIsUnramifiedIn hR he)).subset ?_
  intro P hP
  simp only [Function.mem_support, factorialLog] at hP
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  split_ifs at hP with hd1Aux hc
  · right
    have hNeA : (e P : ℝ) ≠ 1 := by
      intro h
      apply hP
      rw [h]
      ring
    have h1le := logBd2 he P
    have : e P ≠ 1 := fun h => hNeA (by exact_mod_cast h)
    omega
  · left
    by_cases hx : P x₀ = 1
    · exact Or.inr (fun h => hc ⟨hx, h⟩)
    · exact Or.inl (Or.inr hx)
  · left; left; left
    exact hd1Aux
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One
namespace ArithVariantsCond_20
/-- 整理多项式得和式恒等式。 -/
private lemma valuationEqEq_64 {k : Type} [Field k] [NumberField k] {d s : ℕ} (t : Fin d → k)
    (c : Fin s → k)
    (v : Matrix (Fin s) (Fin d) k) (f : MvPolynomial (Fin d) ℚ) :
    valuationEq_9 t (fun l => ∑ b, c b * v b l) f = ∑ b, c b * valuationEq_9 t (v b) f := by
  simp only [valuationEq_9, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
/-- 分情形证明乘积的上界。 -/
private lemma valuationEqLeMin_2 {k F L ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L]
    [NumberField L] [Algebra k L] {d s e : ℕ} {x₀ : F} {v : Matrix (Fin s) (Fin d) k} {x : ι → k}
    {V : Matrix (Fin s) ι k} (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
    (C : Matrix (Fin s) (Fin s) k)
    (hSB : NumFieldAbsValCond) (hG : FinrankLinearIndependentCond_2 k d s e x₀ v x V)
    (hW : ∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) (b a : Fin s) :
    W (ψ a (val5 x₀ ((C * v) b))) ≤ (4 * d * 4 ^ d) ^ d * min (W (ψ a x₀)) (W (1 - ψ a x₀)) := by
  obtain ⟨hd, h0, h1, -, subgroupSubgroupEquiv_5, withTopAux_4⟩ := hG
  have mulLeAdd : (C * v) b = fun l => ∑ b', C b b' * v b' l := by
    ext l
    simp [Matrix.mul_apply]
  obtain ⟨γ, hγ⟩ := subgroupSubgroupEquiv_5 (C b)
  rw [← mulLeAdd] at hγ
  let w : AbsoluteValue F ℝ := W.1.comp (ψ a).toRingHom.injective
  have hw : ∀ z, w z = W (ψ a z) := fun z => rfl
  let τ : F →+* ℂ := W.embedding.comp (ψ a).toRingHom
  have hτ : ∀ z, w z = ‖τ z‖ := fun z => by
    rw [hw]
    exact (InfinitePlace.norm_embedding_eq W (ψ a z)).symm
  have diffExp : ∀ f ∈ rangeCoeffSymbols (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      w (algebraMap k F (valuationEq_9 (lmulCharpoly k d x₀) ((C * v) b) f)) ≤ 1 := by
    intro f hf
    by_cases hz : MvPolynomial.aeval (lmulCharpoly k d x₀) f = 0
    · simp [valuationEq_9, hz]
    obtain ⟨l, -, hV⟩ := withTopAux_4 f hf hz
    have hsum : valuationEq_9 (lmulCharpoly k d x₀) ((C * v) b) f = (C * V) b l / x l := by
      rw [mulLeAdd, valuationEqEq_64]
      simp only [← hV, Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
    rw [hsum, hw, AlgHom.commutes]
    exact hW b l
  have hfac : max 1 (w (d.factorial : F))⁻¹ = 1 := by
    rw [hτ, map_natCast, Complex.norm_natCast]
    exact max_eq_left (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos d)))
  have key := (hSB k F w d x₀ ((C * v) b) γ hd h0 h1 hγ (Or.inr ⟨τ, hτ⟩) diffExp).1
  rw [hfac, mul_one, hw, hw, hw, map_sub, map_one] at key
  exact key
end ArithVariantsCond_20
open ArithVariantsCond_20 in
/-- 改写后证明ArithVariantsCond_20。 -/
theorem embeddingMapMatrix : ArithVariantsCond_20 := by
  intro hSB skelAux_2 k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ W C hG hW
  have hK : (0 : ℝ) ≤ (4 * d * 4 ^ d) ^ d := by positivity
  have hdetAux := skelAux_2 s ((W.embedding).mapMatrix (Matrix.of fun b a => ψ a (val5 x₀ ((C * v) b))))
    ((4 * d * 4 ^ d) ^ d) (fun a => min (W (ψ a x₀)) (W (1 - ψ a x₀))) hK fun b a => by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
          InfinitePlace.norm_embedding_eq]
      exact valuationEqLeMin_2 ψ W C hSB hG hW b a
  rw [← RingHom.map_det, InfinitePlace.norm_embedding_eq, ← pow_mul] at hdetAux
  exact hdetAux
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField Module Arithmetic.One
namespace ArithVariantsCond_21
variable {k : Type} [Field k] {d s : ℕ}
/-- 逐点验证乘积恒等式。 -/
theorem mulEqSum_8 (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
/-- 化简后证明乘积恒等式。 -/
theorem mulEqSum_6 {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k)
    (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]
variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]
/-- 整理多项式得赋值恒等式。 -/
theorem valuationEqEq_29 (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k)
    (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    valuationEq_9 t ((C * v) b) f = ∑ b', C b b' * valuationEq_9 t (v b') f := by
  simp only [valuationEq_9, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring
/-- 改写后证明LiesOver。 -/
theorem eqZeroOrPosHm {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : NumFieldFinitePlaceCond_11)
    (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ)
    (hW : BGtAdmSub (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : LiesOver P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : BGtAdmSub (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩
end ArithVariantsCond_21
open ArithVariantsCond_21 in
/-- 改写后证明ArithVariantsCond_21。 -/
theorem logHentry : ArithVariantsCond_21 := by
  intro skelAux_2 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ logA W w P m C hG lamAux_84 hW hψ hOneEqBy
  obtain ⟨-, -, -, -, subgroupSubgroupEquiv_5, withTopAux_4⟩ := hG
  have hentry : ∀ b a, P a (val5 x₀ ((C * v) b)) ≤
      Real.exp (logA (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, hclAux⟩ := hOneEqBy b
    refine lamAux_84 (P a) w ((C * v) b) c e (eqZeroOrPosHm hB (ψ a) W w (P a) (m a) hW (hψ a))
        (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := subgroupSubgroupEquiv_5 fun b' => t * C b b'
      exact ⟨γ, by rwa [mulEqSum_8]⟩
    · intro f hf rEqZero
      obtain ⟨l, hxl, hVl⟩ := withTopAux_4 f hf rEqZero
      have h1 : (C * V) b l / x l = valuationEq_9 (lmulCharpoly k d x₀) ((C * v) b) f := by
        rw [mulEqSum_6, valuationEqEq_29]
        simp only [hVl]
      have h2 := hclAux l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine skelAux_2 L W.val s (Matrix.of fun b a => ψ a (val5 x₀ ((C * v) b)))
    (fun a => (Real.exp (logA (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (val5 x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField
namespace FAux_3
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明绝对范数恒等式。 -/
theorem idealEq_11 (P : FinitePlace F) {z : F} (hz : z ≠ 0) :
    P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) := by
  have h0 : P.maximalIdeal.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).mpr hz
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, order, neg_neg]
  simp
/-- 由整数约束推出绝对范数的上界。 -/
theorem idealStrictBound (P : FinitePlace F) : (1 : ℝ) < Ideal.absNorm P.maximalIdeal.asIdeal := by
  have h1 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact P.maximalIdeal.isPrime.ne_top
  have h0 : Ideal.absNorm P.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact P.maximalIdeal.ne_bot
  exact_mod_cast (by omega : 1 < Ideal.absNorm P.maximalIdeal.asIdeal)
/-- 分情形证明绝对范数的上界。 -/
theorem idealBound_23 (P : FinitePlace F) {y z : F} (hz : z ≠ 0) (h : P y < P z) :
    P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z := by
  by_cases hy : y = 0
  · rw [hy, map_zero, zero_mul]
    exact apply_nonneg P z
  have hN := idealStrictBound P
  rw [idealEq_11 P hz, idealEq_11 P hy] at h ⊢
  have hlt := (zpow_lt_zpow_iff_right₀ hN).mp h
  calc (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y) * Ideal.absNorm
        P.maximalIdeal.asIdeal
      = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P y + 1) := by
        rw [zpow_add_one₀ (by positivity)]
    _ ≤ (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z) :=
        zpow_le_zpow_right₀ hN.le (by omega)
end FAux_3
/-- 由hz推出FAux_3。 -/
theorem idealEqIdealBound : FAux_3 :=
  fun _ _ _ P => ⟨fun _ hz => FAux_3.idealEq_11 P hz, fun _ _ hz h =>
      FAux_3.idealBound_23 P hz h⟩
end Arithmetic.RelativeForm
end
end

/- P.M92762 -/
/- 控制消元所需的次数和系数的增长。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm
open Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra (coeAevalEqEval)
open Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra.PrimeWittVectorCond (aevalEq_15 algebraMapEqMvPoly algebraMapGt_3)
open Arithmetic.Variants.PrAxioms.UniformEffectiveAlgebra.TrailingCoeffNonzeroIffNonzeroTheory (pderivMapMvPolyGt filterUniv
  arithmeticOne)
open Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCond (subst)
open AbcStatement (ht)
open Height
namespace ArithRelativeFormCond_6
/-- 逐点定义powerSeriesHahnSeries。 -/
def powerSeriesHahnSeries (k : Type) [Field k] : PowerSeries k ≃+* (HahnSeries.ofPowerSeries ℤ k).range :=
  RingEquiv.ofBijective (HahnSeries.ofPowerSeries ℤ k).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩
/-- 由ofPowerSeries构造pointLaurentSeries。 -/
def pointLaurentSeries (k : Type) [Field k] : PtA (LaurentSeries k) k where
  A := (HahnSeries.ofPowerSeries ℤ k).range
  φ := PowerSeries.constantCoeff.comp (powerSeriesHahnSeries k).symm.toRingHom
variable {k : Type} [Field k]
/-- 改写后证明属于pointLaurentSeries。 -/
theorem hahnSeriesEqPowerSeries_3 (f : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k f ∈ (pointLaurentSeries k).A ∧
      (pointLaurentSeries k).val (HahnSeries.ofPowerSeries ℤ k f) = PowerSeries.constantCoeff f := by
  have hm : HahnSeries.ofPowerSeries ℤ k f ∈ (pointLaurentSeries k).A := ⟨f, rfl⟩
  refine ⟨hm, ?_⟩
  have he : (⟨_, hm⟩ : (pointLaurentSeries k).A) = powerSeriesHahnSeries k f := rfl
  simp only [PtA.val, hm, ↓reduceDIte]
  rw [he]
  change PowerSeries.constantCoeff ((powerSeriesHahnSeries k).symm (powerSeriesHahnSeries k f)) = _
  rw [RingEquiv.symm_apply_apply]
/-- 改写后证明属于pointLaurentSeries。 -/
theorem algebraMapEqR_2 (r : k) :
    algebraMap k (LaurentSeries k) r ∈ (pointLaurentSeries k).A ∧
      (pointLaurentSeries k).val (algebraMap k (LaurentSeries k) r) = r := by
  have h : algebraMap k (LaurentSeries k) r = HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) := by
    rw [HahnSeries.ofPowerSeries_C]
    exact LaurentSeries.algebraMap_apply k r
  rw [h]
  simpa using hahnSeriesEqPowerSeries_3 (PowerSeries.C r)
/-- 用归纳法证明求值恒等式。 -/
theorem aevalEq_307 {ι R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (ψ : S →+* T) (hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R T r)
    (x : ι → S) (q : MvPolynomial ι R) :
    ψ (aeval x q) = aeval (ψ ∘ x) q := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [hψ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]
/-- 改写后证明ofPowerSeries恒等式。 -/
theorem hahnSeriesEqAlgebraMap_2 (r : k) :
    HahnSeries.ofPowerSeries ℤ k (algebraMap k (PowerSeries k) r) =
      algebraMap k (LaurentSeries k) r := by
  change HahnSeries.ofPowerSeries ℤ k (PowerSeries.C r) = _
  rw [HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply]
/-- 由整数约束推出和式的上界。 -/
theorem addBound_374 {b : ℕ} {G G' : ℕ → ℕ} (h : SubIffFam.MatIsSymmCases b G G') (x : ℕ) : G x + 1 ≤ G' x := by
  obtain ⟨⟨_, hcastAux⟩, h9Aux⟩ := h
  have hlt : ∀ y, y + 2 ≤ G y := fun y => by
    have h1 := hcastAux y
    have h2 : b + y + 2 ≤ (b + y + 2) ^ (b + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    simp only [arithmeticAux] at h1
    omega
  have hidAux : id ≤ G := fun y => by have := hlt y; simp only [id]; omega
  have pointsAux_17 : G^[2] x ≤ G^[9] x := by
    rw [show 9 = 7 + 2 from rfl, Function.iterate_add_apply]
    exact Function.id_le_iterate_of_id_le hidAux 7 _
  have h2 : G^[2] x = G (G x) := rfl
  have := hlt (G x)
  have := h9Aux x
  omega
/-- 整理多项式得和式为零。 -/
theorem aevalEqZero_60 {d : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    {v : Matrix (Fin 𝓛.s) (Fin d) k} (hvAux : UnivDerivationCond 𝓛 c a v) (c' : Fin 𝓛.s → k) :
    ∀ i ∉ Finset.univ.map 𝓛.e,
      ∑ l, (∑ b, c' b * v b l) * aeval a (pderiv l (subst c (𝓛.R i))) = 0 := by
  intro i hi
  have hD : ∀ l, aeval a (pderiv l (subst c (𝓛.R i))) = derivationAux_2 c a (pderiv (.inr l) (𝓛.R i)) := by
    intro l
    rw [Arithmetic.One.pderivEqAeval_2, aevalEq_15]
    rfl
  simp_rw [hD, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have h := hvAux.2 b i hi
  calc ∑ l, c' b * v b l * derivationAux_2 c a (pderiv (.inr l) (𝓛.R i))
      = c' b * ∑ l, derivationAux_2 c a (pderiv (.inr l) (𝓛.R i)) * v b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ = 0 := by rw [h, mul_zero]
/-- 逐点验证MvPolyAevalCond_2。 -/
theorem heightAux_17 {b : ℕ} {G G' : ℕ → ℕ} (hstepA : SubIffFam.MatIsSymmCases b G G')
    (hetale : CharZeroMvPolyCond_4 b G)
    [NumberField k] {d g : ℕ} {𝓛 : IsAlgClosedCharZeroCond_2 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hdb : d ≤ b)
    (hsize : 𝓛.CardAbs g) (ofPowerSeriesAux : LamAevalCond 𝓛 c a) (γ : Fin d → PowerSeries k)
    (hγ : ∀ l, PowerSeries.coeff 0 (γ l) = a l)
    (hzeroA : ∀ i ∉ Finset.univ.map 𝓛.e, aeval γ (subst c (𝓛.R i)) = 0)
    {f : MvPolynomial (Fin d) ℤ}
    (hf : BddDegA g f) (hfaAux : aeval a f = 0) (hAevalNeZero_6 : aeval γ f ≠ 0) :
    MvPolyAevalCond_2 (G' g) (G' g * height c) (a ∘ 𝓛.e) := by
  classical
  have : CharZero (LaurentSeries k) := charZero_of_injective_algebraMap (algebraMap k _).injective
  let : Algebra ℤ (LaurentSeries k) := Ring.toIntAlgebra _
  set ψ := HahnSeries.ofPowerSeries ℤ k with hDerivativeEqPow
  have hψ : ∀ r : k, ψ (algebraMap k (PowerSeries k) r) = algebraMap k (LaurentSeries k) r :=
    hahnSeriesEqAlgebraMap_2
  have hAlgebraMapEq_148 : ∀ r : ℤ, ψ (algebraMap ℤ (PowerSeries k) r) = algebraMap ℤ (LaurentSeries k) r := by
    intro r
    simp
  set x' : Fin d → LaurentSeries k := ψ ∘ γ with truncateAux_7
  have hx' : ∀ l, x' l ∈ (pointLaurentSeries k).A ∧ (pointLaurentSeries k).val (x' l) = a l := fun l => by
    rw [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hahnSeriesEqPowerSeries_3 (γ l)
  have key : ∀ Q : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ,
      aeval x' (subst c Q) = aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') Q := by
    intro Q
    have h := aevalEq_15 (algebraMap k (LaurentSeries k) ∘ c) x' Q
    rw [algebraMapEqMvPoly, aeval_map_algebraMap] at h
    exact h
  have hzero' : ∀ i ∉ Finset.univ.map 𝓛.e,
      aeval (Sum.elim (algebraMap k (LaurentSeries k) ∘ c) x') (𝓛.R i) = 0 := fun i hi => by
    have h := congrArg ψ (hzeroA i hi)
    rw [map_zero, aevalEq_307 ψ hψ] at h
    rw [← key]
    exact h
  have het : AevalPderivCond (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) x' :=
    pderivMapMvPolyGt _ c 𝓛.R x'
      (algebraMapGt_3 (pointLaurentSeries k) c 𝓛.R a x' algebraMapEqR_2 hx' hzero' ofPowerSeriesAux)
  have hcard : Fintype.card (Fin d) ≤ 2 * b := by rw [Fintype.card_fin]; omega
  obtain ⟨P, hPb, hP0, hMvPolyEq_21⟩ := hetale g k (LaurentSeries k) 𝓛.γ (Fin d) c
    (Finset.univ.map 𝓛.e) 𝓛.R (rename Sum.inr f) x' hcard hsize.2.1
    (MvPolyBddDegreeCond.boundedDegreeRename hf Sum.inr) het
  have hy : aeval x' (subst c (rename Sum.inr f)) = ψ (aeval γ f) := by
    rw [key, aeval_rename, Sum.elim_comp_inr, aevalEq_307 ψ hAlgebraMapEq_148]
  rw [hy] at hMvPolyEq_21
  have hyA := hahnSeriesEqPowerSeries_3 (aeval γ f)
  have hyv : (pointLaurentSeries k).val (ψ (aeval γ f)) = 0 := by
    rw [hyA.2, aevalEq_307 (R := ℤ) (S := PowerSeries k) (T := k)
      PowerSeries.constantCoeff (fun r => by simp)]
    have hca : PowerSeries.constantCoeff ∘ γ = a := funext fun l => by
      simp [← hγ l, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [hca]
    exact hfaAux
  have hy0 : ψ (aeval γ f) ≠ 0 := fun h0 =>
    hAevalNeZero_6 (HahnSeries.ofPowerSeries_injective (h0.trans (map_zero ψ).symm))
  have hrel := filterUniv coeAevalEqEval (pointLaurentSeries k) algebraMapEqR_2
    𝓛.e c P hPb hP0 x' a hx' hyA.1 hy0 hyv hMvPolyEq_21
  have hS : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => by
    simp only [ht]
    exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hPolyDvdG := addBound_374 hstepA g
  have hG : (G g : ℝ) + 1 ≤ G' g := by exact_mod_cast hPolyDvdG
  refine arithmeticOne hrel (by omega) ?_
  calc ((G g : ℝ) + 1) * (1 + ∑ j, ht (c j)) ≤ G' g * (1 + ∑ j, ht (c j)) :=
        mul_le_mul_of_nonneg_right hG (by linarith)
    _ = G' g * height c := rfl
end ArithRelativeFormCond_6
open ArithRelativeFormCond_6 in
/-- 用反证法证明该结论。 -/
theorem inlInr_28 : ArithRelativeFormCond_6 := by
  intro lmulCharpoly_4 b G G' hstepA _ hetale k _ _ d g N 𝓛 c a v ξ hdb hsize ofPowerSeriesAux htan hξ
  classical
  by_cases hrel : MvPolyAevalCond_2 (G' g) (G' g * height c) (a ∘ 𝓛.e)
  · exact Or.inl hrel
  refine Or.inr fun c' => ?_
  obtain ⟨γ, hγ, hzeroA⟩ := lmulCharpoly_4 k (Fin d) (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
    (fun l => ∑ b, c' b * v b l) ofPowerSeriesAux (aevalEqZero_60 htan c')
  refine ⟨γ, hγ, fun i hi => ?_⟩
  by_contra hNeA
  exact hrel (heightAux_17 hstepA hetale hdb hsize ofPowerSeriesAux γ (fun l => (hγ l).1) hzeroA (hξ i)
    hi hNeA)
end Arithmetic.RelativeForm
end
end
