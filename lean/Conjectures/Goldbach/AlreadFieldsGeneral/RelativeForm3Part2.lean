import Conjectures.Goldbach.AlreadFieldsGeneral.RelativeForm2

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M61438 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One Arithmetic.V.EffectiveForm.PolyBounds
open Fintype (card)
open Arithmetic.VariantsCore.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixCond_11
variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : EliminationChart σ r} {c₀ : 𝓛.γ → F}
  {𝒩 : NameKind σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}
/-- 由ArHyperbolicCarrier构造MatrixCondCarrier。 -/
abbrev MatrixCondCarrier (𝓛 : EliminationChart σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)
/-- 由Sum.elim构造finrankEqLogHeight。 -/
def finrankEqLogHeight (𝓛 : EliminationChart σ r) {S : Type} (d : 𝓛.γ → S) (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' S)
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
    2 * (2 + 1) ≤ arithVariants N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ arithVariants N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ arithVariants N g W D l' := by
  unfold arithVariants arithVariants_2
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega
variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}
/-- 由整数约束推出维数恒等式。 -/
theorem transfer (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBoundedDegreeCond_3 (arithVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (MatrixCondCarrier 𝓛 s r' Ξ) ℤ} (hP : BddDegA b P) (hQ : BddDegA b Q)
    (hb : 2 * (b + 1) ≤ arithVariants (card σ + r) g W D l')
    (h0 : aeval (finrankEqLogHeight 𝓛 c₀ (arithRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (finrankEqLogHeight 𝓛 c₀ (arithRelativeForm 𝒩.ε x V A ν) (q ∘ nm)) Q) :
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
/-- 逐点定义valueEq。 -/
def valueEq {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → MatrixCondCarrier 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))
omit [Fintype σ] [DecidableEq σ] in
/-- 逐点验证维数恒等式。 -/
theorem aevalEqDerivation_2 {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (finrankEqLogHeight 𝓛 d w t) (rename (valueEq j) P) = evalAt d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)
/-- 化简后证明乘积恒等式。 -/
theorem evalE3 (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBoundedDegreeCond_3 (arithVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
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
      · simp [finrankEqLogHeight, evalEqUniv, arithRelativeForm, h.point.dual, hab, this]
      · simp [finrankEqLogHeight, evalEqUniv, arithRelativeForm, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [finrankEqLogHeight, evalEqUniv] using h1
/-- 清分母后证明和式为零。 -/
theorem tangentCore (h : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : MvPolyBoundedDegreeCond_3 (arithVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : BddDegA g R) (col : κ → ArHyperbolicCarrier (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, evalAt c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, evalEqUniv (arithRelativeForm 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, evalAt c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * evalEqUniv (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : PrimeSubfieldCond (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (finrankEqLogHeight 𝓛 d w t) (∑ l, rename (valueEq (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, evalAt d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * evalEqUniv w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aevalEqDerivation_2]
    rfl
  have hB := boundedDegreeMembership_2 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    boundedDegree_3 (boundedDegreeRename (boundedDegreeMvPoly_5 hR (.inr l))
        (valueEq (s := s) (r' := r') (Ξ := Ξ) j))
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
    (hI : MvPolyBoundedDegreeCond_3 (arithVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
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
  · exact MatrixCond_11.tangentCore h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact MatrixCond_11.tangentCore h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.cAux a).1 i) fun _ => rfl
  · exact MatrixCond_11.tangentCore h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact MatrixCond_11.tangentCore h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.cAux a).2 i hi) fun _ => rfl
end Arithmetic.RelativeForm.BinGauss
end
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.VariantsCore.PrAxioms.MatFld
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
    aeval x (subst c P) = evalAt c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = evalAt c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAt]
    · rintro (k | l) <;> simp [evalAt]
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
theorem elimInl_2 : RelativeInequalityAtBoundedDegree := by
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
open Arithmetic.VariantsCore.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace MatrixCondCond_4
/-- 改写后证明evalAt恒等式。 -/
private theorem derivationEqAeval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalAt c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl
/-- 逐点定义zMod8。 -/
private def zMod8 {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)
/-- 逐点验证Sum.elim。 -/
private theorem elimSym (hB : PolyBounds) (hIQ : NumDenCond) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (algMapA : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hXEq_9 : q ∘ co = x)
    (hsym : ∀ f, BddDegA e (num f) ∧ BddDegA e (den f) ∧ evalAt (Sum.elim algMapA c') x (den f) ≠ 0 ∧
      evalAt (Sum.elim algMapA c') x (den f) * q (sym f) = evalAt (Sum.elim algMapA c') x (num f))
    (hunit : ∀ f, IsUnit (evalAt cS (v ∘ co) (den f)) ∧
      v (sym f) * evalAt cS (v ∘ co) (den f) = evalAt cS (v ∘ co) (num f))
    (cardAux_136 : ∀ h, BddDegA (2 * (m + 1) * (card Ψ * e + 1)) h → evalAt (Sum.elim algMapA c') x h = 0 →
      evalAt cS (v ∘ co) h = 0) :
    MvPolyBoundedDegreeCond_3 m (Sum.elim algMapA (q ∘ Sum.elim co sym))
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
private theorem nameEq_2 (hB : PolyBounds) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : EliminationChart σ r} {c₀ : 𝓛.γ → F} {𝒩 : NameKind σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (elimSym_2 : MatrixClassesData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hXEq_9 : q ∘ co = x)
    (cardAux_136 : MvPolyBoundedDegreeCond_3 (arithVariants (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := arithVariants (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, arithVariants]; omega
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
  have hElimSymEq := elimSym hB hIQ (arithVariants (card σ + r) g W D l') e c₀ c' x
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
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm.BinGauss
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SubIffFam Arithmetic.One
open Arithmetic.V.CardLeIndep.TopologicalSpaceENNRealCond (subst)
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.V.MvPolyPolyRootClsData (evalEqZero_4)
open Fintype (card)
open Arithmetic.VariantsCore.PrAxioms.MatFld
variable {F : Type} [Field F]
namespace ArithVariantsCond_2
/-- 由h.1.trans推出BddDegA。 -/
private theorem boundedDegree {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : BddDegA g P)
    (hg : g ≤ g') :
    BddDegA g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 化简后证明evalAt恒等式。 -/
private theorem derivationEqAeval {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x P = aeval (Sum.elim c x) P := by
  simp [evalAt, aeval_def, algebraMap_int_eq]
/-- 化简后证明求值恒等式。 -/
private theorem aevalEq_15 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = evalAt c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = evalAt c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAt]
    · rintro (k | l) <;> simp [evalAt]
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
      else evalAt c y (pderiv (.inr j) (R i))).det ≠ 0 := by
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
    (Matrix.of fun i j => Sum.elim ((arithRelativeForm ε x V A ν).A (.inl i))
        ((arithRelativeForm ε x V A ν).ν (.inl i))
      (span j)).det ≠ 0 := by
  have hM : (Matrix.of fun i j => Sum.elim ((arithRelativeForm ε x V A ν).A (.inl i))
      ((arithRelativeForm ε x V A ν).ν (.inl i))
      (span j)) = Matrix.of fun i j => (x (.inl i))⁻¹ *
        Sum.elim (fun a => A a (.inl i)) (fun b => ν b (.inl i)) (span j) := by
    ext i j
    simp only [Matrix.of_apply]
    rcases span j with a | b <;> simp [arithRelativeForm, div_eq_inv_mul]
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
section EtaleCoordinates
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : EtaleCoordinates σ s s' r)
omit [Fintype σ] [DecidableEq σ] in
/-- 化简后证明κ.polyAux_2恒等式。 -/
private theorem polyEq (i : ℕ) : κ.polyAux_2 i = 0 ∨ κ.polyAux_2 i = 1 := by
  unfold EtaleCoordinates.polyAux_2
  split_ifs <;> simp
omit [Fintype σ] in
/-- 化简后证明κ.evalE2非零。 -/
private theorem evalEqNeZero_5 [CharZero F] {W : ℕ} (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' F)
    (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.RegularCore z W) (i : LeadCarrier (σ ⊕ Fin r) r' r) : (κ.evalE2 z i).2.1 ≠ 0 := by
  obtain ⟨-, hb, hp⟩ := hκ
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
    simp [EtaleCoordinates.evalE2, hx, hb.ne_zero, (hp _).ne_zero]
  split_ifs <;> simp [(hp _).ne_zero]
/-- 化简后证明κ.mvP4不等。 -/
private theorem prodNeZero_2 {D W l' : ℕ} (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' F) (hx : ∀ l, z.x l ≠ 0)
    (hκ : κ.RegularCore z W) : (κ.mvP4 z D W l').1 ≠ 0 ∧ (κ.mvP4 z D W l').2.1 ≠ 0 := by
  obtain ⟨-, -, hp⟩ := hκ
  simp [EtaleCoordinates.mvP4, Finset.prod_ne_zero_iff, hx, (hp _).ne_zero]
omit [Fintype σ] in
/-- 由整数约束推出和式的上界。 -/
private theorem evalEqLeAdd {W : ℕ} {S : Type} [CommRing S] (z : PrimeSubfieldCond (σ ⊕ Fin r) s s' r' S)
    (hL : κ.ShiftCond W) (i : LeadCarrier (σ ⊕ Fin r) r' r) :
    (κ.evalE2 z i).2.2.1.natAbs + (κ.evalE2 z i).2.2.2.natAbs ≤ W + 2 := by
  have he := hL.1
  rcases i with (((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j) <;>
      simp only [EtaleCoordinates.evalE2, EtaleCoordinates.polyAux_2] <;>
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
    unfold EtaleCoordinates.valuationEqOne_2
    generalize κ.kind = k
    fin_cases k <;> simp; omega
  have hDW : (card σ + r) * D ≤ (card σ + r) * W := Nat.mul_le_mul_left _ hD
  have h1 : (κ.mvP4 z D W l').2.2.1.natAbs ≤ l' + κ.valuationEqOne_2 D W := by
    simp only [EtaleCoordinates.mvP4]
    rcases polyEq κ (s + r) with h | h <;> rcases polyEq κ s with h' | h' <;>
        simp [h, h'] <;> omega
  have h2 : (κ.mvP4 z D W l').2.2.2.natAbs = (card σ + r) * (D + 1) := by
    simp only [EtaleCoordinates.mvP4, Int.natAbs_neg, Int.natAbs_natCast, Fintype.card_sum, Fintype.card_fin]
  rw [h2]
  nlinarith
end EtaleCoordinates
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
    (h₀ : g₀ ≤ arithAux a g) : g₀ ≤ G' g ∧ G g₀ ≤ G' g ∧ G g₀ * (g + 1) ≤ G' g := by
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
private theorem arithOne {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ}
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
  intro hC hMidE hSB locAux_62 hFLeM_2 branchAux_26 hB hF a G G' stepsAux hM F _ _ σ γ' _ _ _ s r r' δ g D W l' 𝓛 c₀ ε c' x
      V A ν Λ h0 hsr hr'
    hl' hD hW hsize hγ' hc' hdegAux isInt181 hN hν
  classical
  have hσ : card σ = s := by simpa using (Fintype.card_congr ε).symm
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  obtain ⟨hb1, hb2, coeffAux_53, realAux_35, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB⟩ :=
      branchAux_26 a g (card σ + r) 𝓛.s W D l' (by omega) (by omega) hW hD hl'
  set g₀ := arithVariants_6 a g
  obtain ⟨hg₀, hLeRflEq_5, hHgmem_4⟩ := rankLePow hF stepsAux hVAddEqB
  have hΛ : 0 ≤ Λ := by
    obtain ⟨m, -, h, -⟩ := hN.2.2
    exact (modularCard.valueNonneg_7 m).trans h
  have hFinrankEq : ∀ y : F, 0 ≤ AbcStatement.ht y := fun y =>
    div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)
  have carrier15 : 0 ≤ heightCore c₀ := by
    unfold heightCore
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hFinrankEq (c₀ k)
    linarith
  have hsum : 1 + ∑ k, AbcStatement.ht (Sum.elim c₀ c' k) = heightCore c₀ + ∑ k, AbcStatement.ht (c' k) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, heightCore]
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
  have hCardEq_6 : card P ≤ arithVariants_5 (card σ + r) 𝓛.s W := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    exact hCardEqCardFilterLe
  have hq : ∀ f : P, ∃ n d : MvPolynomial ((𝓛.γ ⊕ γ') ⊕ (σ ⊕ Fin r)) ℤ,
      BddDegA (arithVariants_4 (card σ + r) g W D l') n ∧ BddDegA (arithVariants_4 (card σ + r) g W D l') d ∧
        evalAt (Sum.elim c₀ c') x d ≠ 0 ∧
          evalAt (Sum.elim c₀ c') x d * f = evalAt (Sum.elim c₀ c') x n := by
    intro f
    obtain ⟨n, d, hn, hd, hd0Aux, hnd⟩ := hHgmem_3 f.1 f.2
    exact ⟨n, d, hn, hd, by rwa [derivationEqAeval], by
        rw [derivationEqAeval, derivationEqAeval]; exact hnd⟩
  choose num den hnum hden hden0Core hnd using hq
  have hNumNeRatFunc : ∀ f : P, evalAt (Sum.elim c₀ c') x (num f) ≠ 0 := fun f => by
    rw [← hnd f]
    exact mul_ne_zero (hden0Core f) f.2.1
  have hCombEq := hC σ γ' r g 𝓛 c' x V A hsize isInt181
  have hMLeP := hM g₀ 𝓛.s F (𝓛.γ ⊕ γ') (σ ⊕ Fin r) P (Sum.elim c₀ c')
      (𝓛.e.trans Function.Embedding.inl)
    (mvPolyAux_104 𝓛 γ') num den x h0 (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    (by have := hsize.1; simp only [Fintype.card_sum]; omega)
        (fun i => boundedDegree (hCombEq.1 i) (by omega))
    hCombEq.2 isInt181.ne_zero (fun f => ⟨boundedDegree (hnum f) hb2, boundedDegree (hden f) hb2, hNumNeRatFunc f,
        hden0Core f⟩)
  rcases hMLeP with hrel | ⟨hSym_4, Φ, rootChainTop, hSubalgebraEqDen, 𝓜, countableMvPolynomial, hMMembership_2, ϑ, v, co, sym, hAddBound_21, hVal, hEvalGtElim, hcoAux, hSym_5, hallAux⟩
  · left
    refine arithOne hrel hLeRflEq_5 ?_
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
    apply mul_left_cancel₀ (hden0Core f)
    rw [mul_comm, h, hnd f]
  let z := arithRelativeForm ε x V A ν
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
  have hmem : ∀ κ : EtaleCoordinates σ s 𝓛.s r, κ.RegularCore z W → ∀ y : F, y ≠ 0 →
      (y = κ.algMap z ∨ (∃ i, y = κ.mvPolyAux_31 z i) ∨ y = (κ.mvP4 z D W l').1 / (κ.mvP4 z D W l').2.1 ∨
        ∃ i, y = (κ.evalE2 z i).1 / (κ.evalE2 z i).2.1) → y ∈ P :=
    fun κ hκ y hy h => ⟨hy, Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, hκ, h⟩)))⟩
  have hEtaleCoordinatesEq : {κ : EtaleCoordinates σ s 𝓛.s r | κ.RegularCore z W}.Finite :=
    (locAux_62 σ s 𝓛.s r W).1.subset fun κ hκ => hκ.1
  let ψ := ↥{κ : EtaleCoordinates σ s 𝓛.s r | κ.RegularCore z W}
  let hIsIntegralEqSubtype : Fintype ψ := hEtaleCoordinatesEq.fintype
  have hgmem : ∀ κ : ψ, (κ.1.mvP4 z D W l').1 / (κ.1.mvP4 z D W l').2.1 ∈ P := fun κ =>
    hmem κ.1 κ.2 _ (div_ne_zero (prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2).1
      (prodNeZero_2 (D := D) (l' := l') κ.1 z hx κ.2).2) (Or.inr (Or.inr (Or.inl rfl)))
  have hSubmEq_11 : ∀ (κ : ψ) i, (κ.1.evalE2 z i).1 ≠ 0 → (κ.1.evalE2 z i).1 / (κ.1.evalE2 z i).2.1 ∈ P :=
    fun κ i h => hmem κ.1 κ.2 _ (div_ne_zero h (evalEqNeZero_5 κ.1 z hx κ.2 i))
        (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  let 𝒞 : WittVectorData Φ (Bool × Bool) ψ (LeadCarrier (σ ⊕ Fin r) r' r) :=
    ⟨fun κ => (sym ⟨_, hgmem κ⟩, Pi.single (false, κ.1.real) (κ.1.mvP4 z D W l').2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.mvP4 z D W l').2.2.2),
      fun κ i => if h : (κ.1.evalE2 z i).1 = 0 then none else
        some (sym ⟨_, hSubmEq_11 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.evalE2 z i).2.2.1 +
          Pi.single (true, κ.1.real) (κ.1.evalE2 z i).2.2.2)⟩
  let 𝒩 : NameKind σ s 𝓛.s r r' Φ ψ := ⟨ε, z.map matA57, span, fun κ => κ.1, 𝒞⟩
  have hz : ∀ (κ : ψ) i, (κ.1.evalE2 z i).1 = 0 → 𝒩.classes.z κ i = none :=
      fun κ i h => dite_eq_left h
  have hz' : ∀ (κ : ψ) i (h : (κ.1.evalE2 z i).1 ≠ 0), 𝒩.classes.z κ i =
      some (sym ⟨_, hSubmEq_11 κ i h⟩, Pi.single (false, κ.1.real) (κ.1.evalE2 z i).2.2.1 +
        Pi.single (true, κ.1.real) (κ.1.evalE2 z i).2.2.2) := fun κ i h => dite_eq_right h
  have hCardEqStep : 𝒩.name.map (fun o => o.elim 0 v) = arithRelativeForm ε x V A ν :=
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
            change (κ.1.evalE2 z i).2.1 * v (sym ⟨_, hSubmEq_11 κ i h⟩) = (κ.1.evalE2 z i).1
            rw [hvAux]
            exact mul_div_cancel₀ _ (evalEqNeZero_5 κ.1 z hx κ.2 i) }
  refine ⟨hSym_4, Φ, ψ, rootChainTop, hSubalgebraEqDen, hIsIntegralEqSubtype, 𝓜, evalEqZero_4 countableMvPolynomial, countableMvPolynomial, hMMembership_2 ∘ Sum.inl, 𝒩, ϑ, v, isAdmissibleAux_4 hVal hLeRflEq_5,
      ?_, hsatAux,
    ?_, ?_, hEvalGtElim, ?_, hCardEqStep, fun κ hκ => ⟨⟨κ, hκ⟩, rfl⟩⟩
  ·
    refine ⟨?_, fun κ j => ⟨?_, fun i μ hμ => ?_⟩⟩
    · have hψ : card ψ ≤ arithVariants_3 (card σ + r) 𝓛.s W := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact (Set.ncard_le_ncard (s := {κ : EtaleCoordinates σ s 𝓛.s r | κ.RegularCore z W})
          (fun κ hκ => hκ.1) (locAux_62 σ s 𝓛.s r W).1).trans (locAux_62 σ s 𝓛.s r W).2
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
    have hbound : 2 * (arithVariants (card σ + r) g W D l' + 1) *
        (card P * arithVariants_4 (card σ + r) g W D l' + 1) ≤ g₀ :=
      le_trans (by gcongr) coeffAux_53
    exact hFLeM_2 σ γ' hSym_4 Φ ψ P s r r' δ g (arithVariants_4 (card σ + r) g W D l') W D l' 𝓛 𝒩 𝓜
        (evalEqZero_4 countableMvPolynomial) c' hMMembership_2 x V A ν
      v num den co sym hVal.1 hcoAux hElimEq_2 (fun f =>
          ⟨hnum f, hden f, hden0Core f, by rw [hvAux]; exact hnd f⟩)
      S c'' T Θ v' hAevalCondEq hpt' (fun i => congrFun hT i) hq'
          (fun h hh h0 => cardAux_136 h (boundedDegree hh hbound) h0)
  ·
    intro f
    refine (hSym_5 f).trans ?_
    rw [hsum]
    exact addLePow5 carrier15 hΛ (Finset.sum_nonneg fun l _ => hFinrankEq (x l)) hAbcStatementEq hHgmem_4
end Arithmetic.RelativeForm.BinGauss
end
end

/- P.M29182 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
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
  have hfkCore : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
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
        have hPolyGtAlgebraMap : (0 : ℝ) < W.mult := Nat.cast_pos.2 W.mult_pos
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
theorem finitePlaceIsUnramifiedIn (hR : NumberFieldFinitePlaceCond_5) {k F : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] {e : FinitePlace F → ℤ} (he : FinitePlaceOrderCond k e) : {P | 2 ≤ e P}.Finite := by
  by_contra hT
  have diffExp : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hT
    (⌈(finrank ℚ F * logRootDiscriminant F) / Real.log 2⌉₊ + 1)
  have hsum := hR k F s e (fun P _ => he P)
  have htermA : ∀ P ∈ s, Real.log 2 ≤ ((e P : ℝ) - 1) * Real.log
      (Ideal.absNorm P.maximalIdeal.asIdeal) := by
    intro P hP
    have h2 : (2 : ℝ) ≤ e P := by exact_mod_cast (hs hP : 2 ≤ e P)
    have hN := Real.log_le_log two_pos (idealBound_3 P)
    nlinarith
  have hle := Finset.card_nsmul_le_sum s _ _ htermA
  rw [hcard, nsmul_eq_mul] at hle
  have hc := Nat.le_ceil ((finrank ℚ F * logRootDiscriminant F) / Real.log 2)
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
  split_ifs at hP with hd1Core hc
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
    exact hd1Core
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
    (hSB : NumberFieldAbsoluteValueCond) (hG : FinrankLinearIndependentCond_2 k d s e x₀ v x V)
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
/-- 改写后证明AlgebraMapDefsCond。 -/
theorem eqZeroOrPosHm {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : NumberFieldFinitePlaceCond_11)
    (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ)
    (hW : BGtAdmSub (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : AlgebraMapDefsCond P w := by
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
  conv_lhs => rw [← FinitePlace.mk_maximalIdeal P]
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ h0, order, neg_neg]
  push_cast
  rfl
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

/- P.M92969 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open Polynomial Arithmetic.One Arithmetic.AllDegreesForm
namespace ArithRelativeFormCond_9
/-- 由TrivSqZeroExt.inl构造该量。 -/
def powerSeriesDualNumber_2 (L : Type) [CommRing L] : PowerSeries L →+* DualNumber L where
  toFun f := TrivSqZeroExt.inl (PowerSeries.coeff 0 f) + TrivSqZeroExt.inr (PowerSeries.coeff 1 f)
  map_one' := by ext <;> simp
  map_mul' f g := by
    ext <;> simp [PowerSeries.coeff_one_mul, MulOpposite.smul_eq_mul_unop]
    ring
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
/-- 用外延性验证系数恒等式。 -/
theorem trivSqZeroExtEq_2 {L : Type} [CommRing L] (f : PowerSeries L) :
    powerSeriesDualNumber_2 L f = TrivSqZeroExt.inl (PowerSeries.coeff 0 f) +
      DualNumber.eps * TrivSqZeroExt.inl (PowerSeries.coeff 1 f) := by
  ext <;> simp [powerSeriesDualNumber_2]
/-- 用归纳法证明属于s.erase。 -/
theorem prodEqErase {S ι : Type} [CommRing S] [DecidableEq ι] (e : S) (he : e * e = 0)
    (a b : ι → S)
    (s : Finset ι) :
    ∏ i ∈ s, (X - C (a i + e * b i)) =
      ∏ i ∈ s, (X - C (a i)) - C e * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hrestA : ∀ i ∈ s, C (b i) * ∏ j ∈ (insert k s).erase i, (X - C (a j)) =
        (X - C (a k)) * (C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) := by
      intro i hi
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      rw [Finset.erase_insert_of_ne hik.symm,
          Finset.prod_insert (fun h => hk (Finset.mem_of_mem_erase h))]
      ring
    have hC : C e * C e = (0 : S[X]) := by rw [← C_mul, he, C_0]
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk, ih,
        Finset.erase_insert hk,
      Finset.sum_congr rfl hrestA, ← Finset.mul_sum, C_add, C_mul]
    linear_combination (C (b k) * ∑ i ∈ s, C (b i) * ∏ j ∈ s.erase i, (X - C (a j))) * hC
/-- 改写后证明algebraMap恒等式。 -/
theorem algebraMapEqUniv {k L : Type} [Field k] [Field L] [Algebra k L] {d : ℕ} (u : Fin d → k)
    (γ : Fin d → PowerSeries k) (hγ : ∀ l, PowerSeries.coeff 1 (γ l) = u l)
    (η : Fin d → PowerSeries L)
    (x z : Fin d → L) (hx : ∀ i, PowerSeries.coeff 0 (η i) = x i)
    (hz : ∀ i, PowerSeries.coeff 1 (η i) = z i)
    (h : arithOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l)) = ∏ i, (X - C (η i)))
    (l : Fin d) :
    algebraMap k L (u l) = -(∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).coeff l := by
  have h2 := congrArg (fun P => ((P.map (powerSeriesDualNumber_2 L)).coeff l).snd) h
  have hR : (∏ i, (X - C (η i))).map (powerSeriesDualNumber_2 L) =
      (∏ i, (X - C (x i))).map (TrivSqZeroExt.inlHom L L) - C DualNumber.eps *
        (∑ i, C (z i) * ∏ j ∈ Finset.univ.erase i, (X - C (x j))).map
            (TrivSqZeroExt.inlHom L L) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, trivSqZeroExtEq_2, hx, hz]
    rw [prodEqErase _ DualNumber.eps_mul_eps]
    simp [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod]
  have hL : (((arithOne_3 (fun l => PowerSeries.map (algebraMap k L) (γ l))).map
      (powerSeriesDualNumber_2 L)).coeff l).snd =
      algebraMap k L (u l) := by
    simp only [arithOne_3, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
        Polynomial.map_mul,
      map_C, coeff_add, coeff_X_pow, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj]
    simp [l.isLt.ne, powerSeriesDualNumber_2, hγ, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
  simp only [hR, hL] at h2
  rw [h2]
  simp [coeff_sub, coeff_C_mul, coeff_map, TrivSqZeroExt.fst_sum]
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtValuation (hA : NumberFieldCharZeroCond_3) {k F L : Type} [Field k] [NumberField k] [Field F]
    [NumberField F]
    [Algebra k F] [Field L] [CharZero L] [IsAlgClosed L] [Algebra k L] {d s : ℕ} (x₀ : F)
    (σ : Fin d ≃ (F →ₐ[k] L)) (v : Matrix (Fin s) (Fin d) k) (hd : Module.finrank k F = d)
    (hvAux : LinearIndependent k v.row) (lmulCharpoly_4 : ∀ b, ∃ γ, PowerSeriesCoeffCond (lmulCharpoly k d x₀) (v b) γ) :
    LinearIndependent k (fun b => val5 x₀ (v b)) := by
  have hidAux : ∀ b l, algebraMap k L (v b l) = -(∑ i, C (σ i (val5 x₀ (v b))) *
      ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
    intro b l
    obtain ⟨γ, hγ⟩ := lmulCharpoly_4 b
    obtain ⟨η, hη, existsCongr⟩ := hA k F L d x₀ σ (v b) γ hd hγ
    exact algebraMapEqUniv (v b) γ (fun l => (hγ.1 l).2) η _ _ (fun i => (existsCongr i).1)
        (fun i => (existsCongr i).2) hη l
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hσ : ∀ i, ∑ b, algebraMap k L (g b) * σ i (val5 x₀ (v b)) = 0 := by
    intro i
    have := congrArg (σ i) hg
    simpa [map_sum, map_smul, Algebra.smul_def] using this
  have mulLeAdd : ∑ b, g b • v.row b = 0 := by
    funext l
    have hl : algebraMap k L (∑ b, g b * v b l) = 0 := by
      simp_rw [map_sum, map_mul, hidAux]
      calc ∑ b, algebraMap k L (g b) * -(∑ i, C (σ i (val5 x₀ (v b))) *
            ∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l
          = -∑ i, (∑ b, algebraMap k L (g b) * σ i (val5 x₀ (v b))) *
              (∏ j ∈ Finset.univ.erase i, (X - C (σ j x₀))).coeff l := by
            simp only [Polynomial.finsetSum_coeff, coeff_C_mul, Finset.mul_sum, Finset.sum_mul,
                mul_neg,
              Finset.sum_neg_distrib, mul_assoc]
            rw [Finset.sum_comm]
        _ = 0 := by simp [hσ]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact (map_eq_zero_iff (algebraMap k L) (algebraMap k L).injective).mp hl
  exact Fintype.linearIndependent_iff.mp hvAux g mulLeAdd
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtRow_2 {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L]
    [Algebra k L]
    {d : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) {T : Type} [Fintype T]
    (B : Module.Basis T k F) : LinearIndependent L (Matrix.of fun t i => σ i (B t)).row := by
  set N : Matrix T (Fin d) L := Matrix.of fun t i => σ i (B t)
  have hD : LinearIndependent L (fun i => ((σ i : F →ₐ[k] L) : F → L)) :=
    (linearIndependent_monoidHom F L).comp (fun i => ((σ i).toRingHom.toMonoidHom : F →* L))
      (fun i j hij => σ.injective (AlgHom.ext fun x => DFunLike.congr_fun hij x))
  have hcols : LinearIndependent L N.col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.mp hD c ?_
    have hlinAux : (∑ i, c i • (σ i).toLinearMap : F →ₗ[k] L) = 0 := B.ext fun t => by
      simpa [N, Matrix.col] using congrFun hc t
    funext x
    simpa using LinearMap.congr_fun hlinAux x
  have hrank : N.rank = d := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  rw [linearIndependent_iff_card_eq_finrank_span, (Module.finrank_eq_card_basis B).symm.trans hd]
  show d = Module.finrank L (Submodule.span L (Set.range N.row))
  rw [← Matrix.rank_eq_finrank_span_row, hrank]
/-- 逐点验证LinearIndependent。 -/
theorem linearIndependentGtRow {k F L : Type} [Field k] [Field F] [Algebra k F]
    [FiniteDimensional k F] [Field L]
    [Algebra k L] {d s : ℕ} (σ : Fin d ≃ (F →ₐ[k] L)) (hd : Module.finrank k F = d) (y : Fin s → F)
    (hy : LinearIndependent k y) : LinearIndependent L (Matrix.of fun b i => σ i (y b)).row := by
  have hs := hy.linearIndepOn_id
  let B := Module.Basis.extend hs
  have : Fintype (hs.extend (Set.subset_univ _)) := Fintype.ofFinite _
  have h := linearIndependentGtRow_2 σ hd B
  have hsub : ∀ b, y b ∈ hs.extend (Set.subset_univ _) :=
      fun b => Module.Basis.subset_extend hs ⟨b, rfl⟩
  have := h.comp (fun b => ⟨y b, hsub b⟩) (fun b b' hbbCore => hy.injective (congrArg Subtype.val hbbCore))
  convert this using 1
  funext b i
  simp only [B, Module.Basis.coe_extend]
  rfl
/-- 改写后证明所需的A存在。 -/
theorem matrixNeSubm {L : Type} [Field L] {s : ℕ} {n : Type} [Fintype n]
    (M : Matrix (Fin s) n L)
    (hM : LinearIndependent L M.row) : ∃ A : Fin s → n,
        (Matrix.of fun b a => M b (A a)).det ≠ 0 := by
  have hrank : Module.finrank L (Submodule.span L (Set.range M.col)) = s := by
    rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row,
        finrank_span_eq_card hM,
      Fintype.card_fin]
  have htop : Submodule.span L (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  obtain ⟨κ, a, ha, hspanA, hli⟩ := exists_linearIndependent' L M.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = s := by
    have := finrank_span_eq_card hli
    rw [hspanA, htop, finrank_top, Module.finrank_fin_fun] at this
    exact this.symm
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have hcols : LinearIndependent L (Matrix.of fun b j => M b ((a ∘ e.symm) j)).col :=
    hli.comp e.symm e.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
/-- 改写后证明和式恒等式。 -/
theorem valuationEqEqAlgebraMap_4 {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    {d : ℕ} (x₀ : F) {ι : Type}
    [Fintype ι] (c : ι → k) (w : ι → Fin d → k) :
    val5 x₀ (∑ b, c b • w b) = ∑ b, algebraMap k F (c b) * val5 x₀ (w b) := by
  have key : ∀ μ : ℕ, aeval x₀ (hasseDeriv μ (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ))) =
      ∑ b, algebraMap k F (c b) * aeval x₀
          (hasseDeriv μ (∑ i : Fin d, C (w b i) * X ^ (i : ℕ))) := by
    intro μ
    have hsum : (∑ i : Fin d, C ((∑ b, c b • w b) i) * X ^ (i : ℕ)) =
        ∑ b, c b • ∑ i : Fin d, C (w b i) * X ^ (i : ℕ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, C_mul, Finset.smul_sum,
          smul_eq_C_mul,
        Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.map_smul, map_smul, Algebra.smul_def]
  simp only [val5, key]
  simp [Finset.sum_div, neg_div, mul_div_assoc, Finset.sum_neg_distrib]
/-- 逐点验证乘积恒等式。 -/
theorem matrixEqAlgebraMap_2 {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Field L] [Algebra k L]
    {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (C : Matrix (Fin s) (Fin s) k)
    (v : Matrix (Fin s) (Fin d) k) :
    (Matrix.of fun b a => ψ a (val5 x₀ ((C * v) b))) =
      C.map (algebraMap k L) * Matrix.of fun b a => ψ a (val5 x₀ (v b)) := by
  ext b a
  have mulLeAdd : (C * v) b = ∑ b', C b b' • v b' := by
    funext l
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [mulLeAdd, valuationEqEqAlgebraMap_4 x₀ (fun b' => C b b') (fun b' => v b'), map_sum]
  exact Finset.sum_congr rfl fun b' _ => by rw [map_mul, AlgHom.commutes]
end ArithRelativeFormCond_9
open ArithRelativeFormCond_9 in
/-- 用外延性验证该结论。 -/
theorem algebraicClosureArith : ArithRelativeFormCond_9 := by
  intro hA k F _ _ _ _ _ d s x₀ v hd hvAux lmulCharpoly_4
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  let σ : Fin d ≃ (F →ₐ[k] AlgebraicClosure F) :=
    (Fintype.equivFinOfCardEq ((AlgHom.card k F (AlgebraicClosure F)).trans hd)).symm
  have hy := linearIndependentGtValuation hA x₀ σ v hd hvAux lmulCharpoly_4
  obtain ⟨A, hA0Core⟩ := matrixNeSubm _ (linearIndependentGtRow σ hd _ hy)
  let E := IntermediateField.normalClosure k F (AlgebraicClosure F)
  have : NumberField E := NumberField.of_module_finite k E
  let ψ : Fin s → F →ₐ[k] E := fun a =>
    (σ (A a)).codRestrict E.toSubalgebra fun x => AlgHom.fieldRange_le_normalClosure _ ⟨x, rfl⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, ψ, ?_, fun C => ?_⟩
  · intro h0
    apply hA0Core
    have := congrArg (algebraMap E (AlgebraicClosure F)) h0
    rw [RingHom.map_det, map_zero] at this
    convert this using 2
    ext b a
    rfl
  · rw [matrixEqAlgebraMap_2, Matrix.det_mul, RingHom.map_det, RingHom.mapMatrix_apply]
end Arithmetic.RelativeForm
end
noncomputable section
namespace Arithmetic.RelativeForm
open NumberField IsDedekindDomain Module
namespace NumberFieldBelowCond
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (K) in
/-- 由under构造heightOneSpectrum_10。 -/
def heightOneSpectrum_10 (w : FinitePlace L) : HeightOneSpectrum (𝓞 K) where
  asIdeal := w.maximalIdeal.asIdeal.under (𝓞 K)
  isPrime := inferInstance
  ne_bot := Ideal.under_ne_bot (𝓞 K) w.maximalIdeal.ne_bot
variable (K) in
/-- 由FinitePlace.mk构造finitePlace_3。 -/
def finitePlace_3 (w : FinitePlace L) : FinitePlace K := FinitePlace.mk (heightOneSpectrum_10 K w)
variable (K) in
/-- 由ramificationIdx构造arithSubmMatrix_6。 -/
def arithSubmMatrix_6 (w : FinitePlace L) : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) * w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)
/-- 给出LiesOver的实例。 -/
instance instMaximalIdealAsIdeal (w : FinitePlace L) :
    w.maximalIdeal.asIdeal.LiesOver (heightOneSpectrum_10 K w).asIdeal := ⟨rfl⟩
/-- 由Nat.mul_pos推出arithSubmMatrix_6为正。 -/
theorem valuePos_137 (w : FinitePlace L) : 0 < arithSubmMatrix_6 K w :=
  Nat.mul_pos (w.maximalIdeal.asIdeal.ramificationIdx_pos (𝓞 K))
    (w.maximalIdeal.asIdeal.inertiaDeg_pos (𝓞 K))
/-- 改写后证明algebraMap恒等式。 -/
theorem algebraMapEqFinitePlace (w : FinitePlace L) (x : K) :
    w (algebraMap K L x) = finitePlace_3 K w x ^ arithSubmMatrix_6 K w := by
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap
      (heightOneSpectrum_10 K w) w.maximalIdeal x
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    ← FinitePlace.mk_apply, ← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h
/-- 改写后证明finitePlace_3恒等式。 -/
theorem finitePlaceIffMaximalIdeal (w : FinitePlace L) (v : FinitePlace K) :
    finitePlace_3 K w = v ↔ w.maximalIdeal.asIdeal.under (𝓞 K) = v.maximalIdeal.asIdeal := by
  constructor
  · rintro rfl
    rw [finitePlace_3, FinitePlace.maximalIdeal_mk]
    rfl
  · intro h
    rw [← FinitePlace.mk_maximalIdeal v]
    unfold finitePlace_3
    congr 1
    ext1
    exact h
/-- 用外延性验证Set.BijOn。 -/
theorem bijOnEqIsDedekindDomain (v : FinitePlace K) :
    Set.BijOn (fun w : FinitePlace L => w.maximalIdeal.asIdeal) {w | finitePlace_3 K w = v}
      (IsDedekindDomain.primesOverFinset v.maximalIdeal.asIdeal (𝓞 L) : Set (Ideal (𝓞 L))) := by
  have hp0 : v.maximalIdeal.asIdeal ≠ ⊥ := v.maximalIdeal.ne_bot
  have : v.maximalIdeal.asIdeal.IsMaximal := v.maximalIdeal.isMaximal
  refine ⟨fun w hw => ?_, fun w₁ _ w₂ _ h => ?_, fun P hP => ?_⟩
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨w.maximalIdeal.isPrime, ⟨((finitePlaceIffMaximalIdeal w v).1 hw).symm⟩⟩
  · exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  · rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hp0] at hP
    obtain ⟨hPp, hPl⟩ := hP
    have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P
    refine ⟨FinitePlace.mk ⟨P, hPp, hP0⟩, ?_, ?_⟩
    · change finitePlace_3 K _ = v
      rw [finitePlaceIffMaximalIdeal, FinitePlace.maximalIdeal_mk]
      exact hPl.over.symm
    · simp only [FinitePlace.maximalIdeal_mk]
/-- 由of_finite_image推出FinitePlace。 -/
theorem finitePlaceEq_3 (v : FinitePlace K) :
    {w : FinitePlace L | finitePlace_3 K w = v}.Finite :=
  Set.Finite.of_finite_image ((Finset.finite_toSet _).subset
      (bijOnEqIsDedekindDomain v).mapsTo.image_subset)
    (bijOnEqIsDedekindDomain v).injOn
/-- 改写后证明属于finitePlaceEq_3。 -/
theorem sumMembership_43 (v : FinitePlace K) :
    ∑ w ∈ (finitePlaceEq_3 (L := L) v).toFinset, arithSubmMatrix_6 K w = finrank K L := by
  set p := v.maximalIdeal.asIdeal with hp
  have hp0 : p ≠ ⊥ := v.maximalIdeal.ne_bot
  have : p.IsMaximal := v.maximalIdeal.isMaximal
  have hsum : ∑ P ∈ IsDedekindDomain.primesOverFinset p (𝓞 L),
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) = finrank K L := by
    rw [Finset.sum_subtype _ (fun P => IsDedekindDomain.mem_primesOverFinset_iff hp0 (𝓞 L)),
      Ideal.sum_ramification_inertia_eq_finrank, IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  rw [← finsum_mem_eq_finite_toFinset_sum,
    finsum_mem_eq_of_bijOn (f := arithSubmMatrix_6 K)
        (g := fun P : Ideal (𝓞 L) => P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K)) _
      (bijOnEqIsDedekindDomain v) (fun _ _ => rfl), finsum_mem_coe_finset, hsum]
omit [NumberField K] [NumberField L] in
/-- 用外延性验证w.comap恒等式。 -/
theorem comapIffLiesOver (w : InfinitePlace L) (v : InfinitePlace K) :
    w.comap (algebraMap K L) = v ↔ w.LiesOver v := by
  constructor
  · rintro rfl
    exact ⟨by ext; rfl⟩
  · intro h
    exact InfinitePlace.LiesOver.comap_eq w v
/-- 改写后证明属于s.ncard。 -/
theorem sumEqNcard_2 {α : Type} [Finite α] (s : Set α) (c : ℝ) : ∑ᶠ w ∈ s, c =
    s.ncard * c := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ s.toFinite, Finset.sum_const, nsmul_eq_mul,
    Set.ncard_eq_toFinset_card s s.toFinite]
/-- 用外延性验证和式恒等式。 -/
theorem infinitePlaceEqFinrank_10 (v : InfinitePlace K) :
    ∑ᶠ (w : InfinitePlace L) (_ : w.comap (algebraMap K L) = v), (w.mult : ℝ) =
        finrank K L * v.mult := by
  have hs : {w : InfinitePlace L | w.comap (algebraMap K L) = v} =
      InfinitePlace.ramifiedPlacesOver L v ∪ InfinitePlace.unramifiedPlacesOver L v := by
    rw [InfinitePlace.union_ramifiedPlacesOver_unramifiedPlacesOver]
    ext w
    exact comapIffLiesOver w v
  have isDedekindDomainHeightOneSpectrum_8 : ∀ w ∈ InfinitePlace.ramifiedPlacesOver L v, (w.mult : ℝ) = 2 := by
    intro w hw
    rw [InfinitePlace.IsComplex.mult_eq_two (InfinitePlace.isRamified_iff.1 hw.2).1]
    norm_num
  have hunr : ∀ w ∈ InfinitePlace.unramifiedPlacesOver L v, (w.mult : ℝ) = v.mult := by
    intro w hw
    have := hw.1
    rw [← hw.2.eq, InfinitePlace.LiesOver.comap_eq w v]
  have key := InfinitePlace.unramifedPlacesOver_ncard_add_eq_finrank L v
  change ∑ᶠ w ∈ {w : InfinitePlace L | w.comap (algebraMap K L) = v}, (w.mult : ℝ) = _
  rw [hs, finsum_mem_union (InfinitePlace.disjoint_ramifiedPlacesOver_unramifiedPlacesOver L v)
      (Set.toFinite _) (Set.toFinite _), finsum_mem_congr rfl isDedekindDomainHeightOneSpectrum_8, finsum_mem_congr rfl hunr,
    sumEqNcard_2, sumEqNcard_2]
  rcases v.isReal_or_isComplex with hvAux | hvAux
  · have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard +
        2 * (InfinitePlace.ramifiedPlacesOver L v).ncard := by
      rw [← key]; push_cast; ring
    rw [hvAux.mult_eq_one, hk]
    push_cast
    ring
  · have h0 : InfinitePlace.ramifiedPlacesOver L v = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun w hw => ?_
      have := hw.1
      exact InfinitePlace.not_isReal_iff_isComplex.2 hvAux
        (InfinitePlace.IsRamified.liesOver_isReal_under w v hw.2)
    have hk : (finrank K L : ℝ) = (InfinitePlace.unramifiedPlacesOver L v).ncard := by
      rw [← key, h0]; simp
    rw [h0, hvAux.mult_eq_two, hk]
    simp
/-- 整理多项式得和式恒等式。 -/
theorem infinitePlaceEqFinrank_8 (f : InfinitePlace K → ℝ) :
    ∑ W : InfinitePlace L, (W.mult : ℝ) * f (W.comap (algebraMap K L)) =
      finrank K L * ∑ w : InfinitePlace K, (w.mult : ℝ) * f w := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun W : InfinitePlace L => W.comap (algebraMap K L)),
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : ∀ W ∈ Finset.univ.filter (fun W : InfinitePlace L => W.comap (algebraMap K L) = w),
      (W.mult : ℝ) * f (W.comap (algebraMap K L)) = W.mult * f w := fun W hW => by
    rw [(Finset.mem_filter.mp hW).2]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_mul,
    ← finsum_cond_eq_sum_of_cond_iff (fun W : InfinitePlace L => (W.mult : ℝ))
      (p := fun W => W.comap (algebraMap K L) = w) (fun _ => by simp), infinitePlaceEqFinrank_10]
  ring
end NumberFieldBelowCond
open NumberFieldBelowCond in
/-- 改写后证明NumberFieldBelowCond。 -/
theorem toAlgebraOfAlgebraMapEq : NumberFieldBelowCond := by
  intro K L _ _ _ _ ι
  let _ : Algebra K L := ι.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ L) q, eq_ratCast (algebraMap ℚ K) q, map_ratCast]
  have htower : finrank ℚ K * finrank K L = finrank ℚ L := finrank_mul_finrank ℚ K L
  refine ⟨⟨finitePlace_3 K, arithSubmMatrix_6 K, fun W => ⟨valuePos_137 W, algebraMapEqFinitePlace W⟩, fun w => ?_⟩,
      fun f => ?_⟩
  · classical
    refine ⟨(finitePlaceEq_3 (L := L) w).toFinset, fun W => Set.Finite.mem_toFinset _, ?_⟩
    rw [sumMembership_43, htower]
  · change (finrank ℚ K : ℝ) * ∑ W : InfinitePlace L,
        (W.mult : ℝ) * f (W.comap (algebraMap K L)) = _
    rw [infinitePlaceEqFinrank_8, ← mul_assoc, ← Nat.cast_mul, htower]
end Arithmetic.RelativeForm
end
end

/- P.M65039 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.SubIffFam Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open AbcStatement (ht logarithmicRadical)
/-- 由整数约束推出factorialAux_18的上界。 -/
theorem lStrictBound (d n L : ℕ) : L < factorialAux_18 d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
/-- 验证幂的上界。 -/
theorem lLePow (d n : ℕ) : ∀ s L, L ≤ (fun L => factorialAux_18 d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := lStrictBound d n L; omega : L ≤ factorialAux_18 d n L + d + 3).trans
        (lLePow d n s _)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_551 (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2
/-- 由hP.1.trans推出BddDegA。 -/
theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : BddDegA g P) :
    BddDegA g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
/-- 由h.1.trans推出CardAbs。 -/
theorem boundedDegree_42 {σ : Type} {r g g' : ℕ} {𝓛 : EliminationChart σ r} (hg : g ≤ g') (h : 𝓛.CardAbs g) :
    𝓛.CardAbs g' :=
  ⟨h.1.trans hg, fun i => boundedDegree hg (h.2.1 i), fun i => boundedDegree hg (h.2.2 i)⟩
/-- 逐点定义emptyElim_2。 -/
def emptyElim_2 (d : ℕ) : EliminationChart (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0
/-- 改写后证明emptyElim_2。 -/
theorem emptyElim_5 (d g : ℕ) : (emptyElim_2 d).CardAbs g :=
  ⟨by
    have : IsEmpty (emptyElim_2 d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [emptyElim_2], by simp [emptyElim_2]⟩, fun i => i.elim0⟩
/-- 逐点验证LamAevalCond。 -/
theorem emptyElim_6 {k : Type} [Field k] (d : ℕ) (c : (emptyElim_2 d).γ → k) (a : Fin d → k) :
    LamAevalCond (emptyElim_2 d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ hvAux _ => funext fun l => hvAux l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩
/-- 化简后证明heightCore为一。 -/
theorem heightEqOne_2 {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (emptyElim_2 d).γ → k) :
    heightCore c = 1 := by
  have : IsEmpty (emptyElim_2 d).γ := (inferInstance : IsEmpty Empty)
  simp [heightCore]
/-- 由div_nonneg推出ht非负。 -/
theorem valueNonneg_123 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 由多项式不等式推出乘积的上界。 -/
theorem mulLePow_85 (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _
/-- 由线性关系推出乘积的上界。 -/
theorem hcLeH {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (hJA : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have pSL : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have D0Aux : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ D0Aux]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) pSL
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith
/-- 用归纳法证明该结论。 -/
theorem dualContractionCoordinateCompare : AbcRelativeFixedDegreeCond := by
  intro hL hN hZImpl hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have updateEqArithAction : ∀ B : ℕ, 1 ≤ logFinrank B k := fun B => ((hL k).2 B).1
  have submAux_269 : ∀ B B' : ℕ, B ≤ B' → logFinrank B k ≤ logFinrank B' k :=
      fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := valueNonneg_123 x₀
  have ContainsSpecialLinearPtsCond : 0 ≤ logarithmicRadical x₀ + logRootDiscriminant F := add_nonneg (abcStatementNonneg x₀) (valueNonneg_11 F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + logRootDiscriminant F) := mul_nonneg (by positivity) ContainsSpecialLinearPtsCond
  have S0 : 0 ≤ (arithRelativeForm_2 d n : ℝ) * logFinrank (arithRelativeForm_3 d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [updateEqArithAction (arithRelativeForm_3 d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + logRootDiscriminant F) +
      arithRelativeForm_2 d n * logFinrank (arithRelativeForm_3 d n) k < ht x₀ := by
    simp only [logFinrank, logRootDiscriminant]; linarith
  have hX : ht x₀ / (n + 2) ≤ intCoeff x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (logarithmicRadical x₀ + logRootDiscriminant F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [intCoeff, div_le_iff₀ (by positivity)]
    linarith
  have binLam : ∀ (s L : ℕ) (𝓛 : EliminationChart (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.CardAbs (2 ^ 2 ^ L) → LamAevalCond 𝓛 c (lmulCharpoly k d x₀) →
      2 ^ 2 ^ (fun L => factorialAux_18 d n L + d + 3)^[s] L ≤ arithRelativeForm_3 d n →
      (valEqMap d n s L : ℝ) * (heightCore c + logFinrank (arithRelativeForm_3 d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ htLeRk hst _ hJA
      have z := hZImpl d k d (2 ^ 2 ^ L) 𝓛 c (lmulCharpoly k d x₀) le_rfl htLeRk hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ heightCore c := by
        unfold heightCore; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            valueNonneg_123 (c i); linarith
      have : (degreeError d 3 (2 ^ 2 ^ L) : ℝ) * heightCore c ≤
          (valEqMap d n 0 L : ℝ) * (heightCore c + logFinrank (arithRelativeForm_3 d n) k) := by
        rw [valEqMap]; exact mul_le_mul_of_nonneg_left (by linarith [updateEqArithAction (arithRelativeForm_3 d n)])
            (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL htLeRk hst hE hJA
      have hl := lStrictBound d n L
      have hitAux : (fun L => factorialAux_18 d n L + d + 3)^[s + 1] L =
          (fun L => factorialAux_18 d n L + d + 3)^[s] (factorialAux_18 d n L + d + 3) :=
              Function.iterate_succ_apply _ s L
      have hFactorialEqBy_6 : 2 ^ 2 ^ factorialAux_18 d n L ≤ arithRelativeForm_3 d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := lLePow d n s (factorialAux_18 d n L + d + 3)
        rw [hitAux]; omega
      have hc0 : 0 ≤ heightCore c := by
        unfold heightCore; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            valueNonneg_123 (c i); linarith
      have A0A : 0 ≤ heightCore c + logFinrank (arithRelativeForm_3 d n) k := by linarith [updateEqArithAction (arithRelativeForm_3 d n)]
      rw [valEqMap] at hJA
      have LamAlgebraicNumbersCondition : (((2 * (2 ^ 2 ^ factorialAux_18 d n L + 1) ^ d * valEqMap d n s (factorialAux_18 d n L + d + 3) + 2) ^
          2 ^ 2 ^ factorialAux_18 d n L : ℕ) : ℝ) * (heightCore c + logFinrank (2 ^ 2 ^ factorialAux_18 d n L) k) ≤
              ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [submAux_269 _ _ hFactorialEqBy_6]) (Nat.cast_nonneg _)) hJA
      have rel := hS k F d n L (2 * (2 ^ 2 ^ factorialAux_18 d n L + 1) ^ d * valEqMap d n s
          (factorialAux_18 d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 htLeRk hst (by omega) hL hX LamAlgebraicNumbersCondition
      have hFactorialEq_6 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ factorialAux_18 d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨renameAux_8, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ factorialAux_18 d n L) 𝓛 c (lmulCharpoly k d x₀) _
        (boundedDegree_42 hFactorialEq_6 htLeRk) hst rel
      have T2Core := mulLePow_85 (valEqMap d n s (factorialAux_18 d n L + d + 3))
          (2 ^ 2 ^ factorialAux_18 d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((valEqMap d n s (factorialAux_18 d n L + d + 3) : ℝ) *
          (heightCore c + logFinrank (arithRelativeForm_3 d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ A0A) hJA
        exact_mod_cast T2Core
      refine ih (factorialAux_18 d n L + d + 3) renameAux_8 c' (by omega) (by omega)
        (boundedDegree_42 (powBoundAux_551 _ _) sz') st' (hitAux ▸ hE) (hcLeH H0 hh' hJ2)
  refine binLam d (d + n + 2) (emptyElim_2 d) (fun i => Empty.elim i) rfl le_rfl (emptyElim_5 _ _)
      (emptyElim_6 _ _ _)
    le_rfl ?_
  rw [heightEqOne_2]
  have hF : (arithRelativeForm_2 d n : ℝ) = 2 * valEqMap d n d (d + n + 2) := by
    rw [arithRelativeForm_2]; push_cast; ring
  have pairEq : (0 : ℝ) ≤ valEqMap d n d (d + n + 2) := Nat.cast_nonneg _
  have := updateEqArithAction (arithRelativeForm_3 d n)
  calc (valEqMap d n d (d + n + 2) : ℝ) * (1 + logFinrank (arithRelativeForm_3 d n) k)
      ≤ valEqMap d n d (d + n + 2) * (2 * logFinrank (arithRelativeForm_3 d n) k) :=
          mul_le_mul_of_nonneg_left (by linarith) pairEq
    _ = arithRelativeForm_2 d n * logFinrank (arithRelativeForm_3 d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith
end Arithmetic.RelativeForm
end
namespace Arithmetic.RelativeForm
open Arithmetic.One Arithmetic.V.SubIffFam
open AbcStatement (tower)
/-- 由多项式不等式推出和式的上界。 -/
theorem addLeFactorial_3 {d n L : ℕ} (hL : d + 2 ≤ L) :
    factorialAux_18 d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have pairEq_2 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [factorialAux_18, arithOne_2, factorialAux_3]
  generalize (d + 3).factorial = f at pairEq_2 fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) pairEq_2]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left pairEq_2 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring
/-- 由整数约束推出factorialAux_18的上界。 -/
theorem lStrictBound_2 (d n L : ℕ) : L < factorialAux_18 d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
/-- 用归纳法证明幂的上界。 -/
theorem lLePow_2 (d n s : ℕ) : ∀ L, L ≤ (fun L => factorialAux_18 d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := lStrictBound_2 d n L; omega) (ih _)
/-- 用归纳法证明幂的上界。 -/
theorem addLeFactorial_7 (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => factorialAux_18 d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (addLeFactorial_3 hL))
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_583 (bGt : MonotoneCondCond) {d L : ℕ} (hL : d + 2 ≤ L) :
    degreeError d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : degreeError d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) :=
      (bGt d).2.1 (9 ^ 3) _
  have hL1Aux : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have hexpAux : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos hexpAux
/-- 用归纳法证明valEqMap的上界。 -/
theorem sizeLeTower (bGt : MonotoneCondCond) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    valEqMap d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => factorialAux_18 d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [valEqMap, Function.iterate_zero_apply, add_zero]
    exact powBoundAux_583 bGt hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (factorialAux_18 d n L + d + 3) (by omega)
    have h₂ := lLePow_2 d n s (factorialAux_18 d n L + d + 3)
    rw [valEqMap, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 =
        X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => factorialAux_18 d n L + d + 3)^[s] (factorialAux_18 d n L + d + 3) = X at h₁ h₂ ⊢
    generalize valEqMap d n s (factorialAux_18 d n L + d + 3) = F at h₁
    generalize factorialAux_18 d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have arithEffectiveForm_61 : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP arithEffectiveForm_61 ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have err16 : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have hinAux : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left hinAux _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
/-- 由多项式不等式推出TowerFactorialCond。 -/
theorem bGtFactorial : TowerFactorialCond := fun bGt d n => by
  have hF := sizeLeTower bGt d n d (d + n + 2) (by omega)
  have hI := addLeFactorial_7 d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have pairEq_2 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at pairEq_2 fd
    have g0A : 0 < g := by omega
    have A0A : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos g0A _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g pairEq_2
    have genEq : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos g0A g0A)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) A0A
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right g0A (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * valEqMap d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => factorialAux_18 d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => factorialAux_18 d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
end Arithmetic.RelativeForm
end

/- P.M41692 -/
/- 将相对扩张次数引入判别式与高度的比较。 -/
section
noncomputable section
namespace Arithmetic.RelativeForm
open APF NumberField Module AbcStatement Height Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MatFld Arithmetic.V.SubIffFam
open Arithmetic.AllDegreesForm.IsCMCondIsAlgebraicCond
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_356 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCond a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold arithAux
  have exp148 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) exp148
/-- 由Nat.le_self_pow推出和式的上界。 -/
private theorem addBound_159 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCond a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)
/-- 用归纳法证明幂的上界。 -/
private theorem powBoundAux_6 {a : ℕ} {G : ℕ → ℕ} (h : MonotoneCond a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (addBound_159 h _))
/-- 由多项式不等式推出乘积至多为一。 -/
private theorem elimLeOne {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (honeA : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, honeA]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1
/-- 由线性关系推出乘积的上界。 -/
private theorem zLeMul {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (hJA : Y * z ≤ J) : z ≤ ρ * J := by
  have kAux : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY kAux) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left hJA kAux
/-- 由div_nonneg推出AbcStatement.ht非负。 -/
private theorem valNonneg2 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)
/-- 清分母后证明差的上界。 -/
private theorem subLeLog {F : Type} [Field F] [NumberField F] (x y : F) :
    AbcStatement.ht (x - y) ≤ Real.log 2 + AbcStatement.ht x + AbcStatement.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold AbcStatement.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr
/-- 由hb推出g₁。 -/
private theorem mvPolyBoundedDegree_2 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : BinGauss γ s Φ B} {g g₁ : ℕ} (h : CardBoundedDegreeCond g 𝓜) (hg : g ≤ g₁) : CardBoundedDegreeCond g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, BddDegA g P → BddDegA g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, PolyDegreeBound g q → PolyDegreeBound g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩
/-- 由hb推出BoundedDegreeCond_2。 -/
private theorem boundedDegree_12 {γ ι ζ φ : Type} {𝒜 : Arithmetic.V.UniformlyEncardCond γ ι ζ φ} {g g₁ : ℕ}
    (h : BoundedDegreeCond_2 g 𝒜) (hg : g ≤ g₁) : BoundedDegreeCond_2 g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, BddDegA g P → BddDegA g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, PolyDegreeBound g q → PolyDegreeBound g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩
/-- 由h.1.trans推出CardAbs。 -/
private theorem arithAux_127 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : WittVectorData Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.CardAbs g) (hg : g ≤ g₁) : 𝒞.CardAbs g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩
/-- 逐点验证WittVectorCond_2。 -/
theorem arithRelativeForm_4 : Arithmetic.RelativeForm.WittVectorCond_2 := by
  intro logA sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize
    hs hn hns hgen F _ _ J c t ϑ v u f₀ f₁ hJA hcJ hI hptAux hvAux hu hinf hfin horder
  have hcastAux := step.1
  set d := finrank ℚ F with hSubEqD
  obtain ⟨D, hcompG, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn hns
  set b : ℕ := g * (D * g ^ 2 + 1) with hcposAux_3
  obtain ⟨hCardEqBy_19, -⟩ := hvalid.2.2
  have hCardEq_11 := hsize.1
  set N := G g with hN
  have hCoeffLeN : g ≤ N := (by omega : g ≤ a + g + 2).trans (addBound_159 hcastAux g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (addBound_159 hcastAux g)
  have hPowEqLeTrans_9 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have isIntAdj72 : b ≤ 2 * (N + 1) ^ 6 := by
    have hg1 : g ≤ N + 1 := by omega
    have hD1 : D ≤ N + 1 := by omega
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) := by
      rw [hcposAux_3]
      exact Nat.mul_le_mul hg1
        (Nat.add_le_add_right (Nat.mul_le_mul hD1 (Nat.pow_le_pow_left hg1 2)) 1)
    have h4 : (N + 1) ^ 4 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) = (N + 1) ^ 4 + (N + 1) := by ring
    omega
  have hg₁ : g + b + D ≤ G N := by
    have := powBoundAux_356 hcastAux N
    omega
  set M := G (G N) with hM
  have encodeAux_9 : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (addBound_159 hcastAux _)
  set E := G (g + b) with hE
  have coreAux_94 : E ≤ M := hcastAux.1 (by omega)
  have hgECore : g < E := (by omega : g < a + (g + b) + 2).trans_le (addBound_159 hcastAux _)
  set g' := G M with hg'
  have hAddEqAddBound_3 : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (addBound_159 hcastAux _)
  have hCardEq_13 := powBoundAux_356 hcastAux M
  have hMulEqOne_2 : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have hCardEqMulLeMul_3 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have htLeRk : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have hPowEqPowBound : G g' ≤ G' g := by
    have hMulLeMulOfNonnegLeftEq_5 := powBoundAux_6 hcastAux (by norm_num : 5 ≤ 9) g
    exact hMulLeMulOfNonnegLeftEq_5.trans (step.2 g)
  have hLeMulOfPosLeftEq : E ≤ G' g := by
    have pointsAux_15 : G^[3] g ≤ G^[9] g := powBoundAux_6 hcastAux (by norm_num) g
    exact coreAux_94.trans (pointsAux_15.trans (step.2 g))
  obtain ⟨𝒜, hcov, hEt, pderivAux_13, hpts⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (mvPolyBoundedDegree_2 hvalid.2.2 (by omega)) (arithAux_127 hsize (by omega)) (by omega)
  have hcov' : BoundedDegreeCond_2 g' 𝒜 := boundedDegree_12 hcov ((hcastAux.1 hg₁).trans (by omega))
  have hPrimeAevalCond : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', AevalCond_2 I c' → SubfieldMvPolyCond 𝒜 p n E E c' :=
    fun p _ hp c' hc' => pderivAux_13 p n E c' (hD b p hp c' hc' (hgen p (hgECore.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with hvalidAux
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [hvalidAux]; exact_mod_cast this
  have hQ1Aux : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, hDenEq_3⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (hEt I hvalid.1) hPrimeAevalCond htLeRk hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ hQ1Aux.ne').symm)
  obtain ⟨-, hinv, oneLeExpExp, -, -⟩ := hvalid.1 F c t ϑ v hI hptAux.1 hptAux.2.1 hptAux.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have hValuePos_4 : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI hptAux.1 hptAux.2.1 hptAux.2.2).1
  have hv0Aux : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hMvPolyNeMulNeZero : ∀ f, 𝒞.mvP4 v u f ≠ 0 := fun f => mul_ne_zero (hv0Aux _) (Units.ne_zero _)
  obtain ⟨hD0, hPolyGtAlgebraMap, hz, hβ⟩ := hpts F c t ϑ v u hptAux
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  obtain ⟨-, hPowLeJ_5⟩ := logA F
  have hL1Aux : 1 ≤ logFinrank (G' g) F := (hPowLeJ_5 (G' g)).1
  have hLogFinrankEq_2 : logFinrank (G g') F ≤ logFinrank (G' g) F := (hPowLeJ_5 (G g')).2.2 _ hPowEqPowBound
  have hQ2Aux : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have hHahnSeriesEq : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ hQ2Aux
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le hHahnSeriesEq hL1Aux
    linarith
  have hJ0Aux : 0 ≤ J := by linarith
  have hClosedBallMembership : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ hQ2Aux hPowEqPowBound
  have hd0Aux : (0 : ℝ) < d := by rw [hSubEqD]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hgJ : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [hvalidAux]; linarith) hJ0Aux
  have hEvalDerivationEqBy : 1 * (d : ℝ) * J ≤
      infinitePlaceMult_2 (fun f => evalOver c x ϑ (𝒜.β f) / evalAt c x 𝒜.D) a' b' := by
    have hfunCore : (fun f => evalOver c x ϑ (𝒜.β f) / evalAt c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.mvP4 v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [hfunCore, FinitePlaceCore.powEqAdd_2 (fun f : ψ × Φ => 𝒞.mvP4 v u f.1) (fun f => v f.2)
      (fun f => hMvPolyNeMulNeZero _) (fun f => hv0Aux _) b D a' b']
    have hS : infinitePlaceMult_2 (fun f : ψ × Φ => 𝒞.mvP4 v u f.1) a' b' = infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ infinitePlaceMult_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := FinitePlaceCore.infinitePlaceLeLogHeight_2 sizes v hv0Aux y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := hvAux f
        rw [AbcStatement.ht, ← hSubEqD, div_le_iff₀ hd0Aux] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have finiteIndexAux_16 : (b : ℝ) = g * (D * g ^ 2 + 1) := by rw [hcposAux_3]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 := by positivity
    have h1 : (D * g ^ 2 + 1) * (d * J) ≤ (b : ℝ) * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ := by
      rw [finiteIndexAux_16]
      calc ((D : ℝ) * g ^ 2 + 1) * (d * J)
          ≤ (D * g ^ 2 + 1) * (g * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 + 1) * infinitePlaceMult_2 (𝒞.mvP4 v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * infinitePlaceMult_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * (d * J) := by ring
    have h4 : ((D : ℝ) * g ^ 2 + 1) * (d * J) = D * g ^ 2 * (d * J) + d * J := by ring
    have h5 : 1 * (d : ℝ) * J = d * J := by ring
    linarith
  have hdisc : logFinrank (G g') F ≤ ρ * J :=
    zLeMul hClosedBallMembership hXY hρ (by linarith [(hPowLeJ_5 (G g')).1])
      ((mul_le_mul_of_nonneg_left hLogFinrankEq_2 (by positivity)).trans hJA)
  have hCBound_4 : ∀ j, AbcStatement.ht (c j) ≤ ρ * J :=
    fun j => zLeMul hClosedBallMembership hXY hρ (valNonneg2 _) (hcJ j)
  have hxC : ∀ l, AbcStatement.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change AbcStatement.ht (t i) ≤ C * J
      rw [← oneLeExpExp i]
      exact (hvAux _).trans hgJ
    · exact (hu j).trans hgJ
  have hAbcStatementEqBy : AbcStatement.ht ϑ ≤ C * J := by
    rw [← hValuePos_4]
    have h1 := subLeLog (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := hvAux a₁
    have h4 := hvAux a₂
    rw [hvalidAux]
    linarith
  have filter54 : ∀ f, evalOver c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (hMvPolyNeMulNeZero f.1)) (pow_ne_zero _ (hv0Aux f.2)) h1.symm
  have hfin' : ∀ (w : FinitePlace F) i, w (evalOver c x ϑ (𝒜.z (b' w) i) / evalAt c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact elimLeOne (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have hLogEqBy_8 :
      ∀ (w : InfinitePlace F) i, w (evalOver c x ϑ (𝒜.z (a' w) i) / evalAt c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact elimLeOne (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, hH0, hdegAux, hcoefCore, htRank⟩ :=
    hDenEq_3 F J c x ϑ a' b' hdisc hI hCBound_4 hxC hAbcStatementEqBy hD0 hPolyGtAlgebraMap filter54 hfin' hLogEqBy_8 hEvalDerivationEqBy
  exact ⟨H, hH0, hdegAux.trans hLeMulOfPosLeftEq, fun α => (hcoefCore α).trans_eq (inv_mul_eq_div _ _), htRank⟩
end Arithmetic.RelativeForm
end
end
