import Conjectures.Goldbach.AlreadSumProduct.WittTaylorExpansion
import Conjectures.Goldbach.AlreadSumProduct.PadicValuations

set_option maxHeartbeats 2000000 in
section

/-
原证明由 Levent Alpöge、匿名合作者与 Claude 完成。
原版 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
原始项目 Arithmetic/project-03/src，节首 P.M 编号对应 P 目录内的原文件。
本版按证明依赖合并文件，重命名并适配 4.36.0，补充中文说明。
完整许可与声明见 AlreadSumProduct.lean。
https://www.apache.org/licenses/LICENSE-2.0
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
-/

/-! 研究绝对值与一阶形变。在维特坐标下展开方程并提升可分根。用增长函数约束多项式的次数和系数。 -/

/- P.M41555 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
namespace LieDerivativeTraces
/-- 证明 MvPolynomial.aeval f Q ∈ F γ。 -/ theorem rootMembership {K R σ : Type} [Field K] [CommRing R] [Algebra K R] (F : ℝ → Submodule K R)
    (hF : Monotone F) (h1 : (1 : R) ∈ F 0) (hmul : ∀ a b (y z : R), y ∈ F a → z ∈ F b → y * z ∈ F (a + b))
    (w : σ → ℝ) (f : σ → R) (hf : ∀ v, f v ∈ F (w v)) (Q : MvPolynomial σ K) (γ : ℝ)
    (hQ : ∀ m ∈ Q.support, Finsupp.weight w m ≤ γ) : MvPolynomial.aeval f Q ∈ F γ := by
  have hpowA : ∀ v (k : ℕ), f v ^ k ∈ F (k * w v) := by
    intro v k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have e : ((k + 1 : ℕ) : ℝ) * w v = k * w v + w v := by push_cast; ring
      rw [pow_succ, e]
      exact hmul _ _ _ _ ih (hf v)
  have hmonAux : ∀ m : σ →₀ ℕ, m.prod (fun v k => f v ^ k) ∈ F (Finsupp.weight w m) := by
    intro m
    refine Finsupp.induction m ?_ ?_
    · simpa using h1
    · intro v k m _ _ ih
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x k => f x ^ k) (pow_zero _), map_add, Finsupp.weight_single,
        nsmul_eq_mul]
      exact hmul _ _ _ _ (hpowA v k) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hF (hQ m hm) (hmonAux m))
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)
/-- 证明 (submodAux_17 p K n x) 单调。 -/ theorem monotoneAux_3 : Monotone (submodAux_17 p K n x) := by
  intro a b hab y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨Q, depIffSupp.2 fun m hm => (depIffSupp.1 hQ m hm).trans hab, rfl⟩
/-- 证明 y * z ∈ submodAux_17 p K n x (a + b)。 -/ theorem mulMemAdd {a b : ℝ} {y z : S} (hy : y ∈ submodAux_17 p K n x a) (hz : z ∈ submodAux_17 p K n x b) :
    y * z ∈ submodAux_17 p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨R, hR, rfl⟩ := Submodule.mem_map.1 hz
  exact Submodule.mem_map.2 ⟨Q * R, mulDep hQ hR, by simp⟩
/-- 证明 (1 : S) ∈ submodAux_17 p K n x 0。 -/ theorem submodZeroMemMem : (1 : S) ∈ submodAux_17 p K n x 0 := by
  classical
  refine Submodule.mem_map.2 ⟨1, depIffSupp.2 fun m hm => ?_, by simp⟩
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
  split_ifs at hm with h
  · subst h; simp [idlEqP]
  · exact absurd rfl hm
/-- 证明 (m : S) * y ∈ submodAux_17 p K n x γ。 -/ theorem mulMembership_16 (m : ℤ) {γ : ℝ} {y : S} (hy : y ∈ submodAux_17 p K n x γ) :
    (m : S) * y ∈ submodAux_17 p K n x γ := by
  rw [← zsmul_eq_mul]
  exact zsmul_mem hy m
/-- 证明左端属于 submodAux_17 p K n x (natBd p v)。 -/ theorem monomialMemPow (v : inrE fun _ : η => n) : (x v.1.1).coeff v.1.2 ∈ submodAux_17 p K n x (natBd p v) := by
  classical
  refine Submodule.mem_map.2 ⟨MvPolynomial.X v, depIffSupp.2 fun m hm => ?_, by simp [ev]⟩
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [idlEqP, Finsupp.weight_single]
/-- 证明给定的归属条件。 -/ theorem mvPolyMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {b : ℕ} (hb : 0 < b) :
    MvPolynomial.aeval e (MvPolynomial.esymm (Fin N) K b) ∈ submodAux_17 p K n x ((p : ℝ) / p ^ n) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  set s := Multiset.map e Finset.univ.val with hs
  have hcard : Multiset.card s = N := by simp [hs]
  rcases lt_or_ge N b with isIntAdj72 | isIntAdj72
  · rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ (by rw [hcard]; exact isIntAdj72)]
    simp
  · have hprodA : (s.map fun t => X - C t).prod = ∏ i, (X - C (e i)) := by
      rw [hs, Multiset.map_map]; rfl
    have hc := Multiset.prod_X_sub_C_coeff s (k := N - b) (by omega)
    rw [hprodA, hcard, Nat.sub_sub_self isIntAdj72] at hc
    obtain ⟨l, hl⟩ := he (N - b) (by omega)
    have hsbAux : s.esymm b = (-1) ^ b * (x l).coeff 0 := by
      rw [← hl, hc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨b, rfl⟩, one_mul]
    rw [hsbAux]
    have hvAux : (x l).coeff 0 ∈ submodAux_17 p K n x ((p : ℝ) / p ^ n) := by
      simpa [natBd] using monomialMemPow (K := K) x (⟨(l, 0), hn⟩ : inrE fun _ : η => n)
    rcases neg_one_pow_eq_or S b with h | h <;> rw [h]
    · simpa using hvAux
    · simpa using neg_mem hvAux
/-- 证明 ∑ i, e i ^ a 属于右端集合。 -/ theorem sumMemPow {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) (a : ℕ) :
    ∑ i, e i ^ a ∈ submodAux_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
  have hu : 0 ≤ (p : ℝ) / p ^ n := by positivity
  have key : ∀ a : ℕ, MvPolynomial.aeval e (MvPolynomial.psum (Fin N) K a) ∈
      submodAux_17 p K n x (a * ((p : ℝ) / p ^ n)) := by
    intro a
    refine Nat.strong_induction_on a fun a ih => ?_
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := mulMembership_16 x (N : ℤ) (submodZeroMemMem (K := K) (n := n) x)
      simpa [MvPolynomial.psum] using h
    · rw [MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) K a ha]
      simp only [map_sub, map_mul, map_sum, map_pow, map_neg, map_one, map_natCast]
      refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun c hc => ?_)
      · have h := mulMembership_16 x ((-1) ^ (a + 1) * a) (mvPolyMemPow (K := K) x e hn he ha)
        push_cast at h
        refine monotoneAux_3 (K := K) (n := n) x ?_ h
        have : (1 : ℝ) ≤ a := by exact_mod_cast ha
        nlinarith
      · obtain ⟨hc1, hc2Aux⟩ := Finset.mem_filter.1 hc
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc1
        have hC2NeNonZeroDivisors : 0 < c.1 ∧ c.1 < a := by simpa using hc2Aux
        have h := mulMembership_16 x ((-1) ^ c.1)
          (mulMemAdd x (mvPolyMemPow (K := K) x e hn he hC2NeNonZeroDivisors.1) (ih c.2 (by omega)))
        push_cast at h
        rw [← mul_assoc] at h
        refine monotoneAux_3 (K := K) (n := n) x ?_ h
        have h1 : (1 : ℝ) + c.2 ≤ a := by exact_mod_cast (by omega : 1 + c.2 ≤ a)
        nlinarith [mul_nonneg (sub_nonneg.2 h1) hu]
  simpa [MvPolynomial.psum] using key a
variable (K n) in
/-- 用子模定义 submodAux_348。 -/ def submodAux_348 {N : ℕ} (e : Fin N → S) (γ : ℝ) : Submodule K (Fin N → S) :=
  Submodule.span K {f | ∃ (a : ℕ) (s : S), s ∈ submodAux_17 p K n x (γ - a * ((p : ℝ) / p ^ n)) ∧
    f = fun i => e i ^ a * s}
/-- 证明 (submodAux_348 K n x e) 单调。 -/ theorem monotoneSubmod_3 {N : ℕ} (e : Fin N → S) : Monotone (submodAux_348 K n x e) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro f ⟨c, s, hs, rfl⟩
  exact ⟨c, s, monotoneAux_3 x (by linarith) hs, rfl⟩
/-- 证明左端属于 submodAux_348 K n x e 0。 -/ theorem submodMembership_57 {N : ℕ} (e : Fin N → S) : (1 : Fin N → S) ∈ submodAux_348 K n x e 0 :=
  Submodule.subset_span ⟨0, 1, by simpa using submodZeroMemMem (K := K) (n := n) x, by funext i; simp⟩
/-- 证明 f * g ∈ submodAux_348 K n x e (a + b)。 -/ theorem mulMemSubmod_8 {N : ℕ} (e : Fin N → S) {a b : ℝ} {f g : Fin N → S}
    (hf : f ∈ submodAux_348 K n x e a) (hg : g ∈ submodAux_348 K n x e b) : f * g ∈ submodAux_348 K n x e (a + b) := by
  have h := Submodule.mul_mem_mul hf hg
  unfold submodAux_348 at h
  rw [Submodule.span_mul_span] at h
  refine (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨c, s, hs, rfl⟩, _, ⟨d, t, ht, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨c + d, s * t, monotoneAux_3 x (le_of_eq ?_) (mulMemAdd x hs ht), ?_⟩
  · push_cast; ring
  · funext i; simp only [Pi.mul_apply]; ring
/-- 证明 ∑ i, f i ∈ submodAux_17 p K n x γ。 -/ theorem sumMembership_33 {N : ℕ} (e : Fin N → S) (hn : 0 < n)
    (he : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) {γ : ℝ} {f : Fin N → S}
    (hf : f ∈ submodAux_348 K n x e γ) : ∑ i, f i ∈ submodAux_17 p K n x γ := by
  let L : (Fin N → S) →ₗ[K] S :=
    { toFun := fun f => ∑ i, f i
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum] }
  suffices h : submodAux_348 K n x e γ ≤ (submodAux_17 p K n x γ).comap L from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, s, hs, rfl⟩
  have h := mulMemAdd x hs (sumMemPow (K := K) x e hn he a)
  rw [sub_add_cancel] at h
  change ∑ i, e i ^ a * s ∈ submodAux_17 p K n x γ
  rw [← Finset.sum_mul, mul_comm]
  exact h
end
end LieDerivativeTraces
open LieDerivativeTraces in
/-- 证明条件 PrimeCharPCond_74。 -/ theorem submodMemMap_2 : PrimeCharPCond_74 := by
  intro p _ K _ _ n N η S _ _ x e k hn he y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  refine sumMembership_33 x e hn he ?_
  simp only [AlgHom.toLinearMap_apply, ev]
  refine rootMembership (submodAux_348 K n x e) (monotoneSubmod_3 x e) (submodMembership_57 x e)
    (fun a b f g => mulMemSubmod_8 x e) (fun v => (1 : Option η → ℝ) v.1.1 * natBd p v) _ ?_ Q k
    fun m hm => depIffSupp.1 hQ m hm
  rintro ⟨⟨_ | l, j⟩, hj⟩
  · cases j with
    | zero => exact Submodule.subset_span ⟨1, 1, LieDerivativeTraces.monotoneAux_3 x (le_of_eq (by simp [natBd]))
        (LieDerivativeTraces.submodZeroMemMem (K := K) (n := n) x), by funext i; simp⟩
    | succ j => simp [WittVector.teichmuller_coeff_pos]
  · exact Submodule.subset_span ⟨0, _, by simpa [natBd] using monomialMemPow (K := K) x ⟨(l, j), hj⟩,
      by funext i; simp⟩
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M56388 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF Arithmetic.V Polynomial NumberField
/-- 证明关于系数的条件。 -/ theorem coeffEqAdd {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']
/-- 化简左端为 1。 -/ theorem mvPolyEqOne_2 {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : MvPolyAevalCond_6 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, coeffEqAdd]
  have h0 : expBd ε 0 = 1 := by
    rw [expBd, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, expBd ε i.succ = 0 := fun i => by
    simp [expBd, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']
/-- 证明 w y ≤ 1。 -/ theorem oneBound_9 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F} {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i
/-- 证明 v y ≤ 1。 -/ theorem oneBound_56 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F} {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i
/-- 证明条件 IdealMvPolyCond_68。 -/ theorem etaleLamElim_2 : IdealMvPolyCond_68 := by
  intro γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE etaleLam hτ hℬ hB r hr
  obtain ⟨ρ, hρ, hB⟩ := hB r hr
  refine ⟨ρ, hρ, fun F _ _ hd J c t ϑ a b hD hc hcJ htJ hValuePos_4 hDne hW hβ hzf hzi hδ => ?_⟩
  let t' : σ ⊕ Option ν → F := Sum.elim (fun l => t (.inl l)) fun o => o.elim ϑ fun l => t (.inr l)
  have ht't : t' ∘ Sum.map id some = t := by
    funext l
    cases l <;> rfl
  have hEvalDerivationEqZero : (𝒜.W.map (derivationAux_2 c t)).eval ϑ = 0 := by
    rw [eval_map]
    exact hW
  have hW' : (derivative (𝒜.W.map (derivationAux_2 c t))).eval ϑ ≠ 0 := by
    rw [derivative_map, eval_map]
    exact etaleLam F c t ϑ hc hDne hW
  have hN : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h | h
    · have h1 := (Polynomial.Monic.natDegree_eq_zero 𝒜.monic).1 h
      rw [evalDerivation, h1, eval₂_one] at hW
      exact absurd hW one_ne_zero
    · exact h
  have hτ1 := mvPolyEqOne_2 hN hE hτ F
  have hBD : derivationAux_2 c t' ℬ.D ≠ 0 := by
    have h := hℬ.ne_zero F c t'
    dsimp only at h
    rw [ht't] at h
    refine h hDne hEvalDerivationEqZero hW' (fun f => ?_) (by rw [hτ1]; exact one_ne_zero)
    rw [eval_map]
    exact hβ f
  have hvAux := hℬ.values F c t' (isUnit_iff_ne_zero.2 hBD)
  dsimp only at hvAux
  rw [ht't] at hvAux
  simp only [show t' (.inr none) = ϑ from rfl] at hvAux
  obtain ⟨u, hu, -, hvAux⟩ := hvAux
  have hη : (𝒜.W.map (derivationAux_2 c t)).eval ϑ * u = 0 := by rw [hEvalDerivationEqZero, zero_mul]
  have hAD : derivationAux_2 c t 𝒜.D ≠ 0 := hDne
  have hDerivativeEq_6 : ∀ f, evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D = evalDerivation c t ϑ (𝒜.β f) / derivationAux_2 c t 𝒜.D := by
    intro f
    obtain ⟨-, hWittVectorEqEval, -⟩ := hvAux f
    have h := hWittVectorEqEval (evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D) (mul_div_cancel₀ _ hBD)
    rw [eq_div_iff hAD, mul_comm, h, eval_map]
    rfl
  have key : ∀ f (Z : Base 𝒜.W.natDegree M ζ → F), (∀ w, derivationAux_2 c t' ℬ.D * Z w = evalDerivation c t' 0 (ℬ.z f w)) →
      ∀ w, Z w = 0 ∨ Z w = 1 ∨ Z w = -1 ∨ ∃ i, Z w = evalDerivation c t ϑ (𝒜.z f i) / derivationAux_2 c t 𝒜.D := by
    intro f Z hZImpl
    obtain ⟨hLatticeEqBy, -, hCons⟩ := hvAux f
    obtain ⟨h1, h2, h3, h4⟩ := hCons Z hZImpl
    simp only [hη, neg_zero] at h1 h2 h3
    have hDerivationNeNeZero : ((𝒜.β f).map (derivationAux_2 c t)).eval ϑ ≠ 0 := hLatticeEqBy.ne_zero
    have hinl : ∀ j : Fin 𝒜.W.natDegree, Z (.inl j) = if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hj := j.isLt
      rw [h1 j]
      split_ifs with h
      · have e1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have e0 : 𝒜.W.natDegree - (j : ℕ) - 1 = 0 := by omega
        rw [e0, e1, hasseDeriv_one, pow_zero, pow_one, mul_one]
        linear_combination -hu
      · rw [zero_pow (by omega), mul_zero, zero_mul]
    intro w
    rcases w with j | ⟨_ | i, j⟩ | ⟨⟩
    · rw [hinl]
      split_ifs
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl rfl
    · have h := h3 j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        exact Or.inr (Or.inl (mul_left_cancel₀ hDerivationNeNeZero (h.trans (mul_one _).symm)))
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hDerivationNeNeZero)
    · have h := h2 i j
      by_cases hj : (j : ℕ) = 0
      · rw [hj, hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h
        refine Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))
        rw [eq_div_iff hAD, mul_comm, h, eval_map]
        rfl
      · rw [zero_pow hj, mul_zero] at h
        exact Or.inl ((mul_eq_zero.1 h).resolve_left hAD)
    · rw [show (fun j => Z (.inl j)) = _ from funext hinl, hτ1, one_mul] at h4
      exact Or.inr (Or.inl h4)
  have hZImpl : ∀ f w, derivationAux_2 c t' ℬ.D * (evalDerivation c t' 0 (ℬ.z f w) / derivationAux_2 c t' ℬ.D) = evalDerivation c t' 0 (ℬ.z f w) :=
    fun f w => by field_simp
  have hRkE : AbcStatement.ht (0 : F) ≤ C * J := by
    have h0 : AbcStatement.ht (0 : F) = 0 := by simp [AbcStatement.ht, Height.logHeight₁_zero]
    have hn : 0 ≤ AbcStatement.ht ϑ := div_nonneg (Height.zero_le_logHeight₁ ϑ) (Nat.cast_nonneg _)
    rw [h0]
    exact hn.trans hValuePos_4
  refine hB F hd J c t' 0 a b hD hc hcJ ?_ hRkE hBD ?_ ?_ ?_ ?_ ?_
  · rintro (l | _ | l)
    exacts [htJ _, hValuePos_4, htJ _]
  · rw [evalDerivation, hℬ.trivial, eval₂_X]
  · intro f h0
    have h := hDerivativeEq_6 f
    rw [h0, zero_div] at h
    exact div_ne_zero (hβ f) hAD h.symm
  · intro w i
    exact oneBound_9 w (hzf w) (key (b w) _ (hZImpl (b w)) i)
  · intro v i
    exact oneBound_56 v (hzi v) (key (a v) _ (hZImpl (a v)) i)
  · rw [show (fun f => evalDerivation c t' 0 (ℬ.β f) / derivationAux_2 c t' ℬ.D) = _ from funext hDerivativeEq_6]
    exact hδ
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M03421 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond.MvPolyAevalCond_25
open Polynomial
/-- 给出 f (expBd ε i) 的等价表达式。 -/ theorem expBoundEq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A) (i : Fin N) :
    f (expBd ε i) = expBd (fun j => f (ε j)) i := by
  have hg : (∏ j, (X - C (ε j))).map f = ∏ j, (X - C (f (ε j))) := by
    simp [Polynomial.map_prod]
  simp only [expBd, map_mul, ← hg, derivative_map, eval_map, eval₂_hom]
/-- 给出 f ((∏ i, (X - C (ε i))).coeff j) 的等价表达式。 -/ theorem coeffEq_60 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A)
    (j : ℕ) : f ((∏ i, (X - C (ε i))).coeff j) = (∏ i, (X - C (f (ε i)))).coeff j := by
  rw [← coeff_map]
  simp [Polynomial.map_prod]
/-- 化简左端为 expBd ε (σ i)。 -/ theorem expBoundEq_8 {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    expBd (fun j => ε (σ j)) i = expBd ε (σ i) := by
  have h : ∏ j, (X - C (ε (σ j))) = ∏ j, (X - C (ε j)) := Equiv.prod_comp σ fun j => X - C (ε j)
  simp only [expBd, h]
/-- 证明含系数的等式。 -/ theorem mvPolyEq_305 {N : ℕ} (j : ℕ) (hj : j ≤ N) :
    (∏ i : Fin N, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j =
      (-1) ^ (N - j) * MvPolynomial.esymm (Fin N) ℤ (N - j) := by
  have h := Multiset.prod_X_sub_C_coeff
    (Finset.univ.val.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)) (k := j) (by simpa using hj)
  simp only [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  rw [MvPolynomial.esymm_eq_multiset_esymm, ← h]
  rfl
end Arithmetic.V.UniformlyEncardCond.MvPolyAevalCond_25
namespace Arithmetic.V.UniformlyEncardCond
open Polynomial MvPolyAevalCond_25
/-- 证明条件 MvPolyAevalCond_25。 -/ theorem mvPolyExpBound : MvPolyAevalCond_25 := by
  intro N E
  let P : MvPolynomial (Fin N) ℤ := ∑ i, expBd MvPolynomial.X i ^ E
  have hsymm : P ∈ MvPolynomial.symmetricSubalgebra (Fin N) ℤ := by
    rw [MvPolynomial.mem_symmetricSubalgebra]
    intro σ
    have hw : ∀ i, MvPolynomial.rename ⇑σ (expBd (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i) =
        expBd MvPolynomial.X (σ i) := by
      intro i
      have h := expBoundEq (MvPolynomial.rename ⇑σ : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ).toRingHom
        MvPolynomial.X i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at h
      rw [h]
      exact expBoundEq_8 MvPolynomial.X σ i
    simp only [P, map_sum, map_pow, hw]
    exact Equiv.sum_comp σ fun i => expBd MvPolynomial.X i ^ E
  obtain ⟨ρ, hρ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin N) (R := ℤ) (n := N) (by simp) ⟨P, hsymm⟩
  have hvalAux : (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.comp (MvPolynomial.esymmAlgHom (Fin N) ℤ N) =
      MvPolynomial.aeval fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    ext i
    simp [MvPolynomial.esymmAlgHom]
  have hLamBd4 : MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1)) ρ = P := by
    rw [← hvalAux, AlgHom.comp_apply, hρ]
    rfl
  let c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have hc : ∀ i : Fin N, (-1) ^ ((i : ℕ) + 1) * c (Fin.rev i) = MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    intro i
    have h1 : N - (Fin.rev i : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_rev]
      omega
    simp only [c, mvPolyEq_305 _ (Fin.rev i).isLt.le, h1, ← mul_assoc, ← mul_pow]
    simp
  let τ : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.aeval (fun i : Fin N => (-1) ^ ((i : ℕ) + 1) * MvPolynomial.X (Fin.rev i)) ρ
  have hτ : MvPolynomial.aeval c τ = P := by
    rw [← hLamBd4, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, hc]
  refine ⟨τ, fun S _ ε => ?_⟩
  have realAux_113 : (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) = fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := coeffEq_60 (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [realAux_113, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, hτ]
  simp only [P, map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := expBoundEq (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M00111 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open Polynomial
variable {S : Type} [CommRing S]
/-- 化简左端为 (∏ j, (X - C (Θ j))).eval ϑ * u。 -/ theorem univEqEval {N : ℕ} (Θ : Fin N → S) (ϑ u : S) (i : Fin N) :
    (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u * (ϑ - Θ i) = (∏ j, (X - C (Θ j))).eval ϑ * u := by
  rw [eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => eval ϑ (X - C (Θ j))) (Finset.mem_univ i)]
  simp only [eval_sub, eval_X, eval_C]
  ring
/-- 化简左端为 ∏ i ∈ s, (C (ϑ - Θ i) + X)。 -/ theorem prodEq_35 {ι : Type} (s : Finset ι) (Θ : ι → S) (ϑ : S) :
    (∏ i ∈ s, (X - C (Θ i))).comp (X + C ϑ) = ∏ i ∈ s, (C (ϑ - Θ i) + X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons, mul_comp, ih, sub_comp, X_comp, C_comp, C_sub]
    ring
/-- 给出 e ^ M * a.eval θ 的等价表达式。 -/ theorem evalEqHasseDeriv (a : S[X]) (M : ℕ) (ha : a.natDegree ≤ M) (ϑ θ e η : S)
    (he : e * (ϑ - θ) = η) :
    e ^ M * a.eval θ = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * e ^ (M - j) := by
  have h1 : a.eval θ = (taylor ϑ a).eval (θ - ϑ) := by rw [taylor_eval, sub_add_cancel]
  rw [h1, eval_eq_sum_range' (show (taylor ϑ a).natDegree < M + 1 by rw [natDegree_taylor]; omega),
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
  rw [taylor_coeff, ← he, show -(e * (ϑ - θ)) = e * (θ - ϑ) by ring, mul_pow,
    show e ^ M = e ^ (M - j) * e ^ (j : ℕ) by rw [← pow_add, Nat.sub_add_cancel hj]]
  ring
/-- 给出 (∏ i, (X - C (ε i))).coeff j 的等价表达式。 -/ theorem coeffEqHasseDeriv {N : ℕ} [IsDomain S] (Θ : Fin N → S) (ϑ u η : S) (ε : Fin N → S)
    (hη : (∏ i, (X - C (Θ i))).eval ϑ * u = η) (hε : ∀ i, ε i * (ϑ - Θ i) = η) (h0 : η ≠ 0) (j : ℕ)
    (hj : j < N) :
    (∏ i, (X - C (ε i))).coeff j =
      (-1) ^ (N - j) * (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ * η ^ (N - j - 1) * u := by
  have hWt : (∏ i, (X - C (Θ i))).eval ϑ = ∏ i, (ϑ - Θ i) := by simp [eval_prod]
  rw [hWt] at hη
  have hPolyGtMap : (∏ i, (ϑ - Θ i)) ≠ 0 := by
    rintro h
    exact h0 (by rw [← hη, h, zero_mul])
  have hprodA : C (∏ i, (ϑ - Θ i)) * ∏ i, (X - C (ε i)) = ∏ i, (C (ϑ - Θ i) * X + C (-η)) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← hε i, C_neg, C_mul]
    ring
  have key1Impl : (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j =
      (∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A, (ϑ - Θ i) else 0) *
        (-η) ^ (N - j) := by
    rw [← coeff_C_mul, hprodA, Finset.prod_add, finsetSum_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← map_prod C (fun i => ϑ - Θ i) A, ← C_pow, mul_right_comm, ← C_mul, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    split_ifs with h <;> simp [h]
  have key2Impl : (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ =
      ∑ A ∈ (Finset.univ : Finset (Fin N)).powerset, if j = A.card then ∏ i ∈ A, (ϑ - Θ i) else 0 := by
    rw [← taylor_coeff, taylor_apply, prodEq_35, Finset.prod_add, finsetSum_coeff]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hA : A.card ≤ N := by simpa using A.card_le_univ
    rw [Finset.prod_const, ← map_prod C (fun i => ϑ - Θ i) A, coeff_C_mul_X_pow,
      ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
    exact if_congr (by constructor <;> intro h <;> omega) rfl rfl
  obtain ⟨s, h1, h2⟩ : ∃ s : S, (∏ i, (ϑ - Θ i)) * (∏ i, (X - C (ε i))).coeff j = s * (-η) ^ (N - j) ∧
      (hasseDeriv (N - j) (∏ i, (X - C (Θ i)))).eval ϑ = s := ⟨_, key1Impl, key2Impl⟩
  apply mul_left_cancel₀ hPolyGtMap
  obtain ⟨m, hm⟩ : ∃ m, N - j = m + 1 := ⟨N - j - 1, by omega⟩
  rw [h1, h2, show N - j - 1 = m by omega, hm, neg_pow η]
  linear_combination (-(-1 : S) ^ (m + 1) * s * η ^ m) * hη
/-- 证明条件 IsDomainEvalCond。 -/ theorem minpolyNe : IsDomainEvalCond := by
  intro S _ _ N Θ ϑ u W η ε _ h0
  have h1 : ∀ i, ε i * (ϑ - Θ i) = η := fun i => univEqEval Θ ϑ u i
  exact ⟨h1, fun j hj => coeffEqHasseDeriv Θ ϑ u η ε rfl h1 h0 j hj,
    fun M a i ha => evalEqHasseDeriv a M ha ϑ (Θ i) (ε i) η (h1 i)⟩
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M61282 -/
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open Polynomial
namespace PrimeCharPCond_36
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]
/-- 给出 (g.eval x).coeff 0 的等价表达式。 -/ theorem powerSeriesEq (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm
/-- 选取 θ 使 g.eval θ = 0。 -/ theorem evalEqCoeff_3 [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X]) (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := Arithmetic.VerschiebungFrobeniusExistsEqPowTheory.isAdicIdeal3 p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), Arithmetic.VerschiebungFrobeniusExistsEqPowTheory.wittVectorIffCoeff_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, resAux_20⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, powerSeriesEq, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [powerSeriesEq, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map]; exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 resAux_20
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)
end PrimeCharPCond_36
/-- 证明条件 PrimeCharPCond_36。 -/ theorem wittVectorConstantCoeff : PrimeCharPCond_36 := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have hNatDegreeEq_11 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree,
      hNatDegreeEq_11]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have oneLeExpExp : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine PrimeCharPCond_36.evalEqCoeff_3 W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω)) (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ hFrame4 using oneLeExpExp
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [hFrame4] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have hInjectiveEqCoeff : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map hInjectiveEqCoeff Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have hMultisetEqNatDegree : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW hMultisetEqNatDegree]
  rw [← heq, Multiset.map_map]
  rfl
end Arithmetic.V.UniformlyEncardCond
end
end

/- P.M42313 -/
section
namespace Arithmetic.V.UniformlyEncardCond
/-- 由 etaleLamForms 推出 ArithAbelianHeightsCond_5。 -/ theorem logAux_28 : ArithAbelianHeightsCond_5 :=
  etaleLamForms mvPolyExpBound valuesDsimp_2
    (bGtTrace monotoneWittVector (succPosHaveI monotoneWittVector arithmeticAux_206 submodMemMap submodMemMap_2) minpolyNe wittVectorConstantCoeff baseChangeToAffine)
    etaleLamElim_2
end Arithmetic.V.UniformlyEncardCond
end

/- P.M79905 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open APF APF.PPM.WCP Arithmetic.V
/-- 由 elim 构造 elimAux_46。 -/ def elimAux_46 {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : Pt p ι S) (Z : φ → Pt p ζ S)
    (β : φ → WittVector p S) : Pt p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)
variable {p : ℕ} [Fact p.Prime]
/-- 证明两组条件等价。 -/ private theorem wittIffCoeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2
/-- 给出维特向量映射的等价表达式。 -/ private theorem wittVectorEqDerivation {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (derivationAux_2 c x P) =
      derivationAux_2 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (derivationAux_2 c x) =
      derivationAux_2 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · intro v
      cases v <;> simp [derivationAux_2]
  exact RingHom.congr_fun h P
/-- 证明两侧 truncate 的值相同。 -/ private theorem wittVectorEq_30 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (derivationAux_2 c x P) = WittVector.truncate n (derivationAux_2 c x' P) := by
  have e : (WittVector.truncate n).comp (derivationAux_2 c x) =
      (WittVector.truncate n).comp (derivationAux_2 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · intro v
      cases v <;> simp [derivationAux_2, h]
  exact RingHom.congr_fun e P
/-- 给出 WittVector.truncate n a 的等价表达式。 -/ private theorem wittVectorEq_35 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (hdd : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hdd]
/-- 化简左端为 WittVector.map (algebraMap K C) w。 -/ private theorem wittVectorEq_17 {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]
/-- 给出维特向量映射的等价表达式。 -/ private theorem wittVectorEqDerivation_2 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (derivationAux_2 (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      derivationAux_2 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [wittVectorEqDerivation]
  simp only [wittVectorEq_17]
/-- 给出 evalDerivation c x 0 a 的等价表达式。 -/ private theorem evalDerivationEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalDerivation c x 0 a = derivationAux_2 c x (a.coeff 0) := by
  rw [evalDerivation, Polynomial.eval₂_at_zero]
omit [Fact p.Prime] in
/-- 证明 ev K dep z Q = ev K dep z' Q。 -/ private theorem evalId5L {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : Pt p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : psIdl K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : inrE dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]
/-- 化简左端为 f (ev K dep z Q)。 -/ private theorem aevalEq_11 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : Pt p ι B) (Q : psIdl K dep) :
    ev K dep (Pt.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, Pt.map, WittVector.map_coeff]
omit [Fact p.Prime] in
/-- 给出 ev K dep z (MvPolynomial.X v) 的等价表达式。 -/ private theorem depEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : Pt p ι S) (v : inrE dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _
omit [Fact p.Prime] in
/-- 证明 ev K dep (aevalId p dep K) Q = Q。 -/ private theorem depEqQ {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : psIdl K dep) :
    ev K dep (aevalId p dep K) Q = Q := by
  have h : (fun v : inrE dep => (aevalId p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp only [aevalId, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]
/-- 证明两侧 truncate 的值相同。 -/ private theorem wittVectorEq_24 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p))
    {S : Type} [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ResGeo.PFC p) (fun _ : ι => n) x : _ →+* S)
        (derivationAux_2
          (fun g => WittVector.map
            (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)) (c g))
          (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) P)) := by
  rw [wittVectorEqDerivation_2]
  apply wittVectorEq_30
  intro l
  rw [wittIffCoeff]
  intro j hj
  simp only [aevalId, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (depEqCoeff (K := ResGeo.PFC p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm
/-- 给出 Pt.map g (elimAux_46 x Z β) 的等价表达式。 -/ private theorem elimEq_41 {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : Pt p ι A) (Z : φ → Pt p ζ A) (β : φ → WittVector p A) :
    Pt.map g (elimAux_46 x Z β) =
      elimAux_46 (Pt.map g x) (fun f => Pt.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl
/-- 证明所列各项维特向量条件。 -/ theorem wittVectorNeDerivation {γ σ ν ζ φ : Type} (ℬ : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (hW : ℬ.W = Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (ResGeo.PFC p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (ResGeo.PFC p) Ω)
      (x₀ : Pt p (σ ⊕ ν) Ω) (Z₀ : φ → Pt p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        evalDerivation (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        evalDerivation (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : psIdl (ResGeo.PFC p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (ResGeo.PFC p) _ (elimAux_46 x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S]
          (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
          (derivationAux_2 c' x ℬ.D).coeff 0 ≠ 0 → evalDerivation c' x Θ ℬ.W = 0 →
          (∀ f i, derivationAux_2 c' x ℬ.D * Z f i = evalDerivation c' x Θ (ℬ.z f i)) →
          (∀ f, derivationAux_2 c' x ℬ.D * β f = evalDerivation c' x Θ (ℬ.β f)) →
          ev (ResGeo.PFC p) _ (elimAux_46 x Z β) G = 0 := by
  classical
  obtain ⟨logDetGt, hdU⟩ : ∃ d : psIdl (ResGeo.PFC p) (fun _ : σ ⊕ ν => n),
      (derivationAux_2
        (fun g => WittVector.map
          (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n)) (c g))
        (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x ℬ.D).coeff 0 =
        ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x logDetGt := by
    intro S _ _ x
    rw [wittIffCoeff.1 (wittVectorEq_24 n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : logDetGt = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
  have hpowA := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away logDetGt) := IsLocalization.isDomain_localization hpowA
  have : CharP (Localization.Away logDetGt) p :=
    charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)).injective p
  let i₀ := IsScalarTower.toAlgHom (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n)
    (Localization.Away logDetGt)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away logDetGt) hpowA
  let x₀ : Pt p (σ ⊕ ν) (Localization.Away logDetGt) :=
    Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))
  let c₀ := fun g => WittVector.map (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)) (c g)
  have hDerivationEq : (derivationAux_2 c₀ x₀ ℬ.D).coeff 0 = i₀ logDetGt := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (wittVectorEqDerivation_2 i₀ c (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ logDetGt) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away logDetGt) logDetGt
  let u := WittVector.mkUnit (a := hu.unit) (A := derivationAux_2 c₀ x₀ ℬ.D)
    (by rw [hDerivationEq, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away logDetGt)) = derivationAux_2 c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → Pt p ζ (Localization.Away logDetGt) := fun f i =>
    ↑u⁻¹ * derivationAux_2 c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away logDetGt) := fun f =>
    ↑u⁻¹ * derivationAux_2 c₀ x₀ ((ℬ.β f).coeff 0)
  have dependsOnAux_13 : ∀ f i, derivationAux_2 c₀ x₀ ℬ.D * Z₀ f i = derivationAux_2 c₀ x₀ ((ℬ.z f i).coeff 0) := fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, derivationAux_2 c₀ x₀ ℬ.D * β₀ f = derivationAux_2 c₀ x₀ ((ℬ.β f).coeff 0) := fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away logDetGt))
  let ι₀ : Localization.Away logDetGt →+* Ω₀ := (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).comp
    (algebraMap (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  have hInjectiveEqAlgebraMap_2 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  let alg : Algebra (ResGeo.PFC p) Ω₀ :=
    (ι₀.comp (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt))).toAlgebra
  let j₀ : Localization.Away logDetGt →ₐ[ResGeo.PFC p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hMulLeAdd : Function.Injective j₀ := hInjectiveEqAlgebraMap_2
  have hSpecNeWittVector : ∀ P, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (derivationAux_2 c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 j₀ c x₀ P).symm
  have htRank : ∀ Q, ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [aevalEq_11]
    change j₀ (ev _ _ (Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))) Q) = _
    rw [aevalEq_11, depEqQ]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, Pt.map (j₀ : _ →+* Ω₀) x₀,
    fun f => Pt.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (hMulLeAdd ((htRank a).symm.trans (hab.trans (htRank b))))
  · rw [hSpecNeWittVector, WittVector.map_coeff, hDerivationEq]
    intro h
    exact hu.ne_zero (hMulLeAdd (h.trans (map_zero j₀).symm))
  · intro f i
    rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← dependsOnAux_13 f i, map_mul]
    rfl
  · intro f
    rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (ResGeo.PFC p) _ (elimAux_46 x₀ Z₀ β₀) G = 0 := by
    apply hMulLeAdd
    rw [map_zero, ← aevalEq_11, elimEq_41]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD hMonic hZImpl hβ
  have hΘ : Θ = 0 := by rwa [hW, evalDerivation, Polynomial.eval₂_X] at hMonic
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
  let hMap_299 := ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x
  have hφ : hMap_299 logDetGt ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away logDetGt →+* S :=
    IsLocalization.lift (M := Submonoid.powers logDetGt) (g := (hMap_299 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away logDetGt) a) = hMap_299 a := fun a =>
    IsLocalization.lift_eq _ a
  have finsuppSingle_55 : ∀ r, ψ (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt) r) =
      algebraMap (ResGeo.PFC p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n),
      hψ]
    exact hMap_299.commutes r
  let hMap_302 : Localization.Away logDetGt →ₐ[ResGeo.PFC p] S := { ψ with commutes' := finsuppSingle_55 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (Pt.map (hMap_302 : _ →+* S) x₀ l) := by
    intro l
    rw [wittIffCoeff]
    intro j hj
    have hu : (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aevalId, hj]
    change _ = hMap_302 (i₀ ((aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (depEqCoeff (K := ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hmapS : ∀ P, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g))
      (Pt.map (hMap_302 : _ →+* S) x₀) P = WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 hMap_302 c x₀ P).symm
  have htrAux : ∀ P, WittVector.truncate n
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ P)) := by
    intro P
    rw [← hmapS]
    exact wittVectorEq_30 n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ℬ.D) *
        WittVector.map (hMap_302 : _ →+* S) (Z₀ f i) =
        WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, dependsOnAux_13 f i]
    exact wittVectorEq_35 n hD (htrAux ℬ.D) (htrAux _) ((hZImpl f i).trans (evalDerivationEqDerivation _ _ _)) h'
  have hWittVecE : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ℬ.D) *
        WittVector.map (hMap_302 : _ →+* S) (β₀ f) =
        WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact wittVectorEq_35 n hD (htrAux ℬ.D) (htrAux _) ((hβ f).trans (evalDerivationEqDerivation _ _ _)) h'
  have e := congrArg hMap_302 hE
  rw [map_zero, ← aevalEq_11, elimEq_41] at e
  rw [← e]
  refine evalId5L (K := ResGeo.PFC p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact wittIffCoeff.1 (hx l) j hj
  · exact wittIffCoeff.1 (hZS f i) j hj
  · exact wittIffCoeff.1 (hWittVecE f) j hj
end Arithmetic.LeadInlCarrier
end
end

/- P.M90889 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain MapRingEquivApplyMapRingHomApplyTheory
namespace SubLeSubImpliesTrueTheory_2
section GenLogCond
variable {L : Type} [Field L] [NumberField L]
/-- 用有限和定义 disjointUnionA。 -/ def disjointUnionA (S : Finset Nat.Primes) (f : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' : (L ≃ₐ[ℚ] L) → ℝ) : ℝ :=
  ∑ q ∈ S, ∑ h, f q h * Real.log (q : ℕ) + ∑ h, f' h
/-- 给出 disjointUnionA S (f + g) (f' + g') 的等价表达式。 -/ theorem disjointUnionEq_3 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    disjointUnionA S (f + g) (f' + g') = disjointUnionA S f f' + disjointUnionA S g g' := by
  simp only [disjointUnionA, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring
/-- 给出 disjointUnionA S (f - g) (f' - g') 的等价表达式。 -/ theorem disjointUnionEq_5 (S : Finset Nat.Primes) (f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ) (f' g' : (L ≃ₐ[ℚ] L) → ℝ) :
    disjointUnionA S (f - g) (f' - g') = disjointUnionA S f f' - disjointUnionA S g g' := by
  simp only [disjointUnionA, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring
/-- 给出 disjointUnionA 的计算公式。 -/ theorem disjointUnionEq (S : Finset Nat.Primes) {ι : Type} (t : Finset ι) (f : ι → Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ)
    (f' : ι → (L ≃ₐ[ℚ] L) → ℝ) : disjointUnionA S (∑ a ∈ t, f a) (∑ a ∈ t, f' a) = ∑ a ∈ t, disjointUnionA S (f a) (f' a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [disjointUnionA]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, disjointUnionEq_3, ih]
/-- 估计 disjointUnionA S f f' 的上界。 -/ theorem disjointUnionBound_3 (S : Finset Nat.Primes) {f g : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ} {f' g' : (L ≃ₐ[ℚ] L) → ℝ}
    (hf : ∀ q ∈ S, ∀ h, f q h ≤ g q h) (hf' : ∀ h, f' h ≤ g' h) : disjointUnionA S f f' ≤ disjointUnionA S g g' :=
  (add_le_add) (Finset.sum_le_sum fun q hq => Finset.sum_le_sum fun h _ =>
    mul_le_mul_of_nonneg_right (hf q hq h) (Real.log_natCast_nonneg _)) (Finset.sum_le_sum fun h _ => hf' h)
/-- 用理想定义 primesAux_15。 -/ def primesAux_15 (w : Nat.Primes → PrA L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q h => pMemIdeal (w q) q (h y)
/-- 用理想定义 primesAux_13。 -/ def primesAux_13 (w : Nat.Primes → PrA L) (y : L) : Nat.Primes → (L ≃ₐ[ℚ] L) → ℝ := fun q h => max (pMemIdeal (w q) q (h y)) 0
/-- 用对数定义 logAux_106。 -/ def logAux_106 (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => -Real.log ‖τ (h y)‖
/-- 用对数定义 maxLog_5。 -/ def maxLog_5 (τ : L →+* ℂ) (y : L) : (L ≃ₐ[ℚ] L) → ℝ := fun h => max (-Real.log ‖τ (h y)‖) 0
/-- 给出 primesLog_2 的计算公式。 -/ theorem primesLogEqDisjointUnion (w : Nat.Primes → PrA L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) (S : Finset Nat.Primes)
    (hS : ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, φ (pMemIdeal (w q) q (h y)) = 0) :
    primesLog_2 w τ φ y * Nat.card (L ≃ₐ[ℚ] L) =
      disjointUnionA S (fun q h => φ (pMemIdeal (w q) q (h y))) (fun h => φ (-Real.log ‖τ (h y)‖)) := by
  have hG : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) ≠ 0 := by
    have : 0 < Nat.card (L ≃ₐ[ℚ] L) := Nat.card_pos
    positivity
  unfold primesLog_2 disjointUnionA
  rw [div_mul_cancel₀ _ hG]
  simp only [finsum_eq_sum_of_fintype]
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun q hq => ?_]
  by_contra hqS
  exact hq (by simp [hS q hqS])
end GenLogCond
section Local
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] {d s : ℕ}
/-- 用有限和定义 maxVal。 -/ def maxVal (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (grA : Fin d → Fin s → L) (A : Fin s → Fin d) (W : PrA L) (q : ℕ)
    (P : Fin d → PrA F) : ℝ :=
  ∑ a, (maxAux_10 (pMemIdeal W q) (σ (A a) x₀) - valuationAux_14 W (σ (A a) x₀) (valIdL (P (A a)) (q : F)).toNat) -
    (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + pMemIdeal W q (d.factorial : L)) + 1 else 0) -
    pMemIdeal W q (Matrix.of fun a => grA (A a)).det
/-- 估计有限和的上界。 -/ theorem maxLeMaxVal (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (grA : Fin d → Fin s → L) (A : Fin s → Fin d) {w : PrA L}
    {q : ℕ} (hw : Over w q) (h : L ≃ₐ[ℚ] L) (P : Fin d → PrA F) :
    ∑ a, (max (pMemIdeal w q (h (σ (A a) x₀))) 0 + pMemIdeal w q (h (1 - σ (A a) x₀))) -
        ∑ a, valuationAux_14 (heightOneSpectrumComap h w) (σ (A a) x₀) (valIdL (P (A a)) (q : F)).toNat -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + pMemIdeal w q (d.factorial : L)) + 1 else 0) -
        pMemIdeal w q (h (Matrix.of fun a => grA (A a)).det) ≤
      maxVal σ x₀ grA A (heightOneSpectrumComap h w) q P := by
  have algebraMapAux_149 : ∀ y : L, max (pMemIdeal w q (h y)) 0 + pMemIdeal w q (h (1 - y)) ≤ maxAux_10 (pMemIdeal (heightOneSpectrumComap h w) q) y := by
    intro y
    have := maxBound_17 (overAux_5 h hw) y
    rwa [adicAbvEq, adicAbvEq] at this
  have hsum : ∑ a, (max (pMemIdeal w q (h (σ (A a) x₀))) 0 + pMemIdeal w q (h (1 - σ (A a) x₀))) -
      ∑ a, valuationAux_14 (heightOneSpectrumComap h w) (σ (A a) x₀) (valIdL (P (A a)) (q : F)).toNat ≤
      ∑ a, (maxAux_10 (pMemIdeal (heightOneSpectrumComap h w) q) (σ (A a) x₀) -
        valuationAux_14 (heightOneSpectrumComap h w) (σ (A a) x₀) (valIdL (P (A a)) (q : F)).toNat) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun a _ => by linarith [algebraMapAux_149 (σ (A a) x₀)]
  unfold maxVal
  simp only [adicAbvEq, map_natCast]
  linarith
/-- 用有限和定义 maxLog_6。 -/ def maxLog_6 (x : Fin d → L) (grA : Fin d → Fin s → L) (A : Fin s → Fin d) (φ : L →+* ℂ) : ℝ :=
  ∑ a, maxAux_10 (fun y => -Real.log ‖φ y‖) (x (A a)) - s * (Real.log 2 - Real.log (d.factorial : ℝ)) +
    Real.log ‖φ (Matrix.of fun a => grA (A a)).det‖
/-- 估计有限和的上界。 -/ theorem maxLeMaxLog (x : Fin d → L) (grA : Fin d → Fin s → L) (A : Fin s → Fin d) (τ : L →+* ℂ) (h : L ≃ₐ[ℚ] L) :
    ∑ a, (max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖) -
        s * (2 * Real.log 2 - Real.log (d.factorial : ℝ)) - -Real.log ‖τ (h (Matrix.of fun a => grA (A a)).det)‖ ≤
      maxLog_6 x grA A (τ.comp (h : L →+* L)) := by
  have algebraMapAux_149 : ∀ a, max (-Real.log ‖τ (h (x (A a)))‖) 0 + -Real.log ‖τ (h (1 - x (A a)))‖ - Real.log 2 ≤
      maxAux_10 (fun y => -Real.log ‖(τ.comp (h : L →+* L)) y‖) (x (A a)) :=
    fun a => maxBound_13 (τ.comp (h : L →+* L)) (x (A a))
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => algebraMapAux_149 a
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  unfold maxLog_6
  have : ‖(τ.comp (h : L →+* L)) (Matrix.of fun a => grA (A a)).det‖ = ‖τ (h (Matrix.of fun a => grA (A a)).det)‖ := rfl
  rw [this]
  linarith
/-- 证明所列各项赋值条件。 -/ theorem valuationEq_104 (τ : F →ₐ[ℚ] L) {P : PrA F} {W : PrA L} (hP : ∀ y, P.valuation F y < 1 ↔ W.valuation L (τ y) < 1)
    {x₀ : F} (hx0 : x₀ ≠ 0) (hx1 : x₀ ≠ 1) (q : ℕ) :
    valuationAux_14 W (τ x₀) (valIdL P (q : F)).toNat =
      if P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1 then 1 - 1 / (valIdL P (q : F) : ℝ) else 1 := by
  have e1 := valuationIff_13 hP hx0
  have e2 : P.valuation F (x₀ - 1) = 1 ↔ W.valuation L (1 - τ x₀) = 1 := by
    rw [Valuation.map_sub_swap, ← map_one τ, ← map_sub]
    exact valuationIff_13 hP (sub_ne_zero.2 hx1.symm)
  have hcast : (((valIdL P (q : F)).toNat : ℕ) : ℝ) = (valIdL P (q : F) : ℝ) := by
    have h0 : ((valIdL P (q : F)).toNat : ℤ) = valIdL P (q : F) :=
      Int.toNat_of_nonneg (vAddIffVal (valuationLeOne_3 P q))
    exact_mod_cast h0
  unfold valuationAux_14
  rw [hcast]
  by_cases hc : P.valuation F x₀ = 1 ∧ P.valuation F (x₀ - 1) = 1
  · have hc' : W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1 := ⟨e1.1 hc.1, e2.1 hc.2⟩
    simp only [hc, hc', and_self, ↓reduceIte]
  · have hc' : ¬ (W.valuation L (τ x₀) = 1 ∧ W.valuation L (1 - τ x₀) = 1) :=
      fun h' => hc ⟨e1.2 h'.1, e2.2 h'.2⟩
    simp only [hc, hc', ↓reduceIte]
end Local
/-- 估计有限和的上界。 -/ theorem logBound_342 (S : Finset Nat.Primes) (G s : ℕ) (o : Nat.Primes → ℝ) (ho : ∀ q, 0 ≤ o q) :
    ∑ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * (G * (G + 1)) := by
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have htermA : ∀ q ∈ S, (if (q : ℕ) ≤ G then s * (Real.log 2 + o q) + 1 else 0) * Real.log (q : ℕ) ≤
      s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
    intro q _
    have diffExp := Real.log_natCast_nonneg (q : ℕ)
    have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hLogEqMulNonneg_5 : 0 ≤ o q * Real.log (q : ℕ) := mul_nonneg (ho q) diffExp
    split_ifs with hq
    · have hlq : Real.log (q : ℕ) ≤ G := by
        have := Real.log_le_sub_one_of_pos (by exact_mod_cast q.2.pos : (0 : ℝ) < (q : ℕ))
        have : ((q : ℕ) : ℝ) ≤ G := by exact_mod_cast hq
        linarith
      have h1 : Real.log 2 * Real.log (q : ℕ) ≤ G := by nlinarith [Real.log_nonneg one_le_two]
      have h2 : (s : ℝ) * (Real.log 2 * Real.log (q : ℕ)) ≤ s * G := mul_le_mul_of_nonneg_left h1 hsn
      have h3 : (s * (Real.log 2 + o q) + 1) * Real.log (q : ℕ) =
          s * (Real.log 2 * Real.log (q : ℕ)) + s * (o q * Real.log (q : ℕ)) + Real.log (q : ℕ) := by ring
      rw [h3]
      linarith
    · nlinarith
  have hcountA : ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) ≤ G * (G + 1) := by
    rw [← Finset.sum_filter (p := fun q : Nat.Primes => (q : ℕ) ≤ G), Finset.sum_const, nsmul_eq_mul]
    have hc : (S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card ≤ G + 1 := by
      have := Finset.card_le_card_of_injOn (s := S.filter fun q : Nat.Primes => (q : ℕ) ≤ G)
        (t := Finset.range (G + 1)) (fun q : Nat.Primes => (q : ℕ))
        (fun q hq => by
          rw [Finset.mem_coe, Finset.mem_filter] at hq
          rw [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le hq.2)
        (fun a _ b _ hab => Subtype.ext hab)
      simpa using this
    have : ((S.filter fun q : Nat.Primes => (q : ℕ) ≤ G).card : ℝ) ≤ G + 1 := by exact_mod_cast hc
    nlinarith [(Nat.cast_nonneg G : (0 : ℝ) ≤ G)]
  calc _ ≤ ∑ q ∈ S, (s * (o q * Real.log (q : ℕ)) + (s + 1) * (if (q : ℕ) ≤ G then (G : ℝ) else 0)) :=
        Finset.sum_le_sum htermA
    _ = s * ∑ q ∈ S, o q * Real.log (q : ℕ) + (s + 1) * ∑ q ∈ S, (if (q : ℕ) ≤ G then (G : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
end SubLeSubImpliesTrueTheory_2
open SubLeSubImpliesTrueTheory_2 in
/-- 证明条件 ArithSubmodMatrixCond_15。 -/ theorem finrankPosCard : ArithSubmodMatrixCond_15 := by
  intro adicAbvAux hFI hIP hLogBd47 loc62 setAux_2 hPCImpl hComputableGt_2 supportCoeff_37 L F _ _ _ _ _ d s σ x₀ ζ grA A hd hgen hdetAux
  classical
  have hd1Aux : 0 < d := hd ▸ Module.finrank_pos
  have hDLeCard : d ≤ Nat.card (L ≃ₐ[ℚ] L) := hd ▸ finrankLeCard_4 (σ ⟨0, hd1Aux⟩)
  have empty10 : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd1Aux.trans_le hDLeCard
  have hcard : ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).card : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  have hx0 : x₀ ≠ 0 := fun h => (hgen.ne ⟨0, hd1Aux⟩).1 (by simp [h])
  have hx1 : x₀ ≠ 1 := fun h => (hgen.ne ⟨0, hd1Aux⟩).2 (by simp [h])
  have hfac : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
  have hsub : ∀ i, 1 - σ i x₀ ≠ 0 := fun i => sub_ne_zero.2 (hgen.ne i).2.symm
  choose w₀ hw₀ using fun q : Nat.Primes => existsHeightOneSpectrumAsIdeal (L := L) q.2
  obtain ⟨τ₀⟩ : Nonempty (L →+* ℂ) := inferInstance
  choose P hP using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) (i : Fin d) =>
    asIdealE ((h : L →ₐ[ℚ] L).comp (σ i)) (hw₀ q)
  have hPc : ∀ q h i y, (P q h i).valuation F y < 1 ↔ (heightOneSpectrumComap h (w₀ q)).valuation L (σ i y) < 1 := by
    intro q h i y
    rw [hP, valuationEq_34]
    rfl
  choose H hHEqSpan boundedDegree_138 using fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
    finitePlaceLeLog adicAbvAux hFI hIP hLogBd47 loc62 σ x₀ ζ grA A hgen hdetAux hDLeCard (overAux_5 h (hw₀ q)) (P q h) (hPc q h)
  choose powMemO _ hbest using fun q : Nat.Primes => Finset.exists_max_image Finset.univ
    (fun h => maxVal σ x₀ grA A (heightOneSpectrumComap h (w₀ q)) q (P q h)) Finset.univ_nonempty
  choose SmIndepH primesAux_31 primesAux_30 using fun h : L ≃ₐ[ℚ] L =>
    matrixDependentLeLog loc62 ζ (fun i => σ i x₀) grA A hgen.ne hdetAux (τ₀.comp (h : L →+* L))
  obtain ⟨hMap_309, -, hExistsMaxImageUniv⟩ := Finset.exists_max_image Finset.univ
    (fun h : L ≃ₐ[ℚ] L => maxLog_6 (fun i => σ i x₀) grA A (τ₀.comp (h : L →+* L))) Finset.univ_nonempty
  have hfin : ((⋃ J ∈ {J : Fin s → PermEquivPermData d | matrixDependent ζ (fun i => σ i x₀) grA J ≠ 0},
      primesAux_7 (matrixDependent ζ (fun i => σ i x₀) grA J)) ∪
      (⋃ b ∈ {b : PermEquivPermData d | b.algMap ζ (fun i => σ i x₀) ≠ 0}, primesAux_7 (b.algMap ζ (fun i => σ i x₀))) ∪
      (primesAux_7 (Matrix.of fun a => grA (A a)).det ∪ primesAux_7 ((d.factorial : ℕ) : L)) ∪
      ⋃ i, (primesAux_7 (σ i x₀) ∪ primesAux_7 (1 - σ i x₀))).Finite :=
    (((Set.Finite.biUnion (Set.toFinite _) fun J hJA => primesAux_9 hJA).union
      (Set.Finite.biUnion (Set.toFinite _) fun b hb => primesAux_9 hb)).union
      ((primesAux_9 hdetAux).union (primesAux_9 hfac))).union
      (Set.finite_iUnion fun i => (primesAux_9 (hgen.ne i).1).union (primesAux_9 (hsub i)))
  set S := hfin.toFinset with hS
  have disjointAux_22 : ∀ q ∉ S, ∀ J, matrixDependent ζ (fun i => σ i x₀) grA J ≠ 0 → q ∉ primesAux_7 (matrixDependent ζ (fun i => σ i x₀) grA J) :=
    fun q hq J hJA hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inl (Or.inl (Set.mem_biUnion (x := J) hJA hb)))))
  have hSb : ∀ q ∉ S, ∀ b : PermEquivPermData d, b.algMap ζ (fun i => σ i x₀) ≠ 0 → q ∉ primesAux_7 (b.algMap ζ (fun i => σ i x₀)) :=
    fun q hq b hb hb' => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inl (Or.inr (Set.mem_biUnion (x := b) hb hb')))))
  have hPrimesEq_2 : ∀ q ∉ S, q ∉ primesAux_7 (Matrix.of fun a => grA (A a)).det :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inl hb))))
  have hPrimesEq_5 : ∀ q ∉ S, q ∉ primesAux_7 ((d.factorial : ℕ) : L) :=
    fun q hq hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inl (Or.inr (Or.inr hb))))
  have hSLeStep : ∀ q ∉ S, ∀ i, q ∉ primesAux_7 (σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inl hb⟩)))
  have hPrimesEq_4 : ∀ q ∉ S, ∀ i, q ∉ primesAux_7 (1 - σ i x₀) :=
    fun q hq i hb => hq ((Set.Finite.mem_toFinset hfin).2 (Or.inr (Set.mem_iUnion.2 ⟨i, Or.inr hb⟩)))
  have hzeroA : ∀ y : L, (∀ q ∉ S, q ∉ primesAux_7 y) → ∀ q ∉ S, ∀ h : L ≃ₐ[ℚ] L, pMemIdeal (w₀ q) q (h y) = 0 := by
    intro y hy q hq h
    rw [← adicAbvEq]
    exact valueEqZero_161 (overAux_5 h (hw₀ q)) (hy q hq)
  refine ⟨fun q => heightOneSpectrumComap (powMemO q) (w₀ q), fun q => H q (powMemO q), τ₀.comp (hMap_309 : L →+* L), SmIndepH hMap_309,
    fun q => ⟨overAux_5 _ (hw₀ q), hHEqSpan q (powMemO q)⟩, (primesAux_31 hMap_309).1, (primesAux_31 hMap_309).2, ?_⟩
  dsimp only
  have hsupp : Function.support (fun q : Nat.Primes =>
      (-pMemIdeal (heightOneSpectrumComap (powMemO q) (w₀ q)) q (matrixDependent ζ (fun i => σ i x₀) grA (H q (powMemO q))) -
        valuationAux_6 ζ (fun i => σ i x₀) (heightOneSpectrumComap (powMemO q) (w₀ q)) (H q (powMemO q))) * Real.log (q : ℕ)) ⊆ ↑S := by
    intro q hq
    by_contra hqS
    apply hq
    have hJA := (hHEqSpan q (powMemO q)).1
    have hO := overAux_5 (powMemO q) (hw₀ q)
    have h1 := valueEqZero_161 hO (disjointAux_22 q hqS _ hJA)
    have h2 : valuationAux_6 ζ (fun i => σ i x₀) (heightOneSpectrumComap (powMemO q) (w₀ q)) (H q (powMemO q)) = 0 := by
      unfold valuationAux_6
      have hallAux : ∀ a, (heightOneSpectrumComap (powMemO q) (w₀ q)).valuation L ((H q (powMemO q) a).algMap ζ (fun i => σ i x₀)) = 1 :=
        fun a => by
          by_contra hvAux
          exact hSb q hqS _ (valueNeZero_81 hJA a) ⟨_, hO, hvAux⟩
      simp only [hallAux, implies_true, ↓reduceIte]
    simp [h1, h2]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hcardA : ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Nat.card_eq_fintype_card]
  have step1A : disjointUnionA S (fun q h => maxVal σ x₀ grA A (heightOneSpectrumComap h (w₀ q)) q (P q h))
      (fun h => maxLog_6 (fun i => σ i x₀) grA A (τ₀.comp (h : L →+* L))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-pMemIdeal (heightOneSpectrumComap (powMemO q) (w₀ q)) q
        (matrixDependent ζ (fun i => σ i x₀) grA (H q (powMemO q))) -
        valuationAux_6 ζ (fun i => σ i x₀) (heightOneSpectrumComap (powMemO q) (w₀ q)) (H q (powMemO q))) * Real.log (q : ℕ) +
        Real.log ‖(τ₀.comp (hMap_309 : L →+* L)) (matrixDependent ζ (fun i => σ i x₀) grA (SmIndepH hMap_309))‖) := by
    unfold disjointUnionA
    rw [mul_add, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun q _ => ?_) ?_
    · rw [← Finset.sum_mul]
      have h1 : ∑ h, maxVal σ x₀ grA A (heightOneSpectrumComap h (w₀ q)) q (P q h) ≤
          Nat.card (L ≃ₐ[ℚ] L) * maxVal σ x₀ grA A (heightOneSpectrumComap (powMemO q) (w₀ q)) q (P q (powMemO q)) := by
        calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, maxVal σ x₀ grA A (heightOneSpectrumComap (powMemO q) (w₀ q)) q (P q (powMemO q)) :=
              Finset.sum_le_sum fun h _ => hbest q h (Finset.mem_univ _)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have diffExp := Real.log_natCast_nonneg (q : ℕ)
      calc _ ≤ (Nat.card (L ≃ₐ[ℚ] L) * maxVal σ x₀ grA A (heightOneSpectrumComap (powMemO q) (w₀ q)) q (P q (powMemO q))) *
            Real.log (q : ℕ) := mul_le_mul_of_nonneg_right h1 diffExp
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (boundedDegree_138 q (powMemO q)) diffExp) empty10.le
    · calc _ ≤ ∑ _h : L ≃ₐ[ℚ] L, maxLog_6 (fun i => σ i x₀) grA A (τ₀.comp (hMap_309 : L →+* L)) :=
            Finset.sum_le_sum fun h _ => hExistsMaxImageUniv h (Finset.mem_univ _)
        _ = Nat.card (L ≃ₐ[ℚ] L) * maxLog_6 (fun i => σ i x₀) grA A (τ₀.comp (hMap_309 : L →+* L)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ _ := mul_le_mul_of_nonneg_left (primesAux_30 hMap_309) empty10.le
  have step2Impl : disjointUnionA S ((∑ a, (primesAux_13 w₀ (σ (A a) x₀) + primesAux_15 w₀ (1 - σ (A a) x₀))) -
      (∑ a, fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        valuationAux_14 (heightOneSpectrumComap h (w₀ q)) (σ (A a) x₀) (valIdL (P q h (A a)) ((q : ℕ) : F)).toNat) -
      (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + pMemIdeal (w₀ q) q (d.factorial : L)) + 1 else 0) -
      primesAux_15 w₀ (Matrix.of fun a => grA (A a)).det)
      ((∑ a, (maxLog_5 τ₀ (σ (A a) x₀) + logAux_106 τ₀ (1 - σ (A a) x₀))) -
      (∑ _a : Fin s, fun _ : L ≃ₐ[ℚ] L => (0 : ℝ)) -
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) - logAux_106 τ₀ (Matrix.of fun a => grA (A a)).det) ≤
      disjointUnionA S (fun q h => maxVal σ x₀ grA A (heightOneSpectrumComap h (w₀ q)) q (P q h))
        (fun h => maxLog_6 (fun i => σ i x₀) grA A (τ₀.comp (h : L →+* L))) := by
    refine disjointUnionBound_3 S (fun q _ h => ?_) fun h => ?_
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, primesAux_13, primesAux_15]
      exact maxLeMaxVal σ x₀ grA A (hw₀ q) h (P q h)
    · simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, maxLog_5, logAux_106, Finset.sum_const_zero,
        sub_zero]
      exact maxLeMaxLog (fun i => σ i x₀) grA A τ₀ h
  rw [disjointUnionEq_5, disjointUnionEq_5, disjointUnionEq_5, disjointUnionEq, disjointUnionEq] at step2Impl
  simp only [disjointUnionEq_3] at step2Impl
  have hE1 : ∀ a, Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀ ≤ disjointUnionA S (primesAux_13 w₀ (σ (A a) x₀)) (maxLog_5 τ₀ (σ (A a) x₀)) := by
    intro a
    have e := primesLogEqDisjointUnion w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) S
      (fun q hq h => by simp [hzeroA _ (fun q hq => hSLeStep q hq (A a)) q hq h])
    calc _ ≤ Nat.card (L ≃ₐ[ℚ] L) * primesLog_2 w₀ τ₀ (fun v => max v 0) (σ (A a) x₀) :=
          mul_le_mul_of_nonneg_left (hComputableGt_2 hPCImpl L F (σ (A a)) w₀ τ₀ x₀ hw₀ hx0) empty10.le
      _ = _ := by
          rw [mul_comm]
          exact e
  have hE2Aux : ∀ y : L, y ≠ 0 → (∀ q ∉ S, q ∉ primesAux_7 y) → disjointUnionA S (primesAux_15 w₀ y) (logAux_106 τ₀ y) = 0 := by
    intro y hy hyS
    have e := primesLogEqDisjointUnion w₀ τ₀ id y S (fun q hq h => by simp [hzeroA _ hyS q hq h])
    rw [setAux_2 L w₀ τ₀ y hw₀ hy, zero_mul] at e
    exact e.symm
  have hMap_3 : ∀ a, disjointUnionA S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      valuationAux_14 (heightOneSpectrumComap h (w₀ q)) (σ (A a) x₀) (valIdL (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d) := by
    intro a
    have e := supportCoeff_37 hPCImpl L F (σ (A a)) w₀ x₀ (fun q h => P q h (A a)) S hw₀ hx0 hx1 (fun q h y => hP q h (A a) y)
    rw [div_le_iff₀ empty10, hd] at e
    have he : disjointUnionA S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
        valuationAux_14 (heightOneSpectrumComap h (w₀ q)) (σ (A a) x₀) (valIdL (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) =
        ∑ q ∈ S, ∑ᶠ h : L ≃ₐ[ℚ] L, (if (P q h (A a)).valuation F x₀ = 1 ∧ (P q h (A a)).valuation F (x₀ - 1) = 1
          then 1 - 1 / (valIdL (P q h (A a)) ((q : ℕ) : F) : ℝ) else 1) * Real.log (q : ℕ) := by
      unfold disjointUnionA
      simp only [finsum_eq_sum_of_fintype, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun h _ => ?_
      rw [valuationEq_104 (σ (A a)) (hPc q h (A a)) hx0 hx1]
    rw [he, mul_comm]
    exact e
  have hFactorialEqLog : ∑ q ∈ S, pMemIdeal (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) = Real.log (d.factorial : ℝ) := by
    have e := hE2Aux _ hfac hPrimesEq_5
    unfold disjointUnionA primesAux_15 logAux_106 at e
    simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardA] at e
    rw [← Finset.mul_sum] at e
    have e' : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (∑ q ∈ S, pMemIdeal (w₀ q) q (d.factorial : L) * Real.log (q : ℕ) -
        Real.log (d.factorial : ℝ)) = 0 := by
      rw [mul_sub]
      linarith
    linarith [(mul_eq_zero.1 e').resolve_left empty10.ne']
  have fullCond : disjointUnionA S (fun (q : Nat.Primes) (_ : L ≃ₐ[ℚ] L) => if (q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) then
        s * (Real.log 2 + pMemIdeal (w₀ q) q (d.factorial : L)) + 1 else 0)
      (fun _ => s * (2 * Real.log 2 - Real.log (d.factorial : ℝ))) ≤
      Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2) := by
    have hc := logBound_342 S (Nat.card (L ≃ₐ[ℚ] L)) s (fun q => pMemIdeal (w₀ q) q (d.factorial : L))
      (fun q => valueNonneg_144 (hw₀ q) (valuationLeOne_3 _ _))
    rw [hFactorialEqLog] at hc
    unfold disjointUnionA
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardA]
    rw [← Finset.mul_sum, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ empty10.le
    linarith
  have hCardLeSum : (s : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀) ≤ ∑ a : Fin s,
      (disjointUnionA S (primesAux_13 w₀ (σ (A a) x₀)) (maxLog_5 τ₀ (σ (A a) x₀)) +
        disjointUnionA S (primesAux_15 w₀ (1 - σ (A a) x₀)) (logAux_106 τ₀ (1 - σ (A a) x₀))) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      (hE1 a).trans_eq (add_zero _).symm |>.trans_eq (congrArg _ (hE2Aux _ (hsub (A a)) fun q hq => hPrimesEq_4 q hq (A a))).symm
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hDisjointUnionGt : ∑ a : Fin s, disjointUnionA S (fun (q : Nat.Primes) (h : L ≃ₐ[ℚ] L) =>
      valuationAux_14 (heightOneSpectrumComap h (w₀ q)) (σ (A a) x₀) (valIdL (P q h (A a)) ((q : ℕ) : F)).toNat) (fun _ => 0) ≤
      s * (Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hMap_3 a
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using this
  have hMap_7 := hE2Aux _ hdetAux hPrimesEq_2
  have hmainA : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) -
      ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) ≤
      Nat.card (L ≃ₐ[ℚ] L) * (∑ q ∈ S, (-pMemIdeal (heightOneSpectrumComap (powMemO q) (w₀ q)) q
        (matrixDependent ζ (fun i => σ i x₀) grA (H q (powMemO q))) -
        valuationAux_6 ζ (fun i => σ i x₀) (heightOneSpectrumComap (powMemO q) (w₀ q)) (H q (powMemO q))) * Real.log (q : ℕ) +
        Real.log ‖(τ₀.comp (hMap_309 : L →+* L)) (matrixDependent ζ (fun i => σ i x₀) grA (SmIndepH hMap_309))‖) := by
    have hring : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) -
        ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2)) =
        s * (Nat.card (L ≃ₐ[ℚ] L) * AbcStatement.ht x₀) -
          s * (Nat.card (L ≃ₐ[ℚ] L) * (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) -
          Nat.card (L ≃ₐ[ℚ] L) * ((s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) +
            2 * s * Real.log 2) := by ring
    rw [hring]
    refine le_trans ?_ (step2Impl.trans step1A)
    rw [hMap_7, sub_zero]
    exact sub_le_sub (sub_le_sub hCardLeSum hDisjointUnionGt) fullCond
  have hfinalImpl := le_of_mul_le_mul_left hmainA empty10
  have hl2Aux : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hsn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hPolyDvdG : (0 : ℝ) ≤ Nat.card (L ≃ₐ[ℚ] L) := empty10.le
  have hB : (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) * (Nat.card (L ≃ₐ[ℚ] L) + 1)) + 2 * s * Real.log 2 ≤
      4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
    have g1 : (Nat.card (L ≃ₐ[ℚ] L) : ℝ) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by
      nlinarith
    have g2 : (1 : ℝ) ≤ (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 := by nlinarith
    have contMap := mul_le_mul_of_nonneg_left g1 (by linarith : (0 : ℝ) ≤ s + 1)
    have sgAux2 := mul_le_mul_of_nonneg_left g2 (by linarith : (0 : ℝ) ≤ s + 1)
    have decayLog := mul_le_mul_of_nonneg_left hl2Aux hsn
    nlinarith
  have hAbcStatementEq_2 : (s : ℝ) * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) =
      s * (AbcStatement.ht x₀ - (AbcStatement.logarithmicRadical x₀ + Real.log |(discr F : ℝ)| / d)) := by ring
  rw [hAbcStatementEq_2]
  linarith
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

/- P.M81883 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldSide
open Arithmetic.submoduleMatrix.Core NumberField IsDedekindDomain
namespace IntValLiesOverMemUnderTheory
/-- 证明 γ ^ k ∈ J。 -/ theorem powMemJ_2 {G : Type*} [Group G] {I J : Subgroup G} {γ : G} (hγ : γ ∈ I)
    (hI : I ≤ Subgroup.zpowers γ) (hJI : J ≤ I) {k : ℕ} (hk : Nat.card I = k * Nat.card J)
    (hJA : Nat.card J ≠ 0) : γ ^ k ∈ J := by
  have hcard : Nat.card (J.subgroupOf I) = Nat.card J :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hJI).toEquiv
  have hidx : (J.subgroupOf I).index = k := by
    have h := (J.subgroupOf I).card_mul_index
    rw [hcard, hk, mul_comm k] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hJA) h
  have hcomm : ∀ a b : I, a * b = b * a := by
    intro a b
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hI a.2)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hI b.2)
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← hm, ← hn, ← zpow_add, add_comm]
  have : (J.subgroupOf I).Normal := ⟨fun n hn g => by rwa [hcomm g n, mul_inv_cancel_right]⟩
  have h := Subgroup.pow_index_mem (J.subgroupOf I) (⟨γ, hγ⟩ : I)
  rw [hidx, Subgroup.mem_subgroupOf] at h
  simpa using h
variable {L : Type} [Field L] [NumberField L]
/-- 证明两组条件等价。 -/ theorem asIdealIff_7 (w : PrA L) (g : L ≃ₐ[ℚ] L) :
    ValCond_2 w g ↔ g ∈ w.asIdeal.inertia (L ≃ₐ[ℚ] L) := by
  have hsmulA : ∀ x : 𝓞 L, algebraMap (𝓞 L) L (g • x) = g (algebraMap (𝓞 L) L x) := fun _ => rfl
  rw [Ideal.mem_inertia]
  constructor
  · intro h x
    rw [← w.valuation_lt_one_iff_mem (K := L)]
    change w.valuation L (algebraMap (𝓞 L) L (g • x - x)) < 1
    rw [map_sub, hsmulA]
    exact h _ (w.valuation_le_one x)
  · intro h y hy
    obtain ⟨n, d, hnd⟩ := w.exists_primeCompl_mul_eq_of_integer y hy
    have hd : (d : 𝓞 L) ∉ w.asIdeal := d.2
    have hgd : g • (d : 𝓞 L) ∉ w.asIdeal := fun hm =>
      hd (by simpa using w.asIdeal.sub_mem hm (h d))
    have hr : (g • n - n) * d - n * (g • (d : 𝓞 L) - d) ∈ w.asIdeal :=
      w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ (h n)) (w.asIdeal.mul_mem_left _ (h d))
    have hGEqAlgebraMap : g y * g (algebraMap (𝓞 L) L d) = g (algebraMap (𝓞 L) L n) := by
      rw [← map_mul, hnd]
    have heq : (g y - y) * (algebraMap (𝓞 L) L d * algebraMap (𝓞 L) L (g • (d : 𝓞 L))) =
        algebraMap (𝓞 L) L ((g • n - n) * d - n * (g • (d : 𝓞 L) - d)) := by
      simp only [map_sub, map_mul, hsmulA]
      linear_combination (algebraMap (𝓞 L) L d) * hGEqAlgebraMap - g (algebraMap (𝓞 L) L d) * hnd
    have hvAux := congrArg (w.valuation L) heq
    rw [map_mul, map_mul, (w.valuation_eq_one_iff_notMem).mpr hd,
      (w.valuation_eq_one_iff_notMem).mpr hgd, mul_one, mul_one] at hvAux
    rw [hvAux]
    exact (w.valuation_lt_one_iff_mem (K := L) _).mpr hr
/-- 给出 valIdL P (q : F) 的等价表达式。 -/ theorem valuationEqEqAsIdeal {F : Type} [Field F] [NumberField F] (P : PrA F) {q : ℕ} (hq : q.Prime)
    (hqPImpl : (q : 𝓞 F) ∈ P.asIdeal) : valIdL P (q : F) = (P.asIdeal.ramificationIdx ℤ : ℤ) := by
  have hq0Aux : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hspanA : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hq0Aux).mpr (Nat.prime_iff_prime_int.mp hq)
  let v : HeightOneSpectrum ℤ := ⟨Ideal.span {(q : ℤ)}, hspanA, by simpa using hq0Aux⟩
  have hunder : Ideal.span {(q : ℤ)} = P.asIdeal.under ℤ := by
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal := hspanA.isMaximal (by simpa using hq0Aux)
    refine hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    simpa [Ideal.mem_under] using hqPImpl
  have : P.asIdeal.LiesOver v.asIdeal := ⟨hunder⟩
  have h := HeightOneSpectrum.intValuation_liesOver v P (q : ℤ)
  rw [v.intValuation_singleton hq0Aux rfl] at h
  have hcast : (q : F) = algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) q) := by simp
  rw [valIdL, hcast, P.valuation_of_algebraMap, ← h, ← WithZero.exp_nsmul]
  simp
end IntValLiesOverMemUnderTheory
open IntValLiesOverMemUnderTheory in
/-- 证明条件 NumFieldIsGaloisCond_7。 -/ theorem toRingHomToAlgebra_2 : NumFieldIsGaloisCond_7 := by
  intro L F _ _ _ _ _ σ w P q γ hw hγ hP y
  let _ : Algebra F L := σ.toRingHom.toAlgebra
  have : IsScalarTower ℚ F L :=
    IsScalarTower.of_algebraMap_eq (fun x => by simp [RingHom.algebraMap_toAlgebra])
  have : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  have : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ F L
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  set W := w.asIdeal
  have hPW : P.asIdeal = W.under (𝓞 F) := by
    ext x
    rw [Ideal.mem_under, ← P.valuation_lt_one_iff_mem (K := F), hP,
      ← w.valuation_lt_one_iff_mem (K := L)]
    rfl
  have hqPImpl : (q : 𝓞 F) ∈ P.asIdeal := by
    rw [hPW, Ideal.mem_under, map_natCast]
    exact hw.2
  have hordAux : (valIdL P (q : F)).toNat = (W.under (𝓞 F)).ramificationIdx ℤ := by
    rw [valuationEqEqAsIdeal P hw.1 hqPImpl, hPW, Int.toNat_natCast]
  have hI : Nat.card (W.inertia (L ≃ₐ[ℚ] L)) = W.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (W.under ℤ) W,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ W (L ≃ₐ[ℚ] L)]
  have hJA : Nat.card (W.inertia (L ≃ₐ[F] L)) = W.ramificationIdx (𝓞 F) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (W.under (𝓞 F)) W,
      Ideal.ramificationIdxIn_eq_ramificationIdx _ W (L ≃ₐ[F] L)]
  have htower : W.ramificationIdx ℤ =
      (W.under (𝓞 F)).ramificationIdx ℤ * W.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx_tower (W.under (𝓞 F)) W
  let φ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) := AlgEquiv.restrictScalarsHom ℚ
  have hφ : ∀ h x, φ h x = h x := fun _ _ => rfl
  have hInjectiveEqHahnSeries : Function.Injective φ := fun a b hab => AlgEquiv.ext fun x => by
    rw [← hφ, hab, hφ]
  have hJI : (W.inertia (L ≃ₐ[F] L)).map φ ≤ W.inertia (L ≃ₐ[ℚ] L) := by
    rintro _ ⟨h, hh, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_inertia] at hh
    rw [Ideal.mem_inertia]
    exact hh
  have hCardEqRamificationIdx : Nat.card ((W.inertia (L ≃ₐ[F] L)).map φ) = W.ramificationIdx (𝓞 F) := by
    rw [← hJA]
    exact Subgroup.card_map_of_injective hInjectiveEqHahnSeries
  have hmem := powMemJ_2 ((asIdealIff_7 w γ).mp hγ.1)
    (fun h hh => hγ.2 h ((asIdealIff_7 w h).mpr hh)) hJI
    (k := (W.under (𝓞 F)).ramificationIdx ℤ) (by rw [hI, hCardEqRamificationIdx, htower]) Nat.card_pos.ne'
  obtain ⟨h, -, hh⟩ := Subgroup.mem_map.mp hmem
  rw [hordAux, ← hh, hφ]
  exact h.commutes y
end Arithmetic.submoduleMatrix.NumberFieldSide
end
end

end
