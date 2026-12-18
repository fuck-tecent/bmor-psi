import Conjectures.Goldbach.AlreadSlopeTwo.RankComparison2

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 通过整本原元作限制标量，以判别式控制坐标和特征多项式的大小。 把维特向量的各分量作为多项式变量，记录截断深度与权。 -/

section -- P.M93498
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 给出 wittVectorAevalEq_2 的逐点定义。 -/
def wittVectorAevalEq_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    psIdl K (fun _ : ι × Fin d => n) →ₐ[K] psIdl K (fun _ : ι × Fin d => n) := ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p (fun _ : ι × Fin d => n) K (q.1, a))
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeWittVectorCond_23 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : ProjH (fun _ : ι × Fin d => n)),
    wittVectorAevalEq_2 p K ι d n c (monomial a 1) ∈ smDep2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (idlEqP p (fun q => ω q.1) a)
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeWittVectorCond_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : Pt p (ι × Fin d) S), (ev K (fun _ : ι × Fin d => n) z).comp (wittVectorAevalEq_2 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))
/-- 规定维特向量所需满足的全称条件。 -/ def PrimeCharPCond_112 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d), wittVectorAevalEq_2 p K ι d n c (grpOver p (fun _ : ι × Fin d => n) K (X q)) =
      grpOver p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))
/-- 要求以 null p K n k' r' τ' γ' U' s 为上界。 -/ def PrimeCond_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν => n)) (r : Pt p κ (psIdl K fun _ : ν => n))
    (r' : Pt p κ' (psIdl K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → psIdl K fun _ : ν => n),
    (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ smDep p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      smDep p (fun _ : ν => n) K 1 k' ⊓ smDep p (fun _ : ν => n) K τ' (γ' j)) → (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) → (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s
/-- 规定下确界所需满足的全称条件。 -/ def PrimeSubmodDepCond_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ γ ≤ smDep p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)
/-- 限制 (sm15 p K n k r).map ψ.toLinearMap 的上界。 -/ def PrimeWittVectorCond_33 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : Pt p (κ × Fin d) (psIdl K fun _ : ν => n)), (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) → (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k r'
/-- 规定维特向量所需满足的全称条件。 -/ def NumFieldPolyCond_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))),
    NumFieldPolyRankNullData F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) → ∀ i q, ∀ j < n,
      (WittVector.map (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b))).coeff j
/-- 要求左端表达式等于 map (Int.castRingHom _) Nf。 -/ def NumFieldPolyCond_21 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))),
    NumFieldPolyRankNullData F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf
/-- 要求满足 NumFieldPolyCond_15。 -/ def PrimeCondCond_17 : Prop :=
  PrimeWittVectorCond_23 → PrimeWittVectorCond_25 → PrimeCharPCond_112 → PrimeCond_25 → PrimeSubmodDepCond_5 → PrimeWittVectorCond_33 → NumFieldPolyCond_13 → NumFieldPolyCond_21 → NumFieldPolyCond_15
/-- 要求存在 α 使 Polynomial.aeval α f = 0。 -/ def PrimePolyCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : ResGeo.PFC p), f.Monic → Polynomial.aeval a f = 0 → Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (ResGeo.PFC p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a
/-- 要求满足 NumFieldPolyCond_11。 -/ def ArithCond_316 : Prop := PrimePolyCond_4 → NumFieldPolyCond_11
end Arithmetic
end
end

section -- P.M81298
noncomputable section
namespace Arithmetic
namespace VerschiebungFrobeniusExistsEqPowTheory
open APF Polynomial
section Witt
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
/-- 用归纳法证明维特向量的比较关系。 -/ theorem wittVectorEqCoeff_30 (y : WittVector p k) : ∀ n : ℕ,
    (∀ i < n, (y * (p : WittVector p k) ^ n).coeff i = 0) ∧ ∀ i, (y * (p : WittVector p k) ^ n).coeff (i + n) = y.coeff i ^ p ^ n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have e : y * (p : WittVector p k) ^ (n + 1) = WittVector.verschiebung (WittVector.frobenius (y * (p : WittVector p k) ^ n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [e]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega), zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]
variable [PerfectRing k p]
/-- 分情况证明维特向量的等价条件。 -/ theorem wittVectorIffCoeff_2 (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (wittVectorEqCoeff_30 p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (wittVectorEqCoeff_30 p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)
omit [PerfectRing k p] in
/-- 利用外延性证明维特向量的等价条件。 -/ theorem wittVectorIffCoeff_4 (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]
omit [PerfectRing k p] in
/-- 改写后证明系数的等价条件。 -/ theorem coeffIff_21 (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  have h0 : ∀ i < n, (x - y).coeff i = 0 ↔ (x - y).coeff i = (0 : WittVector p k).coeff i := by
    intro i _; simp
  rw [← wittVectorIffCoeff_4 p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero, wittVectorIffCoeff_4 p n (x - y) 0]
  simp
/-- 改写后证明子模的等价条件。 -/ theorem idealIffCoeff_4 (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k)) ↔ ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact wittVectorIffCoeff_2 p n x
/-- 改写后证明子模的等价条件。 -/ theorem sMODIffCoeff_2 (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k))] ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, idealIffCoeff_4, coeffIff_21]
/-- 利用外延性证明关于维特向量的断言。 -/ theorem isAdicIdeal3 : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (sMODIffCoeff_2 p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [sMODIffCoeff_2]
    intro i hi
    exact ((sMODIffCoeff_2 p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm
end Witt
end VerschiebungFrobeniusExistsEqPowTheory
open APF VerschiebungFrobeniusExistsEqPowTheory in
/-- 改写后证明条件 PrimePolyCond_4。 -/ theorem haveICharP_8 : PrimePolyCond_4 := by
  intro p _ f a hmonAux oneLeExpExp hderAux
  haveI : CharP (ResGeo.PFC p) p := inferInstance
  haveI : PerfectRing (ResGeo.PFC p) p := inferInstance
  haveI := isAdicIdeal3 p (k := ResGeo.PFC p)
  haveI := IsAdicComplete.henselianRing (WittVector p (ResGeo.PFC p)) (Ideal.span {(p : WittVector p (ResGeo.PFC p))})
  have c0 : ∀ x : WittVector p (ResGeo.PFC p), ∀ g : Polynomial ℤ, (Polynomial.aeval x g).coeff 0 = Polynomial.aeval (x.coeff 0) g := by
    intro x g
    have := Polynomial.hom_eval₂ g (algebraMap ℤ (WittVector p (ResGeo.PFC p)))
      (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) x
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    convert this using 2
    all_goals first | rfl | exact RingHom.ext_int _ _
  have h1 : ∀ z : WittVector p (ResGeo.PFC p), z ∈ Ideal.span {(p : WittVector p (ResGeo.PFC p))} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p (ResGeo.PFC p)), wittVectorIffCoeff_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  set F := f.map (algebraMap ℤ (WittVector p (ResGeo.PFC p))) with hF
  obtain ⟨α, hRootsEqMultiset, hα⟩ := HenselianRing.is_henselian F (hmonAux.map _) (WittVector.teichmuller p a) (by
      rw [h1, hF, Polynomial.eval_map_algebraMap, c0, WittVector.teichmuller_coeff_zero]
      exact oneLeExpExp) (by
      rw [hF, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero]
      exact hderAux)
  refine ⟨α, ?_, ?_⟩
  · have := hRootsEqMultiset
    rwa [Polynomial.IsRoot, hF, Polynomial.eval_map_algebraMap] at this
  · have := (coeffIff_21 p 1 α (WittVector.teichmuller p a)).1 (fun i hi => by
      rw [Nat.lt_one_iff.mp hi]; exact (h1 _).1 hα) 0 Nat.one_pos
    rw [this, WittVector.teichmuller_coeff_zero]
end Arithmetic
end
end

section -- P.M62819
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF NumberField Polynomial
namespace CoeffPOneProdBijectiveTheory
/-- 用归纳法证明 aeval (φ a) f = φ (aeval a f)。 -/ theorem aevalEq_89 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (a : A) (f : ℤ[X]) : aeval (φ a) f = φ (aeval a f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eq_intCast]
/-- 求出 (n : WittVector p (ResGeo.PFC p)).coeff 0 的等价表达式。 -/ theorem wittVectorEqSubfield_2 (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : WittVector p (ResGeo.PFC p)).coeff 0 = (n : ResGeo.PFC p) := map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) n
/-- 改写后证明 (n : WittVector p (ResGeo.PFC p)) 的可逆性。 -/ theorem isUnitWittVector_2 (p : ℕ) [Fact p.Prime] (n : ℤ) (h : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : WittVector p (ResGeo.PFC p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [wittVectorEqSubfield_2]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p n).1 h0)
/-- 用反证法证明 CharZero (WittVector p (ResGeo.PFC p))。 -/ theorem charZeroWittVector_3 (p : ℕ) [Fact p.Prime] : CharZero (WittVector p (ResGeo.PFC p)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Nat.Prime.ne_one Fact.out)
  have hp0 : (p : WittVector p (ResGeo.PFC p)) ≠ 0 := fun h => by
    have h1 := WittVector.coeff_p_one p (ResGeo.PFC p)
    rw [h] at h1
    simp at h1
  have hmuImpl : IsUnit (m : WittVector p (ResGeo.PFC p)) := by
    have := isUnitWittVector_2 p (m : ℤ) (by exact_mod_cast hm)
    exact_mod_cast this
  push_cast at hn
  rw [hmuImpl.mul_left_eq_zero] at hn
  exact hp0 (pow_eq_zero_iff'.1 hn).1
end CoeffPOneProdBijectiveTheory
namespace CoeffPOneProdBijectiveTheory
/-- 利用外延性证明 ResGeo.PFC p, Function.Injective a 等条件。 -/ theorem subfieldEqAeval_7 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) (p : ℕ) [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ Δ) :
    ∃ a : Fin d → ResGeo.PFC p, Function.Injective a ∧ ∀ i, aeval (a i) f = 0 ∧ aeval (a i) (derivative f) ≠ 0 := by
  classical
  have hCastRingHomEq : (Δ : ResGeo.PFC p) ≠ 0 := fun h0 =>
    hΔ ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 h0)
  obtain ⟨A, B, hAB⟩ := hT.norm2
  have hderAux : ∀ a : ResGeo.PFC p, aeval a f = 0 → aeval a (derivative f) ≠ 0 := by
    intro a ha hd
    have h1 := congrArg (aeval a) hAB
    have h2 : (Δ : ResGeo.PFC p) = 0 := by simpa [ha, hd] using h1.symm
    exact hCastRingHomEq h2
  set fb := f.map (algebraMap ℤ (ResGeo.PFC p)) with hfb
  have hmonAux : fb.Monic := hT.monic.map _
  have hdegAux : fb.natDegree = d := by rw [hfb, hT.monic.natDegree_map]; exact hT.hNatDegreeEqD
  have hcard : fb.roots.card = d := by
    rw [← hdegAux]; exact splits_iff_card_roots.1 (IsAlgClosed.splits fb)
  have hsep : fb.Separable := by
    rw [Polynomial.separable_def]
    have h1 := congrArg (Polynomial.map (algebraMap ℤ (ResGeo.PFC p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map, ← hfb] at h1
    have hu : C (Δ : ResGeo.PFC p)⁻¹ * C (algebraMap ℤ (ResGeo.PFC p) Δ) = 1 := by
      rw [← C_mul, eq_intCast, inv_mul_cancel₀ hCastRingHomEq, C_1]
    refine ⟨C (Δ : ResGeo.PFC p)⁻¹ * A.map (algebraMap ℤ (ResGeo.PFC p)), C (Δ : ResGeo.PFC p)⁻¹ * B.map (algebraMap ℤ (ResGeo.PFC p)), ?_⟩
    linear_combination (C (Δ : ResGeo.PFC p)⁻¹) * h1 + hu
  have hnd : fb.roots.Nodup := Polynomial.nodup_roots hsep
  have hs : fb.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have key : ∀ b ∈ fb.roots.toFinset, aeval b f = 0 := fun b hb => by
    rw [Multiset.mem_toFinset, mem_roots hmonAux.ne_zero, IsRoot, hfb, eval_map_algebraMap] at hb
    exact hb
  let e := fb.roots.toFinset.equivFinOfCardEq hs
  refine ⟨fun i => ((e.symm i : fb.roots.toFinset) : ResGeo.PFC p), fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_⟩
  have hm := key _ (e.symm i).2
  exact ⟨hm, hderAux _ hm⟩
/-- 分情况证明 aeval β h = 0。 -/ theorem aevalEqZero_95 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) {R : Type*} [CommRing R] (β : R)
    (hβ : aeval β f = 0) (h : ℤ[X]) (hh : aeval θ h = 0) : aeval β h = 0 := by
  have hf1 : f ≠ 1 := by
    intro h1
    have hd : 0 < d := hT.rank ▸ Module.finrank_pos
    have := hT.hNatDegreeEqD
    rw [h1, natDegree_one] at this
    omega
  have hlt : (Polynomial.modByMonic h f).natDegree < d := hT.hNatDegreeEqD ▸ natDegree_modByMonic_lt h hT.monic hf1
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.root, hh, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.indep (fun i => (Polynomial.modByMonic h f).coeff i) hsum.symm
  have hr0 : Polynomial.modByMonic h f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr0, map_zero]
/-- 用和式定义 toAffinePoint_8。 -/ def toAffinePoint_8 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)
/-- 化简后得到 toAffinePoint_8 co 0 = 0。 -/ theorem valueEqZero_1345 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) :
    toAffinePoint_8 co 0 = 0 := by simp [toAffinePoint_8]
/-- 求出 toAffinePoint_8 co (x + y) 的等价表达式。 -/ theorem addEq_520 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x y : 𝓞 F) :
    toAffinePoint_8 co (x + y) = toAffinePoint_8 co x + toAffinePoint_8 co y := by
  simp [toAffinePoint_8, Finset.sum_add_distrib, add_mul]
/-- 求出 aeval β (toAffinePoint_8 co x) 的等价表达式。 -/ theorem aevalEqSum_5 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {R : Type*}
    [CommRing R] (β : R) (x : 𝓞 F) : aeval β (toAffinePoint_8 co x) = ∑ a : Fin d, (co x a : R) * β ^ (a : ℕ) := by
  simp [toAffinePoint_8]
/-- 求出 aeval θ (toAffinePoint_8 co x) 的等价表达式。 -/ theorem aevalEqMul_8 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) (x : 𝓞 F) : aeval θ (toAffinePoint_8 co x) = (Δ : 𝓞 F) * x := by
  rw [aevalEqSum_5, hT.coord]
  simp [zsmul_eq_mul]
/-- 用代入值定义 toFunAeval_2。 -/ def toFunAeval_2 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type} [CommRing W]
    (u β : W) (h1 : u * aeval β (toAffinePoint_8 co 1) = 1)
    (hm : ∀ x y, u * aeval β (toAffinePoint_8 co (x * y)) = u * aeval β (toAffinePoint_8 co x) * (u * aeval β (toAffinePoint_8 co y))) : 𝓞 F →+* W where
  toFun x := u * aeval β (toAffinePoint_8 co x)
  map_one' := h1
  map_mul' := hm
  map_zero' := by simp [valueEqZero_1345]
  map_add' x y := by simp [addEq_520, mul_add]
/-- 求出 toFunAeval_2 co u β h1 hm x 的等价表达式。 -/ theorem aevalEq_909 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type}
    [CommRing W] (u β : W) (h1 hm) (x : 𝓞 F) : toFunAeval_2 co u β h1 hm x = u * aeval β (toAffinePoint_8 co x) := rfl
end CoeffPOneProdBijectiveTheory
namespace CoeffPOneProdBijectiveTheory
/-- 利用外延性证明 τ = τ'。 -/ theorem injectiveAlgebraMapEq {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) {L : Type} [Field L] [Algebra ℚ L]
    (τ τ' : F →ₐ[ℚ] L) (h : τ (θ : F) = τ' (θ : F)) : τ = τ' := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hT.indep.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 hinj)
    simpa [Function.comp_def] using this
  have hli : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
  have hd : 0 < d := hT.rank ▸ Module.finrank_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hT.rank])
  have hB : τ.toLinearMap = τ'.toLinearMap := B.ext fun a => by
    simp [B, h]
  exact AlgHom.ext fun y => LinearMap.congr_fun hB y
end CoeffPOneProdBijectiveTheory
open CoeffPOneProdBijectiveTheory in
/-- 用反证法证明条件 ArithCond_316。 -/ theorem monicInjective : ArithCond_316 := by
  intro hH F _ _ d θ f Δ co hT p _ hΔ
  obtain ⟨a, hWittVector_35, ha⟩ := subfieldEqAeval_7 hT p hΔ
  choose α hα using fun i => hH p f (a i) hT.monic (ha i).1 (ha i).2
  have hInjectiveEq_56 : Function.Injective α := fun i j h => hWittVector_35 (by rw [← (hα i).2, ← (hα j).2, h])
  have hu : IsUnit (Δ : WittVector p (ResGeo.PFC p)) := isUnitWittVector_2 p Δ hΔ
  set u : WittVector p (ResGeo.PFC p) := ↑hu.unit⁻¹
  have hMulEqValInvMul : u * Δ = 1 := hu.val_inv_mul
  have hrel : ∀ i x y, (Δ : WittVector p (ResGeo.PFC p)) * aeval (α i) (toAffinePoint_8 co (x * y)) =
      aeval (α i) (toAffinePoint_8 co x) * aeval (α i) (toAffinePoint_8 co y) := by
    intro i x y
    have := aevalEqZero_95 hT (α i) (hα i).1 (C Δ * toAffinePoint_8 co (x * y) - toAffinePoint_8 co x * toAffinePoint_8 co y) (by
      simp only [map_sub, map_mul, aeval_C, aevalEqMul_8 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, map_mul, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  have honeA : ∀ i, aeval (α i) (toAffinePoint_8 co 1) = (Δ : WittVector p (ResGeo.PFC p)) := by
    intro i
    have := aevalEqZero_95 hT (α i) (hα i).1 (toAffinePoint_8 co 1 - C Δ) (by
      simp only [map_sub, aeval_C, aevalEqMul_8 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  let σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p)) := fun i =>
    toFunAeval_2 co u (α i) (by rw [honeA]; exact hMulEqValInvMul) (fun x y => by
      linear_combination (u * u) * hrel i x y - (u * aeval (α i) (toAffinePoint_8 co (x * y))) * hMulEqValInvMul)
  refine ⟨σ, fun x => ?_⟩
  haveI := charZeroWittVector_3 p
  let ι : WittVector p (ResGeo.PFC p) →+*
      AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))) := (algebraMap (FractionRing (WittVector p (ResGeo.PFC p)))
      (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))))).comp
      (algebraMap (WittVector p (ResGeo.PFC p)) (FractionRing (WittVector p (ResGeo.PFC p))))
  have hι : Function.Injective ι := (algebraMap (FractionRing (WittVector p (ResGeo.PFC p)))
      (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))))).injective.comp
      (IsFractionRing.injective _ _)
  haveI : CharZero (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) := charZero_of_inj_zero fun n hn => by
      have h' : (n : WittVector p (ResGeo.PFC p)) = 0 := hι (by rw [map_natCast, map_zero]; exact hn)
      exact_mod_cast h'
  have hBaseChangeEqAlgebraMap : (Δ : AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) ≠ 0 := by
    exact_mod_cast hT.ne
  have hex : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))), ∃ i, τ (θ : F) = ι (α i) := by
    classical
    intro τ
    by_contra hno
    push_neg at hno
    set fL := f.map (algebraMap ℤ (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))))
      with hFLNePoly
    have hFLNeMonic : fL ≠ 0 := (hT.monic.map _).ne_zero
    have oneLeExpExp : ∀ β, aeval β f = 0 → β ∈ fL.roots.toFinset := fun β hβ => by
      rw [Multiset.mem_toFinset, mem_roots hFLNeMonic, IsRoot, hFLNePoly, eval_map_algebraMap]
      exact hβ
    have hτ : aeval (τ (θ : F)) f = 0 := by
      have := aevalEq_89 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ f
      rw [hT.root, map_zero] at this
      exact this
    have hα' : ∀ i, aeval (ι (α i)) f = 0 := fun i => by rw [aevalEq_89, (hα i).1, map_zero]
    have hsub : insert (τ (θ : F)) (Finset.univ.image fun i => ι (α i)) ⊆ fL.roots.toFinset := by
      intro β hβ
      rw [Finset.mem_insert, Finset.mem_image] at hβ
      rcases hβ with rfl | ⟨i, -, rfl⟩
      · exact oneLeExpExp _ hτ
      · exact oneLeExpExp _ (hα' i)
    have hnot : τ (θ : F) ∉ Finset.univ.image fun i => ι (α i) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hno i h.symm
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' fL))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (show Function.Injective (fun i => ι (α i)) from hι.comp hInjectiveEq_56),
      Finset.card_univ, Fintype.card_fin, hFLNePoly, hT.monic.natDegree_map, hT.hNatDegreeEqD] at hc
    omega
  choose Φ hΦ using hex
  have hInjectiveEq_50 : Function.Injective Φ := fun τ τ' h =>
    injectiveAlgebraMapEq hT τ τ' (by rw [hΦ τ, hΦ τ', h])
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨hInjectiveEq_50, ?_⟩
    rw [AlgHom.card, hT.rank, Fintype.card_fin]
  have hptAux : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))), τ (x : F) = ι (σ (Φ τ) x) := by
    intro τ
    have e1 := aevalEq_89 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ (toAffinePoint_8 co x)
    have e2 := aevalEq_89 ι (α (Φ τ)) (toAffinePoint_8 co x)
    have e3A : (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ = ι (α (Φ τ)) := hΦ τ
    rw [e3A, e2, aevalEqMul_8 hT] at e1
    have e4 : aeval (α (Φ τ)) (toAffinePoint_8 co x) = (Δ : WittVector p (ResGeo.PFC p)) * σ (Φ τ) x := by
      simp only [σ, aevalEq_909]
      rw [← mul_assoc, mul_comm (Δ : WittVector p (ResGeo.PFC p)) u, hMulEqValInvMul, one_mul]
    rw [e4, map_mul, map_mul, map_intCast, map_intCast] at e1
    exact (mul_left_cancel₀ hBaseChangeEqAlgebraMap e1).symm
  apply hι
  rw [map_prod]
  have hN := Algebra.norm_eq_prod_embeddings ℚ
    (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) (x : F)
  rw [← Algebra.coe_norm_int x] at hN
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ∏ i, ι (σ i x) = ∏ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))), τ (x : F) :=
        (Fintype.prod_bijective Φ hbij (fun τ => τ (x : F)) (fun i => ι (σ i x)) hptAux).symm
    _ = _ := hN.symm
    _ = ι ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p)) := by
        rw [map_intCast, map_intCast]
end Arithmetic
end
end

section -- P.M05100
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace GenInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
section Gen
variable {K : Type} [Field K]
/-- 改写后证明 M.map ψ.toLinearMap ≤ N。 -/ theorem toLinearMapLeN {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)
/-- 逐步推得 Q ∈ smDep p dep K ω γ'。 -/ theorem qMemDep_12 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' := depIffSupp.2 fun b hb => (depIffSupp2.1 h b hb).le.trans hγ
/-- 逐步推得 Q ∈ smDep p dep K ω γ'。 -/ theorem qMemDep_5 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' := depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans hγ
/-- 证明 sm15 p K n k r ≤ sm15 p K n k' r。 -/ theorem unfoldSubmodLe (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (psIdl K fun _ : ν => n)) : sm15 p K n k r ≤ sm15 p K n k' r := by
  unfold sm15
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => qMemDep_5 hQ ?_)
  exact_mod_cast hk
end Gen
/-- 逐步推得 k ≤ blockSize k。 -/ theorem kLeBlockSize (k : ℕ) : k ≤ blockSize k := (Nat.le_self_pow two_ne_zero k).trans (powLeBlockSize k)
section inverseAux_5
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
/-- 改写后证明多元多项式的等式。 -/ theorem coeffEq_386 {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf = map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
end inverseAux_5
/-- 分情况证明子模的归属条件。 -/ theorem inverseMemSubmod (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (ResGeo.PFC p)))) (inverseAux_4 : PrimeCharPCond_112)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) ^ e) ∈
      Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) =
      grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => inverseAux_4 p (ResGeo.PFC p) ι d n _ (u j, i)
  have hA : (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (rename (fun a => (u j, a)) (map (Int.castRingHom (ResGeo.PFC p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p)),
      coeffEq_386 p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, hE2Aux⟩ : ∃ E : ℤ, mvPolyAux_367 co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) =
      (E : (ResGeo.PFC p)) • grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (rename (fun a => (u j, a)) (map (Int.castRingHom (ResGeo.PFC p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have hMap_3 : (E : (ResGeo.PFC p)) * (E : (ResGeo.PFC p)) = 1 := by rw [← Int.cast_mul, hE2Aux, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (ResGeo.PFC p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, hMap_3, one_pow, mul_one]
/-- 利用外延性证明左端表达式等于 σ x。 -/ theorem wittVectorEq (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (ResGeo.PFC p))) (integerAux_22 : ¬ (p : ℤ) ∣ Δ)
    (hcoAux : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) (Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (ResGeo.PFC p))) = σ x := by
  have hmapAux : ∀ w : (WittVector p (ResGeo.PFC p)), WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (ResGeo.PFC p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (ResGeo.PFC p))).coeff 0 = (Δ : (ResGeo.PFC p)) := map_intCast (WittVector.constantCoeff (p := p) (R := (ResGeo.PFC p))) Δ
    rw [h0]
    intro h
    exact integerAux_22 ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 h)
  simp only [hmapAux]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (ResGeo.PFC p))) =
        Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [hcoAux x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
end GenInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 逐点验证条件 PrimeCondCond_17。 -/ theorem inlInr_74 : PrimeCondCond_17 := by
  intro lKCond hVolumeBound inverseAux_4 reflAux_12 inlInr_149 inlInr inlInr_151 inlInr_153 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ inlInr_152 _hn hEvalEqNorm hρ hrel integerAux_22 hσ hvan G hG
  have hN := inlInr_153 F d θ f Δ co Nf p σ hθ hEvalEqNorm hσ
  have hvAux : ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2)) ((wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine hvan _ (reflAux_12 p (ResGeo.PFC p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (blockSize k) s (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + arithmeticAux_66 k) γ (fun j => γ j + arithmeticAux_66 k * k)
      (fun j _ => (∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) ^ g j)
      (fun j _ => grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine GenInverseMulCancelTheory.toLinearMapLeN _ _ _ fun P hP a ha => ?_
      have hd := lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine GenInverseMulCancelTheory.qMemDep_12 hd ?_
      have h1 : idlEqP p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := depIffSupp.1 hP a ha
      exact h1.trans (by exact_mod_cast GenInverseMulCancelTheory.kLeBlockSize k)
    · intro j _
      refine GenInverseMulCancelTheory.toLinearMapLeN _ _ _ fun P hP a ha => ?_
      have hP1 : idlEqP p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := depIffSupp.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : idlEqP p (fun q : ι × Fin d => τ q.1) a ≤ γ j := depIffSupp.1 (Submodule.mem_inf.1 hP).2 a ha
      have hd1Aux := GenInverseMulCancelTheory.qMemDep_12 (lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have hd2Impl := GenInverseMulCancelTheory.qMemDep_12 (lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ arithmeticAux_66 k := by unfold arithmeticAux_66; positivity
      have h3 := inlInr_149 p (ResGeo.PFC p) (ι × Fin d) n k (fun q => τ q.1) (arithmeticAux_66 k) (γ j) hδ (Submodule.mem_inf.2 ⟨hd1Aux, hd2Impl⟩)
      exact Submodule.mem_inf.2 ⟨GenInverseMulCancelTheory.qMemDep_5 hd1Aux (by exact_mod_cast GenInverseMulCancelTheory.kLeBlockSize k), h3⟩
    · exact (inlInr p (ResGeo.PFC p) (ι × Fin d) κ d n k (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' i))
        (inlInr_151 F d ι κ n k θ f Δ co ρ' ρ p σ hθ integerAux_22 hρ hrel)).trans
        (GenInverseMulCancelTheory.unfoldSubmodLe p n (GenInverseMulCancelTheory.kLeBlockSize k) _)
    · intro j _ _
      exact GenInverseMulCancelTheory.inverseMemSubmod p n θ Δ co Nf z u σ inverseAux_4 hN j (g j)
  have hE := hVolumeBound p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2))
  have hptAux : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) ((fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => GenInverseMulCancelTheory.wittVectorEq p θ Δ co (σ q.2) integerAux_22 hθ.coord (z q.1)
  have key : ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (ResGeo.PFC p) (fun _ : ι × Fin d => n)) hptAux.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact hvAux)
end Arithmetic
end
end

section -- P.M50428
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace MemToAddSubgroupToAddSubgroupTheory
open APF APF.PPM.WCP MvPolynomial
section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}
/-- 化简后得到 (1 : psIdl K dep) ∈ smDep2 p dep K ω 0。 -/ theorem depMemSubmodDep_21 (ω : σ → ℝ) : (1 : psIdl K dep) ∈ smDep2 p dep K ω 0 := by
  have h := powDep2 (zero_mem (smDep2 p dep K ω 0)) 0
  simpa using h
/-- 用归纳法证明左端元素属于 smDep2 p dep K ω (∑ i ∈ s, e i)。 -/ theorem prodMemSubmodDep_5 {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → psIdl K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ smDep2 p dep K ω (e i)) : ∏ i ∈ s, g i ∈ smDep2 p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMemSubmodDep_21 (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 改写后证明左端元素属于 smDep2 p dep K ω (ω v.1.1 * natBd p v)。 -/
theorem depMembership_12 (ω : σ → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) := by
  rw [depIffSupp2]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), idlEqP, Finsupp.weight_single, one_smul]
/-- 改写后证明 (C x : psIdl K dep) ∈ smDep2 p dep K ω 0。 -/ theorem depMemSubmodDep_12 (ω : σ → ℝ) (x : K) : (C x : psIdl K dep) ∈ smDep2 p dep K ω 0 := by
  rw [depIffSupp2]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, map_zero]
variable (p K dep) in
/-- 用子模定义 depAux_62。 -/ def depAux_62 (ω : σ → ℝ) (c : ℝ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (smDep2 p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using depMemSubmodDep_21 (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := mulDep3 ha hb
    rw [Int.cast_add, mul_add]
    exact h
/-- 证明积的等价条件。 -/ theorem depIffSubmodDep_2 {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : psIdl K dep} :
    x ∈ (depAux_62 p K dep ω c).F γ ↔ x ∈ smDep2 p dep K ω (c * γ) := Iff.rfl
end gen
section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}
/-- 给出 depAux_123 的逐点定义。 -/ abbrev depAux_123 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    WVD.MulSubgroups (psIdl K (fun _ : ι × Fin d => n)) := depAux_62 p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))
omit [Fact p.Prime] in
/-- 改写后证明左端表达式等于 ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)。 -/ theorem finsupp4 (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring
/-- 分情况证明WVD.AnalyticAtH的等式。 -/ theorem univGt (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 1 m (aevalId p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [depIffSubmodDep_2]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · have hx := depMembership_12 (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : inrE (fun _ : ι × Fin d => n))
    rw [finsupp4]
    exact hx
  · exact zero_mem _
/-- 改写后证明维特向量的等式。 -/ theorem depGt_10 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 0 m (WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [depIffSubmodDep_2, WittVector.map_coeff]
  simpa using depMemSubmodDep_12 (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)
/-- 证明维特向量的等式。 -/ theorem depGt_11 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c a) * aevalId p (fun _ : ι × Fin d => n) K (l, a)) :=
  WVD.AnalyticAtH.mprA fun a _ => ((depGt_10 ω l m (c a)).mul (univGt ω l a m)).ofeqA (zero_add 1)
/-- 改写后证明维特向量的归属条件。 -/ theorem wittVectorMemSubmodDep_2 (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : inrE (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) * aevalId p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      smDep2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * natBd p v) := by
  have h := depGt_11 (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [depIffSubmodDep_2, finsupp4] at h
  exact h
end lin
end MemToAddSubgroupToAddSubgroupTheory
open APF APF.PPM.WCP MvPolynomial MemToAddSubgroupToAddSubgroupTheory in
/-- 改写后证明条件 PrimeWittVectorCond_23。 -/ theorem aevalMonomMapOne : PrimeWittVectorCond_23 := by
  intro p _ K _ ι d n c ω a
  simp only [wittVectorAevalEq_2, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : idlEqP p (fun q : ι × Fin d => ω q.1) a = ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * natBd p v) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact prodMemSubmodDep_5 _ _ _ fun v _ => powDep2 (wittVectorMemSubmodDep_2 ω c v) (a v)
end Arithmetic
end
end

section -- P.M96583
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
namespace SupportSumMonomCoeffMemRestrictTheory
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 求出 ev K (fun _ : ι => n) z 的等价表达式。 -/ theorem evalId5L {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : Pt p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) : ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2
/-- 求出 ψ.comp (ev K (fun _ : ι => n) z) 的等价表达式。 -/ theorem wittVectorEq_46 {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : Pt p ι S) : ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl
/-- 改写后证明下确界的归属条件。 -/ theorem submodDepMembership_17 (lKCond : PrimeWittVectorCond_23) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : psIdl K (fun _ : κ × Fin d => n)}
    (hP : P ∈ smDep3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ smDep p (fun _ : κ × Fin d => n) K 1 k) :
    wittVectorAevalEq_2 p K κ d n e P ∈ smDep3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ smDep p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [smDep3, mem_restrictSupport_iff] at h1
  rw [smDep, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : wittVectorAevalEq_2 p K κ d n e (monomial a 1) ∈ smDep2 p (fun _ : κ × Fin d => n) K 1 (idlEqP p (1 : κ × Fin d → ℝ) a) :=
    lKCond p K κ d n e (fun _ => 1) a
  rw [smDep2, mem_restrictSupport_iff] at hd
  have ha1Aux : 1 ≤ idlEqP p (1 : κ × Fin d → ℝ) a := h1 ha
  have ha2Aux : idlEqP p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, smDep3, smDep, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : idlEqP p (1 : κ × Fin d → ℝ) b = idlEqP p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ idlEqP p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact ha1Aux
  · have hb' : idlEqP p (1 : κ × Fin d → ℝ) b = idlEqP p (1 : κ × Fin d → ℝ) a := hd hb
    show idlEqP p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact ha2Aux
end SupportSumMonomCoeffMemRestrictTheory
open SupportSumMonomCoeffMemRestrictTheory in
/-- 逐步推得条件 PrimeWittVectorCond_33。 -/
theorem algHomToLinearMapApply (lKCond : PrimeWittVectorCond_23) (hVolumeBound : PrimeWittVectorCond_25) : PrimeWittVectorCond_33 := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittVectorAevalEq_2 p K κ d n e P, SupportSumMonomCoeffMemRestrictTheory.submodDepMembership_17 lKCond κ d n k e hP, ?_⟩
  have h1 := hVolumeBound p K κ d n e (psIdl K (fun _ : ν => n)) r'
  have h2 := SupportSumMonomCoeffMemRestrictTheory.wittVectorEq_46 (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (wittVectorAevalEq_2 p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (wittVectorAevalEq_2 p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply SupportSumMonomCoeffMemRestrictTheory.evalId5L
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl
end Arithmetic
end
end

section -- P.M48886
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF MvPolynomial NumberField
/-- 用归纳法证明 CharZero (WittVector p K)。 -/ theorem charZeroWittVector_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    CharZero (WittVector p K) := by
  have hp : (p : WittVector p K) ≠ 0 := by
    intro h
    have h1 := WittVector.coeff_p_pow (p := p) (R := K) 1
    rw [pow_one, h, WittVector.zero_coeff] at h1
    exact zero_ne_one h1
  refine charZero_of_inj_zero fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_contra h0
    by_cases hd : p ∣ n
    · obtain ⟨n', rfl⟩ := hd
      have hn' : n' ≠ 0 := by rintro rfl; exact h0 (mul_zero p)
      have hlt : n' < p * n' := lt_mul_left (Nat.pos_of_ne_zero hn') (Fact.out : p.Prime).one_lt
      push_cast at hn
      exact mul_ne_zero hp (fun h => hn' (ih n' hlt h)) hn
    · have := congrArg (WittVector.constantCoeff (p := p) (R := K)) hn
      rw [map_natCast, map_zero, CharP.cast_eq_zero_iff K p] at this
      exact hd this
/-- 逐点验证 P = Q。 -/ theorem pEqQ_33 {R : Type} [CommRing R] [IsDomain R] [CharZero R] {d : ℕ}
    (P Q : MvPolynomial (Fin d) R)
    (h : ∀ m : Fin d → ℤ, eval (fun i => (m i : R)) P = eval (fun i => (m i : R)) Q) : P = Q := by
  classical
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_zero_at_prod_finset (P - Q)
    (fun _ => (Finset.range ((P - Q).totalDegree + 1)).image fun k : ℕ => ((k : ℤ) : R))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
    · exact Nat.lt_succ_of_le (degreeOf_le_totalDegree _ i)
    · intro a b hab
      exact_mod_cast (Int.cast_injective hab : (a : ℤ) = b)
  · choose k _ hkx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (((k i : ℕ) : ℤ) : R) := funext fun i => (hkx i).symm
    rw [hx', map_sub, h, sub_self]
/-- 用归纳法证明条件 NumFieldPolyCond_21。 -/ theorem charZeroWittVector : NumFieldPolyCond_21 := by
  intro F _ _ d θ f Δ co Nf p _ σ _ hN hσ
  have : CharZero (WittVector p (ResGeo.PFC p)) := charZeroWittVector_2 p _
  refine pEqQ_33 _ _ fun m => ?_
  have hx : ∀ i, (∑ a : Fin d, σ i (θ ^ (a : ℕ)) * ((m a : ℤ) : WittVector p (ResGeo.PFC p))) = σ i (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm]
  calc eval (fun i => ((m i : ℤ) : WittVector p (ResGeo.PFC p)))
        (∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a)
      = ∏ i : Fin d, σ i (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
        simp only [map_prod, map_sum, map_mul, eval_C, eval_X]
        exact Finset.prod_congr rfl fun i _ => (hx i).trans (map_sum _ _ _)
    _ = ((Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) : ℤ) : WittVector p (ResGeo.PFC p)) := hσ _
    _ = ((eval m Nf : ℤ) : WittVector p (ResGeo.PFC p)) := by rw [hN]
    _ = eval (fun i => ((m i : ℤ) : WittVector p (ResGeo.PFC p))) (map (Int.castRingHom _) Nf) := by
        clear hN
        induction Nf using MvPolynomial.induction_on with
        | C a => simp
        | add P Q hP hQ => simp [hP, hQ]
        | mul_X P i hP => simp [hP]
end Arithmetic
end
end

section -- P.M15300
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 证明 BlockSizeCardCond blockSize。 -/
theorem blockSizeAux_13 (h1 : NumFieldFinrankCond_95) (h2 : NumFieldPolyCond_20) (h3 : NumFieldPolyCond_9) (h4 : NumFieldPolyCond_11) (h5 : NumFieldPolyCond_19) (h6Aux : NumFieldPolyCond_15) :
    BlockSizeCardCond blockSize := by
  classical
  refine ⟨powLeBlockSize, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd hn0Aux hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ isCoprimeIdeal_4 hz hρ hu hM hNormBound_4
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, hNdImpl, hNBound_5, hNe⟩ := h2 F d θ f Δ co hT
  have hQPos : (0 : ℝ) < (((Q + 1) * blockSize k : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (blockSizePos k))
  obtain ⟨ρ', hNatBd2, continuousAux_99, hErrEqMulLeMulOfNonnegRight⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * blockSize k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQPos).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, integerAux_22, hpk, hvan⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd hn0Aux hn hs
    hNdImpl hNBound_5 hNe hNatBd2 continuousAux_99 hErrEqMulLeMulOfNonnegRight hC hJ₀ isCoprimeIdeal_4 hz hρ hu hM hNormBound_4
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => integerAux_22 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => integerAux_22 (dvd_mul_of_dvd_left h Δ), lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (powLeBlockSize k)) hpk, hσ, ?_⟩
  exact h6Aux F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd hn0Aux hNe (fun i => (hρ i).1) hErrEqMulLeMulOfNonnegRight hΔ hσ hvan
/-- 证明 BlockSizeCardCond blockSize。 -/
theorem blockSizeAux_8 (t0 : ArithCond_298) (t1 : NumFieldFinrankCond_201) (t2 : NumFieldFinrankCond_205) (t3A : NumFieldPolyCond_10) (univPiFinset : NumFieldPolyCond_12)
    (n1 : NumFieldPolyCond_20) (r1 : NumFieldPolyCond_9) (e0 : ArithCond_316) (e1 : PrimePolyCond_4) (a1 : NumFieldPolyCond_19)
    (x0 : PrimeCondCond_17) (x1 : PrimeWittVectorCond_23) (x2Aux : PrimeWittVectorCond_25) (powBdA2 : PrimeCharPCond_112) (powBd8 : PrimeCond_25) (valPos6 : PrimeSubmodDepCond_5) (powBdBdLe : PrimeWittVectorCond_33)
    (mulLePow7 : NumFieldPolyCond_13) (powBd43 : NumFieldPolyCond_21) : BlockSizeCardCond blockSize :=
  blockSizeAux_13 (t0 t1 t2 t3A univPiFinset) n1 r1 (e0 e1) a1 (x0 x1 x2Aux powBdA2 powBd8 valPos6 powBdBdLe mulLePow7 powBd43)
end Arithmetic
end
end

section -- P.M07721
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
/-- 改写后证明系数的等式。 -/ theorem aevalEqEqCoeff_7 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) : wittVectorAevalEq_2 p K ι d n c ((aevalId p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (aevalId p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (aevalId p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [aevalId]
    simp [h0]
  · have hX : (aevalId p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : inrE fun _ : ι × Fin d => n) := by
      simp [aevalId, hn]
      try rfl
    rw [hX, wittVectorAevalEq_2, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
/-- 改写后证明条件 PrimeCharPCond_112。 -/ theorem aevalEqCoeff : PrimeCharPCond_112 := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, grpOver p (fun _ : ι × Fin d => n) K (X m) = (aevalId p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [grpOver, aeval_X]
  rw [hb, map_pow, aevalEqEqCoeff_7, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, grpOver, aeval_C, algebraMap_eq, map_pow]
end Arithmetic
end
end

section -- P.M62127
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
/-- 用归纳法证明条件 PrimeCond_25。 -/ theorem keyNull_2 : PrimeCond_25 := by
  intro p _ K _ ν κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s → (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
      have hspanA : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
        rw [Submodule.map_span, Set.image_singleton]
        exact Submodule.span_le.2 (by simpa using hU j hjs f)
      exact mul_le_mul' (sup_le_sup (sup_le_sup hspanA h0) ih') hD
  exact key s le_rfl
end Arithmetic
end
end

section -- P.M43809
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace MemInfWeightApplyTheory
open APF APF.PPM.WCP MvPolynomial
/-- 求出 idlEqP p (fun l => τ l + δ) a 的等价表达式。 -/ theorem addEq_1183 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : ProjH dep) :
    idlEqP p (fun l => τ l + δ) a = idlEqP p τ a + δ * idlEqP p 1 a := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring
end MemInfWeightApplyTheory
open APF.PPM.WCP in
/-- 用多项式估计证明条件 PrimeSubmodDepCond_5。 -/ theorem submodMemInf_2 : PrimeSubmodDepCond_5 := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [depIffSupp] at h1 h2 ⊢
  intro a ha
  have e1 : idlEqP p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : idlEqP p τ a ≤ γ := h2 a ha
  rw [MemInfWeightApplyTheory.addEq_1183]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]
end Arithmetic
end
end

section -- P.M92411
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HomCompCInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 求出 u ^ e * eval₂ g Y (evalNe2 Δ e P) 的等价表达式。 -/ theorem evalEq_471 {A S σ' : Type} [CommRing A] [CommRing S] (g : A →+* S) (Δ : A) (u : S)
    (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ' A) (hP : P.totalDegree ≤ e) (Y : σ' → S) :
    u ^ e * eval₂ g Y (evalNe2 Δ e P) = eval₂ g (fun l => u * Y l) P := by
  unfold evalNe2
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow]
  have hs : (m.sum fun _ t => t) ≤ e := (le_totalDegree hm).trans hP
  have hprodA : (m.prod fun l t => (u * Y l) ^ t) = u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t := by
    simp only [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprodA]
  have he : u ^ e = u ^ (m.sum fun _ t => t) * u ^ (e - m.sum fun _ t => t) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have h1 : u ^ (e - m.sum fun _ t => t) * g Δ ^ (e - m.sum fun _ t => t) = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [he]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * h1
/-- 逐点验证代入值的等式。 -/ theorem evalEqAeval_45 {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A) (Δ : ℤ)
    (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A)
    (g : A →+* S) (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P = u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  have hu' : u * g (Δ : A) = 1 := by rw [map_intCast]; exact hu
  have h := congrArg (eval₂Hom g U) hrel
  have hL : eval₂Hom g U (∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b)) = ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 2
    exact Subsingleton.elim _ _
  have hR : eval₂Hom g U (aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : A) (k + 1) P)) =
      eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (evalNe2 (Δ : A) (k + 1) P) := by
    rw [aeval_def, hom_eval₂, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    funext l
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  rw [hL, hR] at h
  calc eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P
      = u ^ (k + 1) * eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (evalNe2 (Δ : A) (k + 1) P) :=
        (evalEq_471 g (Δ : A) u hu' (k + 1) P (hP.trans (Nat.le_succ k)) _).symm
    _ = u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by rw [h]
variable {p : ℕ} [Fact p.Prime]
/-- 改写后证明 (Δ : WittVector p (ResGeo.PFC p)) 的可逆性。 -/ theorem isUnitWittVector_7 (Δ : ℤ) (h : ¬ (p : ℤ) ∣ Δ) : IsUnit (Δ : WittVector p (ResGeo.PFC p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (Δ : WittVector p (ResGeo.PFC p)).coeff 0 = (Δ : ResGeo.PFC p) := by
    have := map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) Δ
    rwa [WittVector.constantCoeff_apply] at this
  rw [h0]
  intro hz
  exact h ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 hz)
/-- 利用外延性证明维特向量的等式。 -/ theorem wittVector_104 {K σ' : Type} [CommRing K] (ψ : MvPolynomial σ' K →ₐ[K] MvPolynomial σ' K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ' K)) = WittVector.map C := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff]
  have := ψ.commutes (x.coeff m)
  rw [MvPolynomial.algebraMap_eq] at this
  exact this
/-- 求出 WittVector.truncate n (φ (eval₂ g x P)) 的等价表达式。 -/ theorem wittVectorEq_165 {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ) (g : A →+* WittVector p R)
    (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g) (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l)) (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂ P g φ x, hφ, hom_eval₂, hom_eval₂]
  congr 1
  funext l
  exact hxy l
/-- 证明维特向量的等式。 -/ theorem wittVectorEq_144 (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (l : ι) (q : Fin d) : WittVector.truncate n (WittVector.map (wittVectorAevalEq_2 p K ι d n c).toRingHom (aevalId p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q a) * aevalId p (fun _ : ι × Fin d => n) K (l, a)) :=
by
  have h := wittVecE2 (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' : ι × Fin d => ∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      aevalId p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)
  unfold wittVectorAevalEq_2
  exact h
end HomCompCInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField HomCompCInverseMulCancelTheory in
/-- 改写后证明条件 NumFieldPolyCond_13。 -/ theorem hunitWittVector : NumFieldPolyCond_13 := by
  intro F _ _ d ι κ n k θ f Δ co ρ' ρ p _ σ _hT integerAux_22 hdegAux hrel i q j hj
  have hunit := isUnitWittVector_7 (p := p) Δ integerAux_22
  have hu : WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (ResGeo.PFC p))) * (Δ : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))) = 1 := by
    rw [← map_intCast (WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))) Δ,
      ← map_mul, Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := evalEqAeval_45 θ Δ (fun b => ρ' (i, b)) (ρ i)
    ((WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))).comp (σ q))
    (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) _ hu (hdegAux i) (hrel i)
  beta_reduce at hE
  refine DepVec.wittIffCoeff.1 ?_ j hj
  have hR : (∑ b : Fin d, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) * aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b))) =
      WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (ResGeo.PFC p))) ^ (k + 1) *
        ∑ b : Fin d, ((WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))).comp
          (σ q)) (θ ^ (b : ℕ)) * aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, RingHom.comp_apply, mul_assoc]
  rw [hR, ← hE]
  refine wittVectorEq_165 n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, wittVector_104]
  · rw [wittVectorEq_144]
    refine congrArg (WittVector.truncate (p := p) n) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, RingHom.comp_apply, mul_assoc]
end Arithmetic
end
end

section -- P.M04713
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
/-- 利用外延性证明条件 PrimeWittVectorCond_25。 -/ theorem mvPolyAlgHomExt : PrimeWittVectorCond_25 := by
  intro p _ K _ ι d n c S _ _ z
  refine MvPolynomial.algHom_ext fun v => ?_
  obtain ⟨⟨q, j⟩, hj⟩ := v
  have hjn : j < n := hj
  rw [AlgHom.comp_apply]
  have e1 := depEqCoeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) ⟨(q, j), hj⟩
  rw [e1]
  unfold wittVectorAevalEq_2
  have e2 := depEqCoeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p (fun _ : ι × Fin d => n) K (q.1, a)) ⟨(q, j), hj⟩
  rw [e2]
  let f : psIdl K (fun _ : ι × Fin d => n) →+* S := (ev K (fun _ : ι × Fin d => n) z : psIdl K _ →+* S)
  have h1 : ev K (fun _ : ι × Fin d => n) z
      ((∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p (fun _ : ι × Fin d => n) K (q.1, a)).coeff j) =
      (WittVector.map f (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) *
        aevalId p (fun _ : ι × Fin d => n) K (q.1, a))).coeff j := by
    rw [WittVector.map_coeff]
    rfl
  rw [h1]
  refine (DepVec.wittIffCoeff (n := n)).1 ?_ j hjn
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · congr 1
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact MvPolynomial.aeval_C _ _
  · exact wittVecE2 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)
end Arithmetic
end
end

section -- P.M37527
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace NormMulLeNormSumLeTheory
open NumberField Polynomial
/-- 求出 aeval x r 的等价表达式。 -/ theorem aevalEqCoeff_4 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : S) (d : ℕ) (r : R[X])
    (h : r.natDegree < d) : aeval x r = ∑ a : Fin d, r.coeff a • x ^ (a : ℕ) := by
  rw [aeval_eq_sum_range' h, Finset.sum_range]
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 b.repr (aeval θ r) i = (r.coeff i : ℚ)。 -/
theorem exteriorPowerEqPowersetCard (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (i : Fin d) : b.repr (aeval θ r) i = (r.coeff i : ℚ) := by
  have e : aeval θ r = ∑ a : Fin d, ((r.coeff a : ℤ) : ℚ) • b a := by
    rw [aevalEqCoeff_4 θ d r h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]
/-- 分情况证明 r = 0。 -/ theorem rEqZero_5 (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (r : ℤ[X]) (h : r.natDegree < d) (h0 : aeval θ r = 0) : r = 0 := by
  ext i
  by_cases hi : i < d
  · have := exteriorPowerEqPowersetCard d θ b hb r h ⟨i, hi⟩
    rw [h0, map_zero] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    simpa using this.symm
  · simp only [coeff_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
/-- 借助整数运算证明 f ∣ R。 -/ theorem fDvdR (d : ℕ) (θ : F) (b : Module.Basis (Fin d) ℚ F) (hb : ∀ a, b a = θ ^ (a : ℕ))
    (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hd : 0 < d) (hf : aeval θ f = 0)
    (R : ℤ[X]) (h0 : aeval θ R = 0) : f ∣ R := by
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  rw [← modByMonic_eq_zero_iff_dvd hmonAux]
  refine rEqZero_5 d θ b hb _ (hdegAux ▸ natDegree_modByMonic_lt R hmonAux hf1) ?_
  have e : Polynomial.modByMonic R f + f * (R /ₘ f) = R := by simpa using modByMonic_add_div (p := R) (q := f)
  have : aeval θ R = aeval θ (Polynomial.modByMonic R f) + aeval θ f * aeval θ (R /ₘ f) := by
    conv_lhs => rw [← e]
    rw [map_add, map_mul]
  rw [hf, zero_mul, add_zero, h0] at this
  exact this.symm
/-- 求出 ((aeval θ p : 𝓞 F) : F) 的等价表达式。 -/ theorem polynomialEq_6 (θ : 𝓞 F) (p : ℤ[X]) : ((aeval θ p : 𝓞 F) : F) = aeval (θ : F) p := by
  have := aeval_algebraMap_apply F θ p
  exact this.symm
/-- 利用外延性证明 x = y。 -/ theorem xEqY_64 {x y : 𝓞 F} (h : (x : F) = (y : F)) : x = y := RingOfIntegers.ext h
/-- 逐点验证 ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) 的线性无关性。 -/
theorem linearIndependentGtPow_4 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))) :
    LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hind.map' ((algebraMap (𝓞 F) F).toIntAlgHom.toLinearMap)
      (LinearMap.ker_eq_bot.2 (fun x y h => xEqY_64 h))
    convert this using 1
    funext a
    simp
  exact (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
/-- 用反证法证明 minpoly ℚ θ = f.map (algebraMap ℤ ℚ)。 -/ theorem minpolyEqAeval (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hf : aeval θ f = 0) : minpoly ℚ θ = f.map (algebraMap ℤ ℚ) := by
  have hint : IsIntegral ℚ θ := IsIntegral.of_finite ℚ θ
  have hm := minpoly.monic hint
  have hdvd : minpoly ℚ θ ∣ f.map (algebraMap ℤ ℚ) := minpoly.dvd ℚ θ (by rw [aeval_map_algebraMap]; exact hf)
  have hdm : (f.map (algebraMap ℤ ℚ)).natDegree = d := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdegAux]
  refine (eq_of_monic_of_dvd_of_natDegree_le hm (hmonAux.map _) hdvd ?_).symm
  rw [hdm]
  by_contra hlt
  push_neg at hlt
  have e := aevalEqCoeff_4 θ d (minpoly ℚ θ) hlt
  rw [minpoly.aeval] at e
  have := (Fintype.linearIndependent_iff.1 hind) (fun a => (minpoly ℚ θ).coeff a) e.symm ⟨_, hlt⟩
  simp only at this
  have h1 : (minpoly ℚ θ).coeff (minpoly ℚ θ).natDegree = 1 := hm
  rw [h1] at this
  exact one_ne_zero this
/-- 求出 aeval θ (Polynomial.modByMonic p f) 的等价表达式。 -/
theorem aevalEq_738 {S : Type} [CommRing S] [Algebra ℤ S] (θ : S) (f : ℤ[X]) (hf : aeval θ f = 0) (p : ℤ[X]) :
    aeval θ (Polynomial.modByMonic p f) = aeval θ p := by
  have e : Polynomial.modByMonic p f + f * (p /ₘ f) = p := by simpa using modByMonic_add_div (p := p) (q := f)
  conv_rhs => rw [← e]
  rw [map_add, map_mul, hf, zero_mul, add_zero]
/-- 用gen定义 powerBasisAux_2。 -/ def powerBasisAux_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) : PowerBasis ℚ F where
  gen := θ
  dim := d
  basis := haveI : Nonempty (Fin d) := ⟨⟨0, hdpImpl⟩⟩; basisOfLinearIndependentOfCardEqFinrank hind (by simp [hd])
  basis_eq_pow := by intro i; simp
/-- 证明左端表达式等于 θ ^ (a : ℕ)。 -/ theorem powerBasisEqPow_2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (a : Fin d) : (powerBasisAux_2 d θ hind hd hdpImpl).basis a = θ ^ (a : ℕ) :=
  (powerBasisAux_2 d θ hind hd hdpImpl).basis_eq_pow a
/-- 改写后证明判别式的等式。 -/ theorem discrEqFinrank (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d) (hf : aeval θ f = 0) :
    Algebra.discr ℚ (powerBasisAux_2 d θ hind hd hdpImpl).basis = (-1) ^ (d * (d - 1) / 2) * Algebra.norm ℚ (aeval θ (derivative f)) := by
  rw [Algebra.discr_powerBasis_eq_norm, hd]
  have hg : (powerBasisAux_2 d θ hind hd hdpImpl).gen = θ := rfl
  rw [hg, minpolyEqAeval d θ hind f hmonAux hdegAux hf, derivative_map, aeval_map_algebraMap]
/-- 求出 ℤ, (Δ : 𝓞 F) * x 的等价表达式。 -/ theorem mulEqSum_26 (d : ℕ) (θ : 𝓞 F) (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d)
    (hf : aeval θ f = 0) (Δ : ℤ) (hΔ : (Δ : ℚ) = Algebra.discr ℚ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).basis)
    (x : 𝓞 F) : ∃ v : Fin d → ℤ, (Δ : 𝓞 F) * x = ∑ a : Fin d, v a • θ ^ (a : ℕ) := by
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← polynomialEq_6, hf]; rfl
  have hg : IsIntegral ℤ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).gen := RingOfIntegers.isIntegral_coe θ
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ hg (RingOfIntegers.isIntegral_coe x)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  have hlt : (Polynomial.modByMonic p f).natDegree < d := hdegAux ▸ natDegree_modByMonic_lt p hmonAux hf1
  refine ⟨fun a => (Polynomial.modByMonic p f).coeff a, ?_⟩
  rw [← aevalEqCoeff_4 θ d _ hlt]
  apply xEqY_64
  rw [polynomialEq_6, aevalEq_738 (θ : F) f hFMemIntermediateField p]
  have hp' : aeval (θ : F) p = Algebra.discr ℚ (powerBasisAux_2 d (θ : F) hind hd hdpImpl).basis • (x : F) := hp
  rw [hp', ← hΔ, Algebra.smul_def, map_intCast]
  simp
/-- 给出 matrixAux_744 的逐点定义。 -/ def matrixAux_744 (d : ℕ) (f : ℤ[X]) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => (Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f).coeff i
/-- 构造满足代数范数条件的 N。 -/ theorem norm2 (d : ℕ) (θ : F) (hind : LinearIndependent ℚ (fun a : Fin d => θ ^ (a : ℕ)))
    (hd : Module.finrank ℚ F = d) (hdpImpl : 0 < d) (f : ℤ[X]) (hmonAux : f.Monic) (hdegAux : f.natDegree = d)
    (hf : aeval θ f = 0) : ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) ∧ ∃ A B : ℤ[X], A * f + B * derivative f = C N := by
  have hb := powerBasisEqPow_2 d θ hind hd hdpImpl
  have hf1 : f ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdegAux; omega
  have hM : Algebra.leftMulMatrix (powerBasisAux_2 d θ hind hd hdpImpl).basis (aeval θ (derivative f)) = (matrixAux_744 d f).map (algebraMap ℤ ℚ) := by
    refine Matrix.ext fun i j => ?_
    show _ = algebraMap ℤ ℚ ((Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f).coeff i)
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb j]
    have e : aeval θ (derivative f) * θ ^ (j : ℕ) = aeval θ (Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f) := by
      rw [aevalEq_738 θ f hf, map_mul, map_pow, aeval_X]
    have hlt : (Polynomial.modByMonic (derivative f * X ^ (j : ℕ)) f).natDegree < d := by
      have := natDegree_modByMonic_lt (derivative f * X ^ (j : ℕ)) hmonAux hf1
      omega
    rw [e]
    refine (exteriorPowerEqPowersetCard d θ _ hb _ hlt i).trans ?_
    simp
  have hP : aeval (aeval θ (derivative f)) (matrixAux_744 d f).charpoly = 0 := by
    have h1 : aeval (Algebra.leftMulMatrix (powerBasisAux_2 d θ hind hd hdpImpl).basis (aeval θ (derivative f)))
        ((matrixAux_744 d f).charpoly.map (algebraMap ℤ ℚ)) = 0 := by
      rw [hM, ← Matrix.charpoly_map]
      exact Matrix.aeval_self_charpoly _
    rw [aeval_algHom_apply] at h1
    have h2 := Algebra.leftMulMatrix_injective (powerBasisAux_2 d θ hind hd hdpImpl).basis (h1.trans (map_zero _).symm)
    rwa [aeval_map_algebraMap] at h2
  have hdetAux : (((matrixAux_744 d f).det : ℤ) : ℚ) = Algebra.norm ℚ (aeval θ (derivative f)) := by
    rw [Algebra.norm_eq_matrix_det (powerBasisAux_2 d θ hind hd hdpImpl).basis, hM, ← RingHom.mapMatrix_apply]
    exact RingHom.map_det (algebraMap ℤ ℚ) (matrixAux_744 d f)
  have hLtAux_10 : (matrixAux_744 d f).det = (-1) ^ d * (matrixAux_744 d f).charpoly.coeff 0 := by
    rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  have hR : aeval θ (derivative f * (divX (matrixAux_744 d f).charpoly).comp (derivative f) + C ((matrixAux_744 d f).charpoly.coeff 0)) = 0 := by
    have e := X_mul_divX_add (matrixAux_744 d f).charpoly
    have : aeval θ (derivative f * (divX (matrixAux_744 d f).charpoly).comp (derivative f) +
        C ((matrixAux_744 d f).charpoly.coeff 0)) = aeval (aeval θ (derivative f)) (matrixAux_744 d f).charpoly := by
      conv_rhs => rw [← e]
      simp only [map_add, map_mul, aeval_comp, aeval_X, aeval_C]
    rw [this, hP]
  obtain ⟨g, hg⟩ := fDvdR d θ _ hb f hmonAux hdegAux hdpImpl hf _ hR
  refine ⟨(matrixAux_744 d f).det, hdetAux, C ((-1) ^ d) * g, -(C ((-1) ^ d) * (divX (matrixAux_744 d f).charpoly).comp (derivative f)), ?_⟩
  rw [hLtAux_10, C_mul]
  linear_combination (-(C ((-1 : ℤ) ^ d))) * hg
/-- 改写后证明 house (x * y) ≤ house x * house y。 -/ theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 证明 house x 非负。 -/ theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
/-- 给出 house (∑ a ∈ s, g a) 的上界。 -/ theorem scaleRootsIffEval {α : Type} (s : Finset α) (g : α → F) : house (∑ a ∈ s, g a) ≤ ∑ a ∈ s, house (g a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 改写后证明 house ((n : F)) ≤ |(n : ℝ)|。 -/ theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
/-- 化简后得到 house (1 : F) ≤ 1。 -/ theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
/-- 用归纳法证明 house (x ^ e) ≤ house x ^ e。 -/ theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
/-- 给出 house (aeval θ (derivative f)) 的上界。 -/
theorem houseLePow_7 (d : ℕ) (θ : F) (f : ℤ[X]) (hdegAux : f.natDegree = d) (hdpImpl : 0 < d) (M : ℝ) (hM0Aux : 0 ≤ M)
    (hc : ∀ i, |(f.coeff i : ℝ)| ≤ M) (H : ℝ) (exp149 : 1 ≤ H) (hθ : house θ ≤ H) : house (aeval θ (derivative f)) ≤ d * ((M * d) * H ^ (d - 1)) := by
  have hlt : (derivative f).natDegree < d := by
    have := natDegree_derivative_lt (p := f) (by omega)
    omega
  rw [aevalEqCoeff_4 θ d _ hlt]
  refine (scaleRootsIffEval _ _).trans ?_
  have htermA : ∀ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ (M * d) * H ^ (d - 1) := by
    intro a
    rw [zsmul_eq_mul]
    refine (houseBound_3 _ _).trans ?_
    apply mul_le_mul _ _ (houseNonneg _) (by positivity)
    · refine (hint _).trans ?_
      rw [coeff_derivative]
      push_cast
      rw [abs_mul]
      have ha : |((a : ℕ) : ℝ) + 1| ≤ d := by
        rw [abs_of_nonneg (by positivity)]
        have : (a : ℕ) + 1 ≤ d := a.2
        exact_mod_cast this
      exact mul_le_mul (hc _) ha (abs_nonneg _) hM0Aux
    · refine (hpowA _ _).trans ?_
      calc house θ ^ (a : ℕ) ≤ H ^ (a : ℕ) := pow_le_pow_left₀ (houseNonneg _) hθ _
        _ ≤ H ^ (d - 1) := pow_le_pow_right₀ exp149 (by have := a.2; omega)
  calc ∑ a : Fin d, house ((derivative f).coeff a • θ ^ (a : ℕ)) ≤ ∑ a : Fin d, (M * d) * H ^ (d - 1) := Finset.sum_le_sum fun a _ => htermA a
    _ = d * ((M * d) * H ^ (d - 1)) := by simp
/-- 给出 |((Algebra.norm ℤ x : ℤ) : ℝ)| 的上界。 -/ theorem normLeHouse_2 (x : 𝓞 F) : |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  have h1 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have h2 := Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)
  have h3 : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← h1]
    simp
  rw [h3, h2, norm_prod, ← AlgHom.card ℚ F ℂ, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_le_pi_norm (canonicalEmbedding F (x : F)) σ.toRingHom
/-- 给出 |(f.coeff i : ℝ)| 的上界。 -/ theorem evalLeMax (d : ℕ) (θ : F) (hd : Module.finrank ℚ F = d) (f : ℤ[X])
    (hminAux : minpoly ℚ θ = f.map (algebraMap ℤ ℚ)) (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ (max 1 (house θ)) ^ d * 2 ^ d := by
  have hc := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := θ)
    (fun φ => (NumberField.canonicalEmbedding.norm_le_iff _ _).1 le_rfl φ) i
  rw [hminAux, Polynomial.coeff_map, hd] at hc
  have e : ‖(algebraMap ℤ ℚ) (f.coeff i)‖ = |(f.coeff i : ℝ)| := by
    simp [Int.norm_eq_abs]
  rw [e, max_comm] at hc
  refine hc.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.choose_le_two_pow d (d / 2)
/-- 用多项式估计证明 intHt N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X。 -/ theorem powBoundAux_1618 (d : ℕ) (hdpImpl : 0 < d) (N : ℤ) (H X : ℝ) (exp149 : 1 ≤ H) (hX : 1 ≤ X)
    (hL : Real.log H ≤ 2 * ((d : ℝ) + 1) * X)
    (hN : |(N : ℝ)| ≤ ((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) : intHt N ≤ 4 * ((d : ℝ) + 1) ^ 3 * X := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdpImpl
  have hd0Aux : (d : ℝ) ≠ 0 := by positivity
  have hH0 : H ≠ 0 := by positivity
  have hM0Aux : H ^ d * 2 ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ hH0) (by norm_num)
  have hMdImpl : H ^ d * 2 ^ d * (d : ℝ) ≠ 0 := mul_ne_zero hM0Aux hd0Aux
  have hP : H ^ (d - 1) ≠ 0 := pow_ne_zero _ hH0
  have hX1 : H ^ d * 2 ^ d * (d : ℝ) * H ^ (d - 1) ≠ 0 := mul_ne_zero hMdImpl hP
  have hB1 : (1 : ℝ) ≤ (d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1)) := by
    have e1 : (1 : ℝ) ≤ H ^ d := one_le_pow₀ exp149
    have e2 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    have e3A : (1 : ℝ) ≤ H ^ (d - 1) := one_le_pow₀ exp149
    have e4 : (1 : ℝ) ≤ H ^ d * 2 ^ d := one_le_mul_of_one_le_of_one_le e1 e2
    have e5 : (1 : ℝ) ≤ H ^ d * 2 ^ d * d := one_le_mul_of_one_le_of_one_le e4 hdR
    exact one_le_mul_of_one_le_of_one_le hdR (one_le_mul_of_one_le_of_one_le e5 e3A)
  unfold intHt
  have h1 : Real.log (max 1 |(N : ℝ)|) ≤ Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) :=
    Real.log_le_log (by positivity) (max_le (one_le_pow₀ hB1) hN)
  have h2 : Real.log (((d : ℝ) * ((H ^ d * 2 ^ d * d) * H ^ (d - 1))) ^ d) =
      (d : ℝ) * (2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d - 1 : ℕ) : ℝ)) * Real.log H) := by
    rw [Real.log_pow, Real.log_mul hd0Aux hX1, Real.log_mul hMdImpl hP, Real.log_mul hM0Aux hd0Aux,
      Real.log_mul (pow_ne_zero _ hH0) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
    ring
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hdpImpl]; simp
  rw [hc] at h2
  have hLdNonneg : Real.log d ≤ (d : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hl2Aux : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hL0Aux : 0 ≤ Real.log H := Real.log_nonneg exp149
  have a1 : (2 * (d : ℝ) - 1) * Real.log H ≤ (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1) * X) := mul_le_mul_of_nonneg_left hL (by linarith)
  have a2 : (d : ℝ) * Real.log 2 ≤ d := mul_le_of_le_one_right (by positivity) hl2Aux
  have a3 : (d : ℝ) ≤ d * X := le_mul_of_one_le_right (by positivity) hX
  have i1A : 2 * Real.log d + d * Real.log 2 + ((d : ℝ) + ((d : ℝ) - 1)) * Real.log H ≤ (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) * X := by
    nlinarith
  have i2A := mul_le_mul_of_nonneg_left i1A (show (0 : ℝ) ≤ d by positivity)
  have i3A : (d : ℝ) * (3 * (d : ℝ) + (2 * (d : ℝ) - 1) * (2 * ((d : ℝ) + 1))) ≤ 4 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith
  have i4A := mul_le_mul_of_nonneg_right i3A (show (0 : ℝ) ≤ X by linarith)
  rw [h2] at h1
  nlinarith
end NormMulLeNormSumLeTheory
open NormMulLeNormSumLeTheory Polynomial NumberField in
/-- 逐步推得条件 NumFieldPolyCond_10。 -/ theorem mvPolyDistinct_2 : NumFieldPolyCond_10 := by
  intro F _ _ d θ f hd hmonAux hdegAux oneLeExpExp hind hH
  have hdpImpl : 0 < d := hd ▸ Module.finrank_pos
  have hAlgIndependentEqRestrict := linearIndependentGtPow_4 d θ hind
  have hFMemIntermediateField : aeval (θ : F) f = 0 := by rw [← polynomialEq_6, oneLeExpExp]; rfl
  have hminAux := minpolyEqAeval d (θ : F) hAlgIndependentEqRestrict f hmonAux hdegAux hFMemIntermediateField
  obtain ⟨N, hN, A, B, hAB⟩ := norm2 d (θ : F) hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux hFMemIntermediateField
  have indepAux_45 : N = Algebra.norm ℤ (aeval θ (derivative f)) := by
    have h1 := Algebra.coe_norm_int (aeval θ (derivative f))
    rw [polynomialEq_6, ← hN] at h1
    exact_mod_cast h1.symm
  have hs : ((-1 : ℤ) ^ (d * (d - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hAevalEq_108 : |(((-1 : ℤ) ^ (d * (d - 1) / 2) : ℤ) : ℝ)| = 1 := by simp
  refine ⟨(-1) ^ (d * (d - 1) / 2) * N, ?_, ⟨C ((-1) ^ (d * (d - 1) / 2)) * A, C ((-1) ^ (d * (d - 1) / 2)) * B, ?_⟩, ?_, ?_⟩
  · refine mul_ne_zero hs ?_
    intro inlInr
    have hY : aeval (θ : F) (derivative f) = 0 := by
      have : Algebra.norm ℚ (aeval (θ : F) (derivative f)) = 0 := by rw [← hN, inlInr]; simp
      exact (Algebra.norm_eq_zero_iff).1 this
    have hlt : (derivative f).natDegree < d := by
      have := natDegree_derivative_lt (p := f) (by omega)
      omega
    have h0 := rEqZero_5 d (θ : F) _ (powerBasisEqPow_2 d (θ : F) hAlgIndependentEqRestrict hd hdpImpl) _ hlt hY
    have hc := congrArg (fun p => p.coeff (d - 1)) h0
    simp only [coeff_derivative, coeff_zero] at hc
    have e : d - 1 + 1 = d := by omega
    rw [e] at hc
    have hlead : f.coeff d = 1 := by rw [← hdegAux]; exact hmonAux
    rw [hlead, one_mul] at hc
    have : ((d - 1 : ℕ) : ℤ) + 1 = (d : ℤ) := by push_cast [Nat.cast_sub hdpImpl]; ring
    rw [this] at hc
    omega
  · rw [C_mul, ← hAB]
    ring
  · have hX := oneLeLogDiscr F
    have exp149 : (1 : ℝ) ≤ max 1 (house (θ : F)) := le_max_left _ _
    have hc := evalLeMax d (θ : F) hd f hminAux
    have logMax_18 := houseLePow_7 d (θ : F) f hdegAux hdpImpl _ (by positivity) hc _ exp149 (le_max_right _ _)
    have hnorm := normLeHouse_2 (aeval θ (derivative f))
    rw [polynomialEq_6, hd, ← indepAux_45] at hnorm
    have hN' : |(N : ℝ)| ≤ ((d : ℝ) * ((max 1 (house (θ : F)) ^ d * 2 ^ d * d) * max 1 (house (θ : F)) ^ (d - 1))) ^ d :=
      hnorm.trans (pow_le_pow_left₀ (houseNonneg _) logMax_18 _)
    have hb := powBoundAux_1618 d hdpImpl N _ _ exp149 hX hH hN'
    have e : intHt ((-1) ^ (d * (d - 1) / 2) * N) = intHt N := by
      unfold intHt
      rw [Int.cast_mul, abs_mul, hAevalEq_108, one_mul]
    rw [e]
    exact hb
  · refine mulEqSum_26 d θ hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux oneLeExpExp _ ?_
    rw [discrEqFinrank d (θ : F) hAlgIndependentEqRestrict hd hdpImpl f hmonAux hdegAux hFMemIntermediateField, ← hN]
    push_cast
    ring
end Arithmetic
end
end

section -- P.M43051
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HouseNormMulLeTheory
open APF MvPolynomial NumberField
section House
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 house (x * y) ≤ house x * house y。 -/ theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
/-- 证明 house x 非负。 -/ theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
/-- 给出 house (∑ a ∈ s, f a) 的上界。 -/ theorem scaleRootsIffEval {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
/-- 改写后证明 house ((n : F)) ≤ |(n : ℝ)|。 -/ theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
/-- 化简后得到 house (0 : F) = 0。 -/ theorem hzeroA : house (0 : F) = 0 := by
  unfold house
  simp
/-- 化简后得到 house (1 : F) ≤ 1。 -/ theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
/-- 用归纳法证明 house (x ^ e) ≤ house x ^ e。 -/ theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
end House
section Poly
variable {F : Type} [Field F] [NumberField F]
/-- 由定义直接得到 (x : F) = algebraMap (𝓞 F) F x。 -/ theorem aevalEqMvPowerSeries (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl
/-- 用和式定义 mvPolyAux_849。 -/ def mvPolyAux_849 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)
/-- 以 fun q => Finsupp.single q.1 1 定义此量。 -/ def lexAux (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1
/-- 化简后得到关于IsWeightedHomogeneous的断言。 -/ theorem isWeightedHomogLex (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (lexAux ι d) (mvPolyAux_849 θ d l) (Finsupp.single l 1) := by
  unfold mvPolyAux_849
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (lexAux ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (lexAux ι d) (l, a))
  simpa [lexAux] using this
/-- 证明 IsHomogeneous (mvPolyAux_849 θ d l) 1。 -/ theorem isHomogMvPoly (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (mvPolyAux_849 θ d l) 1 := by
  unfold mvPolyAux_849
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _
/-- 以 ((d : ℝ) * M ^ d) * H 为上界。 -/ theorem houseLePow_6 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * mvPolyAux_849 θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (houseNonneg _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [aevalEqMvPowerSeries, map_mul, map_pow, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries]
      refine (houseBound_3 _ _).trans (mul_le_mul ?_ (hP _) (houseNonneg _) (by positivity))
      refine (hpowA _ _).trans ((pow_le_pow_left₀ (houseNonneg _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, aevalEqMvPowerSeries, map_zero, hzeroA]
      positivity
  unfold mvPolyAux_849
  rw [Finset.mul_sum, coeff_sum, aevalEqMvPowerSeries, map_sum]
  refine (scaleRootsIffEval _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _
end Poly
section Mono
variable {F : Type} [Field F] [NumberField F]
/-- 给出 mvPolyAux_811 的逐点定义。 -/ def mvPolyAux_811 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvPolyAux_849 θ d l) (monomial m 1)
/-- 改写后证明 mvPolyAux_811 θ d (0 : ι →₀ ℕ) = 1。 -/ theorem mvPolyEqOne_35 (θ : 𝓞 F) (d : ℕ) {ι : Type} : mvPolyAux_811 θ d (0 : ι →₀ ℕ) = 1 := by
  unfold mvPolyAux_811
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]
/-- 求出 mvPolyAux_811 θ d (Finsupp.single a b + f) 的等价表达式。 -/ theorem mvPolyEq_665 (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    mvPolyAux_811 θ d (Finsupp.single a b + f) = mvPolyAux_849 θ d a ^ b * mvPolyAux_811 θ d f := by
  unfold mvPolyAux_811
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)
/-- 要求 IsWeightedHomogeneous (lexAux ι d) P v 等条件。 -/
def ValH (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (lexAux ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H
/-- 用归纳法证明关于乘方的断言。 -/ theorem valuationCondFinsupp (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : ValH θ d P v e H) (a : ι) (b : ℕ) :
    ValH θ d (mvPolyAux_849 θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : mvPolyAux_849 θ d a ^ (b + 1) * P = (mvPolyAux_849 θ d a ^ b * P) * mvPolyAux_849 θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (isWeightedHomogLex θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (isHomogMvPoly θ d a)
      convert this using 1
      omega
    · intro n
      have := houseLePow_6 θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring
/-- 用归纳法证明乘方的等式。 -/ theorem valuationCondGtSum (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    ValH θ d (mvPolyAux_811 θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [mvPolyEqOne_35]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using honeA
      · rw [aevalEqMvPowerSeries, map_zero, hzeroA]
        simp
  | single_add a b f ha hb ih =>
    rw [mvPolyEq_665]
    have := valuationCondFinsupp θ d M hM hM1 _ _ _ _ ih a b
    have mvPolySubring : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [mvPolySubring]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring
end Mono
section Main
variable {F : Type} [Field F] [NumberField F]
/-- 给出 mvPolyAux_788 的逐点定义。 -/ def mvPolyAux_788 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvPolyAux_849 θ d l) (evalNe2 (Δ : 𝓞 F) k P)
/-- 逐步推得 evalNe2 Δ (k + 1) P = C Δ * evalNe2 Δ k P。 -/
theorem evalDistinctEq_20 {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) : evalNe2 Δ (k + 1) P = C Δ * evalNe2 Δ k P := by
  unfold evalNe2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring
/-- 证明关于IsWeightedHomogeneous的断言。 -/
theorem isWeightedHomogLex_2 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (lexAux ι d) (mvPolyAux_811 θ d m) m :=
  (valuationCondGtSum θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1
/-- 求出 (mvPolyAux_788 θ d Δ k P).coeff n 的等价表达式。 -/
theorem mvPolyEqCoeff_34 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (mvPolyAux_788 θ d Δ k P).coeff n = P.coeff (Finsupp.weight (lexAux ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (lexAux ι d) n).sum fun _ t => t) *
      (mvPolyAux_811 θ d (Finsupp.weight (lexAux ι d) n)).coeff n := by
  classical
  have htermA : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => mvPolyAux_849 θ d l) (monomial m c) = C c * mvPolyAux_811 θ d m := by
    intro m c
    unfold mvPolyAux_811
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold mvPolyAux_788 evalNe2
  rw [map_sum, coeff_sum]
  simp_rw [htermA, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (lexAux ι d) n → (mvPolyAux_811 θ d m).coeff n = 0 := by
    intro m hNeA
    by_contra hc
    exact hNeA (isWeightedHomogLex_2 θ d m hc).symm
  by_cases h0 : Finsupp.weight (lexAux ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (lexAux ι d) n)]
    · intro m _ hNeA
      rw [hz m hNeA, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have hNeA : m ≠ Finsupp.weight (lexAux ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m hNeA, mul_zero]
/-- 分情况证明左端表达式等于 co (T.coeff n) b。 -/ theorem supportEqCoeff_8 {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]
/-- 以 kappa1 d k 为上界。 -/
theorem primitiveElementConstantBound_2 (d k : ℕ) : k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d ≤ kappa1 d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have hk1Aux : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have hD3EqAdd : (d + 1) ^ 3 ≤ (d + 2) ^ 5 := (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hd1Aux : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have distAux_14 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hD3EqAdd)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := (Nat.mul_le_mul hk hd1Aux).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have BallEncardCondition : k * d * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk distAux_14)
  have BallSigCondition : primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul hk1Aux hD3EqAdd))
  have E : kappa1 d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold kappa1
    ring
  rw [E]
  -- 用 P 代表上式，随后只需处理这个新变量。
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 BallEncardCondition BallSigCondition
  omega
end Main
section Final
variable {F : Type} [Field F] [NumberField F]
/-- 分情况证明共轭绝对值的比较关系。 -/ theorem logBound_547 (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (hdegAux : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) : Real.log (max 1 (house (((mvPolyAux_788 θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * intHt Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with hMdefA
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlpAux : 0 ≤ intHt Δ := Real.log_nonneg (le_max_left _ _)
  -- 按条件 hz 是否成立分支。
  by_cases hz : (mvPolyAux_788 θ d Δ k P).coeff n = 0
  · rw [hz, aevalEqMvPowerSeries, map_zero, hzeroA, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * intHt Δ := mul_nonneg (Nat.cast_nonneg _) hlpAux
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) := mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMeasureLeAdd))
    linarith
  set m := Finsupp.weight (lexAux ι d) n with hm
  have hc := mvPolyEqCoeff_34 θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hmkAux : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans hdegAux
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have hE1 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [aevalEqMvPowerSeries, map_pow, map_intCast]
    refine (hpowA _ _).trans ((pow_le_pow_left₀ (houseNonneg _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((mvPolyAux_811 θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((valuationCondGtSum θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ hE1 hmkAux)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have hprodA : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvPolyAux_811 θ d m).coeff n : 𝓞 F)) : F) ≤ A * D ^ k * E ^ k := by
    rw [aevalEqMvPowerSeries, map_mul, map_mul, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries]
    refine (houseBound_3 _ _).trans ?_
    refine mul_le_mul ?_ h3 (houseNonneg _) (by positivity)
    refine (houseBound_3 _ _).trans ?_
    exact mul_le_mul h1 h2 (houseNonneg _) (by positivity)
  have diffExp : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvPolyAux_811 θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) hE1, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) hprodA)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have hlAImpl : Real.log A ≤ B := hB m
  have hLENeZero : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have hOneLeLogDiscr : Real.log D = intHt Δ := rfl
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hLENeZero hk0Aux
  rw [hOneLeLogDiscr] at diffExp
  linarith
end Final
/-- 利用外延性证明条件 NumFieldPolyCond_9。 -/ theorem rangeEqIdeal : NumFieldPolyCond_9 := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B hdegAux hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => mvPolyAux_788 θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, supportEqCoeff_8] at hn
    have hTn : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := mvPolyEqCoeff_34 θ d Δ k (ρ q.1) n
    change (mvPolyAux_788 θ d Δ k (ρ q.1)).coeff n ≠ 0 at hTn
    rw [hc] at hTn
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul hTn)
    have hS := right_ne_zero_of_mul hTn
    have hh := (valuationCondGtSum θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (lexAux ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (hdegAux q.1)
  · intro q n
    rw [supportEqCoeff_8]
    refine (hT.hLogBound_22 _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := logBound_547 d k θ Δ (ρ q.1) B hB0 (hdegAux q.1) (hB q.1) n
    have hX := oneLeLogDiscr F
    have hc0 : (0 : ℝ) ≤ primitiveElementConstant d := Nat.cast_nonneg _
    have hΔ := hT.hPrimitiveElementConstantBound
    have hθ := hT.hθ
    have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d : ℕ) : ℝ) ≤ (kappa1 d k : ℝ) := by
      exact_mod_cast primitiveElementConstantBound_2 d k
    push_cast at hN
    have i1A : (k : ℝ) * intHt Δ ≤ k * (primitiveElementConstant d * logDiscr_7 F) := mul_le_mul_of_nonneg_left hΔ hk0Aux
    have i2A : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (primitiveElementConstant d * logDiscr_7 F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hd0Aux) hk0Aux
    have i3A : (k : ℝ) * d ≤ k * d * logDiscr_7 F := by nlinarith [mul_nonneg hk0Aux hd0Aux]
    have i4A := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ logDiscr_7 F by linarith)
    change Real.log (max 1 (house (((mvPolyAux_788 θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + primitiveElementConstant d * logDiscr_7 F ≤ B + kappa1 d k * logDiscr_7 F
    nlinarith
  · intro i
    rw [evalDistinctEq_20 _ _ _ (hdegAux i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * mvPolyAux_788 θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (mvPolyAux_788 θ d Δ k (ρ i)).support, monomial n' (co ((mvPolyAux_788 θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, supportEqCoeff_8, eq_intCast, zsmul_eq_mul]
    ring
end HouseNormMulLeTheory
/-- 由 rangeEqIdeal 推出 NumFieldPolyCond_9。 -/ theorem mvPolyEqAeval_13 : NumFieldPolyCond_9 := HouseNormMulLeTheory.rangeEqIdeal
end Arithmetic
end
end
