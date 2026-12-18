import Conjectures.Goldbach.AlreadFourTerm.Abc.AtomicRules
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M64377 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (hn : 0 < n)
  (τ : ι → ℝ) (N : ℕ)
theorem depAux_84 (m : ℕ) :
    dep3 (φ := φ) (s := s) p n k τ (Finsupp.single (tendstoAtTop n hn) m) = m := by
  unfold dep3
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp [tendstoAtTop, evalIff5, inlInr_14]
theorem depEq_64 (a b : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    dep3 p n k τ (a + b) = dep3 p n k τ a + dep3 p n k τ b := by
  unfold dep3
  exact map_add _ a b
theorem supportMonomEqMonom (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) (S : Finset (ProjH (fun _ : ArithCarrier ι φ s => n)))
    (hS : F.support ⊆ S) :
    BinFm p K n k hn τ N F = ∑ a ∈ S, monomial (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) (F.coeff a) := by
  unfold BinFm
  refine Finset.sum_subset hS fun a _ ha => ?_
  rw [notMem_support_iff.mp ha, monomial_zero]
theorem supportMonomEq_2 (F G : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (F + G) = BinFm p K n k hn τ N F + BinFm p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := by
    intro a ha
    rw [Finset.mem_union]
    by_contra h
    push_neg at h
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_add, notMem_support_iff.mp h.1, notMem_support_iff.mp h.2, add_zero] at ha
    exact ha rfl
  rw [supportMonomEqMonom p K n k hn τ N (F + G) (F.support ∪ G.support) hS,
    supportMonomEqMonom p K n k hn τ N F (F.support ∪ G.support) Finset.subset_union_left,
    supportMonomEqMonom p K n k hn τ N G (F.support ∪ G.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_add, map_add]
theorem supportMonomEq_10 (c : K) (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (c • F) = c • BinFm p K n k hn τ N F := by
  rw [supportMonomEqMonom p K n k hn τ N (c • F) F.support support_smul, BinFm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MvPolynomial.coeff_smul, smul_monomial]
def BinFm.toFunSupportMonom : psIdl K (fun _ : ArithCarrier ι φ s => n) →ₗ[K] psIdl K (fun _ : ArithCarrier ι φ s => n) where
  toFun := BinFm p K n k hn τ N
  map_add' := supportMonomEq_2 p K n k hn τ N
  map_smul' := supportMonomEq_10 p K n k hn τ N
theorem sumEq_147 {α : Type*} (S : Finset α) (f : α → psIdl K (fun _ : ArithCarrier ι φ s => n)) :
    BinFm p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, BinFm p K n k hn τ N (f i) :=
  map_sum (BinFm.toFunSupportMonom p K n k hn τ N) f S
theorem monomialEq_3 (b : ProjH (fun _ : ArithCarrier ι φ s => n)) (c : K) :
    BinFm p K n k hn τ N (monomial b c) = monomial (b + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ b)) c := by
  classical
  rw [supportMonomEqMonom p K n k hn τ N _ {b} support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    if_pos rfl]
theorem supportMonomMemRestrictSupport (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) (S : Set (ProjH (fun _ : ArithCarrier ι φ s => n)))
    (h : ∀ a ∈ F.support, a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a) ∈ S) :
    BinFm p K n k hn τ N F ∈ restrictSupport K S := by
  unfold BinFm
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [mem_restrictSupport_iff]
  intro x hx
  have hx' := support_monomial_subset (Finset.mem_coe.mp hx)
  rw [Finset.mem_singleton] at hx'
  rw [hx']
  exact h a ha
theorem depLeN {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submodAux_141 p K n k τ N)
    {a : ProjH (fun _ : ArithCarrier ι φ s => n)} (ha : a ∈ F.support) : dep3 p n k τ a ≤ N := by
  unfold submodAux_141 at hF
  exact ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
theorem supportMonomEq_4 (N' : ℕ) {F G : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submodAux_141 p K n k τ N)
    (hG : G ∈ submodAux_141 p K n k τ N') :
    BinFm p K n k hn τ (N + N') (F * G) = BinFm p K n k hn τ N F * BinFm p K n k hn τ N' G := by
  have hFG : F * G = ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [as_sum F, as_sum G]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hFG, supportMonomEqMonom p K n k hn τ N F F.support subset_rfl,
    supportMonomEqMonom p K n k hn τ N' G G.support subset_rfl, Finset.sum_mul_sum]
  simp only [sumEq_147, monomialEq_3]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have h1 := depLeN p K n k τ N hF ha
  have h2 := depLeN p K n k τ N' hG hb
  rw [monomial_mul, depEq_64,
    show N + N' - (dep3 p n k τ a + dep3 p n k τ b) = (N - dep3 p n k τ a) + (N' - dep3 p n k τ b) by omega,
    Finsupp.single_add]
  congr 1
  abel
theorem supportMonom_21 : BinFm (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (tendstoAtTop n hn) ^ N := by
  rw [← C_1, C_apply, monomialEq_3, X_pow_eq_monomial]
  congr 1
  simp [dep3]
theorem subfieldMembership_2 {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hF : F ∈ submodAux_141 p K n k τ N) :
    BinFm p K n k hn τ N F ∈ submodAux_111 p K n k τ N := by
  unfold submodAux_111
  refine supportMonomMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  show dep3 p n k τ (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) = N
  rw [depEq_64, depAux_84]
  have := depLeN p K n k τ N hF ha
  omega
theorem finsuppEqAevalIff (ω : ArithCarrier ι φ s → ℝ) (a : ProjH (fun _ : ArithCarrier ι φ s => n)) (m : ℕ) :
    idlEqP p ω (a + Finsupp.single (tendstoAtTop n hn) m) = idlEqP p ω a + m * (ω evalIff5 * natBd p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) := by
  unfold idlEqP
  rw [map_add]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul]
  rfl
theorem outPrime_32 : natBd p (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [natBd, tendstoAtTop, zero_add, pow_one]
  rw [hpn]
  field_simp
theorem supportMonomMemSubmodDep {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (d : ℝ) (hF : F ∈ smDep p _ K 1 d) :
    BinFm p K n k hn τ N F ∈ smDep p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  unfold smDep at hF ⊢
  refine supportMonomMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : idlEqP p 1 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show idlEqP p 1 (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) ≤ d + N / (p : ℝ) ^ (n - 1)
  rw [finsuppEqAevalIff, outPrime_32 p n hn, Pi.one_apply, one_mul, mul_one_div]
  have h2 : ((N - dep3 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  have h3 : ((N - dep3 p n k τ a : ℕ) : ℝ) / (p : ℝ) ^ (n - 1) ≤ N / (p : ℝ) ^ (n - 1) := by gcongr
  linarith
theorem supportMonomSubmodDep {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} (d : ℝ)
    (hF : F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d) :
    BinFm p K n k hn τ N F ∈ smDep p _ K (algebraicIndependent_2 (ι := ι) (φ := φ) (s := s)) d := by
  unfold smDep at hF ⊢
  refine supportMonomMemRestrictSupport p K n k hn τ N F _ fun a ha => ?_
  have h1 : idlEqP p algebraicIndependent_2 a ≤ d := ((mem_restrictSupport_iff K).mp hF) (Finset.mem_coe.mpr ha)
  show idlEqP p algebraicIndependent_2 (a + Finsupp.single (tendstoAtTop n hn) (N - dep3 p n k τ a)) ≤ d
  have h0 : algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) evalIff5 = 0 := rfl
  rw [finsuppEqAevalIff, h0, zero_mul, mul_zero, add_zero]
  exact h1
include hn in
theorem inlInrEqDep (a : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    idlEqP p (inlInr_3 n k τ) a = (dep3 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  simp only [idlEqP, dep3, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hom : inlInr_3 n k τ l = (inlInr_14 n k τ l : ℝ) := by rcases l with l | u | q <;> simp [inlInr_3, inlInr_14]
  simp only [natBd, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, hom]
  rw [hpn, pow_succ]
  field_simp
include hn in
theorem submodDepIffSubmod (F : psIdl K (fun _ : ArithCarrier ι φ s => n)) (E : ℕ) :
    F ∈ smDep p _ K (inlInr_3 n k τ) E ↔ F ∈ submodAux_141 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _
  have hsetAux : {a : ProjH (fun _ : ArithCarrier ι φ s => n) | idlEqP p (inlInr_3 n k τ) a ≤ (E : ℝ)} =
      {a | dep3 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    simp only [Set.mem_setOf_eq, inlInrEqDep p n k hn τ a]
    rw [div_le_iff₀ hp, ← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le, mul_comm]
  unfold smDep submodAux_141
  rw [hsetAux]
theorem monomialEq_19 (e : ProjH (fun _ : ArithCarrier ι φ s => n)) (he : e (tendstoAtTop n hn) = 0) (m : ℕ) (c : K) :
    pNeTotalDegree K n hn (monomial (e + Finsupp.single (tendstoAtTop n hn) m) c) = monomial e c := by
  have h1 : pNeTotalDegree K n hn (X (tendstoAtTop (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by simp [pNeTotalDegree]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one]
  unfold pNeTotalDegree
  rw [aeval_monomial, monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v hvAux => ?_
  have hv' : v ≠ tendstoAtTop n hn := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hvAux) he
  simp [hv']
theorem supportMonomEqG {G : psIdl K (fun _ : ArithCarrier ι φ s => n)} (hG : G ∈ submodAux_111 p K n k τ N) :
    BinFm p K n k hn τ N (pNeTotalDegree K n hn G) = G := by
  classical
  have hw : ∀ b ∈ G.support, dep3 p n k τ b = N := fun b hb => by
    unfold submodAux_111 at hG
    exact ((mem_restrictSupport_iff K).mp hG) (Finset.mem_coe.mpr hb)
  conv_lhs => rw [as_sum G]
  conv_rhs => rw [as_sum G]
  rw [map_sum, sumEq_147]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hwb := depEq_64 p n k τ (b.erase (tendstoAtTop n hn)) (Finsupp.single (tendstoAtTop n hn) (b (tendstoAtTop n hn)))
  rw [Finsupp.erase_add_single, depAux_84, hw b hb] at hwb
  rw [show monomial b (G.coeff b) =
      monomial (b.erase (tendstoAtTop n hn) + Finsupp.single (tendstoAtTop n hn) (b (tendstoAtTop n hn))) (G.coeff b) by
    rw [Finsupp.erase_add_single]]
  rw [monomialEq_19 K n hn _ Finsupp.erase_same, monomialEq_3,
    show N - dep3 p n k τ (b.erase (tendstoAtTop n hn)) = b (tendstoAtTop n hn) by omega]
end
theorem exa : PrimeSubmodCond := by
  intro ι φ _ _ n s k hn τ p _ K _ N N' F G
  refine ⟨fun hF hG => ?_, ?_, ?_, fun c => ?_, fun hF => ?_, fun d hF => ?_, fun d hF => ?_, fun E => ?_,
    fun hG => ?_⟩
  · exact supportMonomEq_4 p K n k hn τ N N' hF hG
  · exact supportMonom_21 p K n k hn τ N'
  · exact supportMonomEq_2 p K n k hn τ N F G
  · exact supportMonomEq_10 p K n k hn τ N c F
  · exact subfieldMembership_2 p K n k hn τ N hF
  · exact supportMonomMemSubmodDep p K n k hn τ N d hF
  · exact supportMonomSubmodDep p K n k hn τ N d hF
  · exact submodDepIffSubmod p K n k hn τ F E
  · exact supportMonomEqG p K n k hn τ N hG
end Arithmetic.E.ConstStmt
end
end
/- P.M56543 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial ConstTuple ConstTuple.ContainsSpecialLinearNumField
section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}
private theorem pMemDep_4 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : psIdl K dep} (h₁ : P ∈ smDep p dep K ω₁ a) (h₂ : P ∈ smDep p dep K ω₂ b) :
    P ∈ smDep p dep K ω (x * a + y * b) := depIffSupp.2 fun m hm => by
  have e : ∀ m : ProjH dep, idlEqP p (fun l => x * ω₁ l + y * ω₂ l) m = x * idlEqP p ω₁ m + y * idlEqP p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [idlEqP]
    | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
    | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (suppLeSumLe h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (depIffSupp.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (depIffSupp.1 h₂ m hm) hy
private theorem depMembership_15 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) : (1 : psIdl K dep) ∈ smDep p dep K ω x := by
  refine depBound_3 hx ?_
  simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees
private theorem powBoundAux_390 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    arithmeticAux_15 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ arithmeticAux_29 n k := by
  have h1 : ⌈(mvPolySupport n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [mvPolySupport]
    push_cast
    ring)
  have scale : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := scale 4 (by norm_num)
  have h3 := scale 3 (by norm_num)
  have h4 := scale 1 (by norm_num)
  have e : arithmeticAux_29 n k = 12 * ((n + 1) * k ^ 5) := by rw [arithmeticAux_29, mvPolySupport]; ring
  have e3A : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [arithmeticAux_15, e, e3A]
  omega
theorem powNeZeroCastNeZero_2 : ArithCond_330 := by
  intro hH hΦ hR hP h1 hB hN ι κ φ _ _ _ n s k hn _ _ c3A ofNatH _ AevalEqSubmodSystem J z ρ u g τ γ hJA hyp p _
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨hFlag, cardAux_147, oneLeOneLeOneLe2⟩ := hN ι κ φ n s k c3A hn ofNatH AevalEqSubmodSystem J z ρ u g τ γ hJA hyp
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(hFlag l).1, (hyp.1 l).2⟩
  have law := hH ι φ n s k hn τ p (ResGeo.PFC p)
  have phi := hΦ ι φ n s k hn τ p (ResGeo.PFC p)
  have rel := hR ι κ φ n s k hn ofNatH τ ρ u p hτ fun i => (hyp.2.1 i).1.1
  have mvPIffVal := hP ι κ φ n s k hn ofNatH τ ρ u g p hτ
  have one := h1 ι κ φ n s k hn τ ρ u p
  have finsuppSingle6 := fun i => (hB ι κ φ n s k hn hk τ ρ u p i).2
  have hSmNe2 : 4 * (arithmeticAux_29 n k : ℝ) + 2 * k ≤ trEqMul k := by exact_mod_cast oneLeOneLeOneLe2
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have subalgebraAux_4 : (0 : ℝ) ≤ arithmeticAux_29 n k := Nat.cast_nonneg _
  generalize aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ = Φ at phi rel mvPIffVal ⊢
  have mul : ∀ {a b : ℕ} {F G : psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n}, F ∈ smDep p _ _ (inlInr_3 n k τ) a →
      G ∈ smDep p _ _ (inlInr_3 n k τ) b → supportMonom_2 p _ n k hn τ (a + b) (F * G) = supportMonom_2 p _ n k hn τ a F * supportMonom_2 p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [supportMonom_2, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF) (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => n}, F ∈ smDep p _ _ 1 d →
      supportMonom_2 p _ n k hn τ a F ∈ smDep p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ smDep p (fun _ : ι => n) (ResGeo.PFC p) 1 k,
      Φ A ∈ smDep p _ _ (inlInr_3 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ smDep p _ _ 1 (n * k) := fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (pMemDep_4 (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (hFlag l).2.2) hA hA)
    refine ⟨depBound_3 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P hSumMemRange
  obtain ⟨-, -, d1, d2, d3⟩ := cardAux_147 i hi
  have hDistGtInl : (n : ℝ) * k + arithmeticAux_15 n k γ i ≤ arithmeticAux_29 n k := by exact_mod_cast d2
  have wt : Φ P ∈ smDep p _ _ (inlInr_3 n k τ) (arithmeticAux_15 n k γ i) := by
    refine depBound_3 ?_ ((phi P).2.2.1 _ _ hSumMemRange.1.1 (pMemDep_4 (Nat.cast_nonneg (mvPolySupport n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (hFlag l).2.1) hSumMemRange.1.2 hSumMemRange.1.1)).1
    linarith
  have derivationSubmod := depBound_3 hDistGtInl (dg (arithmeticAux_15 n k γ i) (cof P hSumMemRange.1.1).2)
  refine ⟨wt, ?_⟩
  rw [nullEq]
  refine Submodule.mem_sup_right ⟨⟨depBound_3 (by linarith) derivationSubmod, ?_⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : supportMonom_2 p _ n k hn τ (arithmeticAux_15 n k γ i) (Φ P) ∈ smDep p _ _ (inlInr_3 n k τ) (arithmeticAux_15 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * arithmeticAux_15 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ subgroupAux_14 n k := by unfold subgroupAux_14 mvPolySupport_3; positivity
    refine depBound_3 (by linarith) (pMemDep_4 (y := ∑ l, |inlSubgroup (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |inlSubgroup (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [inlSubgroup, inlInr_3, algebraicIndependent_2]; ring)
    · exact le_of_eq (by simp only [inlSubgroup, inlInr_3, algebraicIndependent_2]; ring)
    · simpa only [inlInr_3, algebraicIndependent_2, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {subfieldAux_30 (s := s) p n g i f} ⊔
    sm15 p (ResGeo.PFC p) n (trEqMul k) (subfieldAux_16 (s := s) p n k τ ρ u) ⊔ null p (ResGeo.PFC p) n (trEqMul k)
      (subfieldAux_16 (s := s) p n k τ ρ u) (inlSubgroup (s := s) n k τ u) (inrAevalIff_2 k γ) (subfieldAux_30 (s := s) p n g) i := ⟨_, rfl⟩
  have s1 : Submodule.span _ {subfieldAux_30 (s := s) p n g i f} ⊔
    sm15 p (ResGeo.PFC p) n (trEqMul k) (subfieldAux_16 (s := s) p n k τ ρ u) ≤ S := hS ▸ le_sup_left
  have s2 : null p (ResGeo.PFC p) n (trEqMul k) (subfieldAux_16 (s := s) p n k τ ρ u) (inlSubgroup (s := s) n k τ u) (inrAevalIff_2 k γ)
    (subfieldAux_30 (s := s) p n g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ supportMonom_2 p _ n k hn τ (arithmeticAux_29 n k) (Φ X) ∈ S * smDep p _ _ 1 (2 * (arithmeticAux_29 n k : ℝ)) :=
    ⟨(S * smDep p _ _ 1 (2 * (arithmeticAux_29 n k : ℝ))).comap (({
      toFun := supportMonom_2 p _ n k hn τ (arithmeticAux_29 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResGeo.PFC p] _) ∘ₗ Φ.toLinearMap), fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, matrixValSubring, -⟩ := (hyp.2.2 i hi).1 f
  have toLexE : ∀ j ≤ i, null p _ n k (subfieldAux_49 p n ρ) τ γ (subfieldAux_33 p n u g) j * smDep p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j ihjImpl =>
      rw [nullEq, Submodule.sup_mul]
      refine sup_le (ihjImpl (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (hZImpl _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have logBd := powBoundAux_390 (n := n) hk (cardAux_147 j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, arithmeticAux_29 n k = arithmeticAux_15 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * arithmeticAux_29 n k := by exact_mod_cast (show n * k + b ≤ 2 * arithmeticAux_29 n k by omega)
      have e := mul w (depBound_3 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (nullBound p _ n _ _ _ _ _ hj hw)) (depBound_3 hb' (dg b (cof A hA).2))
  have facBd : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hSumMemRange.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (toLexE i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZImpl _).2 (mul_le_mul' s1 le_rfl (mvPIffVal i hi f du matrixValSubring A hA).2))
    · exact (hZImpl _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, arithmeticAux_29 n k = arithmeticAux_15 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ arithmeticAux_29 n k := Nat.cast_le.2 (by omega)
  have hCastLeEq_2 : (g i f : ℝ) ≤ k := Nat.cast_le.2 matrixValSubring
  have e := mul wt (depMembership_15 (Nat.cast_nonneg a))
  have e1 : supportMonom_2 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n k hn τ a 1 = inrInl_9 p _ n hn ^ a := by
    rw [inrInl_9, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [hZImpl, e] at facBd
  obtain ⟨α, β, γ', hα, hβ, hγ, honeA⟩ := one ⟨i, hi⟩ f a (g i f)
  have toFunFinsupp : subfieldAux_30 (ι := ι) (s := s) p n g i f = grpOver p _ _ (X (inrA ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [subfieldAux_30, inrAevalIff, dif_pos hi, map_X]
  rw [← toFunFinsupp] at honeA
  have hb := finsuppSingle6 (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize supportMonom_2 p (ResGeo.PFC p) n k hn τ (arithmeticAux_15 n k γ i) (Φ P) = T at facBd derivationSubmod ⊢
  rw [← mul_one T, honeA, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul facBd hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (depBound_13.trans (depBound_3 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (depBound_3 (by linarith) (mulDep derivationSubmod hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb)) (depBound_3 (by linarith) (mulDep derivationSubmod hγ))
end Arithmetic.E.ConstStmt
end
end
/- P.M16122 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
theorem valueNonneg_329 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hJA : 0 < J)
    (h : ConstTuple.EvalPairwise s k Q J z ρ u g τ γ) (l : ι) : 0 ≤ τ l ∧ τ l ≤ 1 / 4 := by
  obtain ⟨h1, h2⟩ := h.1 l
  have h0 : 0 ≤ intHt (z l) := Real.log_nonneg (le_max_left _ _)
  exact ⟨by nlinarith, h2⟩
theorem powNonneg_17 {s k Q : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (hJA : 0 < J)
    (hφ : Fintype.card φ ≤ k) (h : ConstTuple.EvalPairwise s k Q J z ρ u g τ γ) {j : ℕ} (hj : j < s) :
    0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4 := by
  obtain ⟨hf, -, hValueNonneg_24, hγ⟩ := h.2.2 j hj
  refine ⟨hValueNonneg_24, ?_⟩
  have htermA : ∀ f, (g j f : ℝ) * (intHt (eval z (u j f)) / J) ≤ (k : ℝ) * (1 / 4) := by
    intro f
    obtain ⟨-, hg, -, hl⟩ := hf f
    have h0 : 0 ≤ intHt (eval z (u j f)) := Real.log_nonneg (le_max_left _ _)
    have hx : intHt (eval z (u j f)) / J ≤ 1 / 4 := by
      rw [div_le_iff₀ hJA]
      linarith
    exact mul_le_mul (by exact_mod_cast hg) hx (div_nonneg h0 hJA.le) (Nat.cast_nonneg k)
  have hsum : ∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / J) ≤
      (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
    calc _ ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) := Finset.sum_le_sum fun f _ => htermA f
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hφ) (by positivity)
  have hk1Aux : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  nlinarith
end
theorem powEq_204 (n k : ℕ) : (mvPolySupport n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  unfold mvPolySupport
  push_cast
  ring
theorem mulLePow_45 {n k : ℕ} {x : ℝ} (hx : x ≤ (k : ℝ) ^ 2 / 4) :
    ⌈(mvPolySupport n k : ℝ) * x⌉₊ ≤ (n + 1) * k ^ 4 := by
  apply Nat.ceil_le.2
  rw [powEq_204]
  push_cast
  have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hx hpos]
theorem powBoundAux_432 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : arithmeticAux_15 n k γ i ≤ 3 * k ^ 5 := by
  have hc := mulLePow_45 (n := n) hγ
  have a1 : (n + 1) * k ^ 4 ≤ 2 * k ^ 5 := by
    calc (n + 1) * k ^ 4 ≤ (2 * k) * k ^ 4 := Nat.mul_le_mul (by omega) le_rfl
      _ = 2 * k ^ 5 := by ring
  have a2 : n * k ≤ k ^ 5 := by
    calc n * k ≤ k * k := Nat.mul_le_mul hn le_rfl
      _ = k ^ 2 := by ring
      _ ≤ k ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold arithmeticAux_15
  linarith
theorem mulBoundAux_116 {n k : ℕ} {γ : ℕ → ℝ} {i : ℕ} (hk : 1 ≤ k) (hn : n ≤ k) (hValueNonneg_24 : 0 ≤ γ i)
    (hγ : γ i ≤ (k : ℝ) ^ 2 / 4) : subgroupAux_14 n k * (arithmeticAux_15 n k γ i : ℝ) ≤ inrAevalIff_2 k γ i := by
  have hK : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK0 : (k : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hR0Aux : (0 : ℝ) < (mvPolySupport n k : ℝ) := by rw [powEq_204]; positivity
  have hr0 : (0 : ℝ) ≤ (mvPolySupport n k : ℝ) * γ i := mul_nonneg hR0Aux.le hValueNonneg_24
  have hD1 : (arithmeticAux_15 n k γ i : ℝ) ≤ (mvPolySupport n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ) := by
    unfold arithmeticAux_15
    push_cast
    have := Nat.ceil_lt_add_one hr0
    nlinarith
  have hD2Aux : (arithmeticAux_15 n k γ i : ℝ) ≤ 3 * (k : ℝ) ^ 5 := by
    exact_mod_cast powBoundAux_432 hk hn hγ
  have hA : 1 / (mvPolySupport n k : ℝ) * (arithmeticAux_15 n k γ i : ℝ) ≤ γ i + 1 / (4 * (k : ℝ)) := by
    calc 1 / (mvPolySupport n k : ℝ) * (arithmeticAux_15 n k γ i : ℝ)
        ≤ 1 / (mvPolySupport n k : ℝ) * ((mvPolySupport n k : ℝ) * γ i + ((n : ℝ) + 1) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hD1 (by positivity)
      _ = γ i + 1 / (4 * (k : ℝ)) := by
          rw [powEq_204]
          field_simp
  have hB : mvPolySupport_3 k * (arithmeticAux_15 n k γ i : ℝ) ≤ 1 / (4 * (k : ℝ)) := by
    have hη : (0 : ℝ) ≤ mvPolySupport_3 k := by unfold mvPolySupport_3; positivity
    calc mvPolySupport_3 k * (arithmeticAux_15 n k γ i : ℝ) ≤ mvPolySupport_3 k * (3 * (k : ℝ) ^ 5) := mul_le_mul_of_nonneg_left hD2Aux hη
      _ = 3 / 40 * (1 / (k : ℝ)) := by
          unfold mvPolySupport_3
          field_simp
      _ ≤ 1 / 4 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 1 / (4 * (k : ℝ)) := by ring
  have key : (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * (arithmeticAux_15 n k γ i : ℝ) ≤ γ i + 1 / (2 * (k : ℝ)) := by
    have h2 : 1 / (2 * (k : ℝ)) = 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) := by ring
    rw [add_mul, h2]
    linarith
  have hS : (0 : ℝ) < (mvPolySupport_2 k : ℝ) := by unfold mvPolySupport_2; push_cast; positivity
  unfold subgroupAux_14 inrAevalIff_2
  rw [← sub_nonneg]
  have e : (γ i + 1 / (2 * (k : ℝ))) / (mvPolySupport_2 k : ℝ) - (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) / (mvPolySupport_2 k : ℝ) * (arithmeticAux_15 n k γ i : ℝ) =
      (γ i + 1 / (2 * (k : ℝ)) - (1 / (mvPolySupport n k : ℝ) + mvPolySupport_3 k) * (arithmeticAux_15 n k γ i : ℝ)) / (mvPolySupport_2 k : ℝ) := by ring
  rw [e]
  exact div_nonneg (by linarith) hS.le
theorem valueNonnegMulNonneg : CardMvPolyCond_19 := by
  intro ι κ φ _ _ _ n s k hφ hn hnk AevalEqSubmodSystem J z ρ u g τ γ hJA h
  have hk : 1 ≤ k := by omega
  have hk0Aux : 0 < k := by omega
  refine ⟨fun l => ?_, fun i hi => ?_, ?_⟩
  · obtain ⟨h0, h4⟩ := valueNonneg_329 hJA h l
    have hr0 : (0 : ℝ) ≤ (mvPolySupport n k : ℝ) * τ l := mul_nonneg (Nat.cast_nonneg _) h0
    refine ⟨h0, (Nat.ceil_lt_add_one hr0).le, ?_⟩
    unfold zilberHeights
    apply Nat.ceil_le.2
    rw [powEq_204]
    push_cast
    have hpos : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hpos]
  · obtain ⟨hValueNonneg_24, hγ⟩ := powNonneg_17 hJA hφ h hi
    refine ⟨hValueNonneg_24, hγ, ?_, ?_, mulBoundAux_116 hk hnk hValueNonneg_24 hγ⟩
    · unfold arithmeticAux_15
      push_cast
      linarith [Nat.le_ceil ((mvPolySupport n k : ℝ) * γ i)]
    · have hc := mulLePow_45 (n := n) hγ
      have a1 : (n + 1) * k ^ 4 ≤ (n + 1) * k ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right hk0Aux (by norm_num))
      have a2 : n * k ≤ (n + 1) * k ^ 5 := by
        apply Nat.mul_le_mul (by omega)
        calc k = k ^ 1 := (pow_one k).symm
          _ ≤ k ^ 5 := Nat.pow_le_pow_right hk0Aux (by norm_num)
      have e : arithmeticAux_29 n k = 12 * ((n + 1) * k ^ 5) := by unfold arithmeticAux_29 mvPolySupport; ring
      rw [e]
      unfold arithmeticAux_15
      linarith
  · have b1A : (n + 1) * k ^ 5 ≤ 2 * k ^ 6 := by
      calc (n + 1) * k ^ 5 ≤ (2 * k) * k ^ 5 := Nat.mul_le_mul (by omega) le_rfl
        _ = 2 * k ^ 6 := by ring
    have b2A : k ^ 6 ≤ k ^ 8 := Nat.pow_le_pow_right hk0Aux (by norm_num)
    have b3A : k ≤ k ^ 8 := by
      calc k = k ^ 1 := (pow_one k).symm
        _ ≤ k ^ 8 := Nat.pow_le_pow_right hk0Aux (by norm_num)
    have e : arithmeticAux_29 n k = 12 * ((n + 1) * k ^ 5) := by unfold arithmeticAux_29 mvPolySupport; ring
    rw [e]
    unfold trEqMul
    linarith
end Arithmetic.E.ConstStmt
end
end
/- P.M55848 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial ConstTuple ConstTuple.DivLeDivOfNonnegLeftHQTheory
theorem mulLeJ {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (hJA : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith
theorem hJAux : CardMvPoCond := by
  intro mulNegOfNegOfPos h11Aux ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J pl w g τ γ M q y e ρ x hJA hτ hw hMBd hyeImpl hρ hQQ_2 hA
  have hk : 1 ≤ k := by omega
  obtain ⟨hHQQ_5, he2Impl, hOneDivEq, hL⟩ := valEqZero23 h11Aux (d := Fintype.card ι) (n := n) hk dvdRflAlg c1 ofNat2
  have hIdealEqPosOfNeZero : (0:ℝ) < constantSizeC k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ J := by exact_mod_cast hJA
  have hAevalGtElim : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have hRLeJ : (constantSizeC k : ℝ) ≤ J := by nlinarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  have hJ0Aux : (0:ℝ) ≤ J := hIdealEqBy.le
  have he1 : 1 / (constantSizeC k : ℝ) ≤ eCImpl k / k := by
    have : 1 / (constantSizeC k : ℝ) ≤ 2 / (constantSizeC k : ℝ) := by gcongr; norm_num
    linarith
  have hAddEqLeRfl : ((Q:ℝ) + 1) * (constantSizeC k : ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * constantSizeC k : ℕ) : ℝ) := by nlinarith
  have hQPos : 0 < (Q + 1) * constantSizeC k := Nat.mul_pos (Nat.succ_pos Q) (oneLeConstantSizeC k)
  have inl57 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have htMImpl : ∀ m, 1 / (constantSizeC k : ℝ) ≤ (maxSubgroup x m : ℝ) := fun m => by linarith [(hA2 m).1, inl57 m]
  have htT : ∀ l, 1 / (constantSizeC k : ℝ) ≤ (Arithmetic.ConstTuple.subgroupAux_14 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (constantSizeC k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one hIdealEqPosOfNeZero]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact htMImpl m
    · exact h1
    · exact h1
    · exact htMImpl m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (trEnd ι n s k + 1)) m, ((gp m : ℕ)) ≤ gBA (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have htLeRk : ∀ l, (Q:ℝ) * (intHt (y l) - e l * Real.log q) ≤ J := fun l =>
    mulLeJ hAevalGtElim hQQ' hJ0Aux (hyeImpl l).2
  have hz0Aux : ∀ l : sgA ι κ φ s, ((0:ℕ):ℝ) * Real.log q ≤ ((Arithmetic.ConstTuple.subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (constantSizeC k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) hJ0Aux
  have hs0 : ∀ a : ℤ, (Q:ℝ) * intHt a ≤ J → (Q:ℝ) * (intHt a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have hplAux : ∀ (j : Fin s) (f : φ), (e (pl j f) : ℝ) * Real.log q ≤ J / 4 := fun j f => by
    have h1 := (hyeImpl (pl j f)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j f)).2 hJ0Aux
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext l; rfl
  · intro v l
    change ((elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((Arithmetic.ConstTuple.subgroupAux_14 (κ := κ) x l : ℝ) - 1 / (constantSizeC k : ℝ)) * J ∧
      (Q : ℝ) * (intHt (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v l) -
        ((elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · refine ⟨arrEq NNReal.coe_one hJ0Aux (hplAux j f) hHQQ_5, ?_⟩
      have h := htLeRk (pl j f)
      rw [hQQ_2 j j.2 f] at h
      exact h
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          if_pos hji
        have htRank : elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := if_pos hji
        rw [hvAux, htRank]; exact ⟨hasDerivAtGtAeval hJ0Aux (hyeImpl m).1 (hA2 m).1 he1, htLeRk m⟩
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          if_neg hji
        have htRank : elimTraceEnd_5 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [hvAux, htRank]; exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
    · exact ⟨hz0Aux _, hs0 _ (valuationBound_18 hAevalGtElim (mulNegOfNegOfPos ι k _ (gBA (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        hQPos (hgp gp) (hρ c)) hAddEqLeRfl hHQQ_5 hL hOneDivEq hJ')⟩
    · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inl (j, f)))) =
          ((gp (pl j f) : ℕ) : ℤ) := by
        show eval (fun m => ((gp m : ℕ) : ℤ)) (X (pl j f) : MvPolynomial ι ℤ) = _
        rw [MvPolynomial.eval_X]
      rw [hvAux]
      exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp _)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
    · by_cases hji : j ≤ i
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : ℤ) := if_pos hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (intermediateFieldBound hAevalGtElim (logBound_44 k (hgp gp m)) hL hOneDivEq hIdealEqPosOfNeZero hJ')⟩
      · have hvAux : elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := if_neg hji
        rw [hvAux]; exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
    · exact ⟨hz0Aux _, hs0 _ (submodAux_50 hJ0Aux)⟩
  · intro v hvAux
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (hvAux i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change subgroupAux_25 κ x i l = Arithmetic.ConstTuple.subgroupAux_14 (κ := κ) x l ∨
      (subgroupAux_25 κ x i l = 0 ∧ elimTraceEnd_4 (s := s) (k := k) n y w ρ pl (.inr (.inl i)) l = 0)
    unfold subgroupAux_25
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · exact absurd (by simp [subgroupAux_10]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [subgroupAux_10, h])
        exact if_neg hji
      · exact absurd (by simp [subgroupAux_10]) hl
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, ?_⟩
    · intro pf hpf
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hpf
      obtain ⟨-, hw0, hWMemM, hwJ⟩ := (hw i i.2).1 f
      change 0 < w i f ∧ ¬ (q : ℤ) ∣ w i f ∧ 2 * intHt (w i f) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (constantSizeC k : ℝ)) * J
      exact ⟨hw0, fun hq => hMBd (hq.trans hWMemM), mulBoundAux_16 NNReal.coe_one hJ0Aux hwJ hHQQ_5⟩
    · refine List.pairwise_map.2 ?_
      exact List.Pairwise.imp (fun hab => (hw i i.2).2 hab) (List.Nodup.filter _ (Finset.nodup_toList _))
end Arithmetic.E.ConstStmt
end
end
/- P.M03555 -/
section
noncomputable section
namespace Arithmetic.E.ConstStmt
open MvPolynomial
section
variable (p : ℕ) [Fact p.Prime]
def arithmeticAux_79 (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0
theorem isWeightedHomog_11 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ) (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add, Nat.sub_add_cancel hi]
theorem isWeightedHomogMemRange {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i)) (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact isWeightedHomog_11 p w (f i) e i n hi' (hf i hi')
theorem isWeightedHomogEqPow (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithmeticAux_79 p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := isWeightedHomogMemRange p (arithmeticAux_79 p b) (fun i => X (c, i)) (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (arithmeticAux_79 p b) (c, i) using 1
      simp only [arithmeticAux_79]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]
theorem isWeightedHomogWittVector (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (arithmeticAux_79 p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hprop : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n)) (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at hprop
  have hA := isWeightedHomogEqPow p b 0 n
  have hB := isWeightedHomogEqPow p b 1 n
  have hAB : IsWeightedHomogeneous (arithmeticAux_79 p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n)) (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (arithmeticAux_79 p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := isWeightedHomog_11 p (arithmeticAux_79 p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (arithmeticAux_79 p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n) (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← hprop]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm
end
theorem hsuppWittVector_2 : PrimeWittVectorCond_7 := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have hvAux : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars_iff_mem_support x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j hvAux
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := isWeightedHomogWittVector p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • arithmeticAux_79 p b x) (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [arithmeticAux_79, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega
end Arithmetic.E.ConstStmt
end
end
/- P.M41495 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
namespace IsWeightedHomogOneWeightedTheory
section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)
def inlInr_46 (v : inrE (fun _ : ArithCarrier ι φ s => n)) : ℤ := ((inlInr_14 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)
def dep18 : WVD.MulSubgroups (psIdl K (fun _ : ArithCarrier ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (inlInr_46 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : psIdl K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb
theorem finsuppEqDep_3 (a : ProjH (fun _ : ArithCarrier ι φ s => n)) :
    Finsupp.weight (inlInr_46 p n k τ) a = (dep3 p n k τ a : ℤ) := by
  rw [dep3, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [inlInr_46]
theorem fMemSubmod {F : psIdl K (fun _ : ArithCarrier ι φ s => n)} {N : ℕ}
    (h : F ∈ (dep18 p K n k τ).F N) : F ∈ submodAux_111 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [submodAux_111, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsuppEqDep_3] at h'
  exact_mod_cast h'
theorem depAevalEq (l : ArithCarrier ι φ s) (m : ℕ) :
    WVD.AnalyticAtH (dep18 p K n k τ) (inlInr_14 n k τ l) m (aevalId p (fun _ : ArithCarrier ι φ s => n) K l) := by
  intro j _
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (inlInr_46 p n k τ) (⟨(l, j), h⟩ : inrE (fun _ : ArithCarrier ι φ s => n)) using 1
    simp [inlInr_46]
  · exact zero_mem _
theorem finsuppWeight_9 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (zilberHeights n k τ) a ≤ E) :
    Finsupp.weight (inlInr_14 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (evalIff5 : ArithCarrier ι φ s) (E - Finsupp.weight (zilberHeights n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • zilberHeights n k τ l) + (E - Finsupp.weight (zilberHeights n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega
theorem supportEqFinsupp_2 (S : ArithCarrier ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (inlInr_14 n k τ v : ℤ) = (Finsupp.weight (inlInr_14 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end
section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ}
theorem wittVec34 (c : ℤ) : WVD.AnalyticAtH Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact WVD.AnalyticAtH.aevalIff
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add WVD.AnalyticAtH.ackMem)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WVD.AnalyticAtH.ackMem.exAlgClos
theorem finsuppGtPow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WVD.AnalyticAtH Φ (γ v) m (f v)) :
    WVD.AnalyticAtH Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WVD.AnalyticAtH.ackMem
  | insert v t hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end
end IsWeightedHomogOneWeightedTheory
open IsWeightedHomogOneWeightedTheory in
theorem keyDep : MvPolyPrimeCond_8 := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply fMemSubmod
  have key : WVD.AnalyticAtH (dep18 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n k τ)
      (supportSup (zilberHeights n k τ) (ρ i) : ℤ) j (subfieldAux_16 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [subfieldAux_16, mvPolyAux_53, hom]
    rw [map_sum]
    refine WVD.AnalyticAtH.mprA fun a ha => ?_
    have hwt : Finsupp.weight (zilberHeights n k τ) a ≤ supportSup (zilberHeights n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (zilberHeights n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (wittVec34 _ |>.mul (finsuppGtPow _ _ _ (fun v => (inlInr_14 n k τ v : ℤ))
      fun v _ => depAevalEq p _ n k τ v j)).ofeqA ?_
    rw [zero_add, supportEqFinsupp_2, finsuppWeight_9 (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h
end Arithmetic.E.ConstStmt
end
end
/- P.M62697 -/
section
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial WVD
section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)
def depAevalIff (N : ℤ) : Set (ProjH (fun _ : ArithCarrier ι φ s => n)) :=
  {a | (dep3 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧ 0 < v.1.2}
def restrictSupportToAddSubgroup : WVD.MulSubgroups (psIdl K (fun _ : ArithCarrier ι φ s => n)) where
  F N := (restrictSupport K (depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [dep3], fun v hvAux => absurd rfl hvAux⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := suppEqAdd hc
    obtain ⟨hd1Aux, hd2Impl⟩ := ha hd
    obtain ⟨he1, he2Impl⟩ := hb he
    refine ⟨?_, fun v hvAux => ?_⟩
    · have : dep3 p n k τ (d + e) = dep3 p n k τ d + dep3 p n k τ e := by
        unfold dep3; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add hd1Aux he1
    · rw [Finsupp.add_apply] at hvAux
      by_cases h : d v = 0
      · exact he2Impl v (by rw [h, zero_add] at hvAux; exact hvAux)
      · exact hd2Impl v h
variable {p K n k τ}
theorem supportIff_6 {N : ℤ} {x : psIdl K (fun _ : ArithCarrier ι φ s => n)} :
    x ∈ (restrictSupportToAddSubgroup p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ depAevalIff (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩
theorem monotoneAux_49 : Monotone (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [supportIff_6] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩
theorem wittVectorMapIntCast (m : ℕ) (c : ℤ) :
    AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) := by
  have e : (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) = coeffEqSupp p ℤ _ (c : WittVector p ℤ) := by
    rw [WVD.coeffEqSupp, map_intCast]
  classical
  rw [e]
  refine AnalyticAtH.coeffEqSupp (fun d => ?_) _
  rw [supportIff_6]
  intro a ha
  have hC : algebraMap ℤ (psIdl K (fun _ : ArithCarrier ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* psIdl K (fun _ : ArithCarrier ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [dep3], fun v hvAux => absurd rfl hvAux⟩
theorem wittVectorWittVector_3 (m : ℕ) : AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (wittVector_26 p K n) := by
  classical
  intro j _
  rw [wittVector_26, WittVector.coeff_mk]
  split_ifs with h
  · rw [supportIff_6]
    intro a ha
    have ha' : Finsupp.single (⟨(evalIff5, j), h.2⟩ : inrE (fun _ : ArithCarrier ι φ s => n)) 1 = a := by
      by_contra hNeA
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg hNeA])
    subst ha'
    refine ⟨?_, fun v hvAux => ?_⟩
    · unfold dep3
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [inlInr_14, evalIff5]
    · erw [Finsupp.single_apply] at hvAux
      split_ifs at hvAux with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl hvAux
  · exact zero_mem _
theorem wittVectorUnfold_2 (m kkA : ℕ) :
    AnalyticAtH (restrictSupportToAddSubgroup (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (wittVector_5 p K n kkA) := by
  unfold wittVector_5
  refine AnalyticAtH.mprA fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have hpowA := ((wittVectorWittVector_3 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    monotoneAux_49 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((wittVectorMapIntCast m _).mul hpowA).ofeqA (zero_add _)
end
theorem leRflSupportIff : PrimeWittVectorCond_5 := by
  intro ι φ _ _ n s k τ p _ K _ kkA j hj
  have h := wittVectorUnfold_2 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) j kkA j le_rfl
  rw [supportIff_6] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold submodAux_141
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show dep3 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2
end Arithmetic.E.ConstStmt
end
end
/- P.M06211 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
theorem mvPolyAux_464 (hS : CardCond_43) (hP : CardMvPolyCond_3) (hVa : CardMvPolyCond_17) (hVbAux : CardMvPolyCond_16) (hK : CardMvPolyCond_4) (naturalAux_48 : ℕ → ℕ)
    (hQ : CardComputableCond naturalAux_48) : CardCond_5 (constantH naturalAux_48) := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J z ρ u g τ γ M hJA hz hρ hu hM hMJ
  obtain ⟨hι', hκ', hφ', hn', hs', hkkImpl, hk1Aux⟩ := hS ι κ φ n s k hι hκ hφ hn hnk hs
  have hH : ConstTuple.EvalPairwise s k (constantH naturalAux_48 k) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hA : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQc : naturalAux_48 (trEqMul k) + 1 ≤ constantH naturalAux_48 k := by
    unfold constantH trEqMul
    calc naturalAux_48 (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (naturalAux_48 (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA
      _ ≤ (10 ^ 4 * k ^ 8 * (naturalAux_48 (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hJ' : (((10 ^ 4 * k ^ 8 * (naturalAux_48 (trEqMul k) + 1)) ^ 2 : ℕ) : ℝ) ≤ J := hJA
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hQc) hJA
  have hJ0Aux : ((naturalAux_48 (trEqMul k) : ℕ) : ℝ) ≤ mvPolySupport_2 k * J := by
    have h1 : ((naturalAux_48 (trEqMul k) : ℕ) : ℝ) ≤ (constantH naturalAux_48 k : ℝ) := by exact_mod_cast (Nat.le_succ _).trans hQc
    have h2 : (1 : ℝ) ≤ mvPolySupport_2 k := by exact_mod_cast (show 1 ≤ mvPolySupport_2 k by unfold mvPolySupport_2; omega)
    exact h1.trans (hJA.trans (le_mul_of_one_le_left hIdealEqBy.le h2))
  obtain ⟨hτ', hplAux, hM0Aux, lam80⟩ := hP ι κ φ n s k hι hκ hφ hn hnk hs (constantH naturalAux_48 k) J z ρ u g τ γ M hIdealEqBy hH hM hMJ
  obtain ⟨q, hq, hMBd, hq2Aux, hallAux⟩ := hQ (ArithCarrier ι φ s) (ArithCarrier_3 κ φ s) φ n s (trEqMul k) hι' hκ' hφ' hn hn' hs'
    (mvPolySupport_2 k * J) (inrAevalIff s) (fun j f => eval z (u j f)) g (inlSubgroup n k τ u) (inrAevalIff_2 k γ) (M' s z u M) hJ0Aux hτ' hplAux hM0Aux lam80
  obtain ⟨hrel, hConstantHHJ⟩ := hVbAux ι κ φ n s k hι hκ hφ hn hnk hs (constantH naturalAux_48 k) (naturalAux_48 (trEqMul k)) J z ρ u g τ γ q hJ' hQc hH hq hq2Aux
  obtain ⟨p, hp, hHkillMvPoly, hkp, hkill⟩ := hallAux (y' n k q J z u) (e' n k q J τ z u) (mvPolyAux_53 n k τ ρ u)
    (hVa ι κ φ n s k hι hκ hφ hn hnk hs (constantH naturalAux_48 k) (naturalAux_48 (trEqMul k)) J z ρ u g τ γ q hJ' hQc hH hq hq2Aux) hrel hConstantHHJ
  refine ⟨p, hp, fun hd => hHkillMvPoly (Dvd.dvd.mul_left (by unfold M'; exact Dvd.dvd.mul_right hd _) _), lt_trans hkkImpl hkp, ?_⟩
  exact hK ι κ φ n s k hι hκ hφ hn hnk hs (constantH naturalAux_48 k) J z ρ u g τ γ q hIdealEqBy hH p
    (fun h => hHkillMvPoly (Dvd.dvd.mul_right h _)) hkill
theorem arithmeticAux_369 (hS : CardCond_43) (hP : CardMvPolyCond_3) (hVa : CardMvPolyCond_17) (hVbAux : CardMvPolyCond_16) (hK : CardMvPolyCond_4) : Arithmetic.E.IsPoslyHomog :=
  fun naturalAux_48 hQ => mvPolyAux_464 hS hP hVa hVbAux hK naturalAux_48 hQ
theorem arithmeticAux_341 (hS : CardCond_43) (hP : CardMvPolyCond_3) (hVa : CardMvPolyCond_17) (hVbAux : CardMvPolyCond_16) (hKc : CardMvPolyCond_10) (hzeroZMOD : MvPolyPrimeCond_12) (hKs : ArithCond_329) :
    Arithmetic.E.IsPoslyHomog :=
  arithmeticAux_369 hS hP hVa hVbAux (hKs hKc hzeroZMOD)
theorem arithmeticAux_355 (hS : CardCond_43) (hP : CardMvPolyCond_3) (hVa : CardMvPolyCond_17) (hVbAux : CardMvPolyCond_16) (h1 : PrimeSubmodCond) (h2 : PrimeRestrictSupportCond)
    (h3 : MvPolyPrimeCond_11) (h4 : NumFieldGermCond) (h5 : MvPolyPrimeCond_4) (hBC : MvPolyPrimeCond_5) (hCNImpl : CardMvPolyCond_19) (hC : ArithCond_330)
    (hzeroZMOD : MvPolyPrimeCond_12) (hKs : ArithCond_329) : Arithmetic.E.IsPoslyHomog :=
  arithmeticAux_341 hS hP hVa hVbAux (hC h1 h2 h3 h4 h5 hBC hCNImpl) hzeroZMOD hKs
theorem arithmeticAux_218 (hS : CardCond_43) (hP : CardMvPolyCond_3) (hVa : CardMvPolyCond_17) (hVbAux : CardMvPolyCond_16) (h1 : PrimeSubmodCond) (h2 : PrimeRestrictSupportCond) (hB : PrimeWittVectorCond_5)
    (hW : PrimeWittVectorCond_7) (hRP : MvPolyPrimeCond_6) (nhdsAux : MvPolyPrimeCond_8) (hRT : ArithCond_230) (hBC : MvPolyPrimeCond_5) (hPdimT : LangCond_2)
    (h5 : MvPolyPrimeCond_4) (hCNImpl : CardMvPolyCond_19) (hC : ArithCond_330) (hzeroZMOD : MvPolyPrimeCond_12) (hKs : ArithCond_329) : Arithmetic.E.IsPoslyHomog :=
  arithmeticAux_341 hS hP hVa hVbAux
    (hC h1 h2 (hRT h1 h2 hB hW hRP nhdsAux) (hPdimT h1 h2 hBC) h5 hBC hCNImpl) hzeroZMOD hKs
end Arithmetic.E.ConstStmt
end
end
/- P.M68426 -/
section
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
theorem aevalEqGrpOver {σ : Type} [Fintype σ] (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (n : ℕ) (P : MvPolynomial σ ℤ) :
    ((aeval (aevalId p (fun _ : σ => n) K) P).coeff 0) ^ p ^ (n - 1) =
      grpOver p (fun _ : σ => n) K (map (Int.castRingHom K) P) := by
  classical
  haveI : CharP (psIdl K (fun _ : σ => n)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  haveI : ExpChar (psIdl K (fun _ : σ => n)) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (grpOver p (fun _ : σ => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (psIdl K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalId p (fun _ : σ => n) K)).toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun l => ?_)
    · exact RingHom.congr_fun (RingHom.ext_int (((grpOver p (fun _ : σ => n) K).toRingHom.comp
        (map (Int.castRingHom K))).comp C) (((iterateFrobenius (psIdl K (fun _ : σ => n)) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp (aeval (aevalId p (fun _ : σ => n) K)).toRingHom)).comp C)) a
    · simp only [RingHom.coe_comp, Function.comp_apply, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X, iterateFrobenius_def, grpOver]
      rfl
  have := RingHom.congr_fun h P
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    iterateFrobenius_def] at this
  exact this.symm
theorem finsuppEqOne_2 {σ : Type} (p : ℕ) [Fact p.Prime] (m : ℕ) (v : inrE (fun _ : σ => m + 1))
    (hvAux : v.1.2 = 0) : idlEqP p (1 : σ → ℝ) (Finsupp.single v (p ^ m)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Pi.one_apply, one_mul]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [natBd, hvAux, nsmul_eq_mul, Nat.cast_pow, zero_add, pow_one]
  rw [pow_succ]
  field_simp
theorem haveICharP_2 : MvPolyPrimeCond_5 := by
  intro ι κ φ _ _ _ n s k hn hk τ ρ u p _ i
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  have hEq34 := aevalEqGrpOver p (ResGeo.PFC p) n (mvPolyAux_53 (s := s) n k τ ρ u i)
  refine ⟨hEq34, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkH : 1 ≤ trEqMul k := by
    have h8Aux := Nat.one_le_pow 8 k hk
    unfold trEqMul
    omega
  let v : inrE (fun _ : ArithCarrier_3 κ φ s => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : psIdl (ResGeo.PFC p) (fun _ : ArithCarrier_3 κ φ s => m + 1)).support =
      {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdegAux := finsuppEqOne_2 (σ := ArithCarrier_3 κ φ s) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (depIffSupp3 (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdegAux.ge
  · refine (depIffSupp (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdegAux]
    exact_mod_cast hkH
  · simp only [AlgHom.toLinearMap_apply, map_pow, depEqCoeff, Nat.add_sub_cancel]
    rfl
end Arithmetic.E.ConstStmt
end
end
/- P.M03142 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.FamA
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
theorem powLeExp2 (n : ℕ) {real18 : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ real18) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * real18) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp real18 := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp real18 ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * real18) := by rw [← Real.exp_nat_mul]
theorem unfoldFam_2 : HeightTransferCond_32 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hclosedAux_4, hEx, -, -, -, -, -, -, -, -, -, primesCond_5, -, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold FamA
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := hclosedAux_4 Z z π hC _ hq
  obtain ⟨E, hE⟩ := hEx ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, primesCond_5 _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact powLeExp2 n P (S.hP P hP).2
theorem unfoldFam_3 : HeightTransferCond_38 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMulEqOne_2, hCoeffEqMulPos, -, -, -, -, transcendentalZMod, -, -, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold FamA at hF ⊢
  refine hMulEqOne_2 S _ _ _ _ (hCoeffEqMulPos S _ _ _ _ hF (transcendentalZMod S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, botAux_3 _ Z E p α γ β χ hE hαγ hu⟩
theorem unfoldFam : HeightTransferCond_29 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstAux, -, -, -, -, -, -, -, -, -, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMulEqOne_2, hCoeffEqMulPos, -, -, -, -, -, -, -, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold FamA at hF ⊢
  refine hMulEqOne_2 S _ _ _ _ (hCoeffEqMulPos S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, hconstAux _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]
end Arithmetic.E.InlH.WinWt.FamA
end
end
/- P.M60342 -/
section
namespace Arithmetic.E.InlH.WinWt.ArithInlCondCond_3
open Arithmetic.E Arithmetic.E.InlH
theorem zModZeta : ArithInlCondCond_3 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.lam3 P hP).zMod_5 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.zMod_5 E a g hU
theorem arithmeticInlCond_5 : HeightTransferCond_51 := fun _ _ => zModZeta
end Arithmetic.E.InlH.WinWt.ArithInlCondCond_3
end
/- P.M45569 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UnivFilterH.WinWt.FilterPrimesPrimes
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH Arithmetic.E.UnivFilterH
theorem existsDisjointRenaming_2 (hV : SubmodCondZSubmod) : NeZeroSubmodCond_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVarArithVar, -⟩ := hV
  intro σ _ _ q _ V I I' E₀ p ratFunc_84 disjointAux_23 dist12
  obtain ⟨⟨J, hJA⟩, -⟩ := dist12.1
  obtain ⟨g, K, hK, hex⟩ := ResGeo.exDisjoint (J \ I') (I ∪ I')
  have hEval4 := (ResGeo.EquivPermH.renaming hex).1
  have hdisj : Disjoint (J \ I' ∪ K) I' := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_sdiff.1 hx).2 hx'
    · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_right _ hx'))
  have hfix : submodAux_21 g V = V := funext fun α => ResGeo.Renaming.zId2 hEval4 hdisj (ratFunc_84 α)
  have submoduleZMod_124 := hVarArithVar q V E₀ p dist12 (fun α => ⟨I', ratFunc_84 α⟩) g
  rw [hfix] at submoduleZMod_124
  refine ⟨fun α => moveVar g (E₀ α), submoduleZMod_124, ?_⟩
  have hJ' : DependsOn (fun ω α => E₀ α ω) (((J ∩ I' ∪ J \ I' : Finset MAI)) : Set MAI) := by
    have e : J ∩ I' ∪ J \ I' = J := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [e]; exact hJA
  have hJdImpl : Disjoint (J ∩ I') (J \ I' ∪ K) := by
    rw [Finset.disjoint_left] at hK ⊢
    intro x hx hx'
    have hMemInterEq := (Finset.mem_inter.1 hx).2
    rcases Finset.mem_union.1 hx' with hx' | hx'
    · exact (Finset.mem_sdiff.1 hx').2 hMemInterEq
    · exact hK hx' (Finset.mem_union_right _ (Finset.mem_union_right _ hMemInterEq))
  have hDepPos_3 : DependsOn (fun ω α => moveVar g (E₀ α) ω) (((J ∩ I' ∪ K : Finset MAI)) : Set MAI) :=
    ResGeo.EquivPermH.dependsOn4 hex hJdImpl hJ'
  refine ResGeo.indepA hDepPos_3 (ResGeo.ILeSqLe.dependsSz I) ?_
  rw [Finset.disjoint_left] at hK disjointAux_23 ⊢
  intro x hx hxI
  rcases Finset.mem_union.1 hx with hx | hx
  · exact disjointAux_23 hxI (Finset.mem_inter.1 hx).2
  · exact hK hx (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
theorem leRflZMod_2 (hW : MaxCondCardCondCond) : SubmodSubgroupEquivCond_7 := by
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -⟩ := hW
  intro A d n S σ _ _ I F g y e p m m' hS hF
  refine primesCond_5 S (m + m') (m + m') _ _ (hAnd S m m' _ _ hS hF) le_rfl ?_
  rintro P - ⟨hSP, E, hE, hind⟩
  obtain ⟨w, hw, hd⟩ := hSP E hE
  refine ⟨σ → ZMod ((P : ℕ) ^ n), fun ω α => moveVar g⁻¹ (E α) ω, g⁻¹ • w, hind, ?_, ?_⟩
  · intro h hh
    have hT : moveVar (g * h * g⁻¹) (fun ω α => E α ω) = fun ω α => E α ω := by
      calc moveVar (g * h * g⁻¹) (fun ω α => E α ω) = moveVar g (moveVar h (moveVar g⁻¹ (fun ω α => E α ω))) := rfl
        _ = moveVar g (moveVar g⁻¹ (fun ω α => E α ω)) := congrArg (moveVar g) hh
        _ = moveVar (g * g⁻¹) (fun ω α => E α ω) := rfl
        _ = fun ω α => E α ω := by rw [mul_inv_cancel]; rfl
    have hfix : (g * h * g⁻¹) • w = w := hw _ fun α => funext fun ω => congrFun (congrFun hT ω) α
    calc h • g⁻¹ • w = g⁻¹ • ((g * h * g⁻¹) • w) := by rw [mul_smul, mul_smul, inv_smul_smul]
      _ = g⁻¹ • w := by rw [hfix]
  · have hr : A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y := AGG.res5 P g⁻¹ y
    rw [hr, dist_smul]
    exact hd
theorem submodCond_9 (hW : MaxCondCardCondCond) : SubmodCond_24 := by
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, -⟩ := hW
  intro A d n S σ _ _ F y e p m e' p' m' hS he hp hm
  refine primesCond_5 S m m' _ _ hS hm ?_
  intro P _ hq E hE
  obtain ⟨w, hw, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
  exact ⟨w, hw, hd.trans he⟩
theorem submodCond_23 : SubmodCondCond_23 := fun hV _ => existsDisjointRenaming_2 hV
theorem submodCond_21 : SubmodCondCond_21 := fun _ hW => leRflZMod_2 hW
theorem submodCond_19 : SubmodCondCond_27 := fun _ hW => submodCond_9 hW
end Arithmetic.E.UnivFilterH.WinWt.FilterPrimesPrimes
end
end
/- P.M32689 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmodMCond
open APF Arithmetic.E Arithmetic.E.InlH RMA
theorem mHy_2 : SubmodMCondCond := by
  intro _ _ valuationSubringAux_116 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' hMulEq_27 mHy_5 hF hcard
  have h2 := (valuationSubringAux_116 S Z a b y y' e e' p m m' m'' hy hy' hMulEq_27 mHy_5 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have hPderivEq : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have hByEq_2 : 0 ≤ S.lamBinEntropy_2 := by
    have hD : 0 ≤ S.TrdegOverCondition := (d.valNonneg4 hMulEq_27.1).trans hMulEq_27.2.2
    unfold Frobenius.lamBinEntropy_2
    exact div_nonneg (mul_nonneg (by norm_num) (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.hValuePos_2.le
  have hymImpl := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have hMEq_2 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have hprodA : |y.mom1 * y'.mom1| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul hymImpl hMEq_2 (abs_nonneg _) ((abs_nonneg _).trans hymImpl)
  rw [L2F.matE23 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp hprodA
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
end Arithmetic.E.InlH.WinWt.SubmodMCond
end
/- P.M53353 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmodSubgroupEquivCond_6
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.InlH
theorem submodEEq : SubmodCondCond_31 := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hZAux, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP logHt8 g E hE => ?_⟩
  have hZImpl : submodAux_21 g⁻¹ (submodAux_21 g Z) = Z := funext fun α => ResGeo.ILeSqLe.eIdL g (Z α)
  have hEImpl : ZMod2 ((P : ℕ) ^ n) Z (fun α => moveVar g⁻¹ (E α)) p := by
    have := hZAux _ (submodAux_21 g Z) E p hE (fun α => (hL α).locA g) g⁻¹
    rwa [hZImpl] at this
  have hEE : (fun α => moveVar g (moveVar g⁻¹ (E α))) = E := funext fun α => by
    simpa using ResGeo.ILeSqLe.eIdL g⁻¹ (E α)
  have key := hw P hP (fun α => moveVar g⁻¹ (E α)) g hEImpl.1
  rw [hEE] at key
  have hred : A.reduceFil P (g • y) = g • A.reduceFil P y := AGG.res5 P g y
  rw [← key, hred, dist_smul]
  exact hT P hP logHt8 _ hEImpl
theorem arithmeticInlCond_6 : HeightTransferCond_46 := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP logHt8 E hE => h' P hP logHt8 g E hE⟩
end Arithmetic.E.InlH.WinWt.SubmodSubgroupEquivCond_6
end
/- P.M31573 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
namespace DivLeOneDualAnnihilatorInfEqTheory
section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
theorem finrankEq_105 (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'
theorem rkBd37 {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h
theorem valueNonneg_332 (A B : Submodule K W) : 0 ≤ relativeFinrank A B := by
  have := rkBd37 (le_sup_right : B ≤ A ⊔ B)
  unfold APF.PPM.relativeFinrank; linarith
theorem finrankBound_94 (A B : Submodule K W) : relativeFinrank A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold APF.PPM.relativeFinrank; linarith
theorem valueEqZero_1247 {A B : Submodule K W} (h : A ≤ B) : relativeFinrank A B = 0 := by
  unfold APF.PPM.relativeFinrank; rw [sup_eq_right.2 h, sub_self]
theorem addBound_637 (A B C : Submodule K W) : relativeFinrank A C ≤ relativeFinrank A B + relativeFinrank B C := by
  have h1 := finrankEq_105 (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    rkBd37 (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    rkBd37 (le_inf le_sup_right le_sup_left)
  unfold APF.PPM.relativeFinrank; linarith
theorem addBound_676 (A B C : Submodule K W) : relativeFinrank A (B ⊓ C) ≤ relativeFinrank A B + relativeFinrank A C := by
  have h1 := finrankEq_105 (A ⊔ B) (A ⊔ C)
  have h2 := finrankEq_105 B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    rkBd37 (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    rkBd37 (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold APF.PPM.relativeFinrank; linarith
theorem addBound_584 (A A' C : Submodule K W) : relativeFinrank (A ⊔ A') C ≤ relativeFinrank A C + relativeFinrank A' C := by
  have h1 := finrankEq_105 (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    rkBd37 (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    rkBd37 (le_inf le_sup_right le_sup_right)
  unfold APF.PPM.relativeFinrank; linarith
theorem dualAnnihilatorEqFinrank_2 (A A' : Submodule K W) :
    relativeFinrank A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have e1' : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have e2' : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold APF.PPM.relativeFinrank
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith
theorem addBound_632 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr
theorem div_le_one' {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin
end DivLeOneDualAnnihilatorInfEqTheory
open DivLeOneDualAnnihilatorInfEqTheory in
theorem evalEqDep_2 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x : sm6 (IhCases ι V)) :
    x.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (submodSubfield_11 p dep N y) ⊔ x'.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y x ⊓ smSm3 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (submodSubfield_11 p dep N y) ⊓ x'.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y x ⊔ smSm3 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]
open DivLeOneDualAnnihilatorInfEqTheory in
theorem coeffEqConstantCoeff : MvPolyAlgNumbers := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := Nat.cast_nonneg _
  have ev : ∀ w : sm6 (IhCases ι V), w.eval (submodSubfield_11 p dep N y) = (smSm3 p dep N y w).dualAnnihilator :=
    evalEqDep_2 p dep N y
  refine ⟨ev x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold comapA finrankSubfield; rw [ev, ev, dualAnnihilatorEqFinrank_2]
  · exact div_nonneg (valueNonneg_332 _ _) hd
  · exact div_le_one' (finrankBound_94 _ _) hd
  · intro h
    unfold comapA
    rw [ev, ev, valueEqZero_1247 (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold comapA; exact addBound_632 (addBound_637 _ _ _) hd
  · unfold comapA
    exact addBound_632 (by
      show relativeFinrank _ (x'.eval (submodSubfield_11 p dep N y) ⊓ x''.eval (submodSubfield_11 p dep N y)) ≤ _
      exact addBound_676 _ _ _) hd
  · unfold comapA
    exact addBound_632 (by
      show relativeFinrank (x.eval (submodSubfield_11 p dep N y) ⊔ x'.eval (submodSubfield_11 p dep N y)) _ ≤ _
      exact addBound_584 _ _ _) hd
end Arithmetic.ConstTuple
end
end
/- P.M68726 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
theorem ltOfLtOfLeMulPos (hf : CardCond_14) (hvAux : CardMvPolyCond_18) (hs : MvPolyCardCond_23) (h11Aux : ConstantSizeCIntermediateField) : CardMvPolyCond_20 := by
  intro ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J z ρ u g τ γ hJA hH
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (oneLeConstantSizeC k)) hJA
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ intHt (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hIdealEqBy
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, hMvPEqK⟩ := hf ι φ s k c1 c3A (by omega) dvdRflAlg g τ γ (fun j f => intHt (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, hvAux hs h11Aux ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J z ρ u g τ γ x hJA ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((hMvPEqK i f).1 hi).2), hA, hG⟩
theorem memMapLeRfl (h1 : MvPolyAlgNumbers) (lamAux_79 : PrimeDepCond_11) (h1f : PrimeDepCond_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCond) (cardCond_65 : CardCond_14) (mulNegOfNegOfPos_10 : CardMvPolyCond_18) (mulNegOfNegOfPos : MvPolyCardCond_23) (h9Aux : CardMvPolyCond) (h10Aux : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCond)
    (h11Aux : ConstantSizeCIntermediateField) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), CardConstantSizeCCond_2 ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg
  obtain ⟨hk, hwf⟩ := mulNegOfNegOfPos_8 ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg
  refine ⟨univToList_3 ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ hJA hH
    obtain ⟨x, hV, hF⟩ := ltOfLtOfLeMulPos cardCond_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos h11Aux ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg Q J z ρ u g τ γ hJA hH
    refine ⟨subgroupElim_2 ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN hPowBd4 hR
    exact mulNegOfNegOfPos_7 h1 lamAux_79 h1f h2 h9Aux h10Aux h11Aux ι κ φ n s k c1 c2 c3A ofNatH ofNat2 dvdRflAlg z ρ u g τ γ x p N _ _
      (fun i f => intHt (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN hPowBd4 (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1
theorem constantSizeCAux_6 (h1 : MvPolyAlgNumbers) (lamAux_79 : PrimeDepCond_11) (h1f : PrimeDepCond_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCond) (cardCond_65 : CardCond_14) (mulNegOfNegOfPos_10 : CardMvPolyCond_18) (mulNegOfNegOfPos : MvPolyCardCond_23) (h9Aux : CardMvPolyCond) (h10Aux : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCond)
    (h11Aux : ConstantSizeCIntermediateField) : CardConstantSizeCCond constantSizeC :=
  constantSizeCAux_5 (memMapLeRfl h1 lamAux_79 h1f h2 mulNegOfNegOfPos_8 cardCond_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos h9Aux h10Aux mulNegOfNegOfPos_7 h11Aux)
theorem constantSizeCAux_4 (h1 : MvPolyAlgNumbers) (lamAux_79 : PrimeDepCond_11) (h1f : PrimeDepCond_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCond) (cardCond_65 : CardCond_14) (mulNegOfNegOfPos_10 : CardMvPolyCond_18) (mulNegOfNegOfPos : MvPolyCardCond_23)
    (mulNegOfNegOfPos_9 : ArithConstantTupleCond) (mulNegOfNegOfPos_3 : CardPrimeCond_2) (mulNegOfNegOfPos_2 : MvPolyPrimeCond_2) (mulNegOfNegOfPos_4 : CardMvPolyCond_6) (mulNegOfNegOfPos_5 : CardMvPolyCond_7) (mulNegOfNegOfPos_6 : CardMvPolyCond_8) (h10Aux : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCond) (h11Aux : ConstantSizeCIntermediateField) :
    CardConstantSizeCCond constantSizeC :=
  constantSizeCAux_6 h1 lamAux_79 h1f h2 mulNegOfNegOfPos_8 cardCond_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos (mulNegOfNegOfPos_9 h1f h11Aux mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6) h10Aux mulNegOfNegOfPos_7 h11Aux
end Arithmetic.ConstTuple
end
end
/- P.M96158 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
omit [Fintype ι] in
theorem unfoldExactsLe {T T' : Finset ι} (h : T ⊆ T') (l : ι) : valLtOne2 T l ≤ valLtOne2 T' l := by
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]
omit [Fintype ι] [DecidableEq ι] in
theorem submodDepBound_6 {dep : ι → ℕ} {y : Pt p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) {θ : ℝ} :
    smDep4 dep K y ω θ ≤ smDep4 dep K y ω' θ :=
  fun _ hQ => depIffSupp5.2 fun a ha => lt_of_lt_of_le (depIffSupp5.1 hQ a ha) (suppLeSumLe h a)
theorem submodDepEq_3 [CharP K p] {dep : ι → ℕ} {y y' : ι → ℤ} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, y l ≡ y' l [ZMOD (p : ℤ) ^ dep l]) :
    smDep4 dep K (wittVec2 p K y) (valLtOne2 T) θ = smDep4 dep K (wittVec2 p K y') (valLtOne2 T) θ := by
  refine depE11 fun l hl => wittVecE5 ?_
  have hT : l ∈ T := by
    by_contra h'
    exact hl (by simp [valLtOne2, h'])
  exact h l hT
end
theorem depAux_27 : PrimeDepCond_5 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [submodDepEq_3 h]
  exact submodDepBound_6 (unfoldExactsLe hT)
end Arithmetic.ConstTuple
end
end
/- P.M95937 -/
section
namespace Arithmetic.ConstTuple
theorem constantSizeCAux_8 (h : CardMvPolyCond_6) : CardConstantSizeCCond constantSizeC :=
  constantSizeCAux_4 coeffEqConstantCoeff depSubmodDep depAux_27 coeffEq_3 (constantSizeCAux_2 arithmeticConstantTuple_3) oneLePow_2 cardConstantSizeC_2 leTransMulNonneg hkOneLeCast ltOfLtOfLeUnfold mvPolyCastRingHom h sizedSupLeSupRight_2 hcongSupEq valuePosOneNeZero hcongAux arithmeticConstantTuple_3
theorem constantSizeCAux_3 : CardConstantSizeCCond constantSizeC := constantSizeCAux_8 sizedSupLeSupRight
end Arithmetic.ConstTuple
end
/- P.M81756 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmodPrimesCond_4
open Arithmetic.E Arithmetic.E.InlH
theorem distLeMul_48 : SubmodPrimesCond_4 := by
  intro A d n S σ _ _ Z w y e p m f mvPolynomialPowerSeries hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP logHt8 E hE)
theorem arithmeticInlCond_4 : SubmodMCondCond_2 := fun _ _ => distLeMul_48
end Arithmetic.E.InlH.WinWt.SubmodPrimesCond_4
end
/- P.M98007 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial ConstTuple
theorem leTransConstantSizeC (h1 : MvPolyAlgNumbers) (lamAux_79 : PrimeDepCond_11) (h1f : PrimeDepCond_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCond) (cardCond_65 : CardCond_14) (mulNegOfNegOfPos : MvPolyCardCond_23) (h9Aux : CardMvPolyCond)
    (h10Aux : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCond) (h11Aux : ConstantSizeCIntermediateField) (hT : SubgroupElimCond) (hV : CardMvPoCond) (hR : MvPolyPrimeCond_13) : ConstantCConstantHCond := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M hJA hτ hplAux hM hMJ
  have hk1Aux : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := mulNegOfNegOfPos_8 ι κ φ n s k hι hκ hφ hn hnk hs
  have hLeTransEq_20 : 1 ≤ constantSizeC k := le_trans hk1Aux hk.le
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hLeTransEq_20) hJA
  obtain ⟨x, hA, hG, -⟩ := cardCond_65 ι φ s k hι hφ hk1Aux hs g τ γ (fun j f => intHt (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hplAux j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hplAux j hj).1 f).2.2.2]⟩, (hplAux j hj).2.2.1, (hplAux j hj).2.2.2⟩)
  have hM' : intHt M ≤ ((subgroupElim_2 ι κ φ n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  have hJ0Aux : ((F (subgroupElim_2 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ hJA
    exact_mod_cast (show F (constantSizeC k) ≤ constantC F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransEq_20))
  obtain ⟨q, hq, hMBd, hq2Aux, hallAux⟩ := hF _ (hwf x) (hT ι κ φ n s k x hk1Aux) J hJ0Aux M hM hM'
  refine ⟨q, hq, hMBd, hq2Aux, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, N, hHkillMvPoly, hkp, hkN, hPowBd4, hThree⟩ := hallAux _ _
    (hV mulNegOfNegOfPos h11Aux ι κ φ n s k hι hκ hφ hn hnk hs (F (constantSizeC k)) J pl w g τ γ M q y e ρ x hJA hτ
      (fun j hj => ⟨(hplAux j hj).1, (hplAux j hj).2.1⟩) hMBd hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, hHkillMvPoly, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hHkillMvPoly (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdivAux⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hQQ_2 hz
  exact mulNegOfNegOfPos_7 h1 lamAux_79 h1f h2 h9Aux h10Aux h11Aux ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => intHt (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => intHt (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hdivAux c⟩) (fun j _ f => by rw [totalDegree_X]; exact hk1Aux) hkp hkN hPowBd4
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hThree _ hrep) hA
end Arithmetic.E.ConstStmt
end
end
/- P.M93867 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.E Arithmetic.modularCard
theorem arithmeticPrimrecUnpaired : BlockSizeComputableCond := arithmeticAux_232 primrecUnpaired coeffEqPrimrec computableComputableGt_4 computableAux_30
theorem arithmeticPrimrecUnpaired_2 : AbcStatementComputableRelativeAbc := arithmeticAux_221 primrecUnpaired coprimeCoprimeSelfAddRight valuationIntVal idealAbsNorm_12 unfoldAbcStatement hcposDivNeZero
theorem arithmeticAux_126 : NaturalInequalityAtOfLogRadicalBound := abc_of_logRadicalBoundAbove coprimeCoprimeSelfAddRight valuationIntVal idealAbsNorm_12 unfoldAbcStatement hcposDivNeZero
theorem arithmeticAux_105 : ComputableAuxConstantCond := coeffEqComputable_2
theorem abcStatementComputableRelativeAbc_4 (hD : DepCardCond_2 ConstantFamily.comparisonConstantDiagonal) (hP : ConstantMCond auxiliaryConstant) (h₁ : ConstantMCondConstantMCond) (h₂ : ConstantCConstantHCond) (h₃ : IsPoslyHomog)
    (hO : BlockSizeCardCond blockSize) (hF : NumFieldLmulCharpolyCond F.arithmeticAux_18) (hA : CardPrimeCond) (hc : MonicCondSubmodCond) (subfieldAux_10 : ConstantFamilyCond) :
    AbcStatement.ComputableRelativeAbc ∧ AbcStatement.ComputableNaturalAbc ∧ AbcStatement.ComputableRelativeAbcFixedExponent :=
  abcStatementComputableRelativeAbc_3 hD hP h₁ h₂ h₃ hO hF hA hc subfieldAux_10 coeffEqComputable_2 MonicCond.computableAux_14 MonicCond.computableAux_11
    coprimeCoprimeSelfAddRight valuationIntVal idealAbsNorm_12 unfoldAbcStatement hcposDivNeZero
end Arithmetic.E.PosMatSubD
end
/- P.M03416 -/
section
namespace Arithmetic.E.MonicCond
theorem submodInl_2 (h1 : LiftCountCond) (h2 : ArithMonicCondCond_3) (h3 : ArithMonicCondCond_2) (h4 : FacMonic2) (h5 : MonicCondCond_2) :
    MvPMonic submodAux_50 inlAux_6 inlAux_18 := by
  intro l
  have hc : ArithMonicCondCond_4 2 4 isAdicIdeal2 (inlAux_6 l) l := h1 2 4 boundedDegreeMvPoly_6 mvPolyBound (by norm_num [boundedDegreeMvPoly_6]) (by norm_num [boundedDegreeMvPoly_6, mvPolyBound]) l
  exact h5 (isAdicIdeal2 + 2) (inlAux_6 l) l _ (h3 isAdicIdeal2 (inlAux_6 l) l (h2 2 3 isAdicIdeal2 (inlAux_6 l) l hc)) (h4 _ _)
theorem computableCond_22 (h1 : LiftCountCond) (h2 : ArithMonicCondCond_3) (h3 : ArithMonicCondCond_2) (h4 : FacMonic2) (h5 : MonicCondCond_2) : ComputableCond_25 :=
  ⟨submodAux_50, inlAux_6, inlAux_18, computableAux_14, computableAux_11, submodInl_2 h1 h2 h3 h4 h5⟩
end Arithmetic.E.MonicCond
end
/- P.M09342 -/
section
namespace Arithmetic.F
theorem arithmeticAux_48 : Arithmetic.modularCard.NumFieldLmulCharpolyCond arithmeticAux_18 :=
  hunitAux finrankBoundFinrankNonneg finrankFinrankPos_7 finrankCastPos_2 mulNeZeroIdeal group_prime_powers_with_radical_bound norm2 finrankFinrankPos_2 finrankCastPos_7 addCommIterateAddApply finCasesExacts_3 eqNegOfAddEqZeroLeftAddComm unfoldBddDegree
    unfoldFinrank splitAux finrankFinrankPos_37 finrankRingOfIntegers gcdIdealMembership lmulFinrank
end Arithmetic.F
end
/- P.M56630 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory
open APF APF.Ultralimits RMA Arithmetic.E.InlH
def SubmodInjectiveCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π : ℝ),
    LocMes Z z π → α ≠ γ → Function.Injective N → (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFinGenerated y → BinFm.IntStep y ρ →
    Nonempty (Datum Z α γ y ρ k N H (2 * π + 2 * H * Real.exp (z γ - z α)))
def SubmodLocCond_8 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (y : A.M.F) (ρ k H : ℕ)
    (N : Fin k → ℤ) (π' : ℝ),
    (∀ δ, Loc (Z δ)) → 0 ≤ π' → (∀ v, fderivEqAdd (castGtNeSec Z) (castGtNeSec (sm42 Z α γ 1 (N v))) ≤ π') → Function.Injective N →
    (∀ v, |N v| ≤ H) → 1 ≤ H → A.IsFinGenerated y → BinFm.IntStep y ρ → Nonempty (Datum Z α γ y ρ k N H π')
def SubmodDisjointCond_3 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (α γ : σ) (I I' : Finset MAI) (x c π : ℝ) (χ : ℤ),
    α ≠ γ → DependsMes (fun _ : Unit => Z α) (fun _ => x) I' → Disjoint I I' → (∀ δ, δ ≠ α → DependsOn (Z δ) (I : Set MAI)) →
    eventProb (fun ω => Real.exp c < |(Z γ ω : ℝ)|) ≤ π → fderivEqAdd (castGtNeSec Z) (castGtNeSec (sm42 Z α γ 1 χ)) ≤ π + 2 * |(χ : ℝ)| * Real.exp (c - x)
def SubmodCond_14 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (s : ℤ × ℤ), F.SrLam s → F.E.saMvP (atTopElim s)
def SubmodSupportMonomCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (s : ℤ × ℤ),
    A.IsFinGenerated y → F.SrLam s → A.IsFinGenerated (F.fiber s) ∧ BinFm.IntStep (F.fiber s) (k * ρ) ∧ (F.fiber s).mom1 = k * y.mom1 ∧
      d.D (F.fiber s) ≤ F.suppLeUniv S + (k * ρ : ℝ) ^ 2 * ht s
def SubmodCond_18 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') (s s' : ℤ × ℤ), F.SrLam s → F.SrLam s' → radius (F.fiber s).negShift = radius (F.fiber s').negShift
def SubmodLocCond_3 : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (s : ℤ × ℤ) (a : σ × Fin n → ℝ≥0) (e p m T : ℝ),
    0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y → SmBd S Z a y e p m →
    SubMem (fun j => a (α, j)) (fun j => a (γ, j)) → 0 < k → 2 * k + 8 ≤ S.pmin ∧ 2 * H < S.pmin → F.SrLam s →
    ht s + Real.log (H + 1) ≤ T →
    let δ := k * e + √(4 * (k * ρ) * S.η)
    let μ := eNNRealLeMetric n S.κ (fun j => a (α, j)) - eNNRealLeMetric n S.κ (fun j => a (γ, j)) + S.srScale2 k (∑ x, (a x : ℝ))
    let m' := m + 4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T
    SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (δ / k + √(2 * μ / k)) (p - π') m' ∧
      ∀ m'', FamA S Z (p - π') m'' → m' + m'' < S.W.card →
        k * valLtOne S a 0 ^ 2 - μ - δ * valLtOne S a 0 ≤ radius (F.fiber s).negShift * valLtOne S a 0 ∧ radius (F.fiber s).negShift ≤ k * valLtOne S a 0 + δ
def NumFieldFinrankCond_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ) (ζ : BotCases W n) (κ κ₁ : ℝ) (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → MSS → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    SmOnePt ζ κ κ₁ l → Ar5 ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → LocU (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v) (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (evalE7 (K := AlgebraicClosure (ZMod p)) p (fun v => oneCl (N v : ZMod p)) u (oneCl ((s₁ : ZMod p) / s₂))) ≤ b →
    let EsImpl := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := radius (ζ E a)
    let δ := k * e₀ + b
    let μ := eNNRealLeMetric n κ (fun j => a (α, j)) - eNNRealLeMetric n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ cPair x (ζ EsImpl a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ EsImpl a) ≤ δ / k + √(2 * μ / k) ∧
      radius x ≤ k * r + δ
def SubmodPminCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (s : ℤ × ℤ) (T : ℝ),
    F.SrLam s → 2 * H < S.pmin → ht s + Real.log (H + 1) ≤ T →
    S.EvalGtNcard (4 * (k * ρ) * F.suppLeUniv S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.reduceFil P (F.fiber s)) (evalE7 (K := AlgebraicClosure (ZMod P)) P (fun v => oneCl (N v : ZMod P))
        (fun v => A.reduceFil P (F.E.z v)) (oneCl ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)
def SubmodPrimesCond : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : Frobenius d n),
    A.IsFinGenerated y → 2 ≤ k → (∀ v, N v < 0) → ∃ τ₀ : Nat.Primes → ℝ, (∀ ℓ, 0 ≤ τ₀ ℓ) ∧
      (∀ t : Finset Nat.Primes, ∑ ℓ ∈ t, τ₀ ℓ * Real.log (ℓ : ℕ) ≤ F.suppLeUniv S) ∧
      ∀ (ℓ : Nat.Primes) (u : ℕ), 0 < u →
        let m : ℝ≥0 := padicValInt ℓ u
        dist ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.fiber (0, 1))) ((A.pl ℓ).isUnitIffEval (m • (k : ℝ≥0)⁻¹ • F.fiber ((u : ℤ), 1))) ≤
          2 * m + √(m ^ 2 * (8 * (radius (F.fiber (0, 1)).negShift / k) + 4) + 4 * m * (ρ + 1) * τ₀ ℓ / k)
def ArithCond_65 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (a a' : Fin n → ℝ≥0), 0 ≤ κ → SubMem a a' →
    0 ≤ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ∧ eNNRealLeMetric n κ a - eNNRealLeMetric n κ a' ≤ n * κ
def SubmodCondCond_36 : Prop := NumFieldFinrankCond_14 ∧ SubmodPminCond ∧ SubmodLocCond_8 ∧ SubmodDisjointCond_3 ∧ SubmodInjectiveCond ∧ SubmodCond_14 ∧ SubmodSupportMonomCond ∧ SubmodCond_18 ∧ SubmodLocCond_3 ∧ SubmodPrimesCond ∧ ArithCond_65
def SubmodContainsSpecialLinear : Prop :=
  ∀ {A : AGG} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → sm16} {α γ : σ} {y : A.M.F} {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : Datum Z α γ y ρ k N H π') {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PowSqLe S b J t → LogScale n b C S.c₀ J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ)) → A.IsFinGenerated y → SmBd S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → SubMem (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.SrLam s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.suppLeUniv S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fiber s) ≤ J ^ 2 ∧ ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      SmBd S (sm42 Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber s) (e + 1 + S.lam * √(n / k)) (p - π') (m + J ^ 5)
def SubmodCondCond : Prop := NumFieldFinrankCond_14 ∧ SubmodPminCond ∧ SubmodInjectiveCond ∧ SubmodCond_14 ∧ SubmodSupportMonomCond ∧ SubmodCond_18 ∧ SubmodLocCond_3 ∧ SubmodPrimesCond ∧ ArithCond_65
def ArithCond_74 : Prop := SubmodContainsSpecialLinear
end Arithmetic.E.PminBigOperatorsTheory
end
end
/- P.M39488 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH
def SubmodCondCond_46 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodLocCond_8
def SubmodCondCond_47 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodDisjointCond_3
def SubmodCondCond_5 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodInjectiveCond
def SubmodCondCond_10 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14
def SubmodCondCond_19 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → ArithCond_65
def SubmodCondCond_24 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond
def SubmodCondCond_13 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodCond_18
def SubmodCondCond_4 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodCond_18 → SubmodPrimesCond
def SubmodCondCond_18 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → NumFieldFinrankCond_14
def SubmodCondCond_3 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodPminCond
def SubmodCondCond_6 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCond_14 → SubmodSupportMonomCond → SubmodCond_18 → ArithCond_65 → NumFieldFinrankCond_14 → SubmodPminCond → SubmodLocCond_3
def ArithCond_553 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCondCond_36 → SubmodContainsSpecialLinear
def ArithCond_112 : Prop := SubmodCondZSubmod → MaxCondCardCondCond → HeightTransferSubmodCond → SubmodCondCond → SubmodContainsSpecialLinear
end Arithmetic.E.PminBigOperatorsTheory
end
/- P.M07946 -/
section
namespace Arithmetic.E.PminBigOperatorsTheory
open Arithmetic.E.InlH
theorem offData_4 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond)
    (argumentAux_108 : SubmodCondCond_46)
    (argumentAux_96 : SubmodCondCond_47)
    (argumentAux_79 : SubmodCondCond_5)
    (argumentAux_89 : SubmodCondCond_10)
    (argumentAux_70 : SubmodCondCond_19)
    (argumentAux_76 : SubmodCondCond_24)
    (argumentAux_63 : SubmodCondCond_13)
    (argumentAux_61 : SubmodCondCond_4)
    (argumentAux_75 : SubmodCondCond_18)
    (argumentAux_78 : SubmodCondCond_3)
    (argumentAux_82 : SubmodCondCond_6) :
    SubmodCondCond_36 := by
  have hIntermediate_16 : SubmodLocCond_8 := argumentAux_108 hV hW hR
  have hIntermediate_27 : SubmodDisjointCond_3 := argumentAux_96 hV hW hR
  have keySubgroupEquiv : SubmodInjectiveCond := argumentAux_79 hV hW hR
  have castAux_19 : SubmodCond_14 := argumentAux_89 hV hW hR
  have mulSubSumSubDistrib : ArithCond_65 := argumentAux_70 hV hW hR
  have offData : SubmodSupportMonomCond := argumentAux_76 hV hW hR castAux_19
  have hsDistNonneg : SubmodCond_18 := argumentAux_63 hV hW hR castAux_19
  have kposIsCoprimeZeroLeft : SubmodPrimesCond := argumentAux_61 hV hW hR castAux_19 offData hsDistNonneg
  have dsimpZMod : NumFieldFinrankCond_14 := argumentAux_75 hV hW hR
  have resAux_2 : SubmodPminCond := argumentAux_78 hV hW hR castAux_19 offData
  have hCastEq_2 : SubmodLocCond_3 := argumentAux_82 hV hW hR castAux_19 offData hsDistNonneg mulSubSumSubDistrib dsimpZMod resAux_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
theorem arithmeticAux_333 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) (hF : SubmodCondCond_36) (argumentAux_65 : ArithCond_553) : ArithCond_74 :=
  argumentAux_65 hV hW hR hF
theorem offData_2 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond)
    (argumentAux_79 : SubmodCondCond_5)
    (argumentAux_89 : SubmodCondCond_10)
    (argumentAux_70 : SubmodCondCond_19)
    (argumentAux_76 : SubmodCondCond_24)
    (argumentAux_63 : SubmodCondCond_13)
    (argumentAux_61 : SubmodCondCond_4)
    (argumentAux_75 : SubmodCondCond_18)
    (argumentAux_78 : SubmodCondCond_3)
    (argumentAux_82 : SubmodCondCond_6) :
    SubmodCondCond := by
  have keySubgroupEquiv : SubmodInjectiveCond := argumentAux_79 hV hW hR
  have castAux_19 : SubmodCond_14 := argumentAux_89 hV hW hR
  have mulSubSumSubDistrib : ArithCond_65 := argumentAux_70 hV hW hR
  have offData : SubmodSupportMonomCond := argumentAux_76 hV hW hR castAux_19
  have hsDistNonneg : SubmodCond_18 := argumentAux_63 hV hW hR castAux_19
  have kposIsCoprimeZeroLeft : SubmodPrimesCond := argumentAux_61 hV hW hR castAux_19 offData hsDistNonneg
  have dsimpZMod : NumFieldFinrankCond_14 := argumentAux_75 hV hW hR
  have resAux_2 : SubmodPminCond := argumentAux_78 hV hW hR castAux_19 offData
  have hCastEq_2 : SubmodLocCond_3 := argumentAux_82 hV hW hR castAux_19 offData hsDistNonneg mulSubSumSubDistrib dsimpZMod resAux_2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
theorem arithmeticAux_149 (hV : SubmodCondZSubmod) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) (hF : SubmodCondCond)
    (argumentAux_65 : ArithCond_112) : ArithCond_74 :=
  argumentAux_65 hV hW hR hF
end Arithmetic.E.PminBigOperatorsTheory
end
/- P.M74246 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.UFRep
open APF APF.Ultralimits RMA Arithmetic.E.InlH Arithmetic.E.ValMvP
open Arithmetic.G (InrD mat2)
structure VarRepInlCondLiouvilleData : Prop where
  var : SubmodCondZSubmod
  leAddRightGood : MaxCondCardCondCond
  rep : InlH.HeightTransferSubmodCond
  arithmeticArithFilter : InlH.ArithInlCondCond_2
  fib : PminBigOperatorsTheory.SubmodCondCond
  arithmeticAux_71 : PminBigOperatorsTheory.ArithCond_74
  steps : BdH.LieSubringCond_2
  cardBd : UnivFilterH.SubmodCondCond_2
  exact : ValMvP.PostCarrier
  unifEqRoot : AtomRulesTh.ArithOrderReductionHypotheses_2
def ContainsSpecialLinearCardCond_10 : Prop := ∀ (n b C Q : ℕ) (c₀ J t : ℝ), LogScale n b C c₀ J t → 100 ≤ Q → n ≤ Q → (Q : ℝ) ^ 200 ≤ t →
  (∀ z ∈ insertRange_5 J t Q, t ^ 2 ≤ z ∧ z ≤ 2 * J) ∧ 100 * (n : ℝ) * (insertRange_5 J t Q).card ≤ t ^ 3
def AuxConstantSubmodCond : Prop := ∀ (n m : ℕ) (J : ℝ), n ≤ m → (auxiliaryConstant m : ℝ) ≤ J →
  (sm72 2000 n : ℝ) ≤ J ∧ ((100 * m ^ 3 : ℕ) : ℝ) ^ 200 ≤ Real.log J ∧ (100 * m ^ 3) ^ 12 ≤ auxiliaryConstant m
def ArithAllDegreesFormCond_21 : Prop := VarRepInlCondLiouvilleData → LamExpCond
def SubmodCondArith_4 : Prop := VarRepInlCondLiouvilleData → LamExpCond → SubmodCond_52
def SubmodCondArith : Prop := VarRepInlCondLiouvilleData → LamExpCond → SubmodCond_52 → SubmodCond_58
def SubmodCondArith_2 : Prop := VarRepInlCondLiouvilleData → LamExpCond → SubmodCond_52 → SubmodCond_57
def SubmodCondArith_3 : Prop := VarRepInlCondLiouvilleData → LamExpCond → SubmodCond_52 → SubmodCond_59
def HeightTransferDepCondCond_4 : Prop := VarRepInlCondLiouvilleData → ArithCond_8
def HeightTransferDepCondCond_3 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → ArithCond_7
def DepCondCond_30 : Prop := VarRepInlCondLiouvilleData → SubgroupEquivCardCond_2
def ArithCondTypCond : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → FamDistCond
def DepCondCond_29 : Prop := VarRepInlCondLiouvilleData → TopBotCond_5
def DepCondCond_31 : Prop := VarRepInlCondLiouvilleData → TopBotCond_6
def DepCondCond_11 : Prop := VarRepInlCondLiouvilleData → TopBotCond_6 → DepCond_10
def HeightTransferCond_6 : Prop := VarRepInlCondLiouvilleData → PrimesLocCond
def HeightTransferDepCondCond_2 : Prop := VarRepInlCondLiouvilleData → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → StdLogCond
def DepCondHeightTransferCond : Prop := VarRepInlCondLiouvilleData → PrimesSubCond_2
def DepCondHeightTransferCond_7 : Prop := VarRepInlCondLiouvilleData → PrimesSubgroupEquivCond
def DepCondHeightTransferCond_3 : Prop := VarRepInlCondLiouvilleData → DepCond_3
def DepCondHeightTransferCond_6 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_4
def DepCondHeightTransferCond_5 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5
def DepCondHeightTransferCond_4 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → DepCond_8
def DepCondHeightTransferCond_2 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_7 → DepStdCond_4
def HeightTransferDepCondCond : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_8 → StdLogCond → DepStdCond
def DepCondCond_10 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → PrimesLocCond → DepPrimesCond
def DepCondCond_9 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → PrimesLocCond → DepPrimesCond → DepPrimesCond_4
def DepCondCond_6 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_4 → SubgroupEquivCardCond_2 → DepPrimesCond_2
def DepCondCond_17 : Prop := VarRepInlCondLiouvilleData → DepPrimesCond_4 → DepPrimesCond_5
def DepCondCond_4 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → DepPrimesCond_4 → DepPrimesCond_2 → DepPrimesCond_5 → DepPrimesCond_3
def DepCondCond_7 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → DepCond_8 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → DepPrimesCond_7
def DepCondCond_2 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_4 → TopBotCond_5 → DepPrimesCond_4 → DepPrimesCond_9
def DepCondCond_5 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → DepPrimesCond_6
def DepCondCond_8 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → TopBotCond_6 → DepPrimesCond_8
def DepCondCond_3 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_4 → TopBotCond_5 → DepPrimesCond_10
def DepCondCond_32 : Prop := VarRepInlCondLiouvilleData → DepMatrixCond_6
def DepCondLiouvilleCond_5 : Prop := VarRepInlCondLiouvilleData → DepMatrixCond_2
def DepCondCond_14 : Prop := VarRepInlCondLiouvilleData → DepMatrixCond_2 → DepSpecialisesElimCond
def DepCondCond_13 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_8 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → DepMatrixCond_3
def DepCondCond_12 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → ArithCond_7 → DepMatrixCond_4
def DepCondCond_20 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → ArithCond_8 → DepMatrixCond_4 → DepStdCond_5
def DepCondCond_15 : Prop := VarRepInlCondLiouvilleData → DepCond_5 → ArithCond_8 → DepMatrixCond_2 → DepCond_7
def DepCondCond_19 : Prop := VarRepInlCondLiouvilleData → DepSubCond_2
def DepCondCond_26 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → SubgroupEquivCardCond_2 → DepSubCond_2 → DepSubCond
def DepCondCond_21 : Prop := VarRepInlCondLiouvilleData → ArithCond_7 → DepCond_10 → DepCond_7 → DepSubCond_2 → DepSubgroupEquivCond
def DepCondCond_22 : Prop := VarRepInlCondLiouvilleData → DepSpecialisesElimCond → DepSubCond → DepSubgroupEquivCond → DepForAllDataCond
def DepCondCond_23 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → ArithCond_7 → DepForAllDataCond → PrimesSubCond_2 → DepIntegralEqCond
def DepCondCond_16 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_7 → SubgroupEquivCardCond_2 → FamDistCond → DepDist
def DepCondCond_18 : Prop := VarRepInlCondLiouvilleData → ArithCond_8 → DepMatrixCond_6 → DepForAllDataCond → DepCond_9
def DepCondLiouvilleCond_3 : Prop := VarRepInlCondLiouvilleData → DepSubCond → DepSubgroupEquivCond → DepDepCondCond
def DepCondLiouvilleCond_6 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → DepCond_5 → ArithCond_8 → ArithCond_7 → DepCond_10 → DepMatrixCond_3 → DepCond_7 → DepSubCond → DepSubgroupEquivCond → ToBlocksCond
def DepCondLiouvilleCond_4 : Prop := VarRepInlCondLiouvilleData → DepCond_3 → ArithCond_7 → DepCond_10 → SubgroupEquivCardCond_2 → FamDistCond → PrimesSubgroupEquivCond → DepForAllDataCond → DepIntegralEqCond → DepDist → Liouville
def DepLiouville : Prop := VarRepInlCondLiouvilleData → DepCond_3 → SubgroupEquivCardCond_2 → DepSubCond → DepSubgroupEquivCond → NumRk
def DepCondLiouvilleCond_9 : Prop := VarRepInlCondLiouvilleData → OrderReductionHypothesesDepCond
def DepCondLiouvilleCond_2 : Prop := VarRepInlCondLiouvilleData → DepStdCond_2
def DepCondLiouvilleCond_8 : Prop := VarRepInlCondLiouvilleData → OrderReductionHypothesesDepCond → DepStdCond_2 → DepOrderReductionHypothesesCond
def DepCondLiouvilleCond_7 : Prop := VarRepInlCondLiouvilleData → OrderReductionHypothesesDepCond → DepStdCond_2 → DepMatrixCond_2 → DepStdCond_3 → DepStdCond_5 → DepCond_9 → DepDepCondCond → ToBlocksCond → Liouville → NumRk → DepOrderReductionHypothesesCond → StdOrderReductionHypothesesCond
def ArithAllDegreesFormCond_19 : Prop := VarRepInlCondLiouvilleData → ContainsSpecialLinearCardCond_10
def ArithCond_508 : Prop := VarRepInlCondLiouvilleData → AuxConstantSubmodCond
structure BirationalData : Prop where
  liouvilleAux_30 : ArithAllDegreesFormCond_21
  liouvilleAux_74 : SubmodCondArith_4
  liouvilleAux_77 : SubmodCondArith
  liouvilleAux_78 : SubmodCondArith_2
  liouvilleAux_76 : SubmodCondArith_3
  arithmeticCond : HeightTransferDepCondCond_4
  liouvilleAux_2 : HeightTransferDepCondCond_3
  liouvilleAux_44 : DepCondCond_30
  liouvilleAux_3 : ArithCondTypCond
  liouvilleAux_75 : DepCondCond_29
  liouvilleAux_73 : DepCondCond_31
  liouvilleAux_9 : DepCondCond_11
  liouvilleAux_13 : HeightTransferCond_6
  liouvilleAux_17 : HeightTransferDepCondCond_2
  upperBound : DepCondHeightTransferCond
  linearIndependentFintypeCardLe : DepCondHeightTransferCond_7
  liouvilleAux : DepCondHeightTransferCond_3
  liouvilleAux_38 : DepCondHeightTransferCond_6
  liouvilleAux_4 : DepCondHeightTransferCond_5
  liouvilleAux_12 : DepCondHeightTransferCond_4
  liouvilleAux_41 : DepCondHeightTransferCond_2
  pointRep : HeightTransferDepCondCond
  liouvilleAux_14 : DepCondCond_10
  liouvilleAux_15 : DepCondCond_9
  liouvilleAux_11 : DepCondCond_6
  liouvilleAux_16 : DepCondCond_17
  liouvilleAux_40 : DepCondCond_4
  liouvilleAux_42 : DepCondCond_7
  liouvilleAux_36 : DepCondCond_2
  liouvilleAux_34 : DepCondCond_5
  liouvilleAux_39 : DepCondCond_8
  liouvilleAux_37 : DepCondCond_3
  liouvilleAux_72 : DepCondCond_32
  liouvilleAux_25 : DepCondLiouvilleCond_5
  liouvilleAux_32 : DepCondCond_14
  liouvilleAux_19 : DepCondCond_13
  liouvilleAux_33 : DepCondCond_12
  liouvilleAux_22 : DepCondCond_20
  liouvilleAux_20 : DepCondCond_15
  liouvilleAux_35 : DepCondCond_19
  liouvilleAux_8 : DepCondCond_26
  liouvilleAux_7 : DepCondCond_21
  liouvilleAux_10 : DepCondCond_22
  liouvilleAux_21 : DepCondCond_23
  corner : DepCondCond_16
  liouvilleAux_23 : DepCondCond_18
  liouvilleAux_27 : DepCondLiouvilleCond_3
  congruence : DepCondLiouvilleCond_6
  liouville : DepCondLiouvilleCond_4
  reduction : DepLiouville
  liouvilleAux_28 : DepCondLiouvilleCond_9
  othersAux : DepCondLiouvilleCond_2
  liouvilleAux_24 : DepCondLiouvilleCond_8
  liouvilleAux_43 : DepCondLiouvilleCond_7
  liouvilleAux_18 : ArithAllDegreesFormCond_19
  auxiliaryConstantUnfold : ArithCond_508
end Arithmetic.E.UFRep
end
end
/- P.M95445 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
section
open APF APF.ResGeo APF.ResGeo.MvPCases
variable [Arithmetic.AbsCast.srA]
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
end toAffPt2
theorem Arithmetic.AbsCast.arithmeticBound_2 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] [Arithmetic.AbsCast.Bd (C₀ : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k ≤ 2 * n + 51, MatDer s (s.logLeRk2 n C₀ k) :=
  Arithmetic.AbsCast.logBound_62 n (C₀ := C₀) (by omega) _ le_rfl
theorem Arithmetic.AbsCast.coordBound (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k l, 1 ≤ k →
    MatPosBits s n C₀ (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.AbsCast.arSubIff n (C₀ := C₀) (by omega),
    Arithmetic.AbsCast.oneBd31 n (C₀ := C₀) (by omega)] with s elimSym_2 hb k l hk
  refine elimSym_2 _ _ (le_trans ?_ (prodLeDeg hb hk)) (coord3 (s.leLeftLamLe n C₀ k) l)
  simp [Sc.logLeRk2]
theorem Arithmetic.AbsCast.arithmeticSubIff_4 (n : ℕ) (h₀ : 10 ≤ C₀)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ k l, 1 ≤ k → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ k) l)) := by
  filter_upwards [Arithmetic.AbsCast.coordBound n h₀,
    Arithmetic.AbsCast.arSubIff6] with s elimSym_2 hat k l hk using hat (elimSym_2 k l hk)
theorem Arithmetic.AbsCast.oneBd15 (n : ℕ)
    [Arithmetic.AbsCast.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p}
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j ≤ n, ∀ E, LocU E → radius (T.G j E) ≤ 1 := by
  filter_upwards [Arithmetic.AbsCast.subIff6,
    Arithmetic.AbsCast.powBdA19 n 0 0 (Arithmetic.AbsCast.xLeSr2 (n : ℝ))] with s hs hn p _ _ W T j hj E hE
  rw [← sq_le_one_iff₀ (valNN _), (T.hPowEqMul j hj E hE).1]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  calc (j : ℝ) * winMass s.srMem ≤ j * s.erA 2 := mul_le_mul_of_nonneg_left hs.expBd2 (Nat.cast_nonneg _)
    _ ≤ n * s.erA 1 := mul_le_mul hj' (hs.powLeLeOneInvPosLe one_le_two) (hs.valPos4 _).le (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa [Sc.erA] using hn
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X]
variable [MulAction MixRen X] [IsIsometricSMul MixRen X] [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem Arithmetic.AbsCast.dLeIsRat (c : ℕ)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeAr : 3 * c + 10 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = 3 * c + 11 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ {q : ℕ} [NeZero q] (W : MSS → ZMod q) (u : A.M.F) (R D : ℝ),
    LocU W → MatDer s q → IsRat d u R D → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ v, IsRat d v (R + s.lam * s.t ^ 2 + 1) (D + s.lam ^ C') ∧ radius v ≤ radius u + s.lam * s.t / 20 + 2 ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 v) ((APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W))) ≤ 2) := by
  obtain ⟨C₁, hAr2, hF⟩ := Arithmetic.AbsCast.isRatBd2 hA 1 (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, prodMulDistribHprod⟩ := Arithmetic.AbsCast.isRatBd hA h₀ (c + 2) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    hF,
    prodMulDistribHprod,
    Arithmetic.AbsCast.lamBd 1 (C₁ + 1) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))] with s hs hF prodMulDistribHprod hJA q _ W u R D hW hq hu hR hD
  clear hAddLeAr hAr2 hArBd
  have hH : 400 * H W ≤ s.t ^ 2 := by rwa [hW.H, ZMod.card]
  obtain ⟨F, hValueNonneg_176, hDifferentiableAt⟩ := hF W hW.1 (by linarith [valNonneg20 W])
  have hOutDistinct := hValueNonneg_176.smul hA s.lamE
  rw [hs.lamE, ← pow_succ'] at hOutDistinct
  have hl := hs.lamStrictBd
  have ht := hs.valPos5
  obtain ⟨v, hvAux, opTgt, red⟩ := prodMulDistribHprod u _ _ _ _ _ hu hOutDistinct (hR.trans (hs.derivle (by omega)))
    (by linarith [hs.lamBd10, hs.derivle (show 2 ≤ c + 2 by omega), show 0 < s.lam * s.t ^ 2 by positivity])
    (hD.trans (hs.powBd52)) (by linarith [hs.powBd52])
  refine ⟨v, hvAux.mono le_rfl ?_, ?_, red.mono (hs.powLeLeOneInvPosLe2 (by omega)) fun p hp => ?_⟩
  · linarith [hs.lamBd8 (show C₁ + 1 < C₁ + C₂ + 2 by omega) (show C₂ < C₁ + C₂ + 2 by omega)]
  · have hFW : radius (entF A.toGsGeo W) ≤ s.t / 20 :=
      abs_le_of_sq_le_sq' (by rw [radiusentropy hW.1]; linarith) (by positivity) |>.2
    have hLamEq : radius (s.lamE • F) ≤ s.lam * (s.t / 20 + s.tiA 1) := by
      rw [val3, hs.lamE]
      gcongr
      linarith [distBd15 F (entF A.toGsGeo W)]
    linarith [distBd15 v ((APF.RMA.box (u) (s.lamE • F))), spanLeCard u (s.lamE • F), hs.oneBd14 (c + 2), hs.lamEqOne]
  · have hred : dist (A.reduceFil p.1 (s.lamE • F)) (s.lamE • entF (A.res p.1) W) ≤ 1 := by
      rw [AGG.resE, RMA.distE, hs.lamE, ← res4 p.1 hW.1, ← hs.lamEqOne]
      gcongr
      exact (distBd3 p.1 _ _).trans hDifferentiableAt
    have := distBd (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F)) (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W)
    rw [dist_self] at this
    linarith [dist_triangle (A.reduceFil p.1 v) ((APF.RMA.box (A.reduceFil p.1 u) (A.reduceFil p.1 (s.lamE • F))))
      ((APF.RMA.box (A.reduceFil p.1 u) (s.lamE • entF (A.res p.1) W))), hs.oneBd14 (c + 2)]
theorem Arithmetic.AbsCast.isRatGtDist_2 (r k c : ℕ) (hk : 1 ≤ k)
    [Arithmetic.AbsCast.Bd (C : ℝ)] (hAddLeArith_2 : r + 1 ≤ Arithmetic.AbsCast.srA.al) (hAddLeAr : 30 * k + 79 ≤ Arithmetic.AbsCast.srA.be) (hAddLeArith_3 : c + 3 * k + 17 ≤ Arithmetic.AbsCast.srA.be) : ∃ C' : ℕ, C' = c + 33 * k + 93 ∧ (∀ᶠ s : Sc in Arithmetic.AbsCast.subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ)
    {q : ℕ} [NeZero q] (W : MSS → ZMod q) (y : A.M.F) (yo : ∀ p, (𝒮 p).W.M.F), Loc Z → LocU W → MatDer s q →
    IsRat d y (s.lam ^ k) (s.lam ^ c) → ∃ w, IsRat d w (s.lam ^ (k + 1)) (s.lam ^ C') ∧ EvalGtNcard (2 * s.tiA 1) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z ((APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W))))) ≤
        s.t ^ r * dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo p)) + 3) := by
  obtain ⟨C₁, hAr2, prodMulDistribHprod⟩ := Arithmetic.AbsCast.dLeIsRat hA h₀ (k + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  obtain ⟨C₂, hArBd, hproj⟩ := Arithmetic.AbsCast.bLeIsRat (n := n) hA h₀ (k + 1) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))
  refine ⟨c + C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [Arithmetic.AbsCast.subIff6,
    prodMulDistribHprod,
    hproj,
    Arithmetic.AbsCast.evalE9 4 r (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega)),
    Arithmetic.AbsCast.lamBd 1 (c + C₁ + 2) (Arithmetic.AbsCast.xLeSr (by norm_num)) (Arithmetic.AbsCast.mvP3 (by intro _ _; omega))]
    with s hs prodMulDistribHprod hproj hr hJA 𝒮 Γ Z q _ W y yo hZImpl hW hq hy
  clear hAddLeArith_2 hAddLeAr hAddLeArith_3 hAr2 hArBd
  have aevalAux_88 := hy.smul hA (s.matZMod r)
  rw [hs.matZMod] at aevalAux_88
  have weight : ∀ m, 4 * (s.t ^ r * s.lam ^ m) ≤ s.lam ^ (m + 1) := fun m => by
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (pow_pos hs.lamStrictBd m).le
  have hrange : s.t ^ r * s.lam ^ k + s.lam * s.t ^ 2 + 1 + 1 ≤ s.lam ^ (k + 1) := by
    linarith [weight k, hs.lamBd10, hs.derivle (show 2 ≤ k + 1 by omega), hs.lamBd7 (show 0 < k + 1 by omega),
      pow_zero s.lam]
  have hRkE : s.t ^ r * s.lam ^ c + s.lam ^ C₁ ≤ s.lam ^ (c + C₁ + 1) := by
    linarith [weight c, hs.derivle (show c + 1 ≤ c + C₁ + 1 by omega), hs.lamBd7 (show C₁ < c + C₁ + 1 by omega),
      hs.oneLeLam (c + C₁ + 1)]
  have hJ' : s.lam ^ (c + C₁ + 1) ≤ s.J := by linarith [hs.derivle (show c + C₁ + 1 ≤ c + C₁ + 2 by omega)]
  have hlt : 0 < s.lam * s.t ^ 2 := mul_pos hs.lamStrictBd (pow_pos hs.valPos5 2)
  obtain ⟨v, hvAux, -, hLam_23⟩ := prodMulDistribHprod W _ _ _ hW hq aevalAux_88 (by linarith) (by linarith [hs.oneLeLam C₁])
  obtain ⟨w, hw, -, hSmall_7⟩ := hproj 𝒮 Z v _ _ (fun p => (APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W))) hZImpl hvAux (by linarith)
    (by linarith [hs.powBoundAux_72])
  refine ⟨w, hw.mono hrange ?_, (hLam_23.depGt hSmall_7).mono ?_ fun p hp => ?_⟩
  · exact (add_le_add_left hRkE _).trans (hs.lamBd8 (by omega) (by omega))
  · linarith [hs.powLeLeOneInvPosLe2 (show 1 ≤ k + 1 by omega)]
  · have := distBd (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W) (s.matZMod r • (𝒮 p).evalEqZero2 (yo p))
      (s.lamE • entF (A.res p.1) W)
    rw [dist_self, AGG.resE, RMA.distE, hs.matZMod, ← AGG.resE] at this
    have hMvPEqK : (𝒮 p).evalEqZero2 ((APF.RMA.box (s.matZMod r • yo p) (s.lamE • entF (𝒮 p).W W))) =
        (APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)) := by
      rw [DenseD.coneMatEq, DenseD.isoEqEq, DenseD.isoEqEq, DenseD.rangeStepEq _ hW.1]
    have h₂ := hp.2
    rw [hMvPEqK] at h₂
    linarith [hp.1, hs.oneBd14 (k + 1), dist_triangle (A.reduceFil p.1 v)
      ((APF.RMA.box (A.reduceFil p.1 (s.matZMod r • y)) (s.lamE • entF (A.res p.1) W))) ((APF.RMA.box (s.matZMod r • (𝒮 p).evalEqZero2 (yo p)) (s.lamE • entF (A.res p.1) W)))]
end
end
end
